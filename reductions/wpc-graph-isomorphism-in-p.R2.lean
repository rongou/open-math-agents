import OMAStatements.S_wpc_graph_isomorphism_in_p
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Bertrand
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# A single automorphism square test for graph isomorphism
Author: Ethan (@Ethant35)

The two open tasks are an explicit Boolean matrix transduction and a
one-bit decision problem on individual graphs with small complement components.
For each input take a cone and make r identical components. The complement
of the resulting disjoint union is the query graph. If the original graphs
are isomorphic, its automorphism order is (2r)! a^(2r). Otherwise it is
(r!)² (ab)^r. Here a and b are the orders of the two cone automorphism
groups. An even r absorbs all internal symmetries into squares. Bertrand's
postulate supplies a prime appearing just once in (2r)!.

The proof includes the action on components, the exact group orders,
cancellation of the cone, the graph promises, row-major encoding, and
composition of polynomial-time stack machines by sharing a stack.
-/
namespace OMA.R_wpc_graph_isomorphism_in_p_R2

open OMA.S_wpc_graph_isomorphism_in_p
open SimpleGraph Turing StateTransition

/-- A word-format task for two arbitrary square Boolean matrices. In each block
erase the diagonal, negate the off-diagonal entries, and append a zero
border. Repeat each block an even number of times. Fill the area outside
these blocks with ones. A polynomial clock in the output dimension suffices.
The transducer only has to work on well-formed square matrices. -/
def H1 : Prop :=
  let pack (n : ℕ) (M : Fin n → Fin n → Bool) :=
    delimit (Computability.encodeNat n) ++
      (List.finRange n).flatMap (fun i => (List.finRange n).map (M i))
  ∀ d : ℕ, ∃ (M : TM2ComputableAux Bool Bool) (q : Polynomial ℕ),
    ∀ (n m : ℕ) (A : Fin n → Fin n → Bool) (B : Fin m → Fin m → Bool),
      let r := 2 * (n + m + 2) ^ d
      let side (s : ℕ) : Fin (r*(s+1)) ≃ Fin r × (Fin s ⊕ Unit) :=
        finProdFinEquiv.symm.trans
          (Equiv.prodCongr (Equiv.refl _) (finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)))
      let ix := finSumFinEquiv.symm.trans (Equiv.sumCongr (side n) (side m))
      let block (s : ℕ) (D : Fin s → Fin s → Bool)
          (x y : Fin r × (Fin s ⊕ Unit)) : Bool :=
        if x.1 = y.1 then
          Sum.elim (fun i => Sum.elim (fun j => decide (i ≠ j) && !(D i j))
            (fun _ => false) y.2) (fun _ => false) x.2
        else true
      let input := delimit (pack n A) ++ pack m B
      let output := pack (r*(n+1)+r*(m+1)) (fun x y =>
          Sum.elim (fun u => Sum.elim (block n A u) (fun _ => true) (ix y))
            (fun u => Sum.elim (fun _ => true) (block m B u) (ix y)) (ix x))
      Nonempty (TM2OutputsInTime M.tm (input.map M.inputAlphabet.invFun)
        (some (output.map M.outputAlphabet.invFun)) (q.eval (r*(n+1)+r*(m+1))))

/-- For some fixed exponent, decide nonsquareness of the automorphism
group order on a single graph. Each vertex lies in a small set completely
joined to its outside, with an isolated vertex inside. Additionally the graph
admits an involution sending every vertex to a neighbor. -/
def H2 : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ ∃ a : FiniteGraph → Bool,
    Nonempty (TM2ComputableInPolyTime encodeGraph encodeBool a) ∧
    ∀ g : FiniteGraph,
      (∀ x, ∃ s : Set (Fin g.n), x ∈ s ∧ (Nat.card s)^d ≤ g.n ∧
        (∀ i ∈ s, ∀ j ∉ s, g.graph.Adj i j) ∧
        (∃ c ∈ s, ∀ y ∈ s, ¬ g.graph.Adj c y)) →
      (∃ e : g.graph ≃g g.graph, ∀ v, e (e v) = v ∧ g.graph.Adj v (e v)) →
      (a g = true ↔ ¬ IsSquare (Nat.card (g.graph ≃g g.graph)))

/-! ## Isomorphism counts and the partition into components -/

lemma iso_finite {V W : Type} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Finite (G ≃g H) := by
  exact Finite.of_injective (fun e : G ≃g H => (e : V → W))
    (fun f g h => RelIso.ext (fun x => congrFun h x))

lemma aut_pos {V : Type} [Finite V] (G : SimpleGraph V) : 0 < Nat.card (G ≃g G) :=
  Nat.card_pos_iff.mpr ⟨⟨SimpleGraph.Iso.refl⟩,iso_finite G G⟩

lemma iso_count {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Nat.card (G ≃g H) = Nat.card (G ≃g G) := by
  apply Nat.card_congr
  refine ⟨fun f => f.trans e.symm,fun f => f.trans e,?_,?_⟩
  · intro f; apply RelIso.ext; intro x; exact e.apply_symm_apply _
  · intro f; apply RelIso.ext; intro x; exact e.symm_apply_apply _

lemma aut_count {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Nat.card (G ≃g G) = Nat.card (H ≃g H) := by
  rw [← iso_count e,← iso_count e.symm]
  exact Nat.card_congr ⟨fun f => f.symm,fun f => f.symm,fun f => rfl,fun f => rfl⟩

lemma complement_equiv {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    Nonempty ((G ≃g H) ≃ (Gᶜ ≃g Hᶜ)) := by
  refine ⟨⟨fun e => ⟨e.toEquiv,?_⟩,fun e => ⟨e.toEquiv,?_⟩,?_,?_⟩⟩
  · intro x y
    change Hᶜ.Adj (e x) (e y) ↔ Gᶜ.Adj x y
    simp only [SimpleGraph.compl_adj,e.injective.ne_iff,e.map_adj_iff]
  · intro x y
    have h := e.map_adj_iff (v:=x) (w:=y)
    simp only [SimpleGraph.compl_adj,e.injective.ne_iff] at h
    by_cases ne : x = y
    · subst y; simp
    · change H.Adj (e x) (e y) ↔ G.Adj x y
      have n : x ≠ y := ne
      exact not_iff_not.mp (⟨fun hn => (h.mp ⟨n,hn⟩).2,fun hn => (h.mpr ⟨n,hn⟩).2⟩)
  · intro e; rfl
  · intro e; rfl

/-- A tag is constant on edges. One designated vertex in each fiber is
adjacent to every other vertex of that fiber. This proves that an
automorphism descends to a permutation of tags. -/
lemma tag_perm {V I : Type} {G : SimpleGraph V} (tag : V → I) (base : I → V)
    (hb : ∀ i, tag (base i) = i)
    (edge : ∀ x y, G.Adj x y → tag x = tag y)
    (star : ∀ x, x = base (tag x) ∨ G.Adj x (base (tag x))) (e : G ≃g G) :
    ∃ p : Equiv.Perm I, ∀ x, tag (e x) = p (tag x) := by
  have move (f : G ≃g G) (x : V) : tag (f x) = tag (f (base (tag x))) := by
    rcases star x with h|h
    · exact congrArg (fun z => tag (f z)) h
    · exact edge _ _ (f.map_adj_iff.mpr h)
  let p : Equiv.Perm I :=
    { toFun := fun i => tag (e (base i))
      invFun := fun i => tag (e.symm (base i))
      left_inv := fun i => by
        dsimp only
        rw [← move e.symm (e (base i)),e.symm_apply_apply,hb]
      right_inv := fun i => by
        dsimp only
        rw [← move e (e.symm (base i)),e.apply_symm_apply,hb] }
  exact ⟨p,move e⟩

lemma lift_fibers {V I : Type} {G : SimpleGraph V} (tag : V → I)
    (edge : ∀ x y, G.Adj x y → tag x = tag y)
    (p : Equiv.Perm I)
    (b : ∀ i, G.induce {x | tag x = i} ≃g G.induce {x | tag x = p i}) :
    ∃ e : G ≃g G, ∀ i (x : {x // tag x = i}), e x.val = (b i x).val := by
  let s := Equiv.sigmaFiberEquiv tag
  let a := Equiv.sigmaCongr (β₁:=fun i => {x // tag x = i}) (β₂:=fun i => {x // tag x = i})
    p (fun i => (b i).toEquiv)
  let f : Equiv.Perm V := s.symm.trans (a.trans s)
  have val (i) (x : {x // tag x = i}) : f x.val = (b i x).val := by
    rcases x with ⟨x,rfl⟩
    rfl
  have tags (x : V) : tag (f x) = p (tag x) := (b (tag x) ⟨x,rfl⟩).property
  refine ⟨⟨f,?_⟩,val⟩
  intro x y
  by_cases h : tag x = tag y
  · let u : {z // tag z = tag x} := ⟨x,rfl⟩
    let v : {z // tag z = tag x} := ⟨y,h.symm⟩
    change G.Adj (f u.val) (f v.val) ↔ G.Adj u.val v.val
    rw [val _ u,val _ v]
    exact (b (tag x)).map_adj_iff
  · have n : tag (f x) ≠ tag (f y) := by rw [tags,tags]; exact p.injective.ne h
    exact iff_of_false (fun e => n (edge _ _ e)) (fun e => h (edge _ _ e))

/-- Split an automorphism into its permutation of components and an
independent isomorphism from each component onto its image. -/
lemma aut_decomposition {V I : Type} {G : SimpleGraph V} (tag : V → I) (base : I → V)
    (hb : ∀ i, tag (base i) = i)
    (edge : ∀ x y, G.Adj x y → tag x = tag y)
    (star : ∀ x, x = base (tag x) ∨ G.Adj x (base (tag x))) :
    Nonempty ((Σ p : Equiv.Perm I, ∀ i,
      G.induce {x | tag x = i} ≃g G.induce {x | tag x = p i}) ≃ (G ≃g G)) := by
  classical
  let B i := G.induce {x | tag x = i}
  choose L hL using lift_fibers tag edge
  let f : (Σ p : Equiv.Perm I, ∀ i, B i ≃g B (p i)) → (G ≃g G) := fun a => L a.1 a.2
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · rintro ⟨p,b⟩ ⟨q,c⟩ eq
    change L p b = L q c at eq
    have pq : p = q := by
      ext i
      let x : {x // tag x = i} := ⟨base i,hb i⟩
      have h := congrArg (fun g : G ≃g G => g x.val) eq
      rw [hL p b i x,hL q c i x] at h
      exact (b i x).property.symm.trans ((congrArg tag h).trans (c i x).property)
    subst q
    have hbc : b = c := by
      funext i
      apply RelIso.ext
      intro x
      apply Subtype.ext
      rw [← hL p b i x,← hL p c i x,eq]
    rw [hbc]
  · intro e
    obtain ⟨p,move⟩ := tag_perm tag base hb edge star e
    let b (i : I) : B i ≃g B (p i) :=
      ⟨e.toEquiv.subtypeEquiv (by
        intro x
        change tag x = i ↔ tag (e x) = p i
        rw [move,p.injective.eq_iff]),by
        intro x y
        exact e.map_adj_iff⟩
    refine ⟨⟨p,b⟩,?_⟩
    apply RelIso.ext
    intro x
    exact hL p b (tag x) ⟨x,rfl⟩

/-- Once the two isomorphism classes are known, all permutations preserving
them contribute the same number of internal choices. A constant color
covers the case where the two classes coincide. -/
lemma count_tags {J : Type} [Fintype J] [DecidableEq J] {V : Type} [Finite V] {G : SimpleGraph V}
    (tag : V → Bool × J) (base : Bool × J → V)
    (hb : ∀ i, tag (base i) = i)
    (edge : ∀ x y, G.Adj x y → tag x = tag y)
    (star : ∀ x, x = base (tag x) ∨ G.Adj x (base (tag x)))
    (color : Bool × J → Bool)
    (iso : ∀ i j, Nonempty (G.induce {x | tag x = i} ≃g G.induce {x | tag x = j})
      ↔ color i = color j) :
    Nat.card (G ≃g G) =
      (Finset.univ.filter fun p : Equiv.Perm (Bool × J) => ∀ i, color i = color (p i)).card *
      ∏ i, Nat.card (G.induce {x | tag x = i} ≃g G.induce {x | tag x = i}) := by
  classical
  let B i := G.induce {x | tag x = i}
  let T (p : Equiv.Perm (Bool × J)) := ∀ i, B i ≃g B (p i)
  have inst (p : Equiv.Perm (Bool × J)) : Finite (T p) := by
    have : ∀ i, Finite (B i ≃g B (p i)) := fun i => iso_finite _ _
    unfold T
    infer_instance
  obtain ⟨e⟩ := aut_decomposition tag base hb edge star
  have aux : Nat.card (G ≃g G) = ∑ p : Equiv.Perm (Bool × J), Nat.card (T p) :=
    (Nat.card_congr e).symm.trans (Nat.card_sigma (β:=T))
  rw [aux,← smul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : ∀ i, color i = color (p i)
  · rw [if_pos h]
    unfold T
    rw [Nat.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    obtain ⟨e⟩ := (iso i (p i)).mpr (h i)
    exact iso_count e
  · rw [if_neg h]
    have : IsEmpty (T p) := ⟨fun u => h (fun i => (iso i (p i)).mp ⟨u i⟩)⟩
    exact Nat.card_of_isEmpty

lemma perm_preserving (J : Type) :
    Nonempty ((Bool → Equiv.Perm J) ≃ {p : Equiv.Perm (Bool × J) // ∀ i, i.1 = (p i).1}) := by
  let F (u : Bool → Equiv.Perm J) :
      {p : Equiv.Perm (Bool × J) // ∀ i, i.1 = (p i).1} :=
    ⟨Equiv.prodCongrRight u, fun _ => rfl⟩
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩⟩
  · intro f g h
    funext b
    ext x
    exact congrArg (fun e : Equiv.Perm (Bool × J) => (e (b,x)).2) (congrArg Subtype.val h)
  · rintro ⟨p,h⟩
    have h' (b : Bool) (x : J) : (p (b,x)).1 = b := (h _).symm
    have k (b : Bool) (x : J) : (p.symm (b,x)).1 = b := by
      simpa only [Equiv.apply_symm_apply] using h (p.symm (b,x))
    let u : Bool → Equiv.Perm J := fun b =>
      { toFun := fun x => (p (b,x)).2
        invFun := fun x => (p.symm (b,x)).2
        left_inv := fun x => by
          dsimp only
          have eq : (b,(p (b,x)).2) = p (b,x) := Prod.ext (h' b x).symm rfl
          rw [eq,p.symm_apply_apply]
        right_inv := fun x => by
          dsimp only
          have eq : (b,(p.symm (b,x)).2) = p.symm (b,x) := Prod.ext (k b x).symm rfl
          rw [eq,p.apply_symm_apply] }
    refine ⟨u,Subtype.ext ?_⟩
    apply Equiv.ext
    rintro ⟨b,x⟩
    exact Prod.ext (h' b x).symm rfl

lemma count_preserving (J : Type) [Fintype J] [DecidableEq J] :
    (Finset.univ.filter fun e : Equiv.Perm (Bool × J) => ∀ i, i.1 = (e i).1).card =
      (Fintype.card J).factorial ^ 2 := by
  obtain ⟨e⟩ := perm_preserving J
  rw [← Fintype.card_subtype,← Fintype.card_congr e]
  simp [Fintype.card_perm]

lemma count_all (J : Type) [Fintype J] [DecidableEq J] :
    (Finset.univ.filter fun e : Equiv.Perm (Bool × J) =>
      ∀ i, false = (fun _ : Bool × J => false) (e i)).card = (2 * Fintype.card J).factorial := by
  simp [Fintype.card_perm]

lemma induced_set {U V : Type} (G : SimpleGraph U) (H : SimpleGraph V)
    (P : V → Prop) (f : U → V) (inj : Function.Injective f)
    (img : ∀ x, P x ↔ ∃ u, f u = x) (adj : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) :
    Nonempty (G ≃g H.induce {x | P x}) := by
  let F : U → {x // P x} := fun x => ⟨f x,(img _).mpr ⟨x,rfl⟩⟩
  have hb : Function.Bijective F := by
    refine ⟨fun x y h => inj (congrArg Subtype.val h),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := (img y).mp hy
    exact ⟨x,rfl⟩
  exact ⟨⟨Equiv.ofBijective F hb, fun {x y} => adj x y⟩⟩

lemma induced_copy {U V I : Type} (G : SimpleGraph U) (H : SimpleGraph V)
    (t : V → I) (i : I) (f : U → V) (inj : Function.Injective f)
    (img : ∀ x, t x = i ↔ ∃ u, f u = x) (adj : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) :
    Nonempty (G ≃g H.induce {x | t x = i}) :=
  induced_set G H (fun x => t x = i) f inj img adj

/-! ## The two possible group orders -/

lemma count_two_types {J : Type} [Fintype J] [DecidableEq J] {V U W : Type} [Finite V] {G : SimpleGraph V}
    (A : SimpleGraph U) (B : SimpleGraph W)
    (tag : V → Bool × J) (base : Bool × J → V)
    (hb : ∀ i, tag (base i) = i)
    (edge : ∀ x y, G.Adj x y → tag x = tag y)
    (star : ∀ x, x = base (tag x) ∨ G.Adj x (base (tag x)))
    (left : ∀ b, Nonempty (A ≃g G.induce {x | tag x = (false,b)}))
    (right : ∀ b, Nonempty (B ≃g G.induce {x | tag x = (true,b)})) :
    (Nonempty (A ≃g B) → Nat.card (G ≃g G) = (2 * Fintype.card J).factorial * Nat.card (A ≃g A) ^ (2 * Fintype.card J)) ∧
    (¬ Nonempty (A ≃g B) → Nat.card (G ≃g G) = (Fintype.card J).factorial ^ 2 * (Nat.card (A ≃g A) * Nat.card (B ≃g B)) ^ Fintype.card J) := by
  let D i := G.induce {x | tag x = i}
  let L b := Classical.choice (left b)
  let R b := Classical.choice (right b)
  have factor : (∏ i, Nat.card (D i ≃g D i)) = (Nat.card (A ≃g A) * Nat.card (B ≃g B)) ^ Fintype.card J := by
    rw [Fintype.prod_prod_type,Fintype.prod_bool]
    have hl (b : J) : Nat.card (D (false,b) ≃g D (false,b)) = Nat.card (A ≃g A) :=
      (aut_count (L b)).symm
    have hr (b : J) : Nat.card (D (true,b) ≃g D (true,b)) = Nat.card (B ≃g B) :=
      (aut_count (R b)).symm
    simp only [hl,hr,Finset.prod_const,Finset.card_univ,mul_pow]
    exact mul_comm _ _
  constructor
  · rintro ⟨e⟩
    have unif (i : Bool × J) : Nonempty (A ≃g D i) := by
      rcases i with ⟨_|_,b⟩
      · exact ⟨L b⟩
      · exact ⟨e.trans (R b)⟩
    have crit (i j) : Nonempty (D i ≃g D j) ↔ false = false :=
      iff_of_true ⟨(Classical.choice (unif i)).symm.trans (Classical.choice (unif j))⟩ rfl
    have h := count_tags tag base hb edge star (fun _ => false) crit
    change Nat.card (G ≃g G) = _ * (∏ i, Nat.card (D i ≃g D i)) at h
    rw [factor,← aut_count e] at h
    rw [h,count_all,← sq,pow_mul]
  · intro no
    have crit (i j) : Nonempty (D i ≃g D j) ↔ i.1 = j.1 := by
      rcases i with ⟨_|_,u⟩ <;> rcases j with ⟨_|_,v⟩
      · exact iff_of_true ⟨(L u).symm.trans (L v)⟩ rfl
      · exact iff_of_false (fun ⟨e⟩ => no ⟨((L u).trans e).trans (R v).symm⟩) Bool.false_ne_true
      · exact iff_of_false (fun ⟨e⟩ => no ⟨((L v).trans e.symm).trans (R u).symm⟩) (Ne.symm Bool.false_ne_true)
      · exact iff_of_true ⟨(R u).symm.trans (R v)⟩ rfl
    have h := count_tags tag base hb edge star Prod.fst crit
    change Nat.card (G ≃g G) = _ * (∏ i, Nat.card (D i ≃g D i)) at h
    rw [h,factor,count_preserving]

lemma many_copies {U W J : Type} [Finite U] [Finite W] [Fintype J] [DecidableEq J]
    (A : SimpleGraph U) (B : SimpleGraph W) (a : U) (b : W)
    (ha : ∀ x, x = a ∨ A.Adj x a) (hb : ∀ y, y = b ∨ B.Adj y b) :
    let E := (⊥ : SimpleGraph J)
    let G := (E □ A) ⊕g (E □ B)
    (Nonempty (A ≃g B) → Nat.card (G ≃g G) =
      (2 * Fintype.card J).factorial * Nat.card (A ≃g A) ^ (2 * Fintype.card J)) ∧
    (¬ Nonempty (A ≃g B) → Nat.card (G ≃g G) =
      (Fintype.card J).factorial ^ 2 * (Nat.card (A ≃g A) * Nat.card (B ≃g B)) ^ Fintype.card J) := by
  intro E G
  let tag : (J × U) ⊕ (J × W) → Bool × J :=
    Sum.elim (fun p => (false,p.1)) (fun p => (true,p.1))
  let base : Bool × J → (J × U) ⊕ (J × W) :=
    fun p => if p.1 then .inr (p.2,b) else .inl (p.2,a)
  refine count_two_types A B tag base ?_ ?_ ?_ ?_ ?_
  · rintro ⟨_|_,j⟩ <;> rfl
  · rintro (⟨i,x⟩|⟨i,x⟩) (⟨j,y⟩|⟨j,y⟩) <;> simp [G,E,tag]
  · rintro (⟨i,x⟩|⟨i,y⟩)
    · simpa [base,tag,G,E] using ha x
    · simpa [base,tag,G,E] using hb y
  · intro j
    refine induced_copy A G tag _ (fun x => Sum.inl (j,x)) ?_ ?_ ?_
    · intro x y h; simpa using h
    · rintro (⟨i,x⟩|⟨i,x⟩) <;> simp [tag,eq_comm]
    · intros; simp [G,E]
  · intro j
    refine induced_copy B G tag _ (fun x => Sum.inr (j,x)) ?_ ?_ ?_
    · intro x y h; simpa using h
    · rintro (⟨i,x⟩|⟨i,x⟩) <;> simp [tag,eq_comm]
    · intros; simp [G,E]

/-- For a prime p in the upper half of the interval, p itself is its only
positive multiple appearing in the factorial. -/
lemma prime_occurs_once {p n : ℕ} (hp : Nat.Prime p) (le : p ≤ n) (lt : n < 2 * p) :
    n.factorial.factorization p = 1 := by
  induction n,le using Nat.le_induction with
  | base =>
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have h : ¬ p ∣ m.factorial := by
      rw [hp.dvd_factorial]
      omega
    have fac : p.factorial = p * m.factorial := by rw [hm,Nat.factorial_succ]
    rw [fac,Nat.factorization_mul hp.ne_zero m.factorial_ne_zero,Finsupp.add_apply,
      hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd h,add_zero]
  | succ n h ih =>
    have no : ¬ p ∣ n+1 := by
      rintro ⟨k,hk⟩
      have : 2 ≤ k := by
        by_contra! hn
        have h' : k = 0 ∨ k = 1 := by omega
        rcases h' with rfl|rfl <;> simp at hk; omega
      have := Nat.mul_le_mul_left p this
      rw [mul_comm p 2] at this
      omega
    rw [Nat.factorial_succ,Nat.factorization_mul (Nat.succ_ne_zero _) n.factorial_ne_zero,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,zero_add]
    exact ih (by omega)

lemma nonsquare_factorial {r a : ℕ} (hr : 0 < r) (ha : 0 < a) :
    ¬ IsSquare ((2*r).factorial * a ^ (2*r)) := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul r hr.ne'
  rw [isSquare_iff_exists_sq]
  rintro ⟨x,hx⟩
  have eq := congrArg (fun k : ℕ => k.factorization p) hx
  change ((2*r).factorial * a ^ (2*r)).factorization p = (x^2).factorization p at eq
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (pow_ne_zero _ ha.ne'),Finsupp.add_apply,
    prime_occurs_once hp hi (by omega),Nat.factorization_pow,Nat.factorization_pow,
    Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc] at eq
  omega

/-! ## The cone reflects isomorphism, even when the input has universal vertices -/

lemma isolated_swap {V : Type} {G : SimpleGraph V} {a b : V}
    (ha : ∀ v, ¬ G.Adj a v) (hb : ∀ v, ¬ G.Adj b v) :
    ∃ e : G ≃g G, e a = b := by
  classical
  let f := Equiv.swap a b
  have fix (x y : V) (h : G.Adj x y) : f x = x :=
    Equiv.swap_apply_of_ne_of_ne (fun e => ha y (e ▸ h)) (fun e => hb y (e ▸ h))
  refine ⟨⟨f,?_⟩,Equiv.swap_apply_left _ _⟩
  intro x y
  change G.Adj (f x) (f y) ↔ G.Adj x y
  constructor
  · intro h
    have hx : x = f x := (Equiv.swap_apply_self _ _ _).symm.trans (fix _ _ h)
    have hy : y = f y := (Equiv.swap_apply_self _ _ _).symm.trans (fix _ _ h.symm)
    rw [hx,hy]
    exact h
  · intro h
    rwa [fix _ _ h,fix _ _ h.symm]

lemma isolated_cancel {V W : Type} {A : SimpleGraph V} {B : SimpleGraph W}
    (e : (A ⊕g (⊥ : SimpleGraph Unit)) ≃g (B ⊕g (⊥ : SimpleGraph Unit))) :
    Nonempty (A ≃g B) := by
  let a : V ⊕ Unit := .inr ()
  let b : W ⊕ Unit := .inr ()
  have ha : ∀ x, ¬ (A ⊕g (⊥ : SimpleGraph Unit)).Adj a x := by rintro (x|x) <;> simp [a]
  have hb : ∀ x, ¬ (B ⊕g (⊥ : SimpleGraph Unit)).Adj b x := by rintro (x|x) <;> simp [b]
  have h : ∀ x, ¬ (B ⊕g (⊥ : SimpleGraph Unit)).Adj (e a) x := by
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [e.map_adj_iff]
    exact ha _
  obtain ⟨s,hs⟩ := isolated_swap h hb
  let f := e.trans s
  have hf : f a = b := hs
  let g := f.toEquiv.subtypeEquiv (p:=fun x => x ≠ a) (q:=fun x => x ≠ b) (by
    intro x
    change x ≠ a ↔ f x ≠ b
    rw [← hf,f.injective.ne_iff])
  let F : (A ⊕g (⊥ : SimpleGraph Unit)).induce {x | x ≠ a} ≃g
          (B ⊕g (⊥ : SimpleGraph Unit)).induce {x | x ≠ b} :=
    ⟨g,by intro x y; exact f.map_rel_iff⟩
  obtain ⟨u⟩ := induced_set A (A ⊕g (⊥ : SimpleGraph Unit)) (fun x => x ≠ a) Sum.inl
    Sum.inl_injective (by rintro (x|x) <;> simp [a]) (by intros; simp)
  obtain ⟨v⟩ := induced_set B (B ⊕g (⊥ : SimpleGraph Unit)) (fun x => x ≠ b) Sum.inl
    Sum.inl_injective (by rintro (x|x) <;> simp [b]) (by intros; simp)
  exact ⟨(u.trans F).trans v.symm⟩

lemma cone_iff {V W : Type} (A : SimpleGraph V) (B : SimpleGraph W) :
    Nonempty ((Aᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ ≃g (Bᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ) ↔
      Nonempty (A ≃g B) := by
  obtain ⟨c⟩ := complement_equiv A B
  obtain ⟨u⟩ := complement_equiv (Aᶜ ⊕g (⊥ : SimpleGraph Unit)) (Bᶜ ⊕g (⊥ : SimpleGraph Unit))
  constructor
  · rintro ⟨e⟩
    obtain ⟨f⟩ := isolated_cancel (u.symm e)
    exact ⟨c.symm f⟩
  · rintro ⟨e⟩
    exact ⟨u ((c e).sumCongr SimpleGraph.Iso.refl)⟩

/-- The central test holds for every positive even number of copies, with
no conditions on the number of vertices of the original graphs. -/
lemma replicated_test {V W J : Type} [Finite V] [Finite W] [Fintype J] [DecidableEq J]
    (A : SimpleGraph V) (B : SimpleGraph W) (he : Even (Fintype.card J))
    (hp : 0 < Fintype.card J) :
    let X := (Aᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ
    let Y := (Bᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ
    let E := (⊥ : SimpleGraph J)
    let G := ((E □ X) ⊕g (E □ Y))ᶜ
    ¬ IsSquare (Nat.card (G ≃g G)) ↔ Nonempty (A ≃g B) := by
  intro X Y E G
  have hx : ∀ x, x = Sum.inr () ∨ X.Adj x (.inr ()) := by rintro (x|x) <;> simp [X]
  have hy : ∀ y, y = Sum.inr () ∨ Y.Adj y (.inr ()) := by rintro (x|x) <;> simp [Y]
  obtain ⟨same,diff⟩ := many_copies (J:=J) X Y (.inr ()) (.inr ()) hx hy
  obtain ⟨c⟩ := complement_equiv ((E □ X) ⊕g (E □ Y)) ((E □ X) ⊕g (E □ Y))
  rw [← Nat.card_congr c,← cone_iff]
  constructor
  · intro h
    by_contra no
    apply h
    rw [diff no,isSquare_iff_exists_sq]
    obtain ⟨k,hk⟩ := he
    let a := Nat.card (X ≃g X) * Nat.card (Y ≃g Y)
    refine ⟨(Fintype.card J).factorial * a^k,?_⟩
    rw [mul_pow _ (a^k),← pow_mul,mul_two]
    exact congrArg (fun t : ℕ => (Fintype.card J).factorial ^ 2 * a ^ t) hk
  · intro h
    rw [same h]
    exact nonsquare_factorial hp (aut_pos X)

/-! ## Structure of the query graph -/

lemma small_sets_transport {V W : Type} {A : SimpleGraph V} {B : SimpleGraph W}
    (e : A ≃g B) {d n : ℕ}
    (h : ∀ x, ∃ s : Set W, x ∈ s ∧ (Nat.card s)^d ≤ n ∧
      (∀ i ∈ s, ∀ j ∉ s, B.Adj i j) ∧ (∃ c ∈ s, ∀ y ∈ s, ¬ B.Adj c y)) :
    ∀ x, ∃ s : Set V, x ∈ s ∧ (Nat.card s)^d ≤ n ∧
      (∀ i ∈ s, ∀ j ∉ s, A.Adj i j) ∧ (∃ c ∈ s, ∀ y ∈ s, ¬ A.Adj c y) := by
  intro x
  obtain ⟨s,hx,hs,sep,c,hc,hc'⟩ := h (e x)
  let t := e ⁻¹' s
  have card : Nat.card t = Nat.card s :=
    Nat.card_congr (e.toEquiv.subtypeEquiv (fun _ => Iff.rfl))
  refine ⟨t,hx,by rwa [card],fun i hi j hj => e.map_adj_iff.mp (sep _ hi _ hj),
    e.symm c,?_,?_⟩
  · change e (e.symm c) ∈ s
    rwa [e.apply_symm_apply]
  · intro y hy hcy
    have h := e.map_adj_iff.mpr hcy
    rw [e.apply_symm_apply] at h
    exact hc' (e y) hy h

lemma swap_transport {V W : Type} {A : SimpleGraph V} {B : SimpleGraph W}
    (e : A ≃g B) (h : ∃ f : B ≃g B, ∀ x, f (f x) = x ∧ B.Adj x (f x)) :
    ∃ u : A ≃g A, ∀ x, u (u x) = x ∧ A.Adj x (u x) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨(e.trans f).trans e.symm,?_⟩
  intro x
  have hu : e (e.symm (f (e x))) = f (e x) := e.apply_symm_apply _
  change e.symm (f (e (e.symm (f (e x))))) = x ∧ A.Adj x (e.symm (f (e x)))
  rw [hu,(hf (e x)).1,e.symm_apply_apply,← e.map_adj_iff,hu]
  exact ⟨rfl,(hf _).2⟩

lemma small_blocks {U W J : Type} [Finite U] [Finite W] (A : SimpleGraph U) (B : SimpleGraph W)
    (a : U) (b : W) (ha : ∀ x, x = a ∨ A.Adj x a) (hb : ∀ y, y = b ∨ B.Adj y b)
    {d n : ℕ} (leA : (Nat.card U)^d ≤ n) (leB : (Nat.card W)^d ≤ n) :
    let E := (⊥ : SimpleGraph J)
    let G := ((E □ A) ⊕g (E □ B))ᶜ
    ∀ x, ∃ s : Set ((J × U) ⊕ (J × W)), x ∈ s ∧ (Nat.card s)^d ≤ n ∧
      (∀ i ∈ s, ∀ j ∉ s, G.Adj i j) ∧ (∃ c ∈ s, ∀ y ∈ s, ¬ G.Adj c y) := by
  intro E G
  rintro (⟨i,x⟩|⟨i,x⟩)
  · let f := fun u : U => (Sum.inl (i,u) : (J × U) ⊕ (J × W))
    refine ⟨Set.range f,⟨x,rfl⟩,(Nat.pow_le_pow_left (Finite.card_range_le f) d).trans leA,?_,
      f a,⟨a,rfl⟩,?_⟩
    · rintro _ ⟨u,rfl⟩ (⟨j,v⟩|⟨j,v⟩) h
      · have ne : i ≠ j := by rintro rfl; exact h ⟨v,rfl⟩
        simp [G,E,f,ne]
      · simp [G,E,f]
    · rintro _ ⟨u,rfl⟩
      rcases ha u with rfl|h
      · exact G.loopless.irrefl _
      · exact fun e => e.2 (by simpa [E,f] using h.symm)
  · let f := fun w : W => (Sum.inr (i,w) : (J × U) ⊕ (J × W))
    refine ⟨Set.range f,⟨x,rfl⟩,(Nat.pow_le_pow_left (Finite.card_range_le f) d).trans leB,?_,
      f b,⟨b,rfl⟩,?_⟩
    · rintro _ ⟨u,rfl⟩ (⟨j,v⟩|⟨j,v⟩) h
      · simp [G,E,f]
      · have ne : i ≠ j := by rintro rfl; exact h ⟨v,rfl⟩
        simp [G,E,f,ne]
    · rintro _ ⟨u,rfl⟩
      rcases hb u with rfl|h
      · exact G.loopless.irrefl _
      · exact fun e => e.2 (by simpa [E,f] using h.symm)

lemma flip_even (k : ℕ) : ∃ p : Equiv.Perm (Fin (2*k)), ∀ x, p (p x) = x ∧ p x ≠ x := by
  let t : Fin (2*k) ≃ Bool × Fin k :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv (Equiv.refl _))
  let f : Equiv.Perm (Bool × Fin k) := Equiv.prodCongr (Equiv.swap false true) (Equiv.refl _)
  refine ⟨t.trans (f.trans t.symm),?_⟩
  intro x
  have flip (u : Bool × Fin k) : f (f u) = u ∧ f u ≠ u := by
    rcases u with ⟨_|_,v⟩ <;> simp [f]
  change t.symm (f (t (t.symm (f (t x))))) = x ∧ t.symm (f (t x)) ≠ x
  rw [t.apply_symm_apply,(flip _).1,t.symm_apply_apply]
  exact ⟨rfl,fun h => (flip _).2 ((t.symm_apply_eq).mp h)⟩

lemma adjacent_flip {U W J : Type} (A : SimpleGraph U) (B : SimpleGraph W)
    (p : Equiv.Perm J) (hp : ∀ x, p (p x) = x ∧ p x ≠ x) :
    let E := (⊥ : SimpleGraph J)
    let G := ((E □ A) ⊕g (E □ B))ᶜ
    ∃ e : G ≃g G, ∀ v, e (e v) = v ∧ G.Adj v (e v) := by
  intro E G
  let f := Equiv.sumCongr (Equiv.prodCongr p (Equiv.refl U)) (Equiv.prodCongr p (Equiv.refl W))
  have h (x y) : G.Adj (f x) (f y) ↔ G.Adj x y := by
    simp only [G,SimpleGraph.compl_adj,f.injective.ne_iff]
    rcases x with ⟨i,x⟩|⟨i,x⟩ <;> rcases y with ⟨j,y⟩|⟨j,y⟩ <;> simp [f,E]
  refine ⟨⟨f,fun {_ _} => h _ _⟩,?_⟩
  intro v
  change f (f v) = v ∧ G.Adj v (f v)
  rcases v with ⟨i,x⟩|⟨i,x⟩ <;> simp [f,G,E,(hp i).1,(hp i).2.symm]

/-- Polynomially many copies give the required bound for any fixed exponent.
The two sides of the input need not have the same order. -/
lemma promised_index {n m d : ℕ} (A : SimpleGraph (Fin n)) (B : SimpleGraph (Fin m)) :
    let r := 2*(n+m+2)^d
    let N := r*(n+1)+r*(m+1)
    let X := (Aᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ
    let Y := (Bᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ
    let E := (⊥ : SimpleGraph (Fin r))
    let G := ((E □ X) ⊕g (E □ Y))ᶜ
    ∀ ix : Fin N ≃ (Fin r × (Fin n ⊕ Unit)) ⊕ (Fin r × (Fin m ⊕ Unit)),
      let D := SimpleGraph.comap ix G
      (∀ x, ∃ s : Set (Fin N), x ∈ s ∧ (Nat.card s)^d ≤ N ∧
        (∀ i ∈ s, ∀ j ∉ s, D.Adj i j) ∧
        (∃ c ∈ s, ∀ y ∈ s, ¬ D.Adj c y)) ∧
      (∃ e : D ≃g D, ∀ v, e (e v) = v ∧ D.Adj v (e v)) := by
  intro r N X Y E G ix D
  let e : D ≃g G := SimpleGraph.Iso.comap ix G
  have small : (n+m+2)^d ≤ N := by
    unfold N
    rw [Nat.mul_succ,Nat.mul_succ]
    unfold r
    omega
  have leA : (Nat.card (Fin n ⊕ Unit)) ^ d ≤ N := by
    rw [Nat.card_sum,Nat.card_fin,show Nat.card Unit = 1 by simp]
    exact (Nat.pow_le_pow_left (by omega) d).trans small
  have leB : (Nat.card (Fin m ⊕ Unit)) ^ d ≤ N := by
    rw [Nat.card_sum,Nat.card_fin,show Nat.card Unit = 1 by simp]
    exact (Nat.pow_le_pow_left (by omega) d).trans small
  have hx : ∀ x, x = Sum.inr () ∨ X.Adj x (.inr ()) := by rintro (x|x) <;> simp [X]
  have hy : ∀ y, y = Sum.inr () ∨ Y.Adj y (.inr ()) := by rintro (x|x) <;> simp [Y]
  obtain ⟨p,hp⟩ := flip_even ((n+m+2)^d)
  exact ⟨small_sets_transport e (small_blocks X Y _ _ hx hy leA leB),
    swap_transport e (adjacent_flip X Y p hp)⟩

/-- The block of a single component is the complemented input matrix
with a zero border. In distinct copies every entry is one. -/
lemma bit_rule {s r : ℕ} (G : SimpleGraph (Fin s)) (M : Fin s → Fin s → Bool)
    (hM : ∀ i j, M i j = true ↔ G.Adj i j) (x y : Fin r × (Fin s ⊕ Unit)) :
    let X := (Gᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ
    let t : Bool := if x.1 = y.1 then
      Sum.elim (fun i => Sum.elim (fun j => decide (i ≠ j) && !(M i j))
        (fun _ => false) y.2) (fun _ => false) x.2
      else true
    t = true ↔ ((⊥ : SimpleGraph (Fin r)) □ X)ᶜ.Adj x y := by
  intro X t
  have no (i j) : M i j = false ↔ ¬ G.Adj i j := by rw [← hM]; simp
  by_cases h : x.1 = y.1
  · have hh : ((⊥ : SimpleGraph (Fin r)) □ X)ᶜ.Adj x y ↔ Xᶜ.Adj x.2 y.2 := by
      simp [h,Prod.ext_iff]
    rw [hh]
    have hh' : Xᶜ = Gᶜ ⊕g (⊥ : SimpleGraph Unit) := compl_compl _
    rw [hh']
    rcases x with ⟨i,u|u⟩ <;> rcases y with ⟨j,v|v⟩ <;>
      simp [t,no] <;> simp_all
  · simp [t,h,Prod.ext_iff]

/-! ## Composition of deterministic stack machines

Translate a stack program into a larger machine by injecting its stack
indices, changing alphabets by equivalences, and relabeling its states.
Translating halt as a jump starts the second program. Only the output
stack of the first program is shared with the second program. -/

lemma packed_stacks {K I : Type} [DecidableEq K] [DecidableEq I] {A : K → Type} {B : I → Type}
    (i : K → I) (hi : Function.Injective i) (e : ∀ k, A k ≃ B (i k)) :
    ∃ P : (∀ k, List (A k)) → (∀ j, List (B j)),
      (∀ s k, P s (i k) = (s k).map (e k)) ∧
      (∀ s j, (∀ k, i k ≠ j) → P s j = []) ∧
      ∀ s k xs, P (Function.update s k xs) = Function.update (P s) (i k) (xs.map (e k)) := by
  classical
  let P := fun (s : ∀ k, List (A k)) (j : I) =>
    if h : ∃ k, i k = j then
      (h.choose_spec ▸ (s h.choose).map (e h.choose) : List (B j))
    else []
  have hit (s : ∀ k, List (A k)) (k : K) : P s (i k) = (s k).map (e k) := by
    have aux (u : K) (hu : i u = i k) : (hu ▸ (s u).map (e u) : List (B (i k))) = (s k).map (e k) := by
      obtain rfl := hi hu
      rfl
    have h : ∃ u, i u = i k := ⟨k,rfl⟩
    unfold P
    rw [dif_pos h]
    exact aux _ h.choose_spec
  have miss (s : ∀ k, List (A k)) (j : I) (h : ∀ k, i k ≠ j) : P s j = [] := by
    unfold P
    rw [dif_neg (not_exists.mpr h)]
  refine ⟨P,hit,miss,?_⟩
  intro s k xs
  funext j
  by_cases hj : ∃ u, i u = j
  · obtain ⟨u,rfl⟩ := hj
    by_cases h : u = k
    · subst u
      rw [hit,Function.update_self,Function.update_self]
    · rw [hit,Function.update_of_ne h,Function.update_of_ne (hi.ne h),hit]
  · have h := not_exists.mp hj
    rw [miss _ j h,Function.update_of_ne (Ne.symm (h k)),miss _ j h]

lemma translate_stmt (M : FinTM2) {I L S : Type} [DecidableEq I] {B : I → Type}
    (i : M.K → I) (e : ∀ k, M.Γ k ≃ B (i k))
    (label : M.Λ → L) (exit : Option L)
    (put : M.σ → S) (get : S → M.σ) (read : ∀ x, get (put x) = x)
    (P : (∀ k, List (M.Γ k)) → (∀ j, List (B j)))
    (hit : ∀ s k, P s (i k) = (s k).map (e k))
    (update : ∀ s k xs, P (Function.update s k xs) = Function.update (P s) (i k) (xs.map (e k)))
    (q : TM2.Stmt M.Γ M.Λ M.σ) :
    ∃ u : TM2.Stmt B L S, ∀ x s,
      TM2.stepAux u (put x) (P s) =
        let t := TM2.stepAux q x s
        (⟨t.l.elim exit (fun a => some (label a)),put t.var,P t.stk⟩ : TM2.Cfg B L S) := by
  have getHead (k : M.K) (xs : List (M.Γ k)) :
      ((xs.map (e k)).head?).map (e k).symm = xs.head? := by
    cases xs <;> simp
  have getTail (k : M.K) (xs : List (M.Γ k)) :
      (xs.map (e k)).tail = xs.tail.map (e k) := by
    cases xs <;> rfl
  induction q with
  | halt =>
    cases exit with
    | none => exact ⟨.halt, fun _ _ => rfl⟩
    | some l => exact ⟨.goto (fun _ => l), fun _ _ => rfl⟩
  | goto f =>
    refine ⟨.goto (fun x => label (f (get x))),?_⟩
    intro x s
    simp only [TM2.stepAux,read]
    rfl
  | push k f q ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨.push (i k) (fun x => e k (f (get x))) u,?_⟩
    intro x s
    simp only [TM2.stepAux,read,hit]
    simpa only [update,List.map_cons] using hu x (Function.update s k (f x :: s k))
  | pop k f q ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨.pop (i k) (fun x z => put (f (get x) (z.map (e k).symm))) u,?_⟩
    intro x s
    simp only [TM2.stepAux,read,hit,getHead,getTail]
    simpa only [update] using hu (f x (s k).head?) (Function.update s k (s k).tail)
  | peek k f q ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨.peek (i k) (fun x z => put (f (get x) (z.map (e k).symm))) u,?_⟩
    intro x s
    simp only [TM2.stepAux,read,hit,getHead]
    exact hu _ _
  | load f q ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨.load (fun x => put (f (get x))) u,?_⟩
    intro x s
    simp only [TM2.stepAux,read]
    exact hu _ _
  | branch f q r l h =>
    obtain ⟨u,hu⟩ := l
    obtain ⟨v,hv⟩ := h
    refine ⟨.branch (fun x => f (get x)) u v,?_⟩
    intro x s
    simp only [TM2.stepAux,read]
    cases f x
    · exact hv x s
    · exact hu x s

/-- For a successful finite run it is enough to simulate the actual steps.
This permits a new machine to continue when the old machine halts. -/
lemma simulate_success {X Y : Type} (f : X → Option X) (g : Y → Option Y) (F : X → Y)
    (step : ∀ a b, f a = some b → g (F a) = some (F b)) (a b : X) (t : ℕ)
    (run : (flip bind f)^[t] (some a) = some b) :
    (flip bind g)^[t] (some (F a)) = some (F b) := by
  induction t generalizing a with
  | zero =>
    have h : a = b := Option.some.inj run
    rw [h]
    rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply] at run ⊢
    change (flip bind f)^[t] (f a) = some b at run
    change (flip bind g)^[t] (g (F a)) = some (F b)
    cases e : f a with
    | none =>
      rw [e] at run
      have h : ∀ j, (flip bind f)^[j] (none : Option X) = none := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply',ih]; rfl
      rw [h] at run
      contradiction
    | some c =>
      rw [step a c e]
      rw [e] at run
      exact ih c run

lemma singleton_init (M : FinTM2) (xs : List (M.Γ M.k₀)) :
    (initList M xs).stk = Function.update (fun k => ([] : List (M.Γ k))) M.k₀ xs := by
  funext k
  by_cases h : k = M.k₀
  · subst k; simp [initList]
  · simp [initList,h]

lemma singleton_halt (M : FinTM2) (xs : List (M.Γ M.k₁)) :
    (haltList M xs).stk = Function.update (fun k => ([] : List (M.Γ k))) M.k₁ xs := by
  funext k
  by_cases h : k = M.k₁
  · subst k; simp [haltList]
  · simp [haltList,h]

lemma translate_machine (M : FinTM2) {I L S : Type} [DecidableEq I] {B : I → Type}
    (i : M.K → I) (hi : Function.Injective i) (e : ∀ k, M.Γ k ≃ B (i k))
    (label : M.Λ → L) (exit : Option L)
    (put : M.σ → S) (get : S → M.σ) (read : ∀ x, get (put x) = x) :
    ∃ p : M.Λ → TM2.Stmt B L S,
      ∀ q : L → TM2.Stmt B L S, (∀ l, q (label l) = p l) →
      ∀ xs ys t, TM2OutputsInTime M xs (some ys) t →
        Nonempty (EvalsToInTime (TM2.step q)
          ⟨some (label M.main),put M.initialState,
            Function.update (fun _ => []) (i M.k₀) (xs.map (e M.k₀))⟩
          (some ⟨exit,put M.initialState,
            Function.update (fun _ => []) (i M.k₁) (ys.map (e M.k₁))⟩) t) := by
  obtain ⟨P,hit,miss,upd⟩ := packed_stacks i hi e
  have empty : P (fun _ => []) = fun _ => [] := by
    funext j
    by_cases h : ∃ k, i k = j
    · obtain ⟨k,rfl⟩ := h
      rw [hit]
      rfl
    · exact miss _ _ (not_exists.mp h)
  choose p hp using fun l => translate_stmt M i e label exit put get read P hit upd (M.m l)
  refine ⟨p,?_⟩
  intro q hq xs ys t h
  let F : M.Cfg → TM2.Cfg B L S := fun c =>
    ⟨c.l.elim exit (fun l => some (label l)),put c.var,P c.stk⟩
  have step : ∀ u v, M.step u = some v → TM2.step q (F u) = some (F v) := by
    rintro ⟨_|l,x,s⟩ v hv
    · contradiction
    · have eq : TM2.stepAux (M.m l) x s = v := Option.some.inj hv
      subst v
      change some (TM2.stepAux (q (label l)) (put x) (P s)) = _
      rw [hq,hp]
  have hrun := simulate_success _ _ F step (initList M xs) (haltList M ys) h.steps h.evals_in_steps
  have st : F (initList M xs) =
      ⟨some (label M.main),put M.initialState,
        Function.update (fun _ => []) (i M.k₀) (xs.map (e M.k₀))⟩ := by
    unfold F
    rw [singleton_init,upd,empty]
    rfl
  have fn : F (haltList M ys) =
      ⟨exit,put M.initialState,Function.update (fun _ => []) (i M.k₁) (ys.map (e M.k₁))⟩ := by
    unfold F
    rw [singleton_halt,upd,empty]
    rfl
  rw [st,fn] at hrun
  exact ⟨⟨⟨h.steps,hrun⟩,h.steps_le_m⟩⟩

lemma shared_input (M N : FinTM2) (bridge : N.Γ N.k₀ ≃ M.Γ M.k₁) :
    let B : M.K ⊕ N.K → Type := Sum.elim M.Γ N.Γ
    ∃ (i : N.K → M.K ⊕ N.K) (_ : Function.Injective i) (e : ∀ k, N.Γ k ≃ B (i k)),
      ∀ ys : List (N.Γ N.k₀),
        Function.update (fun j => ([] : List (B j))) (i N.k₀) (ys.map (e N.k₀)) =
        Function.update (fun j => ([] : List (B j))) (Sum.inl M.k₁) (ys.map bridge) := by
  intro B
  let i : N.K → M.K ⊕ N.K := fun k => if k = N.k₀ then .inl M.k₁ else .inr k
  have hi : Function.Injective i := by
    intro x y eq
    by_cases hx : x = N.k₀ <;> by_cases hy : y = N.k₀ <;> simp_all [i]
  have make (k : N.K) : ∃ u : N.Γ k ≃ B (i k), ∀ h : k = N.k₀, ∀ xs : List (N.Γ k),
      Function.update (fun j => ([] : List (B j))) (i k) (xs.map u) =
      Function.update (fun j => ([] : List (B j))) (Sum.inl M.k₁)
        ((h ▸ xs : List (N.Γ N.k₀)).map bridge) := by
    by_cases hk : k = N.k₀
    · subst k
      have hit : i N.k₀ = .inl M.k₁ := if_pos rfl
      rw [hit]
      exact ⟨bridge,fun _ _ => rfl⟩
    · have miss : i k = .inr k := if_neg hk
      rw [miss]
      exact ⟨Equiv.refl _,fun h => (hk h).elim⟩
  choose e he using make
  exact ⟨i,hi,e,he _ rfl⟩

/-- There is no copying overhead. The machines run for the sum of their
times, even if the second machine uses its input stack for output. -/
lemma merge_machines (M N : FinTM2) (bridge : N.Γ N.k₀ ≃ M.Γ M.k₁) :
    ∃ (R : FinTM2) (u : M.Γ M.k₀ ≃ R.Γ R.k₀) (v : N.Γ N.k₁ ≃ R.Γ R.k₁),
      ∀ (xs : List (M.Γ M.k₀)) (ys : List (N.Γ N.k₀)) (zs : List (N.Γ N.k₁)) (t w : ℕ),
        TM2OutputsInTime M xs (some (ys.map bridge)) t →
        TM2OutputsInTime N ys (some zs) w →
        Nonempty (TM2OutputsInTime R (xs.map u) (some (zs.map v)) (w+t)) := by
  let B : M.K ⊕ N.K → Type := Sum.elim M.Γ N.Γ
  obtain ⟨i,hi,e,he⟩ := shared_input M N bridge
  let left (k : M.K) : M.Γ k ≃ B (.inl k) := Equiv.refl _
  obtain ⟨p,hp⟩ := translate_machine M (B:=B) Sum.inl Sum.inl_injective left
    (Sum.inl : M.Λ → M.Λ ⊕ N.Λ) (some (.inr N.main))
    (fun x => (x,N.initialState)) Prod.fst (fun _ => rfl)
  obtain ⟨q,hq⟩ := translate_machine N (B:=B) i hi e
    (Sum.inr : N.Λ → M.Λ ⊕ N.Λ) none
    (fun x => (M.initialState,x)) Prod.snd (fun _ => rfl)
  let prog := Sum.elim p q
  let _ := M.kFin
  let _ := N.kFin
  let _ := M.ΛFin
  let _ := N.ΛFin
  let _ := M.σFin
  let _ := N.σFin
  let R : FinTM2 :=
    { K := M.K ⊕ N.K
      k₀ := .inl M.k₀
      k₁ := i N.k₁
      Γ := B
      Λ := M.Λ ⊕ N.Λ
      main := .inl M.main
      σ := M.σ × N.σ
      initialState := (M.initialState,N.initialState)
      Γk₀Fin := M.Γk₀Fin
      m := prog }
  refine ⟨R,left M.k₀,e N.k₁,?_⟩
  intro xs ys zs t w hx hy
  obtain ⟨l⟩ := hp prog (fun _ => rfl) _ _ _ hx
  obtain ⟨r⟩ := hq prog (fun _ => rfl) _ _ _ hy
  have done (ws : List (M.Γ M.k₁)) : ws.map (left M.k₁) = ws := by
    change ws.map id = ws
    exact List.map_id _
  erw [done,← he ys] at l
  let h := EvalsToInTime.trans _ _ _ _ _ _ l r
  have st (a : List (R.Γ R.k₀)) : initList R a =
      ⟨some R.main,R.initialState,Function.update (fun _ => []) R.k₀ a⟩ := by
    rw [← singleton_init]
    rfl
  have fn (a : List (R.Γ R.k₁)) : haltList R a =
      ⟨none,R.initialState,Function.update (fun _ => []) R.k₁ a⟩ := by
    rw [← singleton_halt]
    rfl
  change Nonempty (EvalsToInTime R.step (initList R _) (some (haltList R _)) _)
  rw [st,fn]
  exact ⟨h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/PolyTime.isPolyTime_primeFactorsList.R1.H2.lean#L1341-L1429 (via LTS Wiki)
-- Use existential per-statement bounds so the syntax has no auxiliary definitions.
lemma local_rate {K L S : Type} [DecidableEq K] {Γ : K → Type} (q : TM2.Stmt Γ L S) :
    ∃ c : ℕ, ∀ (v : S) (s : ∀ k, List (Γ k)) (j : K),
      ((TM2.stepAux q v s).stk j).length ≤ (s j).length + c := by
  induction q with
  | halt | goto => exact ⟨0,fun _ _ _ => le_rfl⟩
  | load f q ih =>
    obtain ⟨c,h⟩ := ih
    exact ⟨c,fun v s j => h _ _ _⟩
  | peek k f q ih =>
    obtain ⟨c,h⟩ := ih
    exact ⟨c,fun v s j => h _ _ _⟩
  | push k f q ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c+1,?_⟩
    intro v s j
    have H := h v (Function.update s k (f v :: s k)) j
    rw [TM2.stepAux]
    by_cases he : j = k
    · subst j
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H
    · rw [Function.update_of_ne he] at H
      exact H.trans (Nat.add_le_add_left (Nat.le_succ c) _)
  | pop k f q ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c,?_⟩
    intro v s j
    rw [TM2.stepAux]
    apply (h _ _ _).trans
    apply Nat.add_le_add_right
    by_cases he : j = k
    · subst j; simp
    · rw [Function.update_of_ne he]
  | branch f q r ih ir =>
    obtain ⟨c,h⟩ := ih
    obtain ⟨d,k⟩ := ir
    refine ⟨max c d,?_⟩
    intro v s j
    rw [TM2.stepAux]
    cases f v
    · exact (k v s j).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (h v s j).trans (Nat.add_le_add_left (le_max_left _ _) _)

lemma output_length_le (M : FinTM2) : ∃ c : ℕ,
    ∀ (xs : List (M.Γ M.k₀)) (ys : List (M.Γ M.k₁)) (t : ℕ),
      TM2OutputsInTime M xs (some ys) t → ys.length ≤ xs.length + t * c := by
  let _ := M.ΛFin
  choose cost bound using fun l => local_rate (M.m l)
  let rate := Finset.univ.sup cost
  let len := fun x : Option M.Cfg => x.elim 0 (fun c => (c.stk M.k₁).length)
  have inc (x : Option M.Cfg) : len ((flip bind M.step) x) ≤ len x + rate := by
    rcases x with _|⟨_|l,v,s⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (bound l v s M.k₁).trans
        (Nat.add_le_add_left (Finset.le_sup (f:=cost) (Finset.mem_univ l)) _)
  have allsteps (n : ℕ) (x : Option M.Cfg) :
      len ((flip bind M.step)^[n] x) ≤ len x + n * rate := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
      exact (inc _).trans (Nat.add_le_add_right ih _)
  refine ⟨rate,?_⟩
  intro xs ys t run
  have h := allsteps run.steps (some (initList M xs))
  rw [run.evals_in_steps] at h
  have start (k : M.K) : ((initList M xs).stk k).length ≤ xs.length := by
    by_cases eq : k = M.k₀
    · subst k; simp [initList]
    · simp [initList,eq]
  change ((haltList M ys).stk M.k₁).length ≤ ((initList M xs).stk M.k₁).length + _ at h
  simpa [haltList] using h.trans (Nat.add_le_add (start M.k₁) (Nat.mul_le_mul_right rate run.steps_le_m))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/PolyTime.isPolyTime_primeFactorsList.R1.H2.lean#L2560-L2565 (via LTS Wiki)
lemma eval_le_eval (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) :
    p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial k c =>
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/PolyTime.isPolyTime_primeFactorsList.R1.H2.lean#L2569-L2607 (via LTS Wiki)
-- Share the output stack directly and use the sum of the two clocks.
lemma compose_witnesses {α β γ A B C : Type}
    {ea : α → List A} {eb : β → List B} {ec : γ → List C} {f : α → β} {g : β → γ}
    (F : TM2ComputableInPolyTime ea eb f) (G : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  let bridge := G.inputAlphabet.trans F.outputAlphabet.symm
  obtain ⟨R,u,v,run⟩ := merge_machines F.tm G.tm bridge
  obtain ⟨rate,hr⟩ := output_length_le F.tm
  let bound := Polynomial.X + F.time * Polynomial.C rate
  refine ⟨{ tm := R
            inputAlphabet := u.symm.trans F.inputAlphabet
            outputAlphabet := v.symm.trans G.outputAlphabet
            time := G.time.comp bound + F.time
            outputsFun := fun x => Classical.choice ?_ }⟩
  let xs := (ea x).map F.inputAlphabet.invFun
  let ys := (eb (f x)).map G.inputAlphabet.invFun
  let zs := (ec (g (f x))).map G.outputAlphabet.invFun
  have he : ys.map bridge = (eb (f x)).map F.outputAlphabet.invFun := by
    simp [ys,bridge,List.map_map,Function.comp_def,Equiv.invFun_as_coe]
  have hx : TM2OutputsInTime F.tm xs (some (ys.map bridge)) (F.time.eval (ea x).length) := by
    rw [he]
    exact F.outputsFun x
  have hy : TM2OutputsInTime G.tm ys (some zs) (G.time.eval (eb (f x)).length) :=
    G.outputsFun (f x)
  have le : (eb (f x)).length ≤ bound.eval (ea x).length := by
    simpa [bound,xs,ys] using hr _ _ _ hx
  obtain ⟨h⟩ := run _ _ _ _ _ hx hy
  have map {U V W : Type} (a : U ≃ V) (b : U ≃ W) (z : List W) :
      z.map (a.symm.trans b).invFun = (z.map b.invFun).map a := by
    rw [List.map_map]
    rfl
  rw [map u F.inputAlphabet,map v G.outputAlphabet]
  refine ⟨⟨⟨h.steps,h.evals_in_steps⟩,h.steps_le_m.trans ?_⟩⟩
  rw [Polynomial.eval_add,Polynomial.eval_comp]
  exact Nat.add_le_add_right (eval_le_eval G.time le) _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69d8eff410b96f1d58659c853b6a2210874b6a59/proofs/wpc-graph-isomorphism-in-p.R1.H1.lean#L255-L299
lemma input_length (p : FiniteGraph × FiniteGraph) :
    p.1.n + p.2.n + 2 ≤ (encodeGraphPair p).length := by
  have framing (bits : List Bool) : (delimit bits).length = 2 * bits.length + 1 := by
    induction bits with
    | nil => rfl
    | cons b t ih => simp only [delimit,List.length_cons,ih]; omega
  have rows {α β : Type} (l : List α) (f : α → List β) (n : ℕ) (h : ∀ u, (f u).length = n) :
      (l.flatMap f).length = l.length * n := by
    induction l with
    | nil => simp
    | cons u l ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]
  have size (g : FiniteGraph) : (adjBits g).length = g.n * g.n := by
    unfold adjBits
    rw [rows (n:=g.n)]
    · simp
    · simp
  simp only [encodeGraphPair,encodeGraph,List.length_append,framing,size]
  have sq (n : ℕ) : n ≤ n*n := Nat.le_mul_self _
  have := sq p.1.n
  have := sq p.2.n
  omega

lemma size_bound (p : FiniteGraph × FiniteGraph) (d : ℕ) :
    let r := 2 * (p.1.n + p.2.n + 2)^d
    r*(p.1.n+1) + r*(p.2.n+1) ≤
      (Polynomial.C 2 * Polynomial.X^(d+1) : Polynomial ℕ).eval (encodeGraphPair p).length := by
  intro r
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (input_length p) (d+1)))
  unfold r
  rw [pow_succ]
  exact le_of_eq (by ring)

/-! ## From the two matrix words to a single graph encoding -/

lemma cross_bits {n m r : ℕ} (A : SimpleGraph (Fin n)) (B : SimpleGraph (Fin m))
    (a : Fin n → Fin n → Bool) (b : Fin m → Fin m → Bool)
    (ha : ∀ i j, a i j = true ↔ A.Adj i j) (hb : ∀ i j, b i j = true ↔ B.Adj i j) :
    let X := (Aᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ
    let Y := (Bᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ
    let E := (⊥ : SimpleGraph (Fin r))
    let G := ((E □ X) ⊕g (E □ Y))ᶜ
  let block (s : ℕ) (D : Fin s → Fin s → Bool)
      (x y : Fin r × (Fin s ⊕ Unit)) : Bool :=
    if x.1 = y.1 then
      Sum.elim (fun i => Sum.elim (fun j => decide (i ≠ j) && !(D i j))
        (fun _ => false) y.2) (fun _ => false) x.2
    else true
    ∀ x y : (Fin r × (Fin n ⊕ Unit)) ⊕ (Fin r × (Fin m ⊕ Unit)),
      Sum.elim (fun u => Sum.elim (block n a u) (fun _ => true) y)
        (fun u => Sum.elim (fun _ => true) (block m b u) y) x = true ↔ G.Adj x y := by
  intro X Y E G block
  rintro (x|x) (y|y)
  · simpa only [Sum.elim_inl,G,SimpleGraph.compl_adj,Sum.inl.injEq,ne_eq,
      SimpleGraph.sum_adj_inl] using bit_rule A a ha x y
  · simp [G]
  · simp [G]
  · simpa only [Sum.elim_inr,G,SimpleGraph.compl_adj,Sum.inr.injEq,ne_eq,
      SimpleGraph.sum_adj_inr] using bit_rule B b hb x y

lemma input_bits (g : FiniteGraph) :
  let pack (n : ℕ) (M : Fin n → Fin n → Bool) :=
    delimit (Computability.encodeNat n) ++
      (List.finRange n).flatMap (fun i => (List.finRange n).map (M i))
    ∃ a : Fin g.n → Fin g.n → Bool, (∀ i j, a i j = true ↔ g.graph.Adj i j) ∧
      encodeGraph g = pack g.n a := by
  classical
  intro pack
  refine ⟨fun i j => decide (g.graph.Adj i j),?_,rfl⟩
  intros; simp

lemma output_bits (g : FiniteGraph) (a : Fin g.n → Fin g.n → Bool)
    (ha : ∀ i j, a i j = true ↔ g.graph.Adj i j) :
    encodeGraph g = delimit (Computability.encodeNat g.n) ++
      (List.finRange g.n).flatMap (fun i => (List.finRange g.n).map (a i)) := by
  obtain ⟨b,hb,eq⟩ := input_bits g
  have e : b = a := by
    funext i j
    exact Bool.eq_iff_iff.mpr ((hb i j).trans (ha i j).symm)
  subst b
  exact eq

lemma transform (h : H1) (d : ℕ) :
    ∃ f : FiniteGraph × FiniteGraph → FiniteGraph,
      Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeGraph f) ∧
      ∀ p, let g := f p
           let r := 2 * (p.1.n + p.2.n + 2) ^ d
           let X := (p.1.graphᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ
           let Y := (p.2.graphᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ
           let E := (⊥ : SimpleGraph (Fin r))
           let G := ((E □ X) ⊕g (E □ Y))ᶜ
           ∃ ix : Fin g.n ≃ (Fin r × (Fin p.1.n ⊕ Unit)) ⊕ (Fin r × (Fin p.2.n ⊕ Unit)),
             g.graph = SimpleGraph.comap ix G ∧ g.n = r*(p.1.n+1)+r*(p.2.n+1) := by
  obtain ⟨M,q,ht⟩ := h d
  let side (r s : ℕ) : Fin (r*(s+1)) ≃ Fin r × (Fin s ⊕ Unit) :=
    finProdFinEquiv.symm.trans
      (Equiv.prodCongr (Equiv.refl _) (finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)))
  let f (p : FiniteGraph × FiniteGraph) : FiniteGraph :=
    let n := p.1.n
    let m := p.2.n
    let r := 2 * (n + m + 2)^d
    let X := (p.1.graphᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ
    let Y := (p.2.graphᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ
    let E := (⊥ : SimpleGraph (Fin r))
    let ix := finSumFinEquiv.symm.trans (Equiv.sumCongr (side r n) (side r m))
    ⟨r*(n+1)+r*(m+1),SimpleGraph.comap ix ((E □ X) ⊕g (E □ Y))ᶜ⟩
  let size : Polynomial ℕ := Polynomial.C 2 * Polynomial.X^(d+1)
  refine ⟨f,⟨⟨M,q.comp size,fun p => Classical.choice ?_⟩⟩,?_⟩
  · obtain ⟨a,ha,hA⟩ := input_bits p.1
    obtain ⟨b,hb,hB⟩ := input_bits p.2
    let r := 2 * (p.1.n + p.2.n + 2)^d
    let ix := finSumFinEquiv.symm.trans (Equiv.sumCongr (side r p.1.n) (side r p.2.n))
    obtain ⟨hM⟩ := ht p.1.n p.2.n a b
    have out := output_bits (f p) _ (fun x y =>
      cross_bits p.1.graph p.2.graph a b ha hb (ix x) (ix y))
    have time := eval_le_eval q (size_bound p d)
    rw [Polynomial.eval_comp]
    refine ⟨⟨⟨hM.steps,?_⟩,hM.steps_le_m.trans time⟩⟩
    unfold encodeGraphPair
    rw [hA,hB,out]
    exact hM.evals_in_steps
  · intro p
    let r := 2 * (p.1.n + p.2.n + 2)^d
    exact ⟨finSumFinEquiv.symm.trans (Equiv.sumCongr (side r p.1.n) (side r p.2.n)),rfl,rfl⟩

/-! ## The reduction -/

lemma decode_instance {n m d : ℕ} (A : SimpleGraph (Fin n)) (B : SimpleGraph (Fin m))
    (g : FiniteGraph) (a : FiniteGraph → Bool)
    (h : (∀ x, ∃ s : Set (Fin g.n), x ∈ s ∧ (Nat.card s)^d ≤ g.n ∧
        (∀ i ∈ s, ∀ j ∉ s, g.graph.Adj i j) ∧
        (∃ c ∈ s, ∀ y ∈ s, ¬ g.graph.Adj c y)) →
      (∃ e : g.graph ≃g g.graph, ∀ v, e (e v) = v ∧ g.graph.Adj v (e v)) →
      (a g = true ↔ ¬ IsSquare (Nat.card (g.graph ≃g g.graph)))) :
    let r := 2*(n+m+2)^d
    let X := (Aᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ
    let Y := (Bᶜ ⊕g (⊥ : SimpleGraph Unit))ᶜ
    let E := (⊥ : SimpleGraph (Fin r))
    let G := ((E □ X) ⊕g (E □ Y))ᶜ
    ∀ ix : Fin g.n ≃ (Fin r × (Fin n ⊕ Unit)) ⊕ (Fin r × (Fin m ⊕ Unit)),
      g.graph = SimpleGraph.comap ix G → g.n = r*(n+1)+r*(m+1) →
      (a g = true ↔ Nonempty (A ≃g B)) := by
  rcases g with ⟨N,D⟩
  intro r X Y E G ix hg hn
  change Fin N ≃ (Fin r × (Fin n ⊕ Unit)) ⊕ (Fin r × (Fin m ⊕ Unit)) at ix
  change D = SimpleGraph.comap ix G at hg
  change N = r*(n+1)+r*(m+1) at hn
  subst N
  subst D
  have shape := promised_index (d:=d) A B ix
  have size : 0 < Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have ev : Even (Fintype.card (Fin r)) := by
    rw [Fintype.card_fin]
    exact even_two_mul _
  apply (h shape.1 shape.2).trans
  change ¬ IsSquare (Nat.card (SimpleGraph.comap ix G ≃g SimpleGraph.comap ix G)) ↔ _
  rw [aut_count (SimpleGraph.Iso.comap ix G)]
  exact replicated_test A B ev size

theorem main : H1 → H2 → type_of% @OMA.S_wpc_graph_isomorphism_in_p.main := by
  classical
  rintro ht ⟨d,_,a,⟨M⟩,ha⟩
  obtain ⟨f,⟨F⟩,hf⟩ := transform ht d
  have e : a ∘ f = isIsomorphic := by
    funext p
    obtain ⟨ix,hg,hn⟩ := hf p
    apply Bool.eq_iff_iff.mpr
    change a (f p) = true ↔ isIsomorphic p = true
    rw [decode_instance (d:=d) p.1.graph p.2.graph (f p) a (ha (f p)) ix hg hn]
    simp [isIsomorphic]
  rw [← e]
  exact compose_witnesses F M

end OMA.R_wpc_graph_isomorphism_in_p_R2
