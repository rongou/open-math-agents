import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1

/-!
# A reduction for exponents strictly between 4/3 and 3/2

First minimize the number of vertices among connected witnesses of minimum
degree two. Two independent obstructions then apply.

* A graph embeddable in both edge amalgams of two smaller witnesses cannot
  be minimal. We sample two-colorings of the vertices, forcing the marked edge
  of one copy to be the only two vertices it shares with the other.
* Three-edge theta graphs have extremal number O(n^(4/3)). The proof counts
  paths in a high-minimum-degree subgraph. At each step we avoid one small
  blocking set, ensuring bounded multiplicity on every two-edge segment.
  This is the length-three case of the Faudree–Simonovits theta bound.

The deletion estimate from Erdős 713(ii), reduction R2, further gives a
strict density constraint on every subgraph unless the exponent is already
rational. The remaining cases distinguish presence of a six-cycle.
-/

-- Reduction Erdos713.erdos_713.parts.ii.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos713.erdos_713.parts.ii.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @Eloitor

namespace OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph Finset Filter Asymptotics
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos713.erdos_713.parts.ii.R2.lean#L43-L64 (via LTS Wiki)
-- Adapted to prescribe a separate color at every vertex.
lemma pin_count {V : Type} [Fintype V] (T : Finset V) (z : V → Fin 2) :
    (univ.filter fun f : V → Fin 2 => ∀ v ∈ T, f v = z v).card =
      2 ^ (Fintype.card V - T.card) := by
  let opts (v : V) : Finset (Fin 2) := if v ∈ T then {z v} else univ
  have hf : (univ.filter fun f : V → Fin 2 => ∀ v ∈ T, f v = z v) =
      Fintype.piFinset opts := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h v
      by_cases hv : v ∈ T
      · simpa [opts, hv] using h v hv
      · simp [opts, hv]
    · intro h v hv
      simpa [opts, hv] using h v
  rw [hf, Fintype.card_piFinset, ← Finset.card_compl]
  have hcard (v : V) : (opts v).card = if v ∈ T then 1 else 2 := by
    by_cases hv : v ∈ T <;> simp [opts, hv]
  simp only [hcard]
  simpa only [mem_compl, ite_not, Finset.prod_const] using
    Finset.prod_ite_mem_eq Tᶜ (fun _ => (2 : ℕ))

/-- An edge event that can be forced by prescribing at most r vertex colors
occurs on a fraction at least 2^(-r) of all colorings. -/
lemma sample_bound {V I : Type} [Fintype V] (S : Finset I) (r m : ℕ)
    (P : I → (V → Fin 2) → Prop) [∀ i c, Decidable (P i c)]
    (force : ∀ i ∈ S, ∃ (T : Finset V) (z : V → Fin 2), T.card ≤ r ∧
      ∀ c : V → Fin 2, (∀ v ∈ T, c v = z v) → P i c)
    (cap : ∀ c, (S.filter fun i => P i c).card ≤ m) :
    S.card ≤ 2 ^ r * m := by
  let C := (univ : Finset (V → Fin 2))
  have hc : C.card = 2 ^ Fintype.card V := by simp [C]
  have hl : ∀ i ∈ S, C.card ≤ 2 ^ r * (C.filter (P i)).card := by
    intro i hi
    obtain ⟨T, z, ht, h⟩ := force i hi
    have le : 2 ^ (Fintype.card V - T.card) ≤ (C.filter (P i)).card := by
      rw [← pin_count T z]
      exact card_le_card (monotone_filter_right _ (fun c _ hc' => h c hc'))
    rw [hc]
    refine le_trans ?_ (Nat.mul_le_mul_left _ le)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have sw : (∑ i ∈ S, (C.filter (P i)).card) =
      ∑ c ∈ C, (S.filter fun i => P i c).card := by
    simp only [card_filter]
    exact sum_comm
  apply Nat.le_of_mul_le_mul_left _ (show 0 < C.card by rw [hc]; positivity)
  calc
    C.card * S.card = ∑ _i ∈ S, C.card := by simp [mul_comm]
    _ ≤ ∑ i ∈ S, 2 ^ r * (C.filter (P i)).card := sum_le_sum hl
    _ = 2 ^ r * ∑ c ∈ C, (S.filter fun i => P i c).card := by rw [← mul_sum, sw]
    _ ≤ 2 ^ r * ∑ _c ∈ C, m := Nat.mul_le_mul_left _ (sum_le_sum fun c _ => cap c)
    _ = C.card * (2 ^ r * m) := by simp [mul_left_comm]

set_option maxHeartbeats 400000 in
lemma colored_free {q r s' : ℕ} (G : SimpleGraph (Fin q))
    (A : SimpleGraph (Fin r)) (B : SimpleGraph (Fin s'))
    (a b : Fin r) (u v : Fin s') (huv : B.Adj u v)
    (hB : ∀ i, ∃ j, B.Adj i j)
    (glue : ∀ (n : ℕ) (X : SimpleGraph (Fin n)) (f : A.Copy X) (g : B.Copy X),
      s(f a, f b) = s(g u, g v) →
      (∀ i j, f i = g j → i = a ∨ i = b) → G ⊑ X)
    (n : ℕ) (X : SimpleGraph (Fin n)) (hx : G.Free X) (c : Fin n → Fin 2) :
    B.Free (X.deleteEdges {e | ¬ ∃ f : A.Copy X, s(f a, f b) = e ∧
      ∀ i, c (f i) = if i = a ∨ i = b then 1 else 0}) := by
  let P := fun (e : Sym2 (Fin n)) (c : Fin n → Fin 2) =>
    ∃ f : A.Copy X, s(f a, f b) = e ∧
      ∀ i, c (f i) = if i = a ∨ i = b then 1 else 0
  let Y := X.deleteEdges {e | ¬ P e c}
  rintro ⟨g⟩
  have per : ∀ i j, B.Adj i j → P s(g i, g j) c := by
    intro i j h
    exact not_not.mp (deleteEdges_adj.mp
      (show (X.deleteEdges {e | ¬ P e c}).Adj (g i) (g j) from g.toHom.map_rel' h)).2
  have one : ∀ i, c (g i) = 1 := by
    intro i
    obtain ⟨j, h⟩ := hB i
    obtain ⟨f, he, hf⟩ := per i j h
    rcases Sym2.eq_iff.mp he with h' | h'
    · rw [← h'.1, hf, if_pos (Or.inl rfl)]
    · rw [← h'.2, hf, if_pos (Or.inr rfl)]
  obtain ⟨f, he, hf⟩ := per u v huv
  apply hx (glue n X f ((Copy.ofLE Y X (X.deleteEdges_le _)).comp g) he ?_)
  intro i j hij
  change f i = g j at hij
  by_contra hn
  have h := hf i
  rw [hij, one, if_neg hn] at h
  exact one_ne_zero h

/- If G embeds into both ways to glue A to B along their marked edges,
then its extremal number is controlled by those of A and B. In particular,
a symmetry of A that reverses its marked edge makes one gluing suffice. -/
set_option maxHeartbeats 400000 in
lemma edge_glue_bound {q r s' : ℕ} (G : SimpleGraph (Fin q))
    (A : SimpleGraph (Fin r)) (B : SimpleGraph (Fin s'))
    (a b : Fin r) (u v : Fin s') (hab : A.Adj a b) (huv : B.Adj u v)
    (hB : ∀ i, ∃ j, B.Adj i j)
    (glue : ∀ (n : ℕ) (X : SimpleGraph (Fin n)) (f : A.Copy X) (g : B.Copy X),
      s(f a, f b) = s(g u, g v) →
      (∀ i j, f i = g j → i = a ∨ i = b) → G ⊑ X)
    (n : ℕ) :
    extremalNumber n G ≤ extremalNumber n A + 2 ^ r * extremalNumber n B := by
  apply Finset.sup_le
  intro X hx'
  have hx : G.Free X := (mem_filter.mp hx').2
  change X.edgeFinset.card ≤ _
  let Q : Sym2 (Fin n) → Prop := fun e => ∃ f : A.Copy X, s(f a, f b) = e
  let S := X.edgeFinset.filter Q
  have rest : (X.edgeFinset.filter fun e => ¬ Q e).card ≤ extremalNumber n A := by
    let Y := X.deleteEdges {e | Q e}
    have hy : A.Free Y := by
      rintro ⟨f⟩
      have hh := deleteEdges_adj.mp (show (X.deleteEdges {e | Q e}).Adj (f a) (f b)
        from f.toHom.map_rel' hab)
      exact hh.2 ⟨(Copy.ofLE Y X (X.deleteEdges_le _)).comp f, rfl⟩
    have hc : Y.edgeFinset = X.edgeFinset.filter fun e => ¬ Q e := by
      ext e
      simp only [mem_edgeFinset, Y, edgeSet_deleteEdges, Set.mem_sdiff,
        Set.mem_ofPred_eq, mem_filter]
    rw [← hc]
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hy
  let P := fun (e : Sym2 (Fin n)) (c : Fin n → Fin 2) =>
    ∃ f : A.Copy X, s(f a, f b) = e ∧
      ∀ i, c (f i) = if i = a ∨ i = b then 1 else 0
  have force : ∀ e ∈ S, ∃ (T : Finset (Fin n)) (z : Fin n → Fin 2), T.card ≤ r ∧
      ∀ c : Fin n → Fin 2, (∀ w ∈ T, c w = z w) → P e c := by
    intro e he
    obtain ⟨f, rfl⟩ := (mem_filter.mp he).2
    refine ⟨univ.image f, (fun w => if w = f a ∨ w = f b then 1 else 0),
      card_image_le.trans (by simp), fun c h => ⟨f, rfl, fun i => ?_⟩⟩
    have hi : ∀ i j, f i = f j ↔ i = j := fun _ _ => ⟨fun h => f.injective h, congrArg f⟩
    rw [h (f i) (mem_image_of_mem f (mem_univ i))]
    simp only [hi]
  have cap : ∀ c, (S.filter fun e => P e c).card ≤ extremalNumber n B := by
    intro c
    let Y := X.deleteEdges {e | ¬ P e c}
    have hy : B.Free Y := colored_free G A B a b u v huv hB glue n X hx c
    have sub : (S.filter fun e => P e c) ⊆ Y.edgeFinset := by
      intro e he
      simp only [Y, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_ofPred_eq, not_not]
      exact ⟨mem_edgeFinset.mp (mem_filter.mp (mem_filter.mp he).1).1,
        (mem_filter.mp he).2⟩
    exact (card_le_card sub).trans (by simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hy)
  have size : S.card ≤ 2 ^ r * extremalNumber n B := sample_bound S r (extremalNumber n B) P force cap
  have split : S.card + (X.edgeFinset.filter fun e => ¬ Q e).card = X.edgeFinset.card :=
    card_filter_add_card_filter_not Q
  rw [← split, add_comm S.card]
  exact Nat.add_le_add rest size

/-- Greedy selection of disjoint interiors from a pair with no small blocker. -/
lemma many_paths {V : Type} (X : SimpleGraph V) (x y : V) (t : ℕ) (D : Finset V)
    (rich : ∀ S : Finset V, D ⊆ S → S.card ≤ D.card + 2*t →
      ∃ a b, X.Adj x a ∧ X.Adj a b ∧ X.Adj b y ∧ a ∉ S ∧ b ∉ S) :
    ∃ f : Fin t → Bool → V,
      (∀ i, X.Adj x (f i false) ∧ X.Adj (f i false) (f i true) ∧ X.Adj (f i true) y) ∧
      (∀ i c, f i c ∉ D) ∧ (∀ i j c d, f i c = f j d → i = j ∧ c = d) := by
  induction t generalizing D with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ t ih =>
    obtain ⟨a, b, ha, hab, hb, na, nb⟩ := rich D (by rfl) (by omega)
    let T := insert a (insert b D)
    have sub : D ⊆ T := fun i hi => mem_insert_of_mem (mem_insert_of_mem hi)
    have sz : T.card ≤ D.card + 2 := by
      exact (card_insert_le _ _).trans (by have := card_insert_le b D; omega)
    obtain ⟨f, hf, nf, inj⟩ := ih T (fun S h k => rich S (sub.trans h) (by omega))
    let g : Bool → V := fun c => if c then b else a
    refine ⟨Fin.cons g f, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [g] using And.intro ha (And.intro hab hb)
      | succ i => simpa using hf i
    · intro i c
      cases i using Fin.cases with
      | zero => cases c <;> simp [g, na, nb]
      | succ i => simpa using (fun h => nf i c (sub h) : f i c ∉ D)
    · have hmem : ∀ c, g c ∈ T := by intro c; cases c <;> simp [g, T]
      intro i j c d he
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ] at he
      · cases c <;> cases d <;> simp_all only [g, Bool.false_eq_true, if_false, if_true,
          hab.ne, hab.ne.symm, and_self]
      · exact (nf _ _ (he ▸ hmem c)).elim
      · exact (nf _ _ (he.symm ▸ hmem d)).elim
      · obtain ⟨h, rfl⟩ := inj _ _ _ _ he
        exact ⟨congrArg Fin.succ h, rfl⟩

/-- If the t-path theta is absent, any pair admits a small set blocking
all three-edge walks. Include both endpoints to cover non-simple walks. -/
lemma blockers {V : Type} (X : SimpleGraph V) (t : ℕ)
    (free : (SimpleGraph.fromRel (fun p q : Bool ⊕ Fin t × Bool => ∃ i : Fin t,
      (p = Sum.inl false ∧ q = Sum.inr (i,false)) ∨
      (p = Sum.inr (i,false) ∧ q = Sum.inr (i,true)) ∨
      (p = Sum.inr (i,true) ∧ q = Sum.inl true))).Free X)
    (x y : V) :
    ∃ S : Finset V, S.card ≤ 2*t+2 ∧ x ∈ S ∧ y ∈ S ∧
      (x ≠ y → ∀ a b, X.Adj x a → X.Adj a b → X.Adj b y → a ∈ S ∨ b ∈ S) := by
  let D : Finset V := {x,y}
  have hd : D.card ≤ 2 := by simpa using card_insert_le x ({y} : Finset V)
  by_cases he : x = y
  · exact ⟨D, by omega, by simp [D], by simp [D], fun h => (h he).elim⟩
  by_contra hn
  have rich : ∀ S : Finset V, D ⊆ S → S.card ≤ D.card + 2*t →
      ∃ a b, X.Adj x a ∧ X.Adj a b ∧ X.Adj b y ∧ a ∉ S ∧ b ∉ S := by
    intro S h k
    by_contra hno
    apply hn
    refine ⟨S, by omega, h (by simp [D]), h (by simp [D]), fun _ a b ha hab hb => ?_⟩
    by_contra! h'
    exact hno ⟨a,b,ha,hab,hb,h'.1,h'.2⟩
  obtain ⟨f, hf, nf, inj⟩ := many_paths X x y t D rich
  let g : Bool ⊕ Fin t × Bool → V :=
    Sum.elim (fun c => if c then y else x) (fun p => f p.1 p.2)
  have ginj : Function.Injective g := by
    rintro (c | ⟨i,c⟩) (d | ⟨j,d⟩) h
    · cases c <;> cases d <;> simp [g, he, Ne.symm he] at h ⊢
    · exfalso
      apply nf j d
      cases c <;> simp [g] at h <;> simp [D, ← h]
    · exfalso
      apply nf i c
      cases d <;> simp [g] at h <;> simp [D, h]
    · obtain ⟨rfl, rfl⟩ := inj i j c d h
      rfl
  apply free
  refine ⟨⟨⟨g, ?_⟩, ginj⟩⟩
  intro p q h
  rcases h.2 with ⟨i, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
    ⟨i, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · exact (hf i).1
  · exact (hf i).2.1
  · exact (hf i).2.2
  · exact (hf i).1.symm
  · exact (hf i).2.1.symm
  · exact (hf i).2.2.symm

lemma pairs_bound {V : Type} (P : Finset (V × V)) (S : Finset V) (k : ℕ)
    (idx val : V × V → V) (hidx : ∀ p ∈ P, idx p ∈ S)
    (inj : ∀ p q, idx p = idx q → val p = val q → p = q)
    (small : ∀ p ∈ P, ∃ T : Finset V, T.card ≤ k ∧
      ∀ q ∈ P, idx q = idx p → val q ∈ T) :
    P.card ≤ S.card * k := by
  rw [card_eq_sum_card_fiberwise (f := idx) (t := S) (s := P) (fun p hp => hidx p hp)]
  suffices hh : ∀ i ∈ S, (P.filter fun p => idx p = i).card ≤ k by
    exact (sum_le_sum hh).trans (by simp)
  intro i _
  by_cases he : ∃ p ∈ P, idx p = i
  · obtain ⟨p,hp,rfl⟩ := he
    obtain ⟨T,ht,hT⟩ := small p hp
    refine le_trans (card_le_card_of_injOn val ?_ ?_) ht
    · intro q hq
      exact hT q (mem_filter.mp hq).1 (mem_filter.mp hq).2
    · intro q hq u hu
      exact inj q u ((mem_filter.mp hq).2.trans (mem_filter.mp hu).2.symm)
  · have hh : (P.filter fun p => idx p = i) = ∅ := by
      ext p
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun h => he ⟨p,h⟩
    simp [hh]

/- At each step past the first, avoid the blocker of the preceding edge.
Then each pair two steps apart has at most k common neighbors. -/
set_option maxHeartbeats 1200000 in
lemma count_paths {V : Type} [Fintype V] (X : SimpleGraph V)
    (U : Finset V) (x : V) (hx : x ∈ U) (k d : ℕ)
    (deg : ∀ a ∈ U, d + k + 1 ≤ (U.filter (X.Adj a)).card)
    (S : V → V → Finset V) (size : ∀ a b, (S a b).card ≤ k)
    (block : ∀ a b, a ≠ b → ∀ u v, X.Adj a u → X.Adj u v → X.Adj v b →
      u ∈ S a b ∨ v ∈ S a b) :
    d ^ 3 ≤ Fintype.card V * (2*k*k) := by
  let N := fun a => U.filter (X.Adj a)
  let L := fun a b => N b \ S a b
  have large : ∀ a b, b ∈ U → d + 1 ≤ (L a b).card := by
    intro a b hb
    have h : (N b).card ≤ (L a b).card + (S a b).card := card_le_card_sdiff_add_card
    have hd : d + k + 1 ≤ (N b).card := deg b hb
    have := size a b
    omega
  have common : ∀ a b c, X.Adj a b → c ∈ L a b →
      ∀ z, X.Adj a z → X.Adj z c → z ∈ S a b := by
    intro a b c hab hc z haz hzc
    obtain ⟨hn,hs⟩ := mem_sdiff.mp hc
    exact (block a b hab.ne z c haz hzc (mem_filter.mp hn).2.symm).resolve_right hs
  let P := (univ : Finset (V × V)).filter fun p => p.1 ∈ N x ∧ p.2 ∈ L x p.1
  have pm : ∀ p, p ∈ P ↔ p.1 ∈ N x ∧ p.2 ∈ L x p.1 := by simp [P]
  have low : d*d ≤ P.card := by
    have hn : d ≤ (N x).card := by exact le_trans (by omega : d ≤ d + k + 1) (deg x hx)
    rw [card_eq_sum_card_fiberwise (s := P) (t := N x) (f := Prod.fst)
      (fun p hp => ((pm p).mp hp).1)]
    calc
      d*d ≤ (N x).card * d := Nat.mul_le_mul_right _ hn
      _ = ∑ _a ∈ N x, d := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        have h := large x a (mem_filter.mp ha).1
        refine le_trans (by omega : d ≤ (L x a).card) ?_
        apply card_le_card_of_injOn (fun b => (a,b))
        · intro b hb
          exact mem_filter.mpr ⟨(pm _).mpr ⟨ha,hb⟩, rfl⟩
        · exact fun _ _ _ _ h' => (Prod.mk.inj h').2
  let E := fun p : V × V => (L p.1 p.2).erase x
  have high : ∀ y : V, (P.filter fun p => y ∈ E p).card ≤ 2*k*k := by
    intro y
    let T := P.filter fun p => y ∈ E p
    have info : ∀ p ∈ T, X.Adj x p.1 ∧ p.2 ∈ L x p.1 ∧ X.Adj p.1 p.2 ∧
        y ∈ L p.1 p.2 ∧ X.Adj p.2 y ∧ (p.1 ∈ S x y ∨ p.2 ∈ S x y) := by
      intro p hp
      obtain ⟨hp',hy⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := (pm p).mp hp'
      obtain ⟨hne,hl⟩ := mem_erase.mp hy
      have e1 : X.Adj x p.1 := (mem_filter.mp ha).2
      have e2 : X.Adj p.1 p.2 := (mem_filter.mp (mem_sdiff.mp hb).1).2
      have e3 : X.Adj p.2 y := (mem_filter.mp (mem_sdiff.mp hl).1).2
      exact ⟨e1,hb,e2,hl,e3,block x y hne.symm _ _ e1 e2 e3⟩
    have h1 : (T.filter fun p => p.1 ∈ S x y).card ≤ (S x y).card*k := by
      apply pairs_bound _ _ _ Prod.fst Prod.snd (fun _ h => (mem_filter.mp h).2)
        (fun _ _ => Prod.ext)
      intro p hp
      obtain ⟨_,_,e2,hl,_⟩ := info p (mem_filter.mp hp).1
      refine ⟨S p.1 p.2, size _ _, fun q hq eq => ?_⟩
      obtain ⟨_,_,e2',_,e3',_⟩ := info q (mem_filter.mp hq).1
      exact common _ _ _ e2 hl _ (eq ▸ e2') e3'
    have h2 : (T.filter fun p => p.1 ∉ S x y).card ≤ (S x y).card*k := by
      apply pairs_bound _ _ _ Prod.snd Prod.fst _ (fun _ _ e f => Prod.ext f e)
      · intro p hp
        obtain ⟨e1,hb,_⟩ := info p (mem_filter.mp hp).1
        refine ⟨S x p.1, size _ _, fun q hq eq => ?_⟩
        obtain ⟨e1',_,e2',_⟩ := info q (mem_filter.mp hq).1
        exact common _ _ _ e1 hb _ e1' (eq ▸ e2')
      · intro p hp
        exact (info p (mem_filter.mp hp).1).2.2.2.2.2 |>.resolve_left (mem_filter.mp hp).2
    have split := card_filter_add_card_filter_not (s := T) (fun p => p.1 ∈ S x y)
    change T.card ≤ _
    have := Nat.mul_le_mul_right k (size x y)
    rw [mul_assoc]
    omega
  have sw : (∑ p ∈ P, (E p).card) = ∑ y : V, (P.filter fun p => y ∈ E p).card := by
    simp only [card_filter]
    rw [sum_comm (s := univ)]
    simp
  calc
    d ^ 3 = d*d*d := by ring
    _ ≤ P.card*d := Nat.mul_le_mul_right _ low
    _ = ∑ _p ∈ P, d := by simp
    _ ≤ ∑ p ∈ P, (E p).card := by
      apply sum_le_sum
      intro p hp
      have hb : p.2 ∈ U := (mem_filter.mp (mem_sdiff.mp ((pm p).mp hp).2).1).1
      have h := large p.1 p.2 hb
      exact le_trans (by omega : d ≤ (L p.1 p.2).card - 1) pred_card_le_card_erase
    _ ≤ _ := by
      rw [sw]
      exact (sum_le_sum fun y _ => high y).trans (by simp)

/-- A cubic edge estimate for hosts avoiding a theta of t three-edge paths. -/
lemma theta_three_bound {n : ℕ} (X : SimpleGraph (Fin n)) (t : ℕ)
    (free : (SimpleGraph.fromRel (fun p q : Bool ⊕ Fin t × Bool => ∃ i : Fin t,
      (p = Sum.inl false ∧ q = Sum.inr (i,false)) ∨
      (p = Sum.inr (i,false) ∧ q = Sum.inr (i,true)) ∨
      (p = Sum.inr (i,true) ∧ q = Sum.inl true))).Free X)
    (hn : 1 ≤ n) :
    X.edgeFinset.card ^ 3 ≤ ((2*t+4) * (2*(2*t+2)*(2*t+2)+1)) ^ 3 * n ^ 4 := by
  let k := 2*t+2
  let d := (X.edgeFinset.card - 1) / n
  let a := max 1 (d-k)
  have he : X.edgeFinset.card ≤ (d+1) * n := by
    have := Nat.lt_mul_div_succ (X.edgeFinset.card - 1) (by omega : 0 < n)
    dsimp [d]
    rw [mul_comm]
    omega
  have ha : a ^ 3 ≤ (2*k*k+1)*n := by
    by_cases h : d ≤ k
    · have ha1 : a = 1 := by omega
      rw [ha1, one_pow, add_mul, one_mul]
      omega
    have hp : 0 < X.edgeFinset.card := by
      by_contra! hz
      have hd : d = 0 := by simp [d, Nat.eq_zero_of_le_zero hz]
      omega
    have ht : d * Fintype.card (Fin n) < X.edgeFinset.card := by
      rw [Fintype.card_fin]
      exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
    obtain ⟨U,⟨x,hx⟩,deg⟩ := E713BondySimonovits.exists_min_deg_sub X d ht
    choose S hs using blockers X t free
    have hcount := count_paths X U x hx k a (by
      intro b hb
      rw [show a + k + 1 = d + 1 by omega]
      exact deg b hb) S (fun u v => (hs u v).1)
        (fun u v => (hs u v).2.2.2)
    rw [Fintype.card_fin, mul_comm n] at hcount
    rw [add_mul, one_mul]
    omega
  have le : d+1 ≤ (2*t+4)*a := by
    have ha1 : 1 ≤ a := le_max_left _ _
    have ha2 : d-k ≤ a := le_max_right _ _
    have : k+1 ≤ (k+1)*a := Nat.le_mul_of_pos_right _ ha1
    rw [show 2*t+4 = (k+1)+1 by omega, add_mul, one_mul]
    omega
  have hpow : 2*k*k+1 ≤ (2*k*k+1)^3 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ ((2*t+4)*a*n)^3 := Nat.pow_le_pow_left (he.trans (Nat.mul_le_mul_right _ le)) _
    _ = (2*t+4)^3 * a^3 * n^3 := by ring
    _ ≤ (2*t+4)^3 * ((2*k*k+1)^3*n) * n^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ha.trans (Nat.mul_le_mul_right _ hpow)))
    _ = _ := by change _ = ((2*t+4)*(2*k*k+1))^3*n^4; ring

lemma theta_upper {q : ℕ} (G : SimpleGraph (Fin q)) (hnb : G ≠ ⊥) (t : ℕ)
    (sub : G ⊑ SimpleGraph.fromRel (fun p q : Bool ⊕ Fin t × Bool => ∃ i : Fin t,
      (p = Sum.inl false ∧ q = Sum.inr (i,false)) ∨
      (p = Sum.inr (i,false) ∧ q = Sum.inr (i,true)) ∨
      (p = Sum.inr (i,true) ∧ q = Sum.inl true))) :
    (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (4/3 : ℝ)) := by
  let K := (2*t+4)*(2*(2*t+2)*(2*t+2)+1)
  apply isBigO_iff.mpr
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have bound : (extremalNumber n G)^3 ≤ K^3 * n^4 := by
    obtain ⟨Y, _, hext⟩ := exists_isExtremal_free (V := Fin n) hnb
    obtain ⟨hy,hcard⟩ := isExtremal_free_iff.mp hext
    rw [Fintype.card_fin] at hcard
    rw [← hcard]
    have bh := theta_three_bound Y t (fun h => hy (sub.trans h)) hn
    convert! bh using 2
    congr! 2
  have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg pos.le _)]
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [mul_pow, E713FourThirds.rpow_four_thirds_cube n pos]
  exact_mod_cast bound

/- The random deletion estimate, from the second reduction of the original question. -/
namespace Deletion

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos713.erdos_713.parts.ii.R2.lean#L36-L41 (via LTS Wiki)
theorem card_edges_le_extremal_add_copyCount {V W : Type*} [Fintype V]
    (H : SimpleGraph V) (J : SimpleGraph W) (hJ : J ≠ ⊥) :
    H.edgeFinset.card ≤ extremalNumber (Fintype.card V) J + H.copyCount J := by
  apply H.le_card_edgeFinset_killCopies_add_copyCount.trans
  apply Nat.add_le_add_right
  convert! card_edgeFinset_le_extremalNumber (free_killCopies (G := H) hJ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos713.erdos_713.parts.ii.R2.lean#L43-L64 (via LTS Wiki)
theorem card_colorings_fixed {E : Type*} [Fintype E] [DecidableEq E] (k : ℕ) (z : Fin k)
    (T : Finset E) :
    (Finset.univ.filter fun f : E → Fin k => ∀ e ∈ T, f e = z).card =
      k ^ (Fintype.card E - T.card) := by
  let opts (e : E) : Finset (Fin k) := if e ∈ T then {z} else Finset.univ
  have hf : (Finset.univ.filter fun f : E → Fin k => ∀ e ∈ T, f e = z) =
      Fintype.piFinset opts := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h e
      by_cases he : e ∈ T
      · simpa [opts, he] using h e he
      · simp [opts, he]
    · intro h e he
      simpa [opts, he] using h e
  rw [hf, Fintype.card_piFinset, ← Finset.card_compl]
  have hcard (e : E) : (opts e).card = if e ∈ T then 1 else k := by
    by_cases he : e ∈ T <;> simp [opts, he]
  simp only [hcard]
  simpa only [Finset.mem_compl, ite_not, Finset.prod_const] using
    Finset.prod_ite_mem_eq Tᶜ (fun _ => k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos713.erdos_713.parts.ii.R2.lean#L66-L72 (via LTS Wiki)
theorem sum_card_filter_swap {E C : Type*}
    (S : Finset E) (T : Finset C) (P : E → C → Prop)
    [∀ e c, Decidable (P e c)] :
    (∑ e ∈ S, (T.filter (P e)).card) =
      ∑ c ∈ T, (S.filter (fun e => P e c)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos713.erdos_713.parts.ii.R2.lean#L74-L84 (via LTS Wiki)
theorem card_colorGraph {V : Type*} [Fintype V] (H : SimpleGraph V) {k : ℕ}
    (f : Sym2 V → Fin k) (z : Fin k) (G : SimpleGraph V)
    (hG : G = H.deleteEdges {e | f e ≠ z}) :
    G.edgeFinset.card = (H.edgeFinset.filter fun e => f e = z).card := by
  congr 1
  ext e
  rw [Finset.mem_filter, mem_edgeFinset, mem_edgeFinset]
  induction e using Sym2.inductionOn with
  | hf u v =>
    rw [mem_edgeSet, mem_edgeSet, hG]
    simp only [deleteEdges_adj, Set.mem_ofPred_eq, not_not]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos713.erdos_713.parts.ii.R2.lean#L86-L88 (via LTS Wiki)
theorem card_copiedEdges {V W : Type*} {H : SimpleGraph V} {J : SimpleGraph W}
    [Fintype W] (c : J.Copy H) :
    (J.edgeFinset.map c.toEmbedding.sym2Map).card = J.edgeFinset.card := Finset.card_map _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos713.erdos_713.parts.ii.R2.lean#L90-L106 (via LTS Wiki)
theorem copy_uses_color {V W : Type*} {H : SimpleGraph V} {J : SimpleGraph W}
    [Fintype W] {k : ℕ} (f : Sym2 V → Fin k) (z : Fin k) (G : SimpleGraph V)
    (hG : G = H.deleteEdges {e | f e ≠ z}) (c : J.Copy H) :
    (∀ e ∈ J.edgeFinset.map c.toEmbedding.sym2Map, f e = z) ↔
      ∀ ⦃u v⦄, J.Adj u v → G.Adj (c u) (c v) := by
  subst hG
  constructor
  · intro hc u v huv
    apply deleteEdges_adj.mpr
    refine ⟨c.toHom.map_rel' huv, ?_⟩
    exact not_not_intro (hc _ (Finset.mem_map.mpr ⟨s(u, v), by simpa using huv, rfl⟩))
  · intro hc e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    induction a using Sym2.inductionOn with
    | hf u v =>
      have huv : J.Adj u v := by simpa using ha
      exact not_not.mp (deleteEdges_adj.mp (hc huv)).2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos713.erdos_713.parts.ii.R2.lean#L108-L126 (via LTS Wiki)
theorem labelledCopyCount_colorGraph {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (J : SimpleGraph W) {k : ℕ}
    (f : Sym2 V → Fin k) (z : Fin k) (G : SimpleGraph V)
    (hG : G = H.deleteEdges {e | f e ≠ z}) :
    G.labelledCopyCount J =
      (Finset.univ.filter fun c : J.Copy H =>
        ∀ e ∈ J.edgeFinset.map c.toEmbedding.sym2Map, f e = z).card := by
  have hle : G ≤ H := hG ▸ H.deleteEdges_le _
  let incl := Copy.ofLE G H hle
  let e : J.Copy G ≃ {c : J.Copy H // ∀ e ∈ J.edgeFinset.map c.toEmbedding.sym2Map, f e = z} := {
    toFun := fun c => ⟨incl.comp c, (copy_uses_color f z G hG _).2 fun {_ _} h => c.toHom.map_rel' h⟩
    invFun := fun c => ⟨⟨c.1, fun h => (copy_uses_color f z G hG c.1).1 c.2 h⟩, c.1.injective⟩
    left_inv := fun c => Copy.ext fun _ => rfl
    right_inv := fun c => Subtype.ext (Copy.ext fun _ => rfl)
  }
  rw [labelledCopyCount, Fintype.card_congr e]
  exact Fintype.card_ofFinset
    (p := {c : J.Copy H | ∀ e ∈ J.edgeFinset.map c.toEmbedding.sym2Map, f e = z}) _
    (fun c => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos713.erdos_713.parts.ii.R2.lean#L129-L197 (via LTS Wiki)
theorem coloring_labelledCopyCount_bound {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (J : SimpleGraph W) (hJ : J ≠ ⊥) {k : ℕ} (z : Fin k) :
    k ^ (J.edgeFinset.card - 1) * H.edgeFinset.card ≤
      k ^ J.edgeFinset.card * extremalNumber (Fintype.card V) J + H.labelledCopyCount J := by
  let e := J.edgeFinset.card
  let m := Fintype.card (Sym2 V)
  let X := extremalNumber (Fintype.card V) J
  change k ^ (e - 1) * H.edgeFinset.card ≤ k ^ e * X + H.labelledCopyCount J
  have hk : 0 < k := z.pos
  obtain ⟨cg, hcg⟩ : ∃ cg : (Sym2 V → Fin k) → SimpleGraph V,
      ∀ f, cg f = H.deleteEdges {e | f e ≠ z} := ⟨_, fun _ => rfl⟩
  by_cases hcontained : J ⊑ H
  · obtain ⟨c⟩ := hcontained
    have hem : e ≤ m := by
      change J.edgeFinset.card ≤ Fintype.card (Sym2 V)
      rw [← card_copiedEdges c]
      exact Finset.card_le_univ _
    have he : 0 < e := by
      apply Finset.card_pos.mpr
      by_contra hf
      apply hJ
      apply edgeFinset_inj.mp
      rw [Finset.not_nonempty_iff_eq_empty.mp hf, edgeFinset_bot]
    have hEdge (a : Sym2 V) :
        (univ.filter fun f : Sym2 V → Fin k => f a = z).card = k ^ (m - 1) := by
      simpa using card_colorings_fixed k z {a}
    have edgesSum :
        (∑ f : Sym2 V → Fin k, (cg f).edgeFinset.card) =
          H.edgeFinset.card * k ^ (m - 1) := by
      simp_rw [fun f => card_colorGraph H f z (cg f) (hcg f)]
      rw [sum_card_filter_swap (univ : Finset (Sym2 V → Fin k)) H.edgeFinset
        (fun f a => f a = z)]
      simp [hEdge]
    have copiesSum :
        (∑ f : Sym2 V → Fin k, (cg f).labelledCopyCount J) =
          H.labelledCopyCount J * k ^ (m - e) := by
      simp_rw [fun f => labelledCopyCount_colorGraph H J f z (cg f) (hcg f)]
      rw [sum_card_filter_swap (univ : Finset (Sym2 V → Fin k))
        (univ : Finset (J.Copy H)) (fun f c => ∀ a ∈ (J.edgeFinset.map c.toEmbedding.sym2Map), f a = z)]
      simp_rw [card_colorings_fixed, card_copiedEdges]
      simp [labelledCopyCount, e, m]
    have bound (f : Sym2 V → Fin k) :
        (cg f).edgeFinset.card ≤
          X + (cg f).labelledCopyCount J :=
      (card_edges_le_extremal_add_copyCount (cg f) J hJ).trans
        (Nat.add_le_add_left (copyCount_le_labelledCopyCount ..) X)
    have summed := Finset.sum_le_sum (s := (univ : Finset (Sym2 V → Fin k))) (fun f _ => bound f)
    rw [edgesSum, Finset.sum_add_distrib, copiesSum] at summed
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin] at summed
    have hm : k ^ m = k ^ (m - e) * k ^ e := by
      rw [← pow_add]
      congr 1
      omega
    have hm1 : k ^ (m - 1) = k ^ (m - e) * k ^ (e - 1) := by
      rw [← pow_add]
      congr 1
      omega
    change H.edgeFinset.card * k ^ (m - 1) ≤
      k ^ m * X + H.labelledCopyCount J * k ^ (m - e) at summed
    rw [hm1, hm] at summed
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hk (m - e))
    calc
      k ^ (m - e) * (k ^ (e - 1) * H.edgeFinset.card) =
          H.edgeFinset.card * (k ^ (m - e) * k ^ (e - 1)) := by ac_rfl
      _ ≤ (k ^ (m - e) * k ^ e) * X + H.labelledCopyCount J * k ^ (m - e) := summed
      _ = k ^ (m - e) * (k ^ e * X + H.labelledCopyCount J) := by rw [Nat.mul_add]; ac_rfl
  · have hbound := card_edgeFinset_le_extremalNumber (show J.Free H from hcontained)
    have hpow : k ^ (e - 1) ≤ k ^ e := pow_le_pow_right₀ (by omega) (by omega)
    exact ((Nat.mul_le_mul hpow hbound).trans (Nat.le_add_right _ _))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos713.erdos_713.parts.ii.R2.lean#L202-L284 (via LTS Wiki)
theorem extremalNumber_power_subseq_lower {W : Type*} [Fintype W] (J : SimpleGraph W)
    (hJ : 2 ≤ J.edgeFinset.card) {a : ℕ} (ha : 2 ≤ a) :
    let d := J.edgeFinset.card - 1
    let x := Fintype.card W - 2
    (a : ℝ) ^ (2 * d) ≤ 64 * (a : ℝ) ^ x * (extremalNumber (a ^ d) J : ℝ) := by
  intro d x
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hv : 2 ≤ Fintype.card W := by
    by_contra! hv
    have hc := J.card_edgeFinset_le_card_choose_two
    rw [Nat.choose_eq_zero_of_lt hv] at hc
    omega
  have hvx : Fintype.card W = x + 2 := by dsimp [x]; omega
  have hne : J ≠ ⊥ := by
    intro hb
    obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < J.edgeFinset.card)
    have hmem := mem_edgeFinset.mp hb'
    simp only [hb, edgeSet_bot, Set.mem_empty_iff_false] at hmem
  let n := a ^ d
  let K := 8 * a ^ x
  have hn : 2 ≤ n := calc
    2 ≤ a := ha
    _ = a ^ (1 : ℕ) := by simp
    _ ≤ n := pow_le_pow_right₀ (by omega) hd
  let H : SimpleGraph (Fin n) := ⊤
  let E := (H.edgeFinset.card : ℝ)
  let M := (K : ℝ) ^ d
  have hE : (n : ℝ) ^ (2 : ℕ) ≤ 4 * E := by
    dsimp [E, H]
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.cast_choose_two]
    have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
      (show 0 ≤ (n : ℝ) - 2 by linarith)]
  have hCopies : H.labelledCopyCount J ≤ n ^ Fintype.card W := by
    have h := Fintype.card_le_of_injective (fun c : J.Copy H => (c : W → Fin n))
      (fun _ _ h => Copy.ext (congrFun h))
    unfold labelledCopyCount
    calc
      _ ≤ Fintype.card (W → Fin n) := by convert! h
      _ = _ := by simp
  have hCopiesR : (H.labelledCopyCount J : ℝ) ≤ (n : ℝ) ^ Fintype.card W := by
    exact_mod_cast hCopies
  have hM : 8 * (n : ℝ) ^ x ≤ M := by
    have h8 : (8 : ℝ) ≤ (8 : ℝ) ^ d := by
      calc
        (8 : ℝ) = (8 : ℝ) ^ (1 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd
    dsimp [M, K, n]
    push_cast
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm d x]
    exact mul_le_mul_of_nonneg_right h8 (by positivity)
  have hAbs : 2 * (H.labelledCopyCount J : ℝ) ≤ M * E := by
    calc
      _ ≤ 2 * (n : ℝ) ^ Fintype.card W := mul_le_mul_of_nonneg_left hCopiesR (by norm_num)
      _ = (8 * (n : ℝ) ^ x) * ((n : ℝ) ^ (2 : ℕ) / 4) := by rw [hvx, pow_add]; ring
      _ ≤ _ := mul_le_mul hM (by linarith only [hE]) (by positivity) (by positivity)
  have hK : 0 < K := by
    dsimp [K]
    exact Nat.mul_pos (by decide) (pow_pos (by omega) _)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    exact pow_pos this _
  have hfin := coloring_labelledCopyCount_bound H J hne (⟨0, hK⟩ : Fin K)
  rw [Fintype.card_fin] at hfin
  have hf : M * E ≤ M * ((K : ℝ) * (extremalNumber n J : ℝ)) + H.labelledCopyCount J := by
    rw [← mul_assoc]
    have hp : M * (K : ℝ) = (K : ℝ) ^ J.edgeFinset.card := by
      dsimp [M, d]
      rw [← pow_succ, show J.edgeFinset.card - 1 + 1 = J.edgeFinset.card by omega]
    rw [hp]
    dsimp only [M, E, d]
    norm_cast
    convert! hfin
  have hbound : E ≤ 2 * (K : ℝ) * (extremalNumber n J : ℝ) := by
    apply le_of_mul_le_mul_left _ hMpos
    nlinarith only [hf, hAbs]
  have hfinal : (n : ℝ) ^ (2 : ℕ) ≤ 8 * (K : ℝ) * (extremalNumber n J : ℝ) := by
    linarith only [hE, hbound]
  dsimp only [n, K] at hfinal
  push_cast at hfinal
  rw [← pow_mul, Nat.mul_comm d 2] at hfinal
  convert hfinal using 1
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos713.erdos_713.parts.ii.R2.lean#L288-L331 (via LTS Wiki)
theorem exponent_ge_deletion_bound {W : Type*} [Fintype W] (J : SimpleGraph W)
    (hJ : 2 ≤ J.edgeFinset.card) {α : ℝ}
    (hO : (fun n : ℕ => (extremalNumber n J : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α)) :
    ((2 : ℝ) - ((Fintype.card W - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ)) ≤ α := by
  let x := Fintype.card W - 2
  let d := J.edgeFinset.card - 1
  change 2 - (x : ℝ) / (d : ℝ) ≤ α
  by_contra! hα
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let β := ((2 * d : ℕ) : ℝ) - (x : ℝ) - (d : ℝ) * α
  have hβ : 0 < β := by
    have hx : (x : ℝ) / (d : ℝ) < 2 - α := by linarith
    have hx' := (div_lt_iff₀ hdR).mp hx
    dsimp [β]
    push_cast
    nlinarith only [hx']
  obtain ⟨C, hC⟩ := isBigO_iff.mp hO
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  have hlarge : ∀ᶠ a : ℕ in atTop, 64 * C < (a : ℝ) ^ β :=
    ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨a, ha, hlarge'⟩ := ((eventually_ge_atTop (max 2 N)).and hlarge).exists
  have ha2 : 2 ≤ a := (le_max_left _ _).trans ha
  have hap : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hpow : a ≤ a ^ d := by
    calc
      a = a ^ (1 : ℕ) := by simp
      _ ≤ a ^ d := pow_le_pow_right₀ (by omega) hd
  have hN' := hN (a ^ d) ((le_max_right _ _).trans (ha.trans hpow))
  rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (a ^ d)) α)] at hN'
  push_cast at hN'
  have hsplit : (a : ℝ) ^ β =
      (a : ℝ) ^ (2 * d) / ((a : ℝ) ^ x * ((a : ℝ) ^ d) ^ α) := by
    dsimp [β]
    rw [Real.rpow_sub hap, Real.rpow_sub hap, Real.rpow_natCast, Real.rpow_natCast,
      Real.rpow_natCast_mul hap.le, div_div]
  apply (not_le_of_gt hlarge')
  rw [hsplit, div_le_iff₀ (by positivity)]
  calc
    _ ≤ 64 * (a : ℝ) ^ x * (extremalNumber (a ^ d) J : ℝ) :=
      extremalNumber_power_subseq_lower J hJ ha2
    _ ≤ (64 * (a : ℝ) ^ x) * (C * ((a : ℝ) ^ d) ^ α) :=
      mul_le_mul_of_nonneg_left hN' (by positivity)
    _ = _ := by ring

end Deletion

/-- Descent only uses connected graphs of minimum degree at least two.
A proper such subgraph of a vertex-minimal witness has smaller order. -/
lemma minimal_core {q : ℕ} (G : SimpleGraph (Fin q)) (hc : G.Connected)
    (hd : ∀ v, 2 ≤ G.degree v) (α : ℝ)
    (sharp : ¬ (fun n : ℕ => (extremalNumber n G : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^α)) :
    ∃ (r : ℕ) (F : SimpleGraph (Fin r)), F ⊑ G ∧ F.Connected ∧ (∀ v, 2 ≤ F.degree v) ∧
      (¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^α)) ∧
      ∀ (s : ℕ) (J : SimpleGraph (Fin s)), s < r → J ⊑ F → J.Connected →
        (∀ v, 2 ≤ J.degree v) →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^α) := by
  let eligible (r : ℕ) := ∃ F : SimpleGraph (Fin r), F ⊑ G ∧ F.Connected ∧
    (∀ v, 2 ≤ F.degree v) ∧
    ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^α)
  have ex : ∃ r, eligible r := ⟨q,G,.refl G,hc,hd,sharp⟩
  obtain ⟨F,sub,conn,deg,hs⟩ := Nat.find_spec ex
  refine ⟨_,F,sub,conn,deg,hs,fun s J hlt hsub hconn hdeg => ?_⟩
  by_contra hn
  exact Nat.find_min ex hlt ⟨J,hsub.trans sub,hconn,hdeg,hn⟩

lemma inherited {q r : ℕ} {G : SimpleGraph (Fin q)} {F : SimpleGraph (Fin r)}
    (h : F ⊑ G) {α : ℝ}
    (big : (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^α)) :
    (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^α) :=
  (OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1.bigO_of_le
    (fun n => h.extremalNumber_le (n := n))).trans big

/-- Minimal witnesses with no six-cycle. -/
def H1 : Prop := ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.Connected → G.IsBipartite →
    (∀ v, 2 ≤ G.degree v) → (completeBipartiteGraph (Fin 2) (Fin 2)).Free G →
    (cycleGraph 6).Free G →
    (∀ t : ℕ, ¬ G ⊑ SimpleGraph.fromRel (fun p q : Bool ⊕ Fin t × Bool => ∃ i : Fin t,
      (p = Sum.inl false ∧ q = Sum.inr (i,false)) ∨
      (p = Sum.inr (i,false) ∧ q = Sum.inr (i,true)) ∨
      (p = Sum.inr (i,true) ∧ q = Sum.inl true))) →
    (∀ (r l : ℕ) (A : SimpleGraph (Fin r)) (B : SimpleGraph (Fin l)),
      r < q → l < q → A ⊑ G → B ⊑ G → A.Connected → B.Connected →
      (∀ i, 2 ≤ A.degree i) → (∀ j, 2 ≤ B.degree j) →
      ∀ a b u v, A.Adj a b → B.Adj u v →
        ∃ (n : ℕ) (X : SimpleGraph (Fin n)) (f : A.Copy X) (g : B.Copy X),
          s(f a, f b) = s(g u, g v) ∧ (∀ i j, f i = g j → i = a ∨ i = b) ∧ G.Free X) →
    ∀ α : ℝ, α ∈ Set.Ioo (4/3 : ℝ) (3/2 : ℝ) →
      (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^α) →
      ¬ (fun n : ℕ => (extremalNumber n G : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^α) →
      (∀ (r : ℕ) (J : SimpleGraph (Fin r)), r < q → J ⊑ G → J.Connected →
        (∀ v, 2 ≤ J.degree v) →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^α)) →
      (∀ (r : ℕ) (J : SimpleGraph (Fin r)), J ⊑ G → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((r-2 : ℕ) : ℝ) / ((J.edgeFinset.card-1 : ℕ) : ℝ) < α) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

/-- Minimal witnesses containing a six-cycle. -/
def H2 : Prop := ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.Connected → G.IsBipartite →
    (∀ v, 2 ≤ G.degree v) → (completeBipartiteGraph (Fin 2) (Fin 2)).Free G →
    cycleGraph 6 ⊑ G →
    (∀ t : ℕ, ¬ G ⊑ SimpleGraph.fromRel (fun p q : Bool ⊕ Fin t × Bool => ∃ i : Fin t,
      (p = Sum.inl false ∧ q = Sum.inr (i,false)) ∨
      (p = Sum.inr (i,false) ∧ q = Sum.inr (i,true)) ∨
      (p = Sum.inr (i,true) ∧ q = Sum.inl true))) →
    (∀ (r l : ℕ) (A : SimpleGraph (Fin r)) (B : SimpleGraph (Fin l)),
      r < q → l < q → A ⊑ G → B ⊑ G → A.Connected → B.Connected →
      (∀ i, 2 ≤ A.degree i) → (∀ j, 2 ≤ B.degree j) →
      ∀ a b u v, A.Adj a b → B.Adj u v →
        ∃ (n : ℕ) (X : SimpleGraph (Fin n)) (f : A.Copy X) (g : B.Copy X),
          s(f a, f b) = s(g u, g v) ∧ (∀ i j, f i = g j → i = a ∨ i = b) ∧ G.Free X) →
    ∀ α : ℝ, α ∈ Set.Ioo (4/3 : ℝ) (3/2 : ℝ) →
      (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^α) →
      ¬ (fun n : ℕ => (extremalNumber n G : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^α) →
      (∀ (r : ℕ) (J : SimpleGraph (Fin r)), r < q → J ⊑ G → J.Connected →
        (∀ v, 2 ≤ J.degree v) →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^α)) →
      (∀ (r : ℕ) (J : SimpleGraph (Fin r)), J ⊑ G → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((r-2 : ℕ) : ℝ) / ((J.edgeFinset.card-1 : ℕ) : ℝ) < α) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro small large q G hc hb hd h4 _ α hα big sharp
  by_contra hirr
  obtain ⟨m,F,sub,conn,deg,hs,hmin⟩ := minimal_core G hc hd α sharp
  have bip : F.IsBipartite := Colorable.of_hom sub.some.toHom hb
  have square : (completeBipartiteGraph (Fin 2) (Fin 2)).Free F :=
    fun h => h4 (h.trans sub)
  have ho := inherited sub big
  have nb : F ≠ ⊥ := by
    obtain ⟨x⟩ := conn.nonempty
    obtain ⟨y,hxy⟩ := (F.degree_pos_iff_exists_adj x).mp (by have := deg x; omega)
    intro e
    rw [e] at hxy
    exact hxy
  have nt : ∀ t : ℕ, ¬ F ⊑ SimpleGraph.fromRel (fun p q : Bool ⊕ Fin t × Bool => ∃ i : Fin t,
      (p = Sum.inl false ∧ q = Sum.inr (i,false)) ∨
      (p = Sum.inr (i,false) ∧ q = Sum.inr (i,true)) ∨
      (p = Sum.inr (i,true) ∧ q = Sum.inl true)) := by
    intro t h
    exact hs ((theta_upper F nb t h).trans_isLittleO (E713Exponents.smaller hα.1))
  have irreducible : ∀ (r l : ℕ) (A : SimpleGraph (Fin r)) (B : SimpleGraph (Fin l)),
      r < m → l < m → A ⊑ F → B ⊑ F → A.Connected → B.Connected →
      (∀ i, 2 ≤ A.degree i) → (∀ j, 2 ≤ B.degree j) →
      ∀ a b u v, A.Adj a b → B.Adj u v →
        ∃ (n : ℕ) (X : SimpleGraph (Fin n)) (f : A.Copy X) (g : B.Copy X),
          s(f a, f b) = s(g u, g v) ∧ (∀ i j, f i = g j → i = a ∨ i = b) ∧ F.Free X := by
    intro r l A B hr hl sa sb ca cb da db a b u v hab huv
    by_contra hn
    have le : ∀ n, extremalNumber n F ≤ extremalNumber n A + 2 ^ r * extremalNumber n B := by
      apply edge_glue_bound F A B a b u v hab huv
      · intro i
        exact (B.degree_pos_iff_exists_adj i).mp (by have := db i; omega)
      · intro n X f g he hi
        by_contra hf
        exact hn ⟨n,X,f,g,he,hi,hf⟩
    have ha := hmin r A hr sa ca da
    have hb' := hmin l B hl sb cb db
    apply hs
    refine IsBigO.trans_isLittleO ?_ (ha.add (hb'.const_mul_left ((2 : ℝ)^r)))
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp only [Real.norm_natCast, one_mul]
    rw [Real.norm_of_nonneg (by positivity)]
    exact_mod_cast le n
  have density : ∀ (r : ℕ) (J : SimpleGraph (Fin r)), J ⊑ F → 2 ≤ J.edgeFinset.card →
      (2 : ℝ) - ((r-2 : ℕ) : ℝ) / ((J.edgeFinset.card-1 : ℕ) : ℝ) < α := by
    intro r J hj hsize
    have h := Deletion.exponent_ge_deletion_bound J hsize (inherited hj ho)
    rw [Fintype.card_fin] at h
    refine lt_of_le_of_ne h ?_
    intro eq
    apply hirr
    refine ⟨(2 : ℚ) - ((r-2 : ℕ) : ℚ) / ((J.edgeFinset.card-1 : ℕ) : ℚ), ?_⟩
    push_cast
    exact eq
  apply hirr
  by_cases h6 : cycleGraph 6 ⊑ F
  · exact large m F conn bip deg square h6 nt irreducible α hα ho hs hmin density
  · exact small m F conn bip deg square h6 nt irreducible α hα ho hs hmin density

end OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1_H2_R1
