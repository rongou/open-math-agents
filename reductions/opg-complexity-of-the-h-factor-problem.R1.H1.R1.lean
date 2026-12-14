import OMAReductions.R_opg_complexity_of_the_h_factor_problem_R1

-- Reduction opg-complexity-of-the-h-factor-problem.R1.H1.R1 of step opg-complexity-of-the-h-factor-problem.R1.H1
-- Credit: @Eloitor

/-!
## From CNF to dense clique factors

This reduction isolates two polynomial-time implementation problems for
the encodings of the parent statement. Neither one refers to satisfiability,
clique partitions or degree bounds.

* In the tripartite graph of H1, a triangle partition is a pair of bijections.
  On variable vertices, one bijection must choose a consistent direction
  around each cycle. The other allocates tokens. A clause can only take an
  unused token representing a true literal. The filler vertices take the rest.
* Three uses of H2 add a balanced tripartite graph. Its first part has no
  edges to the old graph, forcing the new vertices to tile separately.
* One more use of H2 per increase in clique size joins an independent set
  of size equal to the number of cliques. Each clique takes one new vertex.
  The absolute degree shortfall stays bounded by the initial graph order.

For the classical density threshold see Kühn and Osthus, Critical chromatic
number and the complexity of perfect packings in graphs, SODA 2006, Thm 3.1.
-/

namespace OMA.R_opg_complexity_of_the_h_factor_problem_R1_H1_R1
open OMA.S_opg_complexity_of_the_h_factor_problem
open Turing

/- A polynomial-time graph generator specified by individual matrix entries.
C indexes clauses and I indexes literal occurrences. In each of two copies
of B, V, K and F label variable, clause and filler vertices. T contains two
tokens per occurrence and one extra per clause. Within each variable the next
occurrence is taken cyclically, using any enumeration without duplicates. -/
def H1 : Prop :=
  ∃ f : CNF → GraphInput,
    Nonempty (TM2ComputableInPolyTime encodeCNF encodeGraph f) ∧
    ∀ φ : CNF,
      let C := Fin φ.length
      let I := Σ c : C, Fin (φ.get c).length
      let lit := fun i : I => (φ.get i.1).get i.2
      let B := (I ⊕ C) ⊕ I
      let T := (I × Bool) ⊕ C
      let V := fun i : I => (Sum.inl (.inl i) : B)
      let K := fun c : C => (Sum.inl (.inr c) : B)
      let F := fun i : I => (Sum.inr i : B)
      ∃ (xs : List I) (e : (B ⊕ B ⊕ T) ≃ Fin (f φ).order),
        let s := fun i => (xs.filter fun j => (lit j).1 == (lit i).1).formPerm i
        let L := fun i : B => e (.inl i)
        let R := fun i : B => e (.inr (.inl i))
        let U := fun t : T => e (.inr (.inr t))
        let A := (f φ).graph.Adj
        xs.Nodup ∧ (∀ i, i ∈ xs) ∧
        (∀ i j, ¬ A (L i) (L j)) ∧ (∀ i j, ¬ A (R i) (R j)) ∧
        (∀ t u, ¬ A (U t) (U u)) ∧
        (∀ i j, A (L (V i)) (R j) ↔ ∃ z, j = V z) ∧
        (∀ i t, A (L (V i)) (U t) ↔ ∃ b, t = .inl (i,b)) ∧
        (∀ j t, A (R (V j)) (U t) ↔
          ∃ i b, t = .inl (i,b) ∧ j = if b then i else s i) ∧
        (∀ c j, A (L (K c)) (R j) ↔ j = K c) ∧
        (∀ c t, A (L (K c)) (U t) ↔ ∃ i : I, i.1 = c ∧ t = .inl (i,(lit i).2)) ∧
        (∀ c t, A (R (K c)) (U t)) ∧
        (∀ i j, A (L (F i)) (R j) ↔ j = F i) ∧
        (∀ i t, A (L (F i)) (U t)) ∧ (∀ i t, A (R (F i)) (U t))

/- A single matrix operation suffices for both density and clique size.
Append m independent vertices, joined to either all or none of the input.
Only exact integer sizes m = a * (order + b) / d are needed. -/
def H2 : Prop :=
  ∀ (a b d : ℕ), 0 < d → ∀ (join : Bool) (f : CNF → GraphInput),
    Nonempty (TM2ComputableInPolyTime encodeCNF encodeGraph f) →
    ∃ p : CNF → GraphInput,
      Nonempty (TM2ComputableInPolyTime encodeCNF encodeGraph p) ∧
      ∀ (φ : CNF) (m : ℕ), m * d = a * ((f φ).order + b) →
        ∃ e : (Fin (f φ).order ⊕ Fin m) ≃ Fin (p φ).order,
          (∀ x y, (p φ).graph.Adj (e (.inl x)) (e (.inl y)) ↔ (f φ).graph.Adj x y) ∧
          (∀ x i, (p φ).graph.Adj (e (.inl x)) (e (.inr i)) ↔ join = true) ∧
          (∀ i j, ¬ (p φ).graph.Adj (e (.inr i)) (e (.inr j)))

/-- Count a family of distinct neighbours without assuming a decidable adjacency. -/
lemma degree_bound {G : GraphInput} {v : Fin G.order} {I : Type} [Fintype I]
    (f : I → Fin G.order) (hi : Function.Injective f) (h : ∀ i, G.graph.Adj v (f i)) :
    Fintype.card I ≤ (G.graph.neighborSet v).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_range_of_injective hi]
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨i, rfl⟩
  exact h i

/-- An injective rectangular array of the right size is a clique factor
if each row is a clique. The index type need not be a Fin. -/
lemma factor_of_rows {G : GraphInput} {I : Type} [Fintype I] {k : ℕ}
    (hsize : Fintype.card I * k = G.order)
    (b : I × Fin k → Fin G.order) (hi : Function.Injective b)
    (ha : ∀ i u v, u ≠ v → G.graph.Adj (b (i,u)) (b (i,v))) :
    HasFactor (⊤ : SimpleGraph (Fin k)) G := by
  have hb : Function.Bijective b := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hi, by simpa using hsize⟩
  refine ⟨Fintype.card I, (Equiv.prodCongr (Fintype.equivFin I).symm
    (Equiv.refl (Fin k))).trans (Equiv.ofBijective b hb), ?_⟩
  intro i u v huv
  exact ha ((Fintype.equivFin I).symm i) u v huv

/-- Pull a family of cliques back through an induced copy. -/
lemma factor_inside {G P : GraphInput} {I : Type} [Fintype I] {k : ℕ}
    (hsize : Fintype.card I * k = G.order)
    (ι : Fin G.order → Fin P.order)
    (hold : ∀ x y, P.graph.Adj (ι x) (ι y) ↔ G.graph.Adj x y)
    (b : I × Fin k → Fin P.order) (hi : Function.Injective b)
    (ha : ∀ i u v, u ≠ v → P.graph.Adj (b (i,u)) (b (i,v)))
    (hin : ∀ x, ∃ y, ι y = b x) :
    HasFactor (⊤ : SimpleGraph (Fin k)) G := by
  choose c hc using hin
  apply factor_of_rows hsize c
  · intro x y he
    apply hi
    rw [← hc x, ← hc y, he]
  · intro i u v huv
    apply (hold _ _).mp
    rw [hc, hc]
    exact ha i u v huv

/-- In a clique partition, independent vertices occupy distinct rows. -/
lemma distinct_rows {P : GraphInput} {t k : ℕ} {M : Type}
    (b : Fin t × Fin k ≃ Fin P.order)
    (ha : ∀ i u v, (⊤ : SimpleGraph (Fin k)).Adj u v →
      P.graph.Adj (b (i,u)) (b (i,v)))
    (f : M → Fin P.order) (hf : Function.Injective f)
    (hind : ∀ i j, ¬ P.graph.Adj (f i) (f j)) :
    Function.Injective (fun i => (b.symm (f i)).1) := by
  intro i j he
  change (b.symm (f i)).1 = (b.symm (f j)).1 at he
  by_cases h : (b.symm (f i)).2 = (b.symm (f j)).2
  · exact hf (b.symm.injective (Prod.ext he h))
  · have hadj := ha (b.symm (f i)).1 _ _ ((SimpleGraph.top_adj _ _).mpr h)
    rw [Prod.mk.eta, b.apply_symm_apply, he, Prod.mk.eta, b.apply_symm_apply] at hadj
    exact (hind i j hadj).elim

section Tripartite
variable {B T : Type} [Fintype B] [Fintype T] {G : GraphInput}
    (e : (B ⊕ B ⊕ T) ≃ Fin G.order)

include e in
lemma tripartite_order (hcard : Fintype.card B = Fintype.card T) :
    G.order = Fintype.card B * 3 := by
  have he := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin, ← hcard] at he
  omega

include e in
lemma tripartite_forward (r : B ≃ B) (u : B ≃ T)
    (ht : ∀ i, G.graph.Adj (e (.inl i)) (e (.inr (.inl (r i)))) ∧
      G.graph.Adj (e (.inl i)) (e (.inr (.inr (u i)))) ∧
      G.graph.Adj (e (.inr (.inl (r i)))) (e (.inr (.inr (u i))))) :
    HasFactor (⊤ : SimpleGraph (Fin 3)) G := by
  let g : B × Fin 3 → B ⊕ B ⊕ T :=
    fun x => ![Sum.inl x.1, Sum.inr (.inl (r x.1)), Sum.inr (.inr (u x.1))] x.2
  refine factor_of_rows (I := B) (tripartite_order e (Fintype.card_congr u)).symm
    (e ∘ g) (e.injective.comp ?_) ?_
  · rintro ⟨i,a⟩ ⟨j,b⟩
    fin_cases a <;> fin_cases b <;> simp [g]
  · intro i a b hab
    obtain ⟨h₁,h₂,h₃⟩ := ht i
    fin_cases a <;> fin_cases b <;> first
      | exact (hab rfl).elim
      | exact h₁
      | exact h₂
      | exact h₃
      | exact h₁.symm
      | exact h₂.symm
      | exact h₃.symm

lemma row_equiv {t : ℕ} (b : Fin t × Fin 3 ≃ Fin G.order)
    (hb : ∀ i u v, (⊤ : SimpleGraph (Fin 3)).Adj u v →
      G.graph.Adj (b (i,u)) (b (i,v)))
    (f : B → Fin G.order) (hf : Function.Injective f)
    (hind : ∀ i j, ¬ G.graph.Adj (f i) (f j)) (ht : Fintype.card B = t) :
    ∃ r : B ≃ Fin t, ∀ i, r i = (b.symm (f i)).1 := by
  have hi := distinct_rows b hb f hf hind
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi, by rwa [Fintype.card_fin]⟩), fun _ => rfl⟩

lemma adj_in_row {t : ℕ} (b : Fin t × Fin 3 ≃ Fin G.order)
    (hb : ∀ i u v, (⊤ : SimpleGraph (Fin 3)).Adj u v →
      G.graph.Adj (b (i,u)) (b (i,v)))
    {x y : Fin G.order} (hne : x ≠ y) (he : (b.symm x).1 = (b.symm y).1) :
    G.graph.Adj x y := by
  have h : (b.symm x).2 ≠ (b.symm y).2 :=
    fun hc => hne (b.symm.injective (Prod.ext he hc))
  have ha := hb (b.symm x).1 _ _ ((SimpleGraph.top_adj _ _).mpr h)
  rw [Prod.mk.eta, b.apply_symm_apply, he, Prod.mk.eta, b.apply_symm_apply] at ha
  exact ha

include e in
lemma tripartite_reverse (hcard : Fintype.card B = Fintype.card T)
    (hl : ∀ i j, ¬ G.graph.Adj (e (.inl i)) (e (.inl j)))
    (hr : ∀ i j, ¬ G.graph.Adj (e (.inr (.inl i))) (e (.inr (.inl j))))
    (hu : ∀ i j, ¬ G.graph.Adj (e (.inr (.inr i))) (e (.inr (.inr j))))
    (h : HasFactor (⊤ : SimpleGraph (Fin 3)) G) :
    ∃ (r : B ≃ B) (u : B ≃ T),
      ∀ i, G.graph.Adj (e (.inl i)) (e (.inr (.inl (r i)))) ∧
        G.graph.Adj (e (.inl i)) (e (.inr (.inr (u i)))) ∧
        G.graph.Adj (e (.inr (.inl (r i)))) (e (.inr (.inr (u i)))) := by
  obtain ⟨t, b, hb⟩ := h
  have ht : Fintype.card B = t := by
    have hc : t * 3 = G.order := by simpa using Fintype.card_congr b
    have := tripartite_order e hcard
    omega
  obtain ⟨l, el⟩ := row_equiv b hb (fun i => e (.inl i))
    (fun _ _ h => Sum.inl.inj (e.injective h)) hl ht
  obtain ⟨r, er⟩ := row_equiv b hb (fun i => e (.inr (.inl i)))
    (fun _ _ h => Sum.inl.inj (Sum.inr.inj (e.injective h))) hr ht
  obtain ⟨u, eu⟩ := row_equiv b hb (fun i => e (.inr (.inr i)))
    (fun _ _ h => Sum.inr.inj (Sum.inr.inj (e.injective h))) hu (hcard.symm.trans ht)
  refine ⟨l.trans r.symm, l.trans u.symm, fun i => ?_⟩
  refine ⟨adj_in_row b hb (by simp) ?_, adj_in_row b hb (by simp) ?_,
          adj_in_row b hb (by simp) ?_⟩
  · rw [← el, ← er]; simp
  · rw [← el, ← eu]; simp
  · rw [← er, ← eu]; simp
end Tripartite

/-- Extend an injection on the first summand by filling its complement. -/
lemma fill_tokens {A D T : Type} [Fintype A] [Fintype D] [Fintype T]
    (hc : Fintype.card (A ⊕ D) = Fintype.card T)
    (f : A → T) (hi : Function.Injective f) :
    ∃ u : (A ⊕ D) ≃ T, ∀ x, u (.inl x) = f x := by
  classical
  let e := Equiv.ofInjective f hi
  have he : Fintype.card (Set.range f) = Fintype.card A := (Fintype.card_congr e).symm
  have hd : Fintype.card D = Fintype.card (↥(Set.range f)ᶜ) := by
    rw [Fintype.card_compl_set, he, ← hc, Fintype.card_sum]
    omega
  exact ⟨(Equiv.sumCongr e (Fintype.equivOfCardEq hd)).trans
    (Equiv.Set.sumCompl (Set.range f)), fun _ => rfl⟩

section Occurrences
variable {I C : Type}
    (lit : I → ℕ × Bool) (cl : I → C) (σ : Equiv.Perm I)
    (hσ : ∀ i j, (∃ n : ℕ, (σ^[n]) i = j) ↔ (lit i).1 = (lit j).1)
    (tri : ((I ⊕ C) ⊕ I) → ((I ⊕ C) ⊕ I) → ((I × Bool) ⊕ C) → Prop)
    (hv : ∀ i j t, tri (.inl (.inl i)) j t ↔
      ∃ b : Bool, j = .inl (.inl (if b then σ i else i)) ∧ t = .inl (i,!b))
    (hc : ∀ c j t, tri (.inl (.inr c)) j t ↔
      j = .inl (.inr c) ∧ ∃ i, cl i = c ∧ t = .inl (i,(lit i).2))
    (hf : ∀ i j t, tri (.inr i) j t ↔ j = .inr i)

/- Pick the edge corresponding to the assignment at each occurrence.
It consumes the opposite token. Every clause can take a different free
token because each occurrence belongs to just one clause. -/
include hσ hv hc hf in
lemma matching_of_assignment [Fintype I] [Fintype C] (v : ℕ → Bool)
    (hs : ∀ c, ∃ i, cl i = c ∧ v (lit i).1 = (lit i).2) :
    ∃ (r : Equiv.Perm ((I ⊕ C) ⊕ I)) (u : ((I ⊕ C) ⊕ I) ≃ ((I × Bool) ⊕ C)),
      ∀ i, tri i (r i) (u i) := by
  choose w hw htrue using hs
  let val := fun i => v (lit i).1
  let next := fun i => if val i then σ i else i
  have hval (i) : val (σ i) = val i := by
    have := (hσ i (σ i)).mp ⟨1, rfl⟩
    exact congrArg v this.symm
  have hkeep (i) : val (next i) = val i := by
    unfold next
    split <;> simp [hval]
  have hn : Function.Injective next := by
    intro i j he
    have heq : val i = val j := (hkeep i).symm.trans ((congrArg val he).trans (hkeep j))
    unfold next at he
    rw [heq] at he
    split at he
    · exact σ.injective he
    · exact he
  let p := Equiv.ofBijective next ⟨hn, Finite.surjective_of_injective hn⟩
  let r := Equiv.sumCongr (Equiv.sumCongr p (Equiv.refl C)) (Equiv.refl I)
  let f : (I ⊕ C) → ((I × Bool) ⊕ C) :=
    Sum.elim (fun i => .inl (i,!val i)) (fun c => .inl (w c,(lit (w c)).2))
  have hdis (i : I) (c : C) : f (.inl i) ≠ f (.inr c) := by
    intro he
    have he' : (i,!val i) = (w c,(lit (w c)).2) := Sum.inl.inj he
    have hbad := (Prod.mk.inj he').2
    rw [(Prod.mk.inj he').1] at hbad
    have hgood : val (w c) = (lit (w c)).2 := htrue c
    rw [hgood] at hbad
    cases heq : (lit (w c)).2 <;> simp [heq] at hbad
  have hi : Function.Injective f := by
    rintro (i | c) (j | d) he
    · exact congrArg Sum.inl (Prod.mk.inj (Sum.inl.inj he)).1
    · exact (hdis i d he).elim
    · exact (hdis j c he.symm).elim
    · apply congrArg Sum.inr
      have hw' : w c = w d := (Prod.mk.inj (Sum.inl.inj he)).1
      exact (hw c).symm.trans ((congrArg cl hw').trans (hw d))
  have hncard : Fintype.card ((I ⊕ C) ⊕ I) = Fintype.card ((I × Bool) ⊕ C) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    omega
  obtain ⟨u, hu⟩ := fill_tokens hncard f hi
  refine ⟨r, u, ?_⟩
  rintro ((i | c) | i)
  · rw [hv, hu]
    exact ⟨val i, rfl, rfl⟩
  · rw [hc, hu]
    exact ⟨rfl, w c, hw c, rfl⟩
  · exact (hf _ _ _).mpr rfl

/- Injectivity of the right-hand matching propagates every true choice
around the entire variable cycle. Injectivity on tokens then rules out a
clause using a token already consumed by a variable. -/
include hσ hv hc in
lemma assignment_of_matching (r : Equiv.Perm ((I ⊕ C) ⊕ I))
    (u : ((I ⊕ C) ⊕ I) ≃ ((I × Bool) ⊕ C)) (h : ∀ i, tri i (r i) (u i)) :
    ∃ v : ℕ → Bool, ∀ c, ∃ i, cl i = c ∧ v (lit i).1 = (lit i).2 := by
  classical
  have hvar (i : I) := (hv i _ _).mp (h (.inl (.inl i)))
  choose b hr hu using hvar
  have hprop (i : I) (hi : b i = true) : b (σ i) = true := by
    by_contra hfalse
    have he : r (.inl (.inl i)) = r (.inl (.inl (σ i))) := by
      rw [hr i, hr (σ i), if_pos hi, if_neg hfalse]
    have he' : i = σ i := Sum.inl.inj (Sum.inl.inj (r.injective he))
    exact hfalse (he' ▸ hi)
  have hall (i : I) (hi : b i = true) (n : ℕ) : b ((σ^[n]) i) = true := by
    induction n with
    | zero => exact hi
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hprop _ ih
  let v : ℕ → Bool := fun x => decide (∃ i, (lit i).1 = x ∧ b i = true)
  have hvb (i : I) : v (lit i).1 = b i := by
    apply Bool.eq_iff_iff.mpr
    simp only [v, decide_eq_true_eq]
    constructor
    · rintro ⟨j,hj,hb⟩
      obtain ⟨n, hn⟩ := (hσ j i).mpr hj
      exact hn ▸ hall j hb n
    · exact fun hb => ⟨i,rfl,hb⟩
  refine ⟨v, fun c => ?_⟩
  obtain ⟨_,i,hic,ht⟩ := (hc c _ _).mp (h (.inl (.inr c)))
  refine ⟨i,hic,?_⟩
  rw [hvb]
  have hne : (lit i).2 ≠ !b i := by
    intro he
    rw [he] at ht
    have heq := u.injective (ht.trans (hu i).symm)
    cases Sum.inl.inj heq
  cases hbi : b i <;> cases hli : (lit i).2 <;> simp_all only [Bool.not_true,
    Bool.not_false, ne_eq, not_true_eq_false]
end Occurrences

lemma sat_by_occurrence (φ : CNF) :
    let I := Σ c : Fin φ.length, Fin (φ.get c).length
    let lit := fun i : I => (φ.get i.1).get i.2
    Satisfiable φ ↔ ∃ v : ℕ → Bool, ∀ c : Fin φ.length,
      ∃ i : I, i.1 = c ∧ v (lit i).1 = (lit i).2 := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v, fun c => ?_⟩
    obtain ⟨l,hl,he⟩ := hv _ (φ.get_mem c)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hl
    exact ⟨⟨c,j⟩,rfl,he⟩
  · rintro ⟨v,hv⟩
    refine ⟨v, fun clause h => ?_⟩
    obtain ⟨c,rfl⟩ := List.mem_iff_get.mp h
    obtain ⟨⟨d,j⟩,hd,he⟩ := hv c
    change d = c at hd
    subst c
    exact ⟨_, (φ.get d).get_mem j, he⟩

/-- Cycling the filtered lists gives a permutation. Two occurrences are in
the same orbit exactly when they refer to the same variable. -/
lemma variable_cycles {I : Type} [DecidableEq I] [Fintype I] (x : I → ℕ)
    (xs : List I) (hn : xs.Nodup) (hall : ∀ i, i ∈ xs) :
    ∃ σ : Equiv.Perm I,
      (∀ i, σ i = (xs.filter fun j => x j == x i).formPerm i) ∧
      ∀ i j, (∃ n : ℕ, (σ^[n]) i = j) ↔ x i = x j := by
  let l := fun a => xs.filter fun j => x j == a
  let s := fun i => (l (x i)).formPerm i
  have hm (i : I) (a : ℕ) : i ∈ l a ↔ x i = a := by
    simp [l, hall i]
  have hx (i) : x (s i) = x i :=
    (hm _ _).mp (List.formPerm_apply_mem_of_mem ((hm i (x i)).mpr rfl))
  have hi : Function.Injective s := by
    intro i j h
    have he := (hx i).symm.trans ((congrArg x h).trans (hx j))
    unfold s at h
    rw [he] at h
    exact (l (x j)).formPerm.injective h
  let σ : Equiv.Perm I := Equiv.ofBijective s ⟨hi, Finite.surjective_of_injective hi⟩
  have hiter (n : ℕ) (i : I) : x ((σ^[n]) i) = x i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hx _).trans ih
  have hpow (n : ℕ) (i : I) :
      (σ^[n]) i = ((l (x i)).formPerm ^ n) i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply]
      change (l (x ((σ^[n]) i))).formPerm ((σ^[n]) i) = _
      rw [hiter, ih]
  refine ⟨σ, fun _ => rfl, fun i j => ?_⟩
  constructor
  · rintro ⟨n,rfl⟩
    exact (hiter n i).symm
  · intro he
    let ys := l (x i)
    have hnd : ys.Nodup := hn.filter _
    obtain ⟨p,hp,hpi⟩ := List.mem_iff_getElem.mp (show i ∈ ys from (hm _ _).mpr rfl)
    obtain ⟨q,hq,hqj⟩ := List.mem_iff_getElem.mp (show j ∈ ys from (hm _ _).mpr he.symm)
    refine ⟨ys.length - p + q, ?_⟩
    rw [hpow]
    change (ys.formPerm ^ (ys.length - p + q)) i = j
    rw [← hpi, List.formPerm_pow_apply_getElem ys hnd]
    have heq : (p + (ys.length - p + q)) % ys.length = q := by
      rw [show p + (ys.length - p + q) = q + ys.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hq]
    simp only [heq]
    exact hqj

set_option maxHeartbeats 800000 in
lemma triangle_base (base : H1) :
    ∃ f : CNF → GraphInput,
      Nonempty (TM2ComputableInPolyTime encodeCNF encodeGraph f) ∧
      ∀ φ, 3 ∣ (f φ).order ∧
        (Satisfiable φ ↔ HasFactor (⊤ : SimpleGraph (Fin 3)) (f φ)) := by
  obtain ⟨f,hm,hf⟩ := base
  refine ⟨f,hm,fun φ => ?_⟩
  let C := Fin φ.length
  let I := Σ c : C, Fin (φ.get c).length
  let lit := fun i : I => (φ.get i.1).get i.2
  let cl := fun i : I => i.1
  let B := (I ⊕ C) ⊕ I
  let T := (I × Bool) ⊕ C
  have hcard : Fintype.card B = Fintype.card T := by
    simp only [B, T, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    omega
  obtain ⟨xs,e,hxs,hall,hl,hr,hu,hvv,hvu,hrv,hkk,hku,hrk,hff,hfu,hrf⟩ := hf φ
  obtain ⟨σ,hstep,hσ⟩ := variable_cycles (fun i : I => (lit i).1) xs hxs hall
  let tri := fun (i j : B) (t : T) =>
    (f φ).graph.Adj (e (.inl i)) (e (.inr (.inl j))) ∧
    (f φ).graph.Adj (e (.inl i)) (e (.inr (.inr t))) ∧
    (f φ).graph.Adj (e (.inr (.inl j))) (e (.inr (.inr t)))
  have hv : ∀ i j t, tri (.inl (.inl i)) j t ↔
      ∃ b : Bool, j = .inl (.inl (if b then σ i else i)) ∧ t = .inl (i,!b) := by
    intro i j t
    constructor
    · rintro ⟨hlr,hlu,hru⟩
      obtain ⟨z,rfl⟩ := (hvv i j).mp hlr
      obtain ⟨a,rfl⟩ := (hvu i t).mp hlu
      obtain ⟨y,b,he,hz⟩ := (hrv z _).mp hru
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
      refine ⟨!a, ?_, by simp⟩
      cases a <;> simp [hz, hstep, lit]
      rfl
    · rintro ⟨b,rfl,rfl⟩
      refine ⟨(hvv _ _).mpr ⟨_,rfl⟩, (hvu _ _).mpr ⟨_,rfl⟩,
        (hrv _ _).mpr ⟨i,!b,rfl,?_⟩⟩
      cases b <;> simp [hstep, lit]
      rfl
  have hc : ∀ c j t, tri (.inl (.inr c)) j t ↔
      j = .inl (.inr c) ∧ ∃ i : I, cl i = c ∧ t = .inl (i,(lit i).2) := by
    intro c j t
    constructor
    · rintro ⟨h₁,h₂,_⟩
      exact ⟨(hkk c j).mp h₁, (hku c t).mp h₂⟩
    · rintro ⟨rfl,h⟩
      exact ⟨(hkk _ _).mpr rfl, (hku c t).mpr h, hrk c t⟩
  have hd : ∀ i j t, tri (.inr i) j t ↔ j = .inr i := by
    intro i j t
    constructor
    · exact fun h => (hff _ _).mp h.1
    · rintro rfl
      exact ⟨(hff _ _).mpr rfl, hfu i t, hrf i t⟩
  refine ⟨⟨Fintype.card B, (tripartite_order e hcard).trans (Nat.mul_comm _ _)⟩, ?_⟩
  refine (sat_by_occurrence φ).trans ?_
  constructor
  · rintro ⟨v,hv'⟩
    obtain ⟨r,u,ht⟩ := matching_of_assignment lit cl σ hσ tri hv hc hd v hv'
    exact tripartite_forward e r u ht
  · intro h
    obtain ⟨r,u,ht⟩ := tripartite_reverse e hcard hl hr hu h
    exact assignment_of_matching lit cl σ hσ tri hv hc r u ht

/- Three calls append independent sets of the same size m. The affine
size formula compensates for the sets added by previous calls. -/
set_option maxHeartbeats 800000 in
lemma tripartite_padding (extend : H2) (a : ℕ) (f : CNF → GraphInput)
    (hf : Nonempty (TM2ComputableInPolyTime encodeCNF encodeGraph f)) :
    ∃ p : CNF → GraphInput,
      Nonempty (TM2ComputableInPolyTime encodeCNF encodeGraph p) ∧
      ∀ φ, let G := f φ
           let P := p φ
           let m := a * (G.order + 1)
           ∃ e : (Fin G.order ⊕ Fin m × Fin 3) ≃ Fin P.order,
             (∀ x y, P.graph.Adj (e (.inl x)) (e (.inl y)) ↔ G.graph.Adj x y) ∧
             (∀ x i c, P.graph.Adj (e (.inl x)) (e (.inr (i,c))) ↔ c ≠ 0) ∧
             (∀ i c j d, P.graph.Adj (e (.inr (i,c))) (e (.inr (j,d))) ↔ c ≠ d) := by
  obtain ⟨g, hg, sg⟩ := extend a 1 1 (by decide) false f hf
  obtain ⟨h, hh, sh⟩ := extend a 1 (1+a) (by omega) true g hg
  obtain ⟨p, hp, sp⟩ := extend a 1 (1+2*a) (by omega) true h hh
  refine ⟨p, hp, fun φ => ?_⟩
  let m := a * ((f φ).order + 1)
  obtain ⟨e₀,old₀,cross₀,ind₀⟩ := sg φ m (Nat.mul_one _)
  have hgsize : (g φ).order = (f φ).order + m := by
    simpa using (Fintype.card_congr e₀).symm
  obtain ⟨e₁,old₁,cross₁,ind₁⟩ := sh φ m (by rw [hgsize]; unfold m; ring)
  have hhsize : (h φ).order = (g φ).order + m := by
    simpa using (Fintype.card_congr e₁).symm
  obtain ⟨e₂,old₂,cross₂,ind₂⟩ := sp φ m (by rw [hhsize,hgsize]; unfold m; ring)
  have hpsize : (p φ).order = (h φ).order + m := by
    simpa using (Fintype.card_congr e₂).symm
  let l := fun x => e₂ (.inl (e₁ (.inl (e₀ (.inl x)))))
  let r := fun z : Fin m × Fin 3 =>
    ![e₂ (.inl (e₁ (.inl (e₀ (.inr z.1))))),
      e₂ (.inl (e₁ (.inr z.1))), e₂ (.inr z.1)] z.2
  let b := Sum.elim l r
  have hb : Function.Bijective b := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (x | ⟨i,c⟩) (y | ⟨j,d⟩)
      · simp [b,l]
      · fin_cases d <;> simp [b,l,r]
      · fin_cases c <;> simp [b,l,r]
      · fin_cases c <;> fin_cases d <;> simp [b,r]
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      omega
  refine ⟨Equiv.ofBijective b hb, ?_, ?_, ?_⟩
  · intro x y
    exact (old₂ _ _).trans ((old₁ _ _).trans (old₀ x y))
  · intro x i c
    fin_cases c <;> simp [b,l,r,old₂,old₁,cross₀,cross₁,cross₂]
  · have rev₁ (x i) := ((cross₁ x i).mpr rfl).symm
    have rev₂ (x i) := ((cross₂ x i).mpr rfl).symm
    intro i c j d
    fin_cases c <;> fin_cases d <;>
      simp [b,r,old₂,old₁,cross₁,cross₂,rev₁,rev₂,ind₀,ind₁,ind₂]

section Pad
variable {G P : GraphInput} {m : ℕ}
    (e : (Fin G.order ⊕ Fin m × Fin 3) ≃ Fin P.order)
    (hold : ∀ x y, P.graph.Adj (e (.inl x)) (e (.inl y)) ↔ G.graph.Adj x y)
    (hcross : ∀ x i c, P.graph.Adj (e (.inl x)) (e (.inr (i,c))) ↔ c ≠ 0)
    (hnew : ∀ i c j d, P.graph.Adj (e (.inr (i,c))) (e (.inr (j,d))) ↔ c ≠ d)

include e in
lemma pad_order : P.order = G.order + m * 3 := by
  simpa using (Fintype.card_congr e).symm

include e hcross hnew in
lemma pad_degree (v : Fin P.order) : m * 2 ≤ (P.graph.neighborSet v).ncard := by
  obtain ⟨c, hc⟩ : ∃ c : Fin 3, ∀ i d, d ≠ c → P.graph.Adj v (e (.inr (i,d))) := by
    obtain ⟨x | ⟨j,c⟩, rfl⟩ := e.surjective v
    · exact ⟨0, fun i d h => (hcross x i d).mpr h⟩
    · exact ⟨c, fun i d h => (hnew j c i d).mpr h.symm⟩
  let f : Fin m × Fin 2 → Fin P.order := fun x => e (.inr (x.1, c.succAbove x.2))
  have hi : Function.Injective f := by
    intro x y he
    have hh := Sum.inr.inj (e.injective he)
    exact Prod.ext (Prod.mk.inj hh).1
      (Fin.succAbove_right_injective (Prod.mk.inj hh).2)
  simpa using degree_bound (G := P) (v := v) f hi
    (fun x => hc x.1 _ (c.succAbove_ne x.2))

include e hold hnew in
lemma pad_forward (h : HasFactor (⊤ : SimpleGraph (Fin 3)) G) :
    HasFactor (⊤ : SimpleGraph (Fin 3)) P := by
  obtain ⟨t, b, hb⟩ := h
  let d := (Equiv.sumProdDistrib (Fin t) (Fin m) (Fin 3)).trans
    ((Equiv.sumCongr b (Equiv.refl _)).trans e)
  refine factor_of_rows (I := Fin t ⊕ Fin m) (by simpa using Fintype.card_congr d) d d.injective ?_
  · intro j u v huv
    cases j with
    | inl i => exact (hold _ _).mpr (hb i u v huv)
    | inr i => exact (hnew i u i v).mpr huv

/- The m rows meeting the first part use only new vertices, and have
exactly the cardinality of the new vertices. Thus all other rows are old. -/
include e hold hcross hnew in
lemma pad_reverse (h : HasFactor (⊤ : SimpleGraph (Fin 3)) P) :
    HasFactor (⊤ : SimpleGraph (Fin 3)) G := by
  classical
  obtain ⟨t, b, hb⟩ := h
  let f : Fin m → Fin P.order := fun i => e (.inr (i,0))
  let row : Fin m → Fin t := fun i => (b.symm (f i)).1
  have hr : Function.Injective row := by
    refine distinct_rows b hb f ?_ ?_
    · intro i j he
      exact congrArg Prod.fst (Sum.inr.inj (e.injective he))
    · intro i j he
      exact (hnew i 0 j 0).mp he rfl
  have filled : ∀ x : Fin m × Fin 3, ∃ y : Fin m × Fin 3,
      e (.inr y) = b (row x.1,x.2) := by
    rintro ⟨i,u⟩
    change ∃ y : Fin m × Fin 3, e (.inr y) = b (row i,u)
    have hpos : b (row i, (b.symm (f i)).2) = f i := b.apply_symm_apply _
    by_cases hu : u = (b.symm (f i)).2
    · exact ⟨(i,0), by rw [hu, hpos]⟩
    obtain ⟨x | y, hy⟩ := e.surjective (b (row i,u))
    · have ha := hb (row i) u (b.symm (f i)).2 hu
      rw [hpos, ← hy] at ha
      exact ((hcross x i 0).mp ha rfl).elim
    · exact ⟨y, hy⟩
  choose g hg using filled
  have hgi : Function.Injective g := by
    intro x y he
    have hh := b.injective ((hg x).symm.trans (by rw [he, hg]))
    exact Prod.ext (hr (Prod.mk.inj hh).1) (Prod.mk.inj hh).2
  let S := Set.range row
  have hcard : Fintype.card (↥Sᶜ) * 3 = G.order := by
    have hrs : Fintype.card S = m := by
      simpa using (Fintype.card_congr (Equiv.ofInjective row hr)).symm
    rw [Fintype.card_compl_set, hrs, Fintype.card_fin]
    have ht : t * 3 = P.order := by simpa using Fintype.card_congr b
    have ho := pad_order e
    omega
  refine factor_inside (G := G) (P := P) hcard (fun x => e (.inl x)) hold
    (fun x => b (x.1.val,x.2)) ?_ ?_ ?_
  · intro x y he
    have he' := b.injective he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he')) (Prod.mk.inj he').2
  · exact fun i u v huv => hb i.val u v huv
  · rintro ⟨i,u⟩
    obtain ⟨x | y, hy⟩ := e.surjective (b (i.val,u))
    · exact ⟨x, hy⟩
    · obtain ⟨z, rfl⟩ := Finite.surjective_of_injective hgi y
      exact (i.property ⟨z.1, congrArg Prod.fst (b.injective ((hg z).symm.trans hy))⟩).elim
end Pad

section Lift
variable {G P : GraphInput} {t : ℕ} (e : (Fin G.order ⊕ Fin t) ≃ Fin P.order)
    (hold : ∀ x y, P.graph.Adj (e (.inl x)) (e (.inl y)) ↔ G.graph.Adj x y)
    (hcross : ∀ x i, P.graph.Adj (e (.inl x)) (e (.inr i)))
    (hind : ∀ i j, ¬ P.graph.Adj (e (.inr i)) (e (.inr j)))

include e in
lemma lift_order {k : ℕ} (h : G.order = t * k) : P.order = t * (k+1) := by
  have he : G.order + t = P.order := by simpa using Fintype.card_congr e
  rw [← he, h, Nat.mul_succ]

include e hold hcross in
lemma lift_forward {k : ℕ} (hk : 0 < k) (h : G.order = t * k)
    (hf : HasFactor (⊤ : SimpleGraph (Fin k)) G) :
    HasFactor (⊤ : SimpleGraph (Fin (k+1))) P := by
  obtain ⟨s,b,hb⟩ := hf
  have hs : s * k = G.order := by simpa using Fintype.card_congr b
  have hst := Nat.eq_of_mul_eq_mul_right hk (hs.trans h)
  subst s
  let c : Fin t × Fin (k+1) → Fin P.order :=
    fun x => Fin.cases (e (.inr x.1)) (fun u => e (.inl (b (x.1,u)))) x.2
  refine factor_of_rows (I := Fin t) (by rw [Fintype.card_fin, lift_order e h]) c ?_ ?_
  · rintro ⟨i,u⟩ ⟨j,v⟩
    cases u using Fin.cases <;> cases v using Fin.cases <;>
      simp [c, e.injective.eq_iff, b.injective.eq_iff]
  · intro i u v huv
    cases u using Fin.cases with
    | zero =>
      cases v using Fin.cases with
      | zero => exact (huv rfl).elim
      | succ v => exact (hcross (b (i,v)) i).symm
    | succ u =>
      cases v using Fin.cases with
      | zero => exact hcross (b (i,u)) i
      | succ v => exact (hold _ _).mpr (hb i u v (fun he => huv (congrArg Fin.succ he)))

include e hold hind in
lemma lift_reverse {k : ℕ} (h : G.order = t * k)
    (hf : HasFactor (⊤ : SimpleGraph (Fin (k+1))) P) :
    HasFactor (⊤ : SimpleGraph (Fin k)) G := by
  obtain ⟨s,b,hb⟩ := hf
  have hs : s * (k+1) = P.order := by simpa using Fintype.card_congr b
  have hst := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (hs.trans (lift_order e h))
  subst s
  let f : Fin t → Fin P.order := fun i => e (.inr i)
  let row : Fin t → Fin t := fun i => (b.symm (f i)).1
  let col : Fin t → Fin (k+1) := fun i => (b.symm (f i)).2
  have hr : Function.Injective row :=
    distinct_rows b hb f (fun _ _ he => Sum.inr.inj (e.injective he)) hind
  let c : Fin t × Fin k → Fin P.order :=
    fun x => b (row x.1,(col x.1).succAbove x.2)
  refine factor_inside (G := G) (P := P) (I := Fin t) (by rwa [Fintype.card_fin, eq_comm])
    (fun x => e (.inl x)) hold c ?_ ?_ ?_
  · rintro ⟨i,u⟩ ⟨j,v⟩ he
    have hh : (row i,(col i).succAbove u) = (row j,(col j).succAbove v) := b.injective he
    have hij := hr (Prod.mk.inj hh).1
    subst j
    exact Prod.ext rfl (Fin.succAbove_right_injective (Prod.mk.inj hh).2)
  · intro i u v huv
    exact hb (row i) _ _ (Fin.succAbove_right_injective.ne huv)
  · rintro ⟨i,u⟩
    obtain ⟨x | j, hj⟩ := e.surjective (c (i,u))
    · exact ⟨x, hj⟩
    · have hh : (row j, col j) = (row i,(col i).succAbove u) :=
        b.injective ((b.apply_symm_apply (f j)).trans hj)
      have hji := hr (Prod.mk.inj hh).1
      subst j
      exact ((col i).ne_succAbove u (Prod.mk.inj hh).2).elim

include e hold hcross in
lemma lift_degree {k D : ℕ} (h : G.order = t * k)
    (hd : ∀ x, t * k ≤ (G.graph.neighborSet x).ncard + D + t)
    (v : Fin P.order) : t * k ≤ (P.graph.neighborSet v).ncard + D := by
  classical
  obtain ⟨x | i, rfl⟩ := e.surjective v
  · let f : (G.graph.neighborSet x) ⊕ Fin t → Fin P.order :=
      fun z => e (Sum.map Subtype.val id z)
    have hi : Function.Injective f := by
      intro a b he
      have hh := e.injective he
      cases a <;> cases b <;> simp [Sum.map, Subtype.val_inj] at hh ⊢ <;> exact hh
    have hne : ∀ z, P.graph.Adj (e (.inl x)) (f z) := by
      rintro (y | j)
      · exact (hold _ _).mpr y.property
      · exact hcross x j
    have hb := degree_bound (G := P) (v := e (.inl x)) f hi hne
    rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq] at hb
    have := hd x
    omega
  · have hb := degree_bound (G := P) (v := e (.inr i)) (fun x => e (.inl x))
      (fun _ _ he => Sum.inl.inj (e.injective he)) (fun x => (hcross x i).symm)
    rw [Fintype.card_fin] at hb
    omega
end Lift

/-- The order is t*k. The shortfall D from the sharp degree threshold
t*(k-1) is at most t/a. Neither t nor D changes when we lift k to k+1. -/
lemma build_instances (base : H1) (extend : H2) (a : ℕ) (ha : 0 < a)
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ p : CNF → GraphInput,
      Nonempty (TM2ComputableInPolyTime encodeCNF encodeGraph p) ∧
      ∀ φ, ∃ t D : ℕ, 0 < t ∧ a * D ≤ t ∧ (p φ).order = t * k ∧
        (∀ v, t * k ≤ ((p φ).graph.neighborSet v).ncard + D + t) ∧
        (Satisfiable φ ↔ HasFactor (⊤ : SimpleGraph (Fin k)) (p φ)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨f, hf, hspec⟩ := triangle_base base
    obtain ⟨p, hp, hpad⟩ := tripartite_padding extend a f hf
    refine ⟨p, hp, fun φ => ?_⟩
    obtain ⟨⟨s, hs⟩, hsat⟩ := hspec φ
    obtain ⟨e, ho, hc, hn⟩ := hpad φ
    let m := a * ((f φ).order + 1)
    have hm : 0 < m := Nat.mul_pos ha (Nat.succ_pos _)
    have hd : a * (f φ).order ≤ m := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have he : (p φ).order = (f φ).order + m * 3 := pad_order e
    refine ⟨s + m, (f φ).order, by omega, by omega, by omega, ?_, hsat.trans ?_⟩
    · intro v
      have hv : m * 2 ≤ ((p φ).graph.neighborSet v).ncard := pad_degree e hc hn v
      omega
    · exact ⟨pad_forward e ho hn, pad_reverse e ho hc hn⟩
  | succ k hk ih =>
    obtain ⟨f, hf, hspec⟩ := ih
    obtain ⟨p, hp, hlift⟩ := extend 1 0 k (by omega) true f hf
    refine ⟨p, hp, fun φ => ?_⟩
    obtain ⟨t, D, ht, hD, hsize, hd, hsat⟩ := hspec φ
    obtain ⟨e, ho, hc', hi⟩ := hlift φ t (by simpa using hsize.symm)
    have hc (x i) := (hc' x i).mpr rfl
    refine ⟨t, D, ht, hD, lift_order e hsize, ?_, hsat.trans ?_⟩
    · intro v
      rw [Nat.mul_succ]
      exact Nat.add_le_add_right (lift_degree e ho hc hsize hd v) _
    · exact ⟨lift_forward e ho hc (by omega) hsize, lift_reverse e ho hi hsize⟩

lemma padding_size (k : ℕ) (q : ℝ) (hq : q * k < k - 1) :
    ∃ a : ℕ, 0 < a ∧ 1 ≤ (k - 1 - q * k) * a := by
  have hd : 0 < (k : ℝ) - 1 - q * k := sub_pos.mpr hq
  obtain ⟨a, ha⟩ := exists_nat_gt (1 / ((k : ℝ) - 1 - q * k))
  have hap : (0 : ℝ) < a := (one_div_pos.mpr hd).trans ha
  exact ⟨a, by exact_mod_cast hap, (div_lt_iff₀' hd).mp ha |>.le⟩

lemma degree_of_shortfall {k t D a d : ℕ} {q : ℝ}
    (ha : 1 ≤ ((k : ℝ) - 1 - q * k) * a) (hq : q * k < k - 1)
    (hb : a * D ≤ t) (hd : t * k ≤ d + D + t) :
    q * ((t * k : ℕ) : ℝ) ≤ d := by
  have hb' : (a : ℝ) * D ≤ t := by exact_mod_cast hb
  have hd' : (t : ℝ) * k ≤ d + (D : ℝ) + t := by exact_mod_cast hd
  have hD : (D : ℝ) ≤ ((k : ℝ) - 1 - q * k) * t := by
    calc
      (D : ℝ) = 1 * D := (one_mul _).symm
      _ ≤ ((k : ℝ) - 1 - q * k) * a * D :=
        mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hq.le)
  rw [Nat.cast_mul]
  linarith

theorem main : H1 → H2 → OMA.R_opg_complexity_of_the_h_factor_problem_R1.H1 := by
  intro base extend r hr q _ hq
  have hlt : (q : ℝ) * ((r+2 : ℕ) : ℝ) < ((r+2 : ℕ) : ℝ) - 1 := by
    push_cast
    linarith [(lt_div_iff₀ (by positivity : 0 < (r : ℝ) + 2)).mp hq]
  obtain ⟨a, ha, hab⟩ := padding_size _ _ hlt
  obtain ⟨p, hp, hspec⟩ := build_instances base extend a ha (r+2) (by omega)
  refine ⟨p, hp, fun φ => ?_⟩
  obtain ⟨t, D, ht, hb, hs, hd, hsat⟩ := hspec φ
  refine ⟨hs.symm ▸ Nat.mul_pos ht (by omega : 0 < r+2), ?_, hsat⟩
  intro v
  have hdeg := degree_of_shortfall hab hlt hb (hd v)
  rw [← hs] at hdeg
  exact hdeg

end OMA.R_opg_complexity_of_the_h_factor_problem_R1_H1_R1
