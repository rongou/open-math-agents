import OMAStatements.S_arxiv_1905_06031

/-!
# Strong edge colouring by degree decomposition

Source: arXiv:1905.06031, strong chromatic index conjecture.
Credit: @Deldor14.

Two applications of bipartite edge colouring split a loopless multigraph of
maximum degree at most 2r into r layers of maximum degree at most two.
The first application balances orientations by pairing incidences at each
vertex. The second colours the arcs between the two copies of the vertex set.
For odd budgets we recurse on every available additive degree split.
All conflicts are tested in the original multigraph, even between endpoints
joined by an edge in a different layer. This matters for combining palettes.
-/

namespace OMA.R_arxiv_1905_06031_R3
open OMA.S_arxiv_1905_06031 Finset
open scoped Classical
section
variable {A B E : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (s : Finset E) (l : E → A) (r : E → B)

private theorem split_matrix {U : Type} [Fintype U] (d : ℕ) (M : U → U → ℕ)
    (hr : ∀ i, ∑ j, M i j = d) (hc : ∀ j, ∑ i, M i j = d) :
    ∃ p : Fin d → Equiv.Perm U, ∀ i j,
      (∑ t, if p t i = j then 1 else 0 : ℕ) = M i j := by
  induction d generalizing M with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have h := single_le_sum (f := M i) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [hr] at h
    simp [Nat.eq_zero_of_le_zero h]
  | succ d ih =>
    let N := fun i => univ.filter (fun j => 0 < M i j)
    have hall (S : Finset U) : S.card ≤ (S.biUnion N).card := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
      calc
        _ = ∑ i ∈ S, ∑ j, M i j := by simp [hr]
        _ = ∑ i ∈ S, ∑ j ∈ S.biUnion N, M i j := by
          refine sum_congr rfl fun i hi => (sum_subset (subset_univ _) ?_).symm
          intro j _ hj
          by_contra ht
          exact hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero ht⟩⟩)
        _ ≤ ∑ i, ∑ j ∈ S.biUnion N, M i j := sum_le_sum_of_subset (subset_univ _)
        _ = _ := by rw [sum_comm]; simp [hc]
    obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
    let R := fun i j => M i j - (if σ i = j then 1 else 0)
    have eq (i j) : (if σ i = j then 1 else 0) + R i j = M i j := by
      apply Nat.add_sub_of_le
      split
      · next h => subst j; exact (mem_filter.mp (hf i)).2
      · exact Nat.zero_le _
    have rr (i) : ∑ j, R i j = d := by
      have h := hr i
      simp_rw [← eq i] at h
      rw [sum_add_distrib] at h
      simp at h; omega
    have rc (j) : ∑ i, R i j = d := by
      have h := hc j
      simp_rw [← fun i => eq i j] at h
      rw [sum_add_distrib] at h
      simp [← Equiv.eq_symm_apply] at h; omega
    obtain ⟨p,hp⟩ := ih R rr rc
    refine ⟨Fin.cons σ p, fun i j => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,hp]
    exact eq i j

private theorem count {X : Type} (S : Finset X) (p : X → Prop) [DecidablePred p] :
    #{x ∈ S | p x} = ∑ x ∈ S, if p x then 1 else 0 := by simp

omit [Fintype A] in
private theorem row (a : A) :
    ∑ b, #{e ∈ s | l e = a ∧ r e = b} = #{e ∈ s | l e = a} := by
  simp only [count]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : l e = a <;> simp [h]

end

private theorem slots {E I C : Type} [DecidableEq I] [Fintype E] [Fintype C]
    (f : E → I) (P : I → C → Prop) [∀ i, DecidablePred (P i)]
    (h : ∀ i, #{e | f e = i} ≤ #{c | P i c}) :
    ∃ g : E → C, (∀ e, P (f e) (g e)) ∧ ∀ e e', f e = f e' → g e = g e' → e = e' := by
  have hh (i : I) : Nonempty ({e // f e = i} ↪ {c // P i c}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_subtype] using h i)
  let a := fun i => (hh i).some
  let g := fun e => (a (f e) ⟨e,rfl⟩).val
  have aux (i : I) (e : E) (he : f e = i) : g e = (a i ⟨e,he⟩).val := by subst i; rfl
  refine ⟨g,fun e => (a (f e) ⟨e,rfl⟩).property,?_⟩
  intro e e' he hg
  rw [aux _ e he] at hg
  exact congrArg Subtype.val ((a (f e')).injective (Subtype.ext hg))

/-- Bipartite edge colouring with parallel edges. Complete the matrix of multiplicities
with its transpose and two diagonal blocks recording the degree deficits. -/
theorem bipartite {A B E : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype E]
    (l : E → A) (r : E → B) (d : ℕ)
    (hl : ∀ a, #{e | l e = a} ≤ d) (hr : ∀ b, #{e | r e = b} ≤ d) :
    ∃ c : E → Fin d, ∀ e e', c e = c e' → l e = l e' ∨ r e = r e' → e = e' := by
  let M : A ⊕ B → A ⊕ B → ℕ
    | .inl a, .inl a' => if a = a' then d - #{e | l e = a} else 0
    | .inr b, .inr b' => if b = b' then d - #{e | r e = b} else 0
    | .inl a, .inr b => #{e | l e = a ∧ r e = b}
    | .inr b, .inl a => #{e | r e = b ∧ l e = a}
  have sym (x y) : M x y = M y x := by
    cases x <;> cases y <;> simp only [M, and_comm] <;> split_ifs with h h' <;> simp_all [eq_comm]
  have rows (x) : ∑ y, M x y = d := by
    rw [Fintype.sum_sum_type]
    cases x with
    | inl a => simp [M,row univ l r a,Nat.sub_add_cancel (hl a)]
    | inr b => simp [M,row univ r l b,Nat.add_sub_of_le (hr b)]
  obtain ⟨p,hp⟩ := split_matrix d M rows (fun x => by
    simp_rw [fun y => sym y x]; exact rows x)
  let P := fun ab : A × B => fun t => p t (.inl ab.1) = .inr ab.2
  have h (ab : A × B) : #{e | (l e,r e) = ab} ≤ #{t | P ab t} := by
    rcases ab with ⟨a,b⟩
    have H := hp (.inl a) (.inr b)
    simpa [M, P, eq_comm] using H.symm.le
  obtain ⟨c,hc,inj⟩ := slots (fun e => (l e,r e)) P h
  refine ⟨c,fun e e' he hx => inj e e' ?_ he⟩
  have h1 : p (c e) (.inl (l e)) = .inr (r e) := hc e
  have h2 : p (c e') (.inl (l e')) = .inr (r e') := hc e'
  rw [he] at h1
  rcases hx with h|h
  · rw [h,h2] at h1
    exact Prod.ext h (Sum.inr.inj h1.symm)
  · rw [h,← h2] at h1
    exact Prod.ext (Sum.inl.inj ((p _).injective h1)) h

private theorem cap {X Y : Type} [Fintype X] [Fintype Y] (p : X → Prop)
    [DecidablePred p] (f : X → Y) (h : ∀ i j, p i → p j → f i = f j → i = j) :
    #{x | p x} ≤ Fintype.card Y := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_le_of_injective (fun i : {i // p i} => f i)
    (fun i j he => Subtype.ext (h _ _ i.property j.property he))

theorem layers {V E : Type} [Fintype E] [Fintype V] [DecidableEq V]
    (a : E × Bool → V) (d : ℕ) (h : ∀ v, #{i | a i = v} ≤ 2*d) :
    ∃ c : E → Fin d, ∀ t v, #{i : E × Bool | a i = v ∧ c i.1 = t} ≤ 2 := by
  obtain ⟨f,_,fi⟩ := slots a (fun _ (_ : Fin d × Bool) => True)
    (fun v => by simpa [Nat.mul_comm] using h v)
  let b := fun i => (a i, (f i).1)
  have hl (e : E) : #{i : E × Bool | i.1 = e} ≤ 2 := by
    simpa using cap (fun i : E × Bool => i.1 = e) Prod.snd
      (fun i j hi hj he => Prod.ext (hi.trans hj.symm) he)
  have hr (y) : #{i | b i = y} ≤ 2 := by
    simpa using cap (fun i => b i = y) (fun i => (f i).2)
      (fun i j hi hj he => fi _ _ (congrArg Prod.fst (hi.trans hj.symm))
        (Prod.ext (congrArg Prod.snd (hi.trans hj.symm)) he))
  obtain ⟨p,hp⟩ := bipartite Prod.fst b 2 hl hr
  have two (e : E) (t : Fin 2) : ∃ z, p (e,z) = t := by
    apply ((Fintype.bijective_iff_injective_and_card (fun z : Bool => p (e,z))).mpr ⟨?_,by simp⟩).surjective t
    intro x y he
    exact congrArg Prod.snd (hp (e,x) (e,y) he (Or.inl rfl))
  choose z hz using two
  let side := fun t e => a (e,z e t)
  have bound (t : Fin 2) (v) : #{e | side t e = v} ≤ d := by
    simpa using cap (fun e => side t e = v) (fun e => (f (e,z e t)).1)
      (fun i j hi hj he => congrArg Prod.fst (hp (i,z i t) (j,z j t)
        ((hz i t).trans (hz j t).symm) (Or.inr (Prod.ext (hi.trans hj.symm) he))))
  obtain ⟨c,hc⟩ := bipartite (side 0) (side 1) d (bound 0) (bound 1)
  refine ⟨c,fun t v => ?_⟩
  suffices hh : #{i : E × Bool | a i = v ∧ c i.1 = t} ≤ Fintype.card (Fin 2) by simpa
  apply cap _ p
  intro i j hi hj he
  have aux (w : E × Bool) : side (p w) w.1 = a w :=
    congrArg a (hp _ w (hz w.1 (p w)) (Or.inl rfl))
  have eq := aux i
  rw [he,hi.1,← hj.1,← aux j] at eq
  apply hp _ _ he
  left
  apply hc _ _ (hi.2.trans hj.2.symm)
  generalize p j = u at eq
  have : u = 0 ∨ u = 1 := by omega
  rcases this with rfl|rfl
  · exact Or.inl eq
  · exact Or.inr eq

section
variable {n : ℕ} {m : Fin n → Fin n → ℕ}

private theorem even_cut (S : Finset (MEdge m)) (r : ℕ)
    (h : ∀ v, #{e ∈ S | (e.val.1.1 = v ∨ e.val.1.2 = v)} ≤ 2*(r+1)) :
    ∃ T ⊆ S, (∀ v, #{e ∈ T | (e.val.1.1 = v ∨ e.val.1.2 = v)} ≤ 2) ∧ (∀ v, #{e ∈ S \ T | (e.val.1.1 = v ∨ e.val.1.2 = v)} ≤ 2*r) := by
  let a := fun i : S × Bool => if i.2 then i.1.val.val.1.1 else i.1.val.val.1.2
  have ha (v) : #{i | a i = v} ≤ 2*(r+1) := by
    refine le_trans (card_le_card_of_injOn (fun i : S × Bool => i.1.val) ?_ ?_) (h v)
    · intro i hi
      have q := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨i.1.property,?_⟩
      unfold a at q
      split at q
      · exact Or.inl q
      · exact Or.inr q
    · rintro ⟨e,b⟩ hi ⟨f,c⟩ hj eq
      obtain rfl : e = f := Subtype.ext eq
      have q := (mem_filter.mp hi).2
      have u := (mem_filter.mp hj).2
      have ne := e.val.property.1.ne
      cases b <;> cases c <;> simp [a] at q u ⊢ <;> exact (ne (by rw [q,u])).elim
  obtain ⟨c,hc⟩ := layers a (r+1) ha
  let p := fun e : MEdge m => if he : e ∈ S then c ⟨e,he⟩ else 0
  have one (v) (t : Fin (r+1)) : #{e ∈ S | (e.val.1.1 = v ∨ e.val.1.2 = v) ∧ p e = t} ≤ 2 := by
    let g := fun e : MEdge m => (e,decide (e.val.1.1 = v))
    have aux (e : MEdge m) (he : e ∈ S) (hi : (e.val.1.1 = v ∨ e.val.1.2 = v)) :
        a (⟨e,he⟩,(g e).2) = v := by
      by_cases x : e.val.1.1 = v
      · simp [a,g,x]
      · simp [a,g,x,hi.resolve_left x]
    let B := univ.filter (fun i : S × Bool => a i = v ∧ c i.1 = t)
    have sub : {e ∈ S | (e.val.1.1 = v ∨ e.val.1.2 = v) ∧ p e = t} ⊆ B.image (fun i => i.1.val) := by
      intro e he
      obtain ⟨hs,hi,hp⟩ := mem_filter.mp he
      exact mem_image.mpr ⟨(⟨e,hs⟩,(g e).2),mem_filter.mpr ⟨mem_univ _,aux e hs hi,
        by simpa [p,hs] using hp⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (hc t v))
  refine ⟨S.filter (fun e => p e = 0),filter_subset _ _,fun v => ?_,fun v => ?_⟩
  · simpa [filter_filter,and_comm] using one v 0
  let F := fun t => S.filter (fun e => (e.val.1.1 = v ∨ e.val.1.2 = v) ∧ p e = t)
  let A := (univ : Finset (Fin (r+1))).erase 0
  have sub : {e ∈ S \ {e ∈ S | p e = 0} | (e.val.1.1 = v ∨ e.val.1.2 = v)} ⊆ A.biUnion F := by
    intro e he
    obtain ⟨hs,hi⟩ := mem_filter.mp he
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hs
    exact mem_biUnion.mpr ⟨p e,mem_erase.mpr ⟨fun h0 => hn (mem_filter.mpr ⟨hm,h0⟩),mem_univ _⟩,
      mem_filter.mpr ⟨hm,hi,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (fun t (_ : t ∈ A) => one v t)).trans
    (by simp [A,card_erase_of_mem,Nat.mul_comm])
end

section
variable {n : ℕ} (m : Fin n → Fin n → ℕ) (hs : ∀ a b, m a b = m b a)

include hs in
private theorem edge_set :
    ∃ S : Finset (MEdge m), (∀ e, e ∈ S) ∧
      ∀ v, #{e ∈ S | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ ∑ w, m v w := by
  let h := fun e : MEdge m =>
    (⟨e.val.1.1,e.val.1.2,⟨e.val.2,e.property.2⟩⟩ : Σ v, Σ w, Fin (m v w))
  have hi : Function.Injective h := by
    let inv := fun z : (Σ v, Σ w, Fin (m v w)) => ((z.1,z.2.1),z.2.2.val)
    exact fun _ _ e => Subtype.ext (congrArg inv e)
  let : Fintype (MEdge m) := Fintype.ofInjective h hi
  refine ⟨univ,mem_univ,fun v => ?_⟩
  let X := fun e : MEdge m => e.val.1.1 = v ∨ e.val.1.2 = v
  let w := fun e : MEdge m => if e.val.1.1 = v then e.val.1.2 else e.val.1.1
  have bound (e) (he : X e) : e.val.2 < m v (w e) := by
    unfold w
    split
    · next hv => rw [← hv]; exact e.property.2
    · next hv => rw [hs,← he.resolve_left hv]; exact e.property.2
  let f := fun e : {e // X e} => (⟨w e.val,⟨e.val.val.2,bound e.val e.property⟩⟩ : Σ y, Fin (m v y))
  have inj : Function.Injective f := by
    intro e e' eq
    have hw : w e.val = w e'.val := congrArg Sigma.fst eq
    have he := e.property
    have he' := e'.property
    have lt := e.val.property.1
    have lt' := e'.val.property.1
    refine Subtype.ext (Subtype.ext (Prod.ext (Prod.ext ?_ ?_)
      (congrArg (fun z : Σ y, Fin (m v y) => z.2.val) eq))) <;>
      unfold X at he he' <;> unfold w at hw <;> split_ifs at hw <;> omega
  simpa only [X,Fintype.card_subtype,Fintype.card_sigma,Fintype.card_fin] using
    Fintype.card_le_of_injective f inj
end

/-- Colour the edges of a matching, keeping every conflict of the ambient multigraph. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m k →
    ∀ S : Finset (MEdge m), (∀ v, #{e ∈ S | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ 1) →
    ∃ f : MEdge m → ℕ, (∀ e ∈ S, f e < 3*(k-2)*1/2) ∧
      ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e'

/-- A union of paths and cycles which cannot split into two matchings. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m k →
    ∀ S : Finset (MEdge m), (∀ v, #{e ∈ S | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ 2) →
    (¬ ∃ b : ℕ, 0 < b ∧ b < 2 ∧ ∃ T ⊆ S,
      (∀ v, #{e ∈ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ b) ∧
      (∀ v, #{e ∈ S \ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ 2 - b)) →
    ∃ f : MEdge m → ℕ, (∀ e ∈ S, f e < 3*(k-2)*2/2) ∧
      ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e'

/-- Odd degree budgets at least three, with no nontrivial degree-budget partition. -/
def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m k →
    ∀ S : Finset (MEdge m), ∀ d : ℕ, 3 ≤ d → d % 2 = 1 →
    (∀ v, #{e ∈ S | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ d) →
    (¬ ∃ b : ℕ, 0 < b ∧ b < d ∧ ∃ T ⊆ S,
      (∀ v, #{e ∈ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ b) ∧
      (∀ v, #{e ∈ S \ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ d - b)) →
    ∃ f : MEdge m → ℕ, (∀ e ∈ S, f e < 3*(k-2)*d/2) ∧
      ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e'

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1905_06031.main := by
  intro one two odd k hk n m hs hz hm Δ hd
  have work (d : ℕ) (S : Finset (MEdge m)) (h : (∀ v, #{e ∈ S | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ d)) :
      ∃ f : MEdge m → ℕ, (∀ e ∈ S, f e < 3*(k-2)*d/2) ∧
      ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e' := by
    induction d using Nat.strong_induction_on generalizing S with
    | h d ih =>
      by_cases h0 : d = 0
      · have empty (e : MEdge m) (he : e ∈ S) : False := by
          have hp := card_pos.mpr (show (S.filter (fun x =>
            x.val.1.1 = e.val.1.1 ∨ x.val.1.2 = e.val.1.1)).Nonempty from
              ⟨e,mem_filter.mpr ⟨he,Or.inl rfl⟩⟩)
          exact (Nat.not_lt_of_ge ((h e.val.1.1).trans h0.le)) hp
        exact ⟨fun _ => 0, fun e he => (empty e he).elim,fun e he => (empty e he).elim⟩
      by_cases h1 : d = 1
      · subst d
        exact one k hk n m hs hz hm S h
      by_cases part : ∃ b : ℕ, 0 < b ∧ b < d ∧ ∃ T ⊆ S,
      (∀ v, #{e ∈ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ b) ∧
      (∀ v, #{e ∈ S \ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ d - b)
      · obtain ⟨b,hb,hbd,T,sub,left,right⟩ := part
        obtain ⟨f,hf,cf⟩ := ih b hbd T left
        obtain ⟨g,hg,cg⟩ := ih (d-b) (by omega) (S \ T) right
        let a := 3*(k-2)*b/2
        have quota : a + 3*(k-2)*(d-b)/2 ≤ 3*(k-2)*d/2 := by
          unfold a
          rw [Nat.mul_sub (3*(k-2)) d b]
          have := Nat.mul_le_mul_left (3*(k-2)) hbd.le
          omega
        refine ⟨fun e => if e ∈ T then f e else a + g e,?_,?_⟩
        · intro e he
          dsimp only
          split
          · next ht => have : f e < a := hf e ht; omega
          · next ht => exact lt_of_lt_of_le (Nat.add_lt_add_left (hg _ (mem_sdiff.mpr ⟨he,ht⟩)) _) quota
        intro e he u hu ne hc
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact cf e h₁ u h₂ ne hc
        · have : f e < a := hf e h₁
          omega
        · have : f u < a := hf u h₂
          omega
        · exact fun eq => cg e (mem_sdiff.mpr ⟨he,h₁⟩) u (mem_sdiff.mpr ⟨hu,h₂⟩)
            ne hc (Nat.add_left_cancel eq)
      by_cases h2 : d = 2
      · subst d
        exact two k hk n m hs hz hm S h part
      have ho : d % 2 = 1 := by
        by_contra hn
        let r := d / 2 - 1
        have eq : d = 2*(r+1) := by unfold r; omega
        obtain ⟨T,sub,hl,hr⟩ := even_cut S r (eq ▸ h)
        exact part ⟨2,by omega,by omega,T,sub,hl,fun v => (hr v).trans (by omega)⟩
      exact odd k hk n m hs hz hm S d (by omega) ho h part
  obtain ⟨S,all,bound⟩ := edge_set m hs
  obtain ⟨f,hf,cf⟩ := work Δ S (fun v => (bound v).trans (hd v))
  exact ⟨3*(k-2)*Δ/2, by omega,fun e => ⟨f e,hf e (all e)⟩,
    fun e u ne hc eq => cf e (all e) u (all u) ne hc (congrArg Fin.val eq)⟩
end OMA.R_arxiv_1905_06031_R3
