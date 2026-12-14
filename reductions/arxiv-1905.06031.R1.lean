import OMAStatements.S_arxiv_1905_06031

open OMA.S_arxiv_1905_06031
namespace OMA.R_arxiv_1905_06031_R1

theorem align {I : Type*} {q : ℕ} (f g : I → Fin q)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ π : Equiv.Perm (Fin q), ∀ i, π (f i) = g i := by
  classical
  let a := Equiv.ofInjective f hf
  let b := Equiv.ofInjective g hg
  let e : Set.range f ≃ Set.range g := a.symm.trans b
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (f i) ⟨i,rfl⟩]
  change (b (a.symm (a i))).val = g i
  rw [a.symm_apply_apply]
  rfl

/-- A parent-before-child ordering of a bag tree permits simultaneous alignment
of all its local colorings. Each overlap lies in one earlier bag; only the two
color maps on the overlap must be injective. The local relations may differ. -/
theorem glue_ordered_bags {α : Type*} {q N : ℕ} (bag : ℕ → Set α)
    (color : ℕ → α → Fin q)
    (parents : ∀ i, 0 < i → i < N → ∃ p < i,
      let overlap := {x : α | x ∈ bag i ∧ ∃ j < i, x ∈ bag j}
      overlap ⊆ bag p ∧ Set.InjOn (color i) overlap ∧ Set.InjOn (color p) overlap) :
    ∃ f : α → Fin q, ∀ j < N, ∃ π : Equiv.Perm (Fin q),
      ∀ x ∈ bag j, f x = π (color j x) := by
  classical
  have step (k : ℕ) (hk : k ≤ N) : ∃ f : α → Fin q, ∀ j < k,
      ∃ π : Equiv.Perm (Fin q), ∀ x ∈ bag j, f x = π (color j x) := by
    induction k with
    | zero => exact ⟨color 0,fun j h => (Nat.not_lt_zero j h).elim⟩
    | succ k ih =>
      by_cases h0 : k=0
      · subst k
        refine ⟨color 0,fun j hj => ?_⟩
        obtain rfl : j=0 := by omega
        exact ⟨Equiv.refl _,fun _ _ => rfl⟩
      obtain ⟨old,old_mem⟩ := ih (by omega)
      let used := {x : α | ∃ j < k, x ∈ bag j}
      let I := {x : α | x ∈ bag k ∧ x ∈ used}
      obtain ⟨p,hp,sub,hi,hp'⟩ := parents k (by omega) (by omega)
      obtain ⟨σ,per⟩ := old_mem p hp
      have fi : Function.Injective (fun x : I => color k x.val) := by
        intro a b e
        exact Subtype.ext (hi a.property b.property e)
      have fo : Function.Injective (fun x : I => old x.val) := by
        intro a b he
        change old a.val = old b.val at he
        rw [per a.val (sub a.property),per b.val (sub b.property)] at he
        exact Subtype.ext (hp' a.property b.property (σ.injective he))
      obtain ⟨π,hπ⟩ := align (fun x : I => color k x.val) (fun x : I => old x.val) fi fo
      let f := fun x => if x ∈ used then old x else π (color k x)
      refine ⟨f,fun j hj => ?_⟩
      by_cases h : j=k
      · subst j
        refine ⟨π,fun x hx => ?_⟩
        by_cases mem : x ∈ used
        · exact (if_pos mem).trans (hπ ⟨x,hx,mem⟩).symm
        · exact if_neg mem
      have jlt : j<k := by omega
      obtain ⟨σ,hσ⟩ := old_mem j jlt
      refine ⟨σ,fun x hx => ?_⟩
      have mem : x ∈ used := ⟨j,jlt,hx⟩
      exact (if_pos mem).trans (hσ x hx)
  exact step N le_rfl


/-- Color two pieces with the same palette by matching its names on their common clique. -/
theorem glue {α : Type*} [DecidableEq α] {R : α → α → Prop} {q : ℕ}
    (A B : Finset α)
    (cover : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → R x y →
      (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    (clique : ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ≠ y → R x y)
    (f g : α → Fin q)
    (hf : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y → f x ≠ f y)
    (hg : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → R x y → g x ≠ g y) :
    ∃ h : α → Fin q, ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → R x y → h x ≠ h y := by
  classical
  let I := ↥(A ∩ B)
  have inj (h : α → Fin q) (ok : ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ≠ y → h x ≠ h y) :
      Function.Injective (fun i : I => h i.val) := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    exact ok _ i.property _ j.property hn he
  obtain ⟨π,hπ⟩ := align (fun i : I => g i.val) (fun i : I => f i.val)
    (inj g (fun x hx y hy hn => hg x (Finset.mem_inter.mp hx).2 y
      (Finset.mem_inter.mp hy).2 hn (clique x hx y hy hn)))
    (inj f (fun x hx y hy hn => hf x (Finset.mem_inter.mp hx).1 y
      (Finset.mem_inter.mp hy).1 hn (clique x hx y hy hn)))
  let h := fun x => if x ∈ A then f x else π (g x)
  have hA (x) (hx : x ∈ A) : h x = f x := if_pos hx
  have hB (x) (hx : x ∈ B) : h x = π (g x) := by
    by_cases ha : x ∈ A
    · exact (hA x ha).trans (hπ ⟨x,Finset.mem_inter.mpr ⟨ha,hx⟩⟩).symm
    · exact if_neg ha
  refine ⟨h, fun x hx y hy hn hr => ?_⟩
  rcases cover x hx y hy hn hr with hh|hh
  · rw [hA x hh.1, hA y hh.2]
    exact hf x hh.1 y hh.2 hn hr
  · rw [hB x hh.1,hB y hh.2]
    exact π.injective.ne (hg x hh.1 y hh.2 hn hr)

theorem finite_edges {n Δ : ℕ} {m : Fin n → Fin n → ℕ}
    (deg : ∀ v, ∑ w, m v w ≤ Δ) : Finite (MEdge m) := by
  let emb (x : MEdge m) : (Fin n × Fin n) × Fin Δ :=
    (x.val.1, ⟨x.val.2, lt_of_lt_of_le x.property.2 ((Finset.single_le_sum
      (f := m x.val.1.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.val.1.2)).trans
      (deg x.val.1.1))⟩)
  apply Finite.of_injective emb
  intro x y h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z : (Fin n × Fin n) × Fin Δ => z.1) h) (congrArg (fun z => z.2.val) h)


/-- Formal version of the strong clique bound (Theorem 7 in the source paper). -/
def H1 : Prop := ∀ k : ℕ, 4 ≤ k → ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m k →
    ∀ Δ : ℕ, (∀ v, ∑ w, m v w ≤ Δ) → ∀ S : Finset (MEdge m),
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Conflict m x y) →
      2 * S.card ≤ 3 * (k-2) * Δ

open scoped Classical

/-- Residual instances are induced conflict atoms with chromatic number greater
than their clique number, no clique cutset, and no low-degree vertex. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m k →
    ∀ Δ : ℕ, (∀ v, ∑ w, m v w ≤ Δ) → ∀ q : ℕ, q+1 = 3*(k-2)*Δ/2 →
    ∀ S : Finset (MEdge m),
    (∀ A B : Finset (MEdge m), A ∪ B = S → A.card < S.card → B.card < S.card →
      (∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ≠ y → Conflict m x y) →
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Conflict m x y ∧ ¬(x ∈ A ∧ y ∈ A) ∧ ¬(x ∈ B ∧ y ∈ B)) →
    (∀ x ∈ S, q+1 ≤ (S.filter (fun y => y ≠ x ∧ Conflict m x y)).card) →
    (¬∃ T : Finset (MEdge m), T ⊆ S ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Conflict m x y) ∧
      ∃ f : ↥S → Fin T.card, ∀ x y, x ≠ y → Conflict m x.val y.val → f x ≠ f y) →
    ∃ f : MEdge m → Fin (q+1), ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Conflict m x y → f x ≠ f y

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_06031.main := by
  classical
  intro hc ha k hk n m sym loop minor Δ deg
  have := finite_edges deg
  let _ := Fintype.ofFinite (MEdge m)
  let c := 3*(k-2)*Δ/2
  have bound : 2*c ≤ 3*(k-2)*Δ := by dsimp [c]; omega
  refine ⟨c,bound,?_⟩
  cases eq : c with
  | zero =>
    have empty (e : MEdge m) : False := by
      have h := hc k hk n m sym loop minor Δ deg {e} (by simp)
      simp only [Finset.card_singleton] at h
      dsimp [c] at eq
      omega
    exact ⟨fun e => (empty e).elim, fun e => (empty e).elim⟩
  | succ q =>
    let good (S : Finset (MEdge m)) := ∃ f : MEdge m → Fin (q+1),
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Conflict m x y → f x ≠ f y
    have all (S : Finset (MEdge m)) : good S := by
      induction S using Finset.strongInductionOn
      rename_i S ih
      case _ =>
        by_contra bad
        apply bad
        apply ha k hk n m sym loop minor Δ deg q eq.symm S
        · intro A B union hA hB cl
          by_contra! h
          have subA : A ⊆ S := union ▸ Finset.subset_union_left
          have subB : B ⊆ S := union ▸ Finset.subset_union_right
          obtain ⟨f,hf⟩ := ih A (Finset.ssubset_iff_subset_ne.mpr ⟨subA,by intro hh; subst A; omega⟩)
          obtain ⟨g,hg⟩ := ih B (Finset.ssubset_iff_subset_ne.mpr ⟨subB,by intro hh; subst B; omega⟩)
          apply bad
          rw [← union]
          apply glue A B _ cl f g hf hg
          intro x hx y hy hn hr
          have hh := h x (union ▸ hx) y (union ▸ hy) hn hr
          tauto
        · intro x hx
          by_contra! few
          let N := S.filter (fun y => y ≠ x ∧ Conflict m x y)
          have small : N.card < q+1 := few
          obtain ⟨f,hf⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
          have hmiss : ∃ a : Fin (q+1), a ∉ N.image f := by
            by_contra! h
            have eqall : N.image f = Finset.univ := Finset.eq_univ_of_forall h
            have h' := Finset.card_image_le (s := N) (f := f)
            rw [eqall,Finset.card_univ,Fintype.card_fin] at h'
            omega
          obtain ⟨a,miss⟩ := hmiss
          apply bad
          refine ⟨fun y => if y = x then a else f y, ?_⟩
          have avoids (y) (hy : y ∈ S) (hn : y ≠ x) (hr : Conflict m x y) : a ≠ f y := by
            intro e
            apply miss
            exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy,hn,hr⟩,e.symm⟩
          intro u hu v hv ne hr
          by_cases hux : u=x
          · subst u
            simpa [ne.symm] using avoids v hv ne.symm hr
          by_cases hvx : v=x
          · subst v
            obtain ⟨a,ha,b,hb,hh⟩ := hr
            have rev : Conflict m x u := ⟨b,hb,a,ha,hh.elim (fun e => Or.inl e.symm)
              (fun h => Or.inr (sym a b ▸ h))⟩
            simpa [ne] using (avoids u hu ne rev).symm
          simpa [hux,hvx] using hf u (Finset.mem_erase.mpr ⟨hux,hu⟩) v
            (Finset.mem_erase.mpr ⟨hvx,hv⟩) ne hr
        · rintro ⟨T,_,cl,f,hf⟩
          have hT := hc k hk n m sym loop minor Δ deg T cl
          have small : T.card ≤ q+1 := by dsimp [c] at eq; omega
          apply bad
          refine ⟨fun x => if h : x ∈ S then Fin.castLE small (f ⟨x,h⟩) else 0, ?_⟩
          intro x hx y hy hn hr
          simp only [dif_pos hx, dif_pos hy]
          intro same
          exact hf ⟨x,hx⟩ ⟨y,hy⟩ (fun e => hn (congrArg Subtype.val e)) hr
            (Fin.ext (congrArg (fun z : Fin (q+1) => z.val) same))
    obtain ⟨f,hf⟩ := all Finset.univ
    exact ⟨f,fun x y hn hr => hf x (Finset.mem_univ _) y (Finset.mem_univ _) hn hr⟩

end OMA.R_arxiv_1905_06031_R1
