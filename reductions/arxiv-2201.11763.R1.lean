import OMAStatements.S_arxiv_2201_11763

namespace OMA.R_arxiv_2201_11763_R1

open Finset MvPolynomial OMA.S_arxiv_2201_11763
open scoped Classical

/-- Recover an ordinary tree from the distribution of sizes of ordered stable partitions. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)), G.IsTree → H.IsTree →
    (∀ p : Fin n →₀ ℕ,
      #{c : Fin n → Fin n | (∀ u v, G.Adj u v → c u ≠ c v) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p} =
      #{c : Fin n → Fin n | (∀ u v, H.Adj u v → c u ≠ c v) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p}) →
    Nonempty (G ≃g H)

/-- On one fixed tree, distinguish orientations by strict descending maps and the
aggregate of the same statistic over all ways to reverse a single edge. -/
def H2 : Prop :=
  ∀ (n : ℕ) (D E : Fin n → Fin n → Prop), IsDirTree D → IsDirTree E →
    Nonempty (SimpleGraph.fromRel D ≃g SimpleGraph.fromRel E) →
    (∀ p : Fin n →₀ ℕ,
      #{c : Fin n → Fin n | (∀ u v, D u v → c v < c u) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p} =
      #{c : Fin n → Fin n | (∀ u v, E u v → c v < c u) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p}) →
    (∀ p : Fin n →₀ ℕ,
      (∑ a : Fin n × Fin n, #{c : Fin n → Fin n |
        (D a.1 a.2 ∧ c a.1 < c a.2 ∧ ∀ u v, D u v → (u,v) ≠ a → c v < c u) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p}) =
      (∑ a : Fin n × Fin n, #{c : Fin n → Fin n |
        (E a.1 a.2 ∧ c a.1 < c a.2 ∧ ∀ u v, E u v → (u,v) ≠ a → c v < c u) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p})) →
    ∃ e : Fin n ≃ Fin n, ∀ u v, D u v ↔ E (e u) (e v)

section
variable {n m N : ℕ}

theorem weight (c : Fin n → Fin N) (s : Finset (Fin n)) :
    (∏ v ∈ s, (X (c v) : MvPolynomial (Fin N) (Polynomial ℤ))) =
    monomial (∑ v ∈ s, Finsupp.single (c v) 1) 1 := by
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, X, monomial_mul, one_mul]

theorem mass (c : Fin n → Fin N) :
    ∑ i, (∑ v, Finsupp.single (c v) (1 : ℕ)) i = n := by
  simp_rw [Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

theorem fiber (D : Fin n → Fin n → Prop) (p : Fin N →₀ ℕ) :
    coeff p (chromQuasi D N) =
    ∑ c ∈ univ.filter (fun c : Fin n → Fin N => (∀ u v, D u v → c u ≠ c v) ∧
      (∑ v, Finsupp.single (c v) (1 : ℕ)) = p), Polynomial.X ^ asc D c := by
  rw [chromQuasi, coeff_sum, ← filter_filter]
  simp_rw [weight, C_mul_monomial, mul_one, coeff_monomial]
  simp only [sum_filter]

theorem ordinary (D : Fin n → Fin n → Prop) (p : Fin N →₀ ℕ) :
    Polynomial.eval 1 (coeff p (chromQuasi D N)) =
    ((#{c : Fin n → Fin N | (∀ u v, D u v → c u ≠ c v) ∧
      (∑ v, Finsupp.single (c v) (1 : ℕ)) = p} : ℕ) : ℤ) := by
  rw [fiber, Polynomial.eval_finsetSum]
  simp

theorem layer (D : Fin n → Fin n → Prop) (p : Fin N →₀ ℕ) (j : ℕ) :
    (coeff p (chromQuasi D N)).coeff j =
    ((#{c : Fin n → Fin N | ((∀ u v, D u v → c u ≠ c v) ∧
      (∑ v, Finsupp.single (c v) (1 : ℕ)) = p) ∧ j = asc D c} : ℕ) : ℤ) := by
  rw [fiber, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [sum_boole, filter_filter]

theorem constantTerm (D : Fin n → Fin n → Prop) (p : Fin N →₀ ℕ) :
    (coeff p (chromQuasi D N)).coeff 0 =
    ((#{c : Fin n → Fin N | (∀ u v, D u v → c v < c u) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p} : ℕ) : ℤ) := by
  rw [layer]
  congr 2
  ext c
  simp only [mem_filter, mem_univ, true_and, asc, eq_comm (a := 0), card_eq_zero,
    filter_eq_empty_iff]
  constructor
  · rintro ⟨⟨hc, hp⟩, h⟩
    exact ⟨fun u v huv => lt_of_le_of_ne (le_of_not_gt (fun e =>
      @h (u,v) trivial ⟨huv,e⟩)) (hc u v huv).symm, hp⟩
  · rintro ⟨hc, hp⟩
    exact ⟨⟨fun u v huv => (hc u v huv).ne', hp⟩, fun {_} _ h => (hc _ _ h.1).not_gt h.2⟩

theorem singleFlip (D : Fin n → Fin n → Prop) (c : Fin n → Fin N) (p : Fin N →₀ ℕ) :
    #{a : Fin n × Fin n |
      (D a.1 a.2 ∧ c a.1 < c a.2 ∧ ∀ u v, D u v → (u,v) ≠ a → c v < c u) ∧
      (∑ v, Finsupp.single (c v) (1 : ℕ)) = p} =
    if ((∀ u v, D u v → c u ≠ c v) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p) ∧ 1 = asc D c then 1 else 0 := by
  let A := univ.filter (fun a : Fin n × Fin n => D a.1 a.2 ∧ c a.1 < c a.2)
  by_cases h : ((∀ u v, D u v → c u ≠ c v) ∧ (∑ v, Finsupp.single (c v) (1 : ℕ)) = p) ∧ 1 = asc D c
  · rw [if_pos h]
    change _ ∧ 1 = A.card at h
    obtain ⟨⟨hc,hp⟩,hA⟩ := h
    obtain ⟨a,ha⟩ := card_eq_one.mp hA.symm
    have only : ∀ b : Fin n × Fin n, D b.1 b.2 → c b.1 < c b.2 → b = a := by
      intro b hd hlt
      have hb : b ∈ A := mem_filter.mpr ⟨mem_univ _, hd,hlt⟩
      rwa [ha, mem_singleton] at hb
    have aa : a ∈ A := by rw [ha]; exact mem_singleton_self _
    obtain ⟨_,hd,hlt⟩ := mem_filter.mp aa
    apply card_eq_one.mpr
    refine ⟨a, ?_⟩
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · exact fun hb => only b hb.1.1 hb.1.2.1
    · rintro rfl
      exact ⟨⟨hd,hlt,fun u v huv hne => lt_of_le_of_ne (le_of_not_gt
        (fun e => hne (only (u,v) huv e))) (hc u v huv).symm⟩,hp⟩
  · rw [if_neg h]
    change ¬ (_ ∧ 1 = A.card) at h
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨a,b⟩ _ ⟨⟨hab,hlt,ho⟩,hp⟩
    apply h
    refine ⟨⟨?_,hp⟩, Eq.symm (card_eq_one.mpr ⟨(a,b), ?_⟩)⟩
    · intro u v huv
      by_cases he : (u,v) = (a,b)
      · cases Prod.mk.inj he with
        | intro h₁ h₂ => subst u; subst v; exact hlt.ne
      · exact (ho _ _ huv he).ne'
    · ext ⟨u,v⟩
      simp only [A, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · exact fun he => Classical.byContradiction fun hne => (ho u v he.1 hne).not_gt he.2
      · intro he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨hab,hlt⟩

theorem linearTerm (D : Fin n → Fin n → Prop) (p : Fin N →₀ ℕ) :
    (coeff p (chromQuasi D N)).coeff 1 =
    ((∑ a : Fin n × Fin n, #{c : Fin n → Fin N |
        (D a.1 a.2 ∧ c a.1 < c a.2 ∧ ∀ u v, D u v → (u,v) ≠ a → c v < c u) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p} : ℕ) : ℤ) := by
  rw [layer]
  apply Int.ofNat_inj.mpr
  simp_rw [card_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro c _
  rw [← card_filter, singleFlip]

theorem sameOrder (D : Fin n → Fin n → Prop) (E : Fin m → Fin m → Prop)
    (hd : IsDirTree D) (h : chromQuasi D n = chromQuasi E n) : n = m := by
  let p := ∑ v : Fin n, Finsupp.single v (1 : ℕ)
  have he := congrArg (fun f => Polynomial.eval 1 (coeff p f)) h
  change Polynomial.eval 1 (coeff p (chromQuasi D n)) =
    Polynomial.eval 1 (coeff p (chromQuasi E n)) at he
  rw [ordinary, ordinary, Int.ofNat_inj] at he
  have hp : 0 < #{c : Fin n → Fin n | (∀ u v, D u v → c u ≠ c v) ∧
      (∑ v, Finsupp.single (c v) (1 : ℕ)) = p} := by
    refine card_pos.mpr ⟨id, mem_filter.mpr ⟨mem_univ _, ?_, rfl⟩⟩
    intro u v huv huv'
    change u = v at huv'
    subst v
    exact hd.1 _ _ huv huv
  rw [he] at hp
  obtain ⟨c,hc⟩ := card_pos.mp hp
  have hw := (mem_filter.mp hc).2.2
  calc
    n = ∑ i, p i := (mass (id : Fin n → Fin n)).symm
    _ = m := by rw [← hw]; exact mass c

theorem underlying (D : Fin n → Fin n → Prop) (hd : IsDirTree D) (p : Fin N →₀ ℕ)
    (G : SimpleGraph (Fin n)) (hg : G = SimpleGraph.fromRel D) :
    Polynomial.eval 1 (coeff p (chromQuasi D N)) =
    ((#{c : Fin n → Fin N | (∀ u v, G.Adj u v → c u ≠ c v) ∧
        (∑ v, Finsupp.single (c v) (1 : ℕ)) = p} : ℕ) : ℤ) := by
  rw [ordinary]
  congr 2
  ext c
  simp only [mem_filter, mem_univ, true_and, hg, SimpleGraph.fromRel_adj]
  apply and_congr_left
  intro _
  constructor
  · intro hc u v hu
    exact hu.2.elim (hc u v) (fun h => (hc v u h).symm)
  · intro hc u v hu
    apply hc u v
    refine ⟨?_, Or.inl hu⟩
    rintro rfl
    exact hd.1 _ _ hu hu

/-- It suffices to specialize only to the number of vertices of the first tree. -/
theorem oneAlphabet (h₁ : H1) (h₂ : H2) (D : Fin n → Fin n → Prop)
    (E : Fin m → Fin m → Prop) (hd : IsDirTree D) (he : IsDirTree E)
    (h : chromQuasi D n = chromQuasi E n) :
    ∃ e : Fin n ≃ Fin m, ∀ u v, D u v ↔ E (e u) (e v) := by
  have ho := sameOrder D E hd h
  subst m
  apply h₂ n D E hd he
  · apply h₁ n _ _ hd.2 he.2
    intro p
    apply Int.ofNat_inj.mp
    rw [← underlying D hd p _ rfl, ← underlying E he p _ rfl, h]
  · intro p
    apply Int.ofNat_inj.mp
    rw [← constantTerm, ← constantTerm, h]
  · intro p
    apply Int.ofNat_inj.mp
    rw [← linearTerm, ← linearTerm, h]

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2201_11763.main := by
  intro h₁ h₂ n m D E hd he h
  exact oneAlphabet h₁ h₂ D E hd he (h n)

end OMA.R_arxiv_2201_11763_R1
