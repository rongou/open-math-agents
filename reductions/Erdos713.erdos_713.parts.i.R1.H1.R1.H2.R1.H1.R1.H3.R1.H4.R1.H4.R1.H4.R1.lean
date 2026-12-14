import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1

/-!
Iterating vertex substitution at the apex of a complete one-versus-two
base gives an ordered sequence of levels. Every prescribed triple has
one vertex below two distinct vertices in the same higher level.
-/
open SimpleGraph Finset Filter Asymptotics
open scoped Classical Topology

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1

/-- Sharp upper bound for the three-witness expansion of a finite sequence of levels. -/
def H1 : Prop := ∀ (s h : ℕ) (b : Fin s → Fin h), ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    (extremalNumber n (SimpleGraph.fromRel (fun (a z : Fin s ⊕ ({e : Finset (Fin s) // e.card=3 ∧ ∃ i j k, b i<b j ∧ b j=b k ∧ j≠k ∧ e={i,j,k}} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ z=Sum.inr (e,k) ∧ i ∈ e.val)) : ℝ) ≤ (1+ε)*(1/2)*(n:ℝ)^(5/3:ℝ)

/-- Matching Brown lower bound. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (1-ε)*(1/2)*(n:ℝ)^(5/3:ℝ) ≤ (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ)

/-- The inherited residual with no Thomsen graph. -/
def H3 : Prop := let K := fun a b : ℕ => completeBipartiteGraph (Fin a) (Fin b)
  let book := fun s a b : ℕ => fromRel (fun (u v : Option (Fin s × (Fin a ⊕ Fin b))) =>
    ∃ i j, u = some (i,Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i,Sum.inr k)))
  let cube := fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) =>
    ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))
  ∀ (r : ℕ) (J : SimpleGraph (Fin r)), J.IsBipartite → J.Connected →
    (∀ v, 2 ≤ J.degree v) → 5 ≤ r → 6 ≤ J.edgeFinset.card → K 2 2 ⊑ J →
    ¬ Nonempty (J ≃g K 2 2) → (∀ p : ℕ, p.Prime → p^3 ≤ extremalNumber (2*p^2) J) →
    ¬ (∃ c : Fin r → Bool, (∀ x y, J.Adj x y → c x ≠ c y) ∧ (∀ v, c v = true → J.degree v ≤ 2) ∧
      ∃ a b u v, a ≠ b ∧ u ≠ v ∧ c a = false ∧ c b = false ∧ J.Adj a u ∧ J.Adj b u ∧ J.Adj a v ∧ J.Adj b v) →
    ¬ (∃ s m : ℕ, 1 ≤ s ∧ 1 ≤ m ∧ K 2 (m+1) ⊑ J ∧ J ⊑ book s 2 m) →
    ¬ (∃ s : ℕ, 1 ≤ s ∧ K 3 3 ⊑ J ∧ J ⊑ book s 3 2) →
    ¬ (cube ⊑ J ∧ J ⊑ cube) →
    ¬ (K 3 3 ⊑ J) →
    Tendsto (fun n : ℕ => (extremalNumber n J : ℝ)/n) atTop atTop →
    ∃ α c : ℝ, α ∈ Set.Ioo 1 2 ∧ 0<c ∧ IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n J : ℝ)) (fun n => c*(n:ℝ)^α)

/-- The inherited Thomsen-containing residual after excluding the layered class. -/
def H4 : Prop := let K := fun a b : ℕ => completeBipartiteGraph (Fin a) (Fin b)
  let book := fun s a b : ℕ => fromRel (fun (u v : Option (Fin s × (Fin a ⊕ Fin b))) =>
  ∃ i j, u = some (i,Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i,Sum.inr k)))
  let cube := fromRel (fun (a b : Unit ⊕ (Fin 3 ⊕ Fin 3)) =>
  ∃ i, b = Sum.inr (Sum.inl i) ∧ (a = Sum.inl () ∨ ∃ j, a = Sum.inr (Sum.inr j) ∧ i ≠ j))
  ∀ (r : ℕ) (J : SimpleGraph (Fin r)), J.IsBipartite → J.Connected →
  K 3 3 ⊑ J → (∀ v, 2 ≤ J.degree v) → (∀ p : ℕ, p.Prime → p^3 ≤ extremalNumber (2*p^2) J) →
  ¬ (∃ s m : ℕ, 1 ≤ s ∧ 1 ≤ m ∧ K 2 (m+1) ⊑ J ∧ J ⊑ book s 2 m) →
  ¬ (∃ s : ℕ, 1 ≤ s ∧ K 3 3 ⊑ J ∧ J ⊑ book s 3 2) →
  ¬ (cube ⊑ J ∧ J ⊑ cube) →
  ¬ (∃ s : ℕ, 2 ≤ s ∧ J ⊑ fromRel (fun (a b : Option (Fin s) ⊕ Option ({p : Fin s × Fin s // p.1 < p.2} × Fin 2)) =>
    ∃ i w, a = Sum.inl i ∧ b = Sum.inr w ∧
    ∀ j p k, i = some j → w = some (p,k) → j = p.1.1 ∨ j = p.1.2)) →
  ¬ (∃ (s : ℕ) (c : (Fin s → Bool) ⊕ (Fin s → Fin s → Fin 3)), J ⊑ fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3 ∧ c.elim
    (fun (b : Fin s → Bool) => (∃ i ∈ e, b i = true) ∧ ∃ i ∈ e, b i = false)
    (fun (q : Fin s → Fin s → Fin 3) => ∃ i j k, i<j ∧ j<k ∧ e={i,j,k} ∧ q i j=0 ∧ q i k=1 ∧ q j k=2)} × Fin 3)) =>
    ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)) →
  ¬ (∃ (s h : ℕ) (b : Fin s → Fin h), J ⊑ (fromRel (fun (a z : Fin s ⊕ ({e : Finset (Fin s) // e.card=3 ∧ ∃ i j k, b i<b j ∧ b j=b k ∧ j≠k ∧ e={i,j,k}} × Fin 3)) =>
    ∃ i e k, a=Sum.inl i ∧ z=Sum.inr (e,k) ∧ i ∈ e.val))) →
  Tendsto (fun n : ℕ => (extremalNumber n J : ℝ)/n) atTop atTop →
  ∃ α c : ℝ, α ∈ Set.Ioo 1 2 ∧ 0<c ∧ IsEquivalent atTop
    (fun n : ℕ => (extremalNumber n J : ℝ)) (fun n => c*(n:ℝ)^α)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro upper brown absent remain
  unfold OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4
  dsimp only
  intro r J bip conn deg r5 e6 c4 square primes thin twin book cube old growth
  by_cases has : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ J
  · by_cases layered : ∃ (s h : ℕ) (b : Fin s → Fin h), J ⊑ (SimpleGraph.fromRel (fun (a z : Fin s ⊕ ({e : Finset (Fin s) // e.card=3 ∧ ∃ i j k, b i<b j ∧ b j=b k ∧ j≠k ∧ e={i,j,k}} × Fin 3)) =>
      ∃ i e k, a=Sum.inl i ∧ z=Sum.inr (e,k) ∧ i ∈ e.val))
    · obtain ⟨s,h,b,outer⟩ := layered
      refine ⟨5/3,1/2,by norm_num,by norm_num,?_⟩
      apply E713Twin.squeeze (fun n => (extremalNumber n J : ℝ)) (1/2) (5/3) (by norm_num)
      · intro ε he
        exact (upper s h b ε he).mono fun n hn => le_trans (by exact_mod_cast outer.extremalNumber_le) hn
      · intro ε he
        exact (brown ε he).mono fun n hn => hn.trans (by exact_mod_cast has.extremalNumber_le)
    · exact remain r J bip conn has deg primes twin book cube (old has).1 (old has).2 layered growth
  · exact absent r J bip conn deg r5 e6 c4 square primes thin twin book cube has growth

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
