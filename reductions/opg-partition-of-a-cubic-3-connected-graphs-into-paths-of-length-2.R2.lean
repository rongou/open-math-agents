import OMAStatements.S_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2

/-!
Two-cycle blocks joined by an edge are traceable. Grouping a spanning
2-factor into blocks of this kind gives a P₃ partition when all the block
orders are divisible by three. In particular, disjoint adjacent pairings
of complementary cycle residues remove some nontraceable graphs from the
problem. The two hypotheses distinguish the numerical and adjacency obstructions.
-/

namespace OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R2

open OMA.S_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2

private def slots : Fin 3 ≃ Unit ⊕ Fin 2 where
  toFun i := if i = 1 then Sum.inl () else Sum.inr (if i = 0 then 0 else 1)
  invFun := Sum.elim (fun _ => 1) (fun i => if i = 0 then 0 else 2)
  left_inv i := by fin_cases i <;> decide
  right_inv i := by
    rcases i with (_ | i)
    · simp
    · fin_cases i <;> decide

open scoped Classical in
/-- The neighbors outside the proposed centers of some collection of centers. -/
private noncomputable def available {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (center : Fin k → V) (S : Finset (Fin k)) : Finset V :=
  Finset.univ.filter fun v => v ∉ Set.range center ∧ ∃ i ∈ S, G.Adj (center i) v

/-- A choice of centers extends to a triple partition exactly when its
outside-neighbor sets meet the doubled demand in Hall's theorem. -/
private theorem factor_iff_hall {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hcard : Fintype.card V = 3 * k) :
    HasP3Partition G k ↔
      ∃ center : Fin k → V, Function.Injective center ∧
        ∀ S : Finset (Fin k), 2 * S.card ≤ (available G center S).card := by
  classical
  constructor
  · rintro ⟨e, he⟩
    let c : Fin k → V := fun i => e (i, 1)
    let leaves : Fin k × Fin 2 → V := fun p => e (p.1, slots.symm (Sum.inr p.2))
    have hleaves : Function.Injective leaves := by
      rintro ⟨i,a⟩ ⟨j,b⟩ h
      have hh := e.injective h
      have h₁ : i = j := congrArg Prod.fst hh
      have h₂ : a = b := Sum.inr.inj (slots.symm.injective (congrArg Prod.snd hh))
      exact Prod.ext h₁ h₂
    refine ⟨c, fun i j h => congrArg Prod.fst (e.injective h), ?_⟩
    intro S
    have hsub : ((S ×ˢ (Finset.univ : Finset (Fin 2))).image leaves) ⊆ available G c S := by
      intro v hv
      obtain ⟨⟨i,a⟩, hi, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, i, (Finset.mem_product.mp hi).1, ?_⟩
      · rintro ⟨j, hj⟩
        have h := congrArg (fun p : Fin k × Fin 3 => slots p.2) (e.injective hj)
        change slots 1 = slots (slots.symm (Sum.inr a)) at h
        rw [slots.apply_symm_apply] at h
        change Sum.inl () = Sum.inr a at h
        cases h
      · fin_cases a
        · exact (he i).1.symm
        · exact (he i).2
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hleaves, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, Nat.mul_comm] at hle
  · rintro ⟨c, hc, hall⟩
    let t : Fin k × Fin 2 → Finset V := fun p => available G c {p.1}
    have ht (T : Finset (Fin k × Fin 2)) : T.card ≤ (T.biUnion t).card := by
      let S := T.image Prod.fst
      have h₁ : T.card ≤ 2 * S.card := by
        have hsub : T ⊆ S ×ˢ (Finset.univ : Finset (Fin 2)) := fun ⟨i,a⟩ h =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst h, Finset.mem_univ _⟩
        have hh := Finset.card_le_card hsub
        rwa [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm] at hh
      have h₂ : available G c S ⊆ T.biUnion t := by
        intro v hv
        obtain ⟨_, hv, i, hi, hvi⟩ := Finset.mem_filter.mp hv
        obtain ⟨⟨j,a⟩, hj, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_biUnion.mpr ⟨(j,a), hj, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hv, j, Finset.mem_singleton_self _, hvi⟩⟩
      exact h₁.trans ((hall S).trans (Finset.card_le_card h₂))
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp ht
    have hn (i : Fin k) (j : Fin 2) : f (i,j) ∉ Set.range c :=
      (Finset.mem_filter.mp (hft (i,j))).2.1
    have ha (i : Fin k) (j : Fin 2) : G.Adj (c i) (f (i,j)) := by
      obtain ⟨z, hz, h⟩ := (Finset.mem_filter.mp (hft (i,j))).2.2
      rwa [Finset.mem_singleton.mp hz] at h
    let g : Fin k × Fin 3 → V := fun p => Sum.elim (fun _ => c p.1)
      (fun a => f (p.1,a)) (slots p.2)
    have hg : Function.Injective g := by
      rintro ⟨i,a⟩ ⟨j,b⟩ h
      change Sum.elim _ _ (slots a) = Sum.elim _ _ (slots b) at h
      cases ha' : slots a with
      | inl u =>
        cases hb' : slots b with
        | inl v =>
          rw [ha',hb'] at h
          exact Prod.ext (hc h) (slots.injective (ha'.trans (by simpa using hb'.symm)))
        | inr v =>
          rw [ha',hb'] at h
          exact False.elim (hn j v ⟨i,h⟩)
      | inr u =>
        cases hb' : slots b with
        | inl v =>
          rw [ha',hb'] at h
          exact False.elim (hn i u ⟨j,h.symm⟩)
        | inr v =>
          rw [ha',hb'] at h
          have h' : (i,u) = (j,v) := hf h
          exact Prod.ext (congrArg (fun x : Fin k × Fin 2 => x.1) h') (slots.injective
            (ha'.trans ((congrArg Sum.inr (congrArg Prod.snd h')).trans hb'.symm)))
    have hsame : Fintype.card (Fin k × Fin 3) = Fintype.card V := by
      simp [hcard, Nat.mul_comm]
    have hsurj := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hsame⟩
    let e := Equiv.ofBijective g hsurj
    refine ⟨e, fun i => ?_⟩
    change G.Adj (f (i,0)) (c i) ∧ G.Adj (c i) (f (i,1))
    exact ⟨(ha i 0).symm, ha i 1⟩

/-- A spanning family of vertex-disjoint paths whose orders are divisible by
three gives a factor by grouping consecutive triples separately in each path. -/
private theorem factor_of_trace_blocks {V I : Type} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (k : ℕ) (hcard : Fintype.card V = 3 * k)
    (len : I → ℕ) (e : (Σ i, Fin (len i)) ≃ V) (hdiv : ∀ i, 3 ∣ len i)
    (hadj : ∀ (i : I) (x y : Fin (len i)), y.val = x.val + 1 →
      G.Adj (e ⟨i,x⟩) (e ⟨i,y⟩)) :
    HasP3Partition G k := by
  classical
  let nk (i : I) := len i / 3
  have hs (i : I) : nk i * 3 = len i := Nat.div_mul_cancel (hdiv i)
  let blockEquiv (i : I) : Fin (nk i) × Fin 3 ≃ Fin (len i) :=
    finProdFinEquiv.trans (finCongr (hs i))
  let sep : (Σ i, Fin (nk i)) × Fin 3 ≃ (Σ i, Fin (nk i) × Fin 3) :=
    ⟨fun p => ⟨p.1.1, p.1.2, p.2⟩, fun p => (⟨p.1, p.2.1⟩, p.2.2),
      by intro p; cases p; rfl, by intro p; cases p; rfl⟩
  let grouped := sep.trans ((Equiv.sigmaCongrRight blockEquiv).trans e)
  have hc : Fintype.card (Σ i, Fin (nk i)) = k := by
    have heq := Fintype.card_congr grouped
    rw [Fintype.card_prod, Fintype.card_fin, hcard, Nat.mul_comm 3 k] at heq
    omega
  let index : Fin k ≃ (Σ i, Fin (nk i)) :=
    (finCongr hc.symm).trans (Fintype.equivFin _).symm
  let factor := (Equiv.prodCongr index (Equiv.refl (Fin 3))).trans grouped
  refine ⟨factor, fun j => ?_⟩
  let p := index j
  change G.Adj (e ⟨p.1, blockEquiv p.1 (p.2,0)⟩) (e ⟨p.1, blockEquiv p.1 (p.2,1)⟩) ∧
    G.Adj (e ⟨p.1, blockEquiv p.1 (p.2,1)⟩) (e ⟨p.1, blockEquiv p.1 (p.2,2)⟩)
  constructor <;> apply hadj <;> simp [blockEquiv, finProdFinEquiv] <;> omega

/-- For a fixed spanning set of disjoint cycles, one can pair cycles of
complementary residues using an edge between the two cycles. Every unpaired
cycle must have order divisible by three. The cycle coordinates are chosen
so that each joining edge runs from the last vertex of the first cycle to
the first vertex of its partner. -/
private theorem factor_of_paired_cycles {V I : Type} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (k : ℕ) (hcard : Fintype.card V = 3 * k)
    (a b : I → ℕ) (e : (Σ i, Fin (a i) ⊕ Fin (b i)) ≃ V)
    (hdiv : ∀ i, 3 ∣ a i + b i)
    (ha : ∀ (i : I) (x y : Fin (a i)), y.val = (x.val + 1) % a i →
      G.Adj (e ⟨i,Sum.inl x⟩) (e ⟨i,Sum.inl y⟩))
    (hb : ∀ (i : I) (x y : Fin (b i)), y.val = (x.val + 1) % b i →
      G.Adj (e ⟨i,Sum.inr x⟩) (e ⟨i,Sum.inr y⟩))
    (join : ∀ (i : I) (x : Fin (a i)) (y : Fin (b i)),
      x.val + 1 = a i → y.val = 0 →
      G.Adj (e ⟨i,Sum.inl x⟩) (e ⟨i,Sum.inr y⟩)) :
    HasP3Partition G k := by
  classical
  let sep (i : I) : Fin (a i + b i) ≃ Fin (a i) ⊕ Fin (b i) := finSumFinEquiv.symm
  let ee := (Equiv.sigmaCongrRight sep).trans e
  refine factor_of_trace_blocks G k hcard (fun i => a i + b i) ee hdiv ?_
  intro i x y hxy
  obtain ⟨u,rfl⟩ := (sep i).symm.surjective x
  obtain ⟨v,rfl⟩ := (sep i).symm.surjective y
  change G.Adj (e ⟨i, sep i ((sep i).symm u)⟩) (e ⟨i, sep i ((sep i).symm v)⟩)
  simp only [Equiv.apply_symm_apply]
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      have hh : v.val = u.val + 1 := hxy
      exact ha i u v (by rw [hh, Nat.mod_eq_of_lt (hh ▸ v.isLt)])
    | inr v =>
      have hh : a i + v.val = u.val + 1 := hxy
      exact join i u v (by have := u.isLt; omega) (by have := u.isLt; omega)
  | inr u =>
    cases v with
    | inl v =>
      have hh : v.val = a i + u.val + 1 := hxy
      exact False.elim (by have := v.isLt; omega)
    | inr v =>
      have hh : a i + v.val = a i + u.val + 1 := hxy
      have hv : v.val = u.val + 1 := by omega
      exact hb i u v (by rw [hv, Nat.mod_eq_of_lt (hv ▸ v.isLt)])


/-- A spanning 2-factor has equally many length-one and length-two residues. -/
private def balanced {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (len : Fin n → ℕ) (e : (Σ i, Fin (len i)) ≃ V),
    (∀ i, 3 ≤ len i) ∧
    (∀ (i : Fin n) (x y : Fin (len i)), y.val = (x.val + 1) % len i →
      G.Adj (e ⟨i,x⟩) (e ⟨i,y⟩)) ∧
    (Finset.univ.filter fun i => len i % 3 = 1).card =
      (Finset.univ.filter fun i => len i % 3 = 2).card

/-- In a paired 2-factor, each block has either a single cycle of order
divisible by three or two cycles of complementary residues joined by an edge. -/
private def paired {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → ℕ) (e : (Σ i, Fin (a i) ⊕ Fin (b i)) ≃ V),
    (∀ i, 3 ≤ a i ∧
      ((b i = 0 ∧ a i % 3 = 0) ∨ (3 ≤ b i ∧ a i % 3 = 1 ∧ b i % 3 = 2))) ∧
    (∀ (i : Fin n) (x y : Fin (a i)), y.val = (x.val + 1) % a i →
      G.Adj (e ⟨i,Sum.inl x⟩) (e ⟨i,Sum.inl y⟩)) ∧
    (∀ (i : Fin n) (x y : Fin (b i)), y.val = (x.val + 1) % b i →
      G.Adj (e ⟨i,Sum.inr x⟩) (e ⟨i,Sum.inr y⟩)) ∧
    (∀ (i : Fin n) (x : Fin (a i)) (y : Fin (b i)),
      x.val + 1 = a i → y.val = 0 →
      G.Adj (e ⟨i,Sum.inl x⟩) (e ⟨i,Sum.inr y⟩))

private theorem solve_paired {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hcard : Fintype.card V = 3 * k) (h : paired G) :
    HasP3Partition G k := by
  obtain ⟨n,a,b,e,hs,ha,hb,hjoin⟩ := h
  refine factor_of_paired_cycles G k hcard a b e ?_ ha hb hjoin
  intro i
  rcases (hs i).2 with hh | hh
  · omega
  · omega

/-- When no 2-factor has balanced counts of complementary residues,
find a center set with doubled outside-neighborhood expansion. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    Fintype.card V = 3 * k → G.IsRegularOfDegree 3 → IsKConnected G 3 →
    ¬ balanced G →
    ∃ c : Fin k → V, Function.Injective c ∧
      ∀ S : Finset (Fin k), 2 * S.card ≤ (available G c S).card

/-- When balanced 2-factors exist but none has an adjacency pairing of the
complementary residues, find a center set with doubled expansion. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    Fintype.card V = 3 * k → G.IsRegularOfDegree 3 → IsKConnected G 3 →
    balanced G → ¬ paired G →
    ∃ c : Fin k → V, Function.Injective c ∧
      ∀ S : Finset (Fin k), 2 * S.card ≤ (available G c S).card


theorem main : H1 → H2 → type_of% @OMA.S_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2.main := by
  intro h1 h2 V _ G _ k hn hd hc
  by_cases hp : paired G
  · exact solve_paired G k hn hp
  apply (factor_iff_hall G k hn).mpr
  by_cases hb : balanced G
  · exact h2 V G k hn hd hc hb hp
  · exact h1 V G k hn hd hc hb

end OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R2
