import FormalConjectures.ErdosProblems.«629»

/-!
# The Hanson–MacGillivray–Toft recursion

Shortened version of the incumbent proof. Reused from the incumbent: the HMT construction
(each list of a minimum obstruction for k-2 colors padded with one fresh pair; 2^k auxiliary
vertices indexed by bit words, side = parity of the word, list = the transversal given by the
word or its complement depending on the parity), the passage between Boolean-side list
obstructions and bipartite graphs, and Ian Qvist's arguments (pull request 80): Hall's theorem
for choosability with lists of size |V|, and shrinking lists to show monotonicity.
New here: nonemptiness of the defining set of n is obtained by strong induction from the
recursion itself (instead of a property B hypergraph), colors are encoded with Nat.pair, and
the parity argument is a direct case analysis.
Reference: Hanson, MacGillivray and Toft, Choosability of Bipartite Graphs, Theorem 3.
-/

open SimpleGraph

def qS (k : ℕ) : Set ℕ := {m | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}

theorem qA {V} [Fintype V] (k) (s : V → Bool) (L : V → Finset ℕ) (hL : ∀ v, (L v).card = k)
    (h : ∀ f : ℕ → Bool, ∃ v, ∀ c ∈ L v, f c ≠ s v) : Fintype.card V ∈ qS k := by
  classical
  let e := (Fintype.equivFin V).symm
  let G := (⊤ : SimpleGraph Bool).comap (s ∘ e)
  refine ⟨G, by simpa using Coloring.colorable (Hom.comap (s ∘ e) ⊤), not_le.1 fun hle => ?_⟩
  have hH : G.IsKChoosable (Fintype.card V) := fun M hM => by
    obtain ⟨c, hc, hcM⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' M).1 fun t => by
      rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      exact (t.card_le_univ.trans_eq (Fintype.card_fin _)).trans
        ((hM x).ge.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem M hx)))
    exact ⟨Coloring.mk c fun h => hc.ne h.ne, hcM⟩
  choose M hM hMc using fun x => Finset.exists_subset_card_eq (hle.trans (hL (e x)).ge)
  obtain ⟨C, hC⟩ := Nat.sInf_mem (s := {j | G.IsKChoosable j}) ⟨_, hH⟩ M hMc
  have : Nonempty (Fin _) := ⟨e.symm (h fun _ => true).choose⟩
  obtain ⟨v, hv⟩ := h fun c => s (e (Function.invFun C c))
  obtain ⟨x, rfl⟩ := e.surjective v
  exact hv _ (hM x (hC x)) (Classical.byContradiction fun h' =>
    C.valid h' (Function.invFun_eq ⟨x, rfl⟩))

theorem qC {k} (f : ℕ → Bool) (s : Bool) (h : ∀ j : Fin k, ∃ b : Bool, f (Nat.pair b.toNat j) = s) :
    ∃ w : Fin k → Bool, ∀ j, f (Nat.pair (w j == ∑ i, w i).toNat j) ≠ ∑ i, w i := by
  choose b hb using h
  by_cases H : ∀ j, f (Nat.pair (!b j).toNat j) ≠ s
  · refine ⟨fun i => b i ^^ s, fun j => ?_⟩
    have := hb j
    have := H j
    generalize ∑ i, (b i ^^ s) = r
    generalize b j = x at *
    cases x <;> cases s <;> cases r <;> simp_all
  push Not at H
  obtain ⟨j₀, h₀⟩ := H
  refine ⟨Function.update (fun i => b i ^^ s) j₀ (!(s ^^ ∑ i ∈ Finset.univ \ {j₀}, (b i ^^ s))),
    fun j => ?_⟩
  rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
  generalize ∑ i ∈ Finset.univ \ {j₀}, (b i ^^ s) = r
  simp only [Function.update_apply]
  have := hb j
  rcases eq_or_ne j j₀ with rfl | hj <;> generalize b j = x at * <;> cases x <;> cases s <;>
    cases r <;> simp_all [Bool.add_eq_xor]

theorem qT (k) (hk : 2 ≤ k) (h : (qS (k - 2)).Nonempty) :
    k * sInf (qS (k - 2)) + 2 ^ k ∈ qS k := by
  obtain ⟨G, ⟨D⟩, hG⟩ := Nat.sInf_mem h
  obtain ⟨L, hL, hN⟩ : ∃ L : Fin _ → Finset ℕ, (∀ v, (L v).card = k - 2) ∧
      ∀ C : G.Coloring ℕ, ∃ v, C v ∉ L v := by
    by_contra! H
    exact hG.not_ge (Nat.sInf_le H)
  simpa using qA k (V := (Fin k × Fin _) ⊕ (Fin k → Bool))
    (Sum.elim (fun p => finTwoEquiv (D p.2)) fun w => ∑ i, w i)
    (Sum.elim (fun p => insert (Nat.pair 0 p.1) (insert (Nat.pair 1 p.1)
      ((L p.2).image (Nat.pair 2)))) fun w => Finset.univ.image fun j => Nat.pair (w j == ∑ i, w i).toNat j)
    (by
      rintro (⟨j, v⟩ | w)
      · simp only [Sum.elim_inl]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_image_of_injective _ fun a b h => (Nat.pair_eq_pair.1 h).2, hL]
        · omega
        all_goals simp
      · simp only [Sum.elim_inr]
        rw [Finset.card_image_of_injective _ fun a b h => Fin.ext (Nat.pair_eq_pair.1 h).2]
        simp)
    fun f => by
      obtain ⟨v, hv⟩ : ∃ v, ∀ c ∈ L v, f (Nat.pair 2 c) ≠ finTwoEquiv (D v) := by
        by_contra! H
        choose c hc hs using H
        obtain ⟨v, hv⟩ := hN (Coloring.mk c fun h e => D.valid h (finTwoEquiv.injective
          ((hs _).symm.trans ((congrArg (f ∘ Nat.pair 2) e).trans (hs _)))))
        exact hv (hc v)
      by_cases H : ∃ j : Fin k, ∀ b : Bool, f (Nat.pair b.toNat j) ≠ finTwoEquiv (D v)
      · obtain ⟨j, hj⟩ := H
        exact ⟨.inl (j, v), by simpa using And.intro (hj false) (And.intro (hj true) hv)⟩
      push Not at H
      obtain ⟨w, hw⟩ := qC f _ H
      exact ⟨.inr w, by simpa using hw⟩

theorem qN (q : ℕ) : (qS q).Nonempty :=
  if hq : 2 ≤ q then ⟨_, qT q hq (qN (q - 2))⟩ else
    ⟨_, qA q id (fun _ => Finset.range q) (fun _ => Finset.card_range q) fun f =>
      ⟨!f 0, fun c hc => by rw [show c = 0 by simp at hc; omega]; cases f 0 <;> decide⟩⟩

theorem OMA.solution : type_of% @Erdos629.erdos_629.variants.hmt_recursion :=
  fun k hk => Nat.sInf_le (qT k hk (qN _))
