import OMAStatements.S_opg_goldbergs_conjecture

/-!
# Reduction of Goldberg's Conjecture via König's Line Coloring Theorem

Credit: @bigdegenenergy

We split Goldberg's conjecture along the classical bipartiteness / odd-cycle dichotomy:
* `H1` (**König's line coloring theorem**, 1916): every finite loopless bipartite multigraph
  (admitting a proper vertex 2-coloring `bip : V → Bool`) with maximum degree at most `k`
  satisfies `χ'(G) ≤ k` (needing neither the `+ 1` slack nor the overfull bound `w(G) ≤ k`).
* `H2` (**Goldberg's conjecture for multigraphs with an odd cycle**): every finite loopless
  multigraph containing a simple odd cycle of length `2 * m + 3` satisfies
  `χ'(G) ≤ max {Δ(G) + 1, w(G)}`.
* `main`: proves that every finite loopless multigraph whose underlying simple graph is not
  2-colorable contains an injective odd cycle of length `2 * m + 3` (by extracting a shortest
  periodic odd walk), and combines `H1` and `H2`.
-/

namespace OMA.R_opg_goldbergs_conjecture_R3

/-- **König's line coloring theorem** (1916): every finite loopless bipartite multigraph
with maximum degree at most `k` admits a proper edge coloring with `k` colors. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) →
    (∃ bip : V → Bool, ∀ e : E, ∀ u v : V, ends e = s(u, v) → bip u ≠ bip v) →
    ∀ k : ℕ,
      (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card ≤ k) →
      ∃ c : E → Fin k, ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f

/-- **Goldberg's conjecture for non-bipartite multigraphs** (containing a simple odd cycle of
length `2 * m + 3`): any finite loopless multigraph with an odd cycle satisfies
`χ'(G) ≤ max {Δ(G) + 1, w(G)}`. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) →
    (∃ (m : ℕ) (w : Fin (2 * m + 3) → V), Function.Injective w ∧
      ∀ i : Fin (2 * m + 3), ∃ e : E, ends e = s(w i, w (i + 1))) →
    ∀ k : ℕ,
      (∀ v : V, (Finset.univ.filter fun e => v ∈ ends e).card + 1 ≤ k) →
      (∀ S : Finset V, 2 ≤ S.card →
        (Finset.univ.filter fun e => ∀ v : V, v ∈ ends e → v ∈ S).card ≤ k * (S.card / 2)) →
      ∃ c : E → Fin k, ∀ e f, e ≠ f → (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f

/-- A closed walk of odd length `2 * k + 1` induces a `(2 * k + 1)`-periodic walk on `ℕ`. -/
lemma periodic_walk_of_odd_loop {V : Type} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) {k : ℕ} (hk : w.length = 2 * k + 1) :
    ∃ f : ℕ → V, (∀ i, f (i + (2 * k + 1)) = f i) ∧ (∀ i, G.Adj (f i) (f (i + 1))) := by
  refine ⟨fun i => w.getVert (i % (2 * k + 1)), fun i => by simp [Nat.add_mod_right], fun i => ?_⟩
  dsimp only
  set n := 2 * k + 1
  set r := i % n
  have hr : r < n := Nat.mod_lt i (by omega)
  have hadj : G.Adj (w.getVert r) (w.getVert (r + 1)) := w.adj_getVert_succ (by omega)
  have hmod : (i + 1) % n = (r + 1) % n := by
    have hdiv := Nat.div_add_mod i n
    have hi : i + 1 = (r + 1) + n * (i / n) := by omega
    rw [hi, Nat.add_mul_mod_self_left]
  rw [hmod]
  by_cases hlt : r + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    exact hadj
  · have heq : r + 1 = n := by omega
    rw [heq, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
    have hlen : w.getVert (r + 1) = u := by
      rw [heq, ← hk, SimpleGraph.Walk.getVert_length]
    rwa [hlen] at hadj

/-- A repeated vertex at positive distance `n` in an infinite walk yields an `n`-periodic walk. -/
lemma periodic_subwalk {V : Type} {G : SimpleGraph V} (f : ℕ → V)
    (hadj : ∀ i, G.Adj (f i) (f (i + 1))) (s n : ℕ) (hn : 0 < n) (hs : f (s + n) = f s) :
    ∃ g : ℕ → V, (∀ i, g (i + n) = g i) ∧ (∀ i, G.Adj (g i) (g (i + 1))) := by
  refine ⟨fun i => f (s + i % n), fun i => by simp [Nat.add_mod_right], fun i => ?_⟩
  dsimp only
  set r := i % n
  have hr : r < n := Nat.mod_lt i hn
  have hmod : (i + 1) % n = (r + 1) % n := by
    have hdiv := Nat.div_add_mod i n
    have hi : i + 1 = (r + 1) + n * (i / n) := by omega
    rw [hi, Nat.add_mul_mod_self_left]
  rw [hmod]
  by_cases hlt : r + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    simpa [Nat.add_assoc] using hadj (s + r)
  · have heq : r + 1 = n := by omega
    rw [heq, Nat.mod_self, Nat.add_zero, ← hs, ← heq]
    simpa [Nat.add_assoc] using hadj (s + r)

/-- Every simple graph that is not 2-colorable contains a simple odd cycle of length `2 * m + 3`. -/
lemma exists_odd_cycle_of_not_colorable {V : Type} {G : SimpleGraph V} (hnc : ¬ G.Colorable 2) :
    ∃ (m : ℕ) (w : Fin (2 * m + 3) → V), Function.Injective w ∧
      ∀ i : Fin (2 * m + 3), G.Adj (w i) (w (i + 1)) := by
  classical
  have hex : ∃ k : ℕ, ∃ f : ℕ → V,
      (∀ i, f (i + (2 * k + 1)) = f i) ∧ (∀ i, G.Adj (f i) (f (i + 1))) := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hnc
    simp only [not_forall] at hnc
    obtain ⟨u, w₀, hneven⟩ := hnc
    obtain ⟨k₀, hk₀⟩ := Nat.not_even_iff_odd.mp hneven
    exact ⟨k₀, periodic_walk_of_odd_loop w₀ hk₀⟩
  set k := Nat.find hex
  obtain ⟨f, hper, hadj⟩ : ∃ f : ℕ → V,
      (∀ i, f (i + (2 * k + 1)) = f i) ∧ (∀ i, G.Adj (f i) (f (i + 1))) := Nat.find_spec hex
  have hk_min : ∀ k' < k, ¬ ∃ g : ℕ → V,
      (∀ i, g (i + (2 * k' + 1)) = g i) ∧ (∀ i, G.Adj (g i) (g (i + 1))) :=
    fun k' hk' => Nat.find_min hex hk'
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have hloop : f 1 = f 0 := by
      have h0 := hper 0
      rw [hk0'] at h0
      simpa using h0
    have ha : G.Adj (f 0) (f 1) := hadj 0
    rw [hloop] at ha
    exact G.ne_of_adj ha rfl
  have hinj_nat : ∀ a b : ℕ, a < b → b < 2 * k + 1 → f a ≠ f b := by
    intro a b hab hbk heq
    rcases Nat.even_or_odd (b - a) with ⟨t, ht⟩ | ⟨k', hk'⟩
    · have ht_pos : 1 ≤ t := by omega
      have ht_le : t ≤ k := by omega
      let k' := k - t
      have hk'_lt : k' < k := by omega
      have hba : b + (2 * k' + 1) = a + (2 * k + 1) := by omega
      have hfb : f (b + (2 * k' + 1)) = f b := by
        rw [hba, hper a, heq]
      exact hk_min k' hk'_lt (periodic_subwalk f hadj b (2 * k' + 1) (by omega) hfb)
    · have hk'_lt : k' < k := by omega
      have hab' : a + (2 * k' + 1) = b := by omega
      have hfa : f (a + (2 * k' + 1)) = f a := by
        rw [hab', heq]
      exact hk_min k' hk'_lt (periodic_subwalk f hadj a (2 * k' + 1) (by omega) hfa)
  refine ⟨k - 1, fun i => f i.val, ?_, ?_⟩
  · intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact absurd hij (hinj_nat i.val j.val hlt (by omega))
    · exact Fin.ext heq
    · exact absurd hij.symm (hinj_nat j.val i.val hgt (by omega))
  · intro i
    have h1 : (1 : Fin (2 * (k - 1) + 3)).val = 1 := by
      change 1 % (2 * (k - 1) + 3) = 1
      exact Nat.mod_eq_of_lt (by omega)
    have hval : (i + 1 : Fin (2 * (k - 1) + 3)).val = (i.val + 1) % (2 * (k - 1) + 3) := by
      rw [Fin.val_add, h1]
    change G.Adj (f i.val) (f (i + 1).val)
    rw [hval]
    by_cases hlt : i.val + 1 < 2 * (k - 1) + 3
    · rw [Nat.mod_eq_of_lt hlt]
      exact hadj i.val
    · have heq : i.val + 1 = 2 * (k - 1) + 3 := by omega
      have hlen : 2 * (k - 1) + 3 = 2 * k + 1 := by omega
      rw [heq, Nat.mod_self]
      have hf0 : f 0 = f (i.val + 1) := by
        rw [heq, hlen, ← hper 0, Nat.zero_add]
      rw [hf0]
      exact hadj i.val

theorem main : H1 → H2 → type_of% @OMA.S_opg_goldbergs_conjecture.main := by
  intro h1 h2 V E _ _ _ ends hl k hdeg hS
  classical
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet (Set.range ends)
  by_cases hcol : G.Colorable 2
  · obtain ⟨col⟩ := hcol
    refine h1 V E ends hl ⟨fun v => decide (col v = 0), ?_⟩ k (fun v => by have := hdeg v; omega)
    intro e u v he
    have huv : u ≠ v := by
      rintro rfl
      exact hl e (he ▸ Sym2.mk_isDiag_iff.mpr rfl)
    have hadj : G.Adj u v := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨e, he⟩, huv⟩
    have hne : col u ≠ col v := col.valid hadj
    intro hdec
    apply hne
    by_cases hu0 : col u = 0 <;> by_cases hv0 : col v = 0
    · rw [hu0, hv0]
    · simp [hu0, hv0] at hdec
    · simp [hu0, hv0] at hdec
    · have hu := (col u).isLt
      have hv := (col v).isLt
      have hu1 : (col u).val ≠ 0 := fun h => hu0 (Fin.ext h)
      have hv1 : (col v).val ≠ 0 := fun h => hv0 (Fin.ext h)
      ext
      omega
  · obtain ⟨m, w, hinj, hadj⟩ := exists_odd_cycle_of_not_colorable hcol
    refine h2 V E ends hl ⟨m, w, hinj, ?_⟩ k hdeg hS
    intro i
    have hi : G.Adj (w i) (w (i + 1)) := hadj i
    rw [SimpleGraph.fromEdgeSet_adj] at hi
    obtain ⟨⟨e, he⟩, _⟩ := hi
    exact ⟨e, he⟩

end OMA.R_opg_goldbergs_conjecture_R3
