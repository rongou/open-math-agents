import OMAStatements.S_oeis_a354568

/-!
# A354568: Kneser graphs are Hamiltonian, split by the density `n - 2k`

The target `K(n, k)` Hamiltonian for `1 ≤ k`, `2k < n`, `(n, k) ≠ (5, 2)` is split as in the
literature that settled it:

* `H1` (`n ≥ 2k + 3`, all `k ≥ 1`): A. Merino, T. Mütze and Namrata, "Kneser graphs are
  Hamiltonian", STOC 2023, arXiv:2212.03918, Theorem 1 restricted to `n ≥ 2k + 3`: the cycle factor
  from cyclic parenthesis matching, its glider analysis, and the gluing theorem of Section 5 there,
  the only place where `n ≥ 2k + 3` is used.
* `H2` (odd graphs `n = 2k + 1`, `k ≥ 3`): T. Mütze, J. Nummenpalo and B. Walczak, "Sparse Kneser
  graphs are Hamiltonian", J. London Math. Soc. (2021), arXiv:1711.01636, Theorem 1.
* `H3` (`n = 2k + 2`): the case `s = 2` of J. R. Johnson, "An inductive construction for Hamilton
  cycles in Kneser graphs", Electron. J. Combin. 18 (2011) P189, Theorem 1: Hamiltonicity of the odd
  graphs `K(2a + 1, a)`, `1 ≤ a ≤ r / 2`, `a ≠ 2`, gives Hamiltonicity of `K(2r + 2, r)` for
  `r ≥ 3`, `r ≠ 4` (Johnson's construction excludes `(10, 4)`).

Proved here: `K(n, 1)` (a complete graph), and the two finite cases `K(6, 2)` and `K(10, 4)` from
explicit Hamiltonian cycles given as bit masks and checked by `decide` (the second was found by a
rotation-extension search; Shields and Savage had shown by computer that it exists).

Also proved, for use in the steps: `isHamiltonian_of_perm` (a cyclic permutation moving every vertex
to a neighbour gives a Hamiltonian cycle) and `glue` / `isHamiltonian_of_glue` (a cycle factor glued
along pairwise disjoint pairs `(x, y)` with cross edges `x ~ σ y`, `y ~ σ x`, connected through the
pairs, becomes a single cycle), the common last step of all three constructions; and
`exists_perm_of_isHamiltonian` with `kneser_ham_through_arc` (Kneser graphs are arc-transitive, so a
Hamiltonian `K(n, k)` has a Hamiltonian cycle, as a cyclic permutation, through any prescribed arc;
Johnson's construction needs cycles of smaller Kneser graphs with prescribed consecutive vertices).
-/

namespace OMA.R_oeis_a354568_R2

open OMA.S_oeis_a354568 SimpleGraph

/-- The dense and middle range: `K(n, k)` is Hamiltonian for `n ≥ 2k + 3`
(Merino–Mütze–Namrata). -/
def H1 : Prop := ∀ n k : ℕ, 1 ≤ k → 2 * k + 3 ≤ n → (kneser n k).IsHamiltonian

/-- The odd graphs `O_k = K(2k + 1, k)` are Hamiltonian for `k ≥ 3`
(Mütze–Nummenpalo–Walczak). -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → (kneser (2 * k + 1) k).IsHamiltonian

/-- Johnson's inductive construction for `n = 2r + 2`: if the odd graphs `K(2a + 1, a)` with
`1 ≤ a ≤ r / 2`, `a ≠ 2`, are Hamiltonian, then so is `K(2r + 2, r)`, for `r ≥ 3`, `r ≠ 4`. -/
def H3 : Prop := ∀ r : ℕ, 3 ≤ r → r ≠ 4 →
  (∀ a : ℕ, 1 ≤ a → 2 * a ≤ r → a ≠ 2 → (kneser (2 * a + 1) a).IsHamiltonian) →
  (kneser (2 * r + 2) r).IsHamiltonian

/-- A Hamiltonian cycle given as a duplicate-free list of all vertices, consecutive entries
adjacent and the last adjacent to the first. -/
theorem isHamiltonian_of_list {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (u : α) (l : List α) (hnd : (u :: l).Nodup) (hall : ∀ x, x ∈ u :: l)
    (hchain : (u :: l).IsChain G.Adj) (hlen : 2 ≤ l.length)
    (hclose : G.Adj ((u :: l).getLast (List.cons_ne_nil u l)) u) : G.IsHamiltonian := by
  intro _
  let q : G.Walk u ((u :: l).getLast (List.cons_ne_nil u l)) :=
    Walk.ofSupport (u :: l) (List.cons_ne_nil u l) hchain
  have hqs : q.support = u :: l := Walk.support_ofSupport _ _
  have hql : q.length = l.length := by
    rw [show q.length = (u :: l).length - 1 from Walk.length_ofSupport _ _]; simp
  have hqp : q.IsPath := Walk.isPath_def _ |>.mpr (by rw [hqs]; exact hnd)
  have hcard : Fintype.card α = l.length + 1 := by
    have h1 : (u :: l).toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr (by simpa using hall)
    have h2 := List.toFinset_card_of_nodup hnd
    rw [h1, Finset.card_univ] at h2
    simpa using h2
  refine ⟨_, Walk.cons hclose q, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, by simp [hql, hcard]⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [hql]; omega⟩
  rw [Walk.tail_cons]
  simpa using hqp

/-- A complete graph on at least three vertices is Hamiltonian. -/
theorem isHamiltonian_top {α : Type*} [Fintype α] [DecidableEq α] (h3 : 3 ≤ Fintype.card α) :
    (⊤ : SimpleGraph α).IsHamiltonian := by
  obtain ⟨L, hL⟩ : ∃ L : List α, L = Finset.univ.toList := ⟨_, rfl⟩
  have hnd : L.Nodup := hL ▸ Finset.nodup_toList _
  have hmem : ∀ x, x ∈ L := fun x => by simp [hL]
  have hlen : L.length = Fintype.card α := by simp [hL]
  match L, hnd, hmem, hlen with
  | [], _, _, h => simp at h; omega
  | u :: l, hnd, hmem, hlen =>
    refine isHamiltonian_of_list ⊤ u l hnd hmem ?_ (by simp at hlen; omega) ?_
    · exact List.Pairwise.isChain hnd
    · simp only [top_adj]
      intro h
      have hl : l ≠ [] := by rintro rfl; simp at hlen; omega
      rw [List.getLast_cons hl] at h
      exact (List.nodup_cons.mp hnd).1 (h ▸ List.getLast_mem hl)

/-- `K(n, 1)` is Hamiltonian for `n ≥ 3`: it is the complete graph on `n` vertices. -/
theorem kneser_one (n : ℕ) (hn : 3 ≤ n) : (kneser n 1).IsHamiltonian := by
  have hle : (⊤ : SimpleGraph {s : Finset (Fin n) // s.card = 1}) ≤ kneser n 1 := by
    intro s t hst
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp s.2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp t.2
    have hne : s ≠ t := hst
    have hab : a ≠ b := by
      rintro rfl; exact hne (Subtype.ext (ha.trans hb.symm))
    simp only [kneser, fromRel_adj]
    refine ⟨hne, Or.inl ?_⟩
    rw [ha, hb]; simpa using hab
  refine IsHamiltonian.mono hle (isHamiltonian_top ?_)
  rw [Fintype.card_finset_len]; simpa using hn

/-- A Hamiltonian cycle given as an injective map from `Fin (N + 3)` onto the vertices. -/
theorem isHamiltonian_of_fin {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (N : ℕ) (g : Fin (N + 3) → α) (hinj : Function.Injective g)
    (hcard : Fintype.card α = N + 3) (hadj : ∀ i : Fin (N + 3), G.Adj (g i) (g (i + 1))) :
    G.IsHamiltonian := by
  have hsurj : Function.Surjective g :=
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by simp [hcard]⟩).2
  have hL : List.ofFn g = g 0 :: List.ofFn (fun i : Fin (N + 2) => g i.succ) := List.ofFn_succ
  refine isHamiltonian_of_list G (g 0) (List.ofFn fun i : Fin (N + 2) => g i.succ) ?_ ?_ ?_
    (by simp) ?_
  · rw [← hL]; exact List.nodup_ofFn.mpr hinj
  · intro x; rw [← hL, List.mem_ofFn]; exact hsurj x
  · rw [← hL, List.isChain_ofFn]
    intro i hi
    have := hadj ⟨i, by omega⟩
    convert this using 2
    ext; simp [Fin.val_add, Nat.mod_eq_of_lt hi]
  · have := hadj (Fin.last (N + 2))
    convert this using 1
    · rw [List.getLast_cons (by simp), List.getLast_ofFn]; rfl
    · congr 1; ext; simp [Fin.val_add]

/-- Bit masks: the Kneser graph is Hamiltonian if a list of masks of the right weight,
without repetition and of full length, has disjoint consecutive entries (cyclically). -/
theorem kneser_of_masks (n k : ℕ) (u : ℕ) (l : List ℕ) (h3 : 2 ≤ l.length)
    (hnd : (u :: l).Nodup) (hlen : (u :: l).length = n.choose k)
    (hall : ∀ m ∈ u :: l, m < 2 ^ n ∧
      (Finset.univ.filter fun j : Fin n => m.testBit j).card = k)
    (hchain : (u :: l).IsChain fun a b => a &&& b = 0)
    (hclose : (u :: l).getLast (List.cons_ne_nil u l) &&& u = 0) :
    (kneser n k).IsHamiltonian := by
  set L := u :: l with hLdef
  obtain ⟨N, hN⟩ : ∃ N, L.length = N + 3 := ⟨L.length - 3, by simp [hLdef]; omega⟩
  have hmem : ∀ i : Fin (N + 3), L[i.1]'(by omega) ∈ L := fun i => List.getElem_mem _
  let S : ℕ → Finset (Fin n) := fun m => Finset.univ.filter fun j : Fin n => m.testBit j
  let g : Fin (N + 3) → {s : Finset (Fin n) // s.card = k} := fun i =>
    ⟨S (L[i.1]'(by omega)), (hall _ (hmem i)).2⟩
  have hS : ∀ a b, a < 2 ^ n → b < 2 ^ n → S a = S b → a = b := by
    intro a b ha hb hab
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n
    · have := congrArg (fun s => (⟨j, hj⟩ : Fin n) ∈ s) hab
      simpa [S] using this
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right two_pos (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right two_pos (by omega)))]
  have hdisj : ∀ a b, a &&& b = 0 → Disjoint (S a) (S b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro j hja hjb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hja hjb
    have := Nat.testBit_land a b j
    rw [hab, hja, hjb] at this
    simp at this
  have hadj : ∀ a b (ha : a ∈ L) (hb : b ∈ L), a &&& b = 0 →
      (kneser n k).Adj ⟨S a, (hall a ha).2⟩ ⟨S b, (hall b hb).2⟩ := by
    intro a b ha hb hab
    simp only [kneser, fromRel_adj, ne_eq, Subtype.mk.injEq]
    refine ⟨fun h => ?_, Or.inl (hdisj a b hab)⟩
    have hab' := hS a b (hall a ha).1 (hall b hb).1 h
    subst hab'
    have hk : (S a).card = k := (hall a ha).2
    have hk0 : S a = ∅ := by simpa using hdisj a a hab
    rw [hk0, Finset.card_empty] at hk
    subst hk
    simp only [Nat.choose_zero_right] at hlen
    omega
  have hginj : Function.Injective g := by
    intro i j hij
    have h1 := congrArg Subtype.val hij
    have h2 := hS _ _ (hall _ (hmem i)).1 (hall _ (hmem j)).1 h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h2)
  have key : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a = b → L[a] = L[b] := by
    rintro _ _ _ _ rfl; rfl
  refine isHamiltonian_of_fin _ N g hginj ?_ ?_
  · rw [Fintype.card_finset_len, Fintype.card_fin, ← hlen, hN]
  · intro i
    refine hadj _ _ (hmem i) (hmem (i + 1)) ?_
    by_cases hi : i.1 + 1 < N + 3
    · have e : (i + 1).1 = i.1 + 1 := by simp [Fin.val_add, Nat.mod_eq_of_lt hi]
      rw [key (i + 1).1 (i.1 + 1) (by omega) (by omega) e]
      exact List.isChain_iff_getElem.mp hchain i.1 (by omega)
    · have e1 : (i + 1).1 = 0 := by
        have : i.1 = N + 2 := by omega
        simp [Fin.val_add, this]
      have e2 : i.1 = L.length - 1 := by omega
      rw [key (i + 1).1 0 (by omega) (by omega) e1, key i.1 (L.length - 1) (by omega) (by omega) e2,
        ← List.getLast_eq_getElem]
      exact hclose


/-! ## Cycle factors and gluing (shared infrastructure for the steps) -/

open Equiv

/-- Bridge: a permutation whose orbits are all of `α` (a single cycle) and which moves every vertex
to a neighbour gives a Hamiltonian cycle. -/
theorem isHamiltonian_of_perm {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (σ : Perm α) (hσ : ∀ x y, σ.SameCycle x y) (hadj : ∀ x, G.Adj x (σ x))
    (h3 : 3 ≤ Fintype.card α) : G.IsHamiltonian := by
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card α = N + 3 := ⟨Fintype.card α - 3, by omega⟩
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x0⟩ := hne
  have hsupp : ∀ y, y ∈ σ.support := fun y => Perm.mem_support.mpr (hadj y).ne.symm
  have hcyc : (σ.cycleOf x0).support = Finset.univ := by
    ext y; simp only [Finset.mem_univ, iff_true]
    exact Perm.mem_support_cycleOf_iff.mpr ⟨hσ x0 y, hsupp x0⟩
  have hcard : (σ.cycleOf x0).support.card = N + 3 := by rw [hcyc, Finset.card_univ, hN]
  let g : Fin (N + 3) → α := fun i => (σ ^ i.1) x0
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨i, hi, hiy⟩ := (hσ x0 y).exists_pow_eq_of_mem_support (hsupp x0)
    exact ⟨⟨i, hcard ▸ hi⟩, hiy⟩
  have hinj : Function.Injective g :=
    ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, by simp [hN]⟩).1
  refine isHamiltonian_of_fin G N g hinj hN fun i => ?_
  have key : g (i + 1) = σ (g i) := by
    simp only [g]
    rw [← Perm.mul_apply, ← pow_succ',
      ← Perm.pow_mod_card_support_cycleOf_self_apply σ (i.1 + 1) x0, hcard, Fin.val_add]
    simp
  rw [key]; exact hadj _

/-- Gluing: if `x` and `y` lie in different cycles of `σ`, then in `σ * swap x y` the cycle of `x`
contains `y` and every element formerly in the cycle of `x` or of `y`. -/
theorem sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (x y : α)
    (h : ¬ σ.SameCycle x y) (z : α) (hz : σ.SameCycle x z ∨ σ.SameCycle y z) :
    (σ * swap x y).SameCycle x z := by
  set τ := σ * swap x y with hτdef
  have hxy : x ≠ y := fun e => h (e ▸ Perm.SameCycle.refl σ x)
  have hτx : τ x = σ y := by simp [τ, swap_apply_left]
  have hτy : τ y = σ x := by simp [τ, swap_apply_right]
  have hτz : ∀ z, z ≠ x → z ≠ y → τ z = σ z := fun z h1 h2 => by
    simp [τ, swap_apply_of_ne_of_ne h1 h2]
  have step : ∀ z, τ.SameCycle x z → τ.SameCycle x (τ z) := fun z hz =>
    Perm.sameCycle_apply_right.mpr hz
  have hσy : τ.SameCycle x (σ y) := hτx ▸ step x (Perm.SameCycle.refl τ x)
  have orbY : ∀ i, τ.SameCycle x ((σ ^ (i + 1)) y) := by
    intro i
    induction i with
    | zero => simpa using hσy
    | succ i ih =>
      set z := (σ ^ (i + 1)) y with hzdef
      have hzx : z ≠ x := fun e =>
        h (Perm.SameCycle.symm ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩)
      rw [pow_succ', Perm.mul_apply, ← hzdef]
      by_cases hzy : z = y
      · rw [hzy]; exact hσy
      · rw [← hτz z hzx hzy]; exact step z ih
  have hyS : τ.SameCycle x y := by
    obtain ⟨i, hi, -, hiy⟩ := Perm.SameCycle.exists_pow_eq σ (Perm.SameCycle.refl σ y)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← hiy]; exact orbY j
  have hσx : τ.SameCycle x (σ x) := hτy ▸ step y hyS
  have orbX : ∀ i, τ.SameCycle x ((σ ^ (i + 1)) x) := by
    intro i
    induction i with
    | zero => simpa using hσx
    | succ i ih =>
      set z := (σ ^ (i + 1)) x with hzdef
      have hzy : z ≠ y := fun e => h ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩
      rw [pow_succ', Perm.mul_apply, ← hzdef]
      by_cases hzx : z = x
      · rw [hzx]; exact hσx
      · rw [← hτz z hzx hzy]; exact step z ih
  rcases hz with hz | hz
  · obtain ⟨i, hi, -, hiz⟩ := Perm.SameCycle.exists_pow_eq σ hz
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← hiz]; exact orbX j
  · obtain ⟨i, hi, -, hiz⟩ := Perm.SameCycle.exists_pow_eq σ hz
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← hiz]; exact orbY j

/-- Gluing never splits a cycle: `σ`-cycles stay inside `(σ * swap x y)`-cycles. -/
theorem sameCycle_mul_swap_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α)
    (x y : α) (h : ¬ σ.SameCycle x y) (a b : α) (hab : σ.SameCycle a b) :
    (σ * swap x y).SameCycle a b := by
  by_cases ha : σ.SameCycle x a ∨ σ.SameCycle y a
  · have h1 := sameCycle_mul_swap σ x y h a ha
    have h2 := sameCycle_mul_swap σ x y h b (ha.imp (·.trans hab) (·.trans hab))
    exact h1.symm.trans h2
  · simp only [not_or] at ha
    have hj : ∀ j : ℕ, ((σ * swap x y) ^ j) a = (σ ^ j) a := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hx : (σ ^ j) a ≠ x := fun e =>
          ha.1 (Perm.SameCycle.symm ⟨((j : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩)
        have hy : (σ ^ j) a ≠ y := fun e =>
          ha.2 (Perm.SameCycle.symm ⟨((j : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩)
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply, Perm.mul_apply,
          swap_apply_of_ne_of_ne hx hy]
    obtain ⟨i, -, -, hi⟩ := Perm.SameCycle.exists_pow_eq σ hab
    exact ⟨((i : ℕ) : ℤ), by rw [zpow_natCast, hj, hi]⟩

/-- Gluing a cycle factor along pairwise disjoint pairs. `σ` is a 2-factor (`z ~ σ z`); each pair
`(x, y)` comes with the cross edges `x ~ σ y`, `y ~ σ x` (a 4-cycle `x, σ x, y, σ y` or
`x, σ y, …`); if the cycles together with the pairs are connected, one cycle covers everything. -/
theorem glue {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    ∀ (ps : List (α × α)) (σ : Perm α), (∀ z, G.Adj z (σ z)) →
      (ps.flatMap fun p => [p.1, p.2]).Nodup →
      (∀ p ∈ ps, G.Adj p.1 (σ p.2) ∧ G.Adj p.2 (σ p.1)) →
      (∀ a b, Relation.EqvGen (fun u v => σ.SameCycle u v ∨ (u, v) ∈ ps) a b) →
      ∃ τ : Perm α, (∀ a b, τ.SameCycle a b) ∧ ∀ z, G.Adj z (τ z) := by
  intro ps
  induction ps with
  | nil =>
    intro σ hσ _ _ hconn
    refine ⟨σ, fun a b => ?_, hσ⟩
    induction hconn a b with
    | rel u v h => simpa using h
    | refl u => exact Perm.SameCycle.refl σ u
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
  | cons p rest ih =>
    obtain ⟨x, y⟩ := p
    intro σ hσ hnd hcross hconn
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, List.mem_flatMap] at hnd
    obtain ⟨hx, hy, hnd⟩ := hnd
    have hxr : ∀ q ∈ rest, q.1 ≠ x ∧ q.2 ≠ x := fun q hq =>
      ⟨fun e => hx (Or.inr ⟨q, hq, by simp [e]⟩), fun e => hx (Or.inr ⟨q, hq, by simp [e]⟩)⟩
    have hyr : ∀ q ∈ rest, q.1 ≠ y ∧ q.2 ≠ y := fun q hq =>
      ⟨fun e => hy ⟨q, hq, by simp [e]⟩, fun e => hy ⟨q, hq, by simp [e]⟩⟩
    have hxy : x ≠ y := fun e => hx (Or.inl e)
    by_cases hs : σ.SameCycle x y
    · refine ih σ hσ hnd (fun q hq => hcross q (List.mem_cons_of_mem _ hq)) fun a b => ?_
      induction hconn a b with
      | rel u v h =>
        rcases h with h | h
        · exact Relation.EqvGen.rel _ _ (Or.inl h)
        · rcases List.mem_cons.mp h with h | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact Relation.EqvGen.rel _ _ (Or.inl hs)
          · exact Relation.EqvGen.rel _ _ (Or.inr h)
      | refl u => exact Relation.EqvGen.refl u
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
    · set σ' := σ * swap x y with hσ'
      have hσ'x : σ' x = σ y := by simp [σ', swap_apply_left]
      have hσ'y : σ' y = σ x := by simp [σ', swap_apply_right]
      have hσ'z : ∀ z, z ≠ x → z ≠ y → σ' z = σ z := fun z h1 h2 => by
        simp [σ', swap_apply_of_ne_of_ne h1 h2]
      have hc := hcross (x, y) (List.mem_cons_self ..)
      refine ih σ' ?_ hnd ?_ ?_
      · intro z
        by_cases h1 : z = x
        · subst h1; rw [hσ'x]; exact hc.1
        by_cases h2 : z = y
        · subst h2; rw [hσ'y]; exact hc.2
        rw [hσ'z z h1 h2]; exact hσ z
      · intro q hq
        have := hcross q (List.mem_cons_of_mem _ hq)
        rw [hσ'z q.2 (hxr q hq).2 (hyr q hq).2, hσ'z q.1 (hxr q hq).1 (hyr q hq).1]
        exact this
      · intro a b
        induction hconn a b with
        | rel u v h =>
          rcases h with h | h
          · exact Relation.EqvGen.rel _ _
              (Or.inl (sameCycle_mul_swap_of_sameCycle σ x y hs u v h))
          · rcases List.mem_cons.mp h with h | h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact Relation.EqvGen.rel _ _
                (Or.inl (sameCycle_mul_swap σ _ _ hs _ (Or.inr (Perm.SameCycle.refl σ _))))
            · exact Relation.EqvGen.rel _ _ (Or.inr h)
        | refl u => exact Relation.EqvGen.refl u
        | symm u v _ ih => exact ih.symm
        | trans u v w _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- The gluing theorem in Hamiltonian form. -/
theorem isHamiltonian_of_glue {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (h3 : 3 ≤ Fintype.card α) (σ : Perm α) (hσ : ∀ z, G.Adj z (σ z)) (ps : List (α × α))
    (hnd : (ps.flatMap fun p => [p.1, p.2]).Nodup)
    (hcross : ∀ p ∈ ps, G.Adj p.1 (σ p.2) ∧ G.Adj p.2 (σ p.1))
    (hconn : ∀ a b, Relation.EqvGen (fun u v => σ.SameCycle u v ∨ (u, v) ∈ ps) a b) :
    G.IsHamiltonian := by
  obtain ⟨τ, hτ, hadj⟩ := glue G ps σ hσ hnd hcross hconn
  exact isHamiltonian_of_perm G τ hτ hadj h3

/-! ## Symmetry: Hamiltonian cycles through a prescribed arc -/

/-- Converse bridge: a Hamiltonian graph on at least three vertices has a cyclic permutation moving
every vertex to a neighbour. -/
theorem exists_perm_of_isHamiltonian {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hG : G.IsHamiltonian) (h3 : 3 ≤ Fintype.card α) :
    ∃ σ : Perm α, (∀ x y, σ.SameCycle x y) ∧ ∀ x, G.Adj x (σ x) := by
  obtain ⟨a, p, hp⟩ := hG (by omega)
  have hlen : p.length = Fintype.card α := hp.length_eq
  set N := Fintype.card α with hN
  let φ' : Fin N → α := fun i => p.getVert i.1
  have hinj : Function.Injective φ' := by
    intro i j hij
    have := hp.isCycle.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij
    exact Fin.ext this
  have hbij : Function.Bijective φ' :=
    (Fintype.bijective_iff_injective_and_card φ').mpr ⟨hinj, by simp [hN]⟩
  let φ : Fin N ≃ α := Equiv.ofBijective φ' hbij
  let σ : Perm α := (φ.symm.trans (finRotate N)).trans φ
  have hσ : ∀ i : Fin N, σ (φ i) = φ (finRotate N i) := by intro i; simp [σ]
  have hrot : ∀ i : Fin N, (finRotate N i).1 = (i.1 + 1) % N := by
    intro i
    have : NeZero N := ⟨by omega⟩
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega)]
  have hpow : ∀ j : ℕ, (σ ^ j) (φ ⟨0, by omega⟩) = φ ⟨j % N, Nat.mod_lt _ (by omega)⟩ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih, hσ]
      congr 1; ext; rw [hrot]; simp [Nat.add_mod]
  have hall : ∀ y, σ.SameCycle (φ ⟨0, by omega⟩) y := by
    intro y
    obtain ⟨i, rfl⟩ := φ.surjective y
    refine ⟨((i.1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, hpow]; congr 1; ext; simp [Nat.mod_eq_of_lt i.2]
  refine ⟨σ, fun x y => (hall x).symm.trans (hall y), fun x => ?_⟩
  obtain ⟨i, rfl⟩ := φ.surjective x
  rw [hσ]
  have e := hrot i
  simp only [φ, Equiv.ofBijective_apply, φ']
  rw [e]
  by_cases hi : i.1 + 1 < N
  · rw [Nat.mod_eq_of_lt hi]; exact p.adj_getVert_succ (by omega)
  · have h0 : (i.1 + 1) % N = 0 := by rw [show i.1 + 1 = N by omega]; exact Nat.mod_self N
    rw [h0, Walk.getVert_zero]
    have h := p.adj_getVert_succ (i := i.1) (by omega)
    have h1 : p.getVert (i.1 + 1) = a := by
      rw [show i.1 + 1 = p.length by omega, Walk.getVert_length]
    rwa [h1] at h


/-- Two disjoint pairs of `k`-sets are related by a permutation of the ground set. -/
theorem exists_perm_map_pair (n k : ℕ) (a b u v : Finset (Fin n)) (ha : a.card = k)
    (hb : b.card = k) (hu : u.card = k) (hv : v.card = k) (hab : Disjoint a b)
    (huv : Disjoint u v) : ∃ π : Perm (Fin n), a.map π.toEmbedding = u ∧ b.map π.toEmbedding = v := by
  let c : Finset (Fin n) → Finset (Fin n) → Fin n → Fin 3 := fun s t i =>
    if i ∈ s then 0 else if i ∈ t then 1 else 2
  have hfib : ∀ (s t : Finset (Fin n)), s.card = k → t.card = k → Disjoint s t →
      ∀ j : Fin 3, Fintype.card {i // c s t i = j} =
        if j = 0 then k else if j = 1 then k else n - 2 * k := by
    intro s t hs ht hst j
    rw [Fintype.card_subtype]
    fin_cases j
    · have : Finset.univ.filter (fun i => c s t i = 0) = s := by
        ext i; by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [c, h1, h2]
      simp [this, hs]
    · have : Finset.univ.filter (fun i => c s t i = 1) = t := by
        ext i; by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [c, h1, h2]
        exact Finset.disjoint_left.mp hst h1 h2
      simp [this, ht]
    · have : Finset.univ.filter (fun i => c s t i = 2) = (s ∪ t)ᶜ := by
        ext i; by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [c, h1, h2]
      show (Finset.univ.filter fun i => c s t i = 2).card = n - 2 * k
      rw [this, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hst, hs, ht]
      omega
  have e : ∀ j : Fin 3, {i // c a b i = j} ≃ {i // c u v i = j} := fun j =>
    Fintype.equivOfCardEq (by rw [hfib a b ha hb hab, hfib u v hu hv huv])
  let π : Perm (Fin n) := Equiv.ofFiberEquiv e
  have hπ : ∀ i, c u v (π i) = c a b i := fun i => Equiv.ofFiberEquiv_map e i
  have h0 : ∀ (s t : Finset (Fin n)) i, i ∈ s ↔ c s t i = 0 := by
    intro s t i; by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [c, h1, h2]
  have h1 : ∀ (s t : Finset (Fin n)), Disjoint s t → ∀ i, i ∈ t ↔ c s t i = 1 := by
    intro s t hst i
    by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [c, h1, h2]
    exact Finset.disjoint_left.mp hst h1 h2
  refine ⟨π, ?_, ?_⟩
  · ext j
    rw [Finset.mem_map_equiv, h0 a b, h0 u v, ← hπ, Equiv.apply_symm_apply]
  · ext j
    rw [Finset.mem_map_equiv, h1 a b hab, h1 u v huv, ← hπ, Equiv.apply_symm_apply]


/-- A permutation of the ground set acts on `K(n, k)` by an automorphism. -/
theorem kneser_adj_map (n k : ℕ) (π : Perm (Fin n)) (x y : {s : Finset (Fin n) // s.card = k}) :
    (kneser n k).Adj ⟨x.1.map π.toEmbedding, by simp [x.2]⟩ ⟨y.1.map π.toEmbedding, by simp [y.2]⟩ ↔
      (kneser n k).Adj x y := by
  simp only [kneser, fromRel_adj, ne_eq, Subtype.mk.injEq, Finset.map_inj, Finset.disjoint_map]
  rw [Subtype.ext_iff]

/-- Kneser graphs are arc-transitive, so a Hamiltonian cycle can be routed through any arc. -/
theorem kneser_ham_through_arc (n k : ℕ) (hG : (kneser n k).IsHamiltonian)
    (h3 : 3 ≤ Fintype.card {s : Finset (Fin n) // s.card = k})
    (u v : {s : Finset (Fin n) // s.card = k}) (huv : (kneser n k).Adj u v) :
    ∃ σ : Perm {s : Finset (Fin n) // s.card = k}, (∀ x y, σ.SameCycle x y) ∧
      (∀ x, (kneser n k).Adj x (σ x)) ∧ σ u = v := by
  obtain ⟨σ0, hc, hadj⟩ := exists_perm_of_isHamiltonian _ hG h3
  have hdisj : ∀ x y : {s : Finset (Fin n) // s.card = k}, (kneser n k).Adj x y →
      Disjoint x.1 y.1 := by
    intro x y h
    simp only [kneser, fromRel_adj] at h
    rcases h.2 with h | h
    · exact h
    · exact h.symm
  obtain ⟨π, h1, h2⟩ := exists_perm_map_pair n k u.1 (σ0 u).1 u.1 v.1 u.2 (σ0 u).2 u.2 v.2
    (hdisj _ _ (hadj u)) (hdisj _ _ huv)
  let ψ : Perm {s : Finset (Fin n) // s.card = k} :=
    { toFun := fun s => ⟨s.1.map π.toEmbedding, by simp [s.2]⟩
      invFun := fun s => ⟨s.1.map π.symm.toEmbedding, by simp [s.2]⟩
      left_inv := fun s => by ext1; simp [Finset.map_map]
      right_inv := fun s => by ext1; simp [Finset.map_map] }
  have hψ : ∀ x y, (kneser n k).Adj (ψ x) (ψ y) ↔ (kneser n k).Adj x y :=
    fun x y => kneser_adj_map n k π x y
  have hψu : ψ u = u := Subtype.ext h1
  have hψu' : ψ⁻¹ u = u := by rw [Perm.inv_eq_iff_eq, hψu]
  refine ⟨ψ * σ0 * ψ⁻¹, fun x y => Perm.sameCycle_conj.mpr (hc _ _), fun x => ?_, ?_⟩
  · have := (hψ (ψ⁻¹ x) (σ0 (ψ⁻¹ x))).mpr (hadj _)
    simpa using this
  · simp only [Perm.mul_apply, hψu']
    exact Subtype.ext h2

theorem kneser_six_two : (kneser 6 2).IsHamiltonian :=
  kneser_of_masks 6 2 9 [48, 12, 17, 10, 36, 3, 40, 6, 24, 5, 18, 33, 20, 34]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 200000 in
theorem kneser_ten_four : (kneser 10 4).IsHamiltonian :=
  kneser_of_masks 10 4 53
    [586, 277, 680, 71, 184, 836, 169, 774, 120, 390, 593, 166, 600, 291, 596, 297, 708, 282, 
      705, 294, 712, 308, 579, 156, 354, 149, 554, 340, 547, 344, 673, 332, 178, 581, 312, 645, 
      338, 141, 594, 165, 778, 228, 771, 92, 898, 89, 676, 267, 660, 298, 720, 263, 664, 353, 
      142, 833, 150, 360, 135, 864, 15, 960, 46, 657, 78, 801, 202, 773, 90, 417, 538, 197, 
      306, 525, 114, 269, 610, 389, 624, 393, 116, 897, 106, 900, 83, 424, 534, 105, 646, 57, 
      706, 29, 834, 45, 786, 225, 284, 674, 85, 808, 86, 904, 51, 396, 561, 394, 564, 329, 658, 
      325, 58, 449, 54, 840, 163, 780, 113, 270, 240, 519, 408, 102, 281, 582, 153, 802, 209, 
      550, 401, 612, 275, 616, 402, 101, 650, 305, 652, 99, 404, 609, 154, 293, 210, 553, 212, 
      777, 198, 792, 226, 537, 452, 43, 788, 139, 848, 170, 533, 232, 785, 172, 337, 526, 368, 
      649, 326, 177, 588, 432, 75, 420, 27, 356, 523, 464, 556, 387, 568, 323, 688, 77, 912, 
      108, 531, 456, 39, 216, 549, 450, 60, 643, 300, 147, 804, 195, 816, 204, 562, 201, 278, 
      736, 23, 928, 30, 480, 540, 418, 585, 180, 330]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a354568.main := by
  intro h1 h2 h3 n k hk hn hne
  have hodd : ∀ a : ℕ, 1 ≤ a → a ≠ 2 → (kneser (2 * a + 1) a).IsHamiltonian := by
    intro a ha ha2
    rcases Nat.lt_or_ge a 3 with h | h
    · obtain rfl : a = 1 := by omega
      exact kneser_one 3 le_rfl
    · exact h2 a h
  rcases (by omega : n = 2 * k + 1 ∨ n = 2 * k + 2 ∨ 2 * k + 3 ≤ n) with h | h | h
  · subst h
    have hk2 : k ≠ 2 := by rintro rfl; exact hne rfl
    exact hodd k hk hk2
  · subst h
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 4 ∨ (3 ≤ k ∧ k ≠ 4)) with h | h | h | ⟨h, h'⟩
    · subst h; exact kneser_one 4 (by norm_num)
    · subst h; exact kneser_six_two
    · subst h; exact kneser_ten_four
    · exact h3 k h h' fun a ha _ ha2 => hodd a ha ha2
  · exact h1 n k hk h

end OMA.R_oeis_a354568_R2
