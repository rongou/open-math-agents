import OMAReductions.R_oeis_a354568_R2

/-!
Proof of the hypothesis `H3` of the reduction `oeis-a354568.R2`: for `r ≥ 3`, `r ≠ 4`, if the odd
graphs `K(2a+1, a)` with `1 ≤ a ≤ r/2`, `a ≠ 2`, are Hamiltonian, then so is `K(2r+2, r)`.

Source: J. R. Johnson, An inductive construction for Hamilton cycles in Kneser graphs, Electron.
J. Combin. 18 (2011), #P189, Theorem 1 with `s = 2`: vertices as words over pairs of points
(each pair empty, full, or holding one of its two points), levels by the number of full pairs,
block cycles transported from Hamiltonian cycles of the odd graphs, and insertions between
neighbouring blocks and levels. The bookkeeping differs from the paper: the cycle factor is a
product of block steps and an involution of pre-modification swaps, all insertions are crossed
pairs of a second involution, and the result follows from the gluing theorem once the graph of
block steps and crossed pairs is connected (level 0 by a cyclic word model, higher levels by
descent along links and attachments). The case `a = 2` (the Petersen graph, not Hamiltonian) is
replaced by a sign-selected pair of rules whose combined orbit is a Hamiltonian cycle of
`K(5, 2) × K₂` (finite check).
Layout: `KneserDev` (gluing toolkit), `H3` (codes, block steps, pair relations, crossing,
connectivity, local rules, assembly `H3.H3_dev`).
-/

-- ===== H3Base.lean =====

namespace KneserDev

def kneser (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1

open SimpleGraph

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

end KneserDev


-- ===== H3Code.lean =====

/-!
Pair codes for `K(2m, m-1)` (development file for H3)

Ground set `Fin (2 * m)` split into pairs `{2i, 2i+1}`; a vertex is coded by `v : Fin m → Val`
(`z`: neither, `p`: `2i`, `n`: `2i+1`, `t`: both). [J] J. R. Johnson, EJC 18 (2011) P189, §2.
-/

namespace H3

inductive Val | z | p | n | t
  deriving DecidableEq, Repr

instance : Fintype Val := ⟨{.z, .p, .n, .t}, by intro x; cases x <;> simp⟩

namespace Val

def wt : Val → ℕ
  | z => 0 | p => 1 | n => 1 | t => 2

/-- membership of the even (`b = false`) / odd (`b = true`) element of a pair -/
def has : Val → Bool → Bool
  | z, _ => false
  | p, b => !b
  | n, b => b
  | t, _ => true

def ofBits : Bool → Bool → Val
  | false, false => z
  | true, false => p
  | false, true => n
  | true, true => t

theorem ofBits_has (x : Val) : ofBits (x.has false) (x.has true) = x := by cases x <;> rfl

theorem has_ofBits (b0 b1 : Bool) (b : Bool) : (ofBits b0 b1).has b = if b then b1 else b0 := by
  cases b0 <;> cases b1 <;> cases b <;> rfl

/-- adjacency at one pair: disjointness of the two traces -/
def compat (x y : Val) : Prop := ∀ b, ¬ (x.has b = true ∧ y.has b = true)

instance : DecidableRel compat := fun x y => by unfold compat; infer_instance

theorem compat_symm {x y : Val} (h : compat x y) : compat y x := fun b hb => h b ⟨hb.2, hb.1⟩

theorem wt_eq (x : Val) : x.wt = (x.has false).toNat + (x.has true).toNat := by cases x <;> rfl

end Val

/-- vertices of `K(2m, m-1)` as codes -/
def Cd (m : ℕ) := {v : Fin m → Val // ∑ i, (v i).wt + 1 = m}

instance (m : ℕ) : Fintype (Cd m) := by unfold Cd; infer_instance
instance (m : ℕ) : DecidableEq (Cd m) := by unfold Cd; infer_instance

def cg (m : ℕ) : SimpleGraph (Cd m) :=
  SimpleGraph.fromRel fun v w => ∀ i, Val.compat (v.1 i) (w.1 i)

theorem cg_adj {m : ℕ} {v w : Cd m} : (cg m).Adj v w ↔ v ≠ w ∧ ∀ i, Val.compat (v.1 i) (w.1 i) := by
  unfold cg
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, fun i => Val.compat_symm (h2 i)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩

/-! ## The isomorphism with the Kneser graph -/

def kn (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1

/-- the pair index and the bit of `j : Fin (2m)` -/
def pr {m : ℕ} (j : Fin (2 * m)) : Fin m := ⟨j.1 / 2, by omega⟩
def bt {m : ℕ} (j : Fin (2 * m)) : Bool := j.1 % 2 == 1

def el {m : ℕ} (i : Fin m) (b : Bool) : Fin (2 * m) := ⟨2 * i.1 + b.toNat, by cases b <;> simp <;> omega⟩

theorem pr_el {m : ℕ} (i : Fin m) (b : Bool) : pr (el i b) = i := by
  ext; cases b <;> simp [pr, el] <;> omega

theorem bt_el {m : ℕ} (i : Fin m) (b : Bool) : bt (el i b) = b := by
  cases b <;> simp [bt, el] <;> omega

theorem el_pr_bt {m : ℕ} (j : Fin (2 * m)) : el (pr j) (bt j) = j := by
  ext; simp only [el, pr, bt]
  rcases Nat.mod_two_eq_zero_or_one j.1 with h | h <;> simp [h] <;> omega

def toSet {m : ℕ} (v : Fin m → Val) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun j => (v (pr j)).has (bt j) = true

theorem mem_toSet {m : ℕ} (v : Fin m → Val) (i : Fin m) (b : Bool) :
    el i b ∈ toSet v ↔ (v i).has b = true := by
  simp [toSet, pr_el, bt_el]

def ofSet {m : ℕ} (s : Finset (Fin (2 * m))) (i : Fin m) : Val :=
  Val.ofBits (decide (el i false ∈ s)) (decide (el i true ∈ s))

theorem card_toSet {m : ℕ} (v : Fin m → Val) : (toSet v).card = ∑ i, (v i).wt := by
  have he : Function.Injective (fun q : Fin m × Bool => el q.1 q.2) := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ h
    simp only at h
    have h1 := congrArg pr h; have h2 := congrArg bt h
    rw [pr_el, pr_el] at h1; rw [bt_el, bt_el] at h2
    rw [h1, h2]
  have : toSet v = (Finset.univ.filter fun q : Fin m × Bool => (v q.1).has q.2 = true).map
      ⟨_, he⟩ := by
    ext j; simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Prod.exists]
    constructor
    · intro h; exact ⟨pr j, bt j, h, el_pr_bt j⟩
    · rintro ⟨i, b, h, rfl⟩; rwa [pr_el, bt_el]
  rw [this, Finset.card_map, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Val.wt_eq, Fintype.sum_bool]
  cases (v i).has true <;> cases (v i).has false <;> rfl

theorem ofSet_toSet {m : ℕ} (v : Fin m → Val) : ofSet (toSet v) = v := by
  funext i
  simp only [ofSet]
  have h0 := mem_toSet v i false; have h1 := mem_toSet v i true
  conv_rhs => rw [← Val.ofBits_has (v i)]
  congr 1
  · by_cases h : el i false ∈ toSet v <;> simp_all
  · by_cases h : el i true ∈ toSet v <;> simp_all

theorem toSet_ofSet {m : ℕ} (s : Finset (Fin (2 * m))) : toSet (ofSet s) = s := by
  ext j
  rw [← el_pr_bt j, mem_toSet, ofSet, Val.has_ofBits]
  cases bt j <;> simp

def cdEquiv (r : ℕ) : Cd (r + 1) ≃ {s : Finset (Fin (2 * (r + 1))) // s.card = r} where
  toFun v := ⟨toSet v.1, by have := v.2; rw [card_toSet]; omega⟩
  invFun s := ⟨ofSet s.1, by have := s.2; rw [← card_toSet, toSet_ofSet]; omega⟩
  left_inv v := Subtype.ext (ofSet_toSet v.1)
  right_inv s := Subtype.ext (toSet_ofSet s.1)

theorem disjoint_toSet {m : ℕ} (v w : Fin m → Val) :
    Disjoint (toSet v) (toSet w) ↔ ∀ i, Val.compat (v i) (w i) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i b hb
    exact h ((mem_toSet v i b).2 hb.1) ((mem_toSet w i b).2 hb.2)
  · intro h j hv hw
    rw [← el_pr_bt j, mem_toSet] at hv hw
    exact h _ _ ⟨hv, hw⟩

def cdIso (r : ℕ) : cg (r + 1) ≃g kn (2 * (r + 1)) r where
  toEquiv := cdEquiv r
  map_rel_iff' := by
    intro v w
    show (kn _ r).Adj ⟨toSet v.1, _⟩ ⟨toSet w.1, _⟩ ↔ (cg (r + 1)).Adj v w
    rw [cg_adj]
    unfold kn
    rw [SimpleGraph.fromRel_adj]
    simp only [ne_eq, Subtype.mk.injEq]
    rw [disjoint_toSet, disjoint_toSet]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h1 (by rw [h]), ?_⟩
      rcases h2 with h2 | h2
      · exact h2
      · exact fun i => Val.compat_symm (h2 i)
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h1 (Subtype.ext ?_), Or.inl h2⟩
      rw [← ofSet_toSet v.1, ← ofSet_toSet w.1, h]

end H3


-- ===== H3Glue.lean =====

namespace H3

open Equiv KneserDev

/-- Gluing with the crossed pairs given by an involution `μ` (fixed points: no pair). -/
theorem ham_of_invol {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (h3 : 3 ≤ Fintype.card α) (σ : Perm α) (hσ : ∀ z, G.Adj z (σ z)) (μ : α → α)
    (hμ : ∀ x, μ (μ x) = x) (hcross : ∀ x, μ x ≠ x → G.Adj x (σ (μ x)))
    (hconn : ∀ a b, Relation.EqvGen (fun u v => σ.SameCycle u v ∨ v = μ u) a b) :
    G.IsHamiltonian := by
  classical
  let e := Fintype.equivFin α
  let src : Finset α := Finset.univ.filter fun x => μ x ≠ x ∧ e x < e (μ x)
  let ps : List (α × α) := src.toList.map fun x => (x, μ x)
  have hsrc : ∀ x, x ∈ src ↔ μ x ≠ x ∧ e x < e (μ x) := by
    intro x; simp [src]
  refine isHamiltonian_of_glue G h3 σ hσ ps ?_ ?_ ?_
  · rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [ps, List.mem_map, Finset.mem_toList] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      have := ((hsrc x).1 hx).1
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact fun h => this h.symm
    · simp only [ps, List.pairwise_map]
      refine (Finset.nodup_toList src).imp_of_mem fun {x y} hx hy hxy => ?_
      rw [Finset.mem_toList, hsrc] at hx hy
      intro z hz1 hz2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · exact hxy h
      · rw [h, hμ] at hx; exact absurd (hx.2.trans hy.2) (lt_irrefl _)
      · rw [← h, hμ] at hy; exact absurd (hx.2.trans hy.2) (lt_irrefl _)
      · exact hxy (by rw [← hμ x, h, hμ])
  · intro p hp
    simp only [ps, List.mem_map, Finset.mem_toList] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    have hne := ((hsrc x).1 hx).1
    refine ⟨hcross x hne, ?_⟩
    have := hcross (μ x) (by rw [hμ]; exact fun h => hne h.symm)
    rwa [hμ] at this
  · intro a b
    have key : ∀ u v, (σ.SameCycle u v ∨ v = μ u) →
        Relation.EqvGen (fun u v => σ.SameCycle u v ∨ (u, v) ∈ ps) u v := by
      intro u v huv
      rcases huv with h | rfl
      · exact .rel _ _ (Or.inl h)
      · by_cases hfix : μ u = u
        · rw [hfix]; exact .refl _
        · have hmem : ∀ x, x ∈ src → (x, μ x) ∈ ps := fun x hx => by
            simp only [ps, List.mem_map, Finset.mem_toList]; exact ⟨x, hx, rfl⟩
          rcases lt_or_gt_of_ne (fun h : e u = e (μ u) => hfix (e.injective h).symm) with h | h
          · exact .rel _ _ (Or.inr (hmem u ((hsrc u).2 ⟨hfix, h⟩)))
          · have := hmem (μ u) ((hsrc _).2 ⟨by rw [hμ]; exact fun h' => hfix h'.symm, by rwa [hμ]⟩)
            rw [hμ] at this
            exact .symm _ _ (.rel _ _ (Or.inr this))
    induction hconn a b with
    | rel x y h => exact key x y h
    | refl => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

end H3


-- ===== H3Merge.lean =====

namespace H3

open Equiv

/-- Composing with an involution `ν` whose moved points lie in pairwise different cycles of `σ`
only merges cycles: `z`, `σ z` and `ν z` stay in one cycle of `σ * ν`. -/
theorem merge_sameCycle {α : Type*} [Fintype α] [DecidableEq α] (σ ν : Perm α)
    (hν : ∀ x, ν (ν x) = x) (hone : ∀ x z, ν x ≠ x → ν z ≠ z → σ.SameCycle x z → x = z) (z : α) :
    (σ * ν).SameCycle z (σ z) ∧ (σ * ν).SameCycle z (ν z) := by
  by_cases hz : ν z = z
  · refine ⟨⟨1, by simp [hz]⟩, by rw [hz]⟩
  set y := ν z with hy
  have hyz : y ≠ z := hz
  have hνy : ν y = z := hν z
  have hmy : ν y ≠ y := by rw [hνy]; exact fun h => hyz h.symm
  -- the σ-orbit from σ y back to y avoids other moved points
  have hex : ∃ i : ℕ, (σ ^ i) (σ y) = y := by
    obtain ⟨i, hi⟩ := (σ.sameCycle_apply_right.2 (Perm.SameCycle.refl σ y)).symm.exists_nat_pow_eq
    exact ⟨i, hi⟩
  classical
  let i := Nat.find hex
  have hi : (σ ^ i) (σ y) = y := Nat.find_spec hex
  have hlt : ∀ j < i, (σ ^ j) (σ y) ≠ y := fun j hj => Nat.find_min hex hj
  have key : ∀ j ≤ i, ((σ * ν) ^ j) (σ y) = (σ ^ j) (σ y) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hj' : j < i := hj
      rw [pow_succ', Perm.mul_apply, ih hj'.le, pow_succ', Perm.mul_apply]
      set w := (σ ^ j) (σ y)
      have hw : w ≠ y := hlt j hj'
      have hfix : ν w = w := by
        by_contra hne
        have hsc : σ.SameCycle w y := by
          refine Perm.SameCycle.symm ?_
          refine ⟨((j + 1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, pow_succ, Perm.mul_apply]
        exact hw (hone w y hne hmy hsc)
      show σ (ν w) = σ w
      rw [hfix]
  have h1 : (σ * ν).SameCycle (σ y) y := ⟨i, by rw [zpow_natCast, key i le_rfl, hi]⟩
  have hzy : (σ * ν).SameCycle z y := by
    have : (σ * ν) z = σ y := by simp [hy]
    exact (Perm.SameCycle.trans ⟨1, by simp [this]⟩ h1)
  have hyσ : (σ * ν).SameCycle y (σ z) := ⟨1, by simp [hνy]⟩
  exact ⟨hzy.trans hyσ, hzy⟩

end H3


-- ===== H3Rank.lean =====

/-! Order-preserving transport between a finite set `U ⊆ Fin m` and `range |U|`. -/

namespace H3

open Finset

variable {m : ℕ}

def rk (U : Finset (Fin m)) (x : Fin m) : ℕ := (U.filter (· < x)).card

/-- push a local set `S ⊆ range |U|` into `U` -/
def push (U : Finset (Fin m)) (S : Finset ℕ) : Finset (Fin m) := U.filter fun x => rk U x ∈ S

/-- pull `A ⊆ U` to local coordinates -/
def pull (U : Finset (Fin m)) (A : Finset (Fin m)) : Finset ℕ := A.image (rk U)

theorem rk_lt_of_lt {U : Finset (Fin m)} {x y : Fin m} (hx : x ∈ U) (hxy : x < y) : rk U x < rk U y := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun h => ?_⟩
  · simp only [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hxy⟩
  · have := h (mem_filter.2 ⟨hx, hxy⟩); simp at this

theorem rk_le_of_le {U : Finset (Fin m)} {x y : Fin m} (hxy : x ≤ y) : rk U x ≤ rk U y := by
  unfold rk
  apply Finset.card_le_card
  intro z hz; simp only [mem_filter] at hz ⊢; exact ⟨hz.1, lt_of_lt_of_le hz.2 hxy⟩

theorem rk_injOn (U : Finset (Fin m)) : Set.InjOn (rk U) U := by
  intro x hx y hy h
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact absurd h (rk_lt_of_lt hx hxy).ne
  · rfl
  · exact absurd h (rk_lt_of_lt hy hxy).ne'

theorem rk_lt_card {U : Finset (Fin m)} {x : Fin m} (hx : x ∈ U) : rk U x < U.card := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨filter_subset _ _, fun h => ?_⟩
  have := h hx; simp at this

theorem image_rk (U : Finset (Fin m)) : U.image (rk U) = range U.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
    exact mem_range.2 (rk_lt_card hx)
  · rw [card_range, card_image_of_injOn (rk_injOn U)]

theorem exists_rk {U : Finset (Fin m)} {k : ℕ} (hk : k < U.card) : ∃ x ∈ U, rk U x = k := by
  have : k ∈ U.image (rk U) := by rw [image_rk]; exact mem_range.2 hk
  simpa using this

theorem mem_push {U : Finset (Fin m)} {S : Finset ℕ} {x : Fin m} :
    x ∈ push U S ↔ x ∈ U ∧ rk U x ∈ S := mem_filter

theorem push_subset (U : Finset (Fin m)) (S : Finset ℕ) : push U S ⊆ U := filter_subset _ _

theorem pull_push {U : Finset (Fin m)} {S : Finset ℕ} (hS : S ⊆ range U.card) :
    pull U (push U S) = S := by
  ext k
  simp only [pull, mem_image, mem_push]
  constructor
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
  · intro hk
    obtain ⟨x, hx, rfl⟩ := exists_rk (mem_range.1 (hS hk))
    exact ⟨x, ⟨hx, hk⟩, rfl⟩

theorem push_pull {U A : Finset (Fin m)} (hA : A ⊆ U) : push U (pull U A) = A := by
  ext x
  simp only [mem_push, pull, mem_image]
  constructor
  · rintro ⟨hx, y, hy, hxy⟩
    rwa [← rk_injOn U (hA hy) hx hxy]
  · intro hx; exact ⟨hA hx, x, hx, rfl⟩

theorem pull_subset {U A : Finset (Fin m)} (hA : A ⊆ U) : pull U A ⊆ range U.card := by
  intro k hk
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
  exact mem_range.2 (rk_lt_card (hA hx))

theorem card_pull {U A : Finset (Fin m)} (hA : A ⊆ U) : (pull U A).card = A.card :=
  card_image_of_injOn ((rk_injOn U).mono (by exact_mod_cast hA))

theorem card_push {U : Finset (Fin m)} {S : Finset ℕ} (hS : S ⊆ range U.card) :
    (push U S).card = S.card := by
  conv_rhs => rw [← pull_push hS]
  rw [card_pull (push_subset U S)]

theorem push_mono {U : Finset (Fin m)} {S T : Finset ℕ} (h : S ⊆ T) : push U S ⊆ push U T := by
  intro x hx; rw [mem_push] at hx ⊢; exact ⟨hx.1, h hx.2⟩

theorem push_inter (U : Finset (Fin m)) (S T : Finset ℕ) : push U (S ∩ T) = push U S ∩ push U T := by
  ext x; simp only [mem_push, mem_inter]; tauto

theorem disjoint_push {U : Finset (Fin m)} {S T : Finset ℕ} (h : Disjoint S T) :
    Disjoint (push U S) (push U T) := by
  rw [Finset.disjoint_left] at h ⊢
  intro x hS hT; exact h (mem_push.1 hS).2 (mem_push.1 hT).2

/-! ## Moving one element up by one -/

theorem swap_lt_iff {u u' x y : Fin m} (hu' : u'.1 = u.1 + 1) (hy : y ≠ u') (hx : x ≠ u') :
    Equiv.swap u u' y < Equiv.swap u u' x ↔ y < x := by
  have hne : u ≠ u' := fun h => by rw [h] at hu'; omega
  have hy' : y.1 ≠ u'.1 := fun h => hy (Fin.ext h)
  have hx' : x.1 ≠ u'.1 := fun h => hx (Fin.ext h)
  by_cases hyu : y = u <;> by_cases hxu : x = u
  · subst hyu; subst hxu; simp
  · subst hyu
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxu hx, Fin.lt_def, Fin.lt_def]
    have : x.1 ≠ y.1 := fun h => hxu (Fin.ext h)
    omega
  · subst hxu
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyu hy, Fin.lt_def, Fin.lt_def]
    have : y.1 ≠ x.1 := fun h => hyu (Fin.ext h)
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne hyu hy, Equiv.swap_apply_of_ne_of_ne hxu hx]

/-- moving `u ∈ U` to `u' = u + 1 ∉ U` keeps all ranks (`u'` inherits the rank of `u`) -/
theorem rk_swap {U : Finset (Fin m)} {u u' : Fin m} (hu' : u'.1 = u.1 + 1) (hU : u' ∉ U) {x : Fin m}
    (hx : x ≠ u') : rk (U.image (Equiv.swap u u')) (Equiv.swap u u' x) = rk U x := by
  unfold rk
  rw [Finset.filter_image, Finset.card_image_of_injective _ (Equiv.injective _)]
  congr 1
  apply Finset.filter_congr
  intro y hy
  exact swap_lt_iff hu' (fun h => hU (h ▸ hy)) hx

theorem rk_swap_of_ne {U : Finset (Fin m)} {u u' : Fin m} (hu' : u'.1 = u.1 + 1) (hU : u' ∉ U)
    {x : Fin m} (hx : x ≠ u') (hxu : x ≠ u) : rk (U.image (Equiv.swap u u')) x = rk U x := by
  have := rk_swap hu' hU hx
  rwa [Equiv.swap_apply_of_ne_of_ne hxu hx] at this

end H3


-- ===== H3Local.lean =====

/-! Local rules on `a`-subsets of `range (2a+1)` (odd graph `K(2a+1, a)` in `ℕ`-coordinates). -/

namespace H3

open Finset Equiv KneserDev

/-- vertices of the odd graph `K(2a+1,a)` as subsets of `ℕ` -/
def V (a : ℕ) : Finset (Finset ℕ) := (range (2 * a + 1)).powersetCard a

theorem mem_V {a : ℕ} {S : Finset ℕ} : S ∈ V a ↔ S ⊆ range (2 * a + 1) ∧ S.card = a :=
  mem_powersetCard

def toN {n : ℕ} (s : Finset (Fin n)) : Finset ℕ := s.map Fin.valEmbedding

def ofN (n : ℕ) (S : Finset ℕ) : Finset (Fin n) := univ.filter fun i : Fin n => i.1 ∈ S

theorem mem_toN {n : ℕ} {s : Finset (Fin n)} {k : ℕ} : k ∈ toN s ↔ ∃ h : k < n, (⟨k, h⟩ : Fin n) ∈ s := by
  simp only [toN, mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.2, hi⟩
  · rintro ⟨h, hk⟩; exact ⟨_, hk, rfl⟩

theorem toN_ofN {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) : toN (ofN n S) = S := by
  ext k; rw [mem_toN]; simp only [ofN, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨mem_range.1 (hS h), h⟩

theorem ofN_toN {n : ℕ} (s : Finset (Fin n)) : ofN n (toN s) = s := by
  ext i; simp only [ofN, mem_filter, mem_univ, true_and, mem_toN]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩

theorem card_toN {n : ℕ} (s : Finset (Fin n)) : (toN s).card = s.card := card_map _

theorem toN_subset {n : ℕ} (s : Finset (Fin n)) : toN s ⊆ range n := by
  intro k hk; obtain ⟨h, _⟩ := mem_toN.1 hk; exact mem_range.2 h

theorem card_ofN {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) : (ofN n S).card = S.card := by
  rw [← card_toN, toN_ofN hS]

theorem disjoint_toN {n : ℕ} {s t : Finset (Fin n)} : Disjoint (toN s) (toN t) ↔ Disjoint s t := by
  unfold toN; exact disjoint_map _

/-- a permutation of the `k`-subsets of `Fin n`, read on `Finset ℕ` (identity off `V`) -/
def liftP {n k : ℕ} (π : Perm {s : Finset (Fin n) // s.card = k}) (S : Finset ℕ) : Finset ℕ :=
  if h : (ofN n S).card = k then toN (π ⟨ofN n S, h⟩).1 else S

theorem liftP_spec {n k : ℕ} (π : Perm {s : Finset (Fin n) // s.card = k}) (s : {s : Finset (Fin n) // s.card = k}) :
    liftP π (toN s.1) = toN (π s).1 := by
  unfold liftP
  rw [dif_pos (by rw [ofN_toN]; exact s.2)]
  congr 3
  exact Subtype.ext (ofN_toN _)

/-- every `S ⊆ range n` with `|S| = k` is `toN s` -/
theorem exists_toN {n k : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) (hk : S.card = k) :
    ∃ s : {s : Finset (Fin n) // s.card = k}, toN s.1 = S :=
  ⟨⟨ofN n S, by rw [card_ofN hS, hk]⟩, toN_ofN hS⟩

theorem liftP_iter {n k : ℕ} (π : Perm {s : Finset (Fin n) // s.card = k}) (j : ℕ)
    (s : {s : Finset (Fin n) // s.card = k}) : (liftP π)^[j] (toN s.1) = toN ((π ^ j) s).1 := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, liftP_spec, ih, pow_succ, Perm.mul_apply]

/-- the rule for `a ≥ 3`: a Hamiltonian cycle of `K(2a+1,a)` through `[0,a) → [a+1, 2a]` -/
structure CycRule (a : ℕ) where
  ρ : Finset ℕ → Finset ℕ
  maps : ∀ S ∈ V a, ρ S ∈ V a
  disj : ∀ S ∈ V a, Disjoint S (ρ S)
  inj : Set.InjOn ρ (V a)
  cyc : ∀ S ∈ V a, ∀ S' ∈ V a, ∃ j, ρ^[j] S = S'
  gam : ρ (range a) = (range (2 * a + 1)).filter fun i => a < i

theorem card_K (a : ℕ) (ha : 1 ≤ a) : 3 ≤ Fintype.card {s : Finset (Fin (2 * a + 1)) // s.card = a} := by
  rw [Fintype.card_subtype, show (univ.filter fun s : Finset (Fin (2 * a + 1)) => s.card = a) =
    univ.powersetCard a by ext; simp [mem_powersetCard], card_powersetCard, card_univ, Fintype.card_fin]
  calc 3 ≤ 2 * a + 1 := by omega
    _ = (2 * a + 1).choose 1 := by simp
    _ ≤ (2 * a + 1).choose a := by
      have := Nat.choose_le_middle 1 (2 * a + 1)
      rwa [show (2 * a + 1) / 2 = a by omega] at this

theorem toN_inj {n : ℕ} {s t : Finset (Fin n)} (h : toN s = toN t) : s = t := by
  rw [← ofN_toN s, h, ofN_toN]

theorem mem_V_toN {n k : ℕ} (s : {s : Finset (Fin n) // s.card = k}) (hn : n = 2 * k + 1) :
    toN s.1 ∈ V k := by
  rw [mem_V]; exact ⟨hn ▸ toN_subset _, by rw [card_toN, s.2]⟩

theorem kn_disj {n k : ℕ} {x y : {s : Finset (Fin n) // s.card = k}} (h : (kneser n k).Adj x y) :
    Disjoint x.1 y.1 := by
  simp only [kneser, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact h
  · exact h.symm

theorem cycRule_of_ham (a : ℕ) (ha : 1 ≤ a) (hG : (kneser (2 * a + 1) a).IsHamiltonian) :
    Nonempty (CycRule a) := by
  have hI : range a ⊆ range (2 * a + 1) := fun i hi => by simp only [mem_range] at hi ⊢; omega
  have hJ : (range (2 * a + 1)).filter (fun i => a < i) ⊆ range (2 * a + 1) := filter_subset _ _
  have hJc : ((range (2 * a + 1)).filter fun i => a < i).card = a := by
    have : (range (2 * a + 1)).filter (fun i => a < i) = Ico (a + 1) (2 * a + 1) := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this, Nat.card_Ico]; omega
  obtain ⟨u, hu⟩ := exists_toN hI (card_range a)
  obtain ⟨v, hv⟩ := exists_toN hJ hJc
  have huv : (kneser (2 * a + 1) a).Adj u v := by
    simp only [kneser, SimpleGraph.fromRel_adj]
    have hd : Disjoint u.1 v.1 := by
      rw [← disjoint_toN, hu, hv, Finset.disjoint_left]
      intro i h1 h2; simp only [mem_range, mem_filter] at h1 h2; omega
    refine ⟨fun h => ?_, Or.inl hd⟩
    rw [h] at hd
    have : v.1 = ∅ := disjoint_self.1 hd
    have hc := v.2; rw [this, card_empty] at hc; omega
  obtain ⟨σ, hcyc, hadj, hσuv⟩ := kneser_ham_through_arc _ _ hG (card_K a ha) u v huv
  have hrep : ∀ S ∈ V a, ∃ s : {s : Finset (Fin (2 * a + 1)) // s.card = a}, toN s.1 = S := by
    intro S hS; rw [mem_V] at hS; exact exists_toN hS.1 hS.2
  refine ⟨{ ρ := liftP σ, maps := ?_, disj := ?_, inj := ?_, cyc := ?_, gam := ?_ }⟩
  · intro S hS
    obtain ⟨s, rfl⟩ := hrep S hS
    rw [liftP_spec]; exact mem_V_toN _ rfl
  · intro S hS
    obtain ⟨s, rfl⟩ := hrep S hS
    rw [liftP_spec, disjoint_toN]; exact kn_disj (hadj s)
  · intro S hS S' hS' h
    obtain ⟨s, rfl⟩ := hrep S hS
    obtain ⟨s', rfl⟩ := hrep S' hS'
    simp only [liftP_spec] at h
    have := σ.injective (Subtype.ext (toN_inj h))
    rw [this]
  · intro S hS S' hS'
    obtain ⟨s, rfl⟩ := hrep S hS
    obtain ⟨s', rfl⟩ := hrep S' hS'
    obtain ⟨j, hj⟩ := (hcyc s s').exists_nat_pow_eq
    exact ⟨j, by rw [liftP_iter, hj]⟩
  · rw [← hu, liftP_spec, hσuv, hv]

end H3


-- ===== H3Sigma.lean =====

/-! The block 2-factor `σ_b` on codes (design D, see PLAN.md). -/

namespace H3

open Finset Equiv

namespace Val

def neg : Val → Val
  | z => z | p => n | n => p | t => t

def isB (x : Val) : Prop := x = p ∨ x = n

instance : DecidablePred isB := fun x => by unfold isB; infer_instance

theorem neg_neg (x : Val) : x.neg.neg = x := by cases x <;> rfl

theorem isB_neg {x : Val} : x.neg.isB ↔ x.isB := by cases x <;> simp [neg, isB]

theorem wt_neg (x : Val) : x.neg.wt = x.wt := by cases x <;> rfl

theorem compat_neg {x : Val} (h : x.isB) : compat x x.neg := by
  rcases h with rfl | rfl <;> (intro b; cases b <;> simp [has, neg])

theorem wt_cases (x : Val) : x.wt = (if x.isB then 1 else 0) + (if x = t then 2 else 0) := by
  cases x <;> simp [wt, isB]

end Val

variable {m : ℕ}

def Bs (v : Fin m → Val) : Finset (Fin m) := univ.filter fun i => (v i).isB
def As (v : Fin m → Val) : Finset (Fin m) := univ.filter fun i => v i = .t
def Us (v : Fin m → Val) : Finset (Fin m) := univ.filter fun i => ¬ (v i).isB

theorem sum_wt (v : Fin m → Val) : ∑ i, (v i).wt = (Bs v).card + 2 * (As v).card := by
  simp only [Val.wt_cases, sum_add_distrib, Bs, As, card_filter, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

theorem card_Us (v : Fin m → Val) : (Us v).card + (Bs v).card = m := by
  rw [Us, Bs, add_comm, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

theorem As_subset_Us (v : Fin m → Val) : As v ⊆ Us v := by
  intro i hi; simp only [As, Us, mem_filter, mem_univ, true_and] at hi ⊢
  rw [hi]; simp [Val.isB]

/-- for a code vertex, `|U| = 2|A| + 1` -/
theorem card_Us_eq (v : Cd m) : (Us v.1).card = 2 * (As v.1).card + 1 := by
  have h1 := v.2; have h2 := card_Us v.1; rw [sum_wt] at h1; omega

/-- first sign: `true` iff the first `B`-coordinate is `p` -/
def fsg (v : Fin m → Val) : Bool :=
  if h : (Bs v).Nonempty then decide (v ((Bs v).min' h) = .p) else true

/-- last sign -/
def lsg (v : Fin m → Val) : Bool :=
  if h : (Bs v).Nonempty then decide (v ((Bs v).max' h) = .p) else true

theorem mem_Bs {v : Fin m → Val} {i : Fin m} : i ∈ Bs v ↔ (v i).isB := by simp [Bs]
theorem mem_As {v : Fin m → Val} {i : Fin m} : i ∈ As v ↔ v i = .t := by simp [As]
theorem mem_Us {v : Fin m → Val} {i : Fin m} : i ∈ Us v ↔ ¬ (v i).isB := by simp [Us]

/-- the local rule is a fixed-point-free bijection on `V a` (for each sign) -/
def RuleOK (ρ : Bool → Finset ℕ → Finset ℕ) (a : ℕ) : Prop :=
  ∀ s, (∀ S ∈ V a, ρ s S ∈ V a ∧ Disjoint S (ρ s S)) ∧ Set.InjOn (ρ s) (V a)

/-- the new `A` of a block step -/
def newA (ρ : ℕ → Bool → Finset ℕ → Finset ℕ) (v : Fin m → Val) : Finset (Fin m) :=
  push (Us v) (ρ (As v).card (fsg v) (pull (Us v) (As v)))

def blkF (ρ : ℕ → Bool → Finset ℕ → Finset ℕ) (v : Fin m → Val) : Fin m → Val := fun i =>
  if (v i).isB then (v i).neg else if i ∈ newA ρ v then .t else .z

theorem pull_mem_V (v : Cd m) : pull (Us v.1) (As v.1) ∈ V (As v.1).card := by
  rw [mem_V]
  refine ⟨?_, card_pull (As_subset_Us _)⟩
  have := pull_subset (As_subset_Us v.1); rwa [card_Us_eq] at this

theorem card_Us_le (v : Fin m → Val) : (Us v).card ≤ m := by have := card_Us v; omega

section rules
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ}
  (hρ : ∀ a, 1 ≤ a → 2 * a + 1 ≤ m → RuleOK (ρ a) a)
include hρ

theorem newA_spec (v : Cd m) (ha : 1 ≤ (As v.1).card) :
    newA ρ v.1 ⊆ Us v.1 ∧ (newA ρ v.1).card = (As v.1).card ∧ Disjoint (As v.1) (newA ρ v.1) := by
  have hU := card_Us_eq v
  have hok := (hρ _ ha (by have := card_Us_le v.1; omega) (fsg v.1)).1 _ (pull_mem_V v)
  have hS := mem_V.1 hok.1
  have hsub : ρ (As v.1).card (fsg v.1) (pull (Us v.1) (As v.1)) ⊆ range (Us v.1).card := by
    rw [hU]; exact hS.1
  refine ⟨push_subset _ _, by rw [newA, card_push hsub, hS.2], ?_⟩
  have := disjoint_push (U := Us v.1) hok.2
  rwa [push_pull (As_subset_Us _)] at this

theorem blkF_B (v : Fin m → Val) (i : Fin m) (h : (v i).isB) : blkF ρ v i = (v i).neg := by
  simp [blkF, h]

theorem Bs_blkF (v : Fin m → Val) : Bs (blkF ρ v) = Bs v := by
  ext i; simp only [mem_Bs, blkF]
  by_cases h : (v i).isB
  · simp [h, Val.isB_neg]
  · simp only [h, if_false]; split_ifs <;> simp [Val.isB, h]

theorem As_blkF (v : Cd m) (ha : 1 ≤ (As v.1).card) : As (blkF ρ v.1) = newA ρ v.1 := by
  ext i; simp only [mem_As, blkF]
  by_cases h : (v.1 i).isB
  · simp only [h, if_true]
    constructor
    · intro h'; rcases h with h | h <;> rw [h] at h' <;> cases h'
    · intro hi; exact absurd ((newA_spec hρ v ha).1 hi) (by simp [mem_Us, h])
  · simp only [h, if_false]; split_ifs with h2 <;> simp [h2]

theorem blkF_mem (v : Cd m) (ha : 1 ≤ (As v.1).card) : ∑ i, (blkF ρ v.1 i).wt + 1 = m := by
  rw [sum_wt, Bs_blkF hρ, As_blkF hρ v ha, (newA_spec hρ v ha).2.1, ← sum_wt]; exact v.2

end rules

def nx {m : ℕ} (i : Fin m) : Fin m := finRotate m i

theorem nx_val {m : ℕ} (i : Fin m) : (nx i).1 = if i.1 + 1 = m then 0 else i.1 + 1 := by
  unfold nx
  rcases m with _ | m
  · exact i.elim0
  · rw [finRotate_succ_apply, Fin.val_add_one]
    split_ifs with h1 h2 h2 <;> simp_all [Fin.ext_iff] <;> omega

theorem nx_ne {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : nx i ≠ i := by
  intro h; have := congrArg Fin.val h; rw [nx_val] at this; split_ifs at this <;> omega

theorem nx_inj {m : ℕ} : Function.Injective (nx : Fin m → Fin m) := (finRotate m).injective

theorem Us_nonempty (v : Cd m) : (Us v.1).Nonempty := by
  rw [← card_pos, card_Us_eq]; omega

/-- zero position (meaningful at level 0) -/
def zp (v : Cd m) : Fin m := (Us v.1).min' (Us_nonempty v)

theorem Us_lev0 (v : Cd m) (h0 : (As v.1).card = 0) : Us v.1 = {zp v} := by
  have hc : (Us v.1).card = 1 := by rw [card_Us_eq, h0]
  obtain ⟨x, hx⟩ := card_eq_one.1 hc
  have : zp v = x := by
    have h1 : zp v ∈ Us v.1 := (Us v.1).min'_mem (Us_nonempty v)
    rw [hx] at h1; exact mem_singleton.1 h1
  rw [hx, this]

theorem isB_lev0 (v : Cd m) (h0 : (As v.1).card = 0) {i : Fin m} (hi : i ≠ zp v) : (v.1 i).isB := by
  by_contra h
  have : i ∈ Us v.1 := mem_Us.2 h
  rw [Us_lev0 v h0, mem_singleton] at this; exact hi this

theorem zp_val (v : Cd m) (h0 : (As v.1).card = 0) : v.1 (zp v) = .z := by
  have h1 : zp v ∈ Us v.1 := (Us v.1).min'_mem (Us_nonempty v)
  have h2 : zp v ∉ As v.1 := by rw [card_eq_zero.1 h0]; simp
  rw [mem_Us] at h1; rw [mem_As] at h2
  cases hv : v.1 (zp v) <;> simp_all [Val.isB]

/-- level 0: the zero moves one step (cyclically), everything else is negated -/
def rotF (v : Cd m) : Fin m → Val := fun i =>
  if i = zp v then (v.1 (nx (zp v))).neg else if i = nx (zp v) then .z else (v.1 i).neg

section lev0
variable (hm : 2 ≤ m) (v : Cd m) (h0 : (As v.1).card = 0)
include hm h0

theorem rotF_isB {i : Fin m} (hi : i ≠ nx (zp v)) : (rotF v i).isB := by
  unfold rotF
  split_ifs with h1
  · rw [Val.isB_neg]; exact isB_lev0 v h0 (nx_ne hm _)
  · rw [Val.isB_neg]; exact isB_lev0 v h0 h1

theorem rotF_nx : rotF v (nx (zp v)) = .z := by
  unfold rotF; rw [if_neg (nx_ne hm _), if_pos rfl]

theorem Us_rotF : Us (rotF v) = {nx (zp v)} := by
  ext i; rw [mem_Us, mem_singleton]
  constructor
  · intro h; by_contra hi; exact h (rotF_isB hm v h0 hi)
  · rintro rfl; rw [rotF_nx hm v h0]; simp [Val.isB]

theorem As_rotF : As (rotF v) = ∅ := by
  ext i; rw [mem_As]; simp only [Finset.notMem_empty, iff_false]
  by_cases hi : i = nx (zp v)
  · rw [hi, rotF_nx hm v h0]; simp
  · intro h; have := rotF_isB hm v h0 hi; rw [h] at this; simp [Val.isB] at this

theorem rotF_mem : ∑ i, (rotF v i).wt + 1 = m := by
  rw [sum_wt, As_rotF hm v h0, card_empty]
  have := card_Us (rotF v); rw [Us_rotF hm v h0, card_singleton] at this; omega

end lev0

theorem Val.compat_z_left (y : Val) : Val.compat .z y := fun b h => by simp [Val.has] at h
theorem Val.compat_z_right (x : Val) : Val.compat x .z := fun b h => by simp [Val.has] at h
theorem Val.neg_inj {x y : Val} (h : x.neg = y.neg) : x = y := by
  rw [← Val.neg_neg x, h, Val.neg_neg]

theorem fsg_congr {v w : Fin m → Val} (hB : Bs v = Bs w) (h : ∀ i ∈ Bs v, v i = w i) :
    fsg v = fsg w := by
  unfold fsg
  by_cases hn : (Bs v).Nonempty
  · have hn' : (Bs w).Nonempty := by rw [← hB]; exact hn
    rw [dif_pos hn, dif_pos hn']
    have : (Bs v).min' hn = (Bs w).min' hn' := by congr 1
    rw [this, h _ (by rw [hB]; exact (Bs w).min'_mem hn')]
  · have hn' : ¬ (Bs w).Nonempty := by rw [← hB]; exact hn
    rw [dif_neg hn, dif_neg hn']

theorem lsg_congr {v w : Fin m → Val} (hB : Bs v = Bs w) (h : ∀ i ∈ Bs v, v i = w i) :
    lsg v = lsg w := by
  unfold lsg
  by_cases hn : (Bs v).Nonempty
  · have hn' : (Bs w).Nonempty := by rw [← hB]; exact hn
    rw [dif_pos hn, dif_pos hn']
    have : (Bs v).max' hn = (Bs w).max' hn' := by congr 1
    rw [this, h _ (by rw [hB]; exact (Bs w).max'_mem hn')]
  · have hn' : ¬ (Bs w).Nonempty := by rw [← hB]; exact hn
    rw [dif_neg hn, dif_neg hn']

/-- a code is determined by `B`, the values on `B`, and `A` -/
theorem code_ext {v w : Fin m → Val} (hB : Bs v = Bs w) (h : ∀ i ∈ Bs v, v i = w i)
    (hA : As v = As w) : v = w := by
  funext i
  by_cases hi : i ∈ Bs v
  · exact h i hi
  · have hi' : i ∉ Bs w := hB ▸ hi
    rw [mem_Bs] at hi hi'
    by_cases ha : i ∈ As v
    · have ha' : i ∈ As w := hA ▸ ha
      rw [mem_As] at ha ha'; rw [ha, ha']
    · have ha' : i ∉ As w := hA ▸ ha
      rw [mem_As] at ha ha'
      cases hv : v i <;> cases hw : w i <;> simp_all [Val.isB]

section sig
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ}
  (hρ : ∀ a, 1 ≤ a → 2 * a + 1 ≤ m → RuleOK (ρ a) a) (hm : 2 ≤ m)

def sgF (ρ : ℕ → Bool → Finset ℕ → Finset ℕ) (v : Cd m) : Fin m → Val :=
  if (As v.1).card = 0 then rotF v else blkF ρ v.1

include hρ hm

theorem sgF_mem (v : Cd m) : ∑ i, (sgF ρ v i).wt + 1 = m := by
  unfold sgF
  split_ifs with h
  · exact rotF_mem hm v h
  · exact blkF_mem hρ v (by omega)

theorem card_As_sgF (v : Cd m) : (As (sgF ρ v)).card = (As v.1).card := by
  unfold sgF
  split_ifs with h
  · rw [As_rotF hm v h, h, card_empty]
  · rw [As_blkF hρ v (by omega), (newA_spec hρ v (by omega)).2.1]

theorem sgF_inj {v w : Cd m} (h : sgF ρ v = sgF ρ w) : v = w := by
  have hl := card_As_sgF hρ hm v
  rw [h, card_As_sgF hρ hm w] at hl
  apply Subtype.ext
  unfold sgF at h
  by_cases h0 : (As v.1).card = 0
  · have h0' : (As w.1).card = 0 := by omega
    rw [if_pos h0, if_pos h0'] at h
    have hz : zp v = zp w := by
      have := Us_rotF hm v h0; rw [h, Us_rotF hm w h0'] at this
      exact nx_inj (mem_singleton.1 (this ▸ mem_singleton_self _)).symm
    funext i
    by_cases hi : i = zp v
    · rw [hi, zp_val v h0, hz, zp_val w h0']
    · by_cases hi' : i = nx (zp v)
      · have := congrFun h (zp v)
        simp only [rotF, if_pos rfl, ← hz] at this
        rw [hi']; exact Val.neg_inj this
      · have := congrFun h i
        simp only [rotF, if_neg hi, if_neg hi', ← hz] at this
        exact Val.neg_inj this
  · have h0' : ¬ (As w.1).card = 0 := by omega
    rw [if_neg h0, if_neg h0'] at h
    have hB : Bs v.1 = Bs w.1 := by rw [← Bs_blkF hρ v.1, h, Bs_blkF hρ]
    have hvB : ∀ i ∈ Bs v.1, v.1 i = w.1 i := by
      intro i hi
      have h1 := congrFun h i
      rw [blkF_B hρ _ _ (mem_Bs.1 hi), blkF_B hρ _ _ (mem_Bs.1 (hB ▸ hi))] at h1
      exact Val.neg_inj h1
    refine code_ext hB hvB ?_
    have hA := As_blkF hρ v (by omega)
    rw [h, As_blkF hρ w (by omega)] at hA
    have hU : Us v.1 = Us w.1 := by
      ext i; rw [mem_Us, mem_Us, ← mem_Bs, ← mem_Bs, hB]
    have hs : fsg v.1 = fsg w.1 := fsg_congr hB hvB
    have hcard : (As v.1).card = (As w.1).card := hl.symm
    unfold newA at hA
    rw [← hU, ← hs, ← hcard] at hA
    have ha : 1 ≤ (As v.1).card := by omega
    have hok := hρ _ ha (by have := card_Us_le v.1; have := card_Us_eq v; omega) (fsg v.1)
    have hpw : pull (Us v.1) (As w.1) ∈ V (As v.1).card := by
      have := pull_mem_V w; rwa [← hcard, ← hU] at this
    have hsub : ∀ X ∈ V (As v.1).card, X ⊆ range (Us v.1).card := by
      intro X hX; rw [card_Us_eq]; exact (mem_V.1 hX).1
    have h2 := congrArg (pull (Us v.1)) hA
    rw [pull_push (hsub _ ((hok.1 _ (pull_mem_V v)).1)), pull_push (hsub _ ((hok.1 _ hpw).1))] at h2
    have h3 := hok.2 (pull_mem_V v) hpw h2.symm
    have := congrArg (push (Us v.1)) h3
    rwa [push_pull (As_subset_Us _), hU, push_pull (As_subset_Us _)] at this

def sg1 (v : Cd m) : Cd m := ⟨sgF ρ v, sgF_mem hρ hm v⟩

theorem sg1_inj : Function.Injective (sg1 hρ hm) := fun v w h =>
  sgF_inj hρ hm (congrArg Subtype.val h)

/-- the block 2-factor as a permutation -/
noncomputable def sgb : Equiv.Perm (Cd m) :=
  Equiv.ofBijective (sg1 hρ hm) ⟨sg1_inj hρ hm, Finite.surjective_of_injective (sg1_inj hρ hm)⟩

theorem sgb_apply (v : Cd m) : (sgb hρ hm v).1 = sgF ρ v := rfl

theorem sgb_adj (v : Cd m) : (cg m).Adj v (sgb hρ hm v) := by
  rw [cg_adj, sgb_apply]
  unfold sgF
  by_cases h0 : (As v.1).card = 0
  · simp only [if_pos h0]
    refine ⟨fun h => ?_, fun i => ?_⟩
    · have := congrArg (fun w : Cd m => w.1 (zp v)) h
      simp only [sgb_apply, sgF, if_pos h0, zp_val v h0] at this
      have hb := rotF_isB hm v h0 (nx_ne hm (zp v)).symm
      rw [← this] at hb; simp [Val.isB] at hb
    · unfold rotF
      split_ifs with h1 h2
      · rw [h1, zp_val v h0]; exact Val.compat_z_left _
      · exact Val.compat_z_right _
      · exact Val.compat_neg (isB_lev0 v h0 h1)
  · simp only [if_neg h0]
    have ha : 1 ≤ (As v.1).card := by omega
    obtain ⟨hsub, -, hdisj⟩ := newA_spec hρ v ha
    refine ⟨fun h => ?_, fun i => ?_⟩
    · obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (As v.1).card)
      have := congrArg (fun w : Cd m => w.1 x) h
      simp only [sgb_apply, sgF, if_neg h0] at this
      have hxB : ¬ (v.1 x).isB := by rw [mem_As.1 hx]; simp [Val.isB]
      have hxn : x ∉ newA ρ v.1 := Finset.disjoint_left.1 hdisj hx
      simp only [blkF, if_neg hxB, if_neg hxn, mem_As.1 hx] at this
      cases this
    · unfold blkF
      split_ifs with h1 h2
      · exact Val.compat_neg h1
      · have : i ∉ As v.1 := fun hi => Finset.disjoint_left.1 hdisj hi h2
        rw [mem_As] at this
        cases hv : v.1 i <;> simp_all [Val.isB, Val.compat_z_left]
      · exact Val.compat_z_right _

end sig

end H3


-- ===== H3Rules.lean =====

/-! The local rules: `τ₁` on `K(3,1)`, the pair `π±` on the Petersen graph `K(5,2)`, and a
Hamiltonian cycle for `a ≥ 3`. -/

namespace H3

open Finset

def liftF {n : ℕ} (g : Finset (Fin n) → Finset (Fin n)) (S : Finset ℕ) : Finset ℕ := toN (g (ofN n S))

theorem liftF_toN {n : ℕ} (g : Finset (Fin n) → Finset (Fin n)) (s : Finset (Fin n)) :
    liftF g (toN s) = toN (g s) := by rw [liftF, ofN_toN]

theorem ruleOK_liftF {a : ℕ} (g : Bool → Finset (Fin (2 * a + 1)) → Finset (Fin (2 * a + 1)))
    (h1 : ∀ b s, s.card = a → (g b s).card = a ∧ Disjoint s (g b s))
    (h2 : ∀ b s t, s.card = a → t.card = a → g b s = g b t → s = t) :
    RuleOK (fun b => liftF (g b)) a := by
  have hrep : ∀ S ∈ V a, ∃ s : Finset (Fin (2 * a + 1)), s.card = a ∧ toN s = S := by
    intro S hS; rw [mem_V] at hS
    exact ⟨ofN _ S, by rw [card_ofN hS.1, hS.2], toN_ofN hS.1⟩
  intro b
  refine ⟨fun S hS => ?_, fun S hS T hT h => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := hrep S hS
    simp only [liftF_toN]
    refine ⟨mem_V.2 ⟨toN_subset _, by rw [card_toN, (h1 b s hs).1]⟩, disjoint_toN.2 (h1 b s hs).2⟩
  · obtain ⟨s, hs, rfl⟩ := hrep S hS
    obtain ⟨t, ht, rfl⟩ := hrep T hT
    simp only [liftF_toN] at h
    rw [h2 b s t hs ht (toN_inj h)]

/-- `τ₁ : {0} → {2} → {1} → {0}` -/
def tau1 (s : Finset (Fin 3)) : Finset (Fin 3) :=
  if s = {0} then {2} else if s = {2} then {1} else if s = {1} then {0} else s

def piP (s : Finset (Fin 5)) : Finset (Fin 5) :=
  if s = {0, 1} then {3, 4} else if s = {0, 2} then {1, 3} else if s = {0, 3} then {2, 4} else
  if s = {0, 4} then {1, 2} else if s = {1, 2} then {0, 4} else if s = {1, 3} then {0, 2} else
  if s = {1, 4} then {2, 3} else if s = {2, 3} then {1, 4} else if s = {2, 4} then {0, 3} else
  if s = {3, 4} then {0, 1} else s

def piM (s : Finset (Fin 5)) : Finset (Fin 5) :=
  if s = {0, 1} then {2, 4} else if s = {0, 2} then {1, 4} else if s = {0, 3} then {1, 2} else
  if s = {0, 4} then {2, 3} else if s = {1, 2} then {3, 4} else if s = {1, 3} then {0, 4} else
  if s = {1, 4} then {0, 3} else if s = {2, 3} then {0, 1} else if s = {2, 4} then {1, 3} else
  if s = {3, 4} then {0, 2} else s

def pi2 (b : Bool) : Finset (Fin 5) → Finset (Fin 5) := if b then piP else piM

theorem tau1_ok1 : ∀ s : Finset (Fin 3), s.card = 1 → (tau1 s).card = 1 ∧ Disjoint s (tau1 s) := by
  decide

theorem tau1_ok2 : ∀ s t : Finset (Fin 3), s.card = 1 → t.card = 1 → tau1 s = tau1 t → s = t := by
  decide

set_option maxRecDepth 20000 in
theorem pi2_ok1 : ∀ b, ∀ s : Finset (Fin 5), s.card = 2 → (pi2 b s).card = 2 ∧ Disjoint s (pi2 b s) := by
  decide

set_option maxRecDepth 20000 in
theorem pi2_ok2 : ∀ b, ∀ s t : Finset (Fin 5), s.card = 2 → t.card = 2 → pi2 b s = pi2 b t → s = t := by
  decide

theorem ruleOK_one : RuleOK (fun _ => liftF tau1) 1 :=
  ruleOK_liftF (a := 1) (fun _ => tau1) (fun _ => tau1_ok1) (fun _ => tau1_ok2)

theorem ruleOK_two : RuleOK (fun b => liftF (pi2 b)) 2 :=
  ruleOK_liftF (a := 2) pi2 pi2_ok1 pi2_ok2

theorem ruleOK_cyc {a : ℕ} (R : CycRule a) : RuleOK (fun _ => R.ρ) a :=
  fun _ => ⟨fun S hS => ⟨R.maps S hS, R.disj S hS⟩, R.inj⟩

end H3


-- ===== H3Swap.lean =====

/-! Crossed pairs given by swapping two coordinates (the links between neighbouring blocks). -/

namespace H3

open Finset Equiv

variable {m : ℕ}

section cross
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ}
  (hρ : ∀ a, 1 ≤ a → 2 * a + 1 ≤ m → RuleOK (ρ a) a) (hm : 2 ≤ m)
include hρ hm

/-- generic crossing: `w = v ∘ (x y)` with `v x = z`, `v y ∈ B`, same new `A` avoiding `x, y` -/
theorem cross_swap (v w : Cd m) (x y : Fin m) (hw : ∀ i, w.1 i = v.1 (Equiv.swap x y i))
    (hx : v.1 x = .z) (hy : (v.1 y).isB) (hlw : (As w.1).card ≠ 0)
    (hnA : newA ρ w.1 = newA ρ v.1) (hxA : x ∉ newA ρ v.1) (hyA : y ∉ newA ρ v.1)
    (hdisj : Disjoint (As v.1) (newA ρ v.1)) :
    (cg m).Adj v (sgb hρ hm w) := by
  have hxy : x ≠ y := by rintro rfl; rw [hx] at hy; simp [Val.isB] at hy
  rw [cg_adj, sgb_apply]
  unfold sgF
  rw [if_neg hlw]
  refine ⟨fun h => ?_, fun i => ?_⟩
  · have := congrArg (fun u : Cd m => u.1 x) h
    simp only [sgb_apply, sgF, if_neg hlw, blkF] at this
    rw [hw x, Equiv.swap_apply_left] at this
    rw [hx, if_pos hy] at this
    rcases hy with h1 | h1 <;> rw [h1] at this <;> cases this
  · unfold blkF
    rw [hnA, hw i]
    by_cases hix : i = x
    · subst hix; rw [hx]; exact Val.compat_z_left _
    by_cases hiy : i = y
    · subst hiy
      rw [Equiv.swap_apply_right, hx, if_neg (by simp [Val.isB]), if_neg hyA]
      exact Val.compat_z_right _
    rw [Equiv.swap_apply_of_ne_of_ne hix hiy]
    split_ifs with h1 h2
    · exact Val.compat_neg h1
    · have : i ∉ As v.1 := fun hi => Finset.disjoint_left.1 hdisj hi h2
      rw [mem_As] at this
      cases hv : v.1 i <;> simp_all [Val.isB, Val.compat_z_left]
    · exact Val.compat_z_right _

end cross

theorem swap_lt_iff' {u u' x y : Fin m} (hu' : u'.1 = u.1 + 1) (hy : y ≠ u) (hx : x ≠ u) :
    Equiv.swap u u' y < Equiv.swap u u' x ↔ y < x := by
  have hy' : y.1 ≠ u.1 := fun h => hy (Fin.ext h)
  have hx' : x.1 ≠ u.1 := fun h => hx (Fin.ext h)
  by_cases hyu : y = u' <;> by_cases hxu : x = u'
  · subst hyu; subst hxu; simp
  · subst hyu
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx hxu, Fin.lt_def, Fin.lt_def]
    have : x.1 ≠ y.1 := fun h => hxu (Fin.ext h)
    omega
  · subst hxu
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy hyu, Fin.lt_def, Fin.lt_def]
    have : y.1 ≠ x.1 := fun h => hyu (Fin.ext h)
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne hy hyu, Equiv.swap_apply_of_ne_of_ne hx hxu]

/-- the coordinate swap of a code -/
def swC (v : Cd m) (x y : Fin m) : Cd m :=
  ⟨fun i => v.1 (Equiv.swap x y i), by
    have := v.2
    rwa [← Equiv.sum_comp (Equiv.swap x y) (fun i => (v.1 i).wt)] at this⟩

theorem swC_apply (v : Cd m) (x y i : Fin m) : (swC v x y).1 i = v.1 (Equiv.swap x y i) := rfl

theorem swC_swC (v : Cd m) (x y : Fin m) : swC (swC v x y) x y = v := by
  apply Subtype.ext; funext i; simp [swC_apply]

theorem filter_swap (v : Fin m → Val) (x y : Fin m) (P : Val → Prop) [DecidablePred P] :
    (univ.filter fun i => P (v (Equiv.swap x y i))) = (univ.filter fun i => P (v i)).image (Equiv.swap x y) := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h; exact ⟨Equiv.swap x y i, h, by simp⟩
  · rintro ⟨j, hj, rfl⟩; simpa using hj

theorem Us_swC (v : Cd m) (x y : Fin m) : Us (swC v x y).1 = (Us v.1).image (Equiv.swap x y) :=
  filter_swap v.1 x y (fun a => ¬ a.isB)
theorem As_swC (v : Cd m) (x y : Fin m) : As (swC v x y).1 = (As v.1).image (Equiv.swap x y) :=
  filter_swap v.1 x y (fun a => a = .t)
theorem Bs_swC (v : Cd m) (x y : Fin m) : Bs (swC v x y).1 = (Bs v.1).image (Equiv.swap x y) :=
  filter_swap v.1 x y (fun a => a.isB)

section adj
variable {v : Cd m} {u u' : Fin m} (hu' : u'.1 = u.1 + 1) (hu : u ∈ Us v.1) (hU : u' ∉ Us v.1)
include hu' hu hU

theorem card_As_swC : (As (swC v u u').1).card = (As v.1).card := by
  rw [As_swC, card_image_of_injective _ (Equiv.injective _)]

theorem pull_swC : pull (Us (swC v u u').1) (As (swC v u u').1) = pull (Us v.1) (As v.1) := by
  rw [Us_swC, As_swC, pull, pull, image_image]
  apply image_congr
  intro x hx
  exact rk_swap hu' hU (fun h => hU (h ▸ As_subset_Us v.1 hx))

theorem hB_ne {x : Fin m} (hx : x ∈ Bs v.1) : x ≠ u := by
  rintro rfl; rw [mem_Bs] at hx; rw [mem_Us] at hu; exact hu hx

theorem fsg_swC : fsg (swC v u u').1 = fsg v.1 := by
  unfold fsg
  rw [Bs_swC]
  by_cases hn : (Bs v.1).Nonempty
  · have hn' : ((Bs v.1).image (Equiv.swap u u')).Nonempty := hn.image _
    rw [dif_pos hn, dif_pos hn']
    have hmin : ((Bs v.1).image (Equiv.swap u u')).min' hn' = Equiv.swap u u' ((Bs v.1).min' hn) := by
      apply le_antisymm
      · exact min'_le _ _ (mem_image_of_mem _ (min'_mem _ _))
      · apply le_min'
        intro y hy
        obtain ⟨y0, hy0, rfl⟩ := mem_image.1 hy
        rw [← not_lt, swap_lt_iff' hu' (hB_ne hu' hu hU hy0) (hB_ne hu' hu hU (min'_mem _ _)), not_lt]
        exact min'_le _ _ hy0
    rw [hmin, swC_apply, Equiv.swap_apply_self]
  · rw [dif_neg hn, dif_neg (by rwa [image_nonempty])]

theorem lsg_swC : lsg (swC v u u').1 = lsg v.1 := by
  unfold lsg
  rw [Bs_swC]
  by_cases hn : (Bs v.1).Nonempty
  · have hn' : ((Bs v.1).image (Equiv.swap u u')).Nonempty := hn.image _
    rw [dif_pos hn, dif_pos hn']
    have hmax : ((Bs v.1).image (Equiv.swap u u')).max' hn' = Equiv.swap u u' ((Bs v.1).max' hn) := by
      apply le_antisymm
      · apply max'_le
        intro y hy
        obtain ⟨y0, hy0, rfl⟩ := mem_image.1 hy
        rw [← not_lt, swap_lt_iff' hu' (hB_ne hu' hu hU (max'_mem _ _)) (hB_ne hu' hu hU hy0), not_lt]
        exact le_max' _ _ hy0
      · exact le_max' _ _ (mem_image_of_mem _ (max'_mem _ _))
    rw [hmax, swC_apply, Equiv.swap_apply_self]
  · rw [dif_neg hn, dif_neg (by rwa [image_nonempty])]

end adj

theorem push_image_swap {U : Finset (Fin m)} {u u' : Fin m} (hu' : u'.1 = u.1 + 1) (hu : u ∈ U)
    (hU : u' ∉ U) {X : Finset ℕ} (hk : rk U u ∉ X) : push (U.image (Equiv.swap u u')) X = push U X := by
  have hne : u ≠ u' := fun h => hU (h ▸ hu)
  ext x
  rw [mem_push, mem_push]
  by_cases hx1 : x = u'
  · subst hx1
    have := rk_swap hu' hU hne
    rw [Equiv.swap_apply_left] at this
    rw [this]; simp only [hk, and_false, hU, false_and]
  by_cases hx2 : x = u
  · subst hx2
    simp only [hk, and_false, iff_false, not_and]
    intro h; obtain ⟨y, hy, hy'⟩ := mem_image.1 h
    have : y = u' := by
      have := congrArg (Equiv.swap x u') hy'; simpa using this
    exact absurd (this ▸ hy) hU
  · rw [rk_swap_of_ne hu' hU hx1 hx2]
    have : x ∈ U.image (Equiv.swap u u') ↔ x ∈ U := by
      rw [mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy1 : y ≠ u' := fun h => hU (h ▸ hy)
        by_cases hy2 : y = u
        · subst hy2; simp at hx1
        · rwa [Equiv.swap_apply_of_ne_of_ne hy2 hy1]
      · intro h; exact ⟨x, h, Equiv.swap_apply_of_ne_of_ne hx2 hx1⟩
    rw [this]

section link
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ}
  (hρ : ∀ a, 1 ≤ a → 2 * a + 1 ≤ m → RuleOK (ρ a) a) (hm : 2 ≤ m)
  {v : Cd m} {u u' : Fin m} (hu' : u'.1 = u.1 + 1) (hu : u ∈ Us v.1) (hU : u' ∉ Us v.1)
  (hl : 1 ≤ (As v.1).card)
  (hk : rk (Us v.1) u ∉ ρ (As v.1).card (fsg v.1) (pull (Us v.1) (As v.1)))
include hu' hu hU hk

theorem newA_swC : newA ρ (swC v u u').1 = newA ρ v.1 := by
  unfold newA
  rw [card_As_swC hu' hu hU, fsg_swC hu' hu hU, pull_swC hu' hu hU, Us_swC]
  exact push_image_swap hu' hu hU hk

theorem u_not_newA : u ∉ newA ρ v.1 := by
  intro h; exact hk (mem_push.1 h).2

include hρ hm hl

theorem link_cross (hkA : rk (Us v.1) u ∉ pull (Us v.1) (As v.1)) :
    (cg m).Adj v (sgb hρ hm (swC v u u')) ∧ (cg m).Adj (swC v u u') (sgb hρ hm v) := by
  have hvu : v.1 u = .z := by
    have h1 := mem_Us.1 hu
    have h2 : u ∉ As v.1 := fun h => hkA (mem_image_of_mem _ h)
    rw [mem_As] at h2
    cases hv : v.1 u <;> simp_all [Val.isB]
  have hvu' : (v.1 u').isB := by by_contra h; exact hU (mem_Us.2 h)
  have hu'A : u' ∉ newA ρ v.1 := fun h => hU (push_subset _ _ h)
  have hlw : (As (swC v u u').1).card ≠ 0 := by rw [card_As_swC hu' hu hU]; omega
  have hnA := newA_swC hu' hu hU hk
  refine ⟨cross_swap hρ hm v _ u u' (fun i => rfl) hvu hvu' hlw hnA (u_not_newA hu' hu hU hk) hu'A
    (newA_spec hρ v hl).2.2, ?_⟩
  refine cross_swap hρ hm _ v u' u (fun i => by rw [swC_apply, Equiv.swap_comm, Equiv.swap_apply_self])
    (by rw [swC_apply, Equiv.swap_apply_right, hvu]) (by rw [swC_apply, Equiv.swap_apply_left]; exact hvu')
    (by omega) hnA.symm (hnA ▸ hu'A) (hnA ▸ u_not_newA hu' hu hU hk)
    (newA_spec hρ (swC v u u') (by omega)).2.2

end link

end H3


-- ===== H3Pairs.lean =====

/-! Positional patterns: attachments between levels, the premod swaps, flips (PLAN.md, FINAL SPEC). -/

namespace H3

open Finset Equiv

variable {m : ℕ}

/-- weight sums agree if two codes differ only at two positions with equal total weight there -/
theorem sum_wt_two (f g : Fin m → Val) (i j : Fin m) (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → g k = f k) (hw : (g i).wt + (g j).wt = (f i).wt + (f j).wt) :
    ∑ k, (g k).wt = ∑ k, (f k).wt := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i),
    ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
    ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
  rw [Finset.sum_congr rfl fun k hk => congrArg Val.wt (h k (mem_erase.1 (mem_erase.1 hk).2).1
    (mem_erase.1 hk).1)]
  omega

/-- modify a code at two positions (given by their values in `ℕ`) -/
def upd2 (v : Fin m → Val) (i j : ℕ) (x y : Val) : Fin m → Val := fun k =>
  if k.1 = i then x else if k.1 = j then y else v k

theorem upd2_mem (v : Cd m) (i j : ℕ) (x y : Val) (hi : i < m) (hj : j < m) (hij : i ≠ j)
    (hw : x.wt + y.wt = (v.1 ⟨i, hi⟩).wt + (v.1 ⟨j, hj⟩).wt) : ∑ k, (upd2 v.1 i j x y k).wt + 1 = m := by
  rw [sum_wt_two v.1 _ ⟨i, hi⟩ ⟨j, hj⟩ (by simp [hij])]
  · exact v.2
  · intro k hk1 hk2
    have h1 : k.1 ≠ i := fun h => hk1 (Fin.ext h)
    have h2 : k.1 ≠ j := fun h => hk2 (Fin.ext h)
    simp [upd2, h1, h2]
  · simp [upd2, hij.symm, hw]

def mkU2 (v : Cd m) (i j : ℕ) (x y : Val) (hi : i < m) (hj : j < m) (hij : i ≠ j)
    (hw : x.wt + y.wt = (v.1 ⟨i, hi⟩).wt + (v.1 ⟨j, hj⟩).wt) : Cd m :=
  ⟨upd2 v.1 i j x y, upd2_mem v i j x y hi hj hij hw⟩

/-- signs as values -/
def sv (b : Bool) : Val := if b then .p else .n

/-- ω-sign of the level-`a` attachment (`(-1)^m` for `a = 2`) and the `q`-sign of its premod -/
def soB (m a : ℕ) : Bool := if a = 2 then m % 2 = 0 else true
def s3B (m a : ℕ) : Bool := if a = 2 then m % 2 = 1 else true

/-- sign restriction of the attachments of level `a ∈ {2,3}` -/
def scond (m a : ℕ) (v : Fin m → Val) : Prop := (a = 2 ∨ a = 3) → 0 < m - (2 * a + 1) → fsg v = true

/-- `x0` of level `a ≥ 2` (a vertex of level `a - 1`):
`D = [0, m-2a-1)` signs, `P = [m-2a-1, m-a-2)` full, `p = m-a-2` plus, `ω = m-a-1` sign `soB`,
`q = m-a` and above empty. -/
structure IsX0 (a : ℕ) (v : Fin m → Val) : Prop where
  ha : 2 ≤ a
  hm : 2 * a + 1 ≤ m
  hD : ∀ i : Fin m, i.1 < m - (2 * a + 1) → (v i).isB
  hP : ∀ i : Fin m, m - (2 * a + 1) ≤ i.1 → i.1 < m - a - 2 → v i = .t
  hp : ∀ i : Fin m, i.1 = m - a - 2 → v i = .p
  hω : ∀ i : Fin m, i.1 = m - a - 1 → v i = sv (soB m a)
  hQ : ∀ i : Fin m, m - a ≤ i.1 → v i = .z
  hs : scond m a v

/-- `y0`: as `x0` but `p` empty and `q` signed -/
structure IsY0 (a : ℕ) (v : Fin m → Val) : Prop where
  ha : 2 ≤ a
  hm : 2 * a + 1 ≤ m
  hD : ∀ i : Fin m, i.1 < m - (2 * a + 1) → (v i).isB
  hP : ∀ i : Fin m, m - (2 * a + 1) ≤ i.1 → i.1 < m - a - 2 → v i = .t
  hp : ∀ i : Fin m, i.1 = m - a - 2 → v i = .z
  hω : ∀ i : Fin m, i.1 = m - a - 1 → v i = sv (soB m a)
  hq : ∀ i : Fin m, i.1 = m - a → v i = sv (s3B m a)
  hQ : ∀ i : Fin m, m - a + 1 ≤ i.1 → v i = .z
  hs : scond m a v

/-- the attachment partner `Yp` of level `a` (root block `T_a`, `A = [m-2a-1, m-a-1)`) -/
structure IsYp (a : ℕ) (v : Fin m → Val) : Prop where
  ha : 2 ≤ a
  hm : 2 * a + 1 ≤ m
  hD : ∀ i : Fin m, i.1 < m - (2 * a + 1) → (v i).isB
  hP : ∀ i : Fin m, m - (2 * a + 1) ≤ i.1 → i.1 < m - a - 1 → v i = .t
  hQ : ∀ i : Fin m, m - a - 1 ≤ i.1 → v i = .z
  hs : scond m a v

/-- level-1 attachment, level-0 side: zero at `m-3`, plus at `m-2, m-1` -/
structure IsX1 (v : Fin m → Val) : Prop where
  hm : 4 ≤ m
  hD : ∀ i : Fin m, i.1 < m - 3 → (v i).isB
  h3 : ∀ i : Fin m, i.1 = m - 3 → v i = .z
  h2 : ∀ i : Fin m, m - 2 ≤ i.1 → v i = .p

/-- level-1 attachment, level-1 side: `A = {m-2}` -/
structure IsY1 (v : Fin m → Val) : Prop where
  hm : 4 ≤ m
  hD : ∀ i : Fin m, i.1 < m - 3 → (v i).isB
  h3 : ∀ i : Fin m, i.1 = m - 3 → v i = .z
  h2 : ∀ i : Fin m, i.1 = m - 2 → v i = .t
  h1 : ∀ i : Fin m, i.1 = m - 1 → v i = .z

/-- level-0 flip source: zero at `0` -/
structure IsF (v : Fin m → Val) : Prop where
  hm : 4 ≤ m
  h0 : ∀ i : Fin m, i.1 = 0 → v i = .z
  hB : ∀ i : Fin m, i.1 ≠ 0 → (v i).isB

end H3


-- ===== H3Att.lean =====

/-! New `A` at the pattern vertices, and the crossing of attachments, premods and flips. -/

namespace H3

open Finset Equiv

variable {m : ℕ}

/-- if `A` lies below every other element of `U`, then `A` has the local coordinates `range |A|` -/
theorem pull_initial {U A : Finset (Fin m)} (hA : A ⊆ U) (hlow : ∀ y ∈ A, ∀ z ∈ U, z ∉ A → y < z) :
    pull U A = range A.card := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hk
    rw [mem_range]
    have : U.filter (· < y) ⊆ A.erase y := by
      intro z hz
      rw [mem_filter] at hz
      rw [mem_erase]
      refine ⟨ne_of_lt hz.2, ?_⟩
      by_contra hzA
      exact absurd (hlow y hy z hz.1 hzA) (not_lt.2 hz.2.le)
    have h2 := card_le_card this
    rw [card_erase_of_mem hy] at h2
    have : 0 < A.card := card_pos.2 ⟨y, hy⟩
    unfold rk; omega
  · rw [card_range, card_pull hA]

/-- the rank of `x` when exactly `A` lies below it -/
theorem rk_eq_of_below {U A : Finset (Fin m)} {x : Fin m} (h : U.filter (· < x) = A) : rk U x = A.card := by
  unfold rk; rw [h]

section rules
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ}
  (hρ : ∀ a, 1 ≤ a → 2 * a + 1 ≤ m → RuleOK (ρ a) a)
include hρ

/-- the new `A` misses exactly the position of the missing rank -/
theorem newA_eq (v : Cd m) (ha : 1 ≤ (As v.1).card) {x : Fin m} (hxU : x ∈ Us v.1) (hxA : x ∉ As v.1)
    (hk : rk (Us v.1) x ∉ ρ (As v.1).card (fsg v.1) (pull (Us v.1) (As v.1))) :
    newA ρ v.1 = (Us v.1 \ As v.1).erase x := by
  obtain ⟨hsub, hcard, hdisj⟩ := newA_spec hρ v ha
  apply eq_of_subset_of_card_le
  · intro y hy
    rw [mem_erase, mem_sdiff]
    refine ⟨?_, hsub hy, fun h => Finset.disjoint_left.1 hdisj h hy⟩
    rintro rfl; exact hk (mem_push.1 hy).2
  · rw [card_erase_of_mem (mem_sdiff.2 ⟨hxU, hxA⟩), card_sdiff, inter_eq_left.2 (As_subset_Us _), card_Us_eq, hcard]
    omega

end rules

theorem card_interval (lo hi : ℕ) (hhi : hi ≤ m) :
    (univ.filter fun i : Fin m => lo ≤ i.1 ∧ i.1 < hi).card = hi - lo := by
  have : (univ.filter fun i : Fin m => lo ≤ i.1 ∧ i.1 < hi).map Fin.valEmbedding = Ico lo hi := by
    ext k
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
  rw [← card_map, this, Nat.card_Ico]

theorem sv_isB (b : Bool) : (sv b).isB := by cases b <;> simp [sv, Val.isB]

theorem not_isB_t : ¬ Val.t.isB := by simp [Val.isB]
theorem not_isB_z : ¬ Val.z.isB := by simp [Val.isB]

namespace IsY0
variable {a : ℕ} {v : Fin m → Val} (h : IsY0 a v)
include h

theorem val (i : Fin m) :
    (i.1 < m - (2 * a + 1) ∧ (v i).isB) ∨ (m - (2 * a + 1) ≤ i.1 ∧ i.1 < m - a - 2 ∧ v i = .t) ∨
    (i.1 = m - a - 2 ∧ v i = .z) ∨ (i.1 = m - a - 1 ∧ v i = sv (soB m a)) ∨
    (i.1 = m - a ∧ v i = sv (s3B m a)) ∨ (m - a + 1 ≤ i.1 ∧ v i = .z) := by
  have := h.ha; have := h.hm; have := i.2
  by_cases h1 : i.1 < m - (2 * a + 1)
  · exact Or.inl ⟨h1, h.hD i h1⟩
  by_cases h2 : i.1 < m - a - 2
  · exact Or.inr (Or.inl ⟨by omega, h2, h.hP i (by omega) h2⟩)
  by_cases h3 : i.1 = m - a - 2
  · exact Or.inr (Or.inr (Or.inl ⟨h3, h.hp i h3⟩))
  by_cases h4 : i.1 = m - a - 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h.hω i h4⟩)))
  by_cases h5 : i.1 = m - a
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, h.hq i h5⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h.hQ i (by omega)⟩))))

theorem mem_As (i : Fin m) : i ∈ As v ↔ m - (2 * a + 1) ≤ i.1 ∧ i.1 < m - a - 2 := by
  rw [H3.mem_As]
  have := h.ha; have := h.hm
  rcases h.val i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · intro h3; rw [h3] at h2; exact absurd h2 not_isB_t
    · intro; omega
  · rw [h3]; simp only [true_iff]; omega
  · rw [h2]; simp only [reduceCtorEq, false_iff]; omega
  · constructor
    · intro h3; have := sv_isB (soB m a); rw [← h2, h3] at this; exact absurd this not_isB_t
    · intro; omega
  · constructor
    · intro h3; have := sv_isB (s3B m a); rw [← h2, h3] at this; exact absurd this not_isB_t
    · intro; omega
  · rw [h2]; simp only [reduceCtorEq, false_iff]; omega

theorem mem_Us (i : Fin m) : i ∈ Us v ↔
    (m - (2 * a + 1) ≤ i.1 ∧ i.1 ≤ m - a - 2) ∨ m - a + 1 ≤ i.1 := by
  rw [H3.mem_Us]
  have := h.ha; have := h.hm
  rcases h.val i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h2, not_true_eq_false, false_iff]; omega
  · rw [h3]; simp only [not_isB_t, not_false_eq_true, true_iff]; omega
  · rw [h2]; simp only [not_isB_z, not_false_eq_true, true_iff]; omega
  · simp only [h2, sv_isB, not_true_eq_false, false_iff]; omega
  · simp only [h2, sv_isB, not_true_eq_false, false_iff]; omega
  · rw [h2]; simp only [not_isB_z, not_false_eq_true, true_iff]; omega

theorem card_As : (As v).card = a - 1 := by
  have := h.ha; have := h.hm
  have : As v = univ.filter fun i : Fin m => m - (2 * a + 1) ≤ i.1 ∧ i.1 < m - a - 2 := by
    ext i; rw [h.mem_As]; simp
  rw [this, card_interval _ _ (by omega)]; omega

theorem As_sub : As v ⊆ Us v := As_subset_Us v

theorem pull_eq : pull (Us v) (As v) = range (a - 1) := by
  rw [← h.card_As]
  apply pull_initial (As_subset_Us v)
  intro y hy z hz hzA
  rw [h.mem_As] at hy; rw [h.mem_Us] at hz; rw [h.mem_As] at hzA
  rw [Fin.lt_def]; omega

theorem rk_p (p : Fin m) (hp : p.1 = m - a - 2) : rk (Us v) p = a - 1 := by
  rw [← h.card_As]
  apply rk_eq_of_below
  ext i; rw [mem_filter, h.mem_Us, h.mem_As, Fin.lt_def, hp]; omega

theorem fsg_three (h3 : a = 3) : fsg v = true := by
  by_cases hD : 0 < m - (2 * a + 1)
  · exact h.hs (Or.inr h3) hD
  · have := h.hm
    have hB : ∀ i : Fin m, i ∈ Bs v ↔ i.1 = m - a - 1 ∨ i.1 = m - a := by
      intro i; rw [mem_Bs]
      rcases h.val i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · rw [h3]; simp only [not_isB_t, false_iff]; omega
      · rw [h2]; simp only [not_isB_z, false_iff]; omega
      · simp only [h2, sv_isB, true_iff]; omega
      · simp only [h2, sv_isB, true_iff]; omega
      · rw [h2]; simp only [not_isB_z, false_iff]; omega
    have hn : (Bs v).Nonempty := ⟨⟨m - a - 1, by omega⟩, (hB _).2 (Or.inl rfl)⟩
    unfold fsg; rw [dif_pos hn]
    have hmin : (Bs v).min' hn = ⟨m - a - 1, by omega⟩ := by
      apply le_antisymm
      · exact min'_le _ _ ((hB _).2 (Or.inl rfl))
      · apply le_min'; intro y hy; rw [hB] at hy; rw [Fin.le_def]; simp only; omega
    rw [hmin, h.hω _ rfl, h3]; simp [sv, soB]

end IsY0

/-- facts on the rule family used by the pattern vertices -/
structure RuleFacts (m : ℕ) (ρ : ℕ → Bool → Finset ℕ → Finset ℕ) : Prop where
  ok : ∀ a, 1 ≤ a → 2 * a + 1 ≤ m → RuleOK (ρ a) a
  gam : ∀ a b, 1 ≤ a → 2 * a + 1 ≤ m → (a = 2 → b = true) →
    ρ a b (range a) = (range (2 * a + 1)).filter (a < ·)
  one : ∀ b, ρ 1 b {1} = {0}

theorem RuleFacts.miss {ρ : ℕ → Bool → Finset ℕ → Finset ℕ} (hR : RuleFacts m ρ) {a : ℕ} {s : Bool}
    (ha : 1 ≤ a) (hm : 2 * a + 1 ≤ m) (hs : a = 2 → s = true) : a ∉ ρ a s (range a) := by
  rw [hR.gam a s ha hm hs]; simp

namespace IsY0
variable {a : ℕ} {v : Cd m} (h : IsY0 a v.1) {ρ : ℕ → Bool → Finset ℕ → Finset ℕ} (hR : RuleFacts m ρ)
include h hR

theorem mem_newA (i : Fin m) : i ∈ newA ρ v.1 ↔ m - a + 1 ≤ i.1 := by
  have := h.ha; have := h.hm
  have ha1 : 1 ≤ (As v.1).card := by rw [h.card_As]; omega
  have hpU : (⟨m - a - 2, by omega⟩ : Fin m) ∈ Us v.1 := by rw [h.mem_Us]; left; simp; omega
  have hpA : (⟨m - a - 2, by omega⟩ : Fin m) ∉ As v.1 := by rw [h.mem_As]; simp
  have hk : rk (Us v.1) ⟨m - a - 2, by omega⟩ ∉ ρ (As v.1).card (fsg v.1) (pull (Us v.1) (As v.1)) := by
    rw [h.rk_p _ rfl, h.pull_eq, h.card_As]
    exact hR.miss (by omega) (by omega) fun h2 => h.fsg_three (by omega)
  rw [newA_eq hR.ok v ha1 hpU hpA hk, mem_erase, mem_sdiff, h.mem_Us, h.mem_As, ne_eq, Fin.ext_iff]
  simp only; omega

end IsY0

namespace IsX0
variable {a : ℕ} {v : Fin m → Val} (h : IsX0 a v)
include h

theorem val (i : Fin m) :
    (i.1 < m - (2 * a + 1) ∧ (v i).isB) ∨ (m - (2 * a + 1) ≤ i.1 ∧ i.1 < m - a - 2 ∧ v i = .t) ∨
    (i.1 = m - a - 2 ∧ v i = .p) ∨ (i.1 = m - a - 1 ∧ v i = sv (soB m a)) ∨
    (m - a ≤ i.1 ∧ v i = .z) := by
  have := h.ha; have := h.hm; have := i.2
  by_cases h1 : i.1 < m - (2 * a + 1)
  · exact Or.inl ⟨h1, h.hD i h1⟩
  by_cases h2 : i.1 < m - a - 2
  · exact Or.inr (Or.inl ⟨by omega, h2, h.hP i (by omega) h2⟩)
  by_cases h3 : i.1 = m - a - 2
  · exact Or.inr (Or.inr (Or.inl ⟨h3, h.hp i h3⟩))
  by_cases h4 : i.1 = m - a - 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h.hω i h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h.hQ i (by omega)⟩)))

theorem mem_As (i : Fin m) : i ∈ As v ↔ m - (2 * a + 1) ≤ i.1 ∧ i.1 < m - a - 2 := by
  rw [H3.mem_As]
  have := h.ha; have := h.hm
  rcases h.val i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · intro h3; rw [h3] at h2; exact absurd h2 not_isB_t
    · intro; omega
  · rw [h3]; simp only [true_iff]; omega
  · rw [h2]; simp only [reduceCtorEq, false_iff]; omega
  · constructor
    · intro h3; have := sv_isB (soB m a); rw [← h2, h3] at this; exact absurd this not_isB_t
    · intro; omega
  · rw [h2]; simp only [reduceCtorEq, false_iff]; omega

theorem mem_Us (i : Fin m) : i ∈ Us v ↔
    (m - (2 * a + 1) ≤ i.1 ∧ i.1 < m - a - 2) ∨ m - a ≤ i.1 := by
  rw [H3.mem_Us]
  have := h.ha; have := h.hm
  rcases h.val i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h2, not_true_eq_false, false_iff]; omega
  · rw [h3]; simp only [not_isB_t, not_false_eq_true, true_iff]; omega
  · rw [h2]; simp only [Val.isB, true_or, not_true_eq_false, false_iff]; omega
  · simp only [h2, sv_isB, not_true_eq_false, false_iff]; omega
  · rw [h2]; simp only [not_isB_z, not_false_eq_true, true_iff]; omega

theorem card_As : (As v).card = a - 1 := by
  have := h.ha; have := h.hm
  have : As v = univ.filter fun i : Fin m => m - (2 * a + 1) ≤ i.1 ∧ i.1 < m - a - 2 := by
    ext i; rw [h.mem_As]; simp
  rw [this, card_interval _ _ (by omega)]; omega

theorem pull_eq : pull (Us v) (As v) = range (a - 1) := by
  rw [← h.card_As]
  apply pull_initial (As_subset_Us v)
  intro y hy z hz hzA
  rw [h.mem_As] at hy; rw [h.mem_Us] at hz; rw [h.mem_As] at hzA
  rw [Fin.lt_def]; omega

theorem rk_q (q : Fin m) (hq : q.1 = m - a) : rk (Us v) q = a - 1 := by
  rw [← h.card_As]
  apply rk_eq_of_below
  ext i; rw [mem_filter, h.mem_Us, h.mem_As, Fin.lt_def, hq]; omega

theorem fsg_three (h3 : a = 3) : fsg v = true := by
  by_cases hD : 0 < m - (2 * a + 1)
  · exact h.hs (Or.inr h3) hD
  · have := h.hm
    have hB : ∀ i : Fin m, i ∈ Bs v ↔ i.1 = m - a - 2 ∨ i.1 = m - a - 1 := by
      intro i; rw [mem_Bs]
      rcases h.val i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · rw [h3]; simp only [not_isB_t, false_iff]; omega
      · rw [h2]; simp only [Val.isB, true_or, true_iff]; omega
      · simp only [h2, sv_isB, true_iff]; omega
      · rw [h2]; simp only [not_isB_z, false_iff]; omega
    have hn : (Bs v).Nonempty := ⟨⟨m - a - 2, by omega⟩, (hB _).2 (Or.inl rfl)⟩
    unfold fsg; rw [dif_pos hn]
    have hmin : (Bs v).min' hn = ⟨m - a - 2, by omega⟩ := by
      apply le_antisymm
      · exact min'_le _ _ ((hB _).2 (Or.inl rfl))
      · apply le_min'; intro y hy; rw [hB] at hy; rw [Fin.le_def]; simp only; omega
    rw [hmin, h.hp _ rfl]; simp

end IsX0

namespace IsX0
variable {a : ℕ} {v : Cd m} (h : IsX0 a v.1) {ρ : ℕ → Bool → Finset ℕ → Finset ℕ} (hR : RuleFacts m ρ)
include h hR

theorem mem_newA (i : Fin m) : i ∈ newA ρ v.1 ↔ m - a + 1 ≤ i.1 := by
  have := h.ha; have := h.hm
  have ha1 : 1 ≤ (As v.1).card := by rw [h.card_As]; omega
  have hqU : (⟨m - a, by omega⟩ : Fin m) ∈ Us v.1 := by rw [h.mem_Us]; right; simp
  have hqA : (⟨m - a, by omega⟩ : Fin m) ∉ As v.1 := by rw [h.mem_As]; simp
  have hk : rk (Us v.1) ⟨m - a, by omega⟩ ∉ ρ (As v.1).card (fsg v.1) (pull (Us v.1) (As v.1)) := by
    rw [h.rk_q _ rfl, h.pull_eq, h.card_As]
    exact hR.miss (by omega) (by omega) fun h2 => h.fsg_three (by omega)
  rw [newA_eq hR.ok v ha1 hqU hqA hk, mem_erase, mem_sdiff, h.mem_Us, h.mem_As, ne_eq, Fin.ext_iff]
  simp only; omega

end IsX0

namespace IsYp
variable {a : ℕ} {v : Fin m → Val} (h : IsYp a v)
include h

theorem val (i : Fin m) :
    (i.1 < m - (2 * a + 1) ∧ (v i).isB) ∨ (m - (2 * a + 1) ≤ i.1 ∧ i.1 < m - a - 1 ∧ v i = .t) ∨
    (m - a - 1 ≤ i.1 ∧ v i = .z) := by
  have := h.ha; have := h.hm; have := i.2
  by_cases h1 : i.1 < m - (2 * a + 1)
  · exact Or.inl ⟨h1, h.hD i h1⟩
  by_cases h2 : i.1 < m - a - 1
  · exact Or.inr (Or.inl ⟨by omega, h2, h.hP i (by omega) h2⟩)
  · exact Or.inr (Or.inr ⟨by omega, h.hQ i (by omega)⟩)

theorem mem_As (i : Fin m) : i ∈ As v ↔ m - (2 * a + 1) ≤ i.1 ∧ i.1 < m - a - 1 := by
  rw [H3.mem_As]
  have := h.ha; have := h.hm
  rcases h.val i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · constructor
    · intro h3; rw [h3] at h2; exact absurd h2 not_isB_t
    · intro; omega
  · rw [h3]; simp only [true_iff]; omega
  · rw [h2]; simp only [reduceCtorEq, false_iff]; omega

theorem mem_Us (i : Fin m) : i ∈ Us v ↔ m - (2 * a + 1) ≤ i.1 := by
  rw [H3.mem_Us]
  have := h.ha; have := h.hm
  rcases h.val i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · simp only [h2, not_true_eq_false, false_iff]; omega
  · rw [h3]; simp only [not_isB_t, not_false_eq_true, true_iff]; omega
  · rw [h2]; simp only [not_isB_z, not_false_eq_true, true_iff]; omega

theorem card_As : (As v).card = a := by
  have := h.ha; have := h.hm
  have : As v = univ.filter fun i : Fin m => m - (2 * a + 1) ≤ i.1 ∧ i.1 < m - a - 1 := by
    ext i; rw [h.mem_As]; simp
  rw [this, card_interval _ _ (by omega)]; omega

theorem pull_eq : pull (Us v) (As v) = range a := by
  rw [← h.card_As]
  apply pull_initial (As_subset_Us v)
  intro y hy z hz hzA
  rw [h.mem_As] at hy; rw [h.mem_Us] at hz; rw [h.mem_As] at hzA
  rw [Fin.lt_def]; omega

theorem rk_ω (w : Fin m) (hw : w.1 = m - a - 1) : rk (Us v) w = a := by
  rw [← h.card_As]
  apply rk_eq_of_below
  ext i; rw [mem_filter, h.mem_Us, h.mem_As, Fin.lt_def, hw]; all_goals omega

theorem fsg_two (h2 : a = 2) : fsg v = true := by
  by_cases hD : 0 < m - (2 * a + 1)
  · exact h.hs (Or.inl h2) hD
  · have hB : Bs v = ∅ := by
      ext i; rw [mem_Bs]; simp only [Finset.notMem_empty, iff_false]
      rcases h.val i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · omega
      · rw [h3]; exact not_isB_t
      · rw [h2]; exact not_isB_z
    unfold fsg; rw [dif_neg (by rw [hB]; simp)]

end IsYp

namespace IsYp
variable {a : ℕ} {v : Cd m} (h : IsYp a v.1) {ρ : ℕ → Bool → Finset ℕ → Finset ℕ} (hR : RuleFacts m ρ)
include h hR

theorem mem_newA (i : Fin m) : i ∈ newA ρ v.1 ↔ m - a ≤ i.1 := by
  have := h.ha; have := h.hm
  have ha1 : 1 ≤ (As v.1).card := by rw [h.card_As]; omega
  have hwU : (⟨m - a - 1, by omega⟩ : Fin m) ∈ Us v.1 := by rw [h.mem_Us]; simp; omega
  have hwA : (⟨m - a - 1, by omega⟩ : Fin m) ∉ As v.1 := by rw [h.mem_As]; simp
  have hk : rk (Us v.1) ⟨m - a - 1, by omega⟩ ∉ ρ (As v.1).card (fsg v.1) (pull (Us v.1) (As v.1)) := by
    rw [h.rk_ω _ rfl, h.pull_eq, h.card_As]
    exact hR.miss (by omega) (by omega) fun h2 => h.fsg_two h2
  rw [newA_eq hR.ok v ha1 hwU hwA hk, mem_erase, mem_sdiff, h.mem_Us, h.mem_As, ne_eq, Fin.ext_iff]
  simp only; omega

end IsYp

namespace IsY1
variable {v : Fin m → Val} (h : IsY1 v)
include h

theorem val (i : Fin m) : (i.1 < m - 3 ∧ (v i).isB) ∨ (i.1 = m - 3 ∧ v i = .z) ∨
    (i.1 = m - 2 ∧ v i = .t) ∨ (i.1 = m - 1 ∧ v i = .z) := by
  have := h.hm; have := i.2
  by_cases h1 : i.1 < m - 3
  · exact Or.inl ⟨h1, h.hD i h1⟩
  by_cases h2 : i.1 = m - 3
  · exact Or.inr (Or.inl ⟨h2, h.h3 i h2⟩)
  by_cases h3 : i.1 = m - 2
  · exact Or.inr (Or.inr (Or.inl ⟨h3, h.h2 i h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, h.h1 i (by omega)⟩))

theorem mem_As (i : Fin m) : i ∈ As v ↔ i.1 = m - 2 := by
  rw [H3.mem_As]
  have := h.hm
  rcases h.val i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · intro h3; rw [h3] at h2; exact absurd h2 not_isB_t
    · intro; omega
  · rw [h2]; simp only [reduceCtorEq, false_iff]; omega
  · rw [h2]; simp only [true_iff]; omega
  · rw [h2]; simp only [reduceCtorEq, false_iff]; omega

theorem mem_Us (i : Fin m) : i ∈ Us v ↔ m - 3 ≤ i.1 := by
  rw [H3.mem_Us]
  have := h.hm
  rcases h.val i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h2, not_true_eq_false, false_iff]; omega
  all_goals (rw [h2]; simp only [not_isB_t, not_isB_z, not_false_eq_true, true_iff]; omega)

theorem card_As : (As v).card = 1 := by
  have := h.hm
  rw [card_eq_one]
  refine ⟨⟨m - 2, by omega⟩, ?_⟩
  ext i; rw [h.mem_As, mem_singleton, Fin.ext_iff]

theorem pull_eq : pull (Us v) (As v) = {1} := by
  have := h.hm
  have hA : As v = {⟨m - 2, by omega⟩} := by ext i; rw [h.mem_As, mem_singleton, Fin.ext_iff]
  rw [hA, pull, image_singleton]
  congr 1
  have : (Us v).filter (· < ⟨m - 2, by omega⟩) = {⟨m - 3, by omega⟩} := by
    ext i; rw [mem_filter, h.mem_Us, mem_singleton, Fin.lt_def, Fin.ext_iff]; simp only; omega
  rw [rk_eq_of_below this, card_singleton]

theorem rk_last (w : Fin m) (hw : w.1 = m - 1) : rk (Us v) w = 2 := by
  have := h.hm
  have : (Us v).filter (· < w) = {⟨m - 3, by omega⟩, ⟨m - 2, by omega⟩} := by
    ext i; rw [mem_filter, h.mem_Us, mem_insert, mem_singleton, Fin.lt_def, Fin.ext_iff, Fin.ext_iff, hw]
    simp only; omega
  rw [rk_eq_of_below this, card_pair (by simp [Fin.ext_iff]; omega)]

end IsY1

namespace IsY1
variable {v : Cd m} (h : IsY1 v.1) {ρ : ℕ → Bool → Finset ℕ → Finset ℕ} (hR : RuleFacts m ρ)
include h hR

theorem mem_newA (i : Fin m) : i ∈ newA ρ v.1 ↔ i.1 = m - 3 := by
  have := h.hm
  have ha1 : 1 ≤ (As v.1).card := by rw [h.card_As]
  have hwU : (⟨m - 1, by omega⟩ : Fin m) ∈ Us v.1 := by rw [h.mem_Us]; simp; omega
  have hwA : (⟨m - 1, by omega⟩ : Fin m) ∉ As v.1 := by rw [h.mem_As]; simp; omega
  have hk : rk (Us v.1) ⟨m - 1, by omega⟩ ∉ ρ (As v.1).card (fsg v.1) (pull (Us v.1) (As v.1)) := by
    rw [h.rk_last _ rfl, h.pull_eq, h.card_As, hR.one]; simp
  rw [newA_eq hR.ok v ha1 hwU hwA hk, mem_erase, mem_sdiff, h.mem_Us, h.mem_As, ne_eq, Fin.ext_iff]
  simp only; omega

end IsY1

end H3


-- ===== H3Cross.lean =====

/-! Crossing of the premod swaps, the attachments and the flips. -/

namespace H3

open Finset Equiv

variable {m : ℕ}

theorem Val.compat_t_z : Val.compat .t .z := Val.compat_z_right _
theorem Val.compat_neg' {x : Val} (h : x.isB) : Val.compat x.neg x := by
  have := Val.compat_neg (Val.isB_neg.2 h); rwa [Val.neg_neg] at this
theorem neg_ne_z {x : Val} (h : x.isB) : x.neg ≠ .z := by rcases h with rfl | rfl <;> simp [Val.neg]

/-- level-0 facts for the pattern `X1` -/
theorem IsX1.As_eq {v : Fin m → Val} (h : IsX1 v) : As v = ∅ := by
  ext i; rw [mem_As]; simp only [Finset.notMem_empty, iff_false]
  have := h.hm; have := i.2
  by_cases h1 : i.1 < m - 3
  · intro h2; have := h.hD i h1; rw [h2] at this; exact not_isB_t this
  by_cases h2 : i.1 = m - 3
  · rw [h.h3 i h2]; simp
  · rw [h.h2 i (by omega)]; simp

theorem zp_eq {v : Cd m} (h0 : (As v.1).card = 0) {j : Fin m} (hj : v.1 j = .z) : zp v = j := by
  have : j ∈ Us v.1 := by rw [mem_Us, hj]; exact not_isB_z
  rw [Us_lev0 v h0, mem_singleton] at this; exact this.symm

theorem IsF.As_eq {v : Fin m → Val} (h : IsF v) : As v = ∅ := by
  ext i; rw [mem_As]; simp only [Finset.notMem_empty, iff_false]
  by_cases h1 : i.1 = 0
  · rw [h.h0 i h1]; simp
  · intro h2; have := h.hB i h1; rw [h2] at this; exact not_isB_t this

section
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ} (hR : RuleFacts m ρ) (hm : 2 ≤ m)
include hR hm

theorem sgb_blk (v : Cd m) (hl : (As v.1).card ≠ 0) (i : Fin m) :
    (sgb hR.ok hm v).1 i = if (v.1 i).isB then (v.1 i).neg else if i ∈ newA ρ v.1 then .t else .z := by
  rw [sgb_apply]; unfold sgF; rw [if_neg hl]; rfl

theorem cross_premod {a : ℕ} (x y : Cd m) (hx : IsX0 a x.1) (hy : IsY0 a y.1)
    (hD : ∀ i : Fin m, i.1 < m - (2 * a + 1) → x.1 i = y.1 i) :
    (cg m).Adj x (sgb hR.ok hm y) ∧ (cg m).Adj y (sgb hR.ok hm x) := by
  have := hx.ha; have := hx.hm
  have hlx : (As x.1).card ≠ 0 := by rw [hx.card_As]; omega
  have hly : (As y.1).card ≠ 0 := by rw [hy.card_As]; omega
  constructor
  · rw [cg_adj]
    refine ⟨fun h => ?_, fun i => ?_⟩
    · have h1 := congrArg (fun w : Cd m => w.1 ⟨m - a - 2, by omega⟩) h
      rw [sgb_blk hR hm y hly, hx.hp _ rfl, hy.hp _ rfl, if_neg not_isB_z,
        if_neg (by rw [hy.mem_newA hR]; simp only; omega)] at h1
      cases h1
    · rw [sgb_blk hR hm y hly]
      rcases hx.val i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hD i h1, if_pos h2]; exact Val.compat_neg h2
      · rw [h3, hy.hP i h1 h2, if_neg not_isB_t, if_neg (by rw [hy.mem_newA hR]; omega)]
        exact Val.compat_t_z
      · rw [h2, hy.hp i h1, if_neg not_isB_z, if_neg (by rw [hy.mem_newA hR]; omega)]
        exact Val.compat_z_right _
      · rw [h2, hy.hω i h1, if_pos (sv_isB _)]; exact Val.compat_neg (sv_isB _)
      · rw [h2]; exact Val.compat_z_left _
  · rw [cg_adj]
    refine ⟨fun h => ?_, fun i => ?_⟩
    · have h1 := congrArg (fun w : Cd m => w.1 ⟨m - a, by omega⟩) h
      rw [sgb_blk hR hm x hlx, hy.hq _ rfl, hx.hQ _ (le_refl _), if_neg not_isB_z,
        if_neg (by rw [hx.mem_newA hR]; simp only; omega)] at h1
      exact absurd h1 (fun h => by have := sv_isB (s3B m a); rw [h] at this; exact not_isB_z this)
    · rw [sgb_blk hR hm x hlx]
      rcases hy.val i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hD i h1, if_pos h2]; exact Val.compat_neg h2
      · rw [h3, hx.hP i h1 h2, if_neg not_isB_t, if_neg (by rw [hx.mem_newA hR]; omega)]
        exact Val.compat_t_z
      · rw [h2]; exact Val.compat_z_left _
      · rw [h2, hx.hω i h1, if_pos (sv_isB _)]; exact Val.compat_neg (sv_isB _)
      · rw [h2, hx.hQ i (by omega), if_neg not_isB_z, if_neg (by rw [hx.mem_newA hR]; omega)]
        exact Val.compat_z_right _
      · rw [h2]; exact Val.compat_z_left _

theorem cross_att {a : ℕ} (x Y y : Cd m) (hx : IsX0 a x.1) (hY : IsYp a Y.1) (hy : IsY0 a y.1)
    (hD : ∀ i : Fin m, i.1 < m - (2 * a + 1) → x.1 i = Y.1 i)
    (hD' : ∀ i : Fin m, i.1 < m - (2 * a + 1) → x.1 i = y.1 i) :
    (cg m).Adj x (sgb hR.ok hm Y) ∧ (cg m).Adj Y (sgb hR.ok hm y) := by
  have := hx.ha; have := hx.hm
  have hlY : (As Y.1).card ≠ 0 := by rw [hY.card_As]; omega
  have hly : (As y.1).card ≠ 0 := by rw [hy.card_As]; omega
  constructor
  · rw [cg_adj]
    refine ⟨fun h => ?_, fun i => ?_⟩
    · have h1 := congrArg (fun w : Cd m => w.1 ⟨m - a - 2, by omega⟩) h
      rw [sgb_blk hR hm Y hlY, hx.hp _ rfl, hY.hP _ (by simp only; omega) (by simp only; omega),
        if_neg not_isB_t, if_neg (by rw [hY.mem_newA hR]; simp only; omega)] at h1
      cases h1
    · rw [sgb_blk hR hm Y hlY]
      rcases hx.val i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hD i h1, if_pos h2]; exact Val.compat_neg h2
      · rw [h3, hY.hP i h1 (by omega), if_neg not_isB_t, if_neg (by rw [hY.mem_newA hR]; omega)]
        exact Val.compat_t_z
      · rw [h2, hY.hP i (by omega) (by omega), if_neg not_isB_t,
          if_neg (by rw [hY.mem_newA hR]; omega)]
        exact Val.compat_z_right _
      · rw [h2, hY.hQ i (by omega), if_neg not_isB_z, if_neg (by rw [hY.mem_newA hR]; omega)]
        exact Val.compat_z_right _
      · rw [h2]; exact Val.compat_z_left _
  · rw [cg_adj]
    refine ⟨fun h => ?_, fun i => ?_⟩
    · have h1 := congrArg (fun w : Cd m => w.1 ⟨m - a - 1, by omega⟩) h
      rw [sgb_blk hR hm y hly, hY.hQ _ (le_refl _), hy.hω _ rfl, if_pos (sv_isB _)] at h1
      exact neg_ne_z (sv_isB _) h1.symm
    · rw [sgb_blk hR hm y hly]
      rcases hY.val i with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · rw [← hD i h1, hD' i h1, if_pos (by rw [← hD' i h1, hD i h1]; exact h2)]
        exact Val.compat_neg (by rw [← hD' i h1, hD i h1]; exact h2)
      · rw [h3]
        by_cases hp : i.1 < m - a - 2
        · rw [hy.hP i h1 hp, if_neg not_isB_t, if_neg (by rw [hy.mem_newA hR]; omega)]
          exact Val.compat_t_z
        · rw [hy.hp i (by omega), if_neg not_isB_z, if_neg (by rw [hy.mem_newA hR]; omega)]
          exact Val.compat_t_z
      · rw [h2]; exact Val.compat_z_left _

theorem cross_att1 (X Y : Cd m) (hX : IsX1 X.1) (hY : IsY1 Y.1)
    (hD : ∀ i : Fin m, i.1 < m - 3 → X.1 i = Y.1 i) :
    (cg m).Adj X (sgb hR.ok hm Y) ∧ (cg m).Adj Y (sgb hR.ok hm X) := by
  have := hX.hm
  have hlY : (As Y.1).card ≠ 0 := by rw [hY.card_As]; omega
  have h0 : (As X.1).card = 0 := by rw [hX.As_eq]; rfl
  have hz : zp X = ⟨m - 3, by omega⟩ := zp_eq h0 (hX.h3 _ rfl)
  have hnx : nx (⟨m - 3, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := by
    ext; rw [nx_val]; simp only; split_ifs <;> omega
  constructor
  · rw [cg_adj]
    refine ⟨fun h => ?_, fun i => ?_⟩
    · have h1 := congrArg (fun w : Cd m => w.1 ⟨m - 2, by omega⟩) h
      rw [sgb_blk hR hm Y hlY, hX.h2 _ (le_refl _), hY.h2 _ rfl, if_neg not_isB_t,
        if_neg (by rw [hY.mem_newA hR]; simp only; omega)] at h1
      cases h1
    · rw [sgb_blk hR hm Y hlY]
      rcases hY.val i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hD i h1, if_pos h2]; exact Val.compat_neg h2
      · rw [hX.h3 i h1]; exact Val.compat_z_left _
      · rw [h2, if_neg not_isB_t, if_neg (by rw [hY.mem_newA hR]; omega)]
        exact Val.compat_z_right _
      · rw [h2, if_neg not_isB_z, if_neg (by rw [hY.mem_newA hR]; omega)]
        exact Val.compat_z_right _
  · have hrot : ∀ i, (sgb hR.ok hm X).1 i = rotF X i := by
      intro i; rw [sgb_apply]; unfold sgF; rw [if_pos h0]
    rw [cg_adj]
    refine ⟨fun h => ?_, fun i => ?_⟩
    · have h1 := congrArg (fun w : Cd m => w.1 ⟨m - 3, by omega⟩) h
      rw [hrot, rotF, hz, if_pos rfl, hnx, hX.h2 _ (by simp only; omega), hY.h3 _ rfl] at h1
      cases h1
    · rw [hrot, rotF, hz, hnx]
      rcases hY.val i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_neg (by rw [Fin.ext_iff]; simp only; omega), if_neg (by rw [Fin.ext_iff]; simp only; omega),
          hD i h1]
        exact Val.compat_neg h2
      · rw [h2]; exact Val.compat_z_left _
      · rw [if_neg (by rw [Fin.ext_iff]; simp only; omega), if_pos (by rw [Fin.ext_iff]; simp only; omega)]
        exact Val.compat_z_right _
      · rw [h2]; exact Val.compat_z_left _

theorem cross_flip1 (v w : Cd m) (hv : IsF v.1) (hw : IsF w.1)
    (h1 : ∀ i : Fin m, i.1 = 1 → w.1 i = (v.1 i).neg) (hr : ∀ i : Fin m, i.1 ≠ 1 → w.1 i = v.1 i) :
    (cg m).Adj v (sgb hR.ok hm w) := by
  have := hv.hm
  have h0 : (As w.1).card = 0 := by rw [hw.As_eq]; rfl
  have hz : zp w = ⟨0, by omega⟩ := zp_eq h0 (hw.h0 _ rfl)
  have hnx : nx (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := by
    ext; rw [nx_val]; simp only; split_ifs <;> omega
  have hrot : ∀ i, (sgb hR.ok hm w).1 i = rotF w i := by
    intro i; rw [sgb_apply]; unfold sgF; rw [if_pos h0]
  rw [cg_adj]
  refine ⟨fun h => ?_, fun i => ?_⟩
  · have h2 := congrArg (fun u : Cd m => u.1 ⟨1, by omega⟩) h
    rw [hrot, rotF, hz, hnx, if_neg (by simp [Fin.ext_iff]), if_pos rfl] at h2
    have := hv.hB ⟨1, by omega⟩ (by simp); rw [h2] at this; exact not_isB_z this
  · rw [hrot, rotF, hz, hnx]
    by_cases i0 : i.1 = 0
    · rw [hv.h0 i i0]; exact Val.compat_z_left _
    by_cases i1 : i.1 = 1
    · rw [if_neg (by rw [Fin.ext_iff]; simp only; omega), if_pos (by rw [Fin.ext_iff]; simp only; omega)]
      exact Val.compat_z_right _
    · rw [if_neg (by rw [Fin.ext_iff]; simp only; omega), if_neg (by rw [Fin.ext_iff]; simp only; omega),
        hr i i1]
      exact Val.compat_neg (hv.hB i i0)

end

end H3


-- ===== H3Mu.lean =====

/-! The links between neighbouring blocks: sources, partners, and their uniqueness. -/

namespace H3

open Finset Equiv

variable {m : ℕ}

/-- `u` is the largest element of `U` that can move up by one -/
def mvP (U : Finset (Fin m)) (u : Fin m) : Prop :=
  u ∈ U ∧ u.1 + 1 < m ∧ nx u ∉ U ∧ ∀ x ∈ U, x.1 + 1 < m → nx x ∉ U → x ≤ u

theorem mvP_unique {U : Finset (Fin m)} {u u' : Fin m} (h : mvP U u) (h' : mvP U u') : u = u' :=
  le_antisymm (h'.2.2.2 u h.1 h.2.1 h.2.2.1) (h.2.2.2 u' h'.1 h'.2.1 h'.2.2.1)

theorem nx_val_of_lt {u : Fin m} (h : u.1 + 1 < m) : (nx u).1 = u.1 + 1 := by
  rw [nx_val]; split_ifs <;> omega

/-- the class key of a vertex: the selecting sign and the local coordinates of `A` -/
def keyOf (v : Fin m → Val) : Bool × Finset ℕ :=
  (if (As v).card = 1 then lsg v else if (As v).card = 2 then fsg v else true, pull (Us v) (As v))

/-- link sources -/
def IsSrc (pick : ℕ → ℕ → ℕ → Bool × Finset ℕ) (v : Cd m) : Prop :=
  1 ≤ (As v.1).card ∧ ∃ u, mvP (Us v.1) u ∧ keyOf v.1 = pick (As v.1).card (rk (Us v.1) u) (u.1 % 2)

def LinkR (pick : ℕ → ℕ → ℕ → Bool × Finset ℕ) (v w : Cd m) : Prop :=
  IsSrc pick v ∧ ∃ u, mvP (Us v.1) u ∧ w = swC v u (nx u)

/-- requirements on the class choice -/
structure PickOK (m : ℕ) (ρ : ℕ → Bool → Finset ℕ → Finset ℕ) (pick : ℕ → ℕ → ℕ → Bool × Finset ℕ) :
    Prop where
  mem : ∀ a k j, 1 ≤ a → 2 * a + 1 ≤ m → k < 2 * a + 1 → (pick a k j).2 ∈ V a
  miss : ∀ a k j, 1 ≤ a → 2 * a + 1 ≤ m → k < 2 * a + 1 →
    k ∉ (pick a k j).2 ∧ k ∉ ρ a (pick a k j).1 (pick a k j).2
  ne : ∀ a k, 1 ≤ a → 2 * a + 1 ≤ m → k < 2 * a + 1 → pick a k 0 ≠ pick a k 1
  notI : ∀ a k j, 2 ≤ a → 2 * a + 1 ≤ m → k < 2 * a + 1 → (pick a k j).2 ≠ range a
  sgn1 : ∀ k j, (pick 1 k j).1 = decide (j = 0)
  sgnC : ∀ a k j, 3 ≤ a → (pick a k j).1 = true

/-- in `V a`, `S ∪ ρ S` misses exactly one rank -/
theorem miss_unique {a : ℕ} {S T : Finset ℕ} (hS : S ∈ V a) (hT : T ∈ V a) (hd : Disjoint S T)
    {k k' : ℕ} (hk : k < 2 * a + 1) (hk' : k' < 2 * a + 1) (h1 : k ∉ S) (h2 : k ∉ T) (h1' : k' ∉ S)
    (h2' : k' ∉ T) : k = k' := by
  by_contra hne
  rw [mem_V] at hS hT
  have hsub : insert k (insert k' (S ∪ T)) ⊆ range (2 * a + 1) := by
    intro x hx
    simp only [mem_insert, mem_union] at hx
    rcases hx with rfl | rfl | hx | hx
    · exact mem_range.2 hk
    · exact mem_range.2 hk'
    · exact hS.1 hx
    · exact hT.1 hx
  have := card_le_card hsub
  rw [card_range, card_insert_of_notMem (by simp [hne, h1, h2]),
    card_insert_of_notMem (by simp [h1', h2']), card_union_of_disjoint hd, hS.2, hT.2] at this
  omega

theorem rk_lt_U (v : Cd m) {u : Fin m} (hu : u ∈ Us v.1) :
    rk (Us v.1) u < 2 * (As v.1).card + 1 := by
  rw [← card_Us_eq]; exact rk_lt_card hu

section links
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ} (hR : RuleFacts m ρ)
  (hsgn : ∀ a b, a ≠ 2 → ρ a b = ρ a true)
  {pick : ℕ → ℕ → ℕ → Bool × Finset ℕ} (hP : PickOK m ρ pick)
include hR hsgn hP

theorem key_rho (v : Cd m) : ρ (As v.1).card (fsg v.1) (pull (Us v.1) (As v.1)) =
    ρ (As v.1).card (keyOf v.1).1 (keyOf v.1).2 := by
  unfold keyOf
  by_cases h2 : (As v.1).card = 2
  · simp only [h2, if_pos, show (2 : ℕ) ≠ 1 by omega, if_false]
  · rw [hsgn _ (fsg v.1) h2]
    conv_rhs => rw [hsgn _ _ h2]

theorem src_miss (v : Cd m) (hs : IsSrc pick v) {u : Fin m} (hu : mvP (Us v.1) u) :
    rk (Us v.1) u ∉ pull (Us v.1) (As v.1) ∧
      rk (Us v.1) u ∉ ρ (As v.1).card (fsg v.1) (pull (Us v.1) (As v.1)) := by
  obtain ⟨hl, u2, hu2, hk⟩ := hs
  rw [mvP_unique hu2 hu] at hk
  have hm' : 2 * (As v.1).card + 1 ≤ m := by have := card_Us_le v.1; rw [card_Us_eq] at this; exact this
  have := hP.miss _ (rk (Us v.1) u) (u.1 % 2) hl hm' (rk_lt_U v hu.1)
  rw [← hk] at this
  rw [key_rho hR hsgn hP]
  exact this

theorem link_cross' (hm : 2 ≤ m) {v w : Cd m} (h : LinkR pick v w) :
    (cg m).Adj v (sgb hR.ok hm w) ∧ (cg m).Adj w (sgb hR.ok hm v) := by
  obtain ⟨hs, u, hu, rfl⟩ := h
  have hmiss := src_miss hR hsgn hP v hs hu
  exact link_cross hR.ok hm (nx_val_of_lt hu.2.1) hu.1 hu.2.2.1 hs.1 hmiss.2 hmiss.1

omit hR hsgn hP in
theorem swC_key {s : Cd m} {u : Fin m} (hu : mvP (Us s.1) u) :
    keyOf (swC s u (nx u)).1 = keyOf s.1 ∧ (As (swC s u (nx u)).1).card = (As s.1).card ∧
    nx u ∈ Us (swC s u (nx u)).1 ∧ rk (Us (swC s u (nx u)).1) (nx u) = rk (Us s.1) u := by
  have hu' := nx_val_of_lt hu.2.1
  have hc := card_As_swC hu' hu.1 hu.2.2.1
  refine ⟨?_, hc, ?_, ?_⟩
  · unfold keyOf
    rw [hc, lsg_swC hu' hu.1 hu.2.2.1, fsg_swC hu' hu.1 hu.2.2.1, pull_swC hu' hu.1 hu.2.2.1]
  · rw [Us_swC]; exact mem_image.2 ⟨u, hu.1, Equiv.swap_apply_left _ _⟩
  · have := rk_swap hu' hu.2.2.1 (x := u) (fun h => hu.2.2.1 (h ▸ hu.1))
    rw [Equiv.swap_apply_left] at this
    rw [Us_swC]; exact this

/-- the missing rank is determined by the key -/
theorem key_miss_unique (v : Cd m) (hl : 1 ≤ (As v.1).card) {k k' : ℕ}
    (hk : k < 2 * (As v.1).card + 1) (hk' : k' < 2 * (As v.1).card + 1)
    (h1 : k ∉ (keyOf v.1).2 ∧ k ∉ ρ (As v.1).card (keyOf v.1).1 (keyOf v.1).2)
    (h2 : k' ∉ (keyOf v.1).2 ∧ k' ∉ ρ (As v.1).card (keyOf v.1).1 (keyOf v.1).2) : k = k' := by
  have hm' : 2 * (As v.1).card + 1 ≤ m := by have := card_Us_le v.1; rw [card_Us_eq] at this; exact this
  rw [← key_rho hR hsgn hP] at h1 h2
  have hS : (keyOf v.1).2 ∈ V (As v.1).card := pull_mem_V v
  have hok := (hR.ok _ hl hm' (fsg v.1)).1 _ hS
  exact miss_unique hS hok.1 hok.2 hk hk' h1.1 h1.2 h2.1 h2.2

theorem src_key_miss (v : Cd m) (hs : IsSrc pick v) {u : Fin m} (hu : mvP (Us v.1) u) :
    rk (Us v.1) u ∉ (keyOf v.1).2 ∧ rk (Us v.1) u ∉ ρ (As v.1).card (keyOf v.1).1 (keyOf v.1).2 := by
  have := src_miss hR hsgn hP v hs hu
  rw [key_rho hR hsgn hP] at this
  exact this

theorem link_inj {s s' v : Cd m} (h1 : LinkR pick s v) (h2 : LinkR pick s' v) : s = s' := by
  obtain ⟨hs, u, hu, rfl⟩ := h1
  obtain ⟨hs', u', hu', he⟩ := h2
  obtain ⟨hk1, hc1, hm1, hr1⟩ := swC_key hu
  obtain ⟨hk2, hc2, hm2, hr2⟩ := swC_key hu'
  rw [← he] at hk2 hc2 hm2 hr2
  have hl : 1 ≤ (As (swC s u (nx u)).1).card := by rw [hc1]; exact hs.1
  have e1 := src_key_miss hR hsgn hP s hs hu
  have e2 := src_key_miss hR hsgn hP s' hs' hu'
  rw [← hk1, ← hc1, ← hr1] at e1
  rw [← hk2, ← hc2, ← hr2] at e2
  have := key_miss_unique hR hsgn hP _ hl (rk_lt_U _ hm1) (rk_lt_U _ hm2) e1 e2
  have heq : nx u = nx u' := rk_injOn _ hm1 hm2 this
  have hu_eq : u = u' := nx_inj heq
  subst hu_eq
  rw [← swC_swC s u (nx u), he, swC_swC]

theorem link_not_src {s v : Cd m} (h : LinkR pick s v) : ¬ IsSrc pick v := by
  obtain ⟨hs, u, hu, rfl⟩ := h
  rintro ⟨hl, u2, hu2, hk⟩
  obtain ⟨hk1, hc1, hm1, hr1⟩ := swC_key hu
  have e1 := src_key_miss hR hsgn hP s hs hu
  rw [← hk1, ← hc1, ← hr1] at e1
  have e2 := src_key_miss hR hsgn hP _ ⟨hl, u2, hu2, hk⟩ hu2
  have := key_miss_unique hR hsgn hP _ hl (rk_lt_U _ hm1) (rk_lt_U _ hu2.1) e1 e2
  have heq : nx u = u2 := rk_injOn _ hm1 hu2.1 this
  obtain ⟨hs1, u3, hu3, hk3⟩ := hs
  rw [mvP_unique hu3 hu] at hk3
  rw [hk1, hc1, ← heq, hr1, hk3] at hk
  have hm' : 2 * (As s.1).card + 1 ≤ m := by have := card_Us_le s.1; rw [card_Us_eq] at this; exact this
  have hne := hP.ne _ _ hs1 hm' (rk_lt_U s hu.1)
  have hv := nx_val_of_lt hu.2.1
  rcases Nat.mod_two_eq_zero_or_one u.1 with h0 | h0
  · have : (nx u).1 % 2 = 1 := by omega
    rw [h0, this] at hk; exact hne hk
  · have : (nx u).1 % 2 = 0 := by omega
    rw [h0, this] at hk; exact hne hk.symm

/-- what a link partner looks like from its own side -/
theorem ptn_info {s v : Cd m} (h : LinkR pick s v) : ∃ u : Fin m, u.1 + 1 < m ∧ (v.1 u).isB ∧
    nx u ∈ Us v.1 ∧ 1 ≤ (As v.1).card ∧
    keyOf v.1 = pick (As v.1).card (rk (Us v.1) (nx u)) (u.1 % 2) ∧
    rk (Us v.1) (nx u) ∉ (keyOf v.1).2 ∧ rk (Us v.1) (nx u) ∉ ρ (As v.1).card (keyOf v.1).1 (keyOf v.1).2 := by
  obtain ⟨hs, u, hu, rfl⟩ := h
  obtain ⟨hk1, hc1, hm1, hr1⟩ := swC_key hu
  have e1 := src_key_miss hR hsgn hP s hs hu
  obtain ⟨hs1, u3, hu3, hk3⟩ := hs
  rw [mvP_unique hu3 hu] at hk3
  refine ⟨u, hu.2.1, ?_, hm1, by rw [hc1]; exact hs1, by rw [hk1, hc1, hr1, hk3], ?_⟩
  · rw [swC_apply, Equiv.swap_apply_left]
    by_contra hb; exact hu.2.2.1 (mem_Us.2 hb)
  · rw [hk1, hc1, hr1]; exact e1

theorem src_info {v : Cd m} (h : IsSrc pick v) : ∃ u : Fin m, mvP (Us v.1) u ∧ 1 ≤ (As v.1).card ∧
    keyOf v.1 = pick (As v.1).card (rk (Us v.1) u) (u.1 % 2) ∧
    rk (Us v.1) u ∉ (keyOf v.1).2 ∧ rk (Us v.1) u ∉ ρ (As v.1).card (keyOf v.1).1 (keyOf v.1).2 := by
  obtain ⟨hl, u, hu, hk⟩ := h
  exact ⟨u, hu, hl, hk, src_key_miss hR hsgn hP v ⟨hl, u, hu, hk⟩ hu⟩

end links

end H3


-- ===== H3Roles.lean =====

/-! The attachment / premod vertices are neither link sources nor link partners. -/

namespace H3

open Finset Equiv

variable {m : ℕ}

theorem decide_sv (b : Bool) : decide (sv b = .p) = b := by cases b <;> rfl

/-- `lsg` when the largest `B`-position is known -/
theorem lsg_of_max {v : Fin m → Val} {j : Fin m} (hj : (v j).isB) (hmax : ∀ i, (v i).isB → i ≤ j) :
    lsg v = decide (v j = .p) := by
  have hn : (Bs v).Nonempty := ⟨j, mem_Bs.2 hj⟩
  unfold lsg; rw [dif_pos hn]
  have : (Bs v).max' hn = j :=
    le_antisymm (max'_le _ _ _ fun i hi => hmax i (mem_Bs.1 hi)) (le_max' _ _ (mem_Bs.2 hj))
  rw [this]

theorem IsYp.no_mv {a : ℕ} {v : Fin m → Val} (h : IsYp a v) (u : Fin m) : ¬ mvP (Us v) u := by
  rintro ⟨hu, hlt, hnx, -⟩
  apply hnx; rw [h.mem_Us] at hu ⊢; rw [nx_val_of_lt hlt]; omega

theorem IsY1.no_mv {v : Fin m → Val} (h : IsY1 v) (u : Fin m) : ¬ mvP (Us v) u := by
  rintro ⟨hu, hlt, hnx, -⟩
  apply hnx; rw [h.mem_Us] at hu ⊢; rw [nx_val_of_lt hlt]; omega

theorem IsX0.key2 {a : ℕ} {v : Cd m} (h : IsX0 a v.1) : (keyOf v.1).2 = range (a - 1) := h.pull_eq
theorem IsY0.key2 {a : ℕ} {v : Cd m} (h : IsY0 a v.1) : (keyOf v.1).2 = range (a - 1) := h.pull_eq

section
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ} (hR : RuleFacts m ρ)
  (hsgn : ∀ a b, a ≠ 2 → ρ a b = ρ a true)
  {pick : ℕ → ℕ → ℕ → Bool × Finset ℕ} (hP : PickOK m ρ pick)
include hR hsgn hP

theorem IsYp.not_ptn {a : ℕ} {s v : Cd m} (h : IsYp a v.1) (hl : LinkR pick s v) : False := by
  obtain ⟨u, hlt, hB, hU, -, -, hmiss, -⟩ := ptn_info hR hsgn hP hl
  have := h.ha; have := h.hm
  have hu1 : u.1 < m - (2 * a + 1) := by
    by_contra hc; exact (H3.mem_Us.1 ((h.mem_Us u).2 (by omega))) hB
  have hnx := (h.mem_Us _).1 hU
  rw [nx_val_of_lt hlt] at hnx
  have hrk : rk (Us v.1) (nx u) = 0 := by
    unfold rk; rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx; rw [h.mem_Us] at hx; rw [Fin.lt_def, nx_val_of_lt hlt]; omega
  rw [hrk] at hmiss
  apply hmiss
  show 0 ∈ pull (Us v.1) (As v.1)
  rw [h.pull_eq]; simp; omega

theorem IsY1.not_ptn {s v : Cd m} (h : IsY1 v.1) (hl : LinkR pick s v) : False := by
  obtain ⟨u, hlt, hB, hU, -, -, -, hmiss⟩ := ptn_info hR hsgn hP hl
  have := h.hm
  have hu1 : u.1 < m - 3 := by
    by_contra hc; exact (H3.mem_Us.1 ((h.mem_Us u).2 (by omega))) hB
  have hnx := (h.mem_Us _).1 hU
  rw [nx_val_of_lt hlt] at hnx
  have hrk : rk (Us v.1) (nx u) = 0 := by
    unfold rk; rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx; rw [h.mem_Us] at hx; rw [Fin.lt_def, nx_val_of_lt hlt]; omega
  rw [hrk] at hmiss
  apply hmiss
  have hk : keyOf v.1 = ((keyOf v.1).1, {1}) := by
    unfold keyOf; rw [h.pull_eq]
  rw [hk, h.card_As]; simp only; rw [hR.one]; simp

/-- the premod / attachment vertices of level `a ≥ 3` sit on the excluded arc -/
theorem not_src_of_key {a : ℕ} {v : Cd m} (ha : 3 ≤ a) (hc : (As v.1).card = a - 1)
    (hk : (keyOf v.1).2 = range (a - 1)) (hs : IsSrc pick v) : False := by
  obtain ⟨u, hu, hl, hkey, -, -⟩ := src_info hR hsgn hP hs
  have hm' : 2 * (As v.1).card + 1 ≤ m := by have := card_Us_le v.1; rw [card_Us_eq] at this; exact this
  have := hP.notI _ _ (u.1 % 2) (by omega) hm' (rk_lt_U v hu.1)
  rw [← hkey, hk, hc] at this; exact this rfl

theorem not_ptn_of_key {a : ℕ} {s v : Cd m} (ha : 3 ≤ a) (hc : (As v.1).card = a - 1)
    (hk : (keyOf v.1).2 = range (a - 1)) (hl : LinkR pick s v) : False := by
  obtain ⟨u, -, -, hU, -, hkey, -, -⟩ := ptn_info hR hsgn hP hl
  have hm' : 2 * (As v.1).card + 1 ≤ m := by have := card_Us_le v.1; rw [card_Us_eq] at this; exact this
  have := hP.notI _ _ (u.1 % 2) (by omega) hm' (rk_lt_U v hU)
  rw [← hkey, hk, hc] at this; exact this rfl


omit hsgn hP in
theorem rho1_zero (b : Bool) (hm : 3 ≤ m) : ρ 1 b {0} = {2} := by
  have := hR.gam 1 b le_rfl hm (by omega)
  rw [show range 1 = {0} by rfl] at this
  rw [this]; decide

theorem IsX0.not_src {a : ℕ} {v : Cd m} (h : IsX0 a v.1) (hs : IsSrc pick v) : False := by
  have := h.ha; have := h.hm
  by_cases ha : 3 ≤ a
  · exact not_src_of_key hR hsgn hP ha h.card_As h.key2 hs
  have ha2 : a = 2 := by omega
  subst ha2
  obtain ⟨u, ⟨hu, hlt, hnx, -⟩, -, -, hmiss, -⟩ := src_info hR hsgn hP hs
  rw [h.mem_Us] at hu
  rw [h.mem_Us, nx_val_of_lt hlt] at hnx
  have hu5 : u.1 = m - 5 := by omega
  have hrk : rk (Us v.1) u = 0 := by
    unfold rk; rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx; rw [h.mem_Us] at hx; rw [Fin.lt_def]; omega
  rw [hrk, h.key2] at hmiss; simp at hmiss

theorem IsX0.not_ptn {a : ℕ} {s v : Cd m} (h : IsX0 a v.1) (hl : LinkR pick s v) : False := by
  have := h.ha; have := h.hm
  by_cases ha : 3 ≤ a
  · exact not_ptn_of_key hR hsgn hP ha h.card_As h.key2 hl
  have ha2 : a = 2 := by omega
  subst ha2
  obtain ⟨u, hlt, hB, hU, -, hkey, hmiss, -⟩ := ptn_info hR hsgn hP hl
  rw [h.mem_Us, nx_val_of_lt hlt] at hU
  have hu' : u.1 ∉ ({m - 5, m - 2} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton, not_or]
    constructor
    · intro hu; exact (H3.mem_Us.1 ((h.mem_Us u).2 (by omega))) hB
    · intro hu; rw [h.hQ u (by omega)] at hB; exact not_isB_z hB
  simp only [mem_insert, mem_singleton, not_or] at hu'
  rcases (show u.1 + 1 = m - 5 ∨ u.1 = m - 3 by omega) with h1 | h1
  · have hrk : rk (Us v.1) (nx u) = 0 := by
      unfold rk; rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx; rw [h.mem_Us] at hx; rw [Fin.lt_def, nx_val_of_lt hlt]; omega
    rw [hrk, h.key2] at hmiss; simp at hmiss
  · have hl1 : (As v.1).card = 1 := by rw [h.card_As]
    have hlsg : lsg v.1 = soB m 2 := by
      rw [lsg_of_max (j := u) hB, h.hω u (by omega), decide_sv]
      intro i hi
      rw [Fin.le_def, h1]
      by_contra hc
      rcases h.val i with ⟨h2, _⟩ | ⟨_, _, h3⟩ | ⟨_, _⟩ | ⟨h2, _⟩ | ⟨_, h3⟩
      · omega
      · rw [h3] at hi; exact not_isB_t hi
      · omega
      · omega
      · rw [h3] at hi; exact not_isB_z hi
    have := congrArg Prod.fst hkey
    rw [hl1, hP.sgn1] at this
    simp only [keyOf, hl1, if_pos, hlsg, soB] at this
    simp only [if_true, decide_eq_decide] at this
    omega

theorem IsY0.not_src {a : ℕ} {v : Cd m} (h : IsY0 a v.1) (hs : IsSrc pick v) : False := by
  have := h.ha; have := h.hm
  by_cases ha : 3 ≤ a
  · exact not_src_of_key hR hsgn hP ha h.card_As h.key2 hs
  have ha2 : a = 2 := by omega
  subst ha2
  obtain ⟨u, ⟨hu, hlt, hnx, -⟩, -, hkey, -, -⟩ := src_info hR hsgn hP hs
  rw [h.mem_Us] at hu
  rw [h.mem_Us, nx_val_of_lt hlt] at hnx
  have hu4 : u.1 = m - 4 := by omega
  have hl1 : (As v.1).card = 1 := by rw [h.card_As]
  have hq : ∃ q : Fin m, q.1 = m - 2 := ⟨⟨m - 2, by omega⟩, rfl⟩
  obtain ⟨q, hq⟩ := hq
  have hqB : (v.1 q).isB := by rw [h.hq q (by omega)]; exact sv_isB _
  have hlsg : lsg v.1 = s3B m 2 := by
    rw [lsg_of_max hqB, h.hq q (by omega), decide_sv]
    intro i hi
    rw [Fin.le_def, hq]
    by_contra hc
    rw [h.hQ i (by omega)] at hi; exact not_isB_z hi
  have := congrArg Prod.fst hkey
  rw [hl1, hP.sgn1] at this
  simp only [keyOf, hl1, if_pos, hlsg, s3B] at this
  simp only [if_true, decide_eq_decide] at this
  omega

theorem IsY0.not_ptn {a : ℕ} {s v : Cd m} (h : IsY0 a v.1) (hl : LinkR pick s v) : False := by
  have := h.ha; have := h.hm
  by_cases ha : 3 ≤ a
  · exact not_ptn_of_key hR hsgn hP ha h.card_As h.key2 hl
  have ha2 : a = 2 := by omega
  subst ha2
  obtain ⟨u, hlt, hB, hU, -, -, hmiss1, hmiss2⟩ := ptn_info hR hsgn hP hl
  rw [h.mem_Us, nx_val_of_lt hlt] at hU
  have hnotU : ¬ (m - (2 * 2 + 1) ≤ u.1 ∧ u.1 ≤ m - 2 - 2) := by
    intro hu; exact (H3.mem_Us.1 ((h.mem_Us u).2 (Or.inl hu))) hB
  rcases (show u.1 + 1 = m - 5 ∨ u.1 = m - 2 by omega) with h1 | h1
  · have hrk : rk (Us v.1) (nx u) = 0 := by
      unfold rk; rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx; rw [h.mem_Us] at hx; rw [Fin.lt_def, nx_val_of_lt hlt]; omega
    rw [hrk, h.key2] at hmiss1; simp at hmiss1
  · have hrk : rk (Us v.1) (nx u) = 2 := by
      have : (Us v.1).filter (· < nx u) = {⟨m - 5, by omega⟩, ⟨m - 4, by omega⟩} := by
        ext x; rw [mem_filter, h.mem_Us, mem_insert, mem_singleton, Fin.lt_def, nx_val_of_lt hlt,
          Fin.ext_iff, Fin.ext_iff]
        simp only; omega
      rw [rk_eq_of_below this, card_pair (by simp [Fin.ext_iff]; omega)]
    have hl1 : (As v.1).card = 1 := by rw [h.card_As]
    rw [hrk, hl1, h.key2, show range (2 - 1) = {0} by rfl, rho1_zero hR _ (by omega)] at hmiss2
    simp at hmiss2

end

end H3


-- ===== H3Rel.lean =====

/-! The pair relations, their partners, and the involutions `μ` (crossed pairs) and `ν` (premods). -/

namespace H3

open Finset Equiv

variable {m : ℕ}

def FlipR (v w : Cd m) : Prop :=
  IsF v.1 ∧ IsF w.1 ∧ (∀ i : Fin m, i.1 = 1 → w.1 i = (v.1 i).neg) ∧ (∀ i : Fin m, i.1 ≠ 1 → w.1 i = v.1 i)

def Att1R (X Y : Cd m) : Prop := IsX1 X.1 ∧ IsY1 Y.1 ∧ ∀ i : Fin m, i.1 < m - 3 → X.1 i = Y.1 i

def AttR (a : ℕ) (x Y : Cd m) : Prop :=
  IsX0 a x.1 ∧ IsYp a Y.1 ∧ ∀ i : Fin m, i.1 < m - (2 * a + 1) → x.1 i = Y.1 i

def NuR (a : ℕ) (x y : Cd m) : Prop :=
  IsX0 a x.1 ∧ IsY0 a y.1 ∧ ∀ i : Fin m, i.1 < m - (2 * a + 1) → x.1 i = y.1 i

theorem FlipR.symm {v w : Cd m} (h : FlipR v w) : FlipR w v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h2, h1, fun i hi => ?_, fun i hi => (h4 i hi).symm⟩
  rw [h3 i hi, Val.neg_neg]

/-! ### uniqueness of partners within each type -/

theorem FlipR.unique {v w w' : Cd m} (h : FlipR v w) (h' : FlipR v w') : w = w' := by
  apply Subtype.ext; funext i
  by_cases hi : i.1 = 1
  · rw [h.2.2.1 i hi, h'.2.2.1 i hi]
  · rw [h.2.2.2 i hi, h'.2.2.2 i hi]

theorem Att1R.unique_r {X Y Y' : Cd m} (h : Att1R X Y) (h' : Att1R X Y') : Y = Y' := by
  apply Subtype.ext; funext i
  rcases h.2.1.val i with ⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h.2.2 i h1, h'.2.2 i h1]
  · rw [h2, h'.2.1.h3 i h1]
  · rw [h2, h'.2.1.h2 i h1]
  · rw [h2, h'.2.1.h1 i h1]

theorem Att1R.unique_l {X X' Y : Cd m} (h : Att1R X Y) (h' : Att1R X' Y) : X = X' := by
  apply Subtype.ext; funext i
  have := h.1.hm
  by_cases h1 : i.1 < m - 3
  · rw [h.2.2 i h1, h'.2.2 i h1]
  by_cases h2 : i.1 = m - 3
  · rw [h.1.h3 i h2, h'.1.h3 i h2]
  · rw [h.1.h2 i (by omega), h'.1.h2 i (by omega)]

theorem IsX0.lev {a : ℕ} {v : Fin m → Val} (h : IsX0 a v) : (As v).card = a - 1 := h.card_As
theorem IsYp.lev {a : ℕ} {v : Fin m → Val} (h : IsYp a v) : (As v).card = a := h.card_As

theorem AttR.unique_r {a a' : ℕ} {x Y Y' : Cd m} (h : AttR a x Y) (h' : AttR a' x Y') : Y = Y' := by
  have := h.1.ha; have := h'.1.ha
  have haa : a = a' := by have := h.1.lev; rw [h'.1.lev] at this; omega
  subst haa
  apply Subtype.ext; funext i
  rcases h.2.1.val i with ⟨h1, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [← h.2.2 i h1, h'.2.2 i h1]
  · rw [h3, h'.2.1.hP i h1 h2]
  · rw [h2, h'.2.1.hQ i h1]

theorem AttR.unique_l {a a' : ℕ} {x x' Y : Cd m} (h : AttR a x Y) (h' : AttR a' x' Y) : x = x' := by
  have haa : a = a' := by have := h.2.1.lev; rw [h'.2.1.lev] at this; exact this.symm
  subst haa
  apply Subtype.ext; funext i
  rcases h.1.val i with ⟨h1, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h.2.2 i h1, h'.2.2 i h1]
  · rw [h3, h'.1.hP i h1 h2]
  · rw [h2, h'.1.hp i h1]
  · rw [h2, h'.1.hω i h1]
  · rw [h2, h'.1.hQ i h1]

theorem NuR.unique_r {a a' : ℕ} {x y y' : Cd m} (h : NuR a x y) (h' : NuR a' x y') : y = y' := by
  have := h.1.ha; have := h'.1.ha
  have haa : a = a' := by have := h.1.lev; rw [h'.1.lev] at this; omega
  subst haa
  apply Subtype.ext; funext i
  rcases h.2.1.val i with ⟨h1, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h.2.2 i h1, h'.2.2 i h1]
  · rw [h3, h'.2.1.hP i h1 h2]
  · rw [h2, h'.2.1.hp i h1]
  · rw [h2, h'.2.1.hω i h1]
  · rw [h2, h'.2.1.hq i h1]
  · rw [h2, h'.2.1.hQ i h1]

theorem IsY0.lev {a : ℕ} {v : Fin m → Val} (h : IsY0 a v) : (As v).card = a - 1 := h.card_As

theorem NuR.unique_l {a a' : ℕ} {x x' y : Cd m} (h : NuR a x y) (h' : NuR a' x' y) : x = x' := by
  have := h.1.ha; have := h'.1.ha
  have haa : a = a' := by have := h.2.1.lev; rw [h'.2.1.lev] at this; omega
  subst haa
  apply Subtype.ext; funext i
  rcases h.1.val i with ⟨h1, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h.2.2 i h1, h'.2.2 i h1]
  · rw [h3, h'.1.hP i h1 h2]
  · rw [h2, h'.1.hp i h1]
  · rw [h2, h'.1.hω i h1]
  · rw [h2, h'.1.hQ i h1]

end H3


-- ===== H3Excl.lean =====

/-! The roles are exclusive; the pair relation of `μ` is functional. -/

namespace H3

open Finset Equiv

variable {m : ℕ}

theorem ex_F_X1' {v : Cd m} (h1 : IsF v.1) (h2 : IsX1 v.1) : False := by
  have := h1.hm
  have hz := h1.h0 ⟨0, by omega⟩ rfl
  have hb := h2.hD ⟨0, by omega⟩ (by simp only; omega)
  rw [hz] at hb; exact not_isB_z hb

theorem ex_Y1_X0' {b : ℕ} {v : Cd m} (h1 : IsY1 v.1) (h2 : IsX0 b v.1) : False := by
  have := h1.card_As; have := h2.card_As; have := h2.ha; have := h2.hm
  have hb : b = 2 := by omega
  subst hb
  have ht := h1.h2 ⟨m - 2, by omega⟩ rfl
  rw [h2.hQ ⟨m - 2, by omega⟩ (by simp only; omega)] at ht
  cases ht

theorem ex_X0_Yp' {a b : ℕ} {v : Cd m} (h1 : IsX0 a v.1) (h2 : IsYp b v.1) : False := by
  have := h1.card_As; have := h2.card_As; have := h2.ha; have := h1.hm
  have hb : b = a - 1 := by omega
  have ht := h2.hP ⟨m - a - 1, by omega⟩ (by simp only; omega) (by simp only; omega)
  rw [h1.hω ⟨m - a - 1, by omega⟩ rfl] at ht
  cases h : soB m a <;> rw [h] at ht <;> cases ht

/-- the relation of the crossed pairs -/
def MuR (pick : ℕ → ℕ → ℕ → Bool × Finset ℕ) (v w : Cd m) : Prop :=
  FlipR v w ∨ Att1R v w ∨ Att1R w v ∨ (∃ a, AttR a v w) ∨ (∃ a, AttR a w v) ∨
    LinkR pick v w ∨ LinkR pick w v

theorem MuR.symm {pick : ℕ → ℕ → ℕ → Bool × Finset ℕ} {v w : Cd m} (h : MuR pick v w) :
    MuR pick w v := by
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

theorem link_fun {pick : ℕ → ℕ → ℕ → Bool × Finset ℕ} {v w w' : Cd m} (h : LinkR pick v w)
    (h' : LinkR pick v w') : w = w' := by
  obtain ⟨-, u, hu, rfl⟩ := h
  obtain ⟨-, u', hu', rfl⟩ := h'
  rw [mvP_unique hu hu']

section
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ} (hR : RuleFacts m ρ)
  (hsgn : ∀ a b, a ≠ 2 → ρ a b = ρ a true)
  {pick : ℕ → ℕ → ℕ → Bool × Finset ℕ} (hP : PickOK m ρ pick)
include hR hsgn hP

theorem ptn_lev {s v : Cd m} (hl : LinkR pick s v) : 1 ≤ (As v.1).card := by
  obtain ⟨_, _, _, _, h, _⟩ := ptn_info hR hsgn hP hl; exact h

theorem ex_F_X1 {v : Cd m} (h1 : IsF v.1) (h2 : IsX1 v.1) : False := by
  exact ex_F_X1' h1 h2

theorem ex_F_Y1 {v : Cd m} (h1 : IsF v.1) (h2 : IsY1 v.1) : False := by
  have h0 := h1.As_eq; have := h2.card_As; rw [h0, card_empty] at this; omega

theorem ex_F_X0 {b : ℕ} {v : Cd m} (h1 : IsF v.1) (h2 : IsX0 b v.1) : False := by
  have h0 := h1.As_eq; have := h2.ha; have := h2.card_As; rw [h0, card_empty] at this; omega

theorem ex_F_Yp {b : ℕ} {v : Cd m} (h1 : IsF v.1) (h2 : IsYp b v.1) : False := by
  have h0 := h1.As_eq; have := h2.ha; have := h2.card_As; rw [h0, card_empty] at this; omega

theorem ex_F_Src {v : Cd m} (h1 : IsF v.1) (h2 : IsSrc pick v) : False := by
  have h0 := h1.As_eq; have := h2.1; rw [h0, card_empty] at this; omega

theorem ex_F_Ptn {s' v : Cd m} (h1 : IsF v.1) (h2 : LinkR pick s' v) : False := by
  have h0 := h1.As_eq; have := ptn_lev hR hsgn hP h2; rw [h0, card_empty] at this; omega

theorem ex_X1_Y1 {v : Cd m} (h1 : IsX1 v.1) (h2 : IsY1 v.1) : False := by
  have h0 := h1.As_eq; have := h2.card_As; rw [h0, card_empty] at this; omega

theorem ex_X1_X0 {b : ℕ} {v : Cd m} (h1 : IsX1 v.1) (h2 : IsX0 b v.1) : False := by
  have h0 := h1.As_eq; have := h2.ha; have := h2.card_As; rw [h0, card_empty] at this; omega

theorem ex_X1_Yp {b : ℕ} {v : Cd m} (h1 : IsX1 v.1) (h2 : IsYp b v.1) : False := by
  have h0 := h1.As_eq; have := h2.ha; have := h2.card_As; rw [h0, card_empty] at this; omega

theorem ex_X1_Src {v : Cd m} (h1 : IsX1 v.1) (h2 : IsSrc pick v) : False := by
  have h0 := h1.As_eq; have := h2.1; rw [h0, card_empty] at this; omega

theorem ex_X1_Ptn {s' v : Cd m} (h1 : IsX1 v.1) (h2 : LinkR pick s' v) : False := by
  have h0 := h1.As_eq; have := ptn_lev hR hsgn hP h2; rw [h0, card_empty] at this; omega

theorem ex_Y1_X0 {b : ℕ} {v : Cd m} (h1 : IsY1 v.1) (h2 : IsX0 b v.1) : False := by
  exact ex_Y1_X0' h1 h2

theorem ex_Y1_Yp {b : ℕ} {v : Cd m} (h1 : IsY1 v.1) (h2 : IsYp b v.1) : False := by
  have := h1.card_As; have := h2.card_As; have := h2.ha; omega

theorem ex_Y1_Src {v : Cd m} (h1 : IsY1 v.1) (h2 : IsSrc pick v) : False := by
  obtain ⟨-, u, hu, -⟩ := h2; exact h1.no_mv u hu

theorem ex_Y1_Ptn {s' v : Cd m} (h1 : IsY1 v.1) (h2 : LinkR pick s' v) : False := by
  exact h1.not_ptn hR hsgn hP h2

theorem ex_X0_Yp {a b : ℕ} {v : Cd m} (h1 : IsX0 a v.1) (h2 : IsYp b v.1) : False := by
  exact ex_X0_Yp' h1 h2

theorem ex_X0_Src {a : ℕ} {v : Cd m} (h1 : IsX0 a v.1) (h2 : IsSrc pick v) : False := by
  exact h1.not_src hR hsgn hP h2

theorem ex_X0_Ptn {a : ℕ} {s' v : Cd m} (h1 : IsX0 a v.1) (h2 : LinkR pick s' v) : False := by
  exact h1.not_ptn hR hsgn hP h2

theorem ex_Yp_Src {a : ℕ} {v : Cd m} (h1 : IsYp a v.1) (h2 : IsSrc pick v) : False := by
  obtain ⟨-, u, hu, -⟩ := h2; exact h1.no_mv u hu

theorem ex_Yp_Ptn {a : ℕ} {s' v : Cd m} (h1 : IsYp a v.1) (h2 : LinkR pick s' v) : False := by
  exact h1.not_ptn hR hsgn hP h2

theorem ex_Src_Ptn {s' v : Cd m} (h1 : IsSrc pick v) (h2 : LinkR pick s' v) : False := by
  exact link_not_src hR hsgn hP h2 h1

theorem muR_fun {v w w' : Cd m} (h : MuR pick v w) (h' : MuR pick v w') : w = w' := by
  rcases h with h | h | h | ⟨a, h⟩ | ⟨a, h⟩ | h | h
  · rcases h' with h' | h' | h' | ⟨b, h'⟩ | ⟨b, h'⟩ | h' | h'
    · exact FlipR.unique h h'
    · exact (ex_F_X1 hR hsgn hP h.1 h'.1).elim
    · exact (ex_F_Y1 hR hsgn hP h.1 h'.2.1).elim
    · exact (ex_F_X0 hR hsgn hP h.1 h'.1).elim
    · exact (ex_F_Yp hR hsgn hP h.1 h'.2.1).elim
    · exact (ex_F_Src hR hsgn hP h.1 h'.1).elim
    · exact (ex_F_Ptn hR hsgn hP h.1 h').elim
  · rcases h' with h' | h' | h' | ⟨b, h'⟩ | ⟨b, h'⟩ | h' | h'
    · exact (ex_F_X1 hR hsgn hP h'.1 h.1).elim
    · exact Att1R.unique_r h h'
    · exact (ex_X1_Y1 hR hsgn hP h.1 h'.2.1).elim
    · exact (ex_X1_X0 hR hsgn hP h.1 h'.1).elim
    · exact (ex_X1_Yp hR hsgn hP h.1 h'.2.1).elim
    · exact (ex_X1_Src hR hsgn hP h.1 h'.1).elim
    · exact (ex_X1_Ptn hR hsgn hP h.1 h').elim
  · rcases h' with h' | h' | h' | ⟨b, h'⟩ | ⟨b, h'⟩ | h' | h'
    · exact (ex_F_Y1 hR hsgn hP h'.1 h.2.1).elim
    · exact (ex_X1_Y1 hR hsgn hP h'.1 h.2.1).elim
    · exact Att1R.unique_l h h'
    · exact (ex_Y1_X0 hR hsgn hP h.2.1 h'.1).elim
    · exact (ex_Y1_Yp hR hsgn hP h.2.1 h'.2.1).elim
    · exact (ex_Y1_Src hR hsgn hP h.2.1 h'.1).elim
    · exact (ex_Y1_Ptn hR hsgn hP h.2.1 h').elim
  · rcases h' with h' | h' | h' | ⟨b, h'⟩ | ⟨b, h'⟩ | h' | h'
    · exact (ex_F_X0 hR hsgn hP h'.1 h.1).elim
    · exact (ex_X1_X0 hR hsgn hP h'.1 h.1).elim
    · exact (ex_Y1_X0 hR hsgn hP h'.2.1 h.1).elim
    · exact AttR.unique_r h h'
    · exact (ex_X0_Yp hR hsgn hP h.1 h'.2.1).elim
    · exact (ex_X0_Src hR hsgn hP h.1 h'.1).elim
    · exact (ex_X0_Ptn hR hsgn hP h.1 h').elim
  · rcases h' with h' | h' | h' | ⟨b, h'⟩ | ⟨b, h'⟩ | h' | h'
    · exact (ex_F_Yp hR hsgn hP h'.1 h.2.1).elim
    · exact (ex_X1_Yp hR hsgn hP h'.1 h.2.1).elim
    · exact (ex_Y1_Yp hR hsgn hP h'.2.1 h.2.1).elim
    · exact (ex_X0_Yp hR hsgn hP h'.1 h.2.1).elim
    · exact AttR.unique_l h h'
    · exact (ex_Yp_Src hR hsgn hP h.2.1 h'.1).elim
    · exact (ex_Yp_Ptn hR hsgn hP h.2.1 h').elim
  · rcases h' with h' | h' | h' | ⟨b, h'⟩ | ⟨b, h'⟩ | h' | h'
    · exact (ex_F_Src hR hsgn hP h'.1 h.1).elim
    · exact (ex_X1_Src hR hsgn hP h'.1 h.1).elim
    · exact (ex_Y1_Src hR hsgn hP h'.2.1 h.1).elim
    · exact (ex_X0_Src hR hsgn hP h'.1 h.1).elim
    · exact (ex_Yp_Src hR hsgn hP h'.2.1 h.1).elim
    · exact link_fun h h'
    · exact (ex_Src_Ptn hR hsgn hP h.1 h').elim
  · rcases h' with h' | h' | h' | ⟨b, h'⟩ | ⟨b, h'⟩ | h' | h'
    · exact (ex_F_Ptn hR hsgn hP h'.1 h).elim
    · exact (ex_X1_Ptn hR hsgn hP h'.1 h).elim
    · exact (ex_Y1_Ptn hR hsgn hP h'.2.1 h).elim
    · exact (ex_X0_Ptn hR hsgn hP h'.1 h).elim
    · exact (ex_Yp_Ptn hR hsgn hP h'.2.1 h).elim
    · exact (ex_Src_Ptn hR hsgn hP h'.1 h).elim
    · exact link_inj hR hsgn hP h h'

end

end H3


-- ===== H3Nu.lean =====

/-! Involutions from symmetric functional relations; the premod involution `ν`; the merge
hypothesis (each block cycle holds at most one premod vertex). -/

namespace H3

open Finset Equiv

/-- the involution attached to a symmetric functional relation -/
noncomputable def invOf {α : Type*} (R : α → α → Prop) (v : α) : α := by
  classical exact if h : ∃ w, R v w then h.choose else v

theorem invOf_eq {α : Type*} {R : α → α → Prop} (hf : ∀ v w w', R v w → R v w' → w = w')
    {v w : α} (h : R v w) : invOf R v = w := by
  classical
  have he : ∃ w, R v w := ⟨w, h⟩
  unfold invOf; simp only [dif_pos he]
  exact hf _ _ _ he.choose_spec h

theorem invOf_fix {α : Type*} {R : α → α → Prop} {v : α} (h : ¬ ∃ w, R v w) : invOf R v = v := by
  classical unfold invOf; simp only [dif_neg h]

theorem invOf_rel {α : Type*} {R : α → α → Prop} {v : α} (h : invOf R v ≠ v) : R v (invOf R v) := by
  classical
  by_cases he : ∃ w, R v w
  · unfold invOf; simp only [dif_pos he]; exact he.choose_spec
  · exact absurd (invOf_fix he) h

theorem invOf_invol {α : Type*} {R : α → α → Prop} (hs : ∀ v w, R v w → R w v)
    (hf : ∀ v w w', R v w → R v w' → w = w') (v : α) : invOf R (invOf R v) = v := by
  classical
  by_cases he : ∃ w, R v w
  · obtain ⟨w, hw⟩ := he
    rw [invOf_eq hf hw, invOf_eq hf (hs _ _ hw)]
  · rw [invOf_fix he, invOf_fix he]

variable {m : ℕ}

def NuAll (v w : Cd m) : Prop := (∃ a, NuR a v w) ∨ (∃ a, NuR a w v)

theorem NuAll.symm {v w : Cd m} (h : NuAll v w) : NuAll w v := Or.symm h

theorem ex_X0_Y0 {a b : ℕ} {v : Cd m} (h1 : IsX0 a v.1) (h2 : IsY0 b v.1) : False := by
  have := h1.card_As; have := h2.card_As; have := h1.ha; have := h2.ha; have := h1.hm
  have hb : a = b := by omega
  subst hb
  have hz := h2.hp ⟨m - a - 2, by omega⟩ rfl
  rw [h1.hp ⟨m - a - 2, by omega⟩ rfl] at hz
  cases hz

theorem nuAll_fun {v w w' : Cd m} (h : NuAll v w) (h' : NuAll v w') : w = w' := by
  rcases h with ⟨a, h⟩ | ⟨a, h⟩ <;> rcases h' with ⟨b, h'⟩ | ⟨b, h'⟩
  · exact h.unique_r h'
  · exact (ex_X0_Y0 h.1 h'.2.1).elim
  · exact (ex_X0_Y0 h'.1 h.2.1).elim
  · exact h.unique_l h'

noncomputable def nuF (m : ℕ) : Cd m → Cd m := invOf NuAll

theorem nuF_invol (v : Cd m) : nuF m (nuF m v) = v :=
  invOf_invol (R := @NuAll m) (fun _ _ h => NuAll.symm h) (fun _ _ _ h h' => nuAll_fun h h') v

noncomputable def nuP (m : ℕ) : Perm (Cd m) :=
  ⟨nuF m, nuF m, fun v => nuF_invol v, fun v => nuF_invol v⟩

theorem nuP_apply (v : Cd m) : nuP m v = nuF m v := rfl

theorem nuP_eq {v w : Cd m} (h : NuAll v w) : nuP m v = w :=
  invOf_eq (R := @NuAll m) (fun _ _ _ h h' => nuAll_fun h h') h

theorem nuP_moved {v : Cd m} (h : nuP m v ≠ v) :
    (∃ a, IsX0 a v.1) ∨ (∃ a, IsY0 a v.1) := by
  rcases invOf_rel (R := NuAll) h with ⟨a, h⟩ | ⟨a, h⟩
  · exact Or.inl ⟨a, h.1⟩
  · exact Or.inr ⟨a, h.2.1⟩

/-! ### the block cycles keep `B` and the values on `B` up to one global sign -/

/-- `w` lies in the block of `v`, possibly negated -/
def SameBlk (v w : Cd m) : Prop :=
  1 ≤ (As v.1).card ∧ (As w.1).card = (As v.1).card ∧ Bs w.1 = Bs v.1 ∧
    ((∀ i ∈ Bs v.1, w.1 i = v.1 i) ∨ (∀ i ∈ Bs v.1, w.1 i = (v.1 i).neg))

section blk
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ}
  (hρ : ∀ a, 1 ≤ a → 2 * a + 1 ≤ m → RuleOK (ρ a) a) (hm : 2 ≤ m)
include hρ hm

theorem sameBlk_step {v w : Cd m} (h : SameBlk v w) : SameBlk v (sgb hρ hm w) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hw0 : (As w.1).card ≠ 0 := by omega
  have hsg : (sgb hρ hm w).1 = blkF ρ w.1 := by rw [sgb_apply]; unfold sgF; rw [if_neg hw0]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [sgb_apply, card_As_sgF hρ hm, h2]
  · rw [hsg, Bs_blkF hρ, h3]
  · have hB : ∀ i ∈ Bs v.1, (sgb hρ hm w).1 i = (w.1 i).neg := by
      intro i hi; rw [hsg, blkF_B hρ _ _ (mem_Bs.1 (h3 ▸ hi))]
    rcases h4 with h4 | h4
    · exact Or.inr fun i hi => by rw [hB i hi, h4 i hi]
    · exact Or.inl fun i hi => by rw [hB i hi, h4 i hi, Val.neg_neg]

theorem sameBlk_pow {v : Cd m} (hv : 1 ≤ (As v.1).card) (k : ℕ) : SameBlk v ((sgb hρ hm ^ k) v) := by
  induction k with
  | zero => exact ⟨hv, rfl, rfl, Or.inl fun _ _ => rfl⟩
  | succ k ih => rw [pow_succ', Perm.mul_apply]; exact sameBlk_step hρ hm ih

theorem sameBlk_of_cycle {v w : Cd m} (hv : 1 ≤ (As v.1).card) (h : (sgb hρ hm).SameCycle v w) :
    SameBlk v w := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [← hk]; exact sameBlk_pow hρ hm hv k

end blk

theorem IsX0.lev1 {a : ℕ} {v : Fin m → Val} (h : IsX0 a v) : 1 ≤ (As v).card := by
  have := h.ha; rw [h.card_As]; omega
theorem IsY0.lev1 {a : ℕ} {v : Fin m → Val} (h : IsY0 a v) : 1 ≤ (As v).card := by
  have := h.ha; rw [h.card_As]; omega

theorem IsX0.eq_of_blk {a b : ℕ} {v w : Cd m} (hv : IsX0 a v.1) (hw : IsX0 b w.1) (h : SameBlk v w) :
    v = w := by
  obtain ⟨-, h2, h3, h4⟩ := h
  have := hv.card_As; have := hw.card_As; have := hv.ha; have := hw.ha; have := hv.hm
  have hab : a = b := by omega
  subst hab
  have hval : ∀ i ∈ Bs v.1, w.1 i = v.1 i := by
    rcases h4 with h4 | h4
    · exact h4
    · exfalso
      have hp : (⟨m - a - 2, by omega⟩ : Fin m) ∈ Bs v.1 := by
        rw [mem_Bs, hv.hp _ rfl]; exact Or.inl rfl
      have := h4 _ hp
      rw [hv.hp _ rfl, hw.hp _ rfl] at this; cases this
  apply Subtype.ext
  refine code_ext h3.symm (fun i hi => (hval i hi).symm) ?_
  ext i; rw [hv.mem_As, hw.mem_As]

theorem IsY0.eq_of_blk {a b : ℕ} {v w : Cd m} (hv : IsY0 a v.1) (hw : IsY0 b w.1) (h : SameBlk v w) :
    v = w := by
  obtain ⟨-, h2, h3, h4⟩ := h
  have := hv.card_As; have := hw.card_As; have := hv.ha; have := hw.ha; have := hv.hm
  have hab : a = b := by omega
  subst hab
  have hval : ∀ i ∈ Bs v.1, w.1 i = v.1 i := by
    rcases h4 with h4 | h4
    · exact h4
    · exfalso
      have hp : (⟨m - a - 1, by omega⟩ : Fin m) ∈ Bs v.1 := by
        rw [mem_Bs, hv.hω _ rfl]; exact sv_isB _
      have := h4 _ hp
      rw [hv.hω _ rfl, hw.hω _ rfl] at this
      generalize soB m a = b at this
      cases b <;> cases this
  apply Subtype.ext
  refine code_ext h3.symm (fun i hi => (hval i hi).symm) ?_
  ext i; rw [hv.mem_As, hw.mem_As]

theorem ex_X0_Y0_blk {a b : ℕ} {v w : Cd m} (hv : IsX0 a v.1) (hw : IsY0 b w.1) (h : SameBlk v w) :
    False := by
  obtain ⟨-, h2, h3, -⟩ := h
  have := hv.card_As; have := hw.card_As; have := hv.ha; have := hw.ha; have := hv.hm
  have hab : a = b := by omega
  subst hab
  have hp : (⟨m - a - 2, by omega⟩ : Fin m) ∈ Bs v.1 := by
    rw [mem_Bs, hv.hp _ rfl]; exact Or.inl rfl
  rw [← h3, mem_Bs, hw.hp _ rfl] at hp
  exact not_isB_z hp

theorem nu_hone {ρ : ℕ → Bool → Finset ℕ → Finset ℕ}
    (hρ : ∀ a, 1 ≤ a → 2 * a + 1 ≤ m → RuleOK (ρ a) a) (hm : 2 ≤ m) (x z : Cd m)
    (hx : nuP m x ≠ x) (hz : nuP m z ≠ z) (h : (sgb hρ hm).SameCycle x z) : x = z := by
  rcases nuP_moved hx with ⟨a, hxa⟩ | ⟨a, hxa⟩ <;> rcases nuP_moved hz with ⟨b, hzb⟩ | ⟨b, hzb⟩
  · exact hxa.eq_of_blk hzb (sameBlk_of_cycle hρ hm hxa.lev1 h)
  · exact (ex_X0_Y0_blk hxa hzb (sameBlk_of_cycle hρ hm hxa.lev1 h)).elim
  · exact (ex_X0_Y0_blk hzb hxa (sameBlk_of_cycle hρ hm hzb.lev1 h.symm)).elim
  · exact hxa.eq_of_blk hzb (sameBlk_of_cycle hρ hm hxa.lev1 h)

end H3


-- ===== H3Iter.lean =====

/-! Iterating the block step: `B` fixed, signs alternate, `A` follows the local rule. -/

namespace H3

open Finset Equiv

variable {m : ℕ}

/-- the local orbit: the selector flips at every step -/
def Lit (ρ : Bool → Finset ℕ → Finset ℕ) : Bool → ℕ → Finset ℕ → Finset ℕ
  | _, 0, S => S
  | b, k + 1, S => Lit ρ (!b) k (ρ b S)

theorem Lit_const {ρ : Bool → Finset ℕ → Finset ℕ} (h : ∀ b, ρ b = ρ true) (b : Bool) (k : ℕ)
    (S : Finset ℕ) : Lit ρ b k S = (ρ true)^[k] S := by
  induction k generalizing b S with
  | zero => rfl
  | succ k ih => rw [Lit, ih, h b, Function.iterate_succ_apply]

/-- `x` negated `k` times -/
def negk (k : ℕ) (x : Val) : Val := if k % 2 = 0 then x else x.neg

theorem negk_succ (k : ℕ) (x : Val) : negk (k + 1) x = negk k x.neg := by
  unfold negk
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h' : (k + 1) % 2 = 1 := by omega
    rw [h', h]; simp
  · have h' : (k + 1) % 2 = 0 := by omega
    rw [h', h]; simp [Val.neg_neg]

theorem fsg_neg {v w : Fin m → Val} (hB : Bs w = Bs v) (hn : (Bs v).Nonempty)
    (h : ∀ i ∈ Bs v, w i = (v i).neg) : fsg w = !fsg v := by
  have hn' : (Bs w).Nonempty := hB ▸ hn
  unfold fsg; rw [dif_pos hn, dif_pos hn']
  have : (Bs w).min' hn' = (Bs v).min' hn := by congr 1
  rw [this, h _ ((Bs v).min'_mem hn)]
  have hb := mem_Bs.1 ((Bs v).min'_mem hn)
  rcases hb with hb | hb <;> rw [hb] <;> rfl

theorem lsg_neg {v w : Fin m → Val} (hB : Bs w = Bs v) (hn : (Bs v).Nonempty)
    (h : ∀ i ∈ Bs v, w i = (v i).neg) : lsg w = !lsg v := by
  have hn' : (Bs w).Nonempty := hB ▸ hn
  unfold lsg; rw [dif_pos hn, dif_pos hn']
  have : (Bs w).max' hn' = (Bs v).max' hn := by congr 1
  rw [this, h _ ((Bs v).max'_mem hn)]
  have hb := mem_Bs.1 ((Bs v).max'_mem hn)
  rcases hb with hb | hb <;> rw [hb] <;> rfl

section
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ}
  (hρ : ∀ a, 1 ≤ a → 2 * a + 1 ≤ m → RuleOK (ρ a) a) (hm : 2 ≤ m)
include hρ hm

theorem sgb_blkF (v : Cd m) (hl : 1 ≤ (As v.1).card) : (sgb hρ hm v).1 = blkF ρ v.1 := by
  rw [sgb_apply]; unfold sgF; rw [if_neg (by omega)]

theorem step_facts (v : Cd m) (hl : 1 ≤ (As v.1).card) :
    Bs (sgb hρ hm v).1 = Bs v.1 ∧ (∀ i ∈ Bs v.1, (sgb hρ hm v).1 i = (v.1 i).neg) ∧
    Us (sgb hρ hm v).1 = Us v.1 ∧ (As (sgb hρ hm v).1).card = (As v.1).card ∧
    pull (Us v.1) (As (sgb hρ hm v).1) = ρ (As v.1).card (fsg v.1) (pull (Us v.1) (As v.1)) := by
  have hs := sgb_blkF hρ hm v hl
  have hB : Bs (sgb hρ hm v).1 = Bs v.1 := by rw [hs, Bs_blkF hρ]
  have hU : Us (sgb hρ hm v).1 = Us v.1 := by
    ext i; rw [mem_Us, mem_Us, ← mem_Bs, ← mem_Bs, hB]
  refine ⟨hB, fun i hi => by rw [hs, blkF_B hρ _ _ (mem_Bs.1 hi)], hU, ?_, ?_⟩
  · rw [sgb_apply, card_As_sgF hρ hm]
  · rw [hs, As_blkF hρ v hl, newA]
    have hok := (hρ _ hl (by have := card_Us_le v.1; have := card_Us_eq v; omega) (fsg v.1)).1 _
      (pull_mem_V v)
    rw [pull_push]
    rw [card_Us_eq]; exact (mem_V.1 hok.1).1

/-- the block orbit -/
theorem iter_facts (k : ℕ) (v : Cd m) (hl : 1 ≤ (As v.1).card)
    (hsel : (Bs v.1).Nonempty ∨ ∀ b, ρ (As v.1).card b = ρ (As v.1).card true) :
    Bs ((sgb hρ hm ^ k) v).1 = Bs v.1 ∧ (∀ i ∈ Bs v.1, ((sgb hρ hm ^ k) v).1 i = negk k (v.1 i)) ∧
    Us ((sgb hρ hm ^ k) v).1 = Us v.1 ∧ (As ((sgb hρ hm ^ k) v).1).card = (As v.1).card ∧
    pull (Us v.1) (As ((sgb hρ hm ^ k) v).1) =
      Lit (ρ (As v.1).card) (fsg v.1) k (pull (Us v.1) (As v.1)) := by
  induction k generalizing v with
  | zero =>
    refine ⟨rfl, fun i _ => ?_, rfl, rfl, rfl⟩
    simp [negk]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := step_facts hρ hm v hl
    have hl' : 1 ≤ (As (sgb hρ hm v).1).card := by rw [h4]; exact hl
    have hsel' : (Bs (sgb hρ hm v).1).Nonempty ∨
        ∀ b, ρ (As (sgb hρ hm v).1).card b = ρ (As (sgb hρ hm v).1).card true := by
      rw [h1, h4]; exact hsel
    obtain ⟨g1, g2, g3, g4, g5⟩ := ih (sgb hρ hm v) hl' hsel'
    rw [pow_succ, Perm.mul_apply]
    refine ⟨by rw [g1, h1], fun i hi => ?_, by rw [g3, h3], by rw [g4, h4], ?_⟩
    · rw [g2 i (h1 ▸ hi), h2 i hi, negk_succ]
    · rw [← h3, g5, h3, h4, h5, Lit]
      rcases hsel with hn | hc
      · rw [fsg_neg h1 hn h2]
      · rw [Lit_const hc, Lit_const hc]

end

end H3


-- ===== H3Lev0.lean =====

/-! Level 0 is connected by the rotation and the flips at zero position 0. -/

namespace H3

open Finset Equiv Relation

variable {m : ℕ}

/-- connectivity by block steps and crossed pairs -/
def Conn {α : Type*} (σ : Perm α) (μ : α → α) : α → α → Prop :=
  EqvGen fun u v => v = σ u ∨ v = μ u

theorem conn_pow {α : Type*} (σ : Perm α) (μ : α → α) (k : ℕ) (v : α) : Conn σ μ v ((σ ^ k) v) := by
  induction k with
  | zero => exact EqvGen.refl _
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact EqvGen.trans _ _ _ ih (EqvGen.rel _ _ (Or.inl rfl))

theorem conn_mu {α : Type*} (σ : Perm α) (μ : α → α) (v : α) : Conn σ μ v (μ v) :=
  EqvGen.rel _ _ (Or.inr rfl)

/-! ### arithmetic of the cyclic positions -/

/-- cyclic successor of a position value -/
def sc (m z : ℕ) : ℕ := if z + 1 = m then 0 else z + 1

/-- the position of the `j`-th letter after the zero `z` -/
def posv (m z j : ℕ) : ℕ := if z + 1 + j % (m - 1) < m then z + 1 + j % (m - 1) else z + 1 + j % (m - 1) - m

theorem mod_succ' {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (j + 1) % n = if j % n + 1 = n then 0 else j % n + 1 := by
  have h1 := Nat.mod_lt j hn
  rcases Nat.lt_or_ge 1 n with h2 | h2
  · rw [Nat.add_mod, Nat.mod_eq_of_lt h2]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  · have : n = 1 := by omega
    subst this; simp [Nat.mod_one]

theorem posv_lt (hm : 2 ≤ m) (z j : ℕ) (hz : z < m) : posv m z j < m := by
  have := Nat.mod_lt j (show 0 < m - 1 by omega)
  unfold posv; split_ifs <;> omega

theorem posv_ne {z : ℕ} (hm : 2 ≤ m) (hz : z < m) (j : ℕ) : posv m z j ≠ z := by
  have := Nat.mod_lt j (show 0 < m - 1 by omega)
  unfold posv; split_ifs <;> omega

theorem posv_mod (z j : ℕ) : posv m z (j % (m - 1)) = posv m z j := by
  unfold posv; rw [Nat.mod_mod]

theorem posv_rot {z : ℕ} (hm : 2 ≤ m) (hz : z < m) (j : ℕ) :
    posv m (sc m z) j = if j % (m - 1) + 2 = m then z else posv m z (j + 1) := by
  have h1 := Nat.mod_lt j (show 0 < m - 1 by omega)
  unfold posv sc
  rw [mod_succ' (show 0 < m - 1 by omega)]
  generalize j % (m - 1) = j' at h1 ⊢
  split_ifs <;> omega

theorem posv_ne_succ {z : ℕ} (hm : 2 ≤ m) (hz : z < m) (j : ℕ) (hj : j % (m - 1) + 2 ≠ m) :
    posv m z (j + 1) ≠ sc m z := by
  have h1 := Nat.mod_lt j (show 0 < m - 1 by omega)
  unfold posv sc
  rw [mod_succ' (show 0 < m - 1 by omega)]
  generalize j % (m - 1) = j' at h1 hj ⊢
  split_ifs <;> omega

theorem posv_succ_jump {z : ℕ} (hm : 2 ≤ m) (hz : z < m) (j : ℕ) (hj : j % (m - 1) + 2 = m) :
    posv m z (j + 1) = sc m z := by
  have h1 := Nat.mod_lt j (show 0 < m - 1 by omega)
  unfold posv sc
  rw [mod_succ' (show 0 < m - 1 by omega)]
  generalize j % (m - 1) = j' at h1 hj ⊢
  split_ifs <;> omega

theorem posv_surj {z i : ℕ} (hm : 2 ≤ m) (hz : z < m) (hi : i < m) (hne : i ≠ z) :
    ∃ j < m - 1, posv m z j = i := by
  refine ⟨if z < i then i - z - 1 else i + m - z - 1, by split_ifs <;> omega, ?_⟩
  unfold posv
  split_ifs with h h2 h2
  · rw [Nat.mod_eq_of_lt (by omega : i - z - 1 < m - 1)] at h2 ⊢; omega
  · rw [Nat.mod_eq_of_lt (by omega : i - z - 1 < m - 1)] at h2 ⊢; omega
  · rw [Nat.mod_eq_of_lt (by omega : i + m - z - 1 < m - 1)] at h2 ⊢; omega
  · rw [Nat.mod_eq_of_lt (by omega : i + m - z - 1 < m - 1)] at h2 ⊢; omega

theorem posv_zero (hm : 2 ≤ m) (j : ℕ) (hj : j < m - 1) : posv m 0 j = j + 1 := by
  unfold posv; rw [Nat.mod_eq_of_lt hj]; split_ifs <;> omega

/-! ### the word of a level-0 vertex -/

/-- the letters read cyclically after the zero -/
def enc (hm : 2 ≤ m) (v : Cd m) (j : ℕ) : Val := v.1 ⟨posv m (zp v).1 j, posv_lt hm _ _ (zp v).2⟩

theorem enc_mod (hm : 2 ≤ m) (v : Cd m) (j : ℕ) : enc hm v (j % (m - 1)) = enc hm v j := by
  exact congrArg v.1 (Fin.ext (posv_mod _ _))

theorem enc_ext (hm : 2 ≤ m) {v w : Cd m} (hv : (As v.1).card = 0) (hw : (As w.1).card = 0)
    (hz : zp v = zp w) (h : ∀ j < m - 1, enc hm v j = enc hm w j) : v = w := by
  apply Subtype.ext; funext i
  by_cases hi : i = zp v
  · rw [hi, zp_val v hv, hz, zp_val w hw]
  · obtain ⟨j, hj, hji⟩ := posv_surj hm (zp v).2 i.2 (fun h' => hi (Fin.ext h'))
    have e1 : v.1 i = enc hm v j := congrArg v.1 (Fin.ext hji.symm)
    have e2 : w.1 i = enc hm w j := congrArg w.1 (Fin.ext (show i.1 = posv m (zp w).1 j by rw [← hz]; exact hji.symm))
    rw [e1, e2, h j hj]

section
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ}
  (hρ : ∀ a, 1 ≤ a → 2 * a + 1 ≤ m → RuleOK (ρ a) a) (hm : 2 ≤ m)
include hρ hm

theorem rot_lev (v : Cd m) (h0 : (As v.1).card = 0) : (As (sgb hρ hm v).1).card = 0 := by
  rw [sgb_apply, card_As_sgF hρ hm, h0]

theorem rot_apply (v : Cd m) (h0 : (As v.1).card = 0) (i : Fin m) : (sgb hρ hm v).1 i = rotF v i := by
  rw [sgb_apply]; unfold sgF; rw [if_pos h0]

theorem rot_zp (v : Cd m) (h0 : (As v.1).card = 0) : (zp (sgb hρ hm v)).1 = sc m (zp v).1 := by
  have h1 := zp_eq (rot_lev hρ hm v h0) (j := nx (zp v)) (by rw [rot_apply hρ hm v h0, rotF_nx hm v h0])
  rw [h1, nx_val]; rfl

theorem rot_enc (v : Cd m) (h0 : (As v.1).card = 0) (j : ℕ) :
    enc hm (sgb hρ hm v) j = (enc hm v (j + 1)).neg := by
  unfold enc
  rw [rot_apply hρ hm v h0]
  have hz := (zp v).2
  have hnx : (nx (zp v)).1 = sc m (zp v).1 := by rw [nx_val]; rfl
  simp only [rot_zp hρ hm v h0, posv_rot hm hz]
  unfold rotF
  by_cases hj : j % (m - 1) + 2 = m
  · simp only [hj, if_true]
    exact congrArg (fun i => (v.1 i).neg) (Fin.ext (show (nx (zp v)).1 = posv m (zp v).1 (j + 1) by rw [hnx, posv_succ_jump hm hz j hj]))
  · simp only [hj, if_false]
    rw [if_neg (fun h => posv_ne hm hz _ (congrArg Fin.val h)),
      if_neg (fun h => posv_ne_succ hm hz j hj (by rw [← hnx]; exact congrArg Fin.val h))]

theorem rot_pow (k : ℕ) (v : Cd m) (h0 : (As v.1).card = 0) :
    (As ((sgb hρ hm ^ k) v).1).card = 0 ∧ (zp ((sgb hρ hm ^ k) v)).1 = ((zp v).1 + k) % m ∧
    ∀ j, enc hm ((sgb hρ hm ^ k) v) j = negk k (enc hm v (j + k)) := by
  induction k generalizing v with
  | zero =>
    refine ⟨h0, by simp [Nat.mod_eq_of_lt (zp v).2], fun j => by simp [negk]⟩
  | succ k ih =>
    obtain ⟨g1, g2, g3⟩ := ih (sgb hρ hm v) (rot_lev hρ hm v h0)
    rw [pow_succ, Perm.mul_apply]
    refine ⟨g1, ?_, fun j => ?_⟩
    · rw [g2, rot_zp hρ hm v h0]
      have hz := (zp v).2
      unfold sc
      split_ifs with h
      · rw [show (zp v).1 + (k + 1) = m + k by omega, Nat.add_mod_left, zero_add]
      · rw [show (zp v).1 + 1 + k = (zp v).1 + (k + 1) by omega]
    · rw [g3, rot_enc hρ hm v h0, negk_succ, show j + k + 1 = j + (k + 1) by omega]

end

theorem negk_neg (k : ℕ) (x : Val) : negk k x.neg = (negk k x).neg := by
  unfold negk; split_ifs <;> rfl

theorem mod_lt2 {x n : ℕ} (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem mod_md (hm : 2 ≤ m) (j d : ℕ) : (j + m * d) % (m - 1) = (j + d) % (m - 1) := by
  have : j + m * d = (j + d) + (m - 1) * d := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [this, Nat.add_mul_mod_self_left]

/-- negate one coordinate -/
def negAt (v : Cd m) (i : Fin m) : Cd m :=
  ⟨fun k => if k = i then (v.1 k).neg else v.1 k, by
    have : ∀ k, (if k = i then (v.1 k).neg else v.1 k).wt = (v.1 k).wt := fun k => by
      split_ifs <;> simp [Val.wt_neg]
    simp only [this]; exact v.2⟩

theorem negAt_apply (v : Cd m) (i k : Fin m) :
    (negAt v i).1 k = if k = i then (v.1 k).neg else v.1 k := rfl

theorem As_negAt (v : Cd m) {i : Fin m} (hi : (v.1 i).isB) : As (negAt v i).1 = As v.1 := by
  ext k; rw [mem_As, mem_As, negAt_apply]
  split_ifs with h
  · subst h
    constructor
    · intro h'; rcases hi with hi | hi <;> rw [hi] at h' <;> cases h'
    · intro h'; rw [h'] at hi; exact absurd hi not_isB_t
  · rfl

theorem isB_ne_neg {x y : Val} (hx : x.isB) (hy : y.isB) (h : x ≠ y) : y = x.neg := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact absurd rfl h | rfl

section
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ}
  (hρ : ∀ a, 1 ≤ a → 2 * a + 1 ≤ m → RuleOK (ρ a) a) (hm : 2 ≤ m) (hm4 : 4 ≤ m)
  {μ : Cd m → Cd m} (hflip : ∀ v w, FlipR v w → μ v = w)
include hρ hm hm4 hflip

theorem isF_of (v : Cd m) (h0 : (As v.1).card = 0) (hz : (zp v).1 = 0) : IsF v.1 where
  hm := hm4
  h0 := fun i hi => by rw [show i = zp v from Fin.ext (by rw [hi, hz])]; exact zp_val v h0
  hB := fun i hi => isB_lev0 v h0 (fun h => hi (by rw [h, hz]))

theorem enc_isB (v : Cd m) (h0 : (As v.1).card = 0) (j : ℕ) : (enc hm v j).isB :=
  isB_lev0 v h0 (fun h => posv_ne hm (zp v).2 j (congrArg Fin.val h))

theorem lev0_flip_d {v w : Cd m} (hv : (As v.1).card = 0) (hw : (As w.1).card = 0)
    (hzv : (zp v).1 = 0) (hzw : (zp w).1 = 0) {d : ℕ} (hd : d < m - 1)
    (h1 : enc hm w d = (enc hm v d).neg) (h2 : ∀ j < m - 1, j ≠ d → enc hm w j = enc hm v j) :
    Conn (sgb hρ hm) μ v w := by
  obtain ⟨v1, v2, v3⟩ := rot_pow hρ hm (m * d) v hv
  obtain ⟨w1, w2, w3⟩ := rot_pow hρ hm (m * d) w hw
  set v' := (sgb hρ hm ^ (m * d)) v
  set w' := (sgb hρ hm ^ (m * d)) w
  have hz' : (zp v').1 = 0 := by rw [v2, hzv, zero_add, Nat.mul_mod_right]
  have hzw' : (zp w').1 = 0 := by rw [w2, hzw, zero_add, Nat.mul_mod_right]
  have hpos : ∀ x : Cd m, (zp x).1 = 0 → ∀ i : Fin m, i.1 ≠ 0 → x.1 i = enc hm x (i.1 - 1) := by
    intro x hx i hi
    unfold enc
    exact congrArg x.1 (Fin.ext (show i.1 = posv m (zp x).1 (i.1 - 1) by
      rw [hx, posv_zero hm _ (by omega)]; omega))
  have hfl : FlipR v' w' := by
    refine ⟨isF_of hρ hm hm4 hflip v' v1 hz', isF_of hρ hm hm4 hflip w' w1 hzw', fun i hi => ?_,
      fun i hi => ?_⟩
    · rw [hpos v' hz' i (by omega), hpos w' hzw' i (by omega), hi, v3, w3, ← enc_mod, ← enc_mod hm v,
        mod_md hm, show 1 - 1 + d = d by omega, Nat.mod_eq_of_lt hd, h1, negk_neg]
    · by_cases hi0 : i.1 = 0
      · have e1 : i = zp v' := Fin.ext (by rw [hi0, hz'])
        have e2 : i = zp w' := Fin.ext (by rw [hi0, hzw'])
        rw [e2, zp_val _ w1, ← e2, e1, zp_val _ v1]
      rw [hpos v' hz' i hi0, hpos w' hzw' i hi0, v3, w3, ← enc_mod hm w, ← enc_mod hm v, mod_md hm]
      have hlt := Nat.mod_lt (i.1 - 1 + d) (show 0 < m - 1 by omega)
      rw [h2 _ hlt]
      rw [mod_lt2 (by omega)]; split_ifs <;> omega
  have hmu : μ v' = w' := hflip _ _ hfl
  have hc : Conn (sgb hρ hm) μ v' w' := by rw [← hmu]; exact conn_mu _ _ v'
  exact EqvGen.trans _ _ _ (conn_pow _ _ _ v)
    (EqvGen.trans _ _ _ hc (EqvGen.symm _ _ (conn_pow _ _ _ w)))

theorem lev0_agree (n : ℕ) : ∀ v w : Cd m, (As v.1).card = 0 → (As w.1).card = 0 →
    (zp v).1 = 0 → (zp w).1 = 0 → (∀ j, n ≤ j → j < m - 1 → enc hm v j = enc hm w j) →
    Conn (sgb hρ hm) μ v w := by
  induction n with
  | zero =>
    intro v w hv hw hzv hzw h
    rw [enc_ext hm hv hw (Fin.ext (by rw [hzv, hzw])) (fun j hj => h j (Nat.zero_le _) hj)]
    exact EqvGen.refl _
  | succ n ih =>
    intro v w hv hw hzv hzw h
    by_cases hn : n < m - 1
    swap
    · exact ih v w hv hw hzv hzw fun j _ hj => h j (by omega) hj
    by_cases he : enc hm v n = enc hm w n
    · exact ih v w hv hw hzv hzw fun j hj hj' => by
        rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · exact he
        · exact h j hj hj'
    let i : Fin m := ⟨n + 1, by omega⟩
    have hiB : (v.1 i).isB := isB_lev0 v hv (fun h' => by
      have := congrArg Fin.val h'; simp only [i] at this; omega)
    let u := negAt v i
    have hu : (As u.1).card = 0 := by rw [As_negAt v hiB, hv]
    have hzu : (zp u).1 = 0 := by
      have : u.1 ⟨0, by omega⟩ = .z := by
        rw [negAt_apply, if_neg (by simp [i, Fin.ext_iff]),
          show (⟨0, by omega⟩ : Fin m) = zp v from Fin.ext (by rw [hzv]), zp_val v hv]
      rw [zp_eq hu this]
    have hencu : ∀ j < m - 1, enc hm u j = if j = n then (enc hm v j).neg else enc hm v j := by
      intro j hj
      unfold enc
      have hp1 : posv m (zp u).1 j = j + 1 := by rw [hzu, posv_zero hm j hj]
      have hp2 : posv m (zp v).1 j = j + 1 := by rw [hzv, posv_zero hm j hj]
      have ex : ∀ x : Cd m, ∀ h1 h2, x.1 ⟨posv m (zp u).1 j, h1⟩ = x.1 ⟨posv m (zp v).1 j, h2⟩ :=
        fun x h1 h2 => congrArg x.1 (Fin.ext (show posv m (zp u).1 j = posv m (zp v).1 j by
          rw [hp1, hp2]))
      rw [ex u, negAt_apply]
      split_ifs with h3 h4 h4
      · rfl
      · exfalso; apply h4; have := congrArg Fin.val h3; simp only [i] at this; omega
      · exfalso; apply h3; apply Fin.ext; simp only [i]; omega
      · rfl
    have hvu : Conn (sgb hρ hm) μ v u := by
      refine lev0_flip_d hρ hm hm4 hflip hv hu hzv hzu hn ?_ fun j hj hjn => ?_
      · rw [hencu n hn, if_pos rfl]
      · rw [hencu j hj, if_neg hjn]
    refine EqvGen.trans _ _ _ hvu (ih u w hu hw hzu hzw fun j hj hj' => ?_)
    rw [hencu j hj']
    split_ifs with hjn
    · subst hjn
      exact (isB_ne_neg (enc_isB hρ hm hm4 hflip v hv _) (enc_isB hρ hm hm4 hflip w hw _) he).symm
    · exact h j (by omega) hj'

/-- level 0 is connected -/
theorem lev0_conn {v w : Cd m} (hv : (As v.1).card = 0) (hw : (As w.1).card = 0) :
    Conn (sgb hρ hm) μ v w := by
  obtain ⟨v1, v2, -⟩ := rot_pow hρ hm (m - (zp v).1) v hv
  obtain ⟨w1, w2, -⟩ := rot_pow hρ hm (m - (zp w).1) w hw
  have hzv := (zp v).2; have hzw := (zp w).2
  refine EqvGen.trans _ _ _ (conn_pow _ _ (m - (zp v).1) v) (EqvGen.trans _
    ((sgb hρ hm ^ (m - (zp w).1)) w) _ ?_ (EqvGen.symm _ _ (conn_pow _ _ _ w)))
  refine lev0_agree hρ hm hm4 hflip (m - 1) _ _ v1 w1 ?_ ?_ fun j _ hj => by omega
  · rw [v2, show (zp v).1 + (m - (zp v).1) = m by omega, Nat.mod_self]
  · rw [w2, show (zp w).1 + (m - (zp w).1) = m by omega, Nat.mod_self]

end

end H3


-- ===== H3Desc.lean =====

/-! Tools for the descent: the potential of `U`, terminal sets, intervals, signs along a block. -/

namespace H3

open Finset Equiv Relation

variable {m : ℕ}

/-- potential: total distance of `U` from the top -/
def Phi (U : Finset (Fin m)) : ℕ := ∑ x ∈ U, (m - 1 - x.1)

theorem Phi_swap {U : Finset (Fin m)} {u : Fin m} (hu : u ∈ U) (hlt : u.1 + 1 < m) (hnx : nx u ∉ U) :
    Phi (U.image (Equiv.swap u (nx u))) + 1 = Phi U := by
  unfold Phi
  rw [sum_image (fun x _ y _ h => (Equiv.swap u (nx u)).injective h)]
  rw [← add_sum_erase _ _ hu, ← add_sum_erase _ _ hu]
  have hv := nx_val_of_lt hlt
  have hrest : ∑ x ∈ U.erase u, (m - 1 - (Equiv.swap u (nx u) x).1) = ∑ x ∈ U.erase u, (m - 1 - x.1) := by
    refine sum_congr rfl fun x hx => ?_
    have h1 := (mem_erase.1 hx).1
    have h2 : x ≠ nx u := fun h => hnx (h ▸ (mem_erase.1 hx).2)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [hrest, Equiv.swap_apply_left, hv]
  omega

/-- no movable element: `U` is an upper interval -/
theorem upper_of_no_mv {U : Finset (Fin m)} (h : ∀ u ∈ U, u.1 + 1 < m → nx u ∈ U) (x : Fin m)
    (hx : x ∈ U) (y : Fin m) (hxy : x ≤ y) : y ∈ U := by
  obtain ⟨d, hd⟩ : ∃ d, y.1 = x.1 + d := ⟨y.1 - x.1, by rw [Fin.le_def] at hxy; omega⟩
  induction d generalizing y with
  | zero => rw [show y = x from Fin.ext (by omega)]; exact hx
  | succ d ih =>
    have hy' : x.1 + d < m := by omega
    have := h ⟨x.1 + d, hy'⟩ (ih ⟨x.1 + d, hy'⟩ (by rw [Fin.le_def]; simp) rfl) (by simp; omega)
    rwa [show nx (⟨x.1 + d, hy'⟩ : Fin m) = y from Fin.ext (by rw [nx_val_of_lt (by simp; omega)]; simp; omega)] at this

theorem mem_of_no_mv {U : Finset (Fin m)} (hne : U.Nonempty) (h : ∀ u ∈ U, u.1 + 1 < m → nx u ∈ U)
    (x : Fin m) : x ∈ U ↔ m - U.card ≤ x.1 := by
  set x0 := U.min' hne
  have hup : ∀ y : Fin m, y ∈ U ↔ x0 ≤ y := fun y =>
    ⟨fun hy => U.min'_le y hy, fun hy => upper_of_no_mv h x0 (U.min'_mem hne) y hy⟩
  have hU : U = univ.filter fun y : Fin m => x0.1 ≤ y.1 := by
    ext y; rw [hup, mem_filter, Fin.le_def]; simp
  have hc : U.card = m - x0.1 := by
    rw [hU]
    have : (univ.filter fun y : Fin m => x0.1 ≤ y.1) = (Finset.Ici x0) := Finset.ext fun y => by simp only [mem_filter, mem_univ, true_and, Finset.mem_Ici, Fin.le_def]
    rw [this, Fin.card_Ici]
  rw [hup, Fin.le_def, hc]; have := x0.2; omega

/-- either a largest movable element exists, or `U` is an upper interval -/
theorem mv_or_top (U : Finset (Fin m)) (hne : U.Nonempty) :
    (∃ u, mvP U u) ∨ ∀ x : Fin m, x ∈ U ↔ m - U.card ≤ x.1 := by
  classical
  by_cases h : ∃ u ∈ U, u.1 + 1 < m ∧ nx u ∉ U
  · left
    let M := U.filter fun u => u.1 + 1 < m ∧ nx u ∉ U
    have hM : M.Nonempty := by obtain ⟨u, hu, h1⟩ := h; exact ⟨u, mem_filter.2 ⟨hu, h1⟩⟩
    have hmem := mem_filter.1 (M.max'_mem hM)
    exact ⟨M.max' hM, hmem.1, hmem.2.1, hmem.2.2, fun x hx h1 h2 => M.le_max' x (mem_filter.2 ⟨hx, h1, h2⟩)⟩
  · right
    push_neg at h
    exact mem_of_no_mv hne h

/-- ranks in an upper interval -/
theorem rk_top {U : Finset (Fin m)} {L : ℕ} (hU : ∀ x : Fin m, x ∈ U ↔ L ≤ x.1) {x : Fin m} (hx : L ≤ x.1) :
    rk U x = x.1 - L := by
  unfold rk
  have : U.filter (· < x) = (univ.filter fun y : Fin m => L ≤ y.1 ∧ y.1 < x.1) := by
    ext y; rw [mem_filter, mem_filter, hU, Fin.lt_def]; simp
  rw [this]
  have : (univ.filter fun y : Fin m => L ≤ y.1 ∧ y.1 < x.1) =
      (range (x.1 - L)).attach.image fun k => (⟨L + k.1, by have := mem_range.1 k.2; omega⟩ : Fin m) := by
    ext y; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
    constructor
    · intro hy; exact ⟨⟨y.1 - L, mem_range.2 (by omega)⟩, Fin.ext (by simp; omega)⟩
    · rintro ⟨k, rfl⟩; have := mem_range.1 k.2; simp; omega
  rw [this, card_image_of_injective _ (fun a b h => Subtype.ext (by simpa using h)), card_attach, card_range]

theorem mem_push_top {U : Finset (Fin m)} {L : ℕ} (hU : ∀ x : Fin m, x ∈ U ↔ L ≤ x.1) (S : Finset ℕ)
    (x : Fin m) : x ∈ push U S ↔ L ≤ x.1 ∧ x.1 - L ∈ S := by
  rw [mem_push, hU]
  constructor
  · rintro ⟨h1, h2⟩; rw [rk_top hU h1] at h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; rw [← rk_top hU h1] at h2; exact ⟨h1, h2⟩

/-- the value of a code from `U` and `A` -/
theorem val_cases (v : Fin m → Val) (i : Fin m) :
    (i ∉ Us v ∧ (v i).isB) ∨ (i ∈ As v ∧ v i = .t) ∨ (i ∈ Us v ∧ i ∉ As v ∧ v i = .z) := by
  by_cases h1 : (v i).isB
  · exact Or.inl ⟨by rw [mem_Us]; simp [h1], h1⟩
  · right
    by_cases h2 : v i = .t
    · exact Or.inl ⟨mem_As.2 h2, h2⟩
    · refine Or.inr ⟨mem_Us.2 h1, fun h => h2 (mem_As.1 h), ?_⟩
      cases hv : v i <;> simp_all [Val.isB]

theorem val_z {v : Fin m → Val} {i : Fin m} (h1 : i ∈ Us v) (h2 : i ∉ As v) : v i = .z := by
  rcases val_cases v i with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
  · exact absurd h1 h
  · exact absurd h h2
  · exact h

/-- the selecting signs after `n` block steps -/
theorem lsg_negk {v w : Fin m → Val} (n : ℕ) (hB : Bs w = Bs v) (hn : (Bs v).Nonempty)
    (h : ∀ i ∈ Bs v, w i = negk n (v i)) : lsg w = if n % 2 = 0 then lsg v else !lsg v := by
  unfold negk at h
  split_ifs with hp
  · exact lsg_congr hB (fun i hi => by rw [h i (hB ▸ hi), if_pos hp])
  · exact lsg_neg hB hn (fun i hi => by rw [h i hi, if_neg hp])

theorem fsg_negk {v w : Fin m → Val} (n : ℕ) (hB : Bs w = Bs v) (hn : (Bs v).Nonempty)
    (h : ∀ i ∈ Bs v, w i = negk n (v i)) : fsg w = if n % 2 = 0 then fsg v else !fsg v := by
  unfold negk at h
  split_ifs with hp
  · exact fsg_congr hB (fun i hi => by rw [h i (hB ▸ hi), if_pos hp])
  · exact fsg_neg hB hn (fun i hi => by rw [h i hi, if_neg hp])

/-- `fsg` from the value at position 0 -/
theorem fsg_of_zero {v : Fin m → Val} (h0 : 0 < m) (hB : (v ⟨0, h0⟩).isB) : fsg v = decide (v ⟨0, h0⟩ = .p) := by
  have hn : (Bs v).Nonempty := ⟨_, mem_Bs.2 hB⟩
  unfold fsg; rw [dif_pos hn]
  have : (Bs v).min' hn = ⟨0, h0⟩ :=
    le_antisymm ((Bs v).min'_le _ (mem_Bs.2 hB)) (by rw [Fin.le_def]; exact Nat.zero_le _)
  rw [this]

end H3


-- ===== H3Conn.lean =====

/-! Connectivity: every vertex reaches level 0 (links lower the potential, attachments lower
the level), and level 0 is connected. -/

namespace H3

open Finset Equiv Relation

variable {m : ℕ}

/-- what the local rules must provide: every target is reached, with prescribed parity for `a ≤ 3` -/
def LocReach (ρ : ℕ → Bool → Finset ℕ → Finset ℕ) (m : ℕ) : Prop :=
  ∀ a, 1 ≤ a → 2 * a + 1 ≤ m → ∀ (b : Bool) (S S' : Finset ℕ) (par : ℕ), S ∈ V a → S' ∈ V a →
    ∃ k, Lit (ρ a) b k S = S' ∧ (a ≤ 3 → k % 2 = par % 2)

theorem card_Bs_eq (v : Cd m) : (Bs v.1).card = m - (2 * (As v.1).card + 1) := by
  have := card_Us v.1; rw [card_Us_eq] at this; omega

theorem upd2_apply (v : Fin m → Val) (i j : ℕ) (x y : Val) (k : Fin m) :
    upd2 v i j x y k = if k.1 = i then x else if k.1 = j then y else v k := rfl

theorem sv_wt (b : Bool) : (sv b).wt = 1 := by cases b <;> rfl

section
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ} (hR : RuleFacts m ρ)
  (hsgn : ∀ a b, a ≠ 2 → ρ a b = ρ a true)
  {pick : ℕ → ℕ → ℕ → Bool × Finset ℕ} (hP : PickOK m ρ pick) (hm4 : 4 ≤ m) (hm5 : m ≠ 5)
  (hloc : LocReach ρ m)
include hR hsgn hm4 hm5 hloc

omit hm4 in
/-- the block orbit reaches every local configuration -/
theorem blk_reach (hm : 2 ≤ m) (v : Cd m) (hl : 1 ≤ (As v.1).card) {S : Finset ℕ}
    (hS : S ∈ V (As v.1).card) (par : ℕ) : ∃ k,
    Bs ((sgb hR.ok hm ^ k) v).1 = Bs v.1 ∧
    (∀ i ∈ Bs v.1, ((sgb hR.ok hm ^ k) v).1 i = negk k (v.1 i)) ∧
    Us ((sgb hR.ok hm ^ k) v).1 = Us v.1 ∧ (As ((sgb hR.ok hm ^ k) v).1).card = (As v.1).card ∧
    pull (Us v.1) (As ((sgb hR.ok hm ^ k) v).1) = S ∧ ((As v.1).card ≤ 3 → k % 2 = par % 2) := by
  have hm' : 2 * (As v.1).card + 1 ≤ m := by have := card_Bs_eq v; have := card_Us_le v.1; rw [card_Us_eq] at this; omega
  obtain ⟨k, hk1, hk2⟩ := hloc _ hl hm' (fsg v.1) _ S par (pull_mem_V v) hS
  have hsel : (Bs v.1).Nonempty ∨ ∀ b, ρ (As v.1).card b = ρ (As v.1).card true := by
    by_cases h2 : (As v.1).card = 2
    · left; rw [← card_pos, card_Bs_eq, h2]; omega
    · right; exact fun b => hsgn _ b h2
  obtain ⟨g1, g2, g3, g4, g5⟩ := iter_facts hR.ok hm k v hl hsel
  exact ⟨k, g1, g2, g3, g4, by rw [g5, hk1], hk2⟩

omit hloc hm5 hsgn hR in
/-- the level-1 attachment vertex `X` built from a `Y1` -/
theorem att1_exists {w : Cd m} (hw : IsY1 w.1) : ∃ X : Cd m, Att1R X w := by
  have := hw.hm
  have hwt : Val.p.wt + Val.p.wt = (w.1 ⟨m - 2, by omega⟩).wt + (w.1 ⟨m - 1, by omega⟩).wt := by
    rw [hw.h2 _ rfl, hw.h1 _ rfl]; rfl
  refine ⟨mkU2 w (m - 2) (m - 1) .p .p (by omega) (by omega) (by omega) hwt, ?_, hw, fun i hi => ?_⟩
  · exact { hm := hw.hm
            hD := fun i hi => by
              show (upd2 w.1 _ _ _ _ i).isB
              rw [upd2_apply, if_neg (by omega), if_neg (by omega)]; exact hw.hD i hi
            h3 := fun i hi => by
              show upd2 w.1 _ _ _ _ i = _
              rw [upd2_apply, if_neg (by omega), if_neg (by omega)]; exact hw.h3 i hi
            h2 := fun i hi => by
              show upd2 w.1 _ _ _ _ i = _
              rw [upd2_apply]; split_ifs <;> first | rfl | omega }
  · show upd2 w.1 _ _ _ _ i = _
    rw [upd2_apply, if_neg (by omega), if_neg (by omega)]

omit hloc hm5 hsgn hR in
/-- the level-`a` attachment vertex `x0` built from a `Yp` -/
theorem att_exists {a : ℕ} {w : Cd m} (hw : IsYp a w.1) : ∃ x : Cd m, AttR a x w := by
  have := hw.hm; have := hw.ha
  have hwt : Val.p.wt + (sv (soB m a)).wt =
      (w.1 ⟨m - a - 2, by omega⟩).wt + (w.1 ⟨m - a - 1, by omega⟩).wt := by
    rw [hw.hP _ (by simp only; omega) (by simp only; omega), hw.hQ _ (by simp only; omega), sv_wt]; rfl
  let x := mkU2 w (m - a - 2) (m - a - 1) .p (sv (soB m a)) (by omega) (by omega) (by omega) hwt
  have hx : ∀ i : Fin m, x.1 i = upd2 w.1 (m - a - 2) (m - a - 1) .p (sv (soB m a)) i := fun _ => rfl
  have hD : ∀ i : Fin m, i.1 < m - (2 * a + 1) → x.1 i = w.1 i := by
    intro i hi; rw [hx, upd2_apply, if_neg (by omega), if_neg (by omega)]
  refine ⟨x, ?_, hw, hD⟩
  exact { ha := hw.ha
          hm := hw.hm
          hD := fun i hi => by rw [hD i hi]; exact hw.hD i hi
          hP := fun i h1 h2 => by
            rw [hx, upd2_apply, if_neg (by omega), if_neg (by omega)]; exact hw.hP i h1 (by omega)
          hp := fun i hi => by rw [hx, upd2_apply, if_pos hi]
          hω := fun i hi => by rw [hx, upd2_apply, if_neg (by omega), if_pos hi]
          hQ := fun i hi => by
            rw [hx, upd2_apply, if_neg (by omega), if_neg (by omega)]; exact hw.hQ i (by omega)
          hs := fun h1 h2 => by
            have h0 : (w.1 ⟨0, by omega⟩).isB := hw.hD _ (by simp only; omega)
            have e := hD ⟨0, by omega⟩ (by simp only; omega)
            rw [fsg_of_zero (by omega) (e ▸ h0), e, ← fsg_of_zero (by omega) h0]
            exact hw.hs h1 h2 }

omit hloc in
/-- the selector sign after `n` block steps -/
theorem key_sel {v w : Cd m} (n : ℕ) (hl : 1 ≤ (As v.1).card) (hc : (As w.1).card = (As v.1).card)
    (hB : Bs w.1 = Bs v.1) (h : ∀ i ∈ Bs v.1, w.1 i = negk n (v.1 i)) :
    (keyOf w.1).1 = if (As v.1).card ≤ 2 then (if n % 2 = 0 then (keyOf v.1).1 else !(keyOf v.1).1)
      else true := by
  have hn : (Bs v.1).Nonempty ∨ 3 ≤ (As v.1).card := by
    by_cases h3 : 3 ≤ (As v.1).card
    · exact Or.inr h3
    · left; rw [← card_pos, card_Bs_eq]
      have := card_Us_le v.1; rw [card_Us_eq] at this; omega
  simp only [keyOf, hc]
  rcases (show (As v.1).card = 1 ∨ (As v.1).card = 2 ∨ 3 ≤ (As v.1).card by omega) with h1 | h1 | h1
  · simp only [h1, if_true, show 1 ≤ 2 by omega]
    rcases hn with hn | hn
    · exact lsg_negk n hB hn h
    · omega
  · simp only [h1, if_true, show (2 : ℕ) ≠ 1 by omega, if_false, le_refl]
    rcases hn with hn | hn
    · exact fsg_negk n hB hn h
    · omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end

section main
variable {ρ : ℕ → Bool → Finset ℕ → Finset ℕ} (hR : RuleFacts m ρ)
  (hsgn : ∀ a b, a ≠ 2 → ρ a b = ρ a true)
  {pick : ℕ → ℕ → ℕ → Bool × Finset ℕ} (hP : PickOK m ρ pick) (hm4 : 4 ≤ m) (hm5 : m ≠ 5)
  (hloc : LocReach ρ m) {μ : Cd m → Cd m}
  (hatt1 : ∀ X Y, Att1R X Y → μ Y = X) (hatt : ∀ a x Y, AttR a x Y → μ Y = x)
  (hlink : ∀ s w, LinkR pick s w → μ s = w)
include hR hsgn hP hm4 hm5 hloc hatt1 hatt hlink

/-- one step down: from a non-terminal block through a link -/
theorem link_step (v : Cd m) (hl : 1 ≤ (As v.1).card) {u : Fin m} (hu : mvP (Us v.1) u) :
    ∃ p : Cd m, Conn (sgb hR.ok (by omega)) μ v p ∧ (As p.1).card = (As v.1).card ∧
      Phi (Us p.1) + 1 = Phi (Us v.1) := by
  have hm : 2 ≤ m := by omega
  have hm' : 2 * (As v.1).card + 1 ≤ m := by
    have := card_Us_le v.1; rw [card_Us_eq] at this; exact this
  have hk := rk_lt_U v hu.1
  set kb := pick (As v.1).card (rk (Us v.1) u) (u.1 % 2) with hkb
  have hS := hP.mem _ _ (u.1 % 2) hl hm' hk
  obtain ⟨n, g1, g2, g3, g4, g5, g6⟩ := blk_reach hR hsgn hm5 hloc hm v hl hS
    (if (keyOf v.1).1 = kb.1 then 0 else 1)
  set w := (sgb hR.ok hm ^ n) v
  have hkey : keyOf w.1 = kb := by
    have hsel := key_sel hR hsgn hm4 hm5 n hl g4 g1 g2
    apply Prod.ext
    · rw [hsel]
      by_cases hc3 : (As v.1).card ≤ 2
      · rw [if_pos hc3]
        have h6 := g6 (by omega)
        by_cases heq : (keyOf v.1).1 = kb.1
        · rw [if_pos heq] at h6; rw [if_pos (by omega)]; exact heq
        · rw [if_neg heq] at h6; rw [if_neg (by omega)]
          revert heq; cases (keyOf v.1).1 <;> cases kb.1 <;> simp
      · rw [if_neg hc3]; exact (hP.sgnC _ _ _ (by omega)).symm
    · show pull (Us w.1) (As w.1) = kb.2
      rw [g3, g5]
  have hsrc : IsSrc pick w := ⟨by rw [g4]; exact hl, u, g3 ▸ hu, by rw [hkey, g4, g3]⟩
  have hu' : mvP (Us w.1) u := g3 ▸ hu
  refine ⟨swC w u (nx u), EqvGen.trans _ _ _ (conn_pow _ _ n v) ?_, ?_, ?_⟩
  · have := hlink w _ ⟨hsrc, u, hu', rfl⟩
    rw [← this]; exact conn_mu _ _ _
  · rw [card_As_swC (nx_val_of_lt hu.2.1) hu'.1 hu'.2.2.1, g4]
  · rw [Us_swC, g3, Phi_swap hu.1 hu.2.1 hu.2.2.1]

/-- the terminal block: down one level through an attachment -/
theorem term_step (v : Cd m) (hl : 1 ≤ (As v.1).card)
    (htop : ∀ x : Fin m, x ∈ Us v.1 ↔ m - (2 * (As v.1).card + 1) ≤ x.1) :
    ∃ p : Cd m, Conn (sgb hR.ok (by omega)) μ v p ∧ (As p.1).card + 1 = (As v.1).card := by
  have hm : 2 ≤ m := by omega
  have hm' : 2 * (As v.1).card + 1 ≤ m := by
    have := card_Us_le v.1; rw [card_Us_eq] at this; exact this
  set c := (As v.1).card with hc
  set L := m - (2 * c + 1) with hL
  -- facts about a block vertex with a known local `A`
  have hvals : ∀ (w : Cd m) (S : Finset ℕ), Us w.1 = Us v.1 → pull (Us v.1) (As w.1) = S →
      ∀ i : Fin m, (i.1 < L → (w.1 i).isB) ∧ (L ≤ i.1 → i.1 - L ∈ S → w.1 i = .t) ∧
        (L ≤ i.1 → i.1 - L ∉ S → w.1 i = .z) := by
    intro w S hU hS i
    have hA : As w.1 = push (Us v.1) S := by
      rw [← hS, push_pull]; rw [← hU]; exact As_subset_Us _
    have hmA : i ∈ As w.1 ↔ L ≤ i.1 ∧ i.1 - L ∈ S := by rw [hA, mem_push_top htop]
    have hmU : i ∈ Us w.1 ↔ L ≤ i.1 := by rw [hU, htop]
    refine ⟨fun h1 => ?_, fun h1 h2 => mem_As.1 (hmA.2 ⟨h1, h2⟩), fun h1 h2 => ?_⟩
    · rcases val_cases w.1 i with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -, -⟩
      · exact h
      · exact absurd (hmA.1 h).1 (by omega)
      · exact absurd (hmU.1 h) (by omega)
    · exact val_z (hmU.2 h1) (fun h => h2 (hmA.1 h).2)
  rcases (show c = 1 ∨ 2 ≤ c by omega) with h1 | h2
  · -- level 1
    have hS : ({1} : Finset ℕ) ∈ V c := by rw [h1, mem_V]; refine ⟨?_, rfl⟩; intro x hx; simp at hx ⊢; omega
    obtain ⟨n, g1, g2, g3, g4, g5, -⟩ := blk_reach hR hsgn hm5 hloc hm v hl hS 0
    set w := (sgb hR.ok hm ^ n) v
    have hv := hvals w {1} g3 g5
    have hY : IsY1 w.1 :=
      { hm := hm4
        hD := fun i hi => (hv i).1 (by omega)
        h3 := fun i hi => (hv i).2.2 (by omega) (by simp; omega)
        h2 := fun i hi => (hv i).2.1 (by omega) (by simp; omega)
        h1 := fun i hi => (hv i).2.2 (by omega) (by simp; omega) }
    obtain ⟨X, hX⟩ := att1_exists hm4 hY
    refine ⟨X, EqvGen.trans _ _ _ (conn_pow _ _ n v) ?_, ?_⟩
    · rw [← hatt1 X w hX]; exact conn_mu _ _ _
    · rw [hX.1.As_eq, card_empty]; omega
  · -- level `c ≥ 2`
    have hS : range c ∈ V c := by rw [mem_V]; exact ⟨fun x hx => by simp at hx ⊢; omega, card_range _⟩
    obtain ⟨n, g1, g2, g3, g4, g5, g6⟩ := blk_reach hR hsgn hm5 hloc hm v hl hS
      (if fsg v.1 then 0 else 1)
    set w := (sgb hR.ok hm ^ n) v
    have hv := hvals w (range c) g3 g5
    have hY : IsYp c w.1 :=
      { ha := h2
        hm := hm'
        hD := fun i hi => (hv i).1 hi
        hP := fun i hi1 hi2 => (hv i).2.1 hi1 (by simp; omega)
        hQ := fun i hi => (hv i).2.2 (by omega) (by simp; omega)
        hs := fun h23 hL0 => by
          have hn : (Bs v.1).Nonempty := by rw [← card_pos, card_Bs_eq]; omega
          rw [fsg_negk n g1 hn g2]
          have h6 := g6 (by omega)
          by_cases hf : fsg v.1 = true
          · rw [if_pos hf] at h6; rw [if_pos (by omega)]; exact hf
          · rw [if_neg hf] at h6; rw [if_neg (by omega)]; simpa using hf }
    obtain ⟨x, hx⟩ := att_exists hm4 hY
    refine ⟨x, EqvGen.trans _ _ _ (conn_pow _ _ n v) ?_, ?_⟩
    · rw [← hatt c x w hx]; exact conn_mu _ _ _
    · rw [hx.1.card_As]; omega

/-- every vertex reaches level 0 -/
theorem reach0 (n : ℕ) : ∀ v : Cd m, (As v.1).card = n →
    ∃ w : Cd m, (As w.1).card = 0 ∧ Conn (sgb hR.ok (by omega)) μ v w := by
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro v hvn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exact ⟨v, by rw [hvn, h0], EqvGen.refl _⟩
  suffices H : ∀ q : ℕ, ∀ v : Cd m, (As v.1).card = n → Phi (Us v.1) = q →
      ∃ w : Cd m, (As w.1).card = 0 ∧ Conn (sgb hR.ok (by omega)) μ v w from H _ v hvn rfl
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ihq =>
  intro v hvn hq
  have hl : 1 ≤ (As v.1).card := by omega
  rcases mv_or_top (Us v.1) (Us_nonempty v) with ⟨u, hu⟩ | htop
  · obtain ⟨p, hp1, hp2, hp3⟩ := link_step hR hsgn hP hm4 hm5 hloc hatt1 hatt hlink v hl hu
    obtain ⟨w, hw1, hw2⟩ := ihq _ (by omega) p (by rw [hp2, hvn]) rfl
    exact ⟨w, hw1, EqvGen.trans _ _ _ hp1 hw2⟩
  · rw [card_Us_eq] at htop
    obtain ⟨p, hp1, hp2⟩ := term_step hR hsgn hP hm4 hm5 hloc hatt1 hatt hlink v hl htop
    obtain ⟨w, hw1, hw2⟩ := ihn _ (by omega) p rfl
    exact ⟨w, hw1, EqvGen.trans _ _ _ hp1 hw2⟩

/-- the whole graph of block steps and crossed pairs is connected -/
theorem conn_all (hflip : ∀ v w, FlipR v w → μ v = w) (v w : Cd m) :
    Conn (sgb hR.ok (by omega)) μ v w := by
  obtain ⟨v0, hv0, hv⟩ := reach0 hR hsgn hP hm4 hm5 hloc hatt1 hatt hlink _ v rfl
  obtain ⟨w0, hw0, hw⟩ := reach0 hR hsgn hP hm4 hm5 hloc hatt1 hatt hlink _ w rfl
  exact EqvGen.trans _ _ _ hv (EqvGen.trans _ _ _ (lev0_conn hR.ok (by omega) hm4 hflip hv0 hw0)
    (EqvGen.symm _ _ hw))

end main

end H3


-- ===== H3Count.lean =====

/-! In a Hamiltonian cycle of `K(2a+1, a)`, `a ≥ 3`, every element is missed by at least three
arcs (their number is the Catalan number); and the period of the cycle is `|V a|`. -/

namespace H3

open Finset

theorem card_V (a : ℕ) : (V a).card = (2 * a + 1).choose a := by
  rw [V, card_powersetCard, card_range]

theorem card_V_not (a k : ℕ) (hk : k < 2 * a + 1) :
    ((V a).filter fun S => k ∉ S).card = (2 * a).choose a := by
  have : ((V a).filter fun S => k ∉ S) = ((range (2 * a + 1)).erase k).powersetCard a := by
    ext S; simp only [mem_filter, V, mem_powersetCard, subset_erase]
    tauto
  rw [this, card_powersetCard, card_erase_of_mem (mem_range.2 hk), card_range]; rfl

theorem card_V_in (a k : ℕ) (ha : 1 ≤ a) (hk : k < 2 * a + 1) :
    ((V a).filter fun S => k ∈ S).card = (2 * a).choose (a - 1) := by
  have h := card_filter_add_card_filter_not (s := V a) (fun S => k ∈ S)
  rw [card_V_not a k hk, card_V] at h
  have hp : (2 * a + 1).choose a = (2 * a).choose (a - 1) + (2 * a).choose a := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [show 2 * (b + 1) + 1 = (2 * (b + 1)) + 1 by rfl, Nat.choose_succ_succ]; simp
  omega

theorem cat_ge_three (a : ℕ) (ha : 3 ≤ a) : 3 ≤ (2 * a).choose a - (2 * a).choose (a - 1) := by
  have h1 := Nat.choose_succ_right_eq (2 * a) (a - 1)
  rw [show a - 1 + 1 = a by omega, show 2 * a - (a - 1) = a + 1 by omega] at h1
  have h2 := Nat.choose_le_middle 2 (2 * a)
  rw [show 2 * a / 2 = a by omega, Nat.choose_two_right] at h2
  have h3 : 2 * a * (2 * a - 1) / 2 = a * (2 * a - 1) := by
    rw [show 2 * a * (2 * a - 1) = 2 * (a * (2 * a - 1)) by ring, Nat.mul_div_cancel_left _ (by omega)]
  rw [h3] at h2
  set C := (2 * a).choose a
  set D := (2 * a).choose (a - 1)
  have hD : D ≤ C := by nlinarith
  have h4 : (a + 1) * (C - D) = C := by
    have e : (a + 1) * D = a * C := by rw [mul_comm (a + 1), ← h1, mul_comm]
    rw [Nat.mul_sub, e, add_mul, one_mul]; omega
  by_contra hlt
  push_neg at hlt
  have h5 : 2 * a - 1 = 2 * a - 1 := rfl
  have h6 : (a + 1) * (C - D) ≤ (a + 1) * 2 := Nat.mul_le_mul_left _ (by omega)
  have h7 : a * (2 * a - 1) ≤ 2 * (a + 1) := by omega
  have h8 : 2 * a - 1 ≥ 5 := by omega
  nlinarith

section
variable {a : ℕ} (R : CycRule a)

theorem cyc_surj (S' : Finset ℕ) (hS' : S' ∈ V a) : ∃ S ∈ V a, R.ρ S = S' := by
  obtain ⟨S, hS, h⟩ := surj_on_of_inj_on_of_card_le (s := V a) (t := V a) (fun S _ => R.ρ S)
    (fun S hS => R.maps S hS) (fun S1 S2 h1 h2 h => R.inj h1 h2 h) le_rfl S' hS'
  exact ⟨S, hS, h.symm⟩

/-- at least three arcs miss `k` -/
theorem arcs_missing (ha : 3 ≤ a) (k : ℕ) (hk : k < 2 * a + 1) :
    3 ≤ ((V a).filter fun S => k ∉ S ∧ k ∉ R.ρ S).card := by
  set F := (V a).filter fun S => k ∉ S ∧ k ∉ R.ρ S
  set G := (V a).filter fun S => k ∈ R.ρ S
  have hG : G.card = ((V a).filter fun S => k ∈ S).card := by
    have : G.image R.ρ = (V a).filter fun S => k ∈ S := by
      ext T; simp only [mem_image, mem_filter, G]
      constructor
      · rintro ⟨S, ⟨hS, hk⟩, rfl⟩; exact ⟨R.maps S hS, hk⟩
      · rintro ⟨hT, hk⟩
        obtain ⟨S, hS, rfl⟩ := cyc_surj R T hT
        exact ⟨S, ⟨hS, hk⟩, rfl⟩
    rw [← this, card_image_of_injOn]
    intro S1 h1 S2 h2 h; exact R.inj (mem_filter.1 h1).1 (mem_filter.1 h2).1 h
  have hU : ((V a).filter fun S => k ∉ S) = F ∪ G := by
    ext S; simp only [mem_filter, mem_union, F, G]
    constructor
    · rintro ⟨hS, hk⟩; by_cases h : k ∈ R.ρ S
      · exact Or.inr ⟨hS, h⟩
      · exact Or.inl ⟨hS, hk, h⟩
    · rintro (⟨hS, hk, -⟩ | ⟨hS, hk⟩)
      · exact ⟨hS, hk⟩
      · exact ⟨hS, fun h => disjoint_left.1 (R.disj S hS) h hk⟩
  have hd : Disjoint F G := by
    rw [disjoint_left]; intro S h1 h2
    exact (mem_filter.1 h1).2.2 (mem_filter.1 h2).2
  have := congrArg card hU
  rw [card_union_of_disjoint hd, card_V_not a k hk, hG, card_V_in a k (by omega) hk] at this
  have := cat_ge_three a ha
  omega

/-- two different arcs missing `k`, neither starting at `range a` -/
theorem two_arcs (ha : 3 ≤ a) (k : ℕ) (hk : k < 2 * a + 1) :
    ∃ S0 S1 : Finset ℕ, S0 ∈ V a ∧ S1 ∈ V a ∧ S0 ≠ S1 ∧ S0 ≠ range a ∧ S1 ≠ range a ∧
      k ∉ S0 ∧ k ∉ R.ρ S0 ∧ k ∉ S1 ∧ k ∉ R.ρ S1 := by
  have h3 := arcs_missing R ha k hk
  set F := (V a).filter fun S => k ∉ S ∧ k ∉ R.ρ S
  have h2 : 1 < (F.erase (range a)).card := by
    have := pred_card_le_card_erase (s := F) (a := range a); omega
  obtain ⟨S0, h0, S1, h1, hne⟩ := one_lt_card.1 h2
  obtain ⟨n0, h0⟩ := mem_erase.1 h0
  obtain ⟨n1, h1⟩ := mem_erase.1 h1
  obtain ⟨v0, k0, k0'⟩ := mem_filter.1 h0
  obtain ⟨v1, k1, k1'⟩ := mem_filter.1 h1
  exact ⟨S0, S1, v0, v1, hne, n0, n1, k0, k0', k1, k1'⟩

/-- the cycle returns after `|V a|` steps -/
theorem cyc_period (S : Finset ℕ) (hS : S ∈ V a) : R.ρ^[(V a).card] S = S := by
  have hmaps : ∀ j, R.ρ^[j] S ∈ V a := by
    intro j; induction j with
    | zero => exact hS
    | succ j ih => rw [Function.iterate_succ_apply']; exact R.maps _ ih
  -- cancellation
  have hcancel : ∀ i j, R.ρ^[i] S = R.ρ^[i + j] S → S = R.ρ^[j] S := by
    intro i; induction i with
    | zero => intro j h; simpa using h
    | succ i ih =>
      intro j h
      rw [show i + 1 + j = (i + j) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply'] at h
      exact ih j (R.inj (hmaps i) (hmaps (i + j)) h)
  obtain ⟨i, hi, j, hj, hne, hij⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range ((V a).card + 1)) (t := V a) (f := fun j => R.ρ^[j] S) (by rw [card_range]; omega)
    (fun j _ => hmaps j)
  simp only [mem_range] at hi hj
  -- a return time `d` with `0 < d ≤ |V a|`
  obtain ⟨d, hd0, hdN, hd⟩ : ∃ d, 0 < d ∧ d ≤ (V a).card ∧ R.ρ^[d] S = S := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨j - i, by omega, by omega, ?_⟩
      have := hcancel i (j - i) (by rw [show i + (j - i) = j by omega]; exact hij)
      exact this.symm
    · refine ⟨i - j, by omega, by omega, ?_⟩
      have := hcancel j (i - j) (by rw [show j + (i - j) = i by omega]; exact hij.symm)
      exact this.symm
  have hmod : ∀ n, R.ρ^[n] S = R.ρ^[n % d] S := by
    intro n
    conv_lhs => rw [← Nat.mod_add_div n d]
    rw [Function.iterate_add_apply]
    congr 1
    induction n / d with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hd, ih]
  have hle : (V a).card ≤ d := by
    have hsub : V a ⊆ (range d).image fun n => R.ρ^[n] S := by
      intro T hT
      obtain ⟨n, hn⟩ := R.cyc S hS T hT
      exact mem_image.2 ⟨n % d, mem_range.2 (Nat.mod_lt _ hd0), by rw [← hmod]; exact hn⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_range]))
  rw [show (V a).card = d by omega]; exact hd

end

end H3


-- ===== H3Small.lean =====

/-! Reachability of the local rules: finite checks for `a = 1, 2`, the Hamiltonian cycle (with its
odd period for `a = 3`) for `a ≥ 3`. -/

namespace H3

open Finset

/-- the state machine behind `Lit` -/
def stp (ρ : Bool → Finset ℕ → Finset ℕ) (x : Bool × Finset ℕ) : Bool × Finset ℕ := (!x.1, ρ x.1 x.2)

theorem Lit_stp (ρ : Bool → Finset ℕ → Finset ℕ) (n : ℕ) (b : Bool) (S : Finset ℕ) :
    Lit ρ b n S = ((stp ρ)^[n] (b, S)).2 ∧
      ((stp ρ)^[n] (b, S)).1 = if n % 2 = 0 then b else !b := by
  induction n generalizing b S with
  | zero => exact ⟨rfl, by simp⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (!b) (ρ b S)
    rw [Lit, Function.iterate_succ_apply]
    refine ⟨h1, ?_⟩
    show ((stp ρ)^[n] (!b, ρ b S)).1 = _
    rw [h2]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), Bool.not_not]

/-- walking along a listed cycle -/
theorem orbit_iter {α : Type*} (f : α → α) {N : ℕ} (L : Fin N → α) (hN : 0 < N)
    (h : ∀ i : Fin N, f (L i) = L ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩) (n : ℕ) (i : Fin N) :
    f^[n] (L i) = L ⟨(i.1 + n) % N, Nat.mod_lt _ hN⟩ := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h]
    congr 2
    simp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

theorem orbit_reach {α : Type*} (f : α → α) {N : ℕ} (L : Fin N → α) (hN : 0 < N)
    (h : ∀ i : Fin N, f (L i) = L ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩) (i j : Fin N) :
    ∃ n, f^[n] (L i) = L j ∧ f^[n + N] (L i) = L j := by
  refine ⟨(j.1 + N - i.1) % N, ?_, ?_⟩
  · rw [orbit_iter f L hN h]; congr 1; apply Fin.ext; simp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.1 + (j.1 + N - i.1) = j.1 + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  · rw [orbit_iter f L hN h]; congr 1; apply Fin.ext; simp only
    rw [show i.1 + ((j.1 + N - i.1) % N + N) = (i.1 + (j.1 + N - i.1) % N) + N by omega,
      Nat.add_mod_right, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.1 + (j.1 + N - i.1) = j.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

/-! ### `a = 1` -/

def orb1 : Fin 3 → Finset ℕ := ![{0}, {2}, {1}]

theorem orb1_step : ∀ i : Fin 3, liftF tau1 (orb1 i) = orb1 ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
  decide

theorem orb1_mem : ∀ S ∈ V 1, ∃ i : Fin 3, orb1 i = S := by decide

theorem reach1 (S S' : Finset ℕ) (hS : S ∈ V 1) (hS' : S' ∈ V 1) (par : ℕ) :
    ∃ n, (liftF tau1)^[n] S = S' ∧ n % 2 = par % 2 := by
  obtain ⟨i, rfl⟩ := orb1_mem S hS
  obtain ⟨j, rfl⟩ := orb1_mem S' hS'
  obtain ⟨n, h1, h2⟩ := orbit_reach _ orb1 (by decide) orb1_step i j
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rcases Nat.mod_two_eq_zero_or_one par with h' | h'
  · exact ⟨n, h1, by omega⟩
  · exact ⟨n + 3, h2, by omega⟩
  · exact ⟨n + 3, h2, by omega⟩
  · exact ⟨n, h1, by omega⟩

/-! ### `a = 2` -/

def orb2 : Fin 20 → Bool × Finset ℕ :=
  ![(true, {0, 1}), (false, {3, 4}), (true, {0, 2}), (false, {1, 3}), (true, {0, 4}),
    (false, {1, 2}), (true, {3, 4}), (false, {0, 1}), (true, {2, 4}), (false, {0, 3}),
    (true, {1, 2}), (false, {0, 4}), (true, {2, 3}), (false, {1, 4}), (true, {0, 3}),
    (false, {2, 4}), (true, {1, 3}), (false, {0, 2}), (true, {1, 4}), (false, {2, 3})]

set_option maxRecDepth 20000 in
theorem orb2_step : ∀ i : Fin 20, stp (fun b => liftF (pi2 b)) (orb2 i) =
    orb2 ⟨(i.1 + 1) % 20, Nat.mod_lt _ (by decide)⟩ := by
  decide

set_option maxRecDepth 20000 in
theorem orb2_mem : ∀ S ∈ V 2, ∀ b : Bool, ∃ i : Fin 20, orb2 i = (b, S) := by decide

theorem reach2 (b : Bool) (S S' : Finset ℕ) (hS : S ∈ V 2) (hS' : S' ∈ V 2) (par : ℕ) :
    ∃ n, Lit (fun b => liftF (pi2 b)) b n S = S' ∧ n % 2 = par % 2 := by
  obtain ⟨i, hi⟩ := orb2_mem S hS b
  obtain ⟨j, hj⟩ := orb2_mem S' hS' (if par % 2 = 0 then b else !b)
  obtain ⟨n, h1, -⟩ := orbit_reach _ orb2 (by decide) orb2_step i j
  obtain ⟨l1, l2⟩ := Lit_stp (fun b => liftF (pi2 b)) n b S
  rw [hi, hj] at h1
  rw [h1] at l1 l2
  refine ⟨n, l1, ?_⟩
  have key : (if par % 2 = 0 then b else !b) = (if n % 2 = 0 then b else !b) := l2
  split_ifs at key with e1 e2 e2 <;> first | omega | (cases b <;> simp at key)

/-! ### `a ≥ 3` -/

theorem reachC {a : ℕ} (R : CycRule a) (S S' : Finset ℕ) (hS : S ∈ V a) (hS' : S' ∈ V a) (par : ℕ)
    (hodd : (V a).card % 2 = 1) : ∃ n, R.ρ^[n] S = S' ∧ n % 2 = par % 2 := by
  obtain ⟨n, hn⟩ := R.cyc S hS S' hS'
  have hp := cyc_period R S hS
  have h2 : R.ρ^[n + (V a).card] S = S' := by rw [Function.iterate_add_apply, hp, hn]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rcases Nat.mod_two_eq_zero_or_one par with h' | h'
  · exact ⟨n, hn, by omega⟩
  · exact ⟨n + (V a).card, h2, by omega⟩
  · exact ⟨n + (V a).card, h2, by omega⟩
  · exact ⟨n, hn, by omega⟩

theorem card_V3 : (V 3).card = 35 := by rw [card_V]; decide

end H3


-- ===== H3Main.lean =====

/-! Assembly: the concrete rules and classes, the involutions `μ`, `ν`, the gluing, and the transfer
to the Kneser graph `K(2r+2, r)`. -/

namespace H3

open Finset Equiv Relation

variable {m : ℕ}

/-! ### the premod partner exists -/

theorem nu_exists {a : ℕ} {x : Cd m} (hx : IsX0 a x.1) : ∃ y : Cd m, NuR a x y := by
  have := hx.hm; have := hx.ha
  have hwt : Val.z.wt + (sv (s3B m a)).wt =
      (x.1 ⟨m - a - 2, by omega⟩).wt + (x.1 ⟨m - a, by omega⟩).wt := by
    rw [hx.hp _ rfl, hx.hQ _ (by simp only; omega), sv_wt]; rfl
  let y := mkU2 x (m - a - 2) (m - a) .z (sv (s3B m a)) (by omega) (by omega) (by omega) hwt
  have hy : ∀ i : Fin m, y.1 i = upd2 x.1 (m - a - 2) (m - a) .z (sv (s3B m a)) i := fun _ => rfl
  have hD : ∀ i : Fin m, i.1 < m - (2 * a + 1) → x.1 i = y.1 i := by
    intro i hi; rw [hy, upd2_apply, if_neg (by omega), if_neg (by omega)]
  refine ⟨y, hx, ?_, hD⟩
  exact { ha := hx.ha
          hm := hx.hm
          hD := fun i hi => by rw [← hD i hi]; exact hx.hD i hi
          hP := fun i h1 h2 => by
            rw [hy, upd2_apply, if_neg (by omega), if_neg (by omega)]; exact hx.hP i h1 h2
          hp := fun i hi => by rw [hy, upd2_apply, if_pos hi]
          hω := fun i hi => by
            rw [hy, upd2_apply, if_neg (by omega), if_neg (by omega)]; exact hx.hω i hi
          hq := fun i hi => by rw [hy, upd2_apply, if_neg (by omega), if_pos hi]
          hQ := fun i hi => by
            rw [hy, upd2_apply, if_neg (by omega), if_neg (by omega)]; exact hx.hQ i (by omega)
          hs := fun h1 h2 => by
            have h0 : (x.1 ⟨0, by omega⟩).isB := hx.hD _ (by simp only; omega)
            have e := hD ⟨0, by omega⟩ (by simp only; omega)
            rw [fsg_of_zero (by omega) (e ▸ h0), ← e, ← fsg_of_zero (by omega) h0]
            exact hx.hs h1 h2 }

theorem ex_Y1_Y0 {b : ℕ} {v : Cd m} (h1 : IsY1 v.1) (h2 : IsY0 b v.1) : False := by
  have := h1.card_As; have := h2.card_As; have := h2.ha; have := h2.hm
  have hb : b = 2 := by omega
  subst hb
  have ht := h1.h2 ⟨m - 2, by omega⟩ rfl
  rw [h2.hq ⟨m - 2, by omega⟩ rfl] at ht
  cases h : s3B m 2 <;> rw [h] at ht <;> cases ht

theorem ex_Yp_Y0 {a b : ℕ} {v : Cd m} (h1 : IsYp a v.1) (h2 : IsY0 b v.1) : False := by
  have := h1.card_As; have := h2.card_As; have := h2.ha; have := h1.ha; have := h2.hm
  have hb : a = b - 1 := by omega
  have ht := h1.hP ⟨m - b - 1, by omega⟩ (by simp only; omega) (by simp only; omega)
  rw [h2.hω ⟨m - b - 1, by omega⟩ rfl] at ht
  cases h : soB m b <;> rw [h] at ht <;> cases ht

theorem nu_fix {v : Cd m} (h1 : ∀ a, ¬ IsX0 a v.1) (h2 : ∀ a, ¬ IsY0 a v.1) : nuP m v = v := by
  by_contra h
  rcases nuP_moved h with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact h1 a ha
  · exact h2 a ha

theorem nu_fix_lev0 {v : Cd m} (h0 : (As v.1).card = 0) : nuP m v = v :=
  nu_fix (fun a h => by have := h.lev1; omega) (fun a h => by have := h.lev1; omega)

/-! ### the concrete local rules -/

section rules
variable (Rf : ∀ a, 3 ≤ a → 2 * a + 1 ≤ m → CycRule a)

def rhoF (a : ℕ) (b : Bool) (S : Finset ℕ) : Finset ℕ :=
  if h : 3 ≤ a ∧ 2 * a + 1 ≤ m then (Rf a h.1 h.2).ρ S else if a = 2 then liftF (pi2 b) S else
    liftF tau1 S

theorem rhoF_one (b : Bool) : rhoF Rf 1 b = liftF tau1 := by
  funext S; simp [rhoF]

theorem rhoF_two (b : Bool) : rhoF Rf 2 b = liftF (pi2 b) := by
  funext S; simp [rhoF]

theorem rhoF_big {a : ℕ} (h3 : 3 ≤ a) (hm : 2 * a + 1 ≤ m) (b : Bool) : rhoF Rf a b = (Rf a h3 hm).ρ := by
  funext S; simp [rhoF, h3, hm]

theorem rhoF_sgn (a : ℕ) (b : Bool) (h : a ≠ 2) : rhoF Rf a b = rhoF Rf a true := by
  funext S; simp [rhoF, h]

theorem tau1_gam : liftF tau1 (range 1) = (range 3).filter (1 < ·) := by decide
theorem pi2_gam : liftF (pi2 true) (range 2) = (range 5).filter (2 < ·) := by decide
theorem tau1_one : liftF tau1 {1} = {0} := by decide

theorem rhoF_facts : RuleFacts m (rhoF Rf) where
  ok a h1 h2 := by
    rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | h3
    · have : rhoF Rf 1 = fun _ => liftF tau1 := funext fun b => rhoF_one Rf b
      rw [this]; exact ruleOK_one
    · have : rhoF Rf 2 = fun b => liftF (pi2 b) := funext fun b => rhoF_two Rf b
      rw [this]; exact ruleOK_two
    · have : rhoF Rf a = fun _ => (Rf a h3 h2).ρ := funext fun b => rhoF_big Rf h3 h2 b
      rw [this]; exact ruleOK_cyc _
  gam a b h1 h2 hb := by
    rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | h3
    · rw [rhoF_one]; exact tau1_gam
    · rw [hb rfl, rhoF_two]; exact pi2_gam
    · rw [rhoF_big Rf h3 h2]; exact (Rf a h3 h2).gam
  one b := by rw [rhoF_one]; exact tau1_one

/-! ### the classes of the link sources -/

def pick1 (k : ℕ) : Finset ℕ := if k = 0 then {2} else if k = 1 then {0} else {1}

def pick2 (k : ℕ) (j : Bool) : Bool × Finset ℕ :=
  if k = 0 then (if j then (true, {1, 4}) else (true, {2, 3})) else
  if k = 1 then (if j then (true, {0, 3}) else (true, {2, 4})) else
  if k = 2 then (if j then (true, {3, 4}) else (false, {1, 3})) else
  if k = 3 then (if j then (true, {0, 4}) else (true, {1, 2})) else
  (if j then (true, {0, 2}) else (true, {1, 3}))

noncomputable def pickF (a k j : ℕ) : Bool × Finset ℕ :=
  if 3 ≤ a then (true, if h : 3 ≤ a ∧ 2 * a + 1 ≤ m ∧ k < 2 * a + 1 then
      (if j = 0 then (two_arcs (Rf a h.1 h.2.1) h.1 k h.2.2).choose
        else (two_arcs (Rf a h.1 h.2.1) h.1 k h.2.2).choose_spec.choose) else ∅)
  else if a = 2 then pick2 k (decide (j = 0)) else (decide (j = 0), pick1 k)

theorem pick1_ok : ∀ k < 3, pick1 k ∈ V 1 ∧ k ∉ pick1 k ∧ k ∉ liftF tau1 (pick1 k) := by decide

set_option maxRecDepth 20000 in
theorem pick2_ok : ∀ k < 5, ∀ j : Bool, (pick2 k j).2 ∈ V 2 ∧ k ∉ (pick2 k j).2 ∧
    k ∉ liftF (pi2 (pick2 k j).1) (pick2 k j).2 ∧ (pick2 k j).2 ≠ range 2 := by decide

theorem pick2_ne : ∀ k < 5, pick2 k true ≠ pick2 k false := by decide

theorem pickF_ok : PickOK m (rhoF Rf) (pickF Rf) where
  mem a k j h1 h2 hk := by
    rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | h3
    · simp only [pickF, show ¬ 3 ≤ 1 by omega, show (1 : ℕ) ≠ 2 by omega, if_false]
      exact (pick1_ok k hk).1
    · simp only [pickF, show ¬ 3 ≤ 2 by omega, if_false, if_true]
      exact (pick2_ok k hk _).1
    · have hh : 3 ≤ a ∧ 2 * a + 1 ≤ m ∧ k < 2 * a + 1 := ⟨h3, h2, hk⟩
      simp only [pickF, if_pos h3, dif_pos hh]
      have hs := (two_arcs (Rf a h3 h2) h3 k hk).choose_spec.choose_spec
      split_ifs
      · exact hs.1
      · exact hs.2.1
  miss a k j h1 h2 hk := by
    rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | h3
    · simp only [pickF, show ¬ 3 ≤ 1 by omega, show (1 : ℕ) ≠ 2 by omega, if_false, rhoF_one]
      exact (pick1_ok k hk).2
    · simp only [pickF, show ¬ 3 ≤ 2 by omega, if_false, if_true, rhoF_two]
      exact ⟨(pick2_ok k hk _).2.1, (pick2_ok k hk _).2.2.1⟩
    · have hh : 3 ≤ a ∧ 2 * a + 1 ≤ m ∧ k < 2 * a + 1 := ⟨h3, h2, hk⟩
      simp only [pickF, if_pos h3, dif_pos hh, rhoF_big Rf h3 h2]
      have hs := (two_arcs (Rf a h3 h2) h3 k hk).choose_spec.choose_spec
      split_ifs
      · exact ⟨hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩
      · exact ⟨hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
  ne a k h1 h2 hk := by
    rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | h3
    · simp [pickF]
    · simp only [pickF, show ¬ 3 ≤ 2 by omega, if_false, if_true, decide_true,
        show ¬ (1 = 0) by omega, decide_false]
      exact pick2_ne k hk
    · have hh : 3 ≤ a ∧ 2 * a + 1 ≤ m ∧ k < 2 * a + 1 := ⟨h3, h2, hk⟩
      simp only [pickF, if_pos h3, dif_pos hh, if_pos rfl, show ¬ (1 = 0) by omega, if_false]
      have hs := (two_arcs (Rf a h3 h2) h3 k hk).choose_spec.choose_spec
      intro h; exact hs.2.2.1 (congrArg Prod.snd h)
  notI a k j h1 h2 hk := by
    rcases (show a = 2 ∨ 3 ≤ a by omega) with rfl | h3
    · simp only [pickF, show ¬ 3 ≤ 2 by omega, if_false, if_true]
      exact (pick2_ok k hk _).2.2.2
    · have hh : 3 ≤ a ∧ 2 * a + 1 ≤ m ∧ k < 2 * a + 1 := ⟨h3, h2, hk⟩
      simp only [pickF, if_pos h3, dif_pos hh]
      have hs := (two_arcs (Rf a h3 h2) h3 k hk).choose_spec.choose_spec
      split_ifs
      · exact hs.2.2.2.1
      · exact hs.2.2.2.2.1
  sgn1 k j := by simp [pickF]
  sgnC a k j h3 := by simp [pickF, h3]

/-! ### local reachability -/

theorem rhoF_reach : LocReach (rhoF Rf) m := by
  intro a h1 h2 b S S' par hS hS'
  rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | h3
  · obtain ⟨n, hn, hp⟩ := reach1 S S' hS hS' par
    refine ⟨n, ?_, fun _ => hp⟩
    rw [Lit_const (fun b => rhoF_sgn Rf 1 b (by omega)), rhoF_one]; exact hn
  · obtain ⟨n, hn, hp⟩ := reach2 b S S' hS hS' par
    refine ⟨n, ?_, fun _ => hp⟩
    have : rhoF Rf 2 = fun b => liftF (pi2 b) := funext fun b => rhoF_two Rf b
    rw [this]; exact hn
  · have hc : ∀ b, rhoF Rf a b = rhoF Rf a true := fun b => rhoF_sgn Rf a b (by omega)
    rcases (show a = 3 ∨ 4 ≤ a by omega) with rfl | h4
    · obtain ⟨n, hn, hp⟩ := reachC (Rf 3 h3 h2) S S' hS hS' par (by rw [card_V3])
      refine ⟨n, ?_, fun _ => hp⟩
      rw [Lit_const hc, rhoF_big Rf h3 h2]; exact hn
    · obtain ⟨n, hn⟩ := (Rf a h3 h2).cyc S hS S' hS'
      refine ⟨n, ?_, fun h => by omega⟩
      rw [Lit_const hc, rhoF_big Rf h3 h2]; exact hn

end rules

/-! ### gluing -/

/-- three distinct vertices (level 0, the zero at 0, 1, 2) -/
theorem three_le_card (hm4 : 4 ≤ m) : 3 ≤ Fintype.card (Cd m) := by
  let mk : Fin 3 → Cd m := fun j => ⟨fun i => if i.1 = j.1 then .z else .p, by
    rw [← Finset.add_sum_erase _ _ (mem_univ ⟨j.1, by omega⟩)]
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun i hi => by
      have : i.1 ≠ j.1 := fun h => (mem_erase.1 hi).1 (Fin.ext h)
      simp [this, Val.wt])]
    simp [Val.wt, card_erase_of_mem]
    omega⟩
  have hinj : Function.Injective mk := by
    intro j1 j2 h
    have := congrArg (fun v : Cd m => v.1 ⟨j1.1, by omega⟩) h
    simp only [mk] at this
    rcases Decidable.em (j1.1 = j2.1) with h' | h'
    · exact Fin.ext h'
    · simp [h'] at this
  have := Fintype.card_le_of_injective mk hinj
  simpa using this

section glue
variable (Rf : ∀ a, 3 ≤ a → 2 * a + 1 ≤ m → CycRule a) (hm4 : 4 ≤ m) (hm5 : m ≠ 5)
include Rf hm4 hm5

theorem ham_cg : (cg m).IsHamiltonian := by
  classical
  have hm : 2 ≤ m := by omega
  have hR := rhoF_facts Rf
  have hsgn : ∀ a b, a ≠ 2 → rhoF Rf a b = rhoF Rf a true := fun a b h => rhoF_sgn Rf a b h
  have hP := pickF_ok Rf
  have hloc := rhoF_reach Rf
  set pick := pickF Rf
  set μ : Cd m → Cd m := invOf (MuR pick)
  have hfun : ∀ v w w', MuR pick v w → MuR pick v w' → w = w' :=
    fun v w w' h h' => muR_fun hR hsgn hP h h'
  have hμeq : ∀ {v w}, MuR pick v w → μ v = w := fun h => invOf_eq hfun h
  set σ := sgb hR.ok hm * nuP m
  have hone : ∀ x z, nuP m x ≠ x → nuP m z ≠ z → (sgb hR.ok hm).SameCycle x z → x = z :=
    fun x z hx hz h => nu_hone hR.ok hm x z hx hz h
  refine ham_of_invol (cg m) (three_le_card hm4) σ ?_ μ (invOf_invol (fun _ _ h => MuR.symm h) hfun)
    ?_ ?_
  · -- the 2-factor
    intro z
    show (cg m).Adj z (sgb hR.ok hm (nuP m z))
    by_cases hz : nuP m z = z
    · rw [hz]; exact sgb_adj _ _ z
    · rcases invOf_rel (R := NuAll) hz with ⟨a, h⟩ | ⟨a, h⟩
      · exact (cross_premod hR hm z _ h.1 h.2.1 h.2.2).1
      · exact (cross_premod hR hm _ z h.1 h.2.1 h.2.2).2
  · -- the crossed pairs cross
    intro x hx
    show (cg m).Adj x (sgb hR.ok hm (nuP m (μ x)))
    have hr := invOf_rel (R := MuR pick) hx
    set w := μ x
    rcases hr with h | h | h | ⟨a, h⟩ | ⟨a, h⟩ | h | h
    · have h0 : (As w.1).card = 0 := by rw [h.2.1.As_eq]; rfl
      rw [nu_fix_lev0 h0]
      exact cross_flip1 hR hm x w h.1 h.2.1 h.2.2.1 h.2.2.2
    · rw [nu_fix (fun b hb => ex_Y1_X0' h.2.1 hb) (fun b hb => ex_Y1_Y0 h.2.1 hb)]
      exact (cross_att1 hR hm x w h.1 h.2.1 h.2.2).1
    · have h0 : (As w.1).card = 0 := by rw [h.1.As_eq]; rfl
      rw [nu_fix_lev0 h0]
      exact (cross_att1 hR hm w x h.1 h.2.1 h.2.2).2
    · rw [nu_fix (fun b hb => ex_X0_Yp' hb h.2.1) (fun b hb => ex_Yp_Y0 h.2.1 hb)]
      obtain ⟨y, hy⟩ := nu_exists h.1
      exact (cross_att hR hm x w y h.1 h.2.1 hy.2.1 h.2.2 hy.2.2).1
    · obtain ⟨y, hy⟩ := nu_exists h.1
      rw [nuP_eq (Or.inl ⟨a, hy⟩)]
      exact (cross_att hR hm w x y h.1 h.2.1 hy.2.1 h.2.2 hy.2.2).2
    · rw [nu_fix (fun b hb => hb.not_ptn hR hsgn hP h) (fun b hb => hb.not_ptn hR hsgn hP h)]
      exact (link_cross' hR hsgn hP hm h).1
    · rw [nu_fix (fun b hb => hb.not_src hR hsgn hP h.1) (fun b hb => hb.not_src hR hsgn hP h.1)]
      exact (link_cross' hR hsgn hP hm h).2
  · -- connectivity
    intro a b
    have hc := conn_all hR hsgn hP hm4 hm5 hloc (μ := μ)
      (fun X Y h => hμeq (Or.inr (Or.inr (Or.inl h))))
      (fun a x Y h => hμeq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, h⟩))))))
      (fun s w h => hμeq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      (fun v w h => hμeq (Or.inl h)) a b
    refine EqvGen.mono (fun u v huv => ?_) _ _ hc
    rcases huv with rfl | rfl
    · exact Or.inl (merge_sameCycle (sgb hR.ok hm) (nuP m) (fun v => nuF_invol v) hone u).1
    · exact Or.inr rfl

end glue

/-- transfer along a graph isomorphism -/
theorem ham_of_iso {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) (hG : G.IsHamiltonian)
    (h3 : 3 ≤ Fintype.card α) : H.IsHamiltonian := by
  obtain ⟨σ, hcyc, hadj⟩ := KneserDev.exists_perm_of_isHamiltonian G hG h3
  let τ : Perm β := (e.toEquiv.symm.trans σ).trans e.toEquiv
  have hτ : ∀ n : ℕ, ∀ y, (τ ^ n) y = e ((σ ^ n) (e.symm y)) := by
    intro n; induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y; rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
      have key : ∀ z, e.toEquiv.symm (e z) = z := fun z => e.toEquiv.symm_apply_apply z
      show e.toEquiv (σ (e.toEquiv.symm (e ((σ ^ n) (e.symm y))))) = _
      rw [key]; rfl
  refine KneserDev.isHamiltonian_of_perm H τ (fun x y => ?_) (fun y => ?_)
    (by rw [← Fintype.card_congr e.toEquiv]; exact h3)
  · obtain ⟨n, hn⟩ := (hcyc (e.symm x) (e.symm y)).exists_nat_pow_eq
    refine ⟨n, ?_⟩
    rw [zpow_natCast, hτ, hn]; simp
  · have := hadj (e.symm y)
    have h2 := e.map_adj_iff.2 this
    rw [RelIso.apply_symm_apply] at h2
    exact h2

/-- the step `H3` in the development setting -/
theorem H3_dev : ∀ r : ℕ, 3 ≤ r → r ≠ 4 →
    (∀ a : ℕ, 1 ≤ a → 2 * a ≤ r → a ≠ 2 → (KneserDev.kneser (2 * a + 1) a).IsHamiltonian) →
    (KneserDev.kneser (2 * r + 2) r).IsHamiltonian := by
  intro r hr3 hr4 hH
  have Rf : ∀ a, 3 ≤ a → 2 * a + 1 ≤ r + 1 → CycRule a := fun a h1 h2 =>
    Classical.choice (cycRule_of_ham a (by omega) (hH a (by omega) (by omega) (by omega)))
  have hcg := ham_cg Rf (by omega) (by omega)
  have := ham_of_iso (cdIso r) hcg (three_le_card (by omega))
  exact this

end H3


theorem OMA.solution : OMA.R_oeis_a354568_R2.H3 := H3.H3_dev
