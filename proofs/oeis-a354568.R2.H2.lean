import OMAReductions.R_oeis_a354568_R2

/-!
Proof of the hypothesis `H2` of the reduction `oeis-a354568.R2`: the odd graphs `K(2k+1, k)`,
`k ≥ 3`, are Hamiltonian.

Source: T. Mütze, J. Nummenpalo, B. Walczak, Sparse Kneser graphs are Hamiltonian, J. London Math.
Soc. (2021), arXiv:1711.01636, Theorem 1 for odd graphs, via Lemmas 1–7 there. The figure-based
proof of Lemma 6 (conflict-freeness) is replaced by a finite check over 26 kinds of windows
(`MNW.kinds_ok`, by `decide +kernel`) and a uniqueness argument for Dyck prefixes.
Layout: `KneserDev` (gluing along flipping cycles, Lemma 3), `MNW` (cycle factor, Lemmas 1, 2;
flip closure and patterns, Lemmas 4, 5; the set `Ψ`; Lemma 6; Lemma 7; assembly).
-/

-- ===== KneserG.lean =====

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


/-! ## Part B of the G interface -/

/-- Hamiltonicity transfers along graph isomorphisms. -/
theorem isHamiltonian_of_iso {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) (hG : G.IsHamiltonian) :
    H.IsHamiltonian := by
  intro h
  obtain ⟨a, p, hp⟩ := hG (by rwa [Fintype.card_congr e.toEquiv])
  exact ⟨_, p.map e.toHom, hp.map e.bijective⟩

/-- Reversing a 2-factor on a union `S` of its cycles keeps a 2-factor with the same cycles. -/
theorem reverseOn {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (σ : Perm α)
    (hσ : ∀ z, G.Adj z (σ z)) (S : Finset α) (hS : ∀ z, z ∈ S ↔ σ z ∈ S) :
    ∃ τ : Perm α, (∀ z, z ∉ S → τ z = σ z) ∧ (∀ z, z ∈ S → τ (σ z) = z) ∧
      (∀ z, G.Adj z (τ z)) ∧ ∀ a b, τ.SameCycle a b ↔ σ.SameCycle a b := by
  have hS' : ∀ z, z ∈ S ↔ σ.symm z ∈ S := fun z => by
    rw [hS (σ.symm z), Equiv.apply_symm_apply]
  let τ : Perm α :=
    { toFun := fun z => if z ∈ S then σ.symm z else σ z
      invFun := fun z => if z ∈ S then σ z else σ.symm z
      left_inv := fun z => by
        by_cases hz : z ∈ S
        · simp [hz, (hS' z).mp hz]
        · have : σ z ∉ S := fun h => hz ((hS z).mpr h)
          simp [hz, this]
      right_inv := fun z => by
        by_cases hz : z ∈ S
        · simp [hz, (hS z).mp hz]
        · have : σ.symm z ∉ S := fun h => hz ((hS' z).mpr h)
          simp [hz, this] }
  have hτ : ∀ z, τ z = if z ∈ S then σ.symm z else σ z := fun z => rfl
  have hin : ∀ j : ℕ, ∀ a ∈ S, (τ ^ j) a = (σ⁻¹ ^ j) a ∧ (σ⁻¹ ^ j) a ∈ S := by
    intro j; induction j with
    | zero => intro a ha; simp [ha]
    | succ j ih =>
      intro a ha
      obtain ⟨h1, h2⟩ := ih a ha
      rw [pow_succ', Perm.mul_apply, h1, hτ, if_pos h2, pow_succ', Perm.mul_apply]
      exact ⟨rfl, (hS' _).mp h2⟩
  have hout : ∀ j : ℕ, ∀ a ∉ S, (τ ^ j) a = (σ ^ j) a ∧ (σ ^ j) a ∉ S := by
    intro j; induction j with
    | zero => intro a ha; simp [ha]
    | succ j ih =>
      intro a ha
      obtain ⟨h1, h2⟩ := ih a ha
      rw [pow_succ', Perm.mul_apply, h1, hτ, if_neg h2, pow_succ', Perm.mul_apply]
      exact ⟨rfl, fun h => h2 ((hS _).mpr h)⟩
  refine ⟨τ, fun z hz => by rw [hτ, if_neg hz], fun z hz => ?_, fun z => ?_, fun a b => ?_⟩
  · rw [hτ, if_pos ((hS z).mp hz)]; simp
  · rw [hτ]; split_ifs
    · have := hσ (σ.symm z); rw [Equiv.apply_symm_apply] at this; exact this.symm
    · exact hσ z
  · constructor
    · intro h
      obtain ⟨j, hj⟩ := h.exists_nat_pow_eq
      by_cases ha : a ∈ S
      · rw [(hin j a ha).1] at hj
        exact (Perm.sameCycle_inv.mp ⟨((j : ℕ) : ℤ), by rw [zpow_natCast, hj]⟩)
      · rw [(hout j a ha).1] at hj
        exact ⟨((j : ℕ) : ℤ), by rw [zpow_natCast, hj]⟩
    · intro h
      by_cases ha : a ∈ S
      · obtain ⟨j, hj⟩ := (Perm.sameCycle_inv.mpr h).exists_nat_pow_eq
        exact ⟨((j : ℕ) : ℤ), by rw [zpow_natCast, (hin j a ha).1, hj]⟩
      · obtain ⟨j, hj⟩ := h.exists_nat_pow_eq
        exact ⟨((j : ℕ) : ℤ), by rw [zpow_natCast, (hout j a ha).1, hj]⟩

/-- Parallel gluing ('inserting' the cycle of `y` into the cycle of `x`). -/
theorem glue_parallel {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (σ : Perm α)
    (hσ : ∀ z, G.Adj z (σ z)) (x y : α) (hxy : ¬ σ.SameCycle x y) (h1 : G.Adj x y)
    (h2 : G.Adj (σ x) (σ y)) :
    ∃ τ : Perm α, (∀ z, G.Adj z (τ z)) ∧ τ.SameCycle x y ∧
      (∀ a b, σ.SameCycle a b → τ.SameCycle a b) ∧
      (∀ z, ¬ σ.SameCycle y z → z ≠ x → τ z = σ z) := by
  classical
  let S := Finset.univ.filter fun z => σ.SameCycle y z
  have hS : ∀ z, z ∈ S ↔ σ z ∈ S := fun z => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Perm.sameCycle_apply_right.symm
  obtain ⟨ρ, hρout, hρin, hρadj, hρcyc⟩ := reverseOn G σ hσ S hS
  have hyS : y ∈ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact Perm.SameCycle.refl σ y
  have hxS : x ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => hxy h.symm
  have hρσy : ρ (σ y) = y := hρin y hyS
  have hρx : ρ x = σ x := hρout x hxS
  have hns : ¬ ρ.SameCycle x (σ y) := by
    rw [hρcyc]; exact fun h => hxy (Perm.sameCycle_apply_right.mp h)
  have hxne : x ≠ σ y := fun e => hxS (e ▸ (hS y).mp hyS)
  refine ⟨ρ * swap x (σ y), fun z => ?_, ?_, fun a b hab => ?_, fun z hz hzx => ?_⟩
  · by_cases hz1 : z = x
    · subst hz1; simp [swap_apply_left, hρσy, h1]
    by_cases hz2 : z = σ y
    · subst hz2; simp only [Perm.mul_apply, swap_apply_right, hρx]; exact h2.symm
    · simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hz1 hz2]; exact hρadj z
  · exact sameCycle_mul_swap ρ x (σ y) hns y
      (Or.inr ((hρcyc _ _).mpr (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl σ y))))
  · exact sameCycle_mul_swap_of_sameCycle ρ x (σ y) hns a b ((hρcyc a b).mpr hab)
  · have hzS : z ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hz
    have hz2 : z ≠ σ y := fun e => hzS (e ▸ (hS y).mp hyS)
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hzx hz2]
    exact hρout z hzS

/-- The Kneser graph on the `a`-subsets of a ground set `S ⊆ Fin m` is `K(|S|, a)`. -/
theorem kneserOn_iso (m a : ℕ) (S : Finset (Fin m)) :
    Nonempty ((SimpleGraph.fromRel fun s t : {s : Finset (Fin m) // s ⊆ S ∧ s.card = a} =>
      Disjoint s.1 t.1) ≃g kneser S.card a) := by
  classical
  let e : S ≃ Fin S.card := S.equivFin
  let emb : Fin S.card ↪ Fin m := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hemb : ∀ i, emb i ∈ S := fun i => (e.symm i).2
  let φ : {s : Finset (Fin m) // s ⊆ S ∧ s.card = a} ≃ {t : Finset (Fin S.card) // t.card = a} :=
    { toFun := fun s => ⟨(s.1.subtype (· ∈ S)).map e.toEmbedding, by
        rw [Finset.card_map, Finset.card_subtype, Finset.filter_true_of_mem s.2.1, s.2.2]⟩
      invFun := fun t => ⟨t.1.map emb, fun z hz => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz; exact hemb i, by rw [Finset.card_map, t.2]⟩
      left_inv := fun s => by
        ext z
        simp only [Finset.mem_map, Finset.mem_subtype, emb, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨i, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
        · intro hz
          exact ⟨e ⟨z, s.2.1 hz⟩, ⟨⟨z, s.2.1 hz⟩, hz, rfl⟩, by simp⟩
      right_inv := fun t => by
        ext i
        simp only [Finset.mem_map, Finset.mem_subtype, emb, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨w, ⟨j, hj, hjw⟩, rfl⟩
          have : w = e.symm j := Subtype.ext hjw.symm
          subst this; simpa using hj
        · intro hi
          exact ⟨e.symm i, ⟨i, hi, rfl⟩, by simp⟩ }
  refine ⟨⟨φ, fun {s t} => ?_⟩⟩
  simp only [kneser, SimpleGraph.fromRel_adj, ne_eq, φ, Equiv.coe_fn_mk, Subtype.mk.injEq,
    Finset.disjoint_map]
  have hinj : ∀ u v : {s : Finset (Fin m) // s ⊆ S ∧ s.card = a},
      Disjoint (u.1.subtype (· ∈ S)) (v.1.subtype (· ∈ S)) ↔ Disjoint u.1 v.1 := by
    intro u v
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h z hu hv
      exact h (Finset.mem_subtype.mpr (show (⟨z, u.2.1 hu⟩ : S).1 ∈ u.1 from hu))
        (Finset.mem_subtype.mpr (show (⟨z, u.2.1 hu⟩ : S).1 ∈ v.1 from hv))
    · intro h w hu hv
      exact h (Finset.mem_subtype.mp hu) (Finset.mem_subtype.mp hv)
  rw [hinj s t, hinj t s]
  have hne : (s.1.subtype (· ∈ S)).map e.toEmbedding = (t.1.subtype (· ∈ S)).map e.toEmbedding ↔
      s = t := by
    exact ⟨fun h => φ.injective (Subtype.ext h), fun h => h ▸ rfl⟩
  rw [hne]

/-! ## Gluing along a flipping `2ℓ`-cycle ([MNW, Lemma 3]) -/

theorem zpow_mem_of_iff {α : Type*} (τ : Perm α) (U : Set α) (hU : ∀ z, z ∈ U ↔ τ z ∈ U) :
    ∀ (m : ℤ) (z : α), z ∈ U → (τ ^ m) z ∈ U := by
  intro m
  induction m using Int.induction_on with
  | zero => intro z hz; simpa using hz
  | succ m ih =>
    intro z hz; rw [zpow_add_one, Perm.mul_apply]; exact ih _ ((hU z).mp hz)
  | pred m ih =>
    intro z hz; rw [zpow_sub_one, Perm.mul_apply]
    exact ih _ ((hU _).mpr (by simpa using hz))

theorem not_sameCycle_of_iff {α : Type*} (τ : Perm α) (U : Set α) (hU : ∀ z, z ∈ U ↔ τ z ∈ U)
    {a b : α} (ha : a ∈ U) (hb : b ∉ U) : ¬ τ.SameCycle a b := by
  rintro ⟨m, hm⟩; exact hb (hm ▸ zpow_mem_of_iff τ U hU m a ha)

/-- Successive swaps `τ * swap q₀ q₁ * swap q₀ q₂ * ⋯` (invariant form). -/
theorem chain_glue {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (ρ : Perm α)
    (q0 : α) : ∀ (R : List α) (τ : Perm α) (qm : α) (U : Set α),
    (∀ z, z ≠ q0 → G.Adj z (τ z)) → τ q0 = ρ qm → qm ∈ U → q0 ∈ U →
    (∀ z, z ∈ U ↔ τ z ∈ U) → (∀ z, z ∈ U ↔ ρ z ∈ U) → (∀ z ∈ U, τ.SameCycle q0 z) →
    (∀ a b, ρ.SameCycle a b → τ.SameCycle a b) → (∀ z, z ∉ U → τ z = ρ z) →
    (∀ q ∈ R, q ∉ U) → R.Pairwise (fun a b => ¬ ρ.SameCycle a b) →
    (qm :: R).IsChain (fun a b => G.Adj b (ρ a)) →
    ∃ τ' : Perm α, (∀ z, z ≠ q0 → G.Adj z (τ' z)) ∧ τ' q0 = ρ ((qm :: R).getLast (by simp)) ∧
      (∀ z, (z ∈ U ∨ ∃ q ∈ R, ρ.SameCycle q z) → τ'.SameCycle q0 z) ∧
      (∀ a b, ρ.SameCycle a b → τ'.SameCycle a b) ∧
      (∀ z, z ≠ q0 → z ∉ R → τ' z = τ z) := by
  intro R
  induction R with
  | nil =>
    intro τ qm U h1 h2 _ _ _ _ h5 h6 _ _ _ _
    exact ⟨τ, h1, by simpa using h2, fun z hz => by simpa using h5 z (by simpa using hz), h6,
      fun _ _ _ => rfl⟩
  | cons q R ih =>
    intro τ qm U h1 h2 hqm hq0 hU hUρ h5 h6 h7 hR hpw hch
    rw [List.isChain_cons_cons] at hch
    rw [List.pairwise_cons] at hpw
    have hqU : q ∉ U := hR q (by simp)
    have hqq0 : q ≠ q0 := fun e => hqU (e ▸ hq0)
    have hns : ¬ τ.SameCycle q0 q := not_sameCycle_of_iff τ U hU hq0 hqU
    set τ' := τ * swap q0 q
    set U' : Set α := U ∪ {z | ρ.SameCycle q z}
    have hτ'0 : τ' q0 = ρ q := by simp [τ', swap_apply_left, h7 q hqU]
    have hτ'q : τ' q = ρ qm := by simp [τ', swap_apply_right, h2]
    have hτ'z : ∀ z, z ≠ q0 → z ≠ q → τ' z = τ z := fun z h1 h2 => by
      simp [τ', swap_apply_of_ne_of_ne h1 h2]
    have hρq : ∀ z, ρ.SameCycle q z ↔ ρ.SameCycle q (ρ z) := fun z =>
      Perm.sameCycle_apply_right.symm
    obtain ⟨τ'', r1, r2, r3, r4, r5⟩ := ih τ' q U'
      (fun z hz => by
        by_cases hzq : z = q
        · subst hzq; rw [hτ'q]; exact hch.1
        · rw [hτ'z z hz hzq]; exact h1 z hz)
      hτ'0 (Or.inr (Perm.SameCycle.refl _ _)) (Or.inl hq0)
      (fun z => by
        by_cases hz0 : z = q0
        · subst hz0; rw [hτ'0]
          exact ⟨fun _ => Or.inr (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)),
            fun _ => Or.inl hq0⟩
        by_cases hzq : z = q
        · subst hzq; rw [hτ'q]
          exact ⟨fun _ => Or.inl ((hUρ qm).mp hqm), fun _ => Or.inr (Perm.SameCycle.refl _ _)⟩
        rw [hτ'z z hz0 hzq]
        by_cases hzU : z ∈ U
        · exact ⟨fun _ => Or.inl ((hU z).mp hzU), fun _ => Or.inl hzU⟩
        · rw [h7 z hzU]
          have h' : ρ z ∉ U := fun h => hzU ((hUρ z).mpr h)
          simp only [U', Set.mem_union, Set.mem_setOf_eq]
          rw [← hρq z]; simp [hzU, h'])
      (fun z => by
        simp only [U', Set.mem_union, Set.mem_setOf_eq]
        rw [← hUρ z, ← hρq z])
      (fun z hz => by
        rcases hz with hz | hz
        · exact sameCycle_mul_swap τ q0 q hns z (Or.inl (h5 z hz))
        · exact sameCycle_mul_swap τ q0 q hns z (Or.inr (h6 _ _ hz)))
      (fun a b hab => sameCycle_mul_swap_of_sameCycle τ q0 q hns a b (h6 a b hab))
      (fun z hz => by
        simp only [U', Set.mem_union, Set.mem_setOf_eq, not_or] at hz
        have hz0 : z ≠ q0 := fun e => hz.1 (e ▸ hq0)
        have hzq : z ≠ q := fun e => hz.2 (e ▸ Perm.SameCycle.refl _ _)
        rw [hτ'z z hz0 hzq, h7 z hz.1])
      (fun q' hq' => by
        simp only [U', Set.mem_union, Set.mem_setOf_eq, not_or]
        exact ⟨hR q' (by simp [hq']), hpw.1 q' hq'⟩)
      hpw.2 hch.2
    refine ⟨τ'', r1, by simpa using r2, fun z hz => r3 z ?_, r4, fun z hz0 hzR => ?_⟩
    · rcases hz with hz | ⟨q', hq', hz⟩
      · exact Or.inl (Or.inl hz)
      · simp only [List.mem_cons] at hq'
        rcases hq' with rfl | hq'
        · exact Or.inl (Or.inr hz)
        · exact Or.inr ⟨q', hq', hz⟩
    · simp only [List.mem_cons, not_or] at hzR
      rw [r5 z hz0 hzR.2, hτ'z z hz0 hzR.1]

/-- Gluing `ℓ` cycles of a 2-factor along a flipping `2ℓ`-cycle
`(q₀, p₀, q₁, p₁, …, q_{ℓ-1}, p_{ℓ-1})`: each `{q_j, p_j}` is an edge of the factor (in either
direction), the `q_j` lie on distinct cycles, and `p_j ~ q_{j+1}`, `p_{ℓ-1} ~ q₀` in `G`. -/
theorem glue_flip {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (σ : Perm α)
    (hσ : ∀ z, G.Adj z (σ z)) (q0 p0 : α) (L : List (α × α))
    (hedge : ∀ e ∈ (q0, p0) :: L, σ e.1 = e.2 ∨ σ e.2 = e.1)
    (hdist : (((q0, p0) :: L).map Prod.fst).Pairwise (fun a b => ¬ σ.SameCycle a b))
    (hchain : ((q0, p0) :: L).IsChain (fun e f => G.Adj f.1 e.2))
    (hclose : G.Adj q0 (((q0, p0) :: L).getLast (by simp)).2) :
    ∃ τ : Perm α, (∀ z, G.Adj z (τ z)) ∧ (∀ e ∈ L, τ.SameCycle q0 e.1) ∧
      (∀ a b, σ.SameCycle a b → τ.SameCycle a b) ∧
      (∀ z, (∀ e ∈ (q0, p0) :: L, ¬ σ.SameCycle e.1 z) → τ z = σ z) ∧
      (∀ z, (∀ e ∈ (q0, p0) :: L, ¬ ((z = e.1 ∧ σ z = e.2) ∨ (z = e.2 ∧ σ z = e.1))) →
        τ z = σ z ∨ τ (σ z) = z) := by
  classical
  set M := (q0, p0) :: L with hMdef
  have hsymm : Std.Symm (fun a b : α => ¬ σ.SameCycle a b) := ⟨fun a b h h' => h h'.symm⟩
  have hnd : (M.map Prod.fst).Nodup :=
    hdist.imp fun {a b} h (e : a = b) => h (e ▸ Perm.SameCycle.refl σ a)
  have hinj : ∀ e ∈ M, ∀ f ∈ M, σ.SameCycle e.1 f.1 → e = f := by
    intro e he f hf h
    by_contra hne
    have h1 : e.1 ≠ f.1 := fun h1 => hne (List.inj_on_of_nodup_map hnd he hf h1)
    exact hdist.forall (List.mem_map_of_mem he) (List.mem_map_of_mem hf) h1 h
  -- reverse the cycles that are traversed backwards
  let S : Finset α := Finset.univ.filter fun z => ∃ e ∈ M, σ e.1 ≠ e.2 ∧ σ.SameCycle e.1 z
  have hS : ∀ z, z ∈ S ↔ σ z ∈ S := fun z => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, h1, h2⟩; exact ⟨e, he, h1, Perm.sameCycle_apply_right.mpr h2⟩
    · rintro ⟨e, he, h1, h2⟩; exact ⟨e, he, h1, Perm.sameCycle_apply_right.mp h2⟩
  obtain ⟨ρ, hρout, hρin, hρadj, hρcyc⟩ := reverseOn G σ hσ S hS
  have hmemS : ∀ e ∈ M, e.1 ∈ S ↔ σ e.1 ≠ e.2 := by
    intro e he
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, h1, h2⟩
      have := hinj f hf e he h2; subst this; exact h1
    · intro h; exact ⟨e, he, h, Perm.SameCycle.refl _ _⟩
  have hρq : ∀ e ∈ M, ρ e.1 = e.2 := by
    intro e he
    by_cases h : σ e.1 = e.2
    · rw [hρout _ (fun hm => ((hmemS e he).mp hm) h), h]
    · have hs : σ e.2 = e.1 := (hedge e he).resolve_left h
      have h2 : e.2 ∈ S := by rw [hS, hs]; exact (hmemS e he).mpr h
      rw [← hs]; exact hρin _ h2
  have hdistρ : (M.map Prod.fst).Pairwise (fun a b => ¬ ρ.SameCycle a b) :=
    hdist.imp fun {a b} h h' => h ((hρcyc a b).mp h')
  rw [hMdef, List.map_cons, List.pairwise_cons] at hdistρ
  have hchρ : (q0 :: L.map Prod.fst).IsChain (fun a b => G.Adj b (ρ a)) := by
    have : (M.map Prod.fst).IsChain (fun a b => G.Adj b (ρ a)) := by
      rw [List.isChain_map]
      exact hchain.imp_of_mem_imp fun e f he _ h => by rw [hρq e he]; exact h
    simpa [M] using this
  obtain ⟨τ, r1, r2, r3, r4, r5⟩ := chain_glue G ρ q0 (L.map Prod.fst) ρ q0
    {z | ρ.SameCycle q0 z} (fun z _ => hρadj z) rfl (Perm.SameCycle.refl _ _)
    (Perm.SameCycle.refl _ _) (fun z => Perm.sameCycle_apply_right.symm)
    (fun z => Perm.sameCycle_apply_right.symm) (fun z hz => hz) (fun a b h => h)
    (fun z _ => rfl) (fun q hq => hdistρ.1 q hq) hdistρ.2 hchρ
  have hlast : ρ ((q0 :: L.map Prod.fst).getLast (by simp)) = (M.getLast (by simp)).2 := by
    have : (q0 :: L.map Prod.fst).getLast (by simp) = (M.getLast (by simp)).1 := by
      simp only [M]
      rw [← List.getLast_map (f := Prod.fst) (by simp)]; rfl
    rw [this]; exact hρq _ (List.getLast_mem _)
  refine ⟨τ, fun z => ?_, fun e he => ?_, fun a b h => r4 a b ((hρcyc a b).mpr h), fun z hz => ?_,
    fun z hz => ?_⟩
  · by_cases hz : z = q0
    · subst hz; rw [r2, hlast]; exact hclose
    · exact r1 z hz
  · exact r3 e.1 (Or.inr ⟨e.1, List.mem_map_of_mem he, Perm.SameCycle.refl _ _⟩)
  · -- outside the glued cycles nothing changes
    have hz0 : z ≠ q0 := fun h => hz (q0, p0) (by simp [M]) (h ▸ Perm.SameCycle.refl _ _)
    have hzL : z ∉ L.map Prod.fst := fun h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact hz e (by simp [M, he]) (Perm.SameCycle.refl _ _)
    have hzS : z ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro e he _ h; exact hz e he h
    rw [r5 z hz0 hzL, hρout z hzS]
  · -- every factor edge except the shared ones survives (possibly reversed)
    by_cases hzS : z ∈ S
    · right
      have hσz : σ z ∈ S := (hS z).mp hzS
      have hne : ∀ e ∈ M, σ z ≠ e.1 := by
        intro e he h
        have hb : σ e.1 ≠ e.2 := (hmemS e he).mp (h ▸ hσz)
        have hs : σ e.2 = e.1 := (hedge e he).resolve_left hb
        have : z = e.2 := σ.injective (hs ▸ h)
        exact hz e he (Or.inr ⟨this, h⟩)
      have h0 : σ z ≠ q0 := hne (q0, p0) (by simp [M])
      have hL : σ z ∉ L.map Prod.fst := fun h => by
        obtain ⟨e, he, h'⟩ := List.mem_map.mp h
        exact hne e (by simp [M, he]) h'.symm
      rw [r5 _ h0 hL]; exact hρin z hzS
    · left
      have hne : ∀ e ∈ M, z ≠ e.1 := by
        intro e he h
        have hf : σ e.1 = e.2 := by
          by_contra hb; exact hzS (h ▸ (hmemS e he).mpr hb)
        exact hz e he (Or.inl ⟨h, h ▸ hf⟩)
      have h0 : z ≠ q0 := hne (q0, p0) (by simp [M])
      have hL : z ∉ L.map Prod.fst := fun h => by
        obtain ⟨e, he, h'⟩ := List.mem_map.mp h
        exact hne e (by simp [M, he]) h'.symm
      rw [r5 _ h0 hL, hρout z hzS]

/-! ## Lemma 3 of [MNW]: a conflict-free spanning tree of flippable tuples gives a Hamilton cycle

Generic form: `σ` is a 2-factor whose cycles are labelled by `r : α → ι`; an 'arc' is a tail `t`
(the edge `{t, σ t}`); a tuple is a list of tails on distinct cycles together with a flipping cycle. -/

theorem zpow_agree {α : Type*} (τ τ' : Perm α) (R : Set α) (hR : ∀ z, z ∈ R ↔ τ z ∈ R)
    (h : ∀ z ∈ R, τ' z = τ z) : ∀ (m : ℤ), ∀ a ∈ R, (τ' ^ m) a = (τ ^ m) a := by
  have hinv : ∀ z ∈ R, τ'⁻¹ z = τ⁻¹ z := by
    intro z hz
    have h1 : τ⁻¹ z ∈ R := (hR _).mpr (by simpa using hz)
    rw [Perm.inv_eq_iff_eq, h _ h1]; simp
  intro m
  induction m using Int.induction_on with
  | zero => intro a _; rfl
  | succ m ih =>
    intro a ha
    rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, h a ha, ih _ ((hR a).mp ha)]
  | pred m ih =>
    intro a ha
    rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, hinv a ha,
      ih _ ((hR _).mpr (by simpa using ha))]

theorem sameCycle_agree {α : Type*} (τ τ' : Perm α) (R : Set α) (hR : ∀ z, z ∈ R ↔ τ z ∈ R)
    (h : ∀ z ∈ R, τ' z = τ z) (a b : α) (ha : a ∈ R) : τ'.SameCycle a b ↔ τ.SameCycle a b := by
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, by rw [← zpow_agree τ τ' R hR h m a ha]; exact hm⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by rw [zpow_agree τ τ' R hR h m a ha]; exact hm⟩

theorem inv_of_agree_compl {α : Type*} (τ τ' : Perm α) (R : Set α) (hR : ∀ z, z ∈ R ↔ τ z ∈ R)
    (h : ∀ z, z ∉ R → τ' z = τ z) : ∀ z, z ∈ R ↔ τ' z ∈ R := by
  intro z
  by_cases hz : z ∈ R
  · refine ⟨fun _ => ?_, fun _ => hz⟩
    by_contra hy
    have h1 : τ⁻¹ (τ' z) ∉ R := fun h' => hy (by simpa using (hR _).mp h')
    have h2 : τ' (τ⁻¹ (τ' z)) = τ' z := by rw [h _ h1]; simp
    have h3 := τ'.injective h2; rw [h3] at h1; exact h1 hz
  · rw [h z hz]; exact ⟨fun h' => absurd h' hz, fun h' => absurd ((hR z).mpr h') hz⟩

/-- An undirected edge of the 2-factor `τ`. -/
def PEdge {α : Type*} (τ : Perm α) (a b : α) : Prop := τ a = b ∨ τ b = a

/-- `{a, b}` is the factor edge `{t, σ t}`. -/
def IsArc {α : Type*} (σ : Perm α) (t a b : α) : Prop := (a = t ∧ b = σ t) ∨ (a = σ t ∧ b = t)

/-- A flippable tuple: tails `ts` of `σ`-arcs and a flipping cycle `(q₀, p₀, …)` through them. -/
def Flippable {α : Type*} (G : SimpleGraph α) (σ : Perm α) (ts : List α) : Prop :=
  ∃ (q0 p0 : α) (L : List (α × α)),
    List.Forall₂ (fun e t => IsArc σ t e.1 e.2) ((q0, p0) :: L) ts ∧
    ((q0, p0) :: L).IsChain (fun e f => G.Adj f.1 e.2) ∧
    G.Adj q0 (((q0, p0) :: L).getLast (by simp)).2

/-- Spanning trees of the flippability hypergraph ([MNW, Sec. 3]), with tuples as lists of tails. -/
inductive SpanTree {α ι : Type*} [DecidableEq ι] (r : α → ι) : Finset ι → List (List α) → Prop
  | single (x : ι) : SpanTree r {x} []
  | join (ts : List α) (parts : List (Finset ι × List (List α))) :
      (∀ p ∈ parts, SpanTree r p.1 p.2) →
      parts.Pairwise (fun p q => Disjoint p.1 q.1) →
      List.Forall₂ (fun t p => r t ∈ p.1) ts parts →
      SpanTree r (parts.foldr (fun p X => p.1 ∪ X) ∅) (ts :: parts.flatMap Prod.snd)

theorem IsArc.symm {α : Type*} {σ : Perm α} {t a b : α} (h : IsArc σ t a b) : IsArc σ t b a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

theorem PEdge.symm {α : Type*} {τ : Perm α} {a b : α} (h : PEdge τ a b) : PEdge τ b a :=
  Or.symm h

theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil => by simp
  | _, _, .cons (a := a) (b := b) h hl => by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨a, by simp, h⟩
    · obtain ⟨a', ha', h'⟩ := forall₂_exists_left hl c hc; exact ⟨a', by simp [ha'], h'⟩

theorem forall₂_exists_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil => by simp
  | _, _, .cons (a := a) (b := b) h hl => by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨b, by simp, h⟩
    · obtain ⟨b', hb', h'⟩ := forall₂_exists_right hl c hc; exact ⟨b', by simp [hb'], h'⟩

theorem forall₂_pairwise {α β : Type*} {R : α → β → Prop} {P : β → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₂.Pairwise P →
      l₁.Pairwise (fun a a' => ∃ b b', R a b ∧ R a' b' ∧ P b b')
  | _, _, .nil, _ => List.Pairwise.nil
  | _, _, .cons (a := a) (b := b) h hl, hp => by
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun a' ha' => ?_, forall₂_pairwise hl hp.2⟩
    obtain ⟨b', hb', h'⟩ := forall₂_exists_right hl a' ha'
    exact ⟨b, b', h, h', hp.1 b' hb'⟩

section Lemma3

variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]

/-- The statement proved for every spanning tree, by induction. -/
def GlueClaim (G : SimpleGraph α) (σ : Perm α) (r : α → ι) (X : Finset ι)
    (T : List (List α)) : Prop :=
  (∀ ts ∈ T, Flippable G σ ts) → T.flatten.Nodup →
  ∀ τ : Perm α, (∀ z, G.Adj z (τ z)) → (∀ a, r a ∈ X → ∀ b, τ.SameCycle a b ↔ r a = r b) →
  (∀ t ∈ T.flatten, PEdge τ t (σ t)) →
  ∃ τ' : Perm α, (∀ z, G.Adj z (τ' z)) ∧ (∀ a b, r a ∈ X → r b ∈ X → τ'.SameCycle a b) ∧
    (∀ z, r z ∉ X → τ' z = τ z) ∧ (∀ z, r z ∈ X ↔ r (τ' z) ∈ X) ∧
    (∀ a b, PEdge τ a b → (∀ t ∈ T.flatten, ¬ IsArc σ t a b) → PEdge τ' a b)

theorem mem_foldr_union (parts : List (Finset ι × List (List α))) (i : ι) :
    i ∈ parts.foldr (fun p X => p.1 ∪ X) ∅ ↔ ∃ p ∈ parts, i ∈ p.1 := by
  induction parts with
  | nil => simp
  | cons q qs ih => simp [ih]

theorem spanTree_tails {r : α → ι} {X : Finset ι} {T : List (List α)} (h : SpanTree r X T) :
    ∀ t ∈ T.flatten, r t ∈ X := by
  induction h with
  | single x => simp
  | join ts parts _ _ hf ih =>
    intro t ht
    rw [mem_foldr_union]
    simp only [List.flatten_cons, List.mem_append, List.mem_flatten, List.mem_flatMap] at ht
    rcases ht with ht | ⟨l, ⟨p, hp, hl⟩, ht⟩
    · obtain ⟨p, hp, h⟩ := forall₂_exists_right hf t ht; exact ⟨p, hp, h⟩
    · exact ⟨p, hp, ih p hp t (List.mem_flatten.mpr ⟨l, hl, ht⟩)⟩

/-- Regions of disjoint label sets are disjoint; a region given by `H1` is invariant. -/
theorem inv_of_H1 (τ : Perm α) (r : α → ι) (X : Finset ι)
    (h : ∀ a, r a ∈ X → ∀ b, τ.SameCycle a b ↔ r a = r b) : ∀ z, r z ∈ X ↔ r (τ z) ∈ X := by
  intro z
  constructor
  · intro hz
    have := (h z hz (τ z)).mp (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _))
    rw [← this]; exact hz
  · intro hz
    have := (h (τ z) hz z).mp (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl _ _))
    rw [this] at hz; exact hz

theorem process_parts (G : SimpleGraph α) (σ : Perm α) (r : α → ι) (hr : ∀ z, r (σ z) = r z) :
    ∀ (ps : List (Finset ι × List (List α))), (∀ p ∈ ps, GlueClaim G σ r p.1 p.2) →
    (∀ p ∈ ps, ∀ t ∈ p.2.flatten, r t ∈ p.1) →
    ps.Pairwise (fun p q => Disjoint p.1 q.1) →
    (∀ p ∈ ps, ∀ ts ∈ p.2, Flippable G σ ts) → (∀ p ∈ ps, p.2.flatten.Nodup) →
    ∀ τ : Perm α, (∀ z, G.Adj z (τ z)) →
    (∀ p ∈ ps, ∀ a, r a ∈ p.1 → ∀ b, τ.SameCycle a b ↔ r a = r b) →
    (∀ p ∈ ps, ∀ t ∈ p.2.flatten, PEdge τ t (σ t)) →
    ∃ τ' : Perm α, (∀ z, G.Adj z (τ' z)) ∧
      (∀ p ∈ ps, ∀ a b, r a ∈ p.1 → r b ∈ p.1 → τ'.SameCycle a b) ∧
      (∀ p ∈ ps, ∀ z, r z ∈ p.1 ↔ r (τ' z) ∈ p.1) ∧
      (∀ z, (∀ p ∈ ps, r z ∉ p.1) → τ' z = τ z) ∧
      (∀ a b, PEdge τ a b → (∀ p ∈ ps, ∀ t ∈ p.2.flatten, ¬ IsArc σ t a b) → PEdge τ' a b) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _ _ _ τ hτ _ _
    exact ⟨τ, hτ, by simp, by simp, fun _ _ => rfl, fun _ _ h _ => h⟩
  | cons p ps ih =>
    intro hIH htl hdisj hfl hnd τ hτ hH1 hH2
    rw [List.pairwise_cons] at hdisj
    obtain ⟨τ1, a1, b1, c1, d1, e1⟩ := hIH p (by simp) (hfl p (by simp)) (hnd p (by simp)) τ hτ
      (hH1 p (by simp)) (hH2 p (by simp))
    -- the other parts are untouched
    have hout : ∀ q ∈ ps, ∀ z, r z ∈ q.1 → r z ∉ p.1 := fun q hq z hz hp =>
      Finset.disjoint_left.mp (hdisj.1 q hq) hp hz
    obtain ⟨τ2, a2, b2, c2, d2, e2⟩ := ih (fun q hq => hIH q (by simp [hq]))
      (fun q hq => htl q (by simp [hq])) hdisj.2 (fun q hq => hfl q (by simp [hq]))
      (fun q hq => hnd q (by simp [hq])) τ1 a1
      (fun q hq a ha b => by
        rw [sameCycle_agree τ τ1 {z | r z ∈ q.1}
          (inv_of_H1 τ r q.1 (hH1 q (by simp [hq])))
          (fun z hz => c1 z (hout q hq z hz)) a b ha]
        exact hH1 q (by simp [hq]) a ha b)
      (fun q hq t ht => by
        have h1 := htl q (by simp [hq]) t ht
        have h2 : r (σ t) ∈ q.1 := by rw [hr]; exact h1
        have := hH2 q (by simp [hq]) t ht
        rw [PEdge, c1 t (hout q hq t h1), c1 (σ t) (hout q hq _ h2)]; exact this)
    have hp2 : ∀ z, r z ∈ p.1 → τ2 z = τ1 z := fun z hz =>
      d2 z (fun q hq hq' => hout q hq z hq' hz)
    refine ⟨τ2, a2, fun q hq a b ha hb => ?_, fun q hq z => ?_, fun z hz => ?_, fun a b h hn => ?_⟩
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [sameCycle_agree τ1 τ2 {z | r z ∈ q.1} d1 hp2 a b ha]; exact b1 a b ha hb
      · exact b2 q hq a b ha hb
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · by_cases hz : r z ∈ q.1
        · rw [hp2 z hz]; exact d1 z
        · refine ⟨fun h => absurd h hz, fun h => ?_⟩
          by_cases hz' : ∃ q' ∈ ps, r z ∈ q'.1
          · obtain ⟨q', hq', hz'⟩ := hz'
            exact absurd h (hout q' hq' _ ((c2 q' hq' z).mp hz'))
          · push_neg at hz'
            rw [d2 z hz'] at h; exact absurd ((d1 z).mpr h) hz
      · exact c2 q hq z
    · rw [d2 z (fun q hq => hz q (by simp [hq])), c1 z (hz p (by simp))]
    · exact e2 a b (e1 a b h (fun t ht => hn p (by simp) t ht))
        (fun q hq t ht => hn q (by simp [hq]) t ht)

theorem arc_ne_of_ne (σ : Perm α) (hσ2 : ∀ z, σ (σ z) ≠ z) {t t' : α} (h : t ≠ t') :
    ¬ IsArc σ t' t (σ t) := by
  rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
  · exact h h1
  · exact hσ2 t' (by rw [← h1, ← h2])

theorem forall₂_mem {β γ : Type*} {R : β → γ → Prop} :
    ∀ {l₁ : List β} {l₂ : List γ}, List.Forall₂ R l₁ l₂ →
      List.Forall₂ (fun a b => R a b ∧ b ∈ l₂) l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons h hl => .cons ⟨h, by simp⟩ ((forall₂_mem hl).imp fun _ _ h' => ⟨h'.1, by simp [h'.2]⟩)

theorem flatten_flatMap_snd (parts : List (Finset ι × List (List α))) :
    (parts.flatMap Prod.snd).flatten = parts.flatMap (fun p => p.2.flatten) := by
  induction parts with
  | nil => rfl
  | cons p ps ih => simp [List.flatMap_cons, List.flatten_append, ih]

theorem spanTree_claim (G : SimpleGraph α) (σ : Perm α) (r : α → ι) (hr : ∀ z, r (σ z) = r z)
    (hσ2 : ∀ z, σ (σ z) ≠ z) {X : Finset ι} {T : List (List α)} (h : SpanTree r X T) :
    GlueClaim G σ r X T := by
  induction h with
  | single x =>
    intro _ _ τ hτ hH1 _
    refine ⟨τ, hτ, fun a b ha hb => ?_, fun _ _ => rfl, inv_of_H1 τ r {x} hH1, fun _ _ h _ => h⟩
    simp only [Finset.mem_singleton] at ha hb
    exact (hH1 a (by simp [ha]) b).mpr (ha.trans hb.symm)
  | join ts parts hparts hpw hf ih =>
    intro hflip hnd τ hτ hH1 hH2
    set X := parts.foldr (fun p X => p.1 ∪ X) ∅ with hX
    have hmemX : ∀ i, i ∈ X ↔ ∃ p ∈ parts, i ∈ p.1 := mem_foldr_union parts
    have htl : ∀ p ∈ parts, ∀ t ∈ p.2.flatten, r t ∈ p.1 := fun p hp => spanTree_tails (hparts p hp)
    simp only [List.flatten_cons] at hnd hH2
    rw [List.nodup_append] at hnd
    have hnd2 := hnd.2.1
    rw [flatten_flatMap_snd, List.nodup_flatMap] at hnd2
    have hpart_tail : ∀ p ∈ parts, ∀ t ∈ p.2.flatten, t ∈ (parts.flatMap Prod.snd).flatten := by
      intro p hp t ht; rw [flatten_flatMap_snd]; exact List.mem_flatMap.mpr ⟨p, hp, ht⟩
    obtain ⟨τ1, a1, b1, c1, d1, e1⟩ := process_parts G σ r hr parts
      (fun p hp => ih p hp) htl hpw
      (fun p hp ts' hts' => hflip ts' (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, hts'⟩)))
      (fun p hp => hnd2.1 p hp) τ hτ
      (fun p hp a ha b => hH1 a ((hmemX _).mpr ⟨p, hp, ha⟩) b)
      (fun p hp t ht => hH2 t (List.mem_append_right _ (hpart_tail p hp t ht)))
    -- the flipping cycle of `ts`
    obtain ⟨q0, p0, L, hF, hch, hcl⟩ := hflip ts (by simp)
    set M := (q0, p0) :: L with hM
    have hregM : ∀ e ∈ M, ∃ t ∈ ts, IsArc σ t e.1 e.2 := fun e he => forall₂_exists_right hF e he
    have hr1 : ∀ (t : α) (e : α × α), IsArc σ t e.1 e.2 → r e.1 = r t := by
      rintro t e (⟨h1, _⟩ | ⟨h1, _⟩) <;> simp [h1, hr]
    -- the arcs of `ts` survive the gluing of the parts
    have hkeep : ∀ t ∈ ts, PEdge τ1 t (σ t) := by
      intro t ht
      refine e1 t (σ t) (hH2 t (List.mem_append_left _ ht)) (fun p hp t' ht' => ?_)
      exact arc_ne_of_ne σ hσ2 (hnd.2.2 t ht t' (hpart_tail p hp t' ht'))
    have hedge : ∀ e ∈ M, τ1 e.1 = e.2 ∨ τ1 e.2 = e.1 := by
      intro e he
      obtain ⟨t, ht, ha⟩ := hregM e he
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact hkeep t ht
      · exact (hkeep t ht).symm
    -- pieces of `ts` are in distinct parts, hence on distinct cycles of `τ1`
    have hf' : List.Forall₂ (fun t p => r t ∈ p.1 ∧ p ∈ parts) ts parts := forall₂_mem hf
    have hpw1 := forall₂_pairwise hf' hpw
    have hpw2 := forall₂_pairwise hF hpw1
    have hdist : (M.map Prod.fst).Pairwise (fun a b => ¬ τ1.SameCycle a b) := by
      rw [List.pairwise_map]
      refine hpw2.imp fun {e f} ⟨t, t', ht, ht', p, q, ⟨hp, hpm⟩, ⟨hq, _⟩, hd⟩ => ?_
      have he : r e.1 ∈ p.1 := by rw [hr1 t e ht]; exact hp
      have hf2 : r f.1 ∉ p.1 := fun h' =>
        Finset.disjoint_left.mp hd h' (by rw [hr1 t' f ht']; exact hq)
      exact not_sameCycle_of_iff τ1 {z | r z ∈ p.1} (c1 p hpm) he hf2
    obtain ⟨τ2, g1, g2, g3, g4, g5⟩ := glue_flip G τ1 a1 q0 p0 L hedge hdist hch hcl
    -- the region of `X` is invariant
    have hinvX : ∀ z, r z ∈ X ↔ r (τ z) ∈ X := inv_of_H1 τ r X hH1
    have hτ1out : ∀ z, r z ∉ X → τ1 z = τ z := fun z hz =>
      d1 z (fun p hp h' => hz ((hmemX _).mpr ⟨p, hp, h'⟩))
    have hinvX1 : ∀ z, r z ∈ X ↔ r (τ1 z) ∈ X :=
      inv_of_agree_compl τ τ1 {z | r z ∈ X} hinvX hτ1out
    have hτ2out : ∀ z, r z ∉ X → τ2 z = τ1 z := by
      intro z hz
      apply g4
      intro e he hs
      obtain ⟨t, ht, ha⟩ := hregM e he
      obtain ⟨p, hp, hpt⟩ := forall₂_exists_right hf t ht
      have : r e.1 ∈ X := (hmemX _).mpr ⟨p, hp, by rw [hr1 t e ha]; exact hpt⟩
      exact not_sameCycle_of_iff τ1 {z | r z ∈ X} hinvX1 this hz hs
    have hq0 : ∀ a, r a ∈ X → τ2.SameCycle q0 a := by
      intro a ha
      obtain ⟨p, hp, hap⟩ := (hmemX _).mp ha
      obtain ⟨t, ht, htp⟩ := forall₂_exists_left hf p hp
      obtain ⟨e, he, hte⟩ := forall₂_exists_left hF t ht
      have hep : r e.1 ∈ p.1 := by rw [hr1 t e hte]; exact htp
      have h1 : τ2.SameCycle e.1 a := g3 _ _ (b1 p hp e.1 a hep hap)
      have h2 : τ2.SameCycle q0 e.1 := by
        rw [hM, List.mem_cons] at he
        rcases he with rfl | he
        · exact Perm.SameCycle.refl _ _
        · exact g2 e he
      exact h2.trans h1
    refine ⟨τ2, g1, fun a b ha hb => (hq0 a ha).symm.trans (hq0 b hb),
      fun z hz => by rw [hτ2out z hz, hτ1out z hz],
      inv_of_agree_compl τ1 τ2 {z | r z ∈ X} hinvX1 hτ2out, fun a b hab hn => ?_⟩
    simp only [List.flatten_cons, List.mem_append] at hn
    have hab1 : PEdge τ1 a b := e1 a b hab (fun p hp t ht => hn t (Or.inr (hpart_tail p hp t ht)))
    have hnotM : ∀ z w, (z = a ∧ w = b) ∨ (z = b ∧ w = a) →
        ∀ e ∈ M, ¬ ((z = e.1 ∧ w = e.2) ∨ (z = e.2 ∧ w = e.1)) := by
      rintro z w hzw e he hze
      obtain ⟨t, ht, ha⟩ := hregM e he
      apply hn t (Or.inl ht)
      rcases hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hze with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ha
      · rw [h1, h2]; exact ha.symm
      · rw [h1, h2]; exact ha.symm
      · rw [h1, h2]; exact ha
    rcases hab1 with h | h
    · rcases g5 a (fun e he => by rw [h]; exact hnotM a b (Or.inl ⟨rfl, rfl⟩) e he) with h' | h'
      · left; rw [h', h]
      · right; rw [h] at h'; exact h'
    · rcases g5 b (fun e he => by rw [h]; exact hnotM b a (Or.inr ⟨rfl, rfl⟩) e he) with h' | h'
      · right; rw [h', h]
      · left; rw [h] at h'; exact h'

/-- Lemma 3 of [MNW] (generic form): a spanning tree of flippable tuples whose tails are pairwise
distinct glues the 2-factor into a Hamilton cycle. -/
theorem isHamiltonian_of_spanTree (G : SimpleGraph α) (σ : Perm α) (hσ : ∀ z, G.Adj z (σ z))
    (h3 : 3 ≤ Fintype.card α) (r : α → ι) (hr : ∀ a b, σ.SameCycle a b ↔ r a = r b)
    (hσ2 : ∀ z, σ (σ z) ≠ z) (X : Finset ι) (hX : ∀ a, r a ∈ X) (T : List (List α))
    (hT : SpanTree r X T) (hfl : ∀ ts ∈ T, Flippable G σ ts) (hnd : T.flatten.Nodup) :
    G.IsHamiltonian := by
  have hrσ : ∀ z, r (σ z) = r z := fun z =>
    ((hr z (σ z)).mp (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _))).symm
  obtain ⟨τ, h1, h2, -, -, -⟩ := spanTree_claim G σ r hrσ hσ2 hT hfl hnd σ hσ
    (fun a _ b => hr a b) (fun t _ => Or.inl rfl)
  exact isHamiltonian_of_perm G τ (fun a b => h2 a b (hX a) (hX b)) h1 h3

end Lemma3

end KneserDev


-- ===== MNWFactor.lean =====

/-!
The cycle factor of Mütze–Nummenpalo–Walczak on the middle two levels

Source: T. Mütze, J. Nummenpalo, B. Walczak, 'Sparse Kneser graphs are Hamiltonian',
J. London Math. Soc. (2021), arXiv:1711.01636, Sec. 2.3 and the proof of Lemma 2 in Sec. 4
(the paths were introduced by Gregor–Mütze–Nummenpalo).

Bitstrings are `List Bool` (`true` = 1). A Dyck word is a list that, read from height 0, never goes
below 0 and ends at 0; we use the relative predicate `Good h l` (start at height `h`, end at `0`).
The paths `P(x)` are defined by the recursion of the proof of Lemma 2, without the permutation `π`.
-/

namespace MNW

/-! ## Dyck words -/

/-- `Good h l`: starting at height `h`, the walk `l` (`true` = up) stays `≥ 0` and ends at `0`. -/
inductive Good : ℕ → List Bool → Prop
  | nil : Good 0 []
  | down {h : ℕ} {l : List Bool} : Good h l → Good (h + 1) (false :: l)
  | up {h : ℕ} {l : List Bool} : Good (h + 1) l → Good h (true :: l)

/-- Dyck words. -/
def Dyck (x : List Bool) : Prop := Good 0 x

theorem Good.append {a h : ℕ} {u v : List Bool} (hu : Good a u) (hv : Good h v) :
    Good (a + h) (u ++ v) := by
  induction hu with
  | nil => simpa using hv
  | @down a l _ ih =>
    rw [show a + 1 + h = (a + h) + 1 by omega]; exact Good.down ih
  | @up a l _ ih =>
    exact Good.up (by rw [show a + h + 1 = a + 1 + h by omega]; exact ih)

theorem Dyck.append {u v : List Bool} (hu : Dyck u) (hv : Dyck v) : Dyck (u ++ v) := by
  show Good 0 (u ++ v); simpa using Good.append hu hv

theorem Dyck.node {u v : List Bool} (hu : Dyck u) (hv : Dyck v) :
    Dyck (true :: (u ++ false :: v)) := by
  have : Good 1 (u ++ false :: v) := by simpa using Good.append hu (Good.down hv)
  exact Good.up this

theorem Good.length_even {h : ℕ} {l : List Bool} (hl : Good h l) : ∃ m, l.length + h = 2 * m := by
  induction hl with
  | nil => exact ⟨0, rfl⟩
  | @down h l _ ih => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp; omega⟩
  | @up h l _ ih => obtain ⟨m, hm⟩ := ih; exact ⟨m, by simp; omega⟩

theorem Good.count {h : ℕ} {l : List Bool} (hl : Good h l) :
    l.count false = l.count true + h := by
  induction hl with
  | nil => rfl
  | @down h l _ ih => simp [List.count_cons]; omega
  | @up h l _ ih => simp [List.count_cons]; omega

/-- Split at the first step that goes below the start: `cut h z = some (d, r)` iff
`z = d ++ false :: r` and `Good h d`. -/
def cut : ℕ → List Bool → Option (List Bool × List Bool)
  | _, [] => none
  | 0, false :: r => some ([], r)
  | h + 1, false :: r => (cut h r).map fun p => (false :: p.1, p.2)
  | h, true :: r => (cut (h + 1) r).map fun p => (true :: p.1, p.2)

theorem cut_of_good {h : ℕ} {d : List Bool} (hd : Good h d) (r : List Bool) :
    cut h (d ++ false :: r) = some (d, r) := by
  induction hd with
  | nil => rfl
  | @down h l _ ih => simp [cut, ih]
  | @up h l _ ih => simp [cut, ih]

theorem cut_spec : ∀ (z : List Bool) (h : ℕ) (d r : List Bool), cut h z = some (d, r) →
    Good h d ∧ z = d ++ false :: r
  | [], _, _, _, hc => by simp [cut] at hc
  | false :: z, 0, d, r, hc => by
    simp [cut] at hc; obtain ⟨rfl, rfl⟩ := hc; exact ⟨Good.nil, rfl⟩
  | false :: z, h + 1, d, r, hc => by
    simp only [cut, Option.map_eq_some_iff] at hc
    obtain ⟨⟨d', r'⟩, h1, h2⟩ := hc
    simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨g, e⟩ := cut_spec z h d' r' h1
    exact ⟨Good.down g, by simp [e]⟩
  | true :: z, h, d, r, hc => by
    simp only [cut, Option.map_eq_some_iff] at hc
    obtain ⟨⟨d', r'⟩, h1, h2⟩ := hc
    simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨g, e⟩ := cut_spec z (h + 1) d' r' h1
    exact ⟨Good.up g, by simp [e]⟩

/-- Decomposition of a walk from height `h+1`. -/
theorem Good.split {h : ℕ} {l : List Bool} (hl : Good (h + 1) l) :
    ∃ u v, Dyck u ∧ Good h v ∧ l = u ++ false :: v := by
  obtain ⟨u, v, hc⟩ : ∃ u v, cut 0 l = some (u, v) := by
    -- the first time the walk reaches height `h` (relative `-1`)
    suffices H : ∀ (a : ℕ) (l : List Bool), Good (a + h + 1) l →
        ∃ u v, cut a l = some (u, v) from
      (H 0 l (by simpa using hl))
    intro a l hl'
    generalize hH : a + h + 1 = H at hl'
    induction hl' generalizing a with
    | nil => omega
    | @down H' l' _ ih =>
      cases a with
      | zero => exact ⟨[], l', rfl⟩
      | succ a =>
        obtain ⟨u, v, e⟩ := ih a (by omega)
        exact ⟨false :: u, v, by simp [cut, e]⟩
    | @up H' l' _ ih =>
      obtain ⟨u, v, e⟩ := ih (a + 1) (by omega)
      exact ⟨true :: u, v, by simp [cut, e]⟩
  obtain ⟨hu, rfl⟩ := cut_spec l 0 u v hc
  refine ⟨u, v, hu, ?_, rfl⟩
  -- the remaining walk goes from height `h` to `0`
  suffices H : ∀ (a : ℕ) (u : List Bool), Good a u → ∀ v, Good (a + h + 1) (u ++ false :: v) →
      Good h v from by simpa using H 0 u hu v (by simpa using hl)
  intro a u hu
  induction hu with
  | nil => intro v hv; cases hv with | down hv => simpa using hv
  | @down a l _ ih =>
    intro v hv
    have hv' : Good (a + 1 + h + 1) (false :: (l ++ false :: v)) := by simpa using hv
    rw [show a + 1 + h + 1 = (a + h + 1) + 1 by omega] at hv'
    cases hv' with | down hv' => exact ih v hv'
  | @up a l _ ih =>
    intro v hv
    have hv' : Good (a + h + 1) (true :: (l ++ false :: v)) := by simpa using hv
    cases hv' with | up hv' => exact ih v (by rw [show a + 1 + h + 1 = a + h + 1 + 1 by omega]; exact hv')

/-! ## Complement and mirror -/

/-- Complement of a bitstring. -/
def cpl (x : List Bool) : List Bool := x.map not

/-- Mirroring: complement of the reverse. -/
def mirror (x : List Bool) : List Bool := (cpl x).reverse

@[simp] theorem cpl_cpl (x : List Bool) : cpl (cpl x) = x := by simp [cpl, Function.comp_def]
@[simp] theorem mirror_mirror (x : List Bool) : mirror (mirror x) = x := by
  simp [mirror, cpl, List.map_reverse, Function.comp_def]
@[simp] theorem length_cpl (x : List Bool) : (cpl x).length = x.length := by simp [cpl]
@[simp] theorem length_mirror (x : List Bool) : (mirror x).length = x.length := by simp [mirror]
@[simp] theorem cpl_append (x y : List Bool) : cpl (x ++ y) = cpl x ++ cpl y := by simp [cpl]
@[simp] theorem cpl_cons (b : Bool) (x : List Bool) : cpl (b :: x) = (!b) :: cpl x := rfl
@[simp] theorem cpl_nil : cpl [] = [] := rfl
@[simp] theorem mirror_append (x y : List Bool) : mirror (x ++ y) = mirror y ++ mirror x := by
  simp [mirror]
@[simp] theorem mirror_cons (b : Bool) (x : List Bool) : mirror (b :: x) = mirror x ++ [!b] := by
  simp [mirror]
@[simp] theorem mirror_nil : mirror [] = [] := rfl

@[simp] theorem mirror_cpl (x : List Bool) : mirror (cpl x) = x.reverse := by simp [mirror]
@[simp] theorem reverse_mirror (x : List Bool) : (mirror x).reverse = cpl x := by simp [mirror]

theorem count_cpl (x : List Bool) : (cpl x).count true = x.count false := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [List.count_cons, ih]

theorem count_mirror (x : List Bool) : (mirror x).count true = x.count false := by
  simp [mirror, List.count_reverse, count_cpl]

theorem Dyck.mirror : ∀ (n : ℕ) (x : List Bool), x.length ≤ n → Dyck x → Dyck (MNW.mirror x)
  | _, [], _, _ => Good.nil
  | 0, _ :: _, hl, _ => by simp at hl
  | n + 1, b :: l, hl, hx => by
    cases hx with
    | up hx =>
      obtain ⟨u, v, hu, hv, rfl⟩ := Good.split (h := 0) hx
      have hu' := Dyck.mirror n u (by simp at hl; omega) hu
      have hv' := Dyck.mirror n v (by simp at hl; omega) hv
      have : MNW.mirror (true :: (u ++ false :: v)) =
          MNW.mirror v ++ true :: (MNW.mirror u ++ false :: []) := by simp
      rw [this]
      exact hv'.append (Dyck.node hu' Good.nil)

theorem dyck_mirror {x : List Bool} (hx : Dyck x) : Dyck (mirror x) := Dyck.mirror _ x le_rfl hx

/-! ## Induction on Dyck words through `1u0v` with the mirrored inner part -/

theorem dyck_induction (motive : List Bool → Prop) (h0 : motive [])
    (hs : ∀ u v, Dyck u → Dyck v → motive (mirror u) → motive v →
      motive (true :: (u ++ false :: v))) : ∀ x, Dyck x → motive x := by
  intro x
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx
    cases x with
    | nil => exact h0
    | cons b l =>
      cases hx with
      | up hx =>
        obtain ⟨u, v, hu, hv, rfl⟩ := Good.split (h := 0) hx
        simp at hn
        exact hs u v hu hv (ih _ (by simp; omega) _ rfl (dyck_mirror hu))
          (ih _ (by omega) _ rfl hv)

theorem good_cut_none {h : ℕ} {z : List Bool} (hz : Good h z) : cut h z = none := by
  induction hz with
  | nil => rfl
  | @down h l _ ih => simp [cut, ih]
  | @up h l _ ih => simp [cut, ih]

theorem count_le_of_cut_none : ∀ (z : List Bool) (h : ℕ), cut h z = none →
    z.count false ≤ z.count true + h
  | [], _, _ => by simp
  | false :: z, 0, hc => by simp [cut] at hc
  | false :: z, h + 1, hc => by
    simp only [cut, Option.map_eq_none_iff] at hc
    have := count_le_of_cut_none z h hc
    simp [List.count_cons]; omega
  | true :: z, h, hc => by
    simp only [cut, Option.map_eq_none_iff] at hc
    have := count_le_of_cut_none z (h + 1) hc
    simp [List.count_cons]; omega

theorem good_of_cut_none : ∀ (z : List Bool) (h : ℕ), cut h z = none →
    z.count false = z.count true + h → Good h z
  | [], h, _, he => by simp at he; subst he; exact Good.nil
  | false :: z, 0, hc, _ => by simp [cut] at hc
  | false :: z, h + 1, hc, he => by
    simp only [cut, Option.map_eq_none_iff] at hc
    exact Good.down (good_of_cut_none z h hc (by simp [List.count_cons] at he; omega))
  | true :: z, h, hc, he => by
    simp only [cut, Option.map_eq_none_iff] at hc
    exact Good.up (good_of_cut_none z (h + 1) hc (by simp [List.count_cons] at he; omega))

/-! ## The paths `P(x)` -/

/-- The vertex sequence of the path `P(x)` of [MNW, Sec. 2.3], via the recursion in the proof of
Lemma 2: for `x = 1u0v`, first `x`, then `1 w 1 v` with `mirror w` running along `P(mirror u)`,
then `0 ū 1 w` with `w` running along `P(v)`. -/
def path : List Bool → List (List Bool)
  | [] => [[]]
  | false :: l => [false :: l]
  | true :: l =>
    match h : cut 0 l with
    | none => [true :: l]
    | some (u, v) =>
      (true :: l) :: (((path (mirror u)).map fun w => true :: (mirror w ++ true :: v)) ++
        (path v).map fun w => false :: (cpl u ++ true :: w))
termination_by x => x.length
decreasing_by
  all_goals
    obtain ⟨-, e⟩ := cut_spec _ _ _ _ h
    subst e; simp <;> omega

theorem path_nil : path [] = [[]] := by rw [path]

theorem path_node {u v : List Bool} (hu : Dyck u) :
    path (true :: (u ++ false :: v)) = (true :: (u ++ false :: v)) ::
      (((path (mirror u)).map fun w => true :: (mirror w ++ true :: v)) ++
        (path v).map fun w => false :: (cpl u ++ true :: w)) := by
  rw [path]
  split
  · rename_i h; rw [cut_of_good hu] at h; simp at h
  · rename_i u' v' h; rw [cut_of_good hu] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; rfl

theorem length_path : ∀ x, Dyck x → (path x).length = x.length + 1 := by
  apply dyck_induction
  · simp [path_nil]
  · intro u v hu hv ihu ihv
    rw [path_node hu]; simp [ihu, ihv]; omega

theorem path_ne_nil (x : List Bool) (hx : Dyck x) : path x ≠ [] := by
  intro h; have := length_path x hx; simp [h] at this

theorem head_path : ∀ x, Dyck x → (path x).head? = some x := by
  intro x hx
  cases x with
  | nil => simp [path_nil]
  | cons b l =>
    cases hx with
    | up hx =>
      obtain ⟨u, v, hu, hv, rfl⟩ := Good.split (h := 0) hx
      rw [path_node hu]; simp

theorem getLast_path : ∀ x, Dyck x → (path x).getLast? = some (cpl x) := by
  apply dyck_induction
  · simp [path_nil]
  · intro u v hu hv _ ihv
    rw [path_node hu, List.getLast?_cons, List.getLast?_append, List.getLast?_map, ihv]
    simp

/-- Two bitstrings differ in exactly one bit. -/
def OneFlip (y z : List Bool) : Prop := ∃ (a b : List Bool) (c : Bool), y = a ++ c :: b ∧ z = a ++ (!c) :: b

theorem OneFlip.symm {y z : List Bool} (h : OneFlip y z) : OneFlip z y := by
  obtain ⟨a, b, c, rfl, rfl⟩ := h; exact ⟨a, b, !c, rfl, by simp⟩

theorem OneFlip.wrap {y z : List Bool} (h : OneFlip y z) (p q : List Bool) :
    OneFlip (p ++ y ++ q) (p ++ z ++ q) := by
  obtain ⟨a, b, c, rfl, rfl⟩ := h; exact ⟨p ++ a, b ++ q, c, by simp, by simp⟩

theorem OneFlip.mirror {y z : List Bool} (h : OneFlip y z) : OneFlip (mirror y) (mirror z) := by
  obtain ⟨a, b, c, rfl, rfl⟩ := h
  exact ⟨MNW.mirror b, MNW.mirror a, !c, by simp, by simp⟩

theorem chain_map_wrap (l : List (List Bool)) (hl : l.IsChain OneFlip) (p q : List Bool) :
    (l.map fun w => p ++ w ++ q).IsChain OneFlip := by
  rw [List.isChain_map]; exact hl.imp fun a b h => h.wrap p q

theorem chain_map_mirror (l : List (List Bool)) (hl : l.IsChain OneFlip) :
    (l.map mirror).IsChain OneFlip := by
  rw [List.isChain_map]; exact hl.imp fun a b h => h.mirror

theorem chain_path : ∀ x, Dyck x → (path x).IsChain OneFlip := by
  apply dyck_induction
  · simp [path_nil]
  · intro u v hu hv ihu ihv
    rw [path_node hu]
    have hm : ((path (mirror u)).map fun w => true :: (mirror w ++ true :: v)) =
        (((path (mirror u)).map mirror).map fun w => [true] ++ w ++ (true :: v)) := by
      simp [Function.comp_def]
    have hl : ((path v).map fun w => false :: (cpl u ++ true :: w)) =
        ((path v).map fun w => (false :: cpl u ++ [true]) ++ w ++ []) := by simp
    have c1 := chain_map_wrap _ (chain_map_mirror _ ihu) [true] (true :: v)
    have c2 := chain_map_wrap _ ihv (false :: cpl u ++ [true]) []
    rw [← hm] at c1; rw [← hl] at c2
    obtain ⟨a1, ha1⟩ : ∃ a, (path (mirror u)).head? = some a := ⟨_, head_path _ (dyck_mirror hu)⟩
    rw [List.isChain_cons, List.isChain_append]
    refine ⟨?_, c1, c2, ?_⟩
    · intro y hy
      rw [List.head?_append, List.head?_map, head_path _ (dyck_mirror hu)] at hy
      simp at hy; subst hy
      exact ⟨true :: u, v, false, by simp, by simp⟩
    · intro y hy z hz
      rw [List.getLast?_map, getLast_path _ (dyck_mirror hu)] at hy
      rw [List.head?_map, head_path _ hv] at hz
      simp at hy hz; subst hy; subst hz
      exact ⟨[], cpl u ++ true :: v, true, by simp [mirror], by simp⟩

theorem count_add (x : List Bool) : x.count true + x.count false = x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [List.count_cons] <;> omega

theorem count_mirror_false (x : List Bool) : (mirror x).count true + x.count true = x.length := by
  rw [count_mirror]; have := count_add x; omega

theorem count_cpl' (x : List Bool) : (cpl x).count true + x.count true = x.length := by
  rw [count_cpl]; have := count_add x; omega

theorem Dyck.count {x : List Bool} (hx : Dyck x) : 2 * x.count true = x.length := by
  have h1 := Good.count hx; have h2 := count_add x; omega

/-- Every vertex of `P(x)` has the length of `x` and weight `|x|/2` or `|x|/2 + 1`. -/
theorem mem_path : ∀ x, Dyck x → ∀ y ∈ path x, y.length = x.length ∧
    (2 * y.count true = x.length ∨ 2 * y.count true = x.length + 2) := by
  apply dyck_induction
  · simp [path_nil]
  · intro u v hu hv ihu ihv y hy
    rw [path_node hu] at hy
    have cu := hu.count; have cv := hv.count
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hy
    rcases hy with rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · refine ⟨rfl, Or.inl ?_⟩
      simp [List.count_cons]; omega
    · obtain ⟨h1, h2⟩ := ihu w hw
      have := count_mirror_false w
      simp only [length_mirror] at h1 h2
      refine ⟨by simp; omega, ?_⟩
      simp [List.count_cons]; omega
    · obtain ⟨h1, h2⟩ := ihv w hw
      have := count_cpl' u
      refine ⟨by simp; omega, ?_⟩
      simp [List.count_cons]; omega

/-! ## Lemma 2: the paths partition the middle levels (decoding) -/

/-- Inverse of `(x, i) ↦ P(x)_i`, following the three cases in the proof of Lemma 2. -/
def decode : List Bool → List Bool × ℕ
  | [] => ([], 0)
  | false :: l =>
    match h : cut 0 (cpl l) with
    | none => ([], 0)
    | some (u, w') =>
      let p := decode (cpl w')
      (true :: (u ++ false :: p.1), u.length + 2 + p.2)
  | true :: l =>
    match h : cut 0 (mirror (true :: l)) with
    | none => (true :: l, 0)
    | some (a, b) =>
      let p := decode b.dropLast
      (true :: (mirror p.1 ++ false :: mirror a), p.2 + 1)
termination_by y => y.length
decreasing_by
  · obtain ⟨-, e⟩ := cut_spec _ _ _ _ h
    have := congrArg List.length e; simp at this; simp; omega
  · obtain ⟨-, e⟩ := cut_spec _ _ _ _ h
    have := congrArg List.length e; simp at this; simp; omega

theorem decode_false {l u w : List Bool} (h : cut 0 (cpl l) = some (u, w)) :
    decode (false :: l) = (true :: (u ++ false :: (decode (cpl w)).1),
      u.length + 2 + (decode (cpl w)).2) := by
  rw [decode]; split <;> rename_i h'
  · rw [h] at h'; simp at h'
  · rw [h] at h'; simp at h'; obtain ⟨rfl, rfl⟩ := h'; rfl

theorem decode_true_none {l : List Bool} (h : cut 0 (mirror (true :: l)) = none) :
    decode (true :: l) = (true :: l, 0) := by
  rw [decode]; split <;> rename_i h'
  · rfl
  · rw [h] at h'; simp at h'

theorem decode_true_some {l a b : List Bool} (h : cut 0 (mirror (true :: l)) = some (a, b)) :
    decode (true :: l) = (true :: (mirror (decode b.dropLast).1 ++ false :: mirror a),
      (decode b.dropLast).2 + 1) := by
  rw [decode]; split <;> rename_i h'
  · rw [h] at h'; simp at h'
  · rw [h] at h'; simp at h'; obtain ⟨rfl, rfl⟩ := h'; rfl

/-- `decode` inverts the paths. -/
theorem decode_path : ∀ x, Dyck x → ∀ i (hi : i < (path x).length),
    decode ((path x)[i]) = (x, i) := by
  apply dyck_induction
  · intro i hi; simp [path_nil] at hi; subst hi; simp [path_nil, decode]
  · intro u v hu hv ihu ihv i hi
    have hu' := dyck_mirror hu
    have Lu := length_path _ hu'; have Lv := length_path _ hv
    simp only [path_node hu] at hi ⊢
    rcases i with _ | i
    · simp only [List.getElem_cons_zero]
      apply decode_true_none
      apply good_cut_none
      have : mirror (true :: (u ++ false :: v)) = mirror v ++ true :: (mirror u ++ [false]) := by
        simp
      rw [this]; exact Dyck.append (dyck_mirror hv) (Dyck.node hu' Good.nil)
    · simp only [List.getElem_cons_succ]
      simp only [List.length_cons, List.length_append, List.length_map] at hi
      by_cases hi1 : i < (path (mirror u)).length
      · rw [List.getElem_append_left (by simpa using hi1), List.getElem_map]
        set w := (path (mirror u))[i]
        have hcut : cut 0 (mirror (true :: (mirror w ++ true :: v))) = some (mirror v, w ++ [false]) := by
          have : mirror (true :: (mirror w ++ true :: v)) = mirror v ++ false :: (w ++ [false]) := by
            simp
          rw [this]; exact cut_of_good (dyck_mirror hv) _
        rw [decode_true_some hcut]
        simp only [List.dropLast_concat]
        rw [ihu i hi1]; simp
      · rw [List.getElem_append_right (by simpa using hi1), List.getElem_map]
        simp only [List.length_map]
        set j := i - (path (mirror u)).length
        have hj : j < (path v).length := by omega
        set w := (path v)[j]
        have hcut : cut 0 (cpl (cpl u ++ true :: w)) = some (u, cpl w) := by
          simp only [cpl_append, cpl_cpl, cpl_cons, Bool.not_true]
          exact cut_of_good hu _
        rw [decode_false hcut, cpl_cpl, ihv j hj]
        simp only [Prod.mk.injEq, true_and]
        simp only [j, Lu, length_mirror] at hi1 ⊢; omega

theorem count_cpl_false (x : List Bool) : (cpl x).count false = x.count true := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [List.count_cons, ih]

/-- Every middle-level bitstring is on some path: `decode` is a right inverse. -/
theorem path_decode : ∀ n (y : List Bool), y.length ≤ n →
    (2 * y.count true = y.length ∨ 2 * y.count true = y.length + 2) →
    Dyck (decode y).1 ∧ (decode y).1.length = y.length ∧
      (path (decode y).1)[(decode y).2]? = some y := by
  intro n
  induction n with
  | zero =>
    intro y hy _
    have : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [decode, path_nil, Good.nil, Dyck]
  | succ n ih =>
    intro y hyl hy
    match y with
    | [] => simp [decode, path_nil, Good.nil, Dyck]
    | false :: l =>
      have hy0 : 2 * l.count true = l.length + 1 ∨ 2 * l.count true = l.length + 3 := by
        simpa [List.count_cons] using hy
      have hl0 : l.length ≤ n := by simpa using hyl
      obtain ⟨u, w', hc⟩ : ∃ u w', cut 0 (cpl l) = some (u, w') := by
        match hc : cut 0 (cpl l) with
        | none =>
          have h1 := count_le_of_cut_none _ _ hc
          rw [count_cpl, count_cpl_false] at h1
          have h2 := count_add l
          omega
        | some (u, w') => exact ⟨u, w', rfl⟩
      obtain ⟨hu, he⟩ := cut_spec _ _ _ _ hc
      have hl' : l = cpl u ++ true :: cpl w' := by
        have := congrArg cpl he; simpa using this
      subst hl'
      have hcu := hu.count
      have hcu' := count_add u
      have h1 := count_cpl' u
      have hy1 : 2 * ((cpl u).count true + (cpl w').count true + 1) =
          u.length + w'.length + 2 ∨ 2 * ((cpl u).count true + (cpl w').count true + 1) =
          u.length + w'.length + 4 := by
        simp [List.count_cons, List.count_append] at hy0; omega
      have hl1 : u.length + w'.length + 1 ≤ n := by simp at hl0; omega
      have hw : 2 * (cpl w').count true = (cpl w').length ∨
          2 * (cpl w').count true = (cpl w').length + 2 := by
        rw [length_cpl]; omega
      obtain ⟨hv, hvl, hvp⟩ := ih (cpl w') (by simp; omega) hw
      rw [decode_false hc]
      refine ⟨Dyck.node hu hv, by simp [hvl], ?_⟩
      rw [path_node hu]
      have Lu := length_path _ (dyck_mirror hu)
      rw [show u.length + 2 + (decode (cpl w')).2 =
          ((path (mirror u)).length + (decode (cpl w')).2) + 1 by rw [Lu]; simp; omega]
      rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp), List.length_map]
      simp only [Nat.add_sub_cancel_left, List.getElem?_map, hvp, Option.map_some]
    | true :: l =>
      have hy0 : 2 * l.count true + 2 = l.length + 1 ∨ 2 * l.count true + 2 = l.length + 3 := by
        simp [List.count_cons] at hy; omega
      have hl0 : l.length ≤ n := by simpa using hyl
      match hc : cut 0 (mirror (true :: l)) with
      | none =>
        have h1 := count_le_of_cut_none _ _ hc
        have h2 := count_mirror (true :: l)
        have h3 := count_add (mirror (true :: l))
        have h4 := count_add l
        simp only [length_mirror] at h3
        simp [List.count_cons] at h2 h3
        have hd : Dyck (mirror (true :: l)) := good_of_cut_none _ _ hc (by
          simp [List.count_cons] at h1 ⊢; omega)
        have hd' : Dyck (true :: l) := by simpa using dyck_mirror hd
        rw [decode_true_none hc]
        refine ⟨hd', rfl, ?_⟩
        have := head_path _ hd'
        rwa [List.head?_eq_getElem?] at this
      | some (a, b) =>
        obtain ⟨ha, he⟩ := cut_spec _ _ _ _ hc
        obtain ⟨m, hm⟩ := Good.length_even ha
        have hlen := congrArg List.length he
        simp only [length_mirror, List.length_cons, List.length_append] at hlen
        rcases List.eq_nil_or_concat b with hb | ⟨b', c, rfl⟩
        · subst hb; simp at hlen; omega
        · simp only [List.concat_eq_append] at *
          have hy' : true :: l = (!c) :: (mirror b' ++ true :: mirror a) := by
            have := congrArg mirror he; simpa using this
          have hc' : c = false := by simp at hy'; cases c <;> simp_all
          subst hc'
          simp at hy'; subst hy'
          have hca := ha.count
          have hca' := count_add a
          have h1 := count_mirror_false b'
          have hct : (true :: (mirror b' ++ true :: mirror a)).count true =
              (mirror b').count true + (mirror a).count true + 2 := by
            simp [List.count_cons, List.count_append]; omega
          have hlen' : (true :: (mirror b' ++ true :: mirror a)).length =
              b'.length + a.length + 2 := by simp; omega
          have h2 := count_mirror_false a
          rw [hct, hlen'] at hy
          have hw : 2 * b'.count true = b'.length ∨ 2 * b'.count true = b'.length + 2 := by
            omega
          obtain ⟨hv, hvl, hvp⟩ := ih b' (by simp at hl0; omega) hw
          rw [decode_true_some hc]
          simp only [List.dropLast_concat]
          have hma := dyck_mirror ha
          refine ⟨Dyck.node (dyck_mirror hv) hma, by simp [hvl], ?_⟩
          rw [path_node (dyck_mirror hv), List.getElem?_cons_succ, mirror_mirror]
          have hlt : (decode b').2 < (path (decode b').1).length := by
            rcases h : (path (decode b').1)[(decode b').2]? with _ | z
            · rw [h] at hvp; simp at hvp
            · exact (List.getElem?_eq_some_iff.mp h).1
          rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hvp]
          simp

/-! ## The equivalence `Σ x ∈ D_k, [0, 2k] ≃ B_k` (Lemma 2) -/

/-- Dyck words of length `2k`. -/
abbrev Dk (k : ℕ) := {x : List Bool // Dyck x ∧ x.length = 2 * k}

/-- The middle levels `B_k`: length `2k`, weight `k` or `k+1`. -/
abbrev Bk (k : ℕ) := {y : List Bool // y.length = 2 * k ∧
  (2 * y.count true = 2 * k ∨ 2 * y.count true = 2 * k + 2)}

theorem path_lt {k : ℕ} (x : Dk k) (i : Fin (2 * k + 1)) : i.1 < (path x.1).length := by
  rw [length_path _ x.2.1, x.2.2]; exact i.2

/-- `(x, i) ↦ P(x)_i`. -/
def enc {k : ℕ} (p : Σ _ : Dk k, Fin (2 * k + 1)) : Bk k :=
  ⟨(path p.1.1)[p.2.1]'(path_lt p.1 p.2), by
    have := mem_path p.1.1 p.1.2.1 _ (List.getElem_mem (path_lt p.1 p.2))
    rw [p.1.2.2] at this; exact this⟩

theorem decode_spec {k : ℕ} (y : Bk k) : Dyck (decode y.1).1 ∧ (decode y.1).1.length = 2 * k ∧
    (decode y.1).2 < 2 * k + 1 ∧ (path (decode y.1).1)[(decode y.1).2]? = some y.1 := by
  obtain ⟨h1, h2, h3⟩ := path_decode _ y.1 le_rfl (by rw [y.2.1]; exact y.2.2)
  refine ⟨h1, by rw [h2, y.2.1], ?_, h3⟩
  have := (List.getElem?_eq_some_iff.mp h3).1
  rw [length_path _ h1, h2, y.2.1] at this; exact this

/-- `y ↦ (x, i)` with `y = P(x)_i`. -/
def dec {k : ℕ} (y : Bk k) : Σ _ : Dk k, Fin (2 * k + 1) :=
  ⟨⟨(decode y.1).1, (decode_spec y).1, (decode_spec y).2.1⟩, ⟨(decode y.1).2, (decode_spec y).2.2.1⟩⟩

/-- Lemma 2 of [MNW]: the paths `P(x)`, `x ∈ D_k`, partition `B_k`. -/
def pathEquiv (k : ℕ) : (Σ _ : Dk k, Fin (2 * k + 1)) ≃ Bk k where
  toFun := enc
  invFun := dec
  left_inv p := by
    obtain ⟨x, i⟩ := p
    have := decode_path x.1 x.2.1 i.1 (path_lt x i)
    simp only [dec, enc] at this ⊢
    ext <;> simp [this]
  right_inv y := by
    apply Subtype.ext
    have h := (decode_spec y).2.2.2
    simp only [enc, dec]
    exact (List.getElem?_eq_some_iff.mp h).2

/-! ## The bijection `B_k ≃ V(K(2k+1, k))` of Lemma 1 -/

/-- Kneser graph (local copy of the statement's definition). -/
def kneser (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1

/-- Positions of `1`s. -/
def ofL (n : ℕ) (l : List Bool) : Finset (Fin n) := Finset.univ.filter fun i => l.getD i false = true

/-- Characteristic list. -/
def toL (n : ℕ) (s : Finset (Fin n)) : List Bool := List.ofFn fun i => decide (i ∈ s)

theorem length_toL (n : ℕ) (s : Finset (Fin n)) : (toL n s).length = n := by simp [toL]

theorem ofL_toL (n : ℕ) (s : Finset (Fin n)) : ofL n (toL n s) = s := by
  ext i; simp [ofL, toL, List.getD_eq_getElem?_getD]

theorem toL_ofL (n : ℕ) (l : List Bool) (hl : l.length = n) : toL n (ofL n l) = l := by
  subst hl
  apply List.ext_getElem (by simp [toL])
  intro i h1 h2
  simp [toL, ofL, List.getD_eq_getElem?_getD, h2]

theorem card_ofL : ∀ (l : List Bool), (ofL l.length l).card = l.count true
  | [] => by simp [ofL]
  | b :: l => by
    have ih := card_ofL l
    simp only [ofL] at ih ⊢
    show (Finset.univ.filter fun i : Fin (l.length + 1) => (b :: l).getD i false = true).card = _
    rw [Fin.card_filter_univ_succ']
    simp only [List.length_cons, Fin.val_zero, List.getD_cons_zero, Fin.val_succ,
      List.getD_cons_succ, ih, List.count_cons]
    cases b <;> simp; omega

theorem card_ofL' (n : ℕ) (l : List Bool) (hl : l.length = n) : (ofL n l).card = l.count true := by
  subst hl; exact card_ofL l

/-- Lists that never have a `1` in the same position. -/
def LDisj (l₁ l₂ : List Bool) : Prop := ∀ i, ¬ (l₁.getD i false = true ∧ l₂.getD i false = true)

theorem LDisj.append {a b c d : List Bool} (h : a.length = c.length) (h1 : LDisj a c)
    (h2 : LDisj b d) : LDisj (a ++ b) (c ++ d) := by
  intro i
  by_cases hi : i < a.length
  · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (h ▸ hi)]; exact h1 i
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), h]
    exact h2 _

theorem LDisj.cpl (x : List Bool) : LDisj x (MNW.cpl x) := by
  intro i
  by_cases hi : i < x.length
  · simp [MNW.cpl, List.getD_eq_getElem?_getD, hi]
  · have h1 : x[i]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD_eq_getElem?_getD, h1]

theorem LDisj.symm {a b : List Bool} (h : LDisj a b) : LDisj b a := fun i hi => h i ⟨hi.2, hi.1⟩

theorem LDisj.cons {a b : List Bool} {c d : Bool} (hcd : ¬ (c = true ∧ d = true)) (h : LDisj a b) :
    LDisj (c :: a) (d :: b) := by
  intro i; cases i with
  | zero => simpa using hcd
  | succ i => simpa using h i

theorem disjoint_ofL {n : ℕ} {l₁ l₂ : List Bool} (h : LDisj l₁ l₂) : Disjoint (ofL n l₁) (ofL n l₂) := by
  rw [Finset.disjoint_left]; intro i h1 h2
  simp only [ofL, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact h i ⟨h1, h2⟩

/-- Lemma 1 of [MNW]: `x ↦ x0` on weight `k`, `x ↦ x̄1` on weight `k+1`. -/
def ext (k : ℕ) (y : List Bool) : List Bool :=
  if 2 * y.count true = 2 * k then y ++ [false] else cpl y ++ [true]

/-- Inverse of `ext`. -/
def unext (l : List Bool) : List Bool :=
  if l.getLast? = some false then l.dropLast else cpl l.dropLast

theorem ext_spec {k : ℕ} (y : Bk k) : (ext k y.1).length = 2 * k + 1 ∧ (ext k y.1).count true = k := by
  have := count_cpl' y.1
  unfold ext; split_ifs with h
  · simp [y.2.1]; omega
  · simp [y.2.1, List.count_append]; rcases y.2.2 with h' | h' <;> [exact absurd h' h; omega]

theorem unext_ext {k : ℕ} (y : Bk k) : unext (ext k y.1) = y.1 := by
  unfold ext unext; split_ifs <;> simp_all

/-- `B_k ≃ V(K(2k+1, k))`. -/
def kEquiv (k : ℕ) : Bk k ≃ {s : Finset (Fin (2 * k + 1)) // s.card = k} where
  toFun y := ⟨ofL _ (ext k y.1), by rw [card_ofL' _ _ (ext_spec y).1, (ext_spec y).2]⟩
  invFun s := ⟨unext (toL _ s.1), by
    have hl := length_toL _ s.1
    have hc : (toL _ s.1).count true = k := by
      have := card_ofL' _ _ hl; rw [ofL_toL] at this; exact this.symm.trans s.2
    obtain ⟨l', b, he⟩ := (List.eq_nil_or_concat (toL _ s.1)).resolve_left (by
      intro h; rw [h] at hl; simp at hl)
    simp only [List.concat_eq_append] at he
    rw [he] at hl hc ⊢
    simp at hl
    have := count_cpl' l'
    cases b <;> simp [unext, List.count_append] at hc ⊢ <;> refine ⟨by omega, by omega⟩⟩
  left_inv y := by
    apply Subtype.ext; simp only
    rw [toL_ofL _ _ (ext_spec y).1, unext_ext]
  right_inv s := by
    apply Subtype.ext; simp only
    have hl := length_toL _ s.1
    have hc : (toL _ s.1).count true = k := by
      have := card_ofL' _ _ hl; rw [ofL_toL] at this; exact this.symm.trans s.2
    obtain ⟨l', b, he⟩ := (List.eq_nil_or_concat (toL _ s.1)).resolve_left (by
      intro h; rw [h] at hl; simp at hl)
    simp only [List.concat_eq_append] at he
    have key : ext k (unext (toL _ s.1)) = toL _ s.1 := by
      rw [he] at hl hc ⊢
      simp at hl
      have := count_cpl' l'
      cases b <;> simp [unext, ext, List.count_append] at hc ⊢
      · omega
      · intro h; omega
    rw [key, ofL_toL]

/-! ## The cycle factor `𝒞_k` as a permutation of `V(K(2k+1, k))` -/

open Equiv

/-- Rotation inside every fibre: `(x, i) ↦ (x, i+1 mod 2k+1)`. -/
def rot (k : ℕ) : Perm (Σ _ : Dk k, Fin (2 * k + 1)) :=
  Perm.sigmaCongrRightHom _ fun _ => finRotate (2 * k + 1)

theorem rot_zpow_apply (k : ℕ) (m : ℤ) (p : Σ _ : Dk k, Fin (2 * k + 1)) :
    (rot k ^ m) p = ⟨p.1, (finRotate (2 * k + 1) ^ m) p.2⟩ := by
  rw [rot, ← map_zpow]
  rfl

/-- `(x, i) ↦ P(x)_i ↦ V(K(2k+1,k))`. -/
def fullEquiv (k : ℕ) : (Σ _ : Dk k, Fin (2 * k + 1)) ≃ {s : Finset (Fin (2 * k + 1)) // s.card = k} :=
  (pathEquiv k).trans (kEquiv k)

/-- The cycle factor of [MNW]: `C(x) = P(x)` closed by the edge `{x̄, x}`. -/
def factor (k : ℕ) : Perm {s : Finset (Fin (2 * k + 1)) // s.card = k} :=
  (fullEquiv k).permCongr (rot k)

theorem factor_zpow_apply (k : ℕ) (m : ℤ) (p : Σ _ : Dk k, Fin (2 * k + 1)) :
    (factor k ^ m) (fullEquiv k p) = fullEquiv k ((rot k ^ m) p) := by
  induction m using Int.induction_on generalizing p with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, ← ih]
    simp [factor, Equiv.permCongr_apply]
  | pred m ih =>
    rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, ← ih]
    congr 1
    rw [Perm.inv_eq_iff_eq]
    simp [factor, Equiv.permCongr_apply]

/-- The cycles of the factor are exactly the `C(x)`, `x ∈ D_k`. -/
theorem sameCycle_factor (k : ℕ) (p q : Σ _ : Dk k, Fin (2 * k + 1)) :
    (factor k).SameCycle (fullEquiv k p) (fullEquiv k q) ↔ p.1 = q.1 := by
  constructor
  · rintro ⟨m, hm⟩
    rw [factor_zpow_apply] at hm
    have := congrArg Sigma.fst ((fullEquiv k).injective hm)
    rw [rot_zpow_apply] at this; exact this
  · intro h
    obtain ⟨x, i⟩ := p; obtain ⟨y, j⟩ := q
    simp only at h; subst h
    have hc : (finRotate (2 * k + 1)).SameCycle i j := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨0, Fin.ext (by have := i.2; have := j.2; simp)⟩
      · exact (isCycle_finRotate_of_le (by omega)).sameCycle
          (by rw [← Perm.mem_support, support_finRotate_of_le (by omega)]; simp)
          (by rw [← Perm.mem_support, support_finRotate_of_le (by omega)]; simp)
    obtain ⟨m, hm⟩ := hc
    exact ⟨m, by rw [factor_zpow_apply, rot_zpow_apply]; simp [hm]⟩

/-! ## Adjacency -/

theorem kneser_adj_of_disj {k : ℕ} (hk : 1 ≤ k) (y z : Bk k) (h : LDisj (ext k y.1) (ext k z.1)) :
    (kneser (2 * k + 1) k).Adj (kEquiv k y) (kEquiv k z) := by
  have hd : Disjoint (kEquiv k y).1 (kEquiv k z).1 := disjoint_ofL h
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨?_, Or.inl hd⟩
  intro he
  rw [he, disjoint_self, Finset.bot_eq_empty] at hd
  have := (kEquiv k z).2; rw [hd] at this; simp at this; omega

theorem count_flip (a b : List Bool) (c : Bool) :
    (a ++ (!c) :: b).count true + (if c then 1 else 0) = (a ++ c :: b).count true + (if c then 0 else 1) := by
  cases c <;> simp [List.count_append, List.count_cons] <;> omega

theorem ldisj_flip (a b : List Bool) :
    LDisj ((a ++ false :: b) ++ [false]) (cpl (a ++ true :: b) ++ [true]) := by
  simp only [cpl_append, cpl_cons, Bool.not_true, List.append_assoc]
  refine LDisj.append (by simp) (LDisj.cpl a) ?_
  simp only [List.cons_append]
  refine LDisj.cons (by simp) (LDisj.append (by simp) (LDisj.cpl b) (LDisj.cons (by simp) ?_))
  intro i; simp

theorem kneser_adj_flip {k : ℕ} (hk : 1 ≤ k) (y z : Bk k) (h : OneFlip y.1 z.1) :
    (kneser (2 * k + 1) k).Adj (kEquiv k y) (kEquiv k z) := by
  obtain ⟨a, b, c, hy, hz⟩ := h
  have hc := count_flip a b c
  have hyb := y.2.2; have hzb := z.2.2
  rw [hy] at hyb; rw [hz] at hzb
  cases c with
  | false =>
    apply kneser_adj_of_disj hk
    have e1 : ext k y.1 = (a ++ false :: b) ++ [false] := by
      rw [ext, if_pos (by rw [hy]; simp at hc hyb hzb ⊢; omega), hy]
    have e2 : ext k z.1 = cpl (a ++ true :: b) ++ [true] := by
      rw [ext, if_neg (by rw [hz]; simp at hc hyb hzb ⊢; omega), hz]; rfl
    rw [e1, e2]; exact ldisj_flip a b
  | true =>
    apply SimpleGraph.Adj.symm
    apply kneser_adj_of_disj hk
    have e1 : ext k z.1 = (a ++ false :: b) ++ [false] := by
      rw [ext, if_pos (by rw [hz]; simp at hc hyb hzb ⊢; omega), hz]; rfl
    have e2 : ext k y.1 = cpl (a ++ true :: b) ++ [true] := by
      rw [ext, if_neg (by rw [hy]; simp at hc hyb hzb ⊢; omega), hy]
    rw [e1, e2]; exact ldisj_flip a b

theorem kneser_adj_cpl {k : ℕ} (hk : 1 ≤ k) (y z : Bk k) (hz : z.1 = cpl y.1)
    (hy : 2 * y.1.count true = 2 * k) : (kneser (2 * k + 1) k).Adj (kEquiv k y) (kEquiv k z) := by
  apply kneser_adj_of_disj hk
  have hz' : 2 * z.1.count true = 2 * k := by
    have := count_cpl' y.1; rw [hz]; have := y.2.1; omega
  rw [ext, ext, if_pos hy, if_pos hz', hz]
  exact LDisj.append (by simp) (LDisj.cpl _) (by intro i; simp)

/-- Every arc of the factor is an edge of `K(2k+1, k)`. -/
theorem factor_adj {k : ℕ} (hk : 1 ≤ k) (z : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    (kneser (2 * k + 1) k).Adj z (factor k z) := by
  obtain ⟨⟨x, i⟩, rfl⟩ := (fullEquiv k).surjective z
  have h1 := factor_zpow_apply k 1 ⟨x, i⟩
  have h2 := rot_zpow_apply k 1 ⟨x, i⟩
  simp only [zpow_one] at h1 h2
  rw [h1, h2]
  simp only [fullEquiv, Equiv.trans_apply]
  by_cases hi : i.1 < 2 * k
  · apply kneser_adj_flip hk
    have hr : ((finRotate (2 * k + 1)) i).1 = i.1 + 1 := by
      rw [finRotate_succ_apply]; simp [Fin.val_add_one_of_lt (show i < Fin.last _ from hi)]
    simp only [pathEquiv, Equiv.coe_fn_mk, enc]
    have hc := List.IsChain.getElem (chain_path x.1 x.2.1) i.1 (by
      rw [length_path _ x.2.1, x.2.2]; omega)
    simp only [hr]; exact hc
  · have hi' : i = Fin.last _ := Fin.ext (by simp; omega)
    subst hi'
    rw [finRotate_last]
    apply SimpleGraph.Adj.symm
    apply kneser_adj_cpl hk
    · simp only [pathEquiv, Equiv.coe_fn_mk, enc, Fin.val_last, Fin.val_zero]
      have h0 := head_path x.1 x.2.1
      have hl := getLast_path x.1 x.2.1
      rw [List.head?_eq_getElem?] at h0
      rw [List.getLast?_eq_getElem?, length_path _ x.2.1, x.2.2] at hl
      simp only [Nat.add_sub_cancel] at hl
      have e0 := (List.getElem?_eq_some_iff.mp h0).2
      have el := (List.getElem?_eq_some_iff.mp hl).2
      simp only [e0, el]
    · simp only [pathEquiv, Equiv.coe_fn_mk, enc, Fin.val_zero]
      have h0 := head_path x.1 x.2.1
      rw [List.head?_eq_getElem?] at h0
      have e0 := (List.getElem?_eq_some_iff.mp h0).2
      simp only [e0]
      rw [x.2.1.count, x.2.2]

/-! ## Path identities for the flip closure ([MNW, proof of Lemma 4]) -/

/-- `π(xy) = (π(x), |x| + π(y))` in path form. -/
theorem path_append : ∀ x, Dyck x → ∀ y, Dyck y →
    path (x ++ y) = (path x).map (· ++ y) ++ ((path y).map (cpl x ++ ·)).tail := by
  apply dyck_induction
  · intro y hy
    obtain ⟨t, ht⟩ : ∃ t, path y = y :: t := by
      have h := head_path y hy
      cases hp : path y with
      | nil => rw [hp] at h; simp at h
      | cons a t => rw [hp] at h; simp at h; exact ⟨t, by rw [h]⟩
    simp [path_nil, ht]
  · intro u v hu hv _ ihv y hy
    have e : true :: (u ++ false :: v) ++ y = true :: (u ++ false :: (v ++ y)) := by simp
    rw [e, path_node hu, path_node hu, ihv y hy]
    simp only [List.map_cons, List.map_append, List.map_map, List.cons_append, List.append_assoc,
      List.cons.injEq, true_and]
    congr 1
    · apply List.map_congr_left; intro w _; simp
    · congr 1
      · apply List.map_congr_left; intro w _; simp
      · rw [← List.map_tail, ← List.map_tail, List.map_map]
        apply List.map_congr_left; intro w _; simp [cpl]

/-- The path of `1x0`. -/
theorem path_wrap (x : List Bool) (hx : Dyck x) :
    path (true :: (x ++ [false])) = (true :: (x ++ [false])) ::
      ((path (mirror x)).map fun w => true :: (mirror w ++ [true])) ++ [false :: (cpl x ++ [true])] := by
  have := path_node (v := []) hx
  rw [path_nil] at this
  simpa using this

/-! ## Flippable tuples at the level of bitstrings and their closure ([MNW, Lemma 4]) -/

/-- `{a, b}` is the edge of `P(x)` between positions `i` and `i+1`. -/
def PathArc (x : List Bool) (i : ℕ) (a b : List Bool) : Prop :=
  ((path x)[i]? = some a ∧ (path x)[i + 1]? = some b) ∨
  ((path x)[i]? = some b ∧ (path x)[i + 1]? = some a)

/-- A flippable tuple of marked Dyck words `(x, i)` (mark = path position): a flipping cycle
`(q₀, p₀, q₁, p₁, …)` with `{q_j, p_j}` the marked path edges and one-bit flips `p_j ~ q_{j+1}`,
`p_last ~ q₀`. -/
def LFlippable (t : List (List Bool × ℕ)) : Prop :=
  ∃ (q0 p0 : List Bool) (L : List (List Bool × List Bool)),
    List.Forall₂ (fun e xi => PathArc xi.1 xi.2 e.1 e.2) ((q0, p0) :: L) t ∧
    ((q0, p0) :: L).IsChain (fun e f => OneFlip e.2 f.1) ∧
    OneFlip (((q0, p0) :: L).getLast (by simp)).2 q0

theorem forall₂_map_both {β γ β' γ' : Type*} {R : β → γ → Prop} {S : β' → γ' → Prop}
    (f : β → β') (g : γ → γ') (H : ∀ a b, R a b → S (f a) (g b)) :
    ∀ {l₁ : List β} {l₂ : List γ}, List.Forall₂ R l₁ l₂ → List.Forall₂ S (l₁.map f) (l₂.map g)
  | _, _, .nil => .nil
  | _, _, .cons h hl => .cons (H _ _ h) (forall₂_map_both f g H hl)

theorem forall₂_mem_right {β γ : Type*} {R : β → γ → Prop} :
    ∀ {l₁ : List β} {l₂ : List γ}, List.Forall₂ R l₁ l₂ →
      List.Forall₂ (fun a b => R a b ∧ b ∈ l₂) l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons h hl => .cons ⟨h, by simp⟩ ((forall₂_mem_right hl).imp fun _ _ h' => ⟨h'.1, by simp [h'.2]⟩)

/-- Transport of flippable tuples along a vertex map that maps marked path edges to marked path
edges and preserves one-bit flips. -/
theorem LFlippable.map (φ : List Bool → List Bool) (hφ : ∀ a b, OneFlip a b → OneFlip (φ a) (φ b))
    (g : List Bool × ℕ → List Bool × ℕ) (t : List (List Bool × ℕ))
    (hg : ∀ xi ∈ t, ∀ a b, PathArc xi.1 xi.2 a b → PathArc (g xi).1 (g xi).2 (φ a) (φ b))
    (h : LFlippable t) : LFlippable (t.map g) := by
  obtain ⟨q0, p0, L, hF, hch, hcl⟩ := h
  refine ⟨φ q0, φ p0, L.map fun e => (φ e.1, φ e.2), ?_, ?_, ?_⟩
  · have := forall₂_map_both (S := fun e xi => PathArc xi.1 xi.2 e.1 e.2)
      (fun e => (φ e.1, φ e.2)) g (fun e xi h => hg xi h.2 e.1 e.2 h.1) (forall₂_mem_right hF)
    simpa using this
  · have := List.isChain_map (f := fun e : List Bool × List Bool => (φ e.1, φ e.2))
      (R := fun e f => OneFlip e.2 f.1) (l := (q0, p0) :: L)
    simp only [List.map_cons] at this
    rw [this]; exact hch.imp fun a b h => hφ _ _ h
  · have hc := hφ _ _ hcl
    have e : ((φ q0, φ p0) :: L.map fun e => (φ e.1, φ e.2)) =
        ((q0, p0) :: L).map (fun e => (φ e.1, φ e.2)) := rfl
    simp only [e, List.getLast_map]
    exact hc

theorem oneFlip_prepend (u : List Bool) (a b : List Bool) (h : OneFlip a b) :
    OneFlip (u ++ a) (u ++ b) := by simpa using h.wrap u []

theorem oneFlip_append (v : List Bool) (a b : List Bool) (h : OneFlip a b) :
    OneFlip (a ++ v) (b ++ v) := by simpa using h.wrap [] v

theorem oneFlip_wrapMirror (a b : List Bool) (h : OneFlip a b) :
    OneFlip (true :: (mirror a ++ [true])) (true :: (mirror b ++ [true])) := by
  simpa using h.mirror.wrap [true] [true]

/-- Entries of `P(xv)`: the first `|x|+1` are those of `P(x)` followed by `v`. -/
theorem path_append_get (x v : List Bool) (hx : Dyck x) (hv : Dyck v) (i : ℕ)
    (hi : i < (path x).length) : (path (x ++ v))[i]? = ((path x)[i]?).map (· ++ v) := by
  rw [path_append x hx v hv, List.getElem?_append_left (by simpa using hi), List.getElem?_map]

/-- Entries of `P(ux)`: position `|u| + i` is `ū` followed by position `i` of `P(x)`. -/
theorem path_prepend_get (u x : List Bool) (hu : Dyck u) (hx : Dyck x) (i : ℕ) :
    (path (u ++ x))[u.length + i]? = ((path x)[i]?).map (cpl u ++ ·) := by
  rw [path_append u hu x hx]
  have hl : ((path u).map (· ++ x)).length = u.length + 1 := by simp [length_path u hu]
  rcases i with _ | i
  · rw [List.getElem?_append_left (by rw [hl]; omega), List.getElem?_map]
    have h1 := getLast_path u hu
    rw [List.getLast?_eq_getElem?, length_path u hu] at h1
    simp only [Nat.add_sub_cancel, Nat.add_zero] at h1 ⊢
    rw [h1]
    have h0 := head_path x hx
    rw [List.head?_eq_getElem?] at h0
    rw [h0]; rfl
  · rw [List.getElem?_append_right (by rw [hl]; omega), hl, List.getElem?_tail]
    rw [show u.length + (i + 1) - (u.length + 1) + 1 = i + 1 by omega, List.getElem?_map]

/-- Lemma 4 (iv): appending a Dyck word. -/
theorem LFlippable.append (v : List Bool) (hv : Dyck v) (t : List (List Bool × ℕ))
    (ht : ∀ xi ∈ t, Dyck xi.1 ∧ xi.2 + 1 < (path xi.1).length) (h : LFlippable t) :
    LFlippable (t.map fun xi => (xi.1 ++ v, xi.2)) := by
  refine LFlippable.map (· ++ v) (oneFlip_append v) _ t (fun xi hxi a b hab => ?_) h
  obtain ⟨hd, hl⟩ := ht xi hxi
  simp only [PathArc] at hab ⊢
  rw [path_append_get _ _ hd hv _ (by omega), path_append_get _ _ hd hv _ hl]
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- Lemma 4 (iii): prepending a Dyck word. -/
theorem LFlippable.prepend (u : List Bool) (hu : Dyck u) (t : List (List Bool × ℕ))
    (ht : ∀ xi ∈ t, Dyck xi.1) (h : LFlippable t) :
    LFlippable (t.map fun xi => (u ++ xi.1, u.length + xi.2)) := by
  refine LFlippable.map (cpl u ++ ·) (oneFlip_prepend (cpl u)) _ t (fun xi hxi a b hab => ?_) h
  have hd := ht xi hxi
  simp only [PathArc] at hab ⊢
  rw [path_prepend_get _ _ hu hd, show u.length + xi.2 + 1 = u.length + (xi.2 + 1) by omega,
    path_prepend_get _ _ hu hd]
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- Lemma 4 (v): `1 mirror(τ) 0`. -/
theorem LFlippable.wrapMirror (t : List (List Bool × ℕ)) (ht : ∀ xi ∈ t, Dyck xi.1)
    (h : LFlippable t) :
    LFlippable (t.map fun xi => (true :: (mirror xi.1 ++ [false]), xi.2 + 1)) := by
  refine LFlippable.map (fun w => true :: (mirror w ++ [true])) oneFlip_wrapMirror _ t
    (fun xi hxi a b hab => ?_) h
  have hd := ht xi hxi
  have key : ∀ j, j < (path xi.1).length → (path (true :: (mirror xi.1 ++ [false])))[j + 1]? =
      ((path xi.1)[j]?).map (fun w => true :: (mirror w ++ [true])) := by
    intro j hj
    rw [path_wrap _ (dyck_mirror hd), mirror_mirror,
      List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ, List.getElem?_map]
  have hlt : ∀ j c, (path xi.1)[j]? = some c → j < (path xi.1).length := fun j c h =>
    (List.getElem?_eq_some_iff.mp h).1
  simp only [PathArc] at hab ⊢
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [key _ (hlt _ _ h1), key _ (hlt _ _ h2), h1, h2]; simp
  · right
    rw [key _ (hlt _ _ h1), key _ (hlt _ _ h2), h1, h2]; simp

/-! ## Patterns ([MNW, Lemma 5]) -/

/-- Decidable test for `OneFlip`. -/
def oneFlipB : List Bool → List Bool → Bool
  | a :: as, b :: bs => if a = b then oneFlipB as bs else as == bs
  | _, _ => false

theorem oneFlip_of_B : ∀ a b : List Bool, oneFlipB a b = true → OneFlip a b
  | [], _, h => by simp [oneFlipB] at h
  | _ :: _, [], h => by simp [oneFlipB] at h
  | a :: as, b :: bs, h => by
    simp only [oneFlipB] at h
    split_ifs at h with hab
    · subst hab
      obtain ⟨p, q, c, h1, h2⟩ := oneFlip_of_B as bs h
      exact ⟨a :: p, q, c, by simp [h1], by simp [h2]⟩
    · simp at h; subst h
      exact ⟨[], as, a, rfl, by cases a <;> cases b <;> simp_all⟩

instance (x : List Bool) (i : ℕ) (a b : List Bool) : Decidable (PathArc x i a b) := by
  unfold PathArc; infer_instance

/-- Check a flippable tuple by computation. -/
theorem lflippable_of_check (q0 p0 : List Bool) (L : List (List Bool × List Bool))
    (t : List (List Bool × ℕ))
    (h1 : List.Forall₂ (fun e xi => PathArc xi.1 xi.2 e.1 e.2) ((q0, p0) :: L) t)
    (h2 : ((q0, p0) :: L).IsChain (fun e f => oneFlipB e.2 f.1 = true))
    (h3 : oneFlipB (((q0, p0) :: L).getLast (by simp)).2 q0 = true) : LFlippable t :=
  ⟨q0, p0, L, h1, h2.imp fun _ _ h => oneFlip_of_B _ _ h, oneFlip_of_B _ _ h3⟩

/-- `β = {11100_0̲, 1011_0̲0, 1̲01010}` (marks as path positions). -/
theorem flip_beta : LFlippable [([true, true, true, false, false, false], 0),
    ([true, false, true, true, false, false], 4), ([true, false, true, false, true, false], 1)] := by
  apply lflippable_of_check [true, true, true, false, false, false] [true, true, true, false, false, true]
    [([false, true, true, false, false, true], [false, true, true, false, true, true]),
     ([false, true, true, false, true, false], [true, true, true, false, true, false])]
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- `γ = {1̲1001100, 1101100_0̲, 11101_0̲00}`. -/
theorem flip_gamma : LFlippable [([true, true, false, false, true, true, false, false], 1),
    ([true, true, true, false, true, false, false, false], 4),
    ([true, true, false, true, true, false, false, false], 0)] := by
  apply lflippable_of_check [true, true, false, true, true, true, false, false]
    [true, false, false, true, true, true, false, false]
    [([true, false, false, true, true, true, false, true], [true, false, false, true, true, false, false, true]),
     ([true, true, false, true, true, false, false, true], [true, true, false, true, true, false, false, false])]
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- `δ = {11100_0̲, 1101_0̲0, 10_1̲100, 1̲01010}`. -/
theorem flip_delta : LFlippable [([true, true, true, false, false, false], 0),
    ([true, true, false, true, false, false], 2), ([true, false, true, true, false, false], 5),
    ([true, false, true, false, true, false], 1)] := by
  apply lflippable_of_check [true, true, true, false, false, false] [true, true, true, false, false, true]
    [([true, true, false, false, false, true], [true, true, false, false, true, true]),
     ([false, true, false, false, true, true], [false, true, true, false, true, true]),
     ([false, true, true, false, true, false], [true, true, true, false, true, false])]
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem dyck_of_check (x : List Bool) (h1 : cut 0 x = none) (h2 : x.count false = x.count true) :
    Dyck x := good_of_cut_none x 0 h1 (by simpa using h2)

theorem path_node_mid {u v : List Bool} (hu : Dyck u) (j : ℕ) (hj : j < (path (mirror u)).length) :
    (path (true :: (u ++ false :: v)))[j + 1]? =
      ((path (mirror u))[j]?).map fun w => true :: (mirror w ++ true :: v) := by
  rw [path_node hu, List.getElem?_cons_succ, List.getElem?_append_left (by simpa using hj),
    List.getElem?_map]

/-- `α(w) = {1w110_0̲0, 1w1010_0̲, 1w_1̲0010}` for every Dyck word `w` (marks as path positions). -/
theorem flip_alpha (w : List Bool) (hw : Dyck w) :
    LFlippable [(true :: (w ++ [true, true, false, false, false]), 4),
      (true :: (w ++ [true, false, false, true, false]), 1),
      (true :: (w ++ [true, false, true, false, false]), 0)] := by
  have d1100 : Dyck [true, true, false, false] := dyck_of_check _ (by decide) (by decide)
  have d10 : Dyck [true, false] := dyck_of_check _ (by decide) (by decide)
  have d1010 : Dyck [true, false, true, false] := dyck_of_check _ (by decide) (by decide)
  have hmw := dyck_mirror hw
  -- the three words as `1u0v`
  have e1 : true :: (w ++ [true, true, false, false, false]) =
      true :: ((w ++ [true, true, false, false]) ++ false :: []) := by simp
  have e2 : true :: (w ++ [true, false, false, true, false]) =
      true :: ((w ++ [true, false]) ++ false :: [true, false]) := by simp
  have e3 : true :: (w ++ [true, false, true, false, false]) =
      true :: ((w ++ [true, false, true, false]) ++ false :: []) := by simp
  have m1 : mirror (w ++ [true, true, false, false]) = [true, true, false, false] ++ mirror w := by
    simp
  have m2 : mirror (w ++ [true, false]) = [true, false] ++ mirror w := by simp
  have m3 : mirror (w ++ [true, false, true, false]) = [true, false, true, false] ++ mirror w := by
    simp
  have L1 : ∀ j, j < 5 → (path (mirror (w ++ [true, true, false, false])))[j]? =
      ((path [true, true, false, false])[j]?).map (· ++ mirror w) := by
    intro j hj; rw [m1]; exact path_append_get _ _ d1100 hmw j (by
      rw [length_path _ d1100]; simpa using hj)
  have L2 : ∀ j, j < 3 → (path (mirror (w ++ [true, false])))[j]? =
      ((path [true, false])[j]?).map (· ++ mirror w) := by
    intro j hj; rw [m2]; exact path_append_get _ _ d10 hmw j (by
      rw [length_path _ d10]; simpa using hj)
  have L3 : ∀ j, j < 5 → (path (mirror (w ++ [true, false, true, false])))[j]? =
      ((path [true, false, true, false])[j]?).map (· ++ mirror w) := by
    intro j hj; rw [m3]; exact path_append_get _ _ d1010 hmw j (by
      rw [length_path _ d1010]; simpa using hj)
  have len1 : ∀ j, j < 5 → j < (path (mirror (w ++ [true, true, false, false]))).length := by
    intro j hj; rw [length_path _ (dyck_mirror (hw.append d1100))]; simp; omega
  have len2 : ∀ j, j < 3 → j < (path (mirror (w ++ [true, false]))).length := by
    intro j hj; rw [length_path _ (dyck_mirror (hw.append d10))]; simp; omega
  have len3 : ∀ j, j < 5 → j < (path (mirror (w ++ [true, false, true, false]))).length := by
    intro j hj; rw [length_path _ (dyck_mirror (hw.append d1010))]; simp; omega
  have hp1100 : path [true, true, false, false] = [[true, true, false, false],
      [true, true, false, true], [true, false, false, true], [true, false, true, true],
      [false, false, true, true]] := by decide +kernel
  have hp10 : path [true, false] = [[true, false], [true, true], [false, true]] := by decide +kernel
  have hp1010 : path [true, false, true, false] = [[true, false, true, false],
      [true, true, true, false], [false, true, true, false], [false, true, true, true],
      [false, true, false, true]] := by decide +kernel
  refine ⟨true :: (w ++ [false, false, true, false, true]), true :: (w ++ [false, false, true, true, true]),
    [(true :: (w ++ [false, false, true, true, false]), true :: (w ++ [true, false, true, true, false])),
     (true :: (w ++ [true, false, true, false, false]), true :: (w ++ [true, false, true, false, true]))],
    ?_, ?_, ?_⟩
  · refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
    · left
      simp only
      rw [e1, show 4 = 3 + 1 from rfl, path_node_mid (hw.append d1100) 3 (len1 3 (by omega)),
        L1 3 (by omega), show 3 + 1 + 1 = 4 + 1 from rfl,
        path_node_mid (hw.append d1100) 4 (len1 4 (by omega)), L1 4 (by omega), hp1100]
      simp
    · right
      simp only
      rw [e2, show 1 = 0 + 1 from rfl, path_node_mid (hw.append d10) 0 (len2 0 (by omega)),
        L2 0 (by omega), show 0 + 1 + 1 = 1 + 1 from rfl,
        path_node_mid (hw.append d10) 1 (len2 1 (by omega)), L2 1 (by omega), hp10]
      simp
    · left
      simp only
      refine ⟨?_, ?_⟩
      · rw [← List.head?_eq_getElem?]
        exact head_path _ (by rw [e3]; exact Dyck.node (hw.append d1010) Good.nil)
      · rw [e3, path_node_mid (hw.append d1010) 0 (len3 0 (by omega)), L3 0 (by omega), hp1010]
        simp
  · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
    refine ⟨?_, ?_⟩
    · have := oneFlip_prepend (true :: w) _ _ (oneFlip_of_B [false, false, true, true, true]
        [false, false, true, true, false] (by decide))
      simpa using this
    · have := oneFlip_prepend (true :: w) _ _ (oneFlip_of_B [true, false, true, true, false]
        [true, false, true, false, false] (by decide))
      simpa using this
  · simpa using oneFlip_prepend (true :: w) _ _ (oneFlip_of_B [true, false, true, false, true]
      [false, false, true, false, true] (by decide))

end MNW


-- ===== MNWPsi.lean =====

/-!
The set `Ψ` of flippable tuples of [MNW] (arXiv:1711.01636, eq. (Psi) in Sec. 3)

A tuple of `Ψ` is the image of a pattern (`α(w)`, `β`, `γ`, `δ`) under a *context*: a composite of
prepending a Dyck word, appending a Dyck word and `y ↦ 1 mirror(y) 0`. A context acts on Dyck words by
`y ↦ u ++ y ++ v` or `y ↦ u ++ mirror y ++ v`, on path positions by a shift, and on the vertices of
the paths by `e ↦ A ++ e ++ C` or `e ↦ A ++ mirror e ++ C`; `Ctx.Valid` records these facts.
-/

namespace MNW

/-- `y` or `mirror y`. -/
def fm (f : Bool) (y : List Bool) : List Bool := if f then mirror y else y

@[simp] theorem fm_false (y : List Bool) : fm false y = y := rfl
@[simp] theorem fm_true (y : List Bool) : fm true y = mirror y := rfl

theorem fm_not (f : Bool) (y : List Bool) : fm (!f) y = mirror (fm f y) := by
  cases f <;> simp

@[simp] theorem length_fm (f : Bool) (y : List Bool) : (fm f y).length = y.length := by
  cases f <;> simp

theorem fm_injective (f : Bool) : Function.Injective (fm f) := by
  intro a b h
  cases f
  · exact h
  · have := congrArg mirror h; simpa using this

theorem OneFlip.fm {a b : List Bool} (h : OneFlip a b) (f : Bool) : OneFlip (MNW.fm f a) (MNW.fm f b) := by
  cases f
  · exact h
  · exact h.mirror

theorem dyck_fm (f : Bool) {y : List Bool} (hy : Dyck y) : Dyck (fm f y) := by
  cases f
  · exact hy
  · exact dyck_mirror hy

/-- A context. -/
structure Ctx where
  u : List Bool
  v : List Bool
  A : List Bool
  C : List Bool
  f : Bool
  s : ℕ

namespace Ctx

/-- Action on words. -/
def word (c : Ctx) (y : List Bool) : List Bool := c.u ++ fm c.f y ++ c.v

/-- Action on vertices of paths. -/
def entry (c : Ctx) (e : List Bool) : List Bool := c.A ++ fm c.f e ++ c.C

/-- The facts a context satisfies. -/
def Valid (c : Ctx) : Prop :=
  c.A.length = c.u.length ∧ c.C.length = c.v.length ∧ (c.u.length + c.v.length) % 2 = 0 ∧
  (c.f = true ↔ c.u.length % 2 = 1) ∧
  (∀ y, Dyck y → Dyck (c.word y)) ∧
  (∀ y, Dyck y → ∀ p, p ≤ y.length → (path (c.word y))[c.s + p]? = ((path y)[p]?).map c.entry)

/-- The identity context. -/
def one : Ctx := ⟨[], [], [], [], false, 0⟩

/-- Prepend `w`. -/
def pre (w : List Bool) (c : Ctx) : Ctx := ⟨w ++ c.u, c.v, cpl w ++ c.A, c.C, c.f, w.length + c.s⟩

/-- Append `w`. -/
def app (w : List Bool) (c : Ctx) : Ctx := ⟨c.u, c.v ++ w, c.A, c.C ++ w, c.f, c.s⟩

/-- `x ↦ 1 mirror(x) 0`. -/
def wm (c : Ctx) : Ctx :=
  ⟨true :: mirror c.v, mirror c.u ++ [false], true :: mirror c.C, mirror c.A ++ [true], !c.f, c.s + 1⟩

@[simp] theorem word_one (y : List Bool) : one.word y = y := by simp [one, word]
@[simp] theorem entry_one (e : List Bool) : one.entry e = e := by simp [one, entry]

theorem word_pre (w : List Bool) (c : Ctx) (y : List Bool) : (pre w c).word y = w ++ c.word y := by
  simp [pre, word]

theorem word_app (w : List Bool) (c : Ctx) (y : List Bool) : (app w c).word y = c.word y ++ w := by
  simp [app, word]

theorem word_wm (c : Ctx) (y : List Bool) :
    (wm c).word y = true :: (mirror (c.word y) ++ [false]) := by
  simp [wm, word, fm_not]

theorem entry_pre (w : List Bool) (c : Ctx) (e : List Bool) :
    (pre w c).entry e = cpl w ++ c.entry e := by
  simp [pre, entry]

theorem entry_app (w : List Bool) (c : Ctx) (e : List Bool) : (app w c).entry e = c.entry e ++ w := by
  simp [app, entry]

theorem entry_wm (c : Ctx) (e : List Bool) :
    (wm c).entry e = true :: (mirror (c.entry e) ++ [true]) := by
  simp [wm, entry, fm_not]

theorem valid_one : one.Valid := by
  refine ⟨rfl, rfl, rfl, by simp [one], fun y hy => by simpa using hy, fun y _ p _ => ?_⟩
  rw [word_one, show one.s = 0 from rfl, Nat.zero_add]
  cases (path y)[p]? <;> simp

theorem lt_of_getElem?_some {β : Type*} {l : List β} {i : ℕ} {a : β} (h : l[i]? = some a) :
    i < l.length := (List.getElem?_eq_some_iff.mp h).1

theorem some_of_le_length {y : List Bool} (hy : Dyck y) {p : ℕ} (hp : p ≤ y.length) :
    ∃ a, (path y)[p]? = some a :=
  ⟨_, List.getElem?_eq_getElem (by rw [length_path y hy]; omega)⟩

theorem Valid.pre {w : List Bool} (hw : Dyck w) {c : Ctx} (hc : c.Valid) : (pre w c).Valid := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have hw2 := hw.count
  refine ⟨by simp [Ctx.pre, h1], h2, ?_, ?_, ?_, ?_⟩
  · simp only [Ctx.pre, List.length_append]; omega
  · simp only [Ctx.pre, List.length_append]; rw [h4]; omega
  · intro y hy; rw [word_pre]; exact hw.append (h5 y hy)
  · intro y hy p hp
    rw [word_pre, show (Ctx.pre w c).s + p = w.length + (c.s + p) by simp [Ctx.pre]; omega,
      path_prepend_get w _ hw (h5 y hy), h6 y hy p hp]
    simp only [Option.map_map, Function.comp_def]
    congr 1; funext e; rw [entry_pre]

theorem Valid.app {w : List Bool} (hw : Dyck w) {c : Ctx} (hc : c.Valid) : (app w c).Valid := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have hw2 := hw.count
  refine ⟨h1, by simp [Ctx.app, h2], ?_, h4, ?_, ?_⟩
  · simp only [Ctx.app, List.length_append]; omega
  · intro y hy; rw [word_app]; exact (h5 y hy).append hw
  · intro y hy p hp
    obtain ⟨a, ha⟩ := some_of_le_length hy hp
    have e := h6 y hy p hp
    rw [ha] at e
    rw [word_app, show (Ctx.app w c).s = c.s from rfl,
      path_append_get _ w (h5 y hy) hw _ (lt_of_getElem?_some e), e, ha]
    simp [entry_app]

theorem Valid.wm {c : Ctx} (hc : c.Valid) : (wm c).Valid := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨by simp [Ctx.wm, h2], by simp [Ctx.wm, h1], ?_, ?_, ?_, ?_⟩
  · simp only [Ctx.wm, List.length_cons, List.length_append, length_mirror, List.length_singleton,
      List.length_nil]
    omega
  · simp only [Ctx.wm, List.length_cons, length_mirror]
    cases hf : c.f <;> simp [hf] at h4 ⊢ <;> omega
  · intro y hy; rw [word_wm]
    have := dyck_mirror (h5 y hy)
    exact Dyck.node this Good.nil
  · intro y hy p hp
    obtain ⟨a, ha⟩ := some_of_le_length hy hp
    have e := h6 y hy p hp
    rw [ha] at e
    have hlt := lt_of_getElem?_some e
    rw [word_wm, show (Ctx.wm c).s + p = (c.s + p) + 1 by simp [Ctx.wm]; omega]
    have hx := h5 y hy
    rw [show mirror (c.word y) = mirror (c.word y) from rfl]
    have key := path_wrap _ (dyck_mirror hx)
    rw [mirror_mirror] at key
    rw [key, List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ,
      List.getElem?_map, e, ha]
    simp [entry_wm]

end Ctx

/-! ## Tuples of `Ψ` -/

/-- Image of a marked tuple under a context. -/
def tup (c : Ctx) (φ : List (List Bool × ℕ)) : List (List Bool × ℕ) :=
  φ.map fun yp => (c.word yp.1, c.s + yp.2)

theorem tup_pre (w : List Bool) (c : Ctx) (φ : List (List Bool × ℕ)) :
    tup (Ctx.pre w c) φ = (tup c φ).map fun xi => (w ++ xi.1, w.length + xi.2) := by
  simp only [tup, List.map_map]
  apply List.map_congr_left; intro yp _
  rw [Ctx.word_pre]; simp [Ctx.pre]; omega

theorem tup_app (w : List Bool) (c : Ctx) (φ : List (List Bool × ℕ)) :
    tup (Ctx.app w c) φ = (tup c φ).map fun xi => (xi.1 ++ w, xi.2) := by
  simp only [tup, List.map_map]
  apply List.map_congr_left; intro yp _
  rw [Ctx.word_app]; rfl

theorem tup_wm (c : Ctx) (φ : List (List Bool × ℕ)) :
    tup (Ctx.wm c) φ = (tup c φ).map fun xi => (true :: (mirror xi.1 ++ [false]), xi.2 + 1) := by
  simp only [tup, List.map_map]
  apply List.map_congr_left; intro yp _
  rw [Ctx.word_wm]; simp only [Function.comp_apply, Ctx.wm, Prod.mk.injEq, true_and]; omega

/-! ## Patterns -/

/-- `α(w)`. -/
def alphaP (w : List Bool) : List (List Bool × ℕ) :=
  [(true :: (w ++ [true, true, false, false, false]), 4),
   (true :: (w ++ [true, false, false, true, false]), 1),
   (true :: (w ++ [true, false, true, false, false]), 0)]

def betaP : List (List Bool × ℕ) := [([true, true, true, false, false, false], 0),
    ([true, false, true, true, false, false], 4), ([true, false, true, false, true, false], 1)]

def gammaP : List (List Bool × ℕ) := [([true, true, false, false, true, true, false, false], 1),
    ([true, true, true, false, true, false, false, false], 4),
    ([true, true, false, true, true, false, false, false], 0)]

def deltaP : List (List Bool × ℕ) := [([true, true, true, false, false, false], 0),
    ([true, true, false, true, false, false], 2), ([true, false, true, true, false, false], 5),
    ([true, false, true, false, true, false], 1)]

/-- The patterns `Φ`. -/
def IsPat (φ : List (List Bool × ℕ)) : Prop :=
  (∃ w, Dyck w ∧ φ = alphaP w) ∨ φ = betaP ∨ φ = gammaP ∨ φ = deltaP

/-- The tuples of `Ψ`. -/
def IsPsi (t : List (List Bool × ℕ)) : Prop := ∃ c φ, Ctx.Valid c ∧ IsPat φ ∧ t = tup c φ

theorem IsPsi.pre {w : List Bool} (hw : Dyck w) {t : List (List Bool × ℕ)} (h : IsPsi t) :
    IsPsi (t.map fun xi => (w ++ xi.1, w.length + xi.2)) := by
  obtain ⟨c, φ, hc, hφ, rfl⟩ := h
  exact ⟨_, φ, hc.pre hw, hφ, (tup_pre w c φ).symm⟩

theorem IsPsi.app {w : List Bool} (hw : Dyck w) {t : List (List Bool × ℕ)} (h : IsPsi t) :
    IsPsi (t.map fun xi => (xi.1 ++ w, xi.2)) := by
  obtain ⟨c, φ, hc, hφ, rfl⟩ := h
  exact ⟨_, φ, hc.app hw, hφ, (tup_app w c φ).symm⟩

theorem IsPsi.wm {t : List (List Bool × ℕ)} (h : IsPsi t) :
    IsPsi (t.map fun xi => (true :: (mirror xi.1 ++ [false]), xi.2 + 1)) := by
  obtain ⟨c, φ, hc, hφ, rfl⟩ := h
  exact ⟨_, φ, hc.wm, hφ, (tup_wm c φ).symm⟩

theorem isPsi_pat {φ : List (List Bool × ℕ)} (h : IsPat φ) : IsPsi φ :=
  ⟨Ctx.one, φ, Ctx.valid_one, h, by
    unfold tup; simp only [Ctx.word_one]; show φ = φ.map fun yp => (yp.1, 0 + yp.2); simp⟩

theorem dyck_alpha_mem {w : List Bool} (hw : Dyck w) : ∀ yp ∈ alphaP w, Dyck yp.1 := by
  have d1100 : Dyck [true, true, false, false] := dyck_of_check _ (by decide) (by decide)
  have d10 : Dyck [true, false] := dyck_of_check _ (by decide) (by decide)
  have d1010 : Dyck [true, false, true, false] := dyck_of_check _ (by decide) (by decide)
  intro yp hyp
  simp only [alphaP, List.mem_cons, List.not_mem_nil, or_false] at hyp
  rcases hyp with rfl | rfl | rfl
  · have := Dyck.node (v := []) (hw.append d1100) Good.nil; simpa using this
  · have := Dyck.node (v := [true, false]) (hw.append d10) d10; simpa using this
  · have := Dyck.node (v := []) (hw.append d1010) Good.nil; simpa using this

theorem dyck_pat_mem {φ : List (List Bool × ℕ)} (h : IsPat φ) : ∀ yp ∈ φ, Dyck yp.1 := by
  rcases h with ⟨w, hw, rfl⟩ | rfl | rfl | rfl
  · exact dyck_alpha_mem hw
  all_goals
    intro yp hyp
    simp only [betaP, gammaP, deltaP, List.mem_cons, List.not_mem_nil, or_false] at hyp
    rcases hyp with rfl | rfl | rfl | rfl <;> exact dyck_of_check _ (by decide) (by decide)

theorem flip_pat {φ : List (List Bool × ℕ)} (h : IsPat φ) : LFlippable φ := by
  rcases h with ⟨w, hw, rfl⟩ | rfl | rfl | rfl
  · exact flip_alpha w hw
  · exact flip_beta
  · exact flip_gamma
  · exact flip_delta

/-- Every tuple of `Ψ` is flippable ([MNW], Lemmas 4 and 5). -/
theorem IsPsi.flippable {t : List (List Bool × ℕ)} (h : IsPsi t) : LFlippable t := by
  obtain ⟨c, φ, hc, hφ, rfl⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  refine LFlippable.map c.entry (fun a b hab => by
      simpa [Ctx.entry, List.append_assoc] using (hab.fm c.f).wrap c.A c.C) _ φ
    (fun yp hyp a b hab => ?_) (flip_pat hφ)
  have hy := dyck_pat_mem hφ yp hyp
  have hlen : ∀ q a', (path yp.1)[q]? = some a' → q ≤ yp.1.length := by
    intro q a' hq; have := Ctx.lt_of_getElem?_some hq; rw [length_path _ hy] at this; omega
  simp only [PathArc] at hab ⊢
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [h6 _ hy _ (hlen _ _ ha), ha]; rfl
    · rw [show c.s + yp.2 + 1 = c.s + (yp.2 + 1) by omega, h6 _ hy _ (hlen _ _ hb), hb]; rfl
  · right
    refine ⟨?_, ?_⟩
    · rw [h6 _ hy _ (hlen _ _ ha), ha]; rfl
    · rw [show c.s + yp.2 + 1 = c.s + (yp.2 + 1) by omega, h6 _ hy _ (hlen _ _ hb), hb]; rfl

end MNW


-- ===== MNWConflict.lean =====

/-!
Conflict-freeness of `Ψ` ([MNW, Lemma 6], arXiv:1711.01636)

If two tuples of `Ψ` share a marked word (same word, same path position), then they share two
marked words with different words. In a spanning tree two tuples share at most one word, so the
marked words of a spanning tree are pairwise distinct.

The paper proves this with a figure. Here: the edge `e(x, i)` flips one bit `m` of the path vertices
(`FlipAtPath`); for a tuple `u φ v` the bit `m` sits at a fixed offset `B` inside a fixed window `Z`
of `x` (`Occ`). There are 26 kinds of windows (`kinds`); two different kinds with the same parity
of `m` disagree on some bit near `m` (checked by `decide +kernel`). Equal kinds force equal contexts
(for `α(w)` the word `w` is recovered as the Dyck prefix before a down-step, `cut_of_good`).
-/

namespace MNW

/-! ## The bit flipped along an edge -/

/-- `e₂` is `e₁` with bit `n` flipped. -/
def FlipAt (e1 e2 : List Bool) (n : ℕ) : Prop :=
  ∃ a d : List Bool, ∃ c : Bool, e1 = a ++ c :: d ∧ e2 = a ++ (!c) :: d ∧ a.length = n

theorem FlipAt.unique {e1 e2 : List Bool} {n n' : ℕ} (h : FlipAt e1 e2 n) (h' : FlipAt e1 e2 n') :
    n = n' := by
  obtain ⟨a, d, c, rfl, rfl, rfl⟩ := h
  obtain ⟨a', d', c', h1', h2', rfl⟩ := h'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · -- position `|a|` lies inside `a'`
    have e1 : (a ++ c :: d)[a.length]? = some c := by simp
    have e2 : (a ++ (!c) :: d)[a.length]? = some (!c) := by simp
    rw [h1', List.getElem?_append_left hlt] at e1
    rw [h2', List.getElem?_append_left hlt] at e2
    rw [e1] at e2; simp at e2
  · have e1 : (a' ++ c' :: d')[a'.length]? = some c' := by simp
    have e2 : (a' ++ (!c') :: d')[a'.length]? = some (!c') := by simp
    rw [← h1', List.getElem?_append_left hlt] at e1
    rw [← h2', List.getElem?_append_left hlt] at e2
    rw [e1] at e2; simp at e2

theorem FlipAt.length {e1 e2 : List Bool} {n : ℕ} (h : FlipAt e1 e2 n) : n < e1.length := by
  obtain ⟨a, d, c, rfl, -, rfl⟩ := h; simp

theorem FlipAt.ctx {e1 e2 : List Bool} {n : ℕ} (h : FlipAt e1 e2 n) (A C : List Bool) (f : Bool) :
    FlipAt (A ++ fm f e1 ++ C) (A ++ fm f e2 ++ C)
      (A.length + if f then e1.length - 1 - n else n) := by
  obtain ⟨a, d, c, rfl, rfl, rfl⟩ := h
  cases f
  · exact ⟨A ++ a, d ++ C, c, by simp, by simp, by simp⟩
  · refine ⟨A ++ mirror d, mirror a ++ C, !c, by simp, by simp, ?_⟩
    simp only [List.length_append, length_mirror, List.length_cons, ↓reduceIte]; omega

/-- Decidable test for `FlipAt`. -/
def flipAtB (e1 e2 : List Bool) (n : ℕ) : Bool :=
  decide (n < e1.length) && (e2 == e1.take n ++ (!(e1.getD n false)) :: e1.drop (n + 1))

theorem flipAt_of_B {e1 e2 : List Bool} {n : ℕ} (h : flipAtB e1 e2 n = true) : FlipAt e1 e2 n := by
  simp only [flipAtB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hn, rfl⟩ := h
  refine ⟨e1.take n, e1.drop (n + 1), e1.getD n false, ?_, rfl, by simp only [List.length_take]; omega⟩
  conv_lhs => rw [← List.take_append_drop n e1]
  congr 1
  rw [List.drop_eq_getElem_cons hn]
  simp [List.getD_eq_getElem?_getD, hn]

/-- The edge between positions `P` and `P+1` of the path of `x` flips bit `m`. -/
def FlipAtPath (x : List Bool) (P m : ℕ) : Prop :=
  ∃ e1 e2, (path x)[P]? = some e1 ∧ (path x)[P + 1]? = some e2 ∧ FlipAt e1 e2 m

theorem FlipAtPath.unique {x : List Bool} {P m m' : ℕ} (h : FlipAtPath x P m)
    (h' : FlipAtPath x P m') : m = m' := by
  obtain ⟨e1, e2, h1, h2, h3⟩ := h
  obtain ⟨e1', e2', h1', h2', h3'⟩ := h'
  rw [h1] at h1'; rw [h2] at h2'
  cases h1'; cases h2'
  exact h3.unique h3'

/-- Decidable test for `FlipAtPath`. -/
def flipAtPathB (x : List Bool) (P m : ℕ) : Bool :=
  match (path x)[P]?, (path x)[P + 1]? with
  | some e1, some e2 => flipAtB e1 e2 m
  | _, _ => false

theorem flipAtPath_of_B {x : List Bool} {P m : ℕ} (h : flipAtPathB x P m = true) :
    FlipAtPath x P m := by
  unfold flipAtPathB at h
  split at h
  · rename_i e1 e2 h1 h2; exact ⟨e1, e2, h1, h2, flipAt_of_B h⟩
  · simp at h

/-- Transport along a valid context. -/
theorem FlipAtPath.ctx {c : Ctx} (hc : c.Valid) {y : List Bool} (hy : Dyck y) {p b : ℕ}
    (h : FlipAtPath y p b) :
    FlipAtPath (c.word y) (c.s + p) (c.u.length + if c.f then y.length - 1 - b else b) := by
  obtain ⟨h1, -, -, -, -, h6⟩ := hc
  obtain ⟨e1, e2, he1, he2, hf⟩ := h
  have hp1 : p + 1 ≤ y.length := by
    have := Ctx.lt_of_getElem?_some he2; rw [length_path _ hy] at this; omega
  have hl : e1.length = y.length := (mem_path y hy e1 (List.mem_of_getElem? he1)).1
  refine ⟨c.entry e1, c.entry e2, ?_, ?_, ?_⟩
  · rw [h6 y hy p (by omega), he1]; rfl
  · rw [show c.s + p + 1 = c.s + (p + 1) by omega, h6 y hy (p + 1) hp1, he2]; rfl
  · have := hf.ctx c.A c.C c.f
    rw [hl, h1] at this; exact this

/-! ## Kinds of windows -/

/-- A kind: window `Z`, offset `B` of the flipped bit in `Z`, path position `p` of the pattern
member, parity `col` of the flipped bit, and a tag `t` (0: a member of `β, γ, δ` or its mirror,
1: `α(w)` with window the last five bits, 2: the mirror of 1). -/
structure Kd where
  Z : List Bool
  B : ℕ
  p : ℕ
  col : ℕ
  t : ℕ
deriving DecidableEq

def kinds : List Kd := [
  ⟨[true, true, true, false, false, false], 5, 0, 1, 0⟩,
  ⟨[true, true, true, false, false, false], 0, 0, 1, 0⟩,
  ⟨[true, false, true, true, false, false], 4, 4, 0, 0⟩,
  ⟨[true, true, false, false, true, false], 1, 4, 0, 0⟩,
  ⟨[true, false, true, false, true, false], 0, 1, 0, 0⟩,
  ⟨[true, false, true, false, true, false], 5, 1, 0, 0⟩,
  ⟨[true, true, false, false, true, true, false, false], 1, 1, 1, 0⟩,
  ⟨[true, true, false, false, true, true, false, false], 6, 1, 1, 0⟩,
  ⟨[true, true, true, false, true, false, false, false], 5, 4, 1, 0⟩,
  ⟨[true, true, true, false, true, false, false, false], 2, 4, 1, 0⟩,
  ⟨[true, true, false, true, true, false, false, false], 7, 0, 1, 0⟩,
  ⟨[true, true, true, false, false, true, false, false], 0, 0, 1, 0⟩,
  ⟨[true, true, false, true, false, false], 4, 2, 0, 0⟩,
  ⟨[true, true, false, true, false, false], 1, 2, 0, 0⟩,
  ⟨[true, false, true, true, false, false], 2, 5, 0, 0⟩,
  ⟨[true, true, false, false, true, false], 3, 5, 0, 0⟩,
  ⟨[true, true, false, false, false], 3, 4, 0, 1⟩,
  ⟨[true, true, true, false, false], 1, 4, 0, 2⟩,
  ⟨[true, false, false, true, false], 0, 1, 1, 1⟩,
  ⟨[true, false, true, true, false], 4, 1, 1, 2⟩,
  ⟨[true, false, true, false, false], 4, 0, 1, 1⟩,
  ⟨[true, true, false, true, false], 0, 0, 1, 2⟩]

/-- Bit at offset `i - 8` from the flipped bit, if the kind determines it. -/
def vw (K : Kd) (i : ℕ) : Option Bool := if 8 ≤ K.B + i then K.Z[K.B + i - 8]? else none

/-- Two kinds disagree on a bit near the flipped bit. -/
def conflictB (K1 K2 : Kd) : Bool :=
  (List.range 17).any fun i => match vw K1 i, vw K2 i with
    | some a, some b => a != b
    | _, _ => false

/-- The finite check that replaces the figure of Lemma 6. -/
theorem kinds_ok : (kinds.all fun K1 => kinds.all fun K2 =>
    K1.col != K2.col || K1 == K2 || conflictB K1 K2) = true := by
  decide +kernel

theorem getElem?_window {x u Z v : List Bool} (hx : x = u ++ Z ++ v) {j : ℕ} (hj : j < Z.length) :
    x[u.length + j]? = Z[j]? := by
  subst hx
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

theorem vw_spec {x u Z v : List Bool} {K : Kd} (hZ : K.Z = Z) (hx : x = u ++ Z ++ v) {i : ℕ}
    {a : Bool} (h : vw K i = some a) : x[u.length + K.B + i - 8]? = some a := by
  unfold vw at h
  split_ifs at h with h8
  have hj : K.B + i - 8 < Z.length := by rw [← hZ]; exact Ctx.lt_of_getElem?_some h
  rw [show u.length + K.B + i - 8 = u.length + (K.B + i - 8) by omega, getElem?_window hx hj, ← hZ, h]

theorem not_conflict {x u1 Z1 v1 u2 Z2 v2 : List Bool} {K1 K2 : Kd} (h1 : K1.Z = Z1)
    (h2 : K2.Z = Z2) (hx1 : x = u1 ++ Z1 ++ v1) (hx2 : x = u2 ++ Z2 ++ v2)
    (hm : u1.length + K1.B = u2.length + K2.B) : conflictB K1 K2 = false := by
  unfold conflictB
  rw [List.any_eq_false]
  intro i _
  rcases ha : vw K1 i with _ | a <;> rcases hb : vw K2 i with _ | b
  · simp
  · simp
  · simp
  · have e1 := vw_spec h1 hx1 ha
    have e2 := vw_spec h2 hx2 hb
    rw [hm] at e1; rw [e1] at e2; cases e2; simp

/-! ## Occurrences -/

/-- The marked word `(c.word y, c.s + p)` (from the pattern member `(y, p)`) has a window of kind
`K`. -/
def Occ (c : Ctx) (y : List Bool) (p : ℕ) (K : Kd) : Prop :=
  ∃ u' v' m, c.word y = u' ++ K.Z ++ v' ∧ m = u'.length + K.B ∧ m % 2 = K.col ∧
    FlipAtPath (c.word y) (c.s + p) m ∧ K.p = p ∧ K.t < 3 ∧
    (K.t = 0 → u' = c.u ∧ v' = c.v ∧ K.Z = fm c.f y) ∧
    (K.t = 1 → ∃ w, Dyck w ∧ u' = c.u ++ true :: w ∧ v' = c.v ∧ y = true :: (w ++ K.Z) ∧
      c.f = false) ∧
    (K.t = 2 → ∃ w, Dyck w ∧ u' = c.u ∧ v' = mirror w ++ false :: c.v ∧
      y = true :: (w ++ mirror K.Z) ∧ c.f = true)

/-- Kind of a member of `β`, `γ`, `δ` (or its mirror). -/
def finRec (f : Bool) (y : List Bool) (p b : ℕ) : Kd :=
  ⟨fm f y, if f then y.length - 1 - b else b, p,
    ((if f then 1 else 0) + if f then y.length - 1 - b else b) % 2, 0⟩

theorem occ_fin {c : Ctx} (hc : c.Valid) {y : List Bool} (hy : Dyck y) {p b : ℕ}
    (hb : FlipAtPath y p b) : Occ c y p (finRec c.f y p b) := by
  have hF := hb.ctx hc hy
  obtain ⟨-, -, -, h4, -, -⟩ := hc
  refine ⟨c.u, c.v, _, rfl, rfl, ?_, hF, rfl, by simp [finRec], fun _ => ⟨rfl, rfl, rfl⟩,
    fun h => by simp [finRec] at h, fun h => by simp [finRec] at h⟩
  simp only [finRec]
  cases hf : c.f <;> simp [hf] at h4 ⊢ <;> omega

/-- The path vertices of `α(w)` at the marked edges (from the proof of Lemma 5). -/
theorem alpha_entries (w : List Bool) (hw : Dyck w) :
    FlipAtPath (true :: (w ++ [true, true, false, false, false])) 4 (w.length + 4) ∧
    FlipAtPath (true :: (w ++ [true, false, false, true, false])) 1 (w.length + 1) ∧
    FlipAtPath (true :: (w ++ [true, false, true, false, false])) 0 (w.length + 5) := by
  have d1100 : Dyck [true, true, false, false] := dyck_of_check _ (by decide) (by decide)
  have d10 : Dyck [true, false] := dyck_of_check _ (by decide) (by decide)
  have d1010 : Dyck [true, false, true, false] := dyck_of_check _ (by decide) (by decide)
  have hmw := dyck_mirror hw
  have e1 : true :: (w ++ [true, true, false, false, false]) =
      true :: ((w ++ [true, true, false, false]) ++ false :: []) := by simp
  have e2 : true :: (w ++ [true, false, false, true, false]) =
      true :: ((w ++ [true, false]) ++ false :: [true, false]) := by simp
  have e3 : true :: (w ++ [true, false, true, false, false]) =
      true :: ((w ++ [true, false, true, false]) ++ false :: []) := by simp
  have m1 : mirror (w ++ [true, true, false, false]) = [true, true, false, false] ++ mirror w := by
    simp
  have m2 : mirror (w ++ [true, false]) = [true, false] ++ mirror w := by simp
  have m3 : mirror (w ++ [true, false, true, false]) = [true, false, true, false] ++ mirror w := by
    simp
  have L1 : ∀ j, j < 5 → (path (mirror (w ++ [true, true, false, false])))[j]? =
      ((path [true, true, false, false])[j]?).map (· ++ mirror w) := by
    intro j hj; rw [m1]; exact path_append_get _ _ d1100 hmw j (by
      rw [length_path _ d1100]; simpa using hj)
  have L2 : ∀ j, j < 3 → (path (mirror (w ++ [true, false])))[j]? =
      ((path [true, false])[j]?).map (· ++ mirror w) := by
    intro j hj; rw [m2]; exact path_append_get _ _ d10 hmw j (by
      rw [length_path _ d10]; simpa using hj)
  have L3 : ∀ j, j < 5 → (path (mirror (w ++ [true, false, true, false])))[j]? =
      ((path [true, false, true, false])[j]?).map (· ++ mirror w) := by
    intro j hj; rw [m3]; exact path_append_get _ _ d1010 hmw j (by
      rw [length_path _ d1010]; simpa using hj)
  have len1 : ∀ j, j < 5 → j < (path (mirror (w ++ [true, true, false, false]))).length := by
    intro j hj; rw [length_path _ (dyck_mirror (hw.append d1100))]; simp; omega
  have len2 : ∀ j, j < 3 → j < (path (mirror (w ++ [true, false]))).length := by
    intro j hj; rw [length_path _ (dyck_mirror (hw.append d10))]; simp; omega
  have len3 : ∀ j, j < 5 → j < (path (mirror (w ++ [true, false, true, false]))).length := by
    intro j hj; rw [length_path _ (dyck_mirror (hw.append d1010))]; simp; omega
  have hp1100 : path [true, true, false, false] = [[true, true, false, false],
      [true, true, false, true], [true, false, false, true], [true, false, true, true],
      [false, false, true, true]] := by decide +kernel
  have hp10 : path [true, false] = [[true, false], [true, true], [false, true]] := by decide +kernel
  have hp1010 : path [true, false, true, false] = [[true, false, true, false],
      [true, true, true, false], [false, true, true, false], [false, true, true, true],
      [false, true, false, true]] := by decide +kernel
  refine ⟨⟨true :: (w ++ [false, false, true, false, true]),
      true :: (w ++ [false, false, true, true, true]), ?_, ?_, ?_⟩,
    ⟨true :: (w ++ [true, false, true, true, false]),
      true :: (w ++ [false, false, true, true, false]), ?_, ?_, ?_⟩,
    ⟨true :: (w ++ [true, false, true, false, false]),
      true :: (w ++ [true, false, true, false, true]), ?_, ?_, ?_⟩⟩
  · rw [e1, show 4 = 3 + 1 from rfl, path_node_mid (hw.append d1100) 3 (len1 3 (by omega)),
      L1 3 (by omega), hp1100]; simp
  · rw [e1, show 4 + 1 = 4 + 1 from rfl, path_node_mid (hw.append d1100) 4 (len1 4 (by omega)),
      L1 4 (by omega), hp1100]; simp
  · exact ⟨true :: (w ++ [false, false, true]), [true], false, by simp, by simp, by simp⟩
  · rw [e2, show 1 = 0 + 1 from rfl, path_node_mid (hw.append d10) 0 (len2 0 (by omega)),
      L2 0 (by omega), hp10]; simp
  · rw [e2, show 0 + 1 + 1 = 1 + 1 from rfl, path_node_mid (hw.append d10) 1 (len2 1 (by omega)),
      L2 1 (by omega), hp10]; simp
  · exact ⟨[true] ++ w, [false, true, true, false], true, by simp, by simp, by simp⟩
  · rw [← List.head?_eq_getElem?]
    exact head_path _ (by rw [e3]; exact Dyck.node (hw.append d1010) Good.nil)
  · rw [e3, path_node_mid (hw.append d1010) 0 (len3 0 (by omega)), L3 0 (by omega), hp1010]
    simp
  · exact ⟨true :: (w ++ [true, false, true, false]), [], false, by simp, by simp, by simp⟩

/-- `α(w)`-members, not mirrored. -/
theorem occ_alpha0 {c : Ctx} (hc : c.Valid) (hf : c.f = false) {w : List Bool} (hw : Dyck w)
    (F : List Bool) (hF : F.length = 5) (p cc : ℕ) (hy : Dyck (true :: (w ++ F)))
    (hb : FlipAtPath (true :: (w ++ F)) p (w.length + 1 + cc)) :
    Occ c (true :: (w ++ F)) p ⟨F, cc, p, (1 + cc) % 2, 1⟩ := by
  have hX := hb.ctx hc hy
  obtain ⟨-, -, -, h4, -, -⟩ := hc
  rw [hf] at hX h4
  simp only [Bool.false_eq_true, ↓reduceIte, false_iff] at hX h4
  have hw2 := hw.count
  refine ⟨c.u ++ true :: w, c.v, _, ?_, rfl, ?_, ?_, rfl, by simp, fun h => by simp at h,
    fun _ => ⟨w, hw, rfl, rfl, rfl, hf⟩, fun h => by simp at h⟩
  · simp [Ctx.word, hf]
  · simp; omega
  · convert hX using 1; simp; omega

/-- `α(w)`-members, mirrored. -/
theorem occ_alpha1 {c : Ctx} (hc : c.Valid) (hf : c.f = true) {w : List Bool} (hw : Dyck w)
    (F : List Bool) (hF : F.length = 5) (p cc : ℕ) (hc4 : cc ≤ 4) (hy : Dyck (true :: (w ++ F)))
    (hb : FlipAtPath (true :: (w ++ F)) p (w.length + 1 + cc)) :
    Occ c (true :: (w ++ F)) p ⟨mirror F, 4 - cc, p, (5 - cc) % 2, 2⟩ := by
  have hX := hb.ctx hc hy
  obtain ⟨-, -, -, h4, -, -⟩ := hc
  rw [hf] at hX h4
  simp only [↓reduceIte, true_iff] at hX h4
  refine ⟨c.u, mirror w ++ false :: c.v, _, ?_, rfl, ?_, ?_, rfl, by simp, fun h => by simp at h,
    fun h => by simp at h, fun _ => ⟨w, hw, rfl, rfl, by simp, hf⟩⟩
  · simp [Ctx.word, hf]
  · show (c.u.length + (4 - cc)) % 2 = (5 - cc) % 2; omega
  · convert hX using 1; simp [hF]; omega

/-- Every marked word of a tuple of `Ψ` has a window of one of the 26 kinds. -/
theorem occ_kind {c : Ctx} (hc : c.Valid) {φ : List (List Bool × ℕ)} (hφ : IsPat φ)
    {y : List Bool} {p : ℕ} (hyp : (y, p) ∈ φ) : ∃ K ∈ kinds, Occ c y p K := by
  have hy := dyck_pat_mem hφ (y, p) hyp
  rcases hφ with ⟨w, hw, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨a1, a2, a3⟩ := alpha_entries w hw
    simp only [alphaP, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hyp
    rcases hyp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hf : c.f
      · exact ⟨_, by decide, occ_alpha0 hc hf hw _ rfl 4 3 hy (by convert a1 using 1)⟩
      · exact ⟨_, by decide, occ_alpha1 hc hf hw _ rfl 4 3 (by omega) hy (by convert a1 using 1)⟩
    · cases hf : c.f
      · exact ⟨_, by decide, occ_alpha0 hc hf hw _ rfl 1 0 hy (by convert a2 using 1)⟩
      · exact ⟨_, by decide, occ_alpha1 hc hf hw _ rfl 1 0 (by omega) hy (by convert a2 using 1)⟩
    · cases hf : c.f
      · exact ⟨_, by decide, occ_alpha0 hc hf hw _ rfl 0 4 hy (by convert a3 using 1 <;> omega)⟩
      · exact ⟨_, by decide, occ_alpha1 hc hf hw _ rfl 0 4 (by omega) hy
          (by convert a3 using 1 <;> omega)⟩
  all_goals
    simp only [betaP, gammaP, deltaP, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hyp
  · rcases hyp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, by cases c.f <;> decide, occ_fin hc hy (b := 5) (flipAtPath_of_B (by decide +kernel))⟩
    · exact ⟨_, by cases c.f <;> decide, occ_fin hc hy (b := 4) (flipAtPath_of_B (by decide +kernel))⟩
    · exact ⟨_, by cases c.f <;> decide, occ_fin hc hy (b := 0) (flipAtPath_of_B (by decide +kernel))⟩
  · rcases hyp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, by cases c.f <;> decide, occ_fin hc hy (b := 1) (flipAtPath_of_B (by decide +kernel))⟩
    · exact ⟨_, by cases c.f <;> decide, occ_fin hc hy (b := 5) (flipAtPath_of_B (by decide +kernel))⟩
    · exact ⟨_, by cases c.f <;> decide, occ_fin hc hy (b := 7) (flipAtPath_of_B (by decide +kernel))⟩
  · rcases hyp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, by cases c.f <;> decide, occ_fin hc hy (b := 5) (flipAtPath_of_B (by decide +kernel))⟩
    · exact ⟨_, by cases c.f <;> decide, occ_fin hc hy (b := 4) (flipAtPath_of_B (by decide +kernel))⟩
    · exact ⟨_, by cases c.f <;> decide, occ_fin hc hy (b := 2) (flipAtPath_of_B (by decide +kernel))⟩
    · exact ⟨_, by cases c.f <;> decide, occ_fin hc hy (b := 0) (flipAtPath_of_B (by decide +kernel))⟩

/-! ## Equal kinds force equal contexts -/

/-- A Dyck word followed by a down-step is determined. -/
theorem dyck_prefix_unique {a b r r' : List Bool} (ha : Dyck a) (hb : Dyck b)
    (h : a ++ false :: r = b ++ false :: r') : a = b ∧ r = r' := by
  have h1 := cut_of_good ha r
  have h2 := cut_of_good hb r'
  rw [h, h2] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

theorem mirror_injective : Function.Injective mirror := by
  intro a b h; have := congrArg mirror h; simpa using this

theorem same_occ {c1 c2 : Ctx} (hc1 : c1.Valid) (hc2 : c2.Valid) {y1 y2 : List Bool} {p1 p2 : ℕ}
    {K : Kd} (o1 : Occ c1 y1 p1 K) (o2 : Occ c2 y2 p2 K) (hx : c1.word y1 = c2.word y2)
    (hP : c1.s + p1 = c2.s + p2) :
    c1.u = c2.u ∧ c1.v = c2.v ∧ c1.f = c2.f ∧ y1 = y2 ∧ p1 = p2 := by
  obtain ⟨u1, v1, m1, hx1, hm1, -, hF1, hp1, ht, t0, t1, t2⟩ := o1
  obtain ⟨u2, v2, m2, hx2, hm2, -, hF2, hp2, -, s0, s1, s2⟩ := o2
  rw [hx, hP] at hF1
  have hm := hF1.unique hF2
  have hu : u1.length = u2.length := by omega
  rw [hx] at hx1
  have e := hx1.symm.trans hx2
  simp only [List.append_assoc] at e
  obtain ⟨rfl, e'⟩ := List.append_inj e hu
  have hv : v1 = v2 := List.append_cancel_left e'
  subst hv
  have hpp : p1 = p2 := hp1.symm.trans hp2
  obtain ⟨-, -, -, f1, -, -⟩ := hc1
  obtain ⟨-, -, -, f2, -, -⟩ := hc2
  interval_cases h : K.t
  · obtain ⟨a1, b1, z1⟩ := t0 rfl
    obtain ⟨a2, b2, z2⟩ := s0 rfl
    have hu' : c1.u = c2.u := a1.symm.trans a2
    have hf : c1.f = c2.f := by
      cases h1 : c1.f <;> cases h2 : c2.f <;> simp_all
    refine ⟨hu', b1.symm.trans b2, hf, ?_, hpp⟩
    rw [hf] at z1
    exact fm_injective _ (z1.symm.trans z2)
  · obtain ⟨w1, hw1, a1, b1, y1e, g1⟩ := t1 rfl
    obtain ⟨w2, hw2, a2, b2, y2e, g2⟩ := s1 rfl
    have e2 := a1.symm.trans a2
    have e3 := congrArg mirror e2
    simp only [mirror_append, mirror_cons, Bool.not_true] at e3
    obtain ⟨hw, hu'⟩ := dyck_prefix_unique (dyck_mirror hw1) (dyck_mirror hw2)
      (by simpa using e3)
    have hw' := mirror_injective hw
    subst hw'
    refine ⟨mirror_injective hu', b1.symm.trans b2, g1.trans g2.symm, y1e.trans y2e.symm, hpp⟩
  · obtain ⟨w1, hw1, a1, b1, y1e, g1⟩ := t2 rfl
    obtain ⟨w2, hw2, a2, b2, y2e, g2⟩ := s2 rfl
    have e2 := b1.symm.trans b2
    obtain ⟨hw, hv'⟩ := dyck_prefix_unique (dyck_mirror hw1) (dyck_mirror hw2) e2
    have hw' := mirror_injective hw
    subst hw'
    exact ⟨a1.symm.trans a2, hv', g1.trans g2.symm, y1e.trans y2e.symm, hpp⟩

/-! ## Patterns sharing a marked word -/

theorem alpha_not_fin {w : List Bool} {φ : List (List Bool × ℕ)}
    (hφ : φ = betaP ∨ φ = gammaP ∨ φ = deltaP) {yp : List Bool × ℕ} (h1 : yp ∈ alphaP w)
    (h2 : yp ∈ φ) : False := by
  have key : ∀ yp ∈ betaP ++ gammaP ++ deltaP,
      ¬ (([true, true, false, false, false] <:+ yp.1 ∧ yp.2 = 4) ∨
        ([true, false, false, true, false] <:+ yp.1 ∧ yp.2 = 1) ∨
        ([true, false, true, false, false] <:+ yp.1 ∧ yp.2 = 0)) := by decide
  have h2' : yp ∈ betaP ++ gammaP ++ deltaP := by
    rcases hφ with rfl | rfl | rfl <;> simp [h2]
  apply key yp h2'
  simp only [alphaP, List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl | rfl
  · exact Or.inl ⟨⟨true :: w, by simp⟩, rfl⟩
  · exact Or.inr (Or.inl ⟨⟨true :: w, by simp⟩, rfl⟩)
  · exact Or.inr (Or.inr ⟨⟨true :: w, by simp⟩, rfl⟩)

theorem pat_share {φ1 φ2 : List (List Bool × ℕ)} (h1 : IsPat φ1) (h2 : IsPat φ2)
    {yp : List Bool × ℕ} (hy1 : yp ∈ φ1) (hy2 : yp ∈ φ2) :
    ∃ a ∈ φ1, ∃ b ∈ φ1, a ∈ φ2 ∧ b ∈ φ2 ∧ a.1 ≠ b.1 := by
  rcases h1 with ⟨w1, hw1, rfl⟩ | h1
  · rcases h2 with ⟨w2, hw2, rfl⟩ | h2
    · have hw : w1 = w2 := by
        simp only [alphaP, List.mem_cons, List.not_mem_nil, or_false] at hy1 hy2
        rcases hy1 with rfl | rfl | rfl <;> rcases hy2 with h | h | h <;>
          simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h <;>
          first
          | (obtain ⟨h, -⟩ := h; exact List.append_cancel_right h)
          | (exfalso; omega)
      subst hw
      exact ⟨_, List.mem_cons_self .., _, List.mem_cons_of_mem _ (List.mem_cons_self ..),
        List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp [alphaP]⟩
    · exact (alpha_not_fin h2 hy1 hy2).elim
  · rcases h2 with ⟨w2, hw2, rfl⟩ | h2
    · exact (alpha_not_fin h1 hy2 hy1).elim
    · revert yp
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> decide

/-! ## Lemma 6 -/

theorem tup_congr {c1 c2 : Ctx} (hu : c1.u = c2.u) (hv : c1.v = c2.v) (hf : c1.f = c2.f)
    (hs : c1.s = c2.s) (φ : List (List Bool × ℕ)) : tup c1 φ = tup c2 φ := by
  simp [tup, Ctx.word, hu, hv, hf, hs]

theorem word_injective (c : Ctx) : Function.Injective c.word := by
  intro a b h
  simp only [Ctx.word, List.append_assoc] at h
  have h' := List.append_cancel_left h
  exact fm_injective _ (List.append_cancel_right h')

/-- [MNW, Lemma 6]: two tuples of `Ψ` that share a marked word share two marked words with
different words. -/
theorem psi_conflict {t1 t2 : List (List Bool × ℕ)} (h1 : IsPsi t1) (h2 : IsPsi t2)
    {z : List Bool × ℕ} (hz1 : z ∈ t1) (hz2 : z ∈ t2) :
    ∃ a ∈ t1, ∃ b ∈ t1, a ∈ t2 ∧ b ∈ t2 ∧ a.1 ≠ b.1 := by
  obtain ⟨c1, φ1, hc1, hφ1, rfl⟩ := h1
  obtain ⟨c2, φ2, hc2, hφ2, rfl⟩ := h2
  simp only [tup, List.mem_map] at hz1 hz2
  obtain ⟨⟨y1, p1⟩, hyp1, rfl⟩ := hz1
  obtain ⟨⟨y2, p2⟩, hyp2, hz⟩ := hz2
  simp only [Prod.mk.injEq] at hz
  obtain ⟨hx, hP⟩ := hz
  obtain ⟨K1, hK1, o1⟩ := occ_kind hc1 hφ1 hyp1
  obtain ⟨K2, hK2, o2⟩ := occ_kind hc2 hφ2 hyp2
  by_cases hK : K1 = K2
  · subst hK
    obtain ⟨hu, hv, hf, rfl, rfl⟩ := same_occ hc2 hc1 o2 o1 hx hP
    have hs : c2.s = c1.s := by omega
    obtain ⟨a, ha1, b, hb1, ha2, hb2, hab⟩ := pat_share hφ1 hφ2 hyp1 hyp2
    rw [tup_congr hu hv hf hs]
    refine ⟨_, List.mem_map_of_mem ha1, _, List.mem_map_of_mem hb1, List.mem_map_of_mem ha2,
      List.mem_map_of_mem hb2, ?_⟩
    exact fun h => hab (word_injective _ h)
  · exfalso
    obtain ⟨u1, v1, m1, hx1, hm1, hc1', hF1, -⟩ := o1
    obtain ⟨u2, v2, m2, hx2, hm2, hc2', hF2, -⟩ := o2
    rw [hx, hP] at hF2
    have hm := hF2.unique hF1
    have hok := kinds_ok
    simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hok
    rcases hok K1 hK1 K2 hK2 with (hcol | hcol) | hcon
    · exact hcol (by omega)
    · exact hK hcol
    · rw [hx] at hx2
      have := not_conflict rfl rfl hx1 hx2 (by omega)
      rw [hcon] at this; simp at this

/-- Tuples of `Ψ` consist of distinct words. -/
theorem IsPsi.nodup_words {t : List (List Bool × ℕ)} (h : IsPsi t) : (t.map Prod.fst).Nodup := by
  obtain ⟨c, φ, -, hφ, rfl⟩ := h
  have : (tup c φ).map Prod.fst = (φ.map Prod.fst).map c.word := by simp [tup]
  rw [this]
  refine List.Nodup.map (word_injective c) ?_
  rcases hφ with ⟨w, hw, rfl⟩ | rfl | rfl | rfl
  · simp [alphaP]
  all_goals decide

end MNW


-- ===== MNWTree.lean =====

/-!
A conflict-free spanning tree on the Dyck words ([MNW, Lemma 7], arXiv:1711.01636, Sec. 5)

Spanning trees are `KneserDev.SpanTree` over marked words `(x, i) : List Bool × ℕ` with label
`Prod.fst`. `HasTree S`: the set of words `S` carries a spanning tree all of whose tuples lie in `Ψ`.
Such a tree is conflict-free (`nodup_of_tree`, from Lemma 6).
-/

open KneserDev

/-! ## Generic facts on spanning trees -/

namespace KneserDev

section Generic

variable {α ι α' ι' : Type*} [DecidableEq ι] [DecidableEq ι']

theorem mem_foldr_union' (parts : List (Finset ι × List (List α))) (i : ι) :
    i ∈ parts.foldr (fun p X => p.1 ∪ X) ∅ ↔ ∃ p ∈ parts, i ∈ p.1 := by
  induction parts with
  | nil => simp
  | cons q qs ih => simp [ih]

theorem SpanTree.join' (r : α → ι) (ts : List α) (parts : List (Finset ι × List (List α)))
    (hp : ∀ p ∈ parts, SpanTree r p.1 p.2) (hd : parts.Pairwise (fun p q => Disjoint p.1 q.1))
    (hf : List.Forall₂ (fun t p => r t ∈ p.1) ts parts) (X : Finset ι)
    (hX : ∀ i, i ∈ X ↔ ∃ p ∈ parts, i ∈ p.1) : SpanTree r X (ts :: parts.flatMap Prod.snd) := by
  have h := SpanTree.join ts parts hp hd hf
  have e : parts.foldr (fun p X => p.1 ∪ X) ∅ = X := by
    ext i; rw [mem_foldr_union', hX]
  rwa [e] at h

theorem spanTree_tails' {r : α → ι} {X : Finset ι} {T : List (List α)} (h : SpanTree r X T) :
    ∀ t ∈ T.flatten, r t ∈ X := by
  induction h with
  | single x => simp
  | join ts parts _ _ hf ih =>
    intro t ht
    rw [mem_foldr_union']
    simp only [List.flatten_cons, List.mem_append, List.mem_flatten, List.mem_flatMap] at ht
    rcases ht with ht | ⟨l, ⟨p, hp, hl⟩, ht⟩
    · obtain ⟨p, hp, h⟩ := forall₂_exists_right hf t ht; exact ⟨p, hp, h⟩
    · exact ⟨p, hp, ih p hp t (List.mem_flatten.mpr ⟨l, hl, ht⟩)⟩

theorem forall₂_map_mem {β γ β' γ' : Type*} {R : β → γ → Prop} {S : β' → γ' → Prop} (f : β → β')
    (g : γ → γ') : ∀ {l₁ : List β} {l₂ : List γ}, List.Forall₂ R l₁ l₂ →
      (∀ a ∈ l₁, ∀ b, R a b → S (f a) (g b)) → List.Forall₂ S (l₁.map f) (l₂.map g)
  | _, _, .nil, _ => .nil
  | _, _, .cons h hl, H => .cons (H _ (by simp) _ h)
      (forall₂_map_mem f g hl fun a ha b hab => H a (by simp [ha]) b hab)

/-- Image of a spanning tree under maps of labels and of tails. -/
theorem SpanTree.map {r : α → ι} {r' : α' → ι'} (f : ι → ι') (hf : Function.Injective f)
    (g : α → α') {X : Finset ι} {T : List (List α)} (h : SpanTree r X T)
    (hg : ∀ a ∈ T.flatten, r' (g a) = f (r a)) : SpanTree r' (X.image f) (T.map (List.map g)) := by
  induction h with
  | single x => simpa using SpanTree.single (r := r') (f x)
  | join ts parts hp hd hfa ih =>
    have e : (ts :: parts.flatMap Prod.snd).map (List.map g) =
        ts.map g :: (parts.map fun p => (p.1.image f, p.2.map (List.map g))).flatMap Prod.snd := by
      simp [List.map_flatMap, List.flatMap_map]
    rw [e]
    apply SpanTree.join' r' _ _
    · intro p' hp'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
      exact ih p hp (fun a ha => hg a (by
        simp only [List.flatten_cons, List.mem_append, List.mem_flatten, List.mem_flatMap]
        obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp ha
        exact Or.inr ⟨l, ⟨p, hp, hl⟩, hal⟩))
    · rw [List.pairwise_map]
      exact hd.imp fun h => (Finset.disjoint_image hf).mpr h
    · exact forall₂_map_mem g _ hfa fun a ha p hap => by
        rw [hg a (by simp [ha])]; exact Finset.mem_image_of_mem f hap
    · intro i
      constructor
      · intro hi
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨p, hp, hxp⟩ := (mem_foldr_union' _ _).mp hx
        exact ⟨_, List.mem_map_of_mem hp, Finset.mem_image_of_mem f hxp⟩
      · rintro ⟨p', hp', hi⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_image_of_mem f ((mem_foldr_union' _ _).mpr ⟨p, hp, hx⟩)

/-- The tails of a tuple that lie in one part of a join form at most one tail. -/
theorem forall₂_unique_part {r : α → ι} :
    ∀ {ts : List α} {parts : List (Finset ι × List (List α))},
      List.Forall₂ (fun t p => r t ∈ p.1) ts parts → parts.Pairwise (fun p q => Disjoint p.1 q.1) →
      ∀ a ∈ ts, ∀ b ∈ ts, ∀ p ∈ parts, r a ∈ p.1 → r b ∈ p.1 → a = b
  | _, _, .nil, _ => by simp
  | _, _, .cons (a := a0) (b := p0) h0 hl, hd => by
    rw [List.pairwise_cons] at hd
    intro a ha b hb p hp hra hrb
    have other : ∀ c ∈ ‹List α›, r c ∈ p0.1 → False := by
      intro c hc hc0
      obtain ⟨q, hq, hcq⟩ := forall₂_exists_right hl c hc
      exact Finset.disjoint_left.mp (hd.1 q hq) hc0 hcq
    simp only [List.mem_cons] at ha hb hp
    rcases hp with rfl | hp
    · rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (other b hb hrb).elim
      · exact (other a ha hra).elim
      · exact (other a ha hra).elim
    · have nz : r a0 ∈ p.1 → False := fun h' => Finset.disjoint_left.mp (hd.1 p hp) h0 h'
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (nz hra).elim
      · exact (nz hrb).elim
      · exact forall₂_unique_part hl hd.2 a ha b hb p hp hra hrb

/-- Two tuples of a spanning tree share at most one label. -/
theorem SpanTree.share {r : α → ι} {X : Finset ι} {T : List (List α)} (h : SpanTree r X T) :
    T.Pairwise (fun t t' => ∀ a ∈ t, a ∈ t' → ∀ b ∈ t, b ∈ t' → r a = r b) := by
  induction h with
  | single x => exact List.Pairwise.nil
  | join ts parts hp hd hf ih =>
    rw [List.pairwise_cons]
    have tl : ∀ p ∈ parts, ∀ t ∈ p.2, ∀ a ∈ t, r a ∈ p.1 := by
      intro p hpp t ht a ha
      exact spanTree_tails' (hp p hpp) a (List.mem_flatten.mpr ⟨t, ht, ha⟩)
    refine ⟨?_, ?_⟩
    · intro t' ht' a ha ha' b hb hb'
      obtain ⟨p, hpp, ht'p⟩ := List.mem_flatMap.mp ht'
      rw [forall₂_unique_part hf hd a ha b hb p hpp (tl p hpp t' ht'p a ha')
        (tl p hpp t' ht'p b hb')]
    · rw [List.pairwise_flatMap]
      refine ⟨ih, hd.imp_of_mem fun {p q} hp' hq' hpq => ?_⟩
      intro t ht t' ht' a ha ha'
      exact (Finset.disjoint_left.mp hpq (tl p hp' t ht a ha) (tl q hq' t' ht' a ha')).elim

end Generic

end KneserDev

namespace MNW

/-! ## Trees of `Ψ`-tuples -/

/-- `S` carries a spanning tree whose tuples lie in `Ψ`. -/
def HasTree (S : List Bool → Prop) : Prop :=
  ∃ X : Finset (List Bool), ∃ T : List (List (List Bool × ℕ)),
    (∀ x, x ∈ X ↔ S x) ∧ SpanTree Prod.fst X T ∧ ∀ t ∈ T, IsPsi t

/-- Conflict-freeness ([MNW, Lemma 6], second part). -/
theorem nodup_of_tree {X : Finset (List Bool)} {T : List (List (List Bool × ℕ))}
    (h : SpanTree Prod.fst X T) (hT : ∀ t ∈ T, IsPsi t) : T.flatten.Nodup := by
  rw [List.nodup_flatten]
  refine ⟨fun t ht => List.Nodup.of_map _ (hT t ht).nodup_words, ?_⟩
  refine h.share.imp_of_mem fun {t t'} ht ht' hs => ?_
  intro z hz hz'
  obtain ⟨a, ha, b, hb, ha', hb', hab⟩ := psi_conflict (hT t ht) (hT t' ht') hz hz'
  exact hab (hs a ha ha' b hb hb')

theorem HasTree.congr {S S' : List Bool → Prop} (hS : ∀ x, S x ↔ S' x) (h : HasTree S) :
    HasTree S' := by
  obtain ⟨X, T, hX, hT, hP⟩ := h
  exact ⟨X, T, fun x => (hX x).trans (hS x), hT, hP⟩

theorem HasTree.single (x : List Bool) : HasTree (· = x) :=
  ⟨{x}, [], by simp, SpanTree.single x, by simp⟩

theorem HasTree.map {S : List Bool → Prop} (h : HasTree S) (F : List Bool → List Bool)
    (hF : Function.Injective F) (G : List Bool × ℕ → List Bool × ℕ) (hG : ∀ a, (G a).1 = F a.1)
    (hpsi : ∀ t, IsPsi t → IsPsi (t.map G)) : HasTree (fun x => ∃ y, S y ∧ x = F y) := by
  obtain ⟨X, T, hX, hT, hP⟩ := h
  refine ⟨X.image F, T.map (List.map G), ?_, hT.map F hF G (fun a _ => hG a), ?_⟩
  · intro x; simp only [Finset.mem_image, hX]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  · simp only [List.mem_map]
    rintro _ ⟨t, ht, rfl⟩; exact hpsi t (hP t ht)

theorem HasTree.pre {S : List Bool → Prop} (h : HasTree S) (w : List Bool) (hw : Dyck w) :
    HasTree (fun x => ∃ y, S y ∧ x = w ++ y) :=
  h.map (w ++ ·) (fun _ _ e => List.append_cancel_left e)
    (fun xi => (w ++ xi.1, w.length + xi.2)) (fun _ => rfl) (fun _ ht => ht.pre hw)

theorem HasTree.app {S : List Bool → Prop} (h : HasTree S) (w : List Bool) (hw : Dyck w) :
    HasTree (fun x => ∃ y, S y ∧ x = y ++ w) :=
  h.map (· ++ w) (fun _ _ e => List.append_cancel_right e)
    (fun xi => (xi.1 ++ w, xi.2)) (fun _ => rfl) (fun _ ht => ht.app hw)

theorem HasTree.wm {S : List Bool → Prop} (h : HasTree S) :
    HasTree (fun x => ∃ y, S y ∧ x = true :: (mirror y ++ [false])) :=
  h.map (fun y => true :: (mirror y ++ [false]))
    (fun a b e => by
      simp only [List.cons.injEq, true_and] at e
      exact mirror_injective (List.append_cancel_right e))
    (fun xi => (true :: (mirror xi.1 ++ [false]), xi.2 + 1)) (fun _ => rfl) (fun _ ht => ht.wm)

/-- `y ↦ 1 mirror(y) 0 v`. -/
theorem HasTree.wmApp {S : List Bool → Prop} (h : HasTree S) (v : List Bool) (hv : Dyck v) :
    HasTree (fun x => ∃ y, S y ∧ x = true :: (mirror y ++ false :: v)) := by
  refine (h.wm.app v hv).congr fun x => ?_
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by simp⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, by simp⟩

/-- Join three trees by one triple. -/
theorem HasTree.join3 {S1 S2 S3 : List Bool → Prop} (h1 : HasTree S1) (h2 : HasTree S2)
    (h3 : HasTree S3) (d12 : ∀ x, S1 x → S2 x → False) (d13 : ∀ x, S1 x → S3 x → False)
    (d23 : ∀ x, S2 x → S3 x → False) (ts : List (List Bool × ℕ)) (hpsi : IsPsi ts)
    (hf : List.Forall₂ (fun t (S : List Bool → Prop) => S t.1) ts [S1, S2, S3]) :
    HasTree (fun x => S1 x ∨ S2 x ∨ S3 x) := by
  obtain ⟨X1, T1, hX1, hT1, hP1⟩ := h1
  obtain ⟨X2, T2, hX2, hT2, hP2⟩ := h2
  obtain ⟨X3, T3, hX3, hT3, hP3⟩ := h3
  obtain ⟨t1, t2, t3, rfl, m1, m2, m3⟩ : ∃ t1 t2 t3, ts = [t1, t2, t3] ∧ S1 t1.1 ∧ S2 t2.1 ∧
      S3 t3.1 := by
    rcases hf with _ | ⟨m1, hf⟩; rcases hf with _ | ⟨m2, hf⟩; rcases hf with _ | ⟨m3, hf⟩
    rcases hf with _ | _
    exact ⟨_, _, _, rfl, m1, m2, m3⟩
  have dj : ∀ {A B : List Bool → Prop} {XA XB : Finset (List Bool)}, (∀ x, x ∈ XA ↔ A x) →
      (∀ x, x ∈ XB ↔ B x) → (∀ x, A x → B x → False) → Disjoint XA XB := by
    intro A B XA XB hA hB hAB
    rw [Finset.disjoint_left]; intro x h h'; exact hAB x ((hA x).mp h) ((hB x).mp h')
  refine ⟨X1 ∪ (X2 ∪ X3), [t1, t2, t3] :: (T1 ++ (T2 ++ (T3 ++ []))), ?_, ?_, ?_⟩
  · intro x; simp [hX1, hX2, hX3]
  · have := SpanTree.join' Prod.fst [t1, t2, t3] [(X1, T1), (X2, T2), (X3, T3)]
      (by simp [hT1, hT2, hT3])
      (by simp [dj hX1 hX2 d12, dj hX1 hX3 d13, dj hX2 hX3 d23])
      (.cons ((hX1 _).mpr m1) (.cons ((hX2 _).mpr m2) (.cons ((hX3 _).mpr m3) .nil)))
      (X1 ∪ (X2 ∪ X3)) (by intro i; simp)
    simpa using this
  · intro t ht
    simp only [List.mem_cons, List.append_nil, List.mem_append] at ht
    rcases ht with rfl | ht | ht | ht
    · exact hpsi
    · exact hP1 t ht
    · exact hP2 t ht
    · exact hP3 t ht

/-- A single tuple joined with singletons. -/
theorem HasTree.star (t : List (List Bool × ℕ)) (hpsi : IsPsi t) :
    HasTree (fun x => x ∈ t.map Prod.fst) := by
  have hnd := hpsi.nodup_words
  refine ⟨(t.map Prod.fst).toFinset, [t] ++ [], by simp, ?_, by simp [hpsi]⟩
  have := SpanTree.join' Prod.fst t (t.map fun a => ({a.1}, []))
    (by intro p hp; obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp; exact SpanTree.single _)
    (by
      rw [List.pairwise_map]
      exact (List.pairwise_map.mp hnd).imp fun h => Finset.disjoint_singleton.mpr h)
    (by
      clear hnd hpsi
      induction t with
      | nil => exact .nil
      | cons a t ih => exact .cons (by simp) ih)
    (t.map Prod.fst).toFinset (by intro i; simp)
  have e : (t.map fun a => (({a.1} : Finset (List Bool)), ([] : List (List (List Bool × ℕ))))).flatMap
      Prod.snd = [] := List.flatMap_eq_nil_iff.mpr (by simp)
  rw [e] at this; simpa using this

end MNW


-- ===== MNWTree2.lean =====

/-!
The spanning tree of [MNW, Lemma 7] (arXiv:1711.01636, Sec. 5)

Partition `D_k = E_k ⊔ F_k` (`E_k = 10 D_{k-1}` for `k ≠ 3`, `E_3 = D_3 \ {110010}`), and
`F_{k,j}` = the words `1 mirror(y) 0 v` with `y ∈ D_m`, `1 ≤ m ≤ j - 1`. Trees:
`E_k = 10 T_{k-1}`; `F_{k,2} = 1100 T_{k-2}`; `F_{k,j}` joins `F_{k,j-1}` with
`1 mirror(F_{j-1}) 0 v` and `1 mirror(E_{j-1}) 0 v` by `α((10)^{j-3}) v` for each `v ∈ D_{k-j}`;
`T_k` joins `F_k`, `10 F_{k-1}`, `10 E_{k-1}` by `β (10)^{k-3}`. Bases `k = 2, 3, 4` explicit.
-/

open KneserDev

namespace MNW

/-! ## Finite lists of words -/

/-- All bitstrings of length `n`. -/
def lists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (lists n).flatMap fun l => [false :: l, true :: l]

theorem mem_lists : ∀ (n : ℕ) (x : List Bool), x ∈ lists n ↔ x.length = n
  | 0, x => by cases x <;> simp [lists]
  | n + 1, x => by
    cases x with
    | nil => simp [lists]
    | cons b x =>
      simp only [lists, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨l, hl, h | h⟩ <;>
        · simp only [List.cons.injEq] at h; obtain ⟨-, rfl⟩ := h; exact (mem_lists n x).mp hl
      · intro h; exact ⟨x, (mem_lists n x).mpr h, by cases b <;> simp⟩

/-- Decidable Dyck test. -/
def dyckB (x : List Bool) : Bool := (cut 0 x).isNone && (x.count false == x.count true)

theorem dyckB_iff (x : List Bool) : dyckB x = true ↔ Dyck x := by
  constructor
  · intro h
    simp only [dyckB, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
    exact dyck_of_check x h.1 h.2
  · intro h
    have := Good.count h
    simp [dyckB, good_cut_none h, this]

/-- Dyck words of length `2n`. -/
def DW (n : ℕ) (x : List Bool) : Prop := Dyck x ∧ x.length = 2 * n

/-- The Dyck words of length `2n`, as a list. -/
def Dl (n : ℕ) : List (List Bool) := (lists (2 * n)).filter dyckB

theorem mem_Dl {n : ℕ} {x : List Bool} : x ∈ Dl n ↔ DW n x := by
  simp [Dl, List.mem_filter, mem_lists, dyckB_iff, DW, and_comm]

theorem mem_iff_of_sub {A B : List (List Bool)} (h : (∀ x ∈ A, x ∈ B) ∧ ∀ x ∈ B, x ∈ A)
    (x : List Bool) : x ∈ A ↔ x ∈ B := ⟨h.1 x, h.2 x⟩

theorem filter_iff {L L' : List (List Bool)} {P : List Bool → Bool}
    (h : (∀ x ∈ L, P x = true ↔ x ∈ L') ∧ ∀ x ∈ L', x ∈ L) (x : List Bool) :
    (x ∈ L ∧ P x = true) ↔ x ∈ L' :=
  ⟨fun ⟨h1, h2⟩ => (h.1 x h1).mp h2, fun h' => ⟨h.2 x h', (h.1 x (h.2 x h')).mpr h'⟩⟩

/-! ## `(10)^n` -/

/-- `(10)^n`. -/
def tens : ℕ → List Bool
  | 0 => []
  | n + 1 => true :: false :: tens n

theorem dyck_tens : ∀ n, Dyck (tens n)
  | 0 => Good.nil
  | n + 1 => Good.up (Good.down (dyck_tens n))

@[simp] theorem length_tens : ∀ n, (tens n).length = 2 * n
  | 0 => rfl
  | n + 1 => by simp [tens, length_tens n]; omega

theorem tens_succ' : ∀ n, tens (n + 1) = tens n ++ [true, false]
  | 0 => rfl
  | n + 1 => by
    have ih := tens_succ' n
    calc tens (n + 2) = true :: false :: tens (n + 1) := rfl
      _ = true :: false :: (tens n ++ [true, false]) := by rw [ih]
      _ = tens (n + 1) ++ [true, false] := rfl

@[simp] theorem mirror_tens : ∀ n, mirror (tens n) = tens n
  | 0 => rfl
  | n + 1 => by
    have h1 : mirror (tens (n + 1)) = tens n ++ [true, false] := by
      simp [tens, mirror_tens n]
    rw [h1, tens_succ']

@[simp] theorem tens_append_10 : ∀ (n : ℕ) (r : List Bool),
    tens n ++ true :: false :: r = true :: false :: (tens n ++ r)
  | 0, _ => rfl
  | n + 1, r => by simp only [tens, List.cons_append, tens_append_10 n r]

theorem dyck_10 (y : List Bool) : Dyck (true :: false :: y) ↔ Dyck y := by
  constructor
  · intro h; cases h with | up h => cases h with | down h => exact h
  · intro h; exact Good.up (Good.down h)

theorem dk_10 {n : ℕ} (y : List Bool) : DW (n + 1) (true :: false :: y) ↔ DW n y := by
  simp only [DW, dyck_10, List.length_cons]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-! ## The partition `E_k ⊔ F_k` -/

/-- The test separating `E_k` from `F_k`. -/
def eB (k : ℕ) (x : List Bool) : Bool :=
  if k = 3 then x != [true, true, false, false, true, false] else x.take 2 == [true, false]

def Ek (k : ℕ) (x : List Bool) : Prop := DW k x ∧ eB k x = true

def Fk (k : ℕ) (x : List Bool) : Prop := DW k x ∧ eB k x = false

theorem dk_iff_ef (k : ℕ) (x : List Bool) : DW k x ↔ Ek k x ∨ Fk k x := by
  unfold Ek Fk; cases eB k x <;> simp

theorem not_ek_fk {k : ℕ} {x : List Bool} (h1 : Ek k x) (h2 : Fk k x) : False := by
  have := h1.2.symm.trans h2.2; simp at this

theorem eB_10 {k : ℕ} (hk : k ≠ 3) (y : List Bool) : eB k (true :: false :: y) = true := by
  simp [eB, hk]

theorem eB_11 {k : ℕ} (hk : k ≠ 3) (y : List Bool) : eB k (true :: true :: y) = false := by
  simp [eB, hk]

theorem ek_tens {m : ℕ} (hm : 2 ≤ m) : Ek m (tens m) := by
  refine ⟨⟨dyck_tens m, by simp⟩, ?_⟩
  by_cases h3 : m = 3
  · subst h3; decide
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact eB_10 h3 _

theorem dyck_1100 : Dyck [true, true, false, false] := dyck_of_check _ (by decide) (by decide)

theorem fk_1100 {m : ℕ} (hm : 2 ≤ m) : Fk m ([true, true, false, false] ++ tens (m - 2)) := by
  refine ⟨⟨dyck_1100.append (dyck_tens _), by simp; omega⟩, ?_⟩
  by_cases h3 : m = 3
  · subst h3; decide
  · exact eB_11 h3 _

/-! ## Base cases -/

theorem dk2 (x : List Bool) : DW 2 x ↔ x ∈ [[true, false, true, false], [true, true, false, false]] := by
  rw [← mem_Dl]; exact mem_iff_of_sub (by decide +kernel) x

def D3L : List (List Bool) := [[true, true, true, false, false, false],
  [true, true, false, true, false, false], [true, true, false, false, true, false],
  [true, false, true, true, false, false], [true, false, true, false, true, false]]

theorem dk3 (x : List Bool) : DW 3 x ↔ x ∈ D3L := by
  rw [← mem_Dl]; exact mem_iff_of_sub (by decide +kernel) x

theorem tree_E2 : HasTree (Ek 2) :=
  (HasTree.single [true, false, true, false]).congr fun x => by
    rw [Ek, dk2]
    have := filter_iff (L := [[true, false, true, false], [true, true, false, false]]) (P := eB 2)
      (L' := [[true, false, true, false]]) (by decide) x
    rw [this]; simp

theorem tree_F2 : HasTree (Fk 2) :=
  (HasTree.single [true, true, false, false]).congr fun x => by
    rw [Fk, dk2]
    have := filter_iff (L := [[true, false, true, false], [true, true, false, false]])
      (P := fun x => !eB 2 x) (L' := [[true, true, false, false]]) (by decide) x
    simp only [Bool.not_eq_true'] at this
    rw [this]; simp

theorem tree_F3 : HasTree (Fk 3) :=
  (HasTree.single [true, true, false, false, true, false]).congr fun x => by
    rw [Fk, dk3]
    have := filter_iff (L := D3L) (P := fun x => !eB 3 x)
      (L' := [[true, true, false, false, true, false]]) (by decide) x
    simp only [Bool.not_eq_true'] at this
    rw [this]; simp

theorem tree_E3 : HasTree (Ek 3) := by
  refine (HasTree.star deltaP (isPsi_pat (Or.inr (Or.inr (Or.inr rfl))))).congr fun x => ?_
  rw [Ek, dk3]
  have := filter_iff (L := D3L) (P := eB 3) (L' := deltaP.map Prod.fst) (by decide) x
  rw [this]

theorem psi_alpha (w : List Bool) (hw : Dyck w) : IsPsi (alphaP w) := isPsi_pat (Or.inl ⟨w, hw, rfl⟩)
theorem psi_beta : IsPsi betaP := isPsi_pat (Or.inr (Or.inl rfl))
theorem psi_gamma : IsPsi gammaP := isPsi_pat (Or.inr (Or.inr (Or.inl rfl)))

theorem tree_D3 : HasTree (DW 3) := by
  have h := HasTree.join3 (HasTree.star (alphaP []) (psi_alpha [] Good.nil))
    (HasTree.single [true, false, true, true, false, false])
    (HasTree.single [true, false, true, false, true, false])
    (by intro x h1 h2; subst h2; revert h1; decide)
    (by intro x h1 h2; subst h2; revert h1; decide)
    (by intro x h1 h2; subst h2; revert h1; decide)
    betaP psi_beta (.cons (by decide) (.cons rfl (.cons rfl .nil)))
  refine h.congr fun x => ?_
  rw [dk3]
  have e : ∀ x : List Bool, (x ∈ (alphaP []).map Prod.fst ∨ x = [true, false, true, true, false, false] ∨
      x = [true, false, true, false, true, false]) ↔
      x ∈ (alphaP []).map Prod.fst ++ [[true, false, true, true, false, false],
        [true, false, true, false, true, false]] := by
    intro x; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rw [e]; exact mem_iff_of_sub (by decide) x

def D4L : List (List Bool) := [[true, true, true, true, false, false, false, false],
  [true, true, true, false, true, false, false, false], [true, true, true, false, false, true, false, false],
  [true, true, true, false, false, false, true, false], [true, true, false, true, true, false, false, false],
  [true, true, false, true, false, true, false, false], [true, true, false, true, false, false, true, false],
  [true, true, false, false, true, true, false, false], [true, true, false, false, true, false, true, false],
  [true, false, true, true, true, false, false, false], [true, false, true, true, false, true, false, false],
  [true, false, true, true, false, false, true, false], [true, false, true, false, true, true, false, false],
  [true, false, true, false, true, false, true, false]]

theorem dk4 (x : List Bool) : DW 4 x ↔ x ∈ D4L := by
  rw [← mem_Dl]; exact mem_iff_of_sub (by decide +kernel) x

/-- `α(ε) 10`. -/
def t4 : List (List Bool × ℕ) := (alphaP []).map fun xi => (xi.1 ++ [true, false], xi.2)
/-- `1 mirror(β) 0`. -/
def t3 : List (List Bool × ℕ) := betaP.map fun xi => (true :: (mirror xi.1 ++ [false]), xi.2 + 1)

theorem dyck_10' : Dyck [true, false] := dyck_of_check _ (by decide) (by decide)

theorem tree_F4 : HasTree (Fk 4) := by
  have h := HasTree.join3 (HasTree.star gammaP psi_gamma)
    (HasTree.star t4 ((psi_alpha [] Good.nil).app dyck_10'))
    (HasTree.star t3 psi_beta.wm)
    (by intro x h1 h2; revert x; decide +kernel)
    (by intro x h1 h2; revert x; decide +kernel)
    (by intro x h1 h2; revert x; decide +kernel)
    (alphaP [true, false]) (psi_alpha _ dyck_10')
    (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
  refine h.congr fun x => ?_
  have e : (x ∈ gammaP.map Prod.fst ∨ x ∈ t4.map Prod.fst ∨ x ∈ t3.map Prod.fst) ↔
      x ∈ gammaP.map Prod.fst ++ t4.map Prod.fst ++ t3.map Prod.fst := by
    simp only [List.mem_append, or_assoc]
  rw [e, Fk, dk4]
  have := filter_iff (L := D4L) (P := fun x => !eB 4 x)
    (L' := gammaP.map Prod.fst ++ t4.map Prod.fst ++ t3.map Prod.fst) (by decide +kernel) x
  simp only [Bool.not_eq_true'] at this
  rw [this]

/-! ## The inductive steps -/

theorem take2_10 {x : List Bool} (h : (x.take 2 == [true, false]) = true) :
    ∃ y, x = true :: false :: y := by
  match x, h with
  | a :: b :: y, h => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨y, rfl⟩
  | [], h => simp at h
  | [_], h => simp at h

/-- `E_k = 10 D_{k-1}` for `k ≥ 4`. -/
theorem tree_E {k : ℕ} (hk : 4 ≤ k) (h : HasTree (DW (k - 1))) : HasTree (Ek k) := by
  refine (h.pre [true, false] dyck_10').congr fun x => ?_
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h3 : n + 1 ≠ 3 := by omega
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(dk_10 y).mpr (by simpa using hy), eB_10 h3 y⟩
  · rintro ⟨hd, he⟩
    simp only [eB, h3, ↓reduceIte] at he
    obtain ⟨y, rfl⟩ := take2_10 he
    exact ⟨y, by simpa using (dk_10 y).mp hd, rfl⟩

/-- `T_k` from `F_k`, `E_{k-1}`, `F_{k-1}` for `k ≥ 4`. -/
theorem tree_T {k : ℕ} (hk : 4 ≤ k) (hF : HasTree (Fk k)) (hE' : HasTree (Ek (k - 1)))
    (hF' : HasTree (Fk (k - 1))) : HasTree (DW k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h3 : n + 1 ≠ 3 := by omega
  simp only [Nat.add_sub_cancel] at hE' hF'
  have psi := psi_beta.app (dyck_tens (n - 2))
  have h := HasTree.join3 hF (hF'.pre [true, false] dyck_10') (hE'.pre [true, false] dyck_10')
    (by rintro x hx ⟨y, -, rfl⟩; have := hx.2; simp [eB_10 h3] at this)
    (by rintro x hx ⟨y, -, rfl⟩; have := hx.2; simp [eB_10 h3] at this)
    (by
      rintro x ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at e
      subst e; exact not_ek_fk hy' hy)
    _ psi ?_
  · refine h.congr fun x => ?_
    constructor
    · rintro (hx | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact hx.1
      · exact (dk_10 y).mpr hy.1
      · exact (dk_10 y).mpr hy.1
    · intro hx
      cases he : eB (n + 1) x
      · exact Or.inl ⟨hx, he⟩
      · simp only [eB, h3, ↓reduceIte] at he
        obtain ⟨y, rfl⟩ := take2_10 he
        have hy := (dk_10 y).mp hx
        rcases (dk_iff_ef n y).mp hy with h' | h'
        · exact Or.inr (Or.inr ⟨y, h', rfl⟩)
        · exact Or.inr (Or.inl ⟨y, h', rfl⟩)
  · simp only [betaP, List.map_cons, List.map_nil]
    refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
    · refine ⟨⟨(dyck_of_check [true, true, true, false, false, false] (by decide) (by decide)).append
        (dyck_tens _), by simp; omega⟩, ?_⟩
      exact eB_11 h3 _
    · refine ⟨[true, true, false, false] ++ tens (n - 2), ?_, by simp⟩
      have := fk_1100 (m := n) (by omega)
      exact this
    · refine ⟨tens n, ek_tens (by omega), ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp [tens]

/-! ## The sets `F_{k,j}` -/

/-- `F_{k,j}`: the words `1 mirror(y) 0 v`, `y ∈ D_m`, `1 ≤ m ≤ j - 1`, `v ∈ D_{k-1-m}`. -/
def Fkj (k j : ℕ) (x : List Bool) : Prop :=
  ∃ m y v, 1 ≤ m ∧ m + 1 ≤ j ∧ DW m y ∧ DW (k - 1 - m) v ∧ x = true :: (mirror y ++ false :: v)

theorem block_unique {y y' v v' : List Bool} (hy : Dyck y) (hy' : Dyck y')
    (h : true :: (mirror y ++ false :: v) = true :: (mirror y' ++ false :: v')) : y = y' ∧ v = v' := by
  simp only [List.cons.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := dyck_prefix_unique (dyck_mirror hy) (dyck_mirror hy') h
  exact ⟨mirror_injective h1, h2⟩

theorem dk1 (y : List Bool) : DW 1 y ↔ y = [true, false] := by
  rw [← mem_Dl]
  have := mem_iff_of_sub (A := Dl 1) (B := [[true, false]]) (by decide +kernel) y
  rw [this]; simp

/-- `F_{k,2} = 1100 T_{k-2}`. -/
theorem tree_Fk2 {k : ℕ} (hk : 3 ≤ k) (h : HasTree (DW (k - 2))) : HasTree (Fkj k 2) := by
  refine (h.pre [true, true, false, false] dyck_1100).congr fun x => ?_
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨1, [true, false], v, le_rfl, le_rfl, (dk1 _).mpr rfl, by
      rw [show k - 1 - 1 = k - 2 by omega]; exact hv, rfl⟩
  · rintro ⟨m, y, v, h1, h2, hy, hv, rfl⟩
    obtain rfl : m = 1 := by omega
    rw [(dk1 y).mp hy]
    exact ⟨v, by rw [show k - 2 = k - 1 - 1 by omega]; exact hv, rfl⟩

theorem dyck_head {z : List Bool} (hz : Dyck z) (hne : z ≠ []) : ∃ z', z = true :: z' := by
  cases z with
  | nil => exact absurd rfl hne
  | cons b z' => cases hz with | up _ => exact ⟨z', rfl⟩

/-- `F_k = F_{k,k}` for `k ≥ 4`. -/
theorem fk_iff_fkj {k : ℕ} (hk : 4 ≤ k) (x : List Bool) : Fk k x ↔ Fkj k k x := by
  have h3 : k ≠ 3 := by omega
  constructor
  · rintro ⟨⟨hd, hl⟩, he⟩
    cases x with
    | nil => simp at hl; omega
    | cons b x' =>
      cases hd with
      | up hd =>
        obtain ⟨u, v, hu, hv, rfl⟩ := Good.split (h := 0) hd
        have hu0 : u ≠ [] := by
          rintro rfl; simp [eB, h3] at he
        obtain ⟨m, hm⟩ := Good.length_even hu
        have hm1 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | h
          · simp at hm; exact absurd hm hu0
          · exact h
        simp only [List.length_cons, List.length_append] at hl
        refine ⟨m, mirror u, v, hm1, by omega, ⟨dyck_mirror hu, by simp; omega⟩,
          ⟨hv, by omega⟩, by simp⟩
  · rintro ⟨m, y, v, h1, h2, ⟨hy, hyl⟩, ⟨hv, hvl⟩, rfl⟩
    refine ⟨⟨Dyck.node (dyck_mirror hy) hv, by simp; omega⟩, ?_⟩
    obtain ⟨z, hz⟩ := dyck_head (dyck_mirror hy) (by
      intro h; have := congrArg List.length h
      simp only [length_mirror, List.length_nil] at this; omega)
    rw [hz]; exact eB_11 h3 _

/-- The accumulated tree after processing the words `v ∈ L` at step `j`. -/
def Acc (k j : ℕ) (L : List (List Bool)) (x : List Bool) : Prop :=
  Fkj k (j - 1) x ∨ ∃ v ∈ L, ∃ y, DW (j - 1) y ∧ x = true :: (mirror y ++ false :: v)

theorem tree_acc {k j : ℕ} (hj : 3 ≤ j) (hjk : j ≤ k) (h0 : HasTree (Fkj k (j - 1)))
    (hE : HasTree (Ek (j - 1))) (hF : HasTree (Fk (j - 1))) :
    ∀ L : List (List Bool), L.Nodup → (∀ v ∈ L, DW (k - j) v) → HasTree (Acc k j L) := by
  intro L
  induction L with
  | nil =>
    intro _ _
    exact h0.congr fun x => by simp [Acc]
  | cons v L ih =>
    intro hnd hL
    rw [List.nodup_cons] at hnd
    have hv := hL v (by simp)
    have hL' : ∀ v ∈ L, DW (k - j) v := fun v' h => hL v' (by simp [h])
    have hacc := ih hnd.2 hL'
    have psi := (psi_alpha (tens (j - 3)) (dyck_tens _)).app hv.1
    -- a word of a block determines its `y` and `v`
    have blk : ∀ {y v' : List Bool} {x}, DW (j - 1) y → x = true :: (mirror y ++ false :: v) →
        Acc k j L x → False := by
      rintro y v' x hy rfl (⟨m, y', v'', h1, h2, hy', hv'', e⟩ | ⟨v', hv', y', hy', e⟩)
      · obtain ⟨rfl, -⟩ := block_unique hy.1 hy'.1 e
        have := hy.2; have := hy'.2; omega
      · obtain ⟨-, rfl⟩ := block_unique hy.1 hy'.1 e
        exact hnd.1 hv'
    have h := HasTree.join3 (hF.wmApp v hv.1) hacc (hE.wmApp v hv.1)
      (by rintro x ⟨y, hy, rfl⟩ hx; exact blk (v' := v) hy.1 rfl hx)
      (by
        rintro x ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
        obtain ⟨rfl, -⟩ := block_unique hy.1.1 hy'.1.1 e
        exact not_ek_fk hy' hy)
      (by rintro x hx ⟨y, hy, rfl⟩; exact blk (v' := v) hy.1 rfl hx)
      _ psi ?_
    · refine h.congr fun x => ?_
      constructor
      · rintro (⟨y, hy, rfl⟩ | hx | ⟨y, hy, rfl⟩)
        · exact Or.inr ⟨v, by simp, y, hy.1, rfl⟩
        · rcases hx with hx | ⟨v', hv', y, hy, e⟩
          · exact Or.inl hx
          · exact Or.inr ⟨v', by simp [hv'], y, hy, e⟩
        · exact Or.inr ⟨v, by simp, y, hy.1, rfl⟩
      · rintro (hx | ⟨v', hv', y, hy, rfl⟩)
        · exact Or.inr (Or.inl (Or.inl hx))
        · simp only [List.mem_cons] at hv'
          rcases hv' with rfl | hv'
          · rcases (dk_iff_ef _ y).mp hy with h' | h'
            · exact Or.inr (Or.inr ⟨y, h', rfl⟩)
            · exact Or.inl ⟨y, h', rfl⟩
          · exact Or.inr (Or.inl (Or.inr ⟨v', hv', y, hy, rfl⟩))
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
      simp only [alphaP, List.map_cons, List.map_nil, Nat.add_sub_cancel]
      refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
      · refine ⟨[true, true, false, false] ++ tens n, ?_, by simp [mirror_tens]⟩
        have := fk_1100 (m := n + 2) (by omega)
        simpa using this
      · refine Or.inl ⟨n + 1, tens (n + 1), true :: false :: v, by omega, by omega,
          ⟨dyck_tens _, by simp⟩, ⟨(dyck_10 v).mpr hv.1, by simp [hv.2]; omega⟩, ?_⟩
        simp [mirror_tens, tens_succ']
      · refine ⟨tens (n + 2), ek_tens (by omega), ?_⟩
        simp [mirror_tens, tens_succ']

/-- One step `F_{k,j-1} → F_{k,j}`. -/
theorem tree_Fkj_step {k j : ℕ} (hj : 3 ≤ j) (hjk : j ≤ k) (h0 : HasTree (Fkj k (j - 1)))
    (hE : HasTree (Ek (j - 1))) (hF : HasTree (Fk (j - 1))) : HasTree (Fkj k j) := by
  refine (tree_acc hj hjk h0 hE hF (Dl (k - j)).dedup (List.nodup_dedup _)
    (fun v hv => mem_Dl.mp (List.mem_dedup.mp hv))).congr fun x => ?_
  constructor
  · rintro (⟨m, y, v, h1, h2, hy, hv, e⟩ | ⟨v, hv, y, hy, rfl⟩)
    · exact ⟨m, y, v, h1, by omega, hy, hv, e⟩
    · refine ⟨j - 1, y, v, by omega, by omega, hy, ?_, rfl⟩
      rw [show k - 1 - (j - 1) = k - j by omega]
      exact mem_Dl.mp (List.mem_dedup.mp hv)
  · rintro ⟨m, y, v, h1, h2, hy, hv, e⟩
    by_cases hm : m + 1 ≤ j - 1
    · exact Or.inl ⟨m, y, v, h1, hm, hy, hv, e⟩
    · obtain rfl : m = j - 1 := by omega
      refine Or.inr ⟨v, List.mem_dedup.mpr (mem_Dl.mpr ?_), y, hy, e⟩
      rw [show k - j = k - 1 - (j - 1) by omega]; exact hv

/-- `F_k` for `k ≥ 5`. -/
theorem tree_F {k : ℕ} (hk : 5 ≤ k) (hT : HasTree (DW (k - 2)))
    (hEF : ∀ m, 2 ≤ m → m ≤ k - 1 → HasTree (Ek m) ∧ HasTree (Fk m)) : HasTree (Fk k) := by
  have key : ∀ j, 2 ≤ j → j ≤ k → HasTree (Fkj k j) := by
    intro j hj hjk
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_ge j 2 with h | h
      · obtain rfl : j = 1 := by omega
        exact tree_Fk2 (by omega) hT
      · have := hEF j (by omega) (by omega)
        exact tree_Fkj_step (j := j + 1) (by omega) hjk (by simpa using ih h (by omega))
          (by simpa using this.1) (by simpa using this.2)
  exact (key k (by omega) le_rfl).congr fun x => (fk_iff_fkj (by omega) x).symm

/-! ## Lemma 7 -/

theorem tree_all : ∀ k, 2 ≤ k → HasTree (Ek k) ∧ HasTree (Fk k) ∧ (3 ≤ k → HasTree (DW k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.lt_or_ge k 5 with h5 | h5
    · interval_cases k
      · exact ⟨tree_E2, tree_F2, fun h => by omega⟩
      · exact ⟨tree_E3, tree_F3, fun _ => tree_D3⟩
      · have i3 := ih 3 (by omega) (by omega)
        exact ⟨tree_E (by omega) tree_D3, tree_F4, fun _ => tree_T le_rfl tree_F4 i3.1 i3.2.1⟩
    · have i1 := ih (k - 1) (by omega) (by omega)
      have i2 := ih (k - 2) (by omega) (by omega)
      have hF := tree_F h5 (i2.2.2 (by omega)) (fun m hm hmk => by
        have := ih m (by omega) hm; exact ⟨this.1, this.2.1⟩)
      exact ⟨tree_E (by omega) (i1.2.2 (by omega)), hF,
        fun _ => tree_T (by omega) hF i1.1 i1.2.1⟩

/-- [MNW, Lemma 7] with Lemma 6: a conflict-free spanning tree of flippable tuples on `D_k`. -/
theorem lemma7 (k : ℕ) (hk : 3 ≤ k) : ∃ X : Finset (List Bool), ∃ T : List (List (List Bool × ℕ)),
    (∀ x, x ∈ X ↔ Dyck x ∧ x.length = 2 * k) ∧ SpanTree Prod.fst X T ∧
    (∀ t ∈ T, LFlippable t) ∧ T.flatten.Nodup := by
  obtain ⟨X, T, hX, hT, hP⟩ := (tree_all k (by omega)).2.2 hk
  exact ⟨X, T, hX, hT, fun t ht => (hP t ht).flippable, nodup_of_tree hT hP⟩

end MNW


-- ===== MNWFinal.lean =====

/-!
The odd graphs `K(2k+1, k)`, `k ≥ 3`, are Hamiltonian

T. Mütze, J. Nummenpalo, B. Walczak, 'Sparse Kneser graphs are Hamiltonian', arXiv:1711.01636,
Theorem 1 (odd graphs). Assembly: the cycle factor (Lemmas 1, 2), the conflict-free spanning tree
(Lemmas 4–7, `MNW.lemma7`) and the gluing lemma (Lemma 3, `KneserDev.isHamiltonian_of_spanTree`).
-/

open KneserDev Equiv

namespace MNW

/-- Vertices of `K(2k+1, k)`. -/
abbrev V (k : ℕ) := {s : Finset (Fin (2 * k + 1)) // s.card = k}

open Classical in
/-- Marked word `(x, i)` ↦ the tail `P(x)_i` of the arc `e(x, i)` (or `z0` if invalid). -/
noncomputable def tailV (k : ℕ) (z0 : V k) (xi : List Bool × ℕ) : V k :=
  if h : (Dyck xi.1 ∧ xi.1.length = 2 * k) ∧ xi.2 < 2 * k + 1 then
    fullEquiv k ⟨⟨xi.1, h.1⟩, ⟨xi.2, h.2⟩⟩ else z0

/-- Path vertex ↦ Kneser vertex (or `z0`). -/
noncomputable def vertV (k : ℕ) (z0 : V k) (e : List Bool) : V k :=
  if h : e.length = 2 * k ∧ (2 * e.count true = 2 * k ∨ 2 * e.count true = 2 * k + 2) then
    kEquiv k ⟨e, h⟩ else z0

theorem tailV_eq {k : ℕ} (z0 : V k) {x : List Bool} (hx : Dyck x) (hl : x.length = 2 * k) {i : ℕ}
    (hi : i < 2 * k + 1) : tailV k z0 (x, i) = fullEquiv k ⟨⟨x, hx, hl⟩, ⟨i, hi⟩⟩ := by
  rw [tailV, dif_pos (⟨⟨hx, hl⟩, hi⟩ : (Dyck x ∧ x.length = 2 * k) ∧ i < 2 * k + 1)]

theorem tailV_vert {k : ℕ} (z0 : V k) {x : List Bool} (hx : Dyck x) (hl : x.length = 2 * k) {i : ℕ}
    {a : List Bool} (ha : (path x)[i]? = some a) : tailV k z0 (x, i) = vertV k z0 a := by
  have hi : i < 2 * k + 1 := by
    have := Ctx.lt_of_getElem?_some ha; rwa [length_path x hx, hl] at this
  have hm := mem_path x hx a (List.mem_of_getElem? ha)
  rw [hl] at hm
  rw [tailV_eq z0 hx hl hi, vertV, dif_pos hm]
  simp only [fullEquiv, Equiv.trans_apply]
  congr 1
  apply Subtype.ext
  simp only [pathEquiv, Equiv.coe_fn_mk, enc]
  exact (List.getElem?_eq_some_iff.mp ha).2

theorem factor_tailV {k : ℕ} (z0 : V k) {x : List Bool} (hx : Dyck x) (hl : x.length = 2 * k)
    {i : ℕ} (hi : i + 1 < 2 * k + 1) : factor k (tailV k z0 (x, i)) = tailV k z0 (x, i + 1) := by
  rw [tailV_eq z0 hx hl (by omega), tailV_eq z0 hx hl hi]
  have h1 := factor_zpow_apply k 1 ⟨⟨x, hx, hl⟩, ⟨i, by omega⟩⟩
  have h2 := rot_zpow_apply k 1 ⟨⟨x, hx, hl⟩, ⟨i, by omega⟩⟩
  simp only [zpow_one] at h1 h2
  rw [h1, h2]
  congr 2
  rw [finRotate_apply]
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (by simp [Fin.lt_def]; omega)]

theorem chain_map_of_mem {β γ : Type*} {R : β → β → Prop} {S : γ → γ → Prop} (f : β → γ)
    (P : β → Prop) (H : ∀ a b, P a → P b → R a b → S (f a) (f b)) :
    ∀ {l : List β}, l.IsChain R → (∀ e ∈ l, P e) → (l.map f).IsChain S
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.IsChain.singleton _
  | a :: b :: l, h, hP => by
    rw [List.isChain_cons_cons] at h
    simp only [List.map_cons]
    rw [List.isChain_cons_cons]
    refine ⟨H a b (hP a (by simp)) (hP b (by simp)) h.1, ?_⟩
    have := chain_map_of_mem f P H h.2 (fun e he => hP e (by simp_all))
    simpa using this

/-- In a flippable tuple every mark is the tail of an edge of the path. -/
theorem LFlippable.mark_lt {t : List (List Bool × ℕ)} (h : LFlippable t) :
    ∀ xi ∈ t, Dyck xi.1 → xi.2 + 1 < xi.1.length + 1 := by
  obtain ⟨q0, p0, L, hF, -, -⟩ := h
  intro xi hxi hd
  obtain ⟨e, -, he⟩ := forall₂_exists_left hF xi hxi
  have : xi.2 + 1 < (path xi.1).length := by
    rcases he with ⟨-, h2⟩ | ⟨-, h2⟩ <;> exact Ctx.lt_of_getElem?_some h2
  rwa [length_path _ hd] at this

/-- The bridge: a flippable tuple of marked words gives a flippable tuple of `K(2k+1, k)`. -/
theorem flippable_of_L {k : ℕ} (hk : 1 ≤ k) (z0 : V k) {t : List (List Bool × ℕ)}
    (h : LFlippable t) (ht : ∀ xi ∈ t, Dyck xi.1 ∧ xi.1.length = 2 * k) :
    Flippable (kneser (2 * k + 1) k) (factor k) (t.map (tailV k z0)) := by
  obtain ⟨q0, p0, L, hF, hch, hcl⟩ := h
  -- every vertex of the flipping cycle lies in `B_k`
  let PB : List Bool → Prop := fun e => e.length = 2 * k ∧
    (2 * e.count true = 2 * k ∨ 2 * e.count true = 2 * k + 2)
  have inB : ∀ (x : List Bool) (i : ℕ) (a : List Bool), Dyck x → x.length = 2 * k →
      (path x)[i]? = some a → PB a := by
    intro x i a hx hl ha
    have := mem_path x hx a (List.mem_of_getElem? ha); rw [hl] at this; exact this
  have hE : ∀ e ∈ (q0, p0) :: L, PB e.1 ∧ PB e.2 := by
    intro e he
    obtain ⟨xi, hxi, hpa⟩ := forall₂_exists_right hF e he
    obtain ⟨hx, hl⟩ := ht xi hxi
    rcases hpa with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨inB _ _ _ hx hl h1, inB _ _ _ hx hl h2⟩
    · exact ⟨inB _ _ _ hx hl h2, inB _ _ _ hx hl h1⟩
  have adj : ∀ a b, PB a → PB b → OneFlip a b →
      (kneser (2 * k + 1) k).Adj (vertV k z0 a) (vertV k z0 b) := by
    intro a b ha hb hab
    rw [vertV, vertV, dif_pos ha, dif_pos hb]
    exact kneser_adj_flip hk ⟨a, ha⟩ ⟨b, hb⟩ hab
  refine ⟨vertV k z0 q0, vertV k z0 p0, L.map fun e => (vertV k z0 e.1, vertV k z0 e.2), ?_, ?_, ?_⟩
  · have := forall₂_map_both (S := fun e t => IsArc (factor k) t e.1 e.2)
      (fun e => (vertV k z0 e.1, vertV k z0 e.2)) (tailV k z0) (fun e xi hh => ?_)
      (forall₂_mem_right hF)
    · simpa using this
    · obtain ⟨hpa, hxi⟩ := hh
      obtain ⟨hx, hl⟩ := ht xi hxi
      obtain ⟨x, i⟩ := xi
      simp only at hx hl hpa ⊢
      rcases hpa with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi : i + 1 < 2 * k + 1 := by
          have := Ctx.lt_of_getElem?_some h2; rwa [length_path _ hx, hl] at this
        left
        refine ⟨(tailV_vert z0 hx hl h1).symm, ?_⟩
        rw [factor_tailV z0 hx hl hi, tailV_vert z0 hx hl h2]
      · have hi : i + 1 < 2 * k + 1 := by
          have := Ctx.lt_of_getElem?_some h2; rwa [length_path _ hx, hl] at this
        right
        refine ⟨?_, (tailV_vert z0 hx hl h1).symm⟩
        rw [factor_tailV z0 hx hl hi, tailV_vert z0 hx hl h2]
  · have := chain_map_of_mem (R := fun e f : List Bool × List Bool => OneFlip e.2 f.1)
      (S := fun e f => (kneser (2 * k + 1) k).Adj f.1 e.2)
      (fun e => (vertV k z0 e.1, vertV k z0 e.2)) (fun e => PB e.1 ∧ PB e.2)
      (fun a b ha hb hab => (adj _ _ ha.2 hb.1 hab).symm) hch hE
    simpa using this
  · have hl := hE _ (List.getLast_mem (by simp))
    have h0 := hE (q0, p0) (by simp)
    have := (adj _ _ hl.2 h0.1 hcl).symm
    show (kneser (2 * k + 1) k).Adj (vertV k z0 q0)
      ((((q0, p0) :: L).map (fun e => (vertV k z0 e.1, vertV k z0 e.2))).getLast (by simp)).2
    rw [List.getLast_map]; exact this

theorem finRotate_two_ne {m : ℕ} (hm : 2 ≤ m) (i : Fin (m + 1)) :
    finRotate (m + 1) (finRotate (m + 1) i) ≠ i := by
  rw [finRotate_apply, finRotate_apply]
  intro h
  have h' : i + (1 + 1) = i + 0 := by rw [← add_assoc, h, add_zero]
  have h2 := add_left_cancel h'
  have := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.one_mod_eq_one.mpr (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- [MNW, Theorem 1] (odd graphs), development form: `K(2k+1, k)` is Hamiltonian for `k ≥ 3`. -/
theorem odd_hamiltonian (k : ℕ) (hk : 3 ≤ k) : (kneser (2 * k + 1) k).IsHamiltonian := by
  obtain ⟨X, T, hX, hT, hfl, hnd⟩ := lemma7 k hk
  let x0 : Dk k := ⟨tens k, dyck_tens k, length_tens k⟩
  let z0 : V k := fullEquiv k ⟨x0, 0⟩
  let r : V k → List Bool := fun z => ((fullEquiv k).symm z).1.1
  have hr : ∀ a b, (factor k).SameCycle a b ↔ r a = r b := by
    intro a b
    obtain ⟨p, rfl⟩ := (fullEquiv k).surjective a
    obtain ⟨q, rfl⟩ := (fullEquiv k).surjective b
    rw [sameCycle_factor]
    simp only [r, Equiv.symm_apply_apply]
    exact Subtype.ext_iff
  have hσ2 : ∀ z, factor k (factor k z) ≠ z := by
    intro z
    obtain ⟨p, rfl⟩ := (fullEquiv k).surjective z
    have h1 := factor_zpow_apply k 1 p
    have h2 := rot_zpow_apply k 1 p
    simp only [zpow_one] at h1 h2
    have h1' := factor_zpow_apply k 1 (rot k p)
    have h2' := rot_zpow_apply k 1 (rot k p)
    simp only [zpow_one] at h1' h2'
    rw [h1, h1', h2', h2]
    intro he
    have := congrArg Sigma.snd ((fullEquiv k).injective he)
    simp only at this
    exact finRotate_two_ne (m := 2 * k) (by omega) p.2 (by simpa using this)
  have h3 : 3 ≤ Fintype.card (V k) := by
    have := Fintype.card_le_of_injective (fun i : Fin (2 * k + 1) => fullEquiv k ⟨x0, i⟩)
      (fun i j h => by
        have := congrArg Sigma.snd ((fullEquiv k).injective h)
        simpa using this)
    rw [Fintype.card_fin] at this
    exact le_trans (by omega : 3 ≤ 2 * k + 1) this
  -- validity of the marked words of the tree
  have valid : ∀ a ∈ T.flatten, (Dyck a.1 ∧ a.1.length = 2 * k) ∧ a.2 < 2 * k + 1 := by
    intro a ha
    have h1 := (hX a.1).mp (spanTree_tails' hT a ha)
    obtain ⟨t, htT, hat⟩ := List.mem_flatten.mp ha
    have := (hfl t htT).mark_lt a hat h1.1
    exact ⟨h1, by omega⟩
  have hrg : ∀ a ∈ T.flatten, r (tailV k z0 a) = id a.1 := by
    intro a ha
    obtain ⟨h1, h2⟩ := valid a ha
    rw [tailV, dif_pos ⟨h1, h2⟩]
    simp [r]
  have hT' := hT.map id (fun _ _ h => h) (tailV k z0) hrg
  rw [Finset.image_id] at hT'
  refine isHamiltonian_of_spanTree (kneser (2 * k + 1) k) (factor k) (factor_adj (by omega)) h3 r hr
    hσ2 X ?hX _ hT' ?hfl ?hnd
  case hfl =>
    intro ts hts
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hts
    exact flippable_of_L (by omega) z0 (hfl t ht) (fun xi hxi =>
      (valid xi (List.mem_flatten.mpr ⟨t, ht, hxi⟩)).1)
  case hnd =>
    rw [← List.map_flatten]
    refine hnd.map_on fun a ha b hb hab => ?_
    obtain ⟨ha1, ha2⟩ := valid a ha
    obtain ⟨hb1, hb2⟩ := valid b hb
    rw [tailV_eq z0 ha1.1 ha1.2 ha2, tailV_eq z0 hb1.1 hb1.2 hb2] at hab
    have e := (fullEquiv k).injective hab
    have e1 := congrArg (fun p => p.1.1) e
    have e2 := congrArg (fun p => p.2.1) e
    simp only at e1 e2
    exact Prod.ext e1 e2
  case hX =>
    intro a
    rw [hX]
    exact ⟨((fullEquiv k).symm a).1.2.1, ((fullEquiv k).symm a).1.2.2⟩

end MNW

/-- H2 in the development setting (`KneserDev.kneser` is the local copy of the statement's graph). -/
theorem KneserDev.H2_dev : ∀ k : ℕ, 3 ≤ k → (KneserDev.kneser (2 * k + 1) k).IsHamiltonian :=
  fun k hk => MNW.odd_hamiltonian k hk



theorem OMA.solution : OMA.R_oeis_a354568_R2.H2 :=
  fun k hk => MNW.odd_hamiltonian k hk
