import OMAReductions.R_opg_3_edge_coloring_conjecture_R2

/-!
# Proof of H1 (Hamiltonian Case) for Reduction R2 of the 3-Edge-Coloring Conjecture

Credit: @bigdegenenergy

Let `G = (V, E, src, tgt)` be a finite loopless cubic multigraph on `n = |V| ≥ 4` (even) vertices
whose underlying simple graph is Hamiltonian.

1. A Hamiltonian cycle yields a vertex bijection `v : Fin n ≃ V` and `n` distinct cycle edges
   `c : Fin n → E` joining `v i` to `v (i + 1)` (modulo `n`).
2. Removing the cycle edges `C` leaves a 1-regular edge set `M = E \ C` (a perfect matching).
   Pick any chord `e₀ ∈ M` and set `M' = M \ {e₀}`.
3. For each vertex `u`, `M'` has degree `1` if `u ∉ {src e₀, tgt e₀}` and `0` otherwise.
   Including the cycle edge `c i` in `S ⊆ C` whenever the prefix `{v 0, ..., v i}` contains an odd
   number of vertices outside `{src e₀, tgt e₀}` gives a subgraph `H = M' ∪ S ⊆ E \ {e₀}` in which
   every vertex has degree `0` or `2`.
4. Any finite loopless multigraph `H` with all vertex degrees in `{0, 2}` admits a conservative
   `{-1, +1}`-flow `g` supported on `H`: the two fixed-point-free involutions `α` (swap endpoints
   of an edge) and `β` (swap the two incident edges at a vertex) on half-edges of `H` satisfy
   `α * φ = φ⁻¹ * α` for `φ = β * α`, so `α` pairs up disjoint `φ`-orbits; choosing one orbit from
   each pair orients every component cycle consistently.
5. Adding `g` to a conservative `±2`-flow `h` oriented along the Hamiltonian cycle `C` yields a
   conservative integer flow `f = h + g` with `f e₀ = 0` and `0 < |f d| < 4` for every `d ≠ e₀`.
-/

namespace OMA.P_opg_3_edge_coloring_conjecture_R2_H1

open OMA.S_opg_3_edge_coloring_conjecture
open OMA.R_opg_3_edge_coloring_conjecture_R2

/-- Incidence finset of a vertex `v` in an edge subset `S`. -/
def inc {V E : Type} [DecidableEq V] (src tgt : E → V) (S : Finset E) (v : V) : Finset E :=
  S.filter fun e => src e = v ∨ tgt e = v

lemma inc_card_eq_add {V E : Type} [DecidableEq V] (src tgt : E → V)
    (hloopless : ∀ e, src e ≠ tgt e) (S : Finset E) (v : V) :
    (inc src tgt S v).card =
      (S.filter fun e => src e = v).card + (S.filter fun e => tgt e = v).card := by
  classical
  have hdisj : Disjoint (S.filter fun e => src e = v) (S.filter fun e => tgt e = v) := by
    rw [Finset.disjoint_filter]
    intro e _ h1 h2
    exact hloopless e (h1.trans h2.symm)
  have hunion : inc src tgt S v =
      (S.filter fun e => src e = v) ∪ (S.filter fun e => tgt e = v) := by
    ext e
    simp [inc, and_or_left]
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Any finite loopless multigraph `H` where every vertex has degree `0` or `2` admits a
conservative `{-1, +1}`-flow supported on `H`. -/
lemma exists_unit_flow_of_deg_zero_or_two {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (hloopless : ∀ e, src e ≠ tgt e) (H : Finset E)
    (hdeg : ∀ v : V, (inc src tgt H v).card = 0 ∨ (inc src tgt H v).card = 2) :
    ∃ g : E → ℤ, (∀ e ∈ H, |g e| = 1) ∧ (∀ e ∉ H, g e = 0) ∧ IsConservative src tgt g := by
  classical
  let D := { p : E × V // p.1 ∈ H ∧ (src p.1 = p.2 ∨ tgt p.1 = p.2) }
  let otherEnd : E → V → V := fun e v => if src e = v then tgt e else src e
  have hotherEnd_mem : ∀ e v, (src e = v ∨ tgt e = v) →
      (src e = otherEnd e v ∨ tgt e = otherEnd e v) := by
    intro e v hv
    dsimp [otherEnd]
    split_ifs with h
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hotherEnd_ne : ∀ e v, (src e = v ∨ tgt e = v) → otherEnd e v ≠ v := by
    intro e v hv
    dsimp [otherEnd]
    split_ifs with h
    · intro heq; exact hloopless e (h.trans heq.symm)
    · exact fun heq => h heq
  have hotherEnd_invol : ∀ e v, (src e = v ∨ tgt e = v) → otherEnd e (otherEnd e v) = v := by
    intro e v hv
    dsimp [otherEnd]
    split_ifs with h1 h2 h3
    · exact absurd h2 (hloopless e)
    · exact h1
    · exact hv.resolve_left h1
    · exact absurd rfl h3
  let αFun : D → D := fun x => ⟨(x.1.1, otherEnd x.1.1 x.1.2), x.2.1, hotherEnd_mem _ _ x.2.2⟩
  have hα_invol : Function.Involutive αFun := by
    intro x
    ext
    · rfl
    · exact hotherEnd_invol _ _ x.2.2
  let α : Equiv.Perm D :=
    { toFun := αFun, invFun := αFun, left_inv := hα_invol, right_inv := hα_invol }
  have hα_ne : ∀ x : D, α x ≠ x := by
    intro x hx
    have hv : otherEnd x.1.1 x.1.2 = x.1.2 := congrArg (fun y : D => y.1.2) hx
    exact hotherEnd_ne _ _ x.2.2 hv
  have hdeg_two : ∀ x : D, (inc src tgt H x.1.2).card = 2 := by
    intro x
    have hmem : x.1.1 ∈ inc src tgt H x.1.2 := Finset.mem_filter.mpr x.2
    have hpos : (inc src tgt H x.1.2).card ≠ 0 :=
      Finset.card_ne_zero.mpr ⟨x.1.1, hmem⟩
    exact (hdeg x.1.2).resolve_left hpos
  have hex_other : ∀ x : D, ∃ e' : E, (inc src tgt H x.1.2).erase x.1.1 = {e'} := by
    intro x
    have hmem : x.1.1 ∈ inc src tgt H x.1.2 := Finset.mem_filter.mpr x.2
    have hcard : ((inc src tgt H x.1.2).erase x.1.1).card = 1 := by
      have h1 := Finset.card_erase_add_one hmem
      have h2 := hdeg_two x
      omega
    exact Finset.card_eq_one.mp hcard
  let otherEdge : D → E := fun x => Classical.choose (hex_other x)
  have hotherEdge_spec : ∀ x : D, (inc src tgt H x.1.2).erase x.1.1 = {otherEdge x} :=
    fun x => Classical.choose_spec (hex_other x)
  have hotherEdge_mem_erase : ∀ x : D, otherEdge x ∈ (inc src tgt H x.1.2).erase x.1.1 := by
    intro x
    rw [hotherEdge_spec x]
    exact Finset.mem_singleton_self _
  have hotherEdge_ne : ∀ x : D, otherEdge x ≠ x.1.1 :=
    fun x => (Finset.mem_erase.mp (hotherEdge_mem_erase x)).1
  have hotherEdge_inc : ∀ x : D, otherEdge x ∈ inc src tgt H x.1.2 :=
    fun x => (Finset.mem_erase.mp (hotherEdge_mem_erase x)).2
  have hotherEdge_pair : ∀ x : D, inc src tgt H x.1.2 = {x.1.1, otherEdge x} := by
    intro x
    have hmem : x.1.1 ∈ inc src tgt H x.1.2 := Finset.mem_filter.mpr x.2
    rw [← Finset.insert_erase hmem, hotherEdge_spec x]
  let βFun : D → D := fun x =>
    ⟨(otherEdge x, x.1.2), Finset.mem_filter.mp (hotherEdge_inc x)⟩
  have hβ_invol : Function.Involutive βFun := by
    intro x
    ext
    · have hxmem : x.1.1 ∈ (inc src tgt H x.1.2).erase (otherEdge x) := by
        rw [Finset.mem_erase]
        exact ⟨(hotherEdge_ne x).symm, Finset.mem_filter.mpr x.2⟩
      have hspec := hotherEdge_spec (βFun x)
      change (inc src tgt H x.1.2).erase (otherEdge x) = {otherEdge (βFun x)} at hspec
      rw [hspec, Finset.mem_singleton] at hxmem
      exact hxmem.symm
    · rfl
  let β : Equiv.Perm D :=
    { toFun := βFun, invFun := βFun, left_inv := hβ_invol, right_inv := hβ_invol }
  have hβ_ne : ∀ x : D, β x ≠ x := by
    intro x hx
    have he : otherEdge x = x.1.1 := congrArg (fun y : D => y.1.1) hx
    exact hotherEdge_ne x he
  let φ : Equiv.Perm D := β * α
  have hα_sq : α * α = 1 := Equiv.ext hα_invol
  have hβ_sq : β * β = 1 := Equiv.ext hβ_invol
  have hα_inv : α⁻¹ = α := inv_eq_of_mul_eq_one_right hα_sq
  have hβ_inv : β⁻¹ = β := inv_eq_of_mul_eq_one_right hβ_sq
  have hφ_inv : φ⁻¹ = α * β := by
    simp [φ, mul_inv_rev, hα_inv, hβ_inv]
  have hsemi : SemiconjBy α φ φ⁻¹ := by
    unfold SemiconjBy
    rw [hφ_inv]
    simp [φ, mul_assoc]
  have hconj : ∀ n : ℤ, α * (φ ^ n) = (φ ^ (-n)) * α := by
    intro n
    simpa [zpow_neg] using (hsemi.zpow_right n).eq
  have hα_not_orbit : ∀ (x : D) (n : ℤ), α x ≠ (φ ^ n) x := by
    intro x n hEq
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · let y : D := (φ ^ k) x
      have hy : α y = y := by
        have h1 : α ((φ ^ k) x) = (φ ^ (-k)) (α x) := by
          have := congrArg (fun p : Equiv.Perm D => p x) (hconj k)
          simpa [Equiv.Perm.mul_apply] using this
        rw [h1, hEq, ← Equiv.Perm.mul_apply, ← zpow_add]
        have hexp : -k + (k + k) = k := by ring
        rw [hexp]
      exact hα_ne y hy
    · let y : D := α ((φ ^ k) x)
      have h1 : β y = (φ ^ (1 + k)) x := by
        change (β * α) ((φ ^ k) x) = (φ ^ (1 + k)) x
        change φ ((φ ^ k) x) = (φ ^ (1 + k)) x
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
      have h2 : y = (φ ^ (1 + k)) x := by
        have h3 : α ((φ ^ k) x) = (φ ^ (-k)) (α x) := by
          have := congrArg (fun p : Equiv.Perm D => p x) (hconj k)
          simpa [Equiv.Perm.mul_apply] using this
        change α ((φ ^ k) x) = (φ ^ (1 + k)) x
        rw [h3, hEq, ← Equiv.Perm.mul_apply, ← zpow_add]
        have hexp : -k + (2 * k + 1) = 1 + k := by ring
        rw [hexp]
      exact hβ_ne y (h1.trans h2.symm)
  let orb : D → Finset D := fun x => Finset.univ.filter fun y => ∃ n : ℤ, (φ ^ n) x = y
  have horb_mem_self : ∀ x : D, x ∈ orb x := by
    intro x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp⟩
  have horb_nonempty : ∀ x : D, (orb x).Nonempty := fun x => ⟨x, horb_mem_self x⟩
  have horb_φ : ∀ x : D, orb (φ x) = orb x := by
    intro x
    ext y
    simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨n + 1, ?_⟩
      rw [zpow_add_one, Equiv.Perm.mul_apply]
    · rintro ⟨n, rfl⟩
      refine ⟨n - 1, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← zpow_add_one]
      have : n - 1 + 1 = n := by ring
      rw [this]
  have horb_φ_inv : ∀ x : D, orb (φ⁻¹ x) = orb x := by
    intro x
    have h := horb_φ (φ⁻¹ x)
    simpa using h.symm
  have horb_disj : ∀ x : D, Disjoint (orb x) (orb (α x)) := by
    intro x
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases (Finset.mem_filter.mp hy1).2 with ⟨n, rfl⟩
    rcases (Finset.mem_filter.mp hy2).2 with ⟨m, hm⟩
    have hEq : α x = (φ ^ (n - m)) x := by
      have h1 : (φ ^ (-m)) ((φ ^ m) (α x)) = (φ ^ (-m)) ((φ ^ n) x) := congrArg (φ ^ (-m)) hm
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.one_apply] at h1
      rw [h1, ← Equiv.Perm.mul_apply, ← zpow_add]
      have hexp : -m + n = n - m := by ring
      rw [hexp]
    exact hα_not_orbit x (n - m) hEq
  let idx : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let minIdx : D → Fin (Fintype.card D) := fun x =>
    ((orb x).image idx).min' ((horb_nonempty x).image idx)
  have hminIdx_φ : ∀ x : D, minIdx (φ x) = minIdx x := by
    intro x
    simp only [minIdx, horb_φ]
  have hminIdx_αφ : ∀ x : D, minIdx (α (φ x)) = minIdx (α x) := by
    intro x
    have h1 : α (φ x) = φ⁻¹ (α x) := by
      have := congrArg (fun p : Equiv.Perm D => p x) hsemi
      simpa [Equiv.Perm.mul_apply] using this
    rw [h1]
    simp only [minIdx, horb_φ_inv]
  have hminIdx_ne : ∀ x : D, minIdx x ≠ minIdx (α x) := by
    intro x heq
    have h1 : minIdx x ∈ (orb x).image idx := Finset.min'_mem _ _
    have h2 : minIdx (α x) ∈ (orb (α x)).image idx := Finset.min'_mem _ _
    rw [← heq] at h2
    rcases Finset.mem_image.mp h1 with ⟨y1, hy1, hiy1⟩
    rcases Finset.mem_image.mp h2 with ⟨y2, hy2, hiy2⟩
    have hy : y1 = y2 := idx.injective (hiy1.trans hiy2.symm)
    rw [← hy] at hy2
    exact Finset.disjoint_left.mp (horb_disj x) hy1 hy2
  let inA : D → Prop := fun x => minIdx x < minIdx (α x)
  have hinA_α : ∀ x : D, inA (α x) ↔ ¬ inA x := by
    intro x
    have hαα : α (α x) = x := hα_invol x
    simp only [inA, hαα]
    constructor
    · exact fun h1 h2 => lt_asymm h1 h2
    · intro hnot
      exact (lt_or_gt_of_ne (hminIdx_ne x)).resolve_left hnot
  have hinA_φ : ∀ x : D, inA (φ x) ↔ inA x := by
    intro x
    simp only [inA, hminIdx_φ, hminIdx_αφ]
  have hinA_β : ∀ x : D, inA (β x) ↔ ¬ inA x := by
    intro x
    have hαα : α (α x) = x := hα_invol x
    have hβeq : β x = φ (α x) := by
      change β x = β (α (α x))
      rw [hαα]
    rw [hβeq, hinA_φ, hinA_α]
  let g : E → ℤ := fun e =>
    if h : e ∈ H then
      if inA ⟨(e, src e), h, Or.inl rfl⟩ then 1 else -1
    else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro e he
    simp only [g, dif_pos he]
    split_ifs <;> norm_num
  · intro e he
    simp only [g, dif_neg he]
  · intro v
    have hT_eq : ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), g e =
        ∑ e ∈ H.filter (fun e => tgt e = v), g e := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      · intro e he hnot
        have hnotH : e ∉ H := fun hH => hnot (Finset.mem_filter.mpr ⟨hH, (Finset.mem_filter.mp he).2⟩)
        simp [g, hnotH]
    have hS_eq : ∑ e ∈ Finset.univ.filter (fun e => src e = v), g e =
        ∑ e ∈ H.filter (fun e => src e = v), g e := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      · intro e he hnot
        have hnotH : e ∉ H := fun hH => hnot (Finset.mem_filter.mpr ⟨hH, (Finset.mem_filter.mp he).2⟩)
        simp [g, hnotH]
    rw [hT_eq, hS_eq]
    have hdisj : Disjoint (H.filter fun e => tgt e = v) (H.filter fun e => src e = v) := by
      rw [Finset.disjoint_filter]
      intro e _ h1 h2
      exact hloopless e (h2.trans h1.symm)
    have hunion : inc src tgt H v =
        (H.filter fun e => tgt e = v) ∪ (H.filter fun e => src e = v) := by
      ext e
      simp [inc, and_or_left, or_comm]
    let contrib : E → ℤ := fun e => if tgt e = v then g e else -g e
    have hdiff : ∑ e ∈ inc src tgt H v, contrib e =
        (∑ e ∈ H.filter (fun e => tgt e = v), g e) -
          (∑ e ∈ H.filter (fun e => src e = v), g e) := by
      rw [hunion, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun e he => ?_
        have ht : tgt e = v := (Finset.mem_filter.mp he).2
        simp [contrib, ht]
      · refine Finset.sum_congr rfl fun e he => ?_
        have hs : src e = v := (Finset.mem_filter.mp he).2
        have ht : tgt e ≠ v := fun h => hloopless e (hs.trans h.symm)
        simp [contrib, ht]
    suffices hzero : ∑ e ∈ inc src tgt H v, contrib e = 0 by linarith
    have hcontrib_val : ∀ (e : E) (he : e ∈ inc src tgt H v),
        contrib e = if ¬ inA ⟨(e, v), Finset.mem_filter.mp he⟩ then 1 else -1 := by
      intro e he
      have hmem := Finset.mem_filter.mp he
      let x : D := ⟨(e, v), hmem⟩
      by_cases ht : tgt e = v
      · have hs : src e ≠ v := fun h => hloopless e (h.trans ht.symm)
        have hαx : α x = ⟨(e, src e), hmem.1, Or.inl rfl⟩ := by
          ext
          · rfl
          · change otherEnd e v = src e
            simp [otherEnd, hs]
        have hinA_eq : inA ⟨(e, src e), hmem.1, Or.inl rfl⟩ ↔ ¬ inA x := by
          rw [← hαx]
          exact hinA_α x
        simp only [contrib, if_pos ht, g, dif_pos hmem.1, hinA_eq]
        rfl
      · have hs : src e = v := hmem.2.resolve_right ht
        have hx : x = ⟨(e, src e), hmem.1, Or.inl rfl⟩ := by
          ext
          · rfl
          · exact hs.symm
        simp only [contrib, if_neg ht, g, dif_pos hmem.1, ← hx]
        by_cases hA : inA x <;> simp [x, hA]
    rcases hdeg v with h0 | h2
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    · obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < (inc src tgt H v).card)
      let x₁ : D := ⟨(e₁, v), Finset.mem_filter.mp he₁⟩
      have hpair : inc src tgt H v = {e₁, otherEdge x₁} := hotherEdge_pair x₁
      have hne : e₁ ≠ otherEdge x₁ := (hotherEdge_ne x₁).symm
      have he₂ : otherEdge x₁ ∈ inc src tgt H v := hotherEdge_inc x₁
      rw [hpair, Finset.sum_pair hne]
      rw [hcontrib_val e₁ he₁, hcontrib_val (otherEdge x₁) he₂]
      change (if ¬ inA x₁ then (1 : ℤ) else -1) + (if ¬ inA (β x₁) then (1 : ℤ) else -1) = 0
      by_cases hA : inA x₁ <;> simp [hinA_β x₁, hA]

/-- Extract a vertex bijection `v : Fin n ≃ V` and `n` distinct cycle edges `c : Fin n → E`
from a Hamiltonian cycle in `underlying src tgt`. -/
lemma exists_ham_cycle_edges {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (hham : (underlying src tgt).IsHamiltonian) (hfour : 4 ≤ Fintype.card V) :
    ∃ (n : ℕ) (_ : NeZero n) (v : Fin n ≃ V) (c : Fin n → E),
      n = Fintype.card V ∧
      Function.Injective c ∧
      ∀ i : Fin n,
        (src (c i) = v i ∧ tgt (c i) = v (i + 1)) ∨
        (src (c i) = v (i + 1) ∧ tgt (c i) = v i) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨p, hp⟩ := hham.exists_isHamiltonianCycle v₀
  cases p with
  | nil => exact absurd rfl hp.isCycle.ne_nil
  | cons hadj q =>
    have hq : q.IsHamiltonian := by
      intro a
      have htail := hp.isHamiltonian_tail a
      have hsup : (SimpleGraph.Walk.cons hadj q).tail.support = q.support := by
        have hcons := SimpleGraph.Walk.cons_support_tail (p := SimpleGraph.Walk.cons hadj q) (by simp)
        simp only [SimpleGraph.Walk.support_cons, List.cons.injEq, true_and] at hcons
        exact hcons
      rwa [hsup] at htail
    let n : ℕ := q.support.length
    have hn_card : n = Fintype.card V := hq.length_support
    have hn4 : 4 ≤ n := hn_card ▸ hfour
    have : NeZero n := ⟨by omega⟩
    let v : Fin n ≃ V := hq.getVertEquiv
    have hv_apply : ∀ i : Fin n, v i = q.getVert i.val := fun i => rfl
    have hq_len : q.length + 1 = n := by
      simp [n]
    have hadj_cycle : ∀ i : Fin n, (underlying src tgt).Adj (v i) (v (i + 1)) := by
      intro i
      rw [hv_apply, hv_apply]
      by_cases hlt : i.val + 1 < n
      · have hval : (i + 1 : Fin n).val = i.val + 1 := by
          change (i.val + 1 % n) % n = i.val + 1
          rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlt]
        rw [hval]
        exact q.adj_getVert_succ (by omega : i.val < q.length)
      · have heq : i.val + 1 = n := by omega
        have hval : (i + 1 : Fin n).val = 0 := by
          change (i.val + 1 % n) % n = 0
          rw [Nat.mod_eq_of_lt (by omega : 1 < n), heq, Nat.mod_self]
        rw [hval, show i.val = q.length by omega, SimpleGraph.Walk.getVert_length,
          SimpleGraph.Walk.getVert_zero]
        exact hadj
    have hex_edge : ∀ i : Fin n, ∃ e : E,
        (src e = v i ∧ tgt e = v (i + 1)) ∨ (src e = v (i + 1) ∧ tgt e = v i) := by
      intro i
      have h := hadj_cycle i
      simp only [underlying, SimpleGraph.fromRel_adj] at h
      rcases h.2 with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
      · exact ⟨e, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨e, Or.inr ⟨h1, h2⟩⟩
    let c : Fin n → E := fun i => Classical.choose (hex_edge i)
    have hc : ∀ i : Fin n,
        (src (c i) = v i ∧ tgt (c i) = v (i + 1)) ∨
        (src (c i) = v (i + 1) ∧ tgt (c i) = v i) :=
      fun i => Classical.choose_spec (hex_edge i)
    have hc_inj : Function.Injective c := by
      intro i j hij
      have hci := hc i
      have hcj := hc j
      rw [hij] at hci
      have hcase : (i = j ∧ i + 1 = j + 1) ∨ (i = j + 1 ∧ i + 1 = j) := by
        rcases hci with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hcj with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨v.injective (h1.symm.trans h3), v.injective (h2.symm.trans h4)⟩
        · exact Or.inr ⟨v.injective (h1.symm.trans h3), v.injective (h2.symm.trans h4)⟩
        · exact Or.inr ⟨v.injective (h2.symm.trans h4), v.injective (h1.symm.trans h3)⟩
        · exact Or.inl ⟨v.injective (h2.symm.trans h4), v.injective (h1.symm.trans h3)⟩
      rcases hcase with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        have hsum : (j + 1 + 1 : Fin n) = j := by rw [← h1]; exact h2
        have h11 : (1 + 1 : Fin n) = 0 := by
          have := congrArg (fun x : Fin n => x - j) hsum
          simpa [add_assoc] using this
        have hval : (1 + 1 : Fin n).val = 0 := congrArg Fin.val h11
        have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
        have h11val : (1 + 1 : Fin n).val = 2 := by
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : 1 + 1 < n)]
        omega
    exact ⟨n, inferInstance, v, c, hn_card, hc_inj, hc⟩

/-- A conservative `±2`-flow oriented along the Hamiltonian cycle `c`. -/
lemma exists_cycle_two_flow {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) (v : Fin n ≃ V) (c : Fin n → E)
    (hc_inj : Function.Injective c)
    (hc : ∀ i : Fin n,
      (src (c i) = v i ∧ tgt (c i) = v (i + 1)) ∨
      (src (c i) = v (i + 1) ∧ tgt (c i) = v i)) :
    ∃ h : E → ℤ,
      (∀ i : Fin n, |h (c i)| = 2) ∧
      (∀ e ∉ Finset.univ.image c, h e = 0) ∧
      IsConservative src tgt h := by
  classical
  have hne_succ : ∀ i : Fin n, v i ≠ v (i + 1) := by
    intro i heq
    have h1 : i = i + 1 := v.injective heq
    have hzero : (1 : Fin n) = 0 := by
      have := congrArg (fun x : Fin n => x - i) h1.symm
      simpa using this
    have hval : (1 : Fin n).val = 0 := congrArg Fin.val hzero
    have hval1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
    omega
  let step : Fin n → E → ℤ := fun i e =>
    if e = c i then (if src (c i) = v i then 2 else -2) else 0
  let h : E → ℤ := fun e => ∑ i : Fin n, step i e
  refine ⟨h, ?_, ?_, ?_⟩
  · intro i
    have hval : h (c i) = if src (c i) = v i then 2 else -2 := by
      dsimp only [h, step]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hc_inj.ne hji.symm]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hval]
    split_ifs <;> norm_num
  · intro e he
    dsimp only [h, step]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : e ≠ c i := fun hEq => he (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hEq.symm⟩)
    simp [hne]
  · intro u
    obtain ⟨k, rfl⟩ := v.surjective u
    dsimp only [h]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter fun e => src e = v k)]
    have hstep_bal : ∀ i : Fin n,
        (∑ e ∈ Finset.univ.filter (fun e => tgt e = v k), step i e) -
          (∑ e ∈ Finset.univ.filter (fun e => src e = v k), step i e) =
        (if i + 1 = k then (2 : ℤ) else 0) - (if i = k then (2 : ℤ) else 0) := by
      intro i
      have hT : ∑ e ∈ Finset.univ.filter (fun e => tgt e = v k), step i e =
          if tgt (c i) = v k then (if src (c i) = v i then 2 else -2) else 0 := by
        dsimp only [step]
        by_cases ht : tgt (c i) = v k
        · rw [if_pos ht, Finset.sum_eq_single (c i)]
          · simp
          · intro e _ he; simp [he]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (c i), ht⟩) hnot
        · rw [if_neg ht]
          refine Finset.sum_eq_zero fun e he => ?_
          have hne : e ≠ c i := fun hEq => ht (hEq ▸ (Finset.mem_filter.mp he).2)
          simp [hne]
      have hS : ∑ e ∈ Finset.univ.filter (fun e => src e = v k), step i e =
          if src (c i) = v k then (if src (c i) = v i then 2 else -2) else 0 := by
        dsimp only [step]
        by_cases hs : src (c i) = v k
        · rw [if_pos hs, Finset.sum_eq_single (c i)]
          · simp
          · intro e _ he; simp [he]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (c i), hs⟩) hnot
        · rw [if_neg hs]
          refine Finset.sum_eq_zero fun e he => ?_
          have hne : e ≠ c i := fun hEq => hs (hEq ▸ (Finset.mem_filter.mp he).2)
          simp [hne]
      rw [hT, hS]
      rcases hc i with ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩
      · rw [if_pos hsrc, hsrc, htgt]
        simp only [v.injective.eq_iff]
      · have hne : src (c i) ≠ v i := by rw [hsrc]; exact (hne_succ i).symm
        rw [if_neg hne, hsrc, htgt]
        simp only [v.injective.eq_iff]
        split_ifs <;> ring
    have htotal :
        (∑ i : Fin n, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v k), step i e) -
          (∑ i : Fin n, ∑ e ∈ Finset.univ.filter (fun e => src e = v k), step i e) = 0 := by
      rw [← Finset.sum_sub_distrib]
      trans ∑ i : Fin n, ((if i + 1 = k then (2 : ℤ) else 0) - (if i = k then (2 : ℤ) else 0))
      · exact Finset.sum_congr rfl fun i _ => hstep_bal i
      · rw [Finset.sum_sub_distrib]
        have h1 : ∑ i : Fin n, (if i + 1 = k then (2 : ℤ) else 0) = 2 := by
          rw [Finset.sum_eq_single (k - 1)]
          · simp
          · intro i _ hi
            have hne : i + 1 ≠ k := fun h => hi (by rw [← h]; simp)
            simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have h2 : ∑ i : Fin n, (if i = k then (2 : ℤ) else 0) = 2 := by
          simp
        rw [h1, h2, sub_self]
    linarith

lemma fin_sub_one_val {n : ℕ} [NeZero n] (hn : 4 ≤ n) (k : Fin n) :
    (k - 1 : Fin n).val = if k.val = 0 then n - 1 else k.val - 1 := by
  have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  have hsub : (k - 1 : Fin n).val = (n - 1 + k.val) % n := by
    rw [Fin.val_sub, h1val]
  rw [hsub]
  split_ifs with hk0
  · rw [hk0, add_zero, Nat.mod_eq_of_lt (by omega)]
  · have hEq : n - 1 + k.val = (k.val - 1) + n := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end OMA.P_opg_3_edge_coloring_conjecture_R2_H1

open OMA.S_opg_3_edge_coloring_conjecture
open OMA.R_opg_3_edge_coloring_conjecture_R2
open OMA.P_opg_3_edge_coloring_conjecture_R2_H1

theorem OMA.solution : OMA.R_opg_3_edge_coloring_conjecture_R2.H1 := by
  classical
  intro V E _ _ _ src tgt hham hfour heven hloopless hdeg
  obtain ⟨n, hn_nz, v, c, hn_card, hc_inj, hc⟩ :=
    exists_ham_cycle_edges src tgt hham hfour
  have hn4 : 4 ≤ n := hn_card ▸ hfour
  have hneven : Even n := hn_card ▸ heven
  let C : Finset E := Finset.univ.image c
  let M : Finset E := Finset.univ \ C
  -- Incidence of C at v k is exactly {c (k - 1), c k}.
  have hinc_C : ∀ k : Fin n, inc src tgt C (v k) = {c (k - 1), c k} := by
    intro k
    ext e
    simp only [inc, C, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, hinc⟩
      rcases hc i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hinc
        rcases hinc with h | h
        · exact Or.inr (congrArg c (v.injective h))
        · have hi : i + 1 = k := v.injective h
          exact Or.inl (congrArg c (by rw [← hi]; simp))
      · rw [h1, h2] at hinc
        rcases hinc with h | h
        · have hi : i + 1 = k := v.injective h
          exact Or.inl (congrArg c (by rw [← hi]; simp))
        · exact Or.inr (congrArg c (v.injective h))
    · rintro (rfl | rfl)
      · refine ⟨⟨k - 1, rfl⟩, ?_⟩
        rcases hc (k - 1) with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr (by simpa using h2)
        · exact Or.inl (by simpa using h1)
      · refine ⟨⟨k, rfl⟩, ?_⟩
        rcases hc k with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
  have hc_prev_ne : ∀ k : Fin n, c (k - 1) ≠ c k := by
    intro k heq
    have h1 : k - 1 = k := hc_inj heq
    have hzero : (1 : Fin n) = 0 := by
      have := congrArg (fun x : Fin n => k - x) h1
      simpa using this
    have hval : (1 : Fin n).val = 0 := congrArg Fin.val hzero
    have hval1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
    omega
  have hinc_C_card : ∀ u : V, (inc src tgt C u).card = 2 := by
    intro u
    obtain ⟨k, rfl⟩ := v.surjective u
    rw [hinc_C k, Finset.card_pair (hc_prev_ne k)]
  have hinc_univ_card : ∀ u : V, (inc src tgt Finset.univ u).card = 3 := by
    intro u
    rw [inc_card_eq_add src tgt hloopless]
    exact hdeg u
  have hinc_M_card : ∀ u : V, (inc src tgt M u).card = 1 := by
    intro u
    have hdisj : Disjoint (inc src tgt C u) (inc src tgt M u) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 : e ∈ C := (Finset.mem_filter.mp he1).1
      have h2 : e ∈ M := (Finset.mem_filter.mp he2).1
      exact (Finset.mem_sdiff.mp h2).2 h1
    have hunion : inc src tgt Finset.univ u = inc src tgt C u ∪ inc src tgt M u := by
      ext e
      simp only [inc, M, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      tauto
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hinc_univ_card u, hinc_C_card u] at hcard
    omega
  -- Pick a chord e₀ ∈ M.
  obtain ⟨e₀, he₀_inc⟩ := Finset.card_pos.mp
    (by rw [hinc_M_card (v 0)]; omega : 0 < (inc src tgt M (v 0)).card)
  have he₀_M : e₀ ∈ M := (Finset.mem_filter.mp he₀_inc).1
  have he₀_not_C : e₀ ∉ C := (Finset.mem_sdiff.mp he₀_M).2
  let M' : Finset E := M.erase e₀
  let U : V → Prop := fun u => u ≠ src e₀ ∧ u ≠ tgt e₀
  have hinc_M'_card : ∀ u : V, (inc src tgt M' u).card = if U u then 1 else 0 := by
    intro u
    by_cases hU : U u
    · rw [if_pos hU]
      have heq : inc src tgt M' u = inc src tgt M u := by
        ext e
        simp only [inc, M', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, heM⟩, h⟩; exact ⟨heM, h⟩
        · rintro ⟨heM, h⟩
          refine ⟨⟨?_, heM⟩, h⟩
          rintro rfl
          rcases h with h1 | h2
          · exact hU.1 h1.symm
          · exact hU.2 h2.symm
      rw [heq, hinc_M_card u]
    · rw [if_neg hU]
      have hmem : e₀ ∈ inc src tgt M u := by
        rw [inc, Finset.mem_filter]
        refine ⟨he₀_M, ?_⟩
        by_contra hnot
        push Not at hnot
        exact hU ⟨hnot.1.symm, hnot.2.symm⟩
      have heq : inc src tgt M' u = (inc src tgt M u).erase e₀ := by
        ext e
        simp only [inc, M', Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [heq]
      have h1 := Finset.card_erase_add_one hmem
      have h2 := hinc_M_card u
      omega
  -- Prefix counts of vertices outside {src e₀, tgt e₀}.
  let cnt : ℕ → ℕ := fun m => (Finset.univ.filter fun j : Fin n => j.val < m ∧ U (v j)).card
  have hcnt_zero : cnt 0 = 0 := by
    simp [cnt]
  have hcnt_n : cnt n = n - 2 := by
    have hfilt : (Finset.univ.filter fun j : Fin n => j.val < n ∧ U (v j)) =
        (Finset.univ.erase (v.symm (src e₀))).erase (v.symm (tgt e₀)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, U,
        j.isLt]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h2 (by rw [h, Equiv.apply_symm_apply]),
               fun h => h1 (by rw [h, Equiv.apply_symm_apply])⟩
      · rintro ⟨h2, h1⟩
        exact ⟨fun h => h1 (by rw [← h, Equiv.symm_apply_apply]),
               fun h => h2 (by rw [← h, Equiv.symm_apply_apply])⟩
    dsimp only [cnt]
    rw [hfilt]
    have hne_symm : v.symm (tgt e₀) ≠ v.symm (src e₀) :=
      fun h => hloopless e₀ (v.symm.injective h).symm
    have hmem2 : v.symm (tgt e₀) ∈ (Finset.univ : Finset (Fin n)).erase (v.symm (src e₀)) :=
      Finset.mem_erase.mpr ⟨hne_symm, Finset.mem_univ _⟩
    have hc1 := Finset.card_erase_add_one (Finset.mem_univ (v.symm (src e₀)))
    have hc2 := Finset.card_erase_add_one hmem2
    simp only [Finset.card_univ, Fintype.card_fin] at hc1
    omega
  have hcnt_n_even : Even (cnt n) := by
    rw [hcnt_n]
    rcases hneven with ⟨m, hm⟩
    exact ⟨m - 1, by omega⟩
  have hcnt_step : ∀ k : Fin n, cnt (k.val + 1) = cnt k.val + if U (v k) then 1 else 0 := by
    intro k
    dsimp only [cnt]
    by_cases hUk : U (v k)
    · rw [if_pos hUk]
      have hEq : (Finset.univ.filter fun j : Fin n => j.val < k.val + 1 ∧ U (v j)) =
          insert k (Finset.univ.filter fun j : Fin n => j.val < k.val ∧ U (v j)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hlt, hUj⟩
          by_cases hjk : j.val = k.val
          · exact Or.inl (Fin.ext hjk)
          · exact Or.inr ⟨by omega, hUj⟩
        · rintro (rfl | ⟨hlt, hUj⟩)
          · exact ⟨by omega, hUk⟩
          · exact ⟨by omega, hUj⟩
      have hnotmem : k ∉ (Finset.univ.filter fun j : Fin n => j.val < k.val ∧ U (v j)) := by
        simp
      rw [hEq, Finset.card_insert_of_notMem hnotmem]
    · rw [if_neg hUk, add_zero]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hUj⟩
        have hne : j.val ≠ k.val := fun heq => hUk (Fin.ext heq ▸ hUj)
        exact ⟨by omega, hUj⟩
      · rintro ⟨hlt, hUj⟩
        exact ⟨by omega, hUj⟩
  -- Define S ⊆ C and H = M' ∪ S.
  let S_idx : Finset (Fin n) := Finset.univ.filter fun i => Odd (cnt (i.val + 1))
  let S : Finset E := S_idx.image c
  let H : Finset E := M' ∪ S
  have hS_sub_C : S ⊆ C := Finset.image_subset_image (Finset.subset_univ _)
  have hc_mem_S : ∀ i : Fin n, c i ∈ S ↔ Odd (cnt (i.val + 1)) := by
    intro i
    simp only [S, S_idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hij⟩ => hc_inj hij ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  have hc_prev_mem_S : ∀ k : Fin n, c (k - 1) ∈ S ↔ Odd (cnt k.val) := by
    intro k
    rw [hc_mem_S, fin_sub_one_val hn4 k]
    split_ifs with hk0
    · rw [hk0, hcnt_zero, show n - 1 + 1 = n by omega]
      constructor
      · intro hodd
        exfalso
        rcases hodd with ⟨a, ha⟩
        rcases hcnt_n_even with ⟨b, hb⟩
        omega
      · intro hodd
        rcases hodd with ⟨a, ha⟩
        omega
    · rw [show k.val - 1 + 1 = k.val by omega]
  have hinc_S : ∀ k : Fin n, inc src tgt S (v k) = ({c (k - 1), c k} : Finset E).filter (· ∈ S) := by
    intro k
    ext e
    simp only [inc, Finset.mem_filter]
    constructor
    · rintro ⟨heS, hinc⟩
      have heC : e ∈ inc src tgt C (v k) := Finset.mem_filter.mpr ⟨hS_sub_C heS, hinc⟩
      rw [hinc_C k] at heC
      exact ⟨heC, heS⟩
    · rintro ⟨hepair, heS⟩
      rw [← hinc_C k] at hepair
      exact ⟨heS, (Finset.mem_filter.mp hepair).2⟩
  have hdeg_H : ∀ u : V, (inc src tgt H u).card = 0 ∨ (inc src tgt H u).card = 2 := by
    intro u
    obtain ⟨k, rfl⟩ := v.surjective u
    have hdisj_MS : Disjoint M' S := by
      rw [Finset.disjoint_left]
      intro e heM' heS
      have heM : e ∈ M := (Finset.mem_erase.mp heM').2
      exact (Finset.mem_sdiff.mp heM).2 (hS_sub_C heS)
    have hdisj_inc : Disjoint (inc src tgt M' (v k)) (inc src tgt S (v k)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact Finset.disjoint_left.mp hdisj_MS (Finset.mem_filter.mp he1).1 (Finset.mem_filter.mp he2).1
    have hunion_inc : inc src tgt H (v k) = inc src tgt M' (v k) ∪ inc src tgt S (v k) := by
      ext e
      simp only [inc, H, Finset.mem_filter, Finset.mem_union]
      tauto
    rw [hunion_inc, Finset.card_union_of_disjoint hdisj_inc, hinc_M'_card (v k), hinc_S k]
    have hstep := hcnt_step k
    have hprev := hc_prev_mem_S k
    have hcurr := hc_mem_S k
    have hne := hc_prev_ne k
    by_cases hUk : U (v k)
    · rw [if_pos hUk]
      rw [if_pos hUk] at hstep
      have hxor : (c (k - 1) ∈ S) ↔ ¬ (c k ∈ S) := by
        rw [hprev, hcurr, hstep]
        constructor
        · rintro ⟨a, ha⟩ ⟨b, hb⟩; omega
        · intro hnot
          have hev : Even (cnt k.val + 1) := by
            rcases Nat.even_or_odd (cnt k.val + 1) with he | ho
            · exact he
            · exact absurd ho hnot
          rcases hev with ⟨a, ha⟩
          exact ⟨a - 1, by omega⟩
      by_cases h1 : c (k - 1) ∈ S
      · have h2 : c k ∉ S := hxor.mp h1
        have hf : ({c (k - 1), c k} : Finset E).filter (· ∈ S) = {c (k - 1)} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, he⟩
            · rfl
            · exact absurd he h2
          · rintro rfl; exact ⟨Or.inl rfl, h1⟩
        rw [hf, Finset.card_singleton]
        exact Or.inr rfl
      · have h2 : c k ∈ S := by
          by_contra hnot
          exact h1 (hxor.mpr hnot)
        have hf : ({c (k - 1), c k} : Finset E).filter (· ∈ S) = {c k} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, he⟩
            · exact absurd he h1
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, h2⟩
        rw [hf, Finset.card_singleton]
        exact Or.inr rfl
    · rw [if_neg hUk, zero_add]
      rw [if_neg hUk, add_zero] at hstep
      have hiff : (c (k - 1) ∈ S) ↔ (c k ∈ S) := by
        rw [hprev, hcurr, hstep]
      by_cases h1 : c (k - 1) ∈ S
      · have h2 : c k ∈ S := hiff.mp h1
        have hf : ({c (k - 1), c k} : Finset E).filter (· ∈ S) = {c (k - 1), c k} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.1
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, h1⟩
            · exact ⟨Or.inr rfl, h2⟩
        rw [hf, Finset.card_pair hne]
        exact Or.inr rfl
      · have h2 : c k ∉ S := fun h => h1 (hiff.mpr h)
        have hf : ({c (k - 1), c k} : Finset E).filter (· ∈ S) = ∅ := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]
          rintro (rfl | rfl)
          · exact h1
          · exact h2
        rw [hf, Finset.card_empty]
        exact Or.inl rfl
  -- Combine the cycle ±2-flow h and the {-1, +1}-flow g on H.
  obtain ⟨g, hg_in, hg_out, hg_cons⟩ :=
    exists_unit_flow_of_deg_zero_or_two src tgt hloopless H hdeg_H
  obtain ⟨h, hh_in, hh_out, hh_cons⟩ :=
    exists_cycle_two_flow src tgt hn4 v c hc_inj hc
  refine ⟨e₀, fun d => h d + g d, ?_, ?_, ?_⟩
  · have he₀_not_H : e₀ ∉ H := by
      intro heH
      rcases Finset.mem_union.mp heH with heM' | heS
      · exact (Finset.mem_erase.mp heM').1 rfl
      · exact he₀_not_C (hS_sub_C heS)
    dsimp only
    rw [hh_out e₀ he₀_not_C, hg_out e₀ he₀_not_H, add_zero]
  · intro d hd_ne
    by_cases hdC : d ∈ C
    · rcases Finset.mem_image.mp hdC with ⟨i, _, rfl⟩
      have h2 : |h (c i)| = 2 := hh_in i
      by_cases hdH : c i ∈ H
      · have h1 : |g (c i)| = 1 := hg_in (c i) hdH
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).mp h2 with hh | hh <;>
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h1 with hg | hg <;>
          (dsimp only; rw [hh, hg]; norm_num)
      · dsimp only
        rw [hg_out (c i) hdH, add_zero, h2]
        omega
    · have hdM : d ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdC⟩
      have hdM' : d ∈ M' := Finset.mem_erase.mpr ⟨hd_ne, hdM⟩
      have hdH : d ∈ H := Finset.mem_union_left S hdM'
      dsimp only
      rw [hh_out d hdC, zero_add, hg_in d hdH]
      omega
  · intro u
    simp only [Finset.sum_add_distrib]
    rw [hh_cons u, hg_cons u]
