import OMAStatements.S_opg_switching_reconstruction_conjecture

/-!
# Degree constraints on a two-vertex switching obstruction

A matching pair of cards puts the two graphs, up to relabeling, at switching
distance at most two. The deck fixes the degree multiset. Equality of the
degree sums then forces a switch at distinct vertices a,b to balance the cut:
the sum of their degrees equals n−2 plus twice their mutual adjacency
indicator. This also exchanges the two endpoint degrees.

Outside a,b, a vertex's degree rises by two if it sees neither endpoint,
falls by two if it sees both, and stays fixed otherwise. If all those
degrees stay fixed, the switching simply transposes a and b. Otherwise,
compare the degree counts below the least moved degree and at that degree.
An increasing vertex at the least moved degree must be paired with a
decreasing vertex two degrees higher. Thus both kinds of outside vertex
occur with a degree gap of exactly two.

Every vertex must have a switching partner with such an obstruction.
At minimum- and maximum-degree vertices this confines the sum of the
extreme degrees to n−2, n−1, or n. At a boundary value, an extreme-degree
vertex has a partner of the opposite extreme degree. At the middle value,
no minimum- and maximum-degree pair can be switching partners.

Stanley showed that the deck fixes the degree multiset. The switch-partner
and degree-sum constraints also appear in Cavaleri, Donno and Spessato,
arXiv:2611.13901, Propositions 3.9 and 3.10. The extra restriction here
pairs outside vertices at an exact degree gap of two for each partner.
-/

namespace OMA.R_opg_switching_reconstruction_conjecture_R2

open OMA.S_opg_switching_reconstruction_conjecture
open scoped Classical

private theorem zdeg_eq_sum {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (Nat.card {nbr : V // G.Adj v nbr} : ℤ) = ∑ w : V, if G.Adj v w then (1 : ℤ) else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

private theorem switchAdj {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v a b : V) :
    (switch G v).Adj a b ↔ a ≠ b ∧ (if a = v ∨ b = v then ¬ G.Adj a b else G.Adj a b) := by
  unfold switch
  rw [SimpleGraph.fromRel_adj]
  by_cases h : a = v ∨ b = v
  · have hr : b = v ∨ a = v := h.symm
    simp [h, hr, G.adj_comm]
  · have hr : ¬ (b = v ∨ a = v) := fun hh => h hh.symm
    simp [h, hr, G.adj_comm]

private theorem zdegIso {V : Type} [Fintype V] {G H : SimpleGraph V}
    (e : G ≃g H) (v : V) : (Nat.card {nbr : V // G.Adj v nbr} : ℤ) = (Nat.card {nbr : V // H.Adj (e v) nbr} : ℤ) := by
  classical
  rw [zdeg_eq_sum, zdeg_eq_sum]
  rw [← e.toEquiv.sum_comp (fun w => if H.Adj (e v) w then (1 : ℤ) else 0)]
  apply Finset.sum_congr rfl
  intro w _
  simp [e.map_rel_iff]

private theorem zdegSwitchAt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (Nat.card {nbr : V // (switch G v).Adj v nbr} : ℤ) = (Fintype.card V : ℤ) - 1 - (Nat.card {nbr : V // G.Adj v nbr} : ℤ) := by
  classical
  have h (w : V) : (if (switch G v).Adj v w then (1 : ℤ) else 0) +
      (if G.Adj v w then 1 else 0) + (if w = v then 1 else 0) = 1 := by
    by_cases he : w = v
    · subst w
      simp
    · by_cases hh : G.Adj v w <;> simp [switchAdj, he, Ne.symm he, hh]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun w _ => h w)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hs
  have hu : (∑ w : V, if w = v then (1 : ℤ) else 0) = 1 := by simp
  rw [hu] at hs
  rw [zdeg_eq_sum, zdeg_eq_sum]
  omega

private theorem zdegSwitchOther {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v a : V) (ha : a ≠ v) :
    (Nat.card {nbr : V // (switch G v).Adj a nbr} : ℤ) - (Nat.card {nbr : V // G.Adj a nbr} : ℤ) = 1 - 2 * (if G.Adj a v then 1 else 0) := by
  classical
  rw [zdeg_eq_sum, zdeg_eq_sum]
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ w : V, if w = v then 1 - 2 * (if G.Adj a v then (1 : ℤ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : w = v
      · subst w
        by_cases h : G.Adj a v <;> simp [switchAdj, ha, h]
      · by_cases h : G.Adj a w
        · simp [switchAdj, ha, hw, h, G.ne_of_adj h]
        · simp [switchAdj, ha, hw, h]
    _ = _ := by simp

private theorem zdegTotalSwitch {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (∑ a : V, (Nat.card {nbr : V // (switch G v).Adj a nbr} : ℤ)) =
      (∑ a : V, (Nat.card {nbr : V // G.Adj a nbr} : ℤ)) + 2 * ((Fintype.card V : ℤ) - 1 - 2 * (Nat.card {nbr : V // G.Adj v nbr} : ℤ)) := by
  classical
  have h (a : V) : (Nat.card {nbr : V // (switch G v).Adj a nbr} : ℤ) - (Nat.card {nbr : V // G.Adj a nbr} : ℤ) =
      (1 - 2 * (if G.Adj v a then (1 : ℤ) else 0)) +
      (if a = v then (Fintype.card V : ℤ) - 2 - 2 * (Nat.card {nbr : V // G.Adj v nbr} : ℤ) else 0) := by
    by_cases h : a = v
    · subst a
      rw [zdegSwitchAt]
      simpa using (show (Fintype.card V : ℤ) - 1 - (Nat.card {nbr : V // G.Adj v nbr} : ℤ) - (Nat.card {nbr : V // G.Adj v nbr} : ℤ) =
        1 + ((Fintype.card V : ℤ) - 2 - 2 * (Nat.card {nbr : V // G.Adj v nbr} : ℤ)) by ring)
    · rw [zdegSwitchOther G v a h]
      simp [h, G.adj_comm]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun a _ => h a)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  rw [show (∑ a : V, if a = v then (Fintype.card V : ℤ) - 2 - 2 * (Nat.card {nbr : V // G.Adj v nbr} : ℤ) else 0) =
    (Fintype.card V : ℤ) - 2 - 2 * (Nat.card {nbr : V // G.Adj v nbr} : ℤ) by simp] at hs
  rw [← zdeg_eq_sum G v] at hs
  omega

private theorem degreeMatches {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hcard : 5 ≤ Fintype.card V) (σ : V ≃ V)
    (h : ∀ v, Nonempty (switch G v ≃g switch H (σ v))) :
    ∀ a, (Nat.card {nbr : V // G.Adj a nbr} : ℤ) = (Nat.card {nbr : V // H.Adj (σ a) nbr} : ℤ) := by
  classical
  let g := ∑ a : V, (Nat.card {nbr : V // G.Adj a nbr} : ℤ)
  let j := ∑ a : V, (Nat.card {nbr : V // H.Adj a nbr} : ℤ)
  let n : ℤ := Fintype.card V
  have card (v : V) : g + 2 * (n - 1 - 2 * (Nat.card {nbr : V // G.Adj v nbr} : ℤ)) =
      j + 2 * (n - 1 - 2 * (Nat.card {nbr : V // H.Adj (σ v) nbr} : ℤ)) := by
    let e := (h v).some
    have he : (∑ a : V, (Nat.card {nbr : V // (switch G v).Adj a nbr} : ℤ)) = ∑ a : V, (Nat.card {nbr : V // (switch H (σ v)).Adj a nbr} : ℤ) := by
      simp_rw [zdegIso e]
      exact e.toEquiv.sum_comp (fun w : V => (Nat.card {nbr : V // (switch H (σ v)).Adj w nbr} : ℤ))
    rwa [zdegTotalSwitch, zdegTotalSwitch] at he
  have hs (u : ℤ) (f : V → ℤ) : (∑ a : V, (u + 2 * (n - 1 - 2 * f a))) =
      n * u + 2 * (n * (n - 1) - 2 * ∑ a : V, f a) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [n]; ring
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun a _ => card a)
  rw [hs, hs, σ.sum_comp ((fun v : V => (Nat.card {w : V // H.Adj v w} : ℤ)))] at hsum
  change n * g + 2 * (n * (n - 1) - 2 * g) =
    n * j + 2 * (n * (n - 1) - 2 * j) at hsum
  have product : (n - 4) * (g - j) = 0 := by linarith
  have hn : n - 4 ≠ 0 := by dsimp [n]; omega
  have hh : g = j := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left hn)
  intro a
  have ha := card a
  omega



private theorem switchInvolution {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : V) : switch (switch G a) a = G := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst y; simp
  by_cases h : x = a ∨ y = a <;> simp [switchAdj, hxy, h]

private theorem switchMap {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    Nonempty (switch G v ≃g switch H (e v)) := by
  classical
  refine ⟨⟨e.toEquiv, ?_⟩⟩
  intro x y
  change (switch H (e v)).Adj (e x) (e y) ↔ (switch G v).Adj x y
  rw [switchAdj, switchAdj]
  simp only [e.injective.ne_iff, e.injective.eq_iff, e.map_rel_iff]

private theorem doubleSwitchDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b x : V) (ha : x ≠ a) (hb : x ≠ b)
    (hab : a ≠ b) :
    (Nat.card {nbr : V // (switch (switch G a) b).Adj x nbr} : ℤ) - (Nat.card {nbr : V // G.Adj x nbr} : ℤ) =
      2 - 2 * ((if G.Adj x a then 1 else 0) + (if G.Adj x b then 1 else 0)) := by
  classical
  have h₁ := zdegSwitchOther G a x ha
  have h₂ := zdegSwitchOther (switch G a) b x hb
  have hAdj : (switch G a).Adj x b ↔ G.Adj x b := by
    simp [switchAdj, ha, hb, hab.symm]
  simp_rw [hAdj] at h₂
  omega

private theorem doubleSwitchSwap {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (hab : a ≠ b)
    (h : ∀ x, x ≠ a → x ≠ b → (G.Adj x a ↔ ¬ G.Adj x b)) :
    Nonempty (G ≃g switch (switch G a) b) := by
  classical
  refine ⟨⟨Equiv.swap a b, ?_⟩⟩
  intro x y
  change (switch (switch G a) b).Adj (Equiv.swap a b x) (Equiv.swap a b y) ↔ G.Adj x y
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · subst y; simp
    by_cases hz : y = b
    · subst y
      simp [switchAdj, hab, hab.symm, G.adj_comm]
    have hyAdj := h y hy hz
    simpa [switchAdj, hab, hab.symm, hy, (Ne.symm hy), hz, (Ne.symm hz), G.adj_comm,
      Equiv.swap_apply_of_ne_of_ne] using hyAdj.symm
  by_cases hx' : x = b
  · subst x
    by_cases hy : y = b
    · subst y; simp
    by_cases hz : y = a
    · subst y
      simp [switchAdj, hab, hab.symm, G.adj_comm]
    have hyAdj := not_congr (h y hz hy)
    simpa [switchAdj, hab, hab.symm, hy, (Ne.symm hy), hz, (Ne.symm hz), G.adj_comm,
      Equiv.swap_apply_of_ne_of_ne] using hyAdj
  by_cases hy : y = a
  · subst y
    have hxAdj := h x hx hx'
    simpa [switchAdj, hab, hab.symm, hx, (Ne.symm hx), hx', (Ne.symm hx'),
      Equiv.swap_apply_of_ne_of_ne] using hxAdj.symm
  by_cases hy' : y = b
  · subst y
    have hxAdj := not_congr (h x hx hx')
    simpa [switchAdj, hab, hab.symm, hx, (Ne.symm hx), hx', (Ne.symm hx'),
      Equiv.swap_apply_of_ne_of_ne] using hxAdj
  by_cases hh : x = y
  · subst y; simp
  simp [switchAdj, hx, hx', hy, hy', hh, Equiv.swap_apply_of_ne_of_ne]

private theorem pairedShift {V : Type} [Fintype V] [DecidableEq V]
    (d e : V → ℤ) (a b : V) (hab : a ≠ b) (ρ : V ≃ V)
    (heq : ∀ x, e x = d (ρ x)) (ha : e a = d b) (hb : e b = d a)
    (hstep : ∀ x, x ≠ a → x ≠ b → e x = d x ∨ e x = d x + 2 ∨ e x = d x - 2)
    (hmove : ∃ x, x ≠ a ∧ x ≠ b ∧ e x ≠ d x) :
    ∃ x y, (x ≠ a ∧ x ≠ b) ∧ (y ≠ a ∧ y ≠ b) ∧
      e x = d x + 2 ∧ e y = d y - 2 ∧ d y = d x + 2 := by
  classical
  let S := ((Finset.univ : Finset V).erase a).erase b
  have hs (x : V) : x ∈ S ↔ x ≠ a ∧ x ≠ b := by
    simp [S, and_comm]
  let M := S.filter (fun x => e x ≠ d x)
  have hm : M.Nonempty := by
    obtain ⟨x, hx, hy, hz⟩ := hmove
    exact ⟨x, Finset.mem_filter.mpr ⟨(hs x).mpr ⟨hx,hy⟩, hz⟩⟩
  obtain ⟨x, hx, xmin⟩ := Finset.exists_min_image M d hm
  have hxs : x ∈ S := (Finset.mem_filter.mp hx).1
  have hxm : e x ≠ d x := (Finset.mem_filter.mp hx).2
  let diff (t : ℤ) (u : V) : ℤ := (if e u ≤ t then 1 else 0) - (if d u ≤ t then 1 else 0)
  have total (t : ℤ) : (∑ u ∈ S, diff t u) = 0 := by
    have eqAll : (∑ u : V, diff t u) = 0 := by
      unfold diff
      rw [Finset.sum_sub_distrib]
      simp_rw [heq]
      rw [ρ.sum_comp (fun u => if d u ≤ t then (1 : ℤ) else 0), sub_self]
    have eqB := Finset.sum_erase_add ((Finset.univ : Finset V).erase a) (diff t)
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
    have eqA := Finset.sum_erase_add (Finset.univ : Finset V) (diff t) (Finset.mem_univ a)
    have ends : diff t a + diff t b = 0 := by
      unfold diff
      rw [ha, hb]
      ring
    change (∑ u ∈ S, diff t u) + diff t b = _ at eqB
    omega
  have lower (u : V) (hu : u ∈ S) (hne : e u ≠ d u) : d x ≤ d u :=
    xmin u (Finset.mem_filter.mpr ⟨hu, hne⟩)
  have nonneg (u : V) (hu : u ∈ S) : 0 ≤ diff (d x - 1) u := by
    by_cases he : e u = d u
    · simp [diff, he]
    · have hl := lower u hu he
      have hn : ¬d u ≤ d x - 1 := by omega
      by_cases hf : e u ≤ d x - 1 <;> simp [diff, hn, hf]
  have lzero := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp (total (d x - 1))
  have bounded (u : V) (hu : u ∈ S) (hne : e u ≠ d u) : d x ≤ e u := by
    have hl := lower u hu hne
    have hn : ¬d u ≤ d x - 1 := by omega
    have hzero := lzero u hu
    by_contra! bad
    have hf : e u ≤ d x - 1 := by omega
    simp [diff, hn, hf] at hzero
  have sx := (hs x).mp hxs
  have hxup : e x = d x + 2 := by
    have hb := bounded x hxs hxm
    rcases hstep x sx.1 sx.2 with he|he|he <;> omega
  have hxneg : diff (d x) x = -1 := by
    have hbad : ¬e x ≤ d x := by omega
    simp [diff, hbad]
  have hypos : ∃ y ∈ S, 0 < diff (d x) y := by
    by_contra! hz
    have hz' (u : V) (hu : u ∈ S) : 0 ≤ -diff (d x) u := by
      simpa only [neg_nonneg] using hz u hu
    have sz : (∑ u ∈ S, -diff (d x) u) = 0 := by
      rw [Finset.sum_neg_distrib, total]
      simp
    have z := (Finset.sum_eq_zero_iff_of_nonneg hz').mp sz x hxs
    omega
  obtain ⟨y, hy, hypos⟩ := hypos
  have hdn : ¬d y ≤ d x := by
    intro hh
    by_cases hq : e y ≤ d x <;> simp [diff, hh, hq] at hypos
  have hen : e y ≤ d x := by
    by_contra! hh
    simp [diff, hdn, not_le.mpr hh] at hypos
  have hne : e y ≠ d y := by omega
  have hyl := bounded y hy hne
  have sy := (hs y).mp hy
  have hydec : e y = d y - 2 := by
    rcases hstep y sy.1 sy.2 with he|he|he <;> omega
  exact ⟨x,y,sx,sy,hxup,hydec,by omega⟩

private theorem balancedPair {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (hab : a ≠ b)
    (hsum : ∑ x : V, (Nat.card {nbr : V // (switch (switch G a) b).Adj x nbr} : ℤ) = ∑ x : V, (Nat.card {nbr : V // G.Adj x nbr} : ℤ)) :
    (Nat.card {nbr : V // G.Adj a nbr} : ℤ) + (Nat.card {nbr : V // G.Adj b nbr} : ℤ) = (Fintype.card V : ℤ) - 2 +
      2 * (if G.Adj a b then 1 else 0) ∧
    (Nat.card {nbr : V // (switch (switch G a) b).Adj a nbr} : ℤ) = (Nat.card {nbr : V // G.Adj b nbr} : ℤ) ∧
    (Nat.card {nbr : V // (switch (switch G a) b).Adj b nbr} : ℤ) = (Nat.card {nbr : V // G.Adj a nbr} : ℤ) := by
  classical
  have zr := zdegSwitchOther G a b hab.symm
  have zc := zdegSwitchAt G a
  have zr' := zdegSwitchOther (switch G a) b a hab
  have zc' := zdegSwitchAt (switch G a) b
  rw [zdegTotalSwitch, zdegTotalSwitch] at hsum
  have hw : (switch G a).Adj a b ↔ ¬ G.Adj a b := by simp [switchAdj, hab]
  by_cases h : G.Adj a b
  · have hrev : G.Adj b a := (G.adj_comm a b).mp h
    have hf : ¬ (switch G a).Adj a b := fun hAdj => (hw.mp hAdj) h
    rw [if_pos hrev] at zr
    rw [if_neg hf] at zr'
    rw [if_pos h]
    omega
  · have hrev : ¬ G.Adj b a := fun hh => h ((G.adj_comm b a).mp hh)
    rw [if_neg hrev] at zr
    rw [if_pos (hw.mpr h)] at zr'
    rw [if_neg h]
    omega

private theorem twoSwitchObstruction {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hc : 5 ≤ Fintype.card V) (σ : V ≃ V)
    (deck : ∀ v, Nonempty (switch G v ≃g switch H (σ v)))
    (hnon : ¬ Nonempty (G ≃g H)) (a : V) :
    ∃ b x y : V, a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧
      ¬ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj y a ∧ G.Adj y b ∧
      (Nat.card {nbr : V // G.Adj y nbr} : ℤ) = (Nat.card {nbr : V // G.Adj x nbr} : ℤ) + 2 ∧
      (Nat.card {nbr : V // G.Adj a nbr} : ℤ) + (Nat.card {nbr : V // G.Adj b nbr} : ℤ) = (Fintype.card V : ℤ) - 2 +
        2 * (if G.Adj a b then 1 else 0) ∧
      Nonempty (switch (switch G a) b ≃g H) := by
  classical
  let e := (deck a).some
  let b := e.symm (σ a)
  have hEb : e b = σ a := e.apply_symm_apply _
  let f : switch (switch G a) b ≃g H := by
    have hh := switchMap e b
    rw [hEb, switchInvolution H (σ a)] at hh
    exact hh.some
  have hab : a ≠ b := by
    intro eq
    exact hnon ⟨by simpa only [← eq, switchInvolution] using f⟩
  let ρ : V ≃ V := f.toEquiv.trans σ.symm
  have degEq (x : V) : (Nat.card {nbr : V // (switch (switch G a) b).Adj x nbr} : ℤ) = (Nat.card {nbr : V // G.Adj (ρ x) nbr} : ℤ) := by
    rw [zdegIso f, degreeMatches G H hc σ deck (ρ x)]
    simp [ρ]
  have tot : (∑ x : V, (Nat.card {nbr : V // (switch (switch G a) b).Adj x nbr} : ℤ)) = ∑ x : V, (Nat.card {nbr : V // G.Adj x nbr} : ℤ) := by
    simp_rw [degEq]
    exact ρ.sum_comp (fun w : V => (Nat.card {nbr : V // G.Adj w nbr} : ℤ))
  obtain ⟨eqBal, eqA, eqB⟩ := balancedPair G a b hab tot
  have hb (x : V) (ha : x ≠ a) (hb : x ≠ b) :=
    doubleSwitchDegree G a b x ha hb hab
  have steps (x : V) (ha : x ≠ a) (hb' : x ≠ b) :
      (Nat.card {nbr : V // (switch (switch G a) b).Adj x nbr} : ℤ) = (Nat.card {nbr : V // G.Adj x nbr} : ℤ) ∨
      (Nat.card {nbr : V // (switch (switch G a) b).Adj x nbr} : ℤ) = (Nat.card {nbr : V // G.Adj x nbr} : ℤ) + 2 ∨
      (Nat.card {nbr : V // (switch (switch G a) b).Adj x nbr} : ℤ) = (Nat.card {nbr : V // G.Adj x nbr} : ℤ) - 2 := by
    have h₀ := hb x ha hb'
    by_cases h₁ : G.Adj x a <;> by_cases h₂ : G.Adj x b <;> simp only [h₁, h₂, if_true, if_false] at h₀ <;> omega
  have moved : ∃ x, x ≠ a ∧ x ≠ b ∧ (Nat.card {nbr : V // (switch (switch G a) b).Adj x nbr} : ℤ) ≠ (Nat.card {nbr : V // G.Adj x nbr} : ℤ) := by
    by_contra! h
    apply hnon
    refine ⟨(doubleSwitchSwap G a b hab ?_).some.trans f⟩
    intro x hx hxb
    have he := h x hx hxb
    have hr := hb x hx hxb
    rw [he, sub_self] at hr
    by_cases h₁ : G.Adj x a <;> by_cases h₂ : G.Adj x b <;> simp [h₁,h₂] at hr ⊢
  obtain ⟨x, y, hx, hy, hxup, hydown, eqD⟩ :=
    pairedShift ((fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ))) ((fun v : V => (Nat.card {w : V // (switch (switch G a) b).Adj v w} : ℤ))) a b hab ρ degEq eqA eqB steps moved
  have hdx := hb x hx.1 hx.2
  have hdy := hb y hy.1 hy.2
  have xzero : ¬ G.Adj x a ∧ ¬ G.Adj x b := by
    rw [hxup] at hdx
    by_cases h₁ : G.Adj x a <;> by_cases h₂ : G.Adj x b <;> simp [h₁,h₂] at hdx ⊢
  have yone : G.Adj y a ∧ G.Adj y b := by
    rw [hydown] at hdy
    by_cases h₁ : G.Adj y a <;> by_cases h₂ : G.Adj y b <;> simp [h₁,h₂] at hdy ⊢
  exact ⟨b,x,y,hab,hx.1,hx.2,hy.1,hy.2,xzero.1,xzero.2,yone.1,yone.2,eqD,eqBal,⟨f⟩⟩

/-- Boundary values of the possible sum of the extreme degrees. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj], 5 ≤ Fintype.card V →
    (∃ σ : V ≃ V, ∀ v, Nonempty (switch G v ≃g switch H (σ v))) →
    (let degree := fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ);
      ∃ lo hi : V, (∀ v : V, degree lo ≤ degree v ∧ degree v ≤ degree hi) ∧
        (degree lo + degree hi = (Fintype.card V : ℤ) - 2 ∨ degree lo + degree hi = (Fintype.card V : ℤ))) →
    (let degree := fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ);
      ∀ a : V, ∃ b x y : V, a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧
        ¬ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj y a ∧ G.Adj y b ∧
        degree y = degree x + 2 ∧
        degree a + degree b = (Fintype.card V : ℤ) - 2 + 2 * (if G.Adj a b then 1 else 0) ∧
        Nonempty (switch (switch G a) b ≃g H)) →
    Nonempty (G ≃g H)

/-- Middle value of the possible sum of the extreme degrees. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj], 5 ≤ Fintype.card V →
    (∃ σ : V ≃ V, ∀ v, Nonempty (switch G v ≃g switch H (σ v))) →
    (let degree := fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ);
      ∃ lo hi : V, (∀ v : V, degree lo ≤ degree v ∧ degree v ≤ degree hi) ∧
        (degree lo + degree hi = (Fintype.card V : ℤ) - 1)) →
    (let degree := fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ);
      ∀ a : V, ∃ b x y : V, a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧
        ¬ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj y a ∧ G.Adj y b ∧
        degree y = degree x + 2 ∧
        degree a + degree b = (Fintype.card V : ℤ) - 2 + 2 * (if G.Adj a b then 1 else 0) ∧
        Nonempty (switch (switch G a) b ≃g H)) →
    Nonempty (G ≃g H)

theorem main : H1 → H2 → type_of% @OMA.S_opg_switching_reconstruction_conjecture.main := by
  classical
  intro h1 h2 V _ _ G H _ _ h5 hdeck
  by_contra h
  obtain ⟨σ, deck⟩ := hdeck
  let degree := fun v : V => (Nat.card {w : V // G.Adj v w} : ℤ)
  have allM := twoSwitchObstruction G H h5 σ deck h
  have hn : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨lo, _, hlo⟩ := Finset.exists_min_image (Finset.univ : Finset V) degree hn
  obtain ⟨hi, _, hhi⟩ := Finset.exists_max_image (Finset.univ : Finset V) degree hn
  have bounds (v : V) : degree lo ≤ degree v ∧ degree v ≤ degree hi :=
    ⟨hlo v (Finset.mem_univ _), hhi v (Finset.mem_univ _)⟩
  obtain ⟨blo, _, _, _, _, _, _, _, _, _, _, _, _, hcutlo, _⟩ := allM lo
  obtain ⟨bhi, _, _, _, _, _, _, _, _, _, _, _, _, hcuthi, _⟩ := allM hi
  change degree lo + degree blo = _ at hcutlo
  change degree hi + degree bhi = _ at hcuthi
  have lower : (Fintype.card V : ℤ) - 2 ≤ degree lo + degree hi := by
    have hh := (bounds blo).2
    split at hcutlo <;> omega
  have upper : degree lo + degree hi ≤ (Fintype.card V : ℤ) := by
    have hh := (bounds bhi).1
    split at hcuthi <;> omega
  by_cases middle : degree lo + degree hi = (Fintype.card V : ℤ) - 1
  · exact h (h2 V G H h5 ⟨σ, deck⟩ ⟨lo, hi, bounds, middle⟩ allM)
  · have boundary : degree lo + degree hi = (Fintype.card V : ℤ) - 2 ∨
        degree lo + degree hi = (Fintype.card V : ℤ) := by omega
    exact h (h1 V G H h5 ⟨σ, deck⟩ ⟨lo, hi, bounds, boundary⟩ allM)

end OMA.R_opg_switching_reconstruction_conjecture_R2
