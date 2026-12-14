import OMAReductions.R_oeis_a181199_R1
import Mathlib

/-!
Ping Sun, "Enumeration of standard Young tableaux of shifted strips with
constant width", Electronic Journal of Combinatorics 24(2), P2.41 (2017),
Theorem 5.  This proof counts the three-row strips by their removable cells.
The shift to the five-row normalization is the one in minimumnz's reduction.
Toolbloxindex's four-row formalization and its accounts of earlier work
provide context for the cut and the shifted hook formula.
-/
noncomputable section

namespace Tableau181199
open Classical
open scoped BigOperators

abbrev Cell (n : ℕ) := Fin 3 × Fin n

def rowLen (a b c : ℕ) (i : Fin 3) : ℕ :=
  if i = 0 then a else if i = 1 then b else c

def shape (n a b c : ℕ) : Finset (Cell n) :=
  Finset.univ.filter (fun p => p.2.val < rowLen a b c p.1)

def Edge {n : ℕ} (p q : Cell n) : Prop :=
  (p.1 = q.1 ∧ q.2.val = p.2.val + 1) ∨
    (q.1.val = p.1.val + 1 ∧
      (q.2.val = p.2.val ∨ q.2.val = p.2.val + 1 ∨ p.2.val = q.2.val + 1))

def Corner (a b : ℕ) : Prop := 0 < a ∧ (b = 0 ∨ b+1 < a)

def Inc {n : ℕ} (M : Fin 3 × Fin n ≃ Fin (3*n)) : Prop :=
  ∀ i i' : Fin 3, ∀ j j' : Fin n,
    ((i = i' ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j) < M (i', j')) ∧
    (((i' : ℕ) = (i : ℕ) + 1 ∧ j = j') → M (i, j) < M (i', j')) ∧
    (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j) < M (i', j')) ∧
    (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j') < M (i', j))

def A (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun M : Fin 3 × Fin n ≃ Fin (3*n) =>
          ∀ i i' : Fin 3, ∀ j j' : Fin n,
      ((i = i' ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j) < M (i', j')) ∧
      (((i' : ℕ) = (i : ℕ) + 1 ∧ j = j') → M (i, j) < M (i', j')) ∧
      (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j) < M (i', j')) ∧
      (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j') < M (i', j)))).card

def B (n k : ℕ) : ℚ :=
  ((2*n+k-1).factorial : ℚ) /
    ((n.factorial : ℚ) * ((n-1).factorial : ℚ) * (k.factorial : ℚ))

def s (n k : ℕ) : ℚ :=
  ((n:ℚ)-k) * ((n:ℚ)-1-k) / ((2*(n:ℚ)-1) * ((n:ℚ)+k) * ((n:ℚ)-1+k))

def Orders {α : Type} (G : α → α → Prop) (S : Finset α) :=
  {f : (↥S ≃ Fin S.card) // ∀ a b : ↥S, G a.val b.val → f a < f b}

private noncomputable instance ordersFintype {α : Type} (G : α → α → Prop)
    (S : Finset α) : Fintype (Orders G S) := by
  classical
  unfold Orders
  infer_instance

private noncomputable def orderRankEquiv {α : Type} (S : Finset α)
    (f : ↥S → Fin S.card) (hinj : Function.Injective f) : ↥S ≃ Fin S.card := by
  classical
  exact Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp⟩)

theorem ord_empty {α : Type} [DecidableEq α] (G : α → α → Prop) :
    Nat.card (Orders G ∅) = 1 := by
  classical
  let noVertex (x : ↥(∅ : Finset α)) : False := Finset.notMem_empty x.val x.property
  let f : ↥(∅ : Finset α) → Fin (∅ : Finset α).card := fun x => (noVertex x).elim
  let sole : Orders G ∅ := ⟨orderRankEquiv ∅ f (fun x _ _ => (noVertex x).elim),
    fun x _ _ => (noVertex x).elim⟩
  let e : Orders G ∅ ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => sole
      left_inv := fun q => by
        apply Subtype.ext
        apply Equiv.ext
        intro x
        exact (noVertex x).elim
      right_inv := fun u => by cases u; rfl }
  simpa using Nat.card_congr e

private def orderLast {α : Type} {S : Finset α} (hne : S.Nonempty) : Fin S.card :=
  ⟨S.card - 1, by have := Finset.card_pos.mpr hne; omega⟩

private def orderTop {α : Type} {G : α → α → Prop} {S : Finset α}
    (hne : S.Nonempty) (q : Orders G S) : ↥S := q.val.symm (orderLast hne)

private theorem orderTop_val {α : Type} {G : α → α → Prop} {S : Finset α}
    (hne : S.Nonempty) (q : Orders G S) :
    (q.val (orderTop hne q)).val = S.card - 1 :=
  congrArg Fin.val (q.val.apply_symm_apply (orderLast hne))

private theorem orderTop_sink {α : Type} {G : α → α → Prop} {S : Finset α}
    (hne : S.Nonempty) (q : Orders G S) :
    ∀ b ∈ S, ¬G (orderTop hne q).val b := by
  intro b hb hedge
  have hlt : (q.val (orderTop hne q)).val < (q.val ⟨b, hb⟩).val :=
    q.property _ _ hedge
  rw [orderTop_val] at hlt
  have := (q.val ⟨b, hb⟩).isLt
  omega

private def orderEmbed {α : Type} [DecidableEq α] {S : Finset α} {a : ↥S}
    (x : ↥(S.erase a.val)) : ↥S := ⟨x.val, (Finset.mem_erase.mp x.property).2⟩

private def orderCutRank {α : Type} [DecidableEq α] {G : α → α → Prop} {S : Finset α}
    (q : Orders G S) (a : ↥S) (ha : (q.val a).val = S.card - 1)
    (x : ↥(S.erase a.val)) : Fin (S.erase a.val).card :=
  ⟨(q.val (orderEmbed (a := a) x)).val, by
    have hne : (q.val (orderEmbed (a := a) x)).val ≠ (q.val a).val := by
      intro he
      exact (Finset.mem_erase.mp x.property).1
        (congrArg Subtype.val (q.val.injective (Fin.ext he)))
    have := (q.val (orderEmbed (a := a) x)).isLt
    rw [Finset.card_erase_of_mem a.property]
    omega⟩

private noncomputable def orderCut {α : Type} [DecidableEq α] {G : α → α → Prop}
    {S : Finset α} (q : Orders G S) (a : ↥S) (ha : (q.val a).val = S.card - 1) :
    Orders G (S.erase a.val) := by
  refine ⟨orderRankEquiv _ (orderCutRank q a ha) ?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    have hv := congrArg Fin.val h
    have hr : q.val (orderEmbed (a := a) x) = q.val (orderEmbed (a := a) y) := Fin.ext hv
    exact congrArg (fun z : ↥S => z.val) (q.val.injective hr)
  · intro x y h
    exact q.property (orderEmbed (a := a) x) (orderEmbed (a := a) y) h

private def orderSmall {α : Type} [DecidableEq α] {S : Finset α} (a x : ↥S)
    (h : x.val ≠ a.val) : ↥(S.erase a.val) := ⟨x.val, Finset.mem_erase.mpr ⟨h, x.property⟩⟩

private theorem orderSmall_lt {α : Type} [DecidableEq α] {G : α → α → Prop}
    {S : Finset α} (a : ↥S) (q : Orders G (S.erase a.val)) (x : ↥(S.erase a.val)) :
    (q.val x).val < S.card - 1 := by
  simpa only [Finset.card_erase_of_mem a.property] using (q.val x).isLt

private noncomputable def orderAddRank {α : Type} [DecidableEq α] {G : α → α → Prop}
    {S : Finset α} (a : ↥S) (q : Orders G (S.erase a.val)) (x : ↥S) : Fin S.card :=
  if h : x.val = a.val then orderLast ⟨a.val, a.property⟩
  else ⟨(q.val (orderSmall a x h)).val, by
    have := orderSmall_lt a q (orderSmall a x h)
    omega⟩

private theorem orderAdd_at {α : Type} [DecidableEq α] {G : α → α → Prop}
    {S : Finset α} (a : ↥S) (q : Orders G (S.erase a.val)) (x : ↥S) (h : x.val = a.val) :
    (orderAddRank a q x).val = S.card - 1 := by simp [orderAddRank, h, orderLast]

private theorem orderAdd_away {α : Type} [DecidableEq α] {G : α → α → Prop}
    {S : Finset α} (a : ↥S) (q : Orders G (S.erase a.val)) (x : ↥S) (h : x.val ≠ a.val) :
    (orderAddRank a q x).val = (q.val (orderSmall a x h)).val := by simp [orderAddRank, h]

private noncomputable def orderAdd {α : Type} [DecidableEq α] {G : α → α → Prop}
    {S : Finset α} (a : ↥S) (q : Orders G (S.erase a.val))
    (hs : ∀ b ∈ S, ¬G a.val b) : Orders G S := by
  refine ⟨orderRankEquiv S (orderAddRank a q) ?_, ?_⟩
  · intro x y he
    have hv := congrArg Fin.val he
    by_cases hx : x.val = a.val
    · by_cases hy : y.val = a.val
      · exact Subtype.ext (hx.trans hy.symm)
      · rw [orderAdd_at a q x hx, orderAdd_away a q y hy] at hv
        have := orderSmall_lt a q (orderSmall a y hy)
        omega
    · by_cases hy : y.val = a.val
      · rw [orderAdd_away a q x hx, orderAdd_at a q y hy] at hv
        have := orderSmall_lt a q (orderSmall a x hx)
        omega
      · rw [orderAdd_away a q x hx, orderAdd_away a q y hy] at hv
        exact Subtype.ext (congrArg (fun z : ↥(S.erase a.val) => z.val) (q.val.injective (Fin.ext hv)))
  · intro x y hxy
    change (orderAddRank a q x).val < (orderAddRank a q y).val
    have hx : x.val ≠ a.val := fun he => hs y.val y.property (he ▸ hxy)
    rw [orderAdd_away a q x hx]
    by_cases hy : y.val = a.val
    · rw [orderAdd_at a q y hy]
      exact orderSmall_lt a q _
    · rw [orderAdd_away a q y hy]
      exact q.property (orderSmall a x hx) (orderSmall a y hy) hxy

private abbrev OrderFiber {α : Type} [DecidableEq α] (G : α → α → Prop)
    (S : Finset α) (a : ↥S) :=
  {_q : Orders G (S.erase a.val) // ∀ b ∈ S, ¬G a.val b}

private theorem orderFiber_heq {α : Type} [DecidableEq α] {G : α → α → Prop}
    {S : Finset α} {a b : ↥S} (hab : a = b)
    (q : OrderFiber G S a) (r : OrderFiber G S b)
    (hr : ∀ (x : ↥(S.erase a.val)) (y : ↥(S.erase b.val)), x.val = y.val →
      (q.val.val x).val = (r.val.val y).val) : HEq q r := by
  subst b
  apply heq_of_eq
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact Fin.ext (hr x x rfl)

private noncomputable def orderPartition {α : Type} [DecidableEq α] (G : α → α → Prop)
    (S : Finset α) (hne : S.Nonempty) : Orders G S ≃ Σ a : ↥S, OrderFiber G S a := by
  let splitAtLast (q : Orders G S) : Σ a : ↥S, OrderFiber G S a :=
    ⟨orderTop hne q, orderCut q _ (orderTop_val hne q), orderTop_sink hne q⟩
  let appendLast (p : Σ a : ↥S, OrderFiber G S a) : Orders G S := orderAdd p.1 p.2.val p.2.property
  refine ⟨splitAtLast, appendLast, ?_, ?_⟩
  · intro q
    let a := orderTop hne q
    let r := orderCut q a (orderTop_val hne q)
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply Fin.ext
    change (orderAddRank a r x).val = (q.val x).val
    by_cases hx : x.val = a.val
    · have he : x = a := Subtype.ext hx
      rw [orderAdd_at a r x hx, he]
      exact (orderTop_val hne q).symm
    · exact orderAdd_away a r x hx
  · rintro ⟨a, r, hs⟩
    let q := orderAdd a r hs
    have ha : orderTop hne q = a := by
      apply q.val.injective
      apply Fin.ext
      rw [orderTop_val]
      exact (orderAdd_at a r a rfl).symm
    apply Sigma.ext ha
    apply orderFiber_heq ha
    intro x y hxy
    let z : ↥S := orderEmbed (a := orderTop hne q) x
    have hz : z.val ≠ a.val := fun he => (Finset.mem_erase.mp y.property).1 (hxy.symm.trans he)
    change (orderAddRank a r z).val = (r.val y).val
    rw [orderAdd_away a r z hz]
    exact congrArg (fun t : ↥(S.erase a.val) => (r.val t).val) (Subtype.ext hxy)

theorem ord_delete {α : Type} [DecidableEq α] (G : α → α → Prop)
    (S : Finset α) (hne : S.Nonempty) :
    Nat.card (Orders G S) = ∑ a ∈ S, if (∀ b ∈ S, ¬G a b)
      then Nat.card (Orders G (S.erase a)) else 0 := by
  classical
  rw [Nat.card_congr (orderPartition G S hne), Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc
    _ = ∑ a : ↥S, if (∀ b ∈ S, ¬G a.val b)
          then Nat.card (Orders G (S.erase a.val)) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases hs : ∀ b ∈ S, ¬G a.val b
      · rw [if_pos hs, Nat.card_eq_fintype_card]
        let e : OrderFiber G S a ≃ Orders G (S.erase a.val) :=
          { toFun := Subtype.val
            invFun := fun q => ⟨q, hs⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.card_congr e
      · rw [if_neg hs]
        let : IsEmpty (OrderFiber G S a) := ⟨fun q => hs q.property⟩
        simp
    _ = _ := by
      let f (a : α) := if (∀ b ∈ S, ¬G a b) then Nat.card (Orders G (S.erase a)) else 0
      change (∑ a : ↥S, f a.val) = ∑ a ∈ S, f a
      simpa using (Finset.sum_attach S f)

def ways (n a b c : ℕ) : ℕ := Nat.card (Orders (@Edge n) (shape n a b c))

theorem ways_empty (n : ℕ) : ways n 0 0 0 = 1 := by
  have h : shape n 0 0 0 = ∅ := by
    ext p
    simp [shape, rowLen]
  unfold ways
  rw [h, ord_empty]

private theorem inc_iff_edges {n : ℕ} (M : Cell n ≃ Fin (3*n)) :
    Inc M ↔ ∀ p q : Cell n, Edge p q → M p < M q := by
  constructor
  · intro h ⟨i,j⟩ ⟨i',j'⟩ e
    rcases e with hrow | ⟨hdown, hcol | hright | hleft⟩
    · exact (h i i' j j').1 hrow
    · exact (h i i' j j').2.1 ⟨hdown,(Fin.ext hcol).symm⟩
    · exact (h i i' j j').2.2.1 ⟨hdown,hright⟩
    · exact (h i i' j' j).2.2.2 ⟨hdown,hleft⟩
  · intro h i i' j j'
    refine ⟨fun z => h (i,j) (i',j') (Or.inl z), ?_, ?_, ?_⟩
    · rintro ⟨hdown,rfl⟩
      exact h (i,j) (i',j) (Or.inr ⟨hdown,Or.inl rfl⟩)
    · intro z
      exact h (i,j) (i',j') (Or.inr ⟨z.1,Or.inr (Or.inl z.2)⟩)
    · intro z
      exact h (i,j') (i',j) (Or.inr ⟨z.1,Or.inr (Or.inr z.2)⟩)

private theorem shape_full (n : ℕ) : shape n n n n = Finset.univ := by
  ext p
  simp [shape, rowLen]

private def allCells (n : ℕ) : ↥(shape n n n n) ≃ Cell n :=
  Equiv.subtypeUnivEquiv (fun p => by rw [shape_full]; exact Finset.mem_univ p)

private def allRanks (n : ℕ) : Fin (3*n) ≃ Fin (shape n n n n).card :=
  finCongr (by simp [shape_full, Cell])

private def fullOrders (n : ℕ) :
    {M : Cell n ≃ Fin (3*n) // Inc M} ≃ Orders (@Edge n) (shape n n n n) where
  toFun M := ⟨(allCells n).trans (M.1.trans (allRanks n)), by
    intro a b e
    change (M.1 a.val).val < (M.1 b.val).val
    exact (inc_iff_edges M.1).1 M.2 a.val b.val e⟩
  invFun R := ⟨(allCells n).symm.trans (R.1.trans (allRanks n).symm), by
    apply (inc_iff_edges _).2
    intro a b e
    change (R.1 ((allCells n).symm a)).val < (R.1 ((allCells n).symm b)).val
    exact R.2 ((allCells n).symm a) ((allCells n).symm b) e⟩
  left_inv M := by
    apply Subtype.ext
    ext p
    simp
  right_inv R := by
    apply Subtype.ext
    ext p
    simp

theorem A_to_ways (n : ℕ) : A n = ways n n n n := by
  classical
  calc
    A n = Fintype.card {M : Cell n ≃ Fin (3*n) // Inc M} :=
      by
        first
        | exact (Fintype.card_subtype (@Inc n)).symm
        | rw [Fintype.card_subtype]
          unfold A
          apply congrArg Finset.card
          ext M
          simp [Inc]
    _ = Nat.card {M : Cell n ≃ Fin (3*n) // Inc M} := Nat.card_eq_fintype_card.symm
    _ = ways n n n n := Nat.card_congr (fullOrders n)

private theorem geo_mem {n : ℕ} (a b c : ℕ) (p : Cell n) :
    p ∈ shape n a b c ↔ p.2.val < rowLen a b c p.1 := by
  simp [shape]

private theorem geo_bound {n a b c : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (i : Fin 3) : rowLen a b c i ≤ n := by
  unfold rowLen
  split
  · exact ha
  · split <;> assumption

private theorem geo_nonempty {n a b c : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (hne : 0 < a + b + c) : (shape n a b c).Nonempty := by
  have pick (i : Fin 3) (hi : 0 < rowLen a b c i) : (shape n a b c).Nonempty := by
    have hn := lt_of_lt_of_le hi (geo_bound ha hb hc i)
    exact ⟨(i, ⟨0, hn⟩), (geo_mem a b c _).2 hi⟩
  by_cases h : 0 < a
  · exact pick 0 h
  by_cases h' : 0 < b
  · exact pick 1 h'
  · apply pick 2
    change 0 < c
    omega

private def geoBelow (b c : ℕ) (i : Fin 3) : ℕ :=
  if i = 0 then b else if i = 1 then c else 0

private theorem geo_below_eq (a b c : ℕ) (i k : Fin 3) (hk : k.val = i.val + 1) :
    rowLen a b c k = geoBelow b c i := by
  fin_cases i <;> fin_cases k <;> first | rfl | exact (absurd hk (by decide))

private theorem geo_below_exists (a b c : ℕ) (i : Fin 3) (h : 0 < geoBelow b c i) :
    ∃ k : Fin 3, k.val = i.val + 1 ∧ rowLen a b c k = geoBelow b c i := by
  fin_cases i
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨2, rfl, rfl⟩
  · exact (Nat.lt_irrefl 0 h).elim

-- A sink is the last cell of its row, with no neighboring cell in the next row.
private theorem geo_sink_iff {n a b c : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (i : Fin 3) (j : Fin n) (hp : (i, j) ∈ shape n a b c) :
    (∀ q ∈ shape n a b c, ¬ Edge (i, j) q) ↔
      j.val + 1 = rowLen a b c i ∧ Corner (rowLen a b c i) (geoBelow b c i) := by
  have hj : j.val < rowLen a b c i := (geo_mem a b c _).1 hp
  have hi := geo_bound ha hb hc i
  constructor
  · intro sink
    have last : j.val + 1 = rowLen a b c i := by
      by_contra h
      have hnext : j.val + 1 < rowLen a b c i := by omega
      let t : Fin n := ⟨j.val + 1, lt_of_lt_of_le hnext hi⟩
      exact sink (i, t) ((geo_mem a b c _).2 hnext) (Or.inl ⟨rfl, rfl⟩)
    refine ⟨last, by omega, ?_⟩
    by_contra h
    have hpos : 0 < geoBelow b c i := by omega
    obtain ⟨k, hk, hlen⟩ := geo_below_exists a b c i hpos
    have ht : j.val - 1 < rowLen a b c k := by rw [hlen]; omega
    -- Truncated subtraction also gives the vertical neighbor at column zero.
    let t : Fin n := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    apply sink (k, t) ((geo_mem a b c _).2 ht)
    refine Or.inr ⟨hk, ?_⟩
    change j.val - 1 = j.val ∨ j.val - 1 = j.val + 1 ∨ j.val = j.val - 1 + 1
    omega
  · rintro ⟨last, _, clearBelow⟩ ⟨k, t⟩ ht e
    have hlt : t.val < rowLen a b c k := (geo_mem a b c _).1 ht
    rcases e with ⟨same, right⟩ | ⟨below, near⟩
    · change i = k at same
      subst k
      change t.val = j.val + 1 at right
      omega
    · change k.val = i.val + 1 at below
      rw [geo_below_eq a b c i k below] at hlt
      change t.val = j.val ∨ t.val = j.val + 1 ∨ j.val = t.val + 1 at near
      rcases clearBelow with h | h <;> rcases near with h' | h' | h' <;> omega

private theorem geo_erase {n : ℕ} (a b c a' b' c' : ℕ) (i : Fin 3) (j : Fin n)
    (last : j.val + 1 = rowLen a b c i)
    (lengths : ∀ k, rowLen a' b' c' k =
      if k = i then rowLen a b c k - 1 else rowLen a b c k) :
    (shape n a b c).erase (i, j) = shape n a' b' c' := by
  ext p
  rcases p with ⟨k, t⟩
  simp only [Finset.mem_erase, geo_mem]
  change ((k, t) ≠ (i, j) ∧ t.val < rowLen a b c k) ↔ t.val < rowLen a' b' c' k
  rw [lengths k]
  by_cases hk : k = i
  · subst k
    rw [if_pos rfl]
    constructor
    · rintro ⟨hne, ht⟩
      have hval : t.val ≠ j.val := by
        intro h
        exact hne (congrArg (fun x : Fin n => (i, x)) (Fin.ext h))
      omega
    · intro ht
      refine ⟨?_, by omega⟩
      intro he
      have hval : t.val = j.val := congrArg (fun x : Cell n => x.2.val) he
      omega
  · rw [if_neg hk]
    have hne : (k, t) ≠ (i, j) := fun he => hk (congrArg Prod.fst he)
    simp [hne]

private noncomputable def geoTip {n : ℕ} (i : Fin 3) (l : ℕ) (C : Prop)
    (v : ℕ) (p : Cell n) : ℕ :=
  if p.1 = i ∧ p.2.val + 1 = l ∧ C then v else 0

private theorem geo_sum_tip {n a b c : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (i : Fin 3) (l : ℕ) (hl : rowLen a b c i = l) (C : Prop) (v : ℕ)
    (pos : C → 0 < l) :
    (∑ p ∈ shape n a b c, geoTip i l C v p) = if C then v else 0 := by
  classical
  by_cases h : C
  · have hlpos := pos h
    have hln : l ≤ n := by rw [← hl]; exact geo_bound ha hb hc i
    let p : Cell n := (i, ⟨l - 1, by omega⟩)
    have hp : p ∈ shape n a b c := by
      apply (geo_mem a b c _).2
      change l - 1 < rowLen a b c i
      omega
    have hi : p.1 = i := rfl
    have he : p.2.val + 1 = l := by change l - 1 + 1 = l; omega
    rw [Finset.sum_eq_single_of_mem p hp]
    · simp [geoTip, hi, he, h]
    · intro q _ hne
      unfold geoTip
      apply if_neg
      rintro ⟨hqi, hql, _⟩
      apply hne
      exact Prod.ext hqi (Fin.ext (by change q.2.val = l - 1; omega))
  · simp [geoTip, h]

private theorem ways_step (n a b c : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (hne : 0 < a + b + c) :
    ways n a b c =
      (if Corner a b then ways n (a - 1) b c else 0) +
      (if Corner b c then ways n a (b - 1) c else 0) +
      (if 0 < c then ways n a b (c - 1) else 0) := by
  classical
  let u := geoTip (n := n) 0 a (Corner a b) (ways n (a - 1) b c)
  let v := geoTip (n := n) 1 b (Corner b c) (ways n a (b - 1) c)
  let w := geoTip (n := n) 2 c (0 < c) (ways n a b (c - 1))
  have e0 (j : Fin n) (h : j.val + 1 = a) :
      (shape n a b c).erase (0, j) = shape n (a - 1) b c :=
    geo_erase a b c (a - 1) b c 0 j h (by intro k; fin_cases k <;> rfl)
  have e1 (j : Fin n) (h : j.val + 1 = b) :
      (shape n a b c).erase (1, j) = shape n a (b - 1) c :=
    geo_erase a b c a (b - 1) c 1 j h (by intro k; fin_cases k <;> rfl)
  have e2 (j : Fin n) (h : j.val + 1 = c) :
      (shape n a b c).erase (2, j) = shape n a b (c - 1) :=
    geo_erase a b c a b (c - 1) 2 j h (by intro k; fin_cases k <;> rfl)
  have splitRows :
      (∑ p ∈ shape n a b c, if (∀ q ∈ shape n a b c, ¬ Edge p q)
        then Nat.card (Orders (@Edge n) ((shape n a b c).erase p)) else 0) =
      ∑ p ∈ shape n a b c, (u p + v p + w p) := by
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ hmem
    simp only [geo_sink_iff ha hb hc i j hmem]
    fin_cases i
    · change (if j.val + 1 = a ∧ Corner a b then _ else 0) = _
      by_cases h : j.val + 1 = a ∧ Corner a b
      · rw [if_pos h]
        change Nat.card (Orders (@Edge n) ((shape n a b c).erase (0, j))) = _
        rw [e0 j h.1]
        simp +decide [u, v, w, geoTip, ways, h]
      · rw [if_neg h]
        simp +decide [u, v, w, geoTip, h]
    · change (if j.val + 1 = b ∧ Corner b c then _ else 0) = _
      by_cases h : j.val + 1 = b ∧ Corner b c
      · rw [if_pos h]
        change Nat.card (Orders (@Edge n) ((shape n a b c).erase (1, j))) = _
        rw [e1 j h.1]
        simp +decide [u, v, w, geoTip, ways, h]
      · rw [if_neg h]
        simp +decide [u, v, w, geoTip, h]
    · change (if j.val + 1 = c ∧ Corner c 0 then _ else 0) = _
      have hbot : Corner c 0 ↔ 0 < c := by simp [Corner]
      simp only [hbot]
      by_cases h : j.val + 1 = c ∧ 0 < c
      · rw [if_pos h]
        change Nat.card (Orders (@Edge n) ((shape n a b c).erase (2, j))) = _
        rw [e2 j h.1]
        simp +decide [u, v, w, geoTip, ways, h]
      · rw [if_neg h]
        simp +decide [u, v, w, geoTip, h]
  have hu : (∑ p ∈ shape n a b c, u p) =
      (if Corner a b then ways n (a - 1) b c else 0) :=
    geo_sum_tip ha hb hc 0 a rfl _ _ (fun h => h.1)
  have hv : (∑ p ∈ shape n a b c, v p) =
      (if Corner b c then ways n a (b - 1) c else 0) :=
    geo_sum_tip ha hb hc 1 b rfl _ _ (fun h => h.1)
  have hw : (∑ p ∈ shape n a b c, w p) =
      (if 0 < c then ways n a b (c - 1) else 0) := by
    have htip := geo_sum_tip ha hb hc 2 c rfl (0 < c) (ways n a b (c - 1)) id
    by_cases h : 0 < c <;> simpa [w, h] using htip
  change Nat.card (Orders (@Edge n) (shape n a b c)) = _
  rw [ord_delete (@Edge n) (shape n a b c) (geo_nonempty ha hb hc hne)]
  refine Eq.trans ?_ (splitRows.trans ?_)
  · apply Finset.sum_congr rfl
    intro p _
    exact congrArg (fun d : Decidable (∀ q ∈ shape n a b c, ¬ Edge p q) =>
      @ite ℕ _ d (Nat.card (Orders (@Edge n) ((shape n a b c).erase p))) 0)
      (Subsingleton.elim _ _)
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hu, hv, hw]

theorem rect_cut (n : ℕ) (hn : 2 ≤ n) :
    A n = ∑ k ∈ Finset.range (n - 1), ways n n (n - 1) k := by
  classical
  have noTop : ¬ Corner n n := by unfold Corner; omega
  have cutSum (c : ℕ) (hc : c < n - 1) :
      ways n n n c = ∑ k ∈ Finset.range (c + 1), ways n n (n - 1) k := by
    induction c with
    | zero =>
        have middle : Corner n 0 := ⟨by omega, Or.inl rfl⟩
        rw [ways_step n n n 0 le_rfl le_rfl (by omega) (by omega)]
        simp [noTop, middle]
    | succ c ih =>
        have middle : Corner n (c + 1) := ⟨by omega, Or.inr (by omega)⟩
        rw [ways_step n n n (c + 1) le_rfl le_rfl (by omega) (by omega),
          Finset.sum_range_succ]
        simp only [if_neg noTop, if_pos middle, if_pos (Nat.succ_pos c),
          zero_add, show c + 1 - 1 = c by omega]
        rw [ih (by omega)]
        exact Nat.add_comm _ _
  have dropBottom (c : ℕ) (positive : 0 < c) (bound : c ≤ n) (full : n - 1 ≤ c) :
      ways n n n c = ways n n n (c - 1) := by
    have noMiddle : ¬ Corner n c := by unfold Corner; omega
    rw [ways_step n n n c le_rfl le_rfl bound (by omega)]
    simp [noTop, noMiddle, positive]
  calc
    A n = ways n n n n := A_to_ways n
    _ = ways n n n (n - 1) := dropBottom n (by omega) le_rfl (by omega)
    _ = ways n n n (n - 2) := by
      simpa only [show n - 1 - 1 = n - 2 by omega] using
        dropBottom (n - 1) (by omega) (by omega) le_rfl
    _ = ∑ k ∈ Finset.range (n - 1), ways n n (n - 1) k := by
      simpa only [show n - 2 + 1 = n - 1 by omega] using cutSum (n - 2) (by omega)

theorem count_one : A 1 = 1 := by
  classical
  have bottom := ways_step 1 1 1 1 le_rfl le_rfl le_rfl (by decide)
  have middle := ways_step 1 1 1 0 le_rfl le_rfl (by decide) (by decide)
  have top := ways_step 1 1 0 0 le_rfl (by decide) (by decide) (by decide)
  norm_num [Corner] at bottom middle top
  rw [A_to_ways, bottom, middle, top, ways_empty]

theorem count_two : A 2 = 1 := by
  classical
  have middle := ways_step 2 2 1 0 le_rfl (by decide) (by decide) (by decide)
  have top₂ := ways_step 2 2 0 0 le_rfl (by decide) (by decide) (by decide)
  have top₁ := ways_step 2 1 0 0 (by decide) (by decide) (by decide) (by decide)
  norm_num [Corner] at middle top₂ top₁
  calc
    A 2 = ways 2 2 1 0 := by simpa using rect_cut 2 le_rfl
    _ = 1 := by rw [middle, top₂, top₁, ways_empty]

-- The shifted hook product is Schur's formula.  We verify the product directly
-- against the last-cell recurrence for the at-most-three-row shapes here.
private def tableauMult (a b c : ℕ) : ℚ :=
  ((a+b+c).factorial : ℚ) / ((a.factorial : ℚ) * (b.factorial : ℚ) * (c.factorial : ℚ))

private def twoSkew (a b : ℚ) : ℚ := (a-b)/(a+b)

private def threeSkew (a b c : ℚ) : ℚ :=
  ((a-b)*(a-c)*(b-c))/((a+b)*(a+c)*(b+c))

private def tableauSkew (a b c : ℕ) : ℚ :=
  if b = 0 then 1 else if c = 0 then twoSkew a b else threeSkew a b c

private def tableauHook (a b c : ℕ) : ℚ := tableauMult a b c * tableauSkew a b c

private lemma skew_on_two {a : ℕ} (ha : 0 < a) (b : ℕ) :
    tableauSkew a b 0 = twoSkew a b := by
  by_cases hb : b = 0
  · subst b
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    simp [tableauSkew, twoSkew, ha']
  · simp [tableauSkew, hb]

private lemma skew_on_three {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℕ) :
    tableauSkew a b c = threeSkew a b c := by
  by_cases hc : c = 0
  · subst c
    rw [skew_on_two ha]
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hab : (a : ℚ) + b ≠ 0 := by positivity
    simp only [threeSkew, twoSkew, Nat.cast_zero, sub_zero, add_zero]
    field_simp [ha', hb', hab]
  · simp [tableauSkew, hb.ne', hc]

private lemma twoSkew_branch (a b : ℚ) (hab : b < a) (hb : 1 ≤ b) :
    (a+b) * twoSkew a b = a * twoSkew (a-1) b + b * twoSkew a (b-1) := by
  unfold twoSkew
  rw [show a-1+b = a+b-1 by ring, show a+(b-1) = a+b-1 by ring]
  have hn : a+b ≠ 0 := by linarith
  have hm : a+b-1 ≠ 0 := by linarith
  field_simp [hn, hm]
  ring

set_option maxHeartbeats 1600000 in
private lemma threeSkew_branch (a b c : ℚ) (hab : b < a) (hbc : c < b) (hc : 1 ≤ c) :
    (a+b+c)*threeSkew a b c =
      a*threeSkew (a-1) b c + b*threeSkew a (b-1) c + c*threeSkew a b (c-1) := by
  unfold threeSkew
  rw [show a-1+b = a+b-1 by ring, show a-1+c = a+c-1 by ring,
      show a+(b-1) = a+b-1 by ring, show b-1+c = b+c-1 by ring,
      show a+(c-1) = a+c-1 by ring, show b+(c-1) = b+c-1 by ring]
  have h₁ : a+b ≠ 0 := by linarith
  have h₂ : a+c ≠ 0 := by linarith
  have h₃ : b+c ≠ 0 := by linarith
  have h₄ : a+b-1 ≠ 0 := by linarith
  have h₅ : a+c-1 ≠ 0 := by linarith
  have h₆ : b+c-1 ≠ 0 := by linarith
  field_simp [h₁, h₂, h₃, h₄, h₅, h₆]
  ring

private lemma tableauSkew_branch (a b c : ℕ)
    (hab : 0 < b → b < a) (hbc : 0 < c → c < b) :
    ((a:ℚ)+b+c)*tableauSkew a b c =
      (a:ℚ)*tableauSkew (a-1) b c + (b:ℚ)*tableauSkew a (b-1) c +
        (c:ℚ)*tableauSkew a b (c-1) := by
  by_cases hb : b = 0
  · have hc : c = 0 := by by_contra! h; have := hbc (show 0 < c by omega); omega
    subst b; subst c
    simp [tableauSkew]
  have bp : 0 < b := Nat.pos_of_ne_zero hb
  have ab := hab bp
  have ap : 0 < a := by omega
  have am : 0 < a-1 := by omega
  have ca : ((a-1 : ℕ):ℚ) = (a:ℚ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
  have cb : ((b-1 : ℕ):ℚ) = (b:ℚ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  by_cases hc : c = 0
  · subst c
    simp only [Nat.cast_zero, add_zero, zero_mul]
    rw [skew_on_two ap b, skew_on_two am b, skew_on_two ap (b-1), ca, cb]
    exact twoSkew_branch _ _ (by exact_mod_cast ab) (by exact_mod_cast (show 1 ≤ b by omega))
  have cp : 0 < c := Nat.pos_of_ne_zero hc
  have bc := hbc cp
  have bm : 0 < b-1 := by omega
  have cc : ((c-1 : ℕ):ℚ) = (c:ℚ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
  rw [skew_on_three ap bp c, skew_on_three am bp c, skew_on_three ap bm c,
      skew_on_three ap bp (c-1), ca, cb, cc]
  exact threeSkew_branch _ _ _ (by exact_mod_cast ab) (by exact_mod_cast bc) (by exact_mod_cast (show 1 ≤ c by omega))

private lemma mult_decrement_top (a b c : ℕ) (ha : 0 < a) :
    ((a:ℚ)+b+c)*tableauMult (a-1) b c = (a:ℚ)*tableauMult a b c := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  unfold tableauMult
  rw [show u.succ+b+c = (u+b+c)+1 by omega, Nat.factorial_succ (u+b+c), Nat.factorial_succ u]
  simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_succ, Nat.cast_add]
  have hu : (u.factorial : ℚ) ≠ 0 := by positivity
  have hb : (b.factorial : ℚ) ≠ 0 := by positivity
  have hc : (c.factorial : ℚ) ≠ 0 := by positivity
  have hp : (u:ℚ)+1 ≠ 0 := by positivity
  field_simp [hu, hb, hc, hp]
  ring

private lemma mult_decrement_mid (a b c : ℕ) (hb : 0 < b) :
    ((a:ℚ)+b+c)*tableauMult a (b-1) c = (b:ℚ)*tableauMult a b c := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  unfold tableauMult
  rw [show a+u.succ+c = (a+u+c)+1 by omega, Nat.factorial_succ (a+u+c), Nat.factorial_succ u]
  simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_succ, Nat.cast_add]
  have hu : (u.factorial : ℚ) ≠ 0 := by positivity
  have ha : (a.factorial : ℚ) ≠ 0 := by positivity
  have hc : (c.factorial : ℚ) ≠ 0 := by positivity
  have hp : (u:ℚ)+1 ≠ 0 := by positivity
  field_simp [hu, ha, hc, hp]
  ring

private lemma mult_decrement_bot (a b c : ℕ) (hc : 0 < c) :
    ((a:ℚ)+b+c)*tableauMult a b (c-1) = (c:ℚ)*tableauMult a b c := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  unfold tableauMult
  rw [show a+b+u.succ = (a+b+u)+1 by omega, Nat.factorial_succ (a+b+u), Nat.factorial_succ u]
  simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_succ, Nat.cast_add]
  have hu : (u.factorial : ℚ) ≠ 0 := by positivity
  have ha : (a.factorial : ℚ) ≠ 0 := by positivity
  have hb : (b.factorial : ℚ) ≠ 0 := by positivity
  have hp : (u:ℚ)+1 ≠ 0 := by positivity
  field_simp [hu, ha, hb, hp]
  ring

private lemma missing_top (a b c : ℕ) (hab : 0 < b → b < a) (hn : ¬ Corner a b) :
    (a:ℚ)*tableauSkew (a-1) b c = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  have ap := Nat.pos_of_ne_zero ha
  have bp : 0 < b := by
    by_contra! hz
    exact hn ⟨ap, Or.inl (by omega)⟩
  have ab := hab bp
  have eq : a-1 = b := by
    by_contra! h
    exact hn ⟨ap, Or.inr (by omega)⟩
  rw [eq, skew_on_three bp bp c]
  simp [threeSkew]

private lemma missing_mid (a b c : ℕ) (hab : 0 < b → b < a) (hbc : 0 < c → c < b)
    (hn : ¬ Corner b c) : (b:ℚ)*tableauSkew a (b-1) c = 0 := by
  by_cases hb : b = 0
  · simp [hb]
  have bp := Nat.pos_of_ne_zero hb
  have ab := hab bp
  have ap : 0 < a := by omega
  have cp : 0 < c := by
    by_contra! hz
    exact hn ⟨bp, Or.inl (by omega)⟩
  have bc := hbc cp
  have eq : b-1 = c := by
    by_contra! h
    exact hn ⟨bp, Or.inr (by omega)⟩
  rw [eq, skew_on_three ap cp c]
  simp [threeSkew]

open Classical in
private lemma tableauHook_step (a b c : ℕ) (hne : 0 < a+b+c)
    (hab : 0 < b → b < a) (hbc : 0 < c → c < b) :
    tableauHook a b c =
      (if Corner a b then tableauHook (a-1) b c else 0) +
      (if Corner b c then tableauHook a (b-1) c else 0) +
      (if 0 < c then tableauHook a b (c-1) else 0) := by
  let t : ℚ := (a:ℚ)+b+c
  have ht : t ≠ 0 := by
    dsimp [t]
    exact_mod_cast hne.ne'
  have top : t*(if Corner a b then tableauHook (a-1) b c else 0) =
      tableauMult a b c * ((a:ℚ)*tableauSkew (a-1) b c) := by
    by_cases h : Corner a b
    · rw [if_pos h]
      change ((a:ℚ)+b+c)*(tableauMult (a-1) b c * _) = _
      rw [← mul_assoc, mult_decrement_top a b c h.1]
      ring
    · simp [h, missing_top a b c hab h]
  have mid : t*(if Corner b c then tableauHook a (b-1) c else 0) =
      tableauMult a b c * ((b:ℚ)*tableauSkew a (b-1) c) := by
    by_cases h : Corner b c
    · rw [if_pos h]
      change ((a:ℚ)+b+c)*(tableauMult a (b-1) c * _) = _
      rw [← mul_assoc, mult_decrement_mid a b c h.1]
      ring
    · simp [h, missing_mid a b c hab hbc h]
  have bot : t*(if 0 < c then tableauHook a b (c-1) else 0) =
      tableauMult a b c * ((c:ℚ)*tableauSkew a b (c-1)) := by
    by_cases h : 0 < c
    · rw [if_pos h]
      change ((a:ℚ)+b+c)*(tableauMult a b (c-1) * _) = _
      rw [← mul_assoc, mult_decrement_bot a b c h]
      ring
    · have hc : c = 0 := by omega
      simp [hc]
  apply mul_left_cancel₀ ht
  calc
    t*tableauHook a b c = tableauMult a b c * (t*tableauSkew a b c) := by
      unfold tableauHook
      ring
    _ = _ := by
      rw [show t*tableauSkew a b c = _ from tableauSkew_branch a b c hab hbc]
      simp only [mul_add]
      rw [top, mid, bot]

private lemma ways_hook_at (n t : ℕ) : ∀ a b c : ℕ, a+b+c = t →
    a ≤ n → b ≤ n → c ≤ n → (0 < b → b < a) → (0 < c → c < b) →
    (ways n a b c : ℚ) = tableauHook a b c := by
  classical
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro a b c hsum ha hb hc hab hbc
    by_cases hz : a+b+c = 0
    · have ea : a = 0 := by omega
      have eb : b = 0 := by omega
      have ec : c = 0 := by omega
      subst a; subst b; subst c
      rw [ways_empty]
      norm_num [tableauHook, tableauSkew, tableauMult]
    have hne : 0 < a+b+c := by omega
    have top :
        ((if Corner a b then ways n (a-1) b c else 0 : ℕ) : ℚ) =
        (if Corner a b then tableauHook (a-1) b c else 0) := by
      by_cases h : Corner a b
      · simp only [if_pos h]
        have ap := h.1
        exact ih (a-1+b+c) (by omega) (a-1) b c rfl (by omega) hb hc
          (by intro bp; rcases h.2 with z | gap <;> omega) hbc
      · simp [h]
    have mid :
        ((if Corner b c then ways n a (b-1) c else 0 : ℕ) : ℚ) =
        (if Corner b c then tableauHook a (b-1) c else 0) := by
      by_cases h : Corner b c
      · simp only [if_pos h]
        have bp := h.1
        have ab := hab bp
        exact ih (a+(b-1)+c) (by omega) a (b-1) c rfl ha (by omega) hc
          (by omega) (by intro cp; rcases h.2 with z | gap <;> omega)
      · simp [h]
    have bot :
        ((if 0 < c then ways n a b (c-1) else 0 : ℕ) : ℚ) =
        (if 0 < c then tableauHook a b (c-1) else 0) := by
      by_cases h : 0 < c
      · simp only [if_pos h]
        have bc := hbc h
        exact ih (a+b+(c-1)) (by omega) a b (c-1) rfl ha hb (by omega)
          hab (by omega)
      · simp [h]
    rw [ways_step n a b c ha hb hc hne, tableauHook_step a b c hne hab hbc]
    simp only [Nat.cast_add, top, mid, bot]

private lemma cut_term (n k : ℕ) (hn : 2 ≤ n) (hk : k < n-1) :
    (ways n n (n-1) k : ℚ) = B n k * s n k := by
  rw [ways_hook_at n (n+(n-1)+k) n (n-1) k rfl le_rfl (by omega) (by omega)
    (by omega) (by omega)]
  unfold tableauHook
  rw [skew_on_three (by omega : 0 < n) (by omega : 0 < n-1) k]
  have mb : tableauMult n (n-1) k = B n k := by
    unfold tableauMult B
    rw [show n+(n-1)+k = 2*n+k-1 by omega]
  rw [mb]
  apply congrArg (fun q : ℚ => B n k * q)
  rw [show ((n-1 : ℕ) : ℚ) = (n:ℚ)-1 by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]]
  unfold threeSkew s
  rw [show (n:ℚ)-((n:ℚ)-1) = 1 by ring, show (n:ℚ)+((n:ℚ)-1) = 2*(n:ℚ)-1 by ring]
  simp only [one_mul]

theorem sum_formula (n : ℕ) (hn : 2 ≤ n) :
    (A n : ℚ) = ∑ k ∈ Finset.range (n-1), B n k * s n k := by
  rw [rect_cut n hn, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k hk => cut_term n k hn (Finset.mem_range.mp hk)

private lemma telesc_fact_pred (m : ℕ) (hm : 1 ≤ m) :
    m.factorial = m * (m - 1).factorial := by
  calc
    m.factorial = (m - 1 + 1).factorial := congrArg Nat.factorial (by omega)
    _ = _ := by rw [Nat.factorial_succ, show m - 1 + 1 = m by omega]

private lemma telesc_fact_ne (m : ℕ) : (m.factorial : ℚ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero m

private lemma telesc_B_k (n k : ℕ) (hn : 1 ≤ n) :
    B n (k + 1) = B n k * ((2 * (n : ℚ) + k) / ((k : ℚ) + 1)) := by
  have hnum : (2 * n + (k + 1) - 1).factorial =
      (2 * n + k) * (2 * n + k - 1).factorial := by
    rw [show 2 * n + (k + 1) - 1 = 2 * n + k by omega]
    exact telesc_fact_pred _ (by omega)
  unfold B
  rw [hnum, Nat.factorial_succ k]
  push_cast
  have hk : (0 : ℚ) ≤ k := by positivity
  field_simp [telesc_fact_ne, show (k : ℚ) + 1 ≠ 0 by linarith]

private lemma telesc_B_n (n k : ℕ) (hn : 1 ≤ n) :
    B (n + 1) k = B n k *
      ((2 * (n : ℚ) + k) * (2 * (n : ℚ) + k + 1) / ((n : ℚ) * ((n : ℚ) + 1))) := by
  have hnum : (2 * (n + 1) + k - 1).factorial =
      (2 * n + k + 1) * (2 * n + k) * (2 * n + k - 1).factorial := by
    rw [show 2 * (n + 1) + k - 1 = 2 * n + k + 1 by omega,
      Nat.factorial_succ, telesc_fact_pred (2 * n + k) (by omega), Nat.mul_assoc]
  unfold B
  rw [hnum, show n + 1 - 1 = n by omega, Nat.factorial_succ n, telesc_fact_pred n hn]
  push_cast
  have hx : (1 : ℚ) ≤ n := by exact_mod_cast hn
  field_simp [telesc_fact_ne, show (n : ℚ) ≠ 0 by linarith,
    show (n : ℚ) + 1 ≠ 0 by linarith]

private lemma telesc_B_diag (n : ℕ) (hn : 1 ≤ n) :
    B n n = ((3 * n).factorial : ℚ) / (3 * (n.factorial : ℚ) ^ 3) := by
  have hnum : (3 * n).factorial = (3 * n) * (2 * n + n - 1).factorial := by
    rw [telesc_fact_pred (3 * n) (by omega), show 3 * n = 2 * n + n by omega]
  unfold B
  rw [hnum, telesc_fact_pred n hn]
  push_cast
  have hx : (1 : ℚ) ≤ n := by exact_mod_cast hn
  field_simp [telesc_fact_ne, show (n : ℚ) ≠ 0 by linarith]

/-- Rational multiplier for the consecutive summand difference. -/
private def telesc_t (x y : ℚ) : ℚ :=
  y * ((y - 1) * (y - 2) / (2 * x * (x + 1)^2 * (2 * x + 1)) +
    (3 - 3 * x) / (2 * x * (2 * x - 1) * (x + 1)) +
    2 / (x + y - 1) - 2 / (x + y))

private lemma telesc_t_diag (x : ℚ) (hx : 2 ≤ x) :
    telesc_t x x = 3 * (7 * x + 1) / (2 * (x + 1)^2 * (4 * x^2 - 1)) := by
  have hm : 0 < 2 * x - 1 := by linarith
  have hsq : 4 * x^2 - 1 = (2 * x - 1) * (2 * x + 1) := by ring
  unfold telesc_t
  rw [hsq]
  field_simp (disch := first | positivity | linarith)
  ring

set_option maxHeartbeats 2400000 in
private lemma telesc_step (n k : ℕ) (hn : 2 ≤ n) :
    B n k * s n k + B (n + 1) k * s (n + 1) k =
      B n (k + 1) * telesc_t n ((k : ℚ) + 1) - B n k * telesc_t n k := by
  have hn1 : 1 ≤ n := by omega
  have hx : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hy : (0 : ℚ) ≤ k := by positivity
  have hm : 0 < 2 * (n : ℚ) - 1 := by linarith
  calc
    _ = B n k * (s n k +
          ((2 * (n : ℚ) + k) * (2 * (n : ℚ) + k + 1) / ((n : ℚ) * ((n : ℚ) + 1))) *
            s (n + 1) k) := by rw [telesc_B_n n k hn1]; ring
    _ = B n k * (((2 * (n : ℚ) + k) / ((k : ℚ) + 1)) * telesc_t n ((k : ℚ) + 1) -
          telesc_t n k) := by
      congr 1
      simp only [s, telesc_t, Nat.cast_add, Nat.cast_one]
      field_simp (disch := first | positivity | linarith)
      ring
    _ = _ := by rw [telesc_B_k n k hn1]; ring

private lemma telesc_sum_diff (f : ℕ → ℚ) (m : ℕ) :
    (∑ k ∈ Finset.range m, (f (k + 1) - f k)) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma telesc_sum_padded (n : ℕ) (hn : 2 ≤ n) :
    (A n : ℚ) = ∑ k ∈ Finset.range n, B n k * s n k := by
  have hk : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hzero : s n (n - 1) = 0 := by simp [s, hk]
  have hpad : (∑ k ∈ Finset.range (n - 1 + 1), B n k * s n k) =
      ∑ k ∈ Finset.range (n - 1), B n k * s n k := by
    rw [Finset.sum_range_succ, hzero, mul_zero, add_zero]
  rw [show n - 1 + 1 = n by omega] at hpad
  exact (sum_formula n hn).trans hpad.symm

private theorem sun (n : ℕ) (hn : 1 ≤ n) :
    2 * ((n : ℚ) + 1)^2 * (4 * (n : ℚ)^2 - 1) * (n.factorial : ℚ)^3 *
        ((A (n + 1) : ℚ) + (A n : ℚ)) =
      (7 * (n : ℚ) + 1) * ((3 * n).factorial : ℚ) := by
  by_cases he : n = 1
  · subst n
    rw [show (1 : ℕ) + 1 = 2 by decide, count_one, count_two]
    norm_num [Nat.factorial]
  have hn2 : 2 ≤ n := by omega
  have hnext : (A (n + 1) : ℚ) = ∑ k ∈ Finset.range n, B (n + 1) k * s (n + 1) k := by
    simpa using sum_formula (n + 1) (by omega)
  let f (k : ℕ) := B n k * telesc_t n k
  have htotal : (A (n + 1) : ℚ) + (A n : ℚ) = B n n * telesc_t n n := by
    calc
      _ = ∑ k ∈ Finset.range n, (B n k * s n k + B (n + 1) k * s (n + 1) k) := by
        rw [Finset.sum_add_distrib, ← hnext, ← telesc_sum_padded n hn2, add_comm]
      _ = ∑ k ∈ Finset.range n, (f (k + 1) - f k) := by
        apply Finset.sum_congr rfl
        intro k _
        simpa only [f, Nat.cast_add, Nat.cast_one] using telesc_step n k hn2
      _ = f n - f 0 := telesc_sum_diff f n
      _ = _ := by simp [f, telesc_t]
  have hx : (2 : ℚ) ≤ n := by exact_mod_cast hn2
  rw [htotal, telesc_B_diag n hn, telesc_t_diag n hx]
  have hp : 0 < 4 * (n : ℚ)^2 - 1 := by nlinarith [sq_nonneg ((n : ℚ) - 1)]
  generalize 4 * (n : ℚ)^2 - 1 = d at hp ⊢
  field_simp [telesc_fact_ne, ne_of_gt hp, show (n : ℚ) + 1 ≠ 0 by linarith]

set_option maxHeartbeats 2000000 in
theorem finish : OMA.R_oeis_a181199_R1.H1 := by
  classical
  intro n hn
  let x : ℚ := n
  let F : ℚ := n.factorial
  let G : ℚ := (3 * n).factorial
  let C : ℚ := (5 * n).factorial
  let P : ℚ := (5*x+1)*(5*x+2)*(5*x+3)*(5*x+4)
  have hF : F ≠ 0 := by dsimp only [F]; positivity
  have hG : G ≠ 0 := by dsimp only [G]; positivity
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hn1 : x + 1 ≠ 0 := by positivity
  have h31 : 3*x + 1 ≠ 0 := by positivity
  have h32 : 3*x + 2 ≠ 0 := by positivity
  have fstep : ((n+1).factorial : ℚ) = (x+1)*F := by
    simp only [Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add, Nat.cast_one, x, F]
  have gstep : ((3*(n+1)).factorial : ℚ) =
      (3*(x+1))*(3*x+2)*(3*x+1)*G := by
    rw [show 3*(n+1) = 3*n+3 by omega]
    simp only [Nat.factorial_succ (3*n+2), Nat.factorial_succ (3*n+1),
      Nat.factorial_succ (3*n), Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one, x, G]
    ring
  have cstep : ((5*(n+1)).factorial : ℚ) = (5*(x+1))*P*C := by
    rw [show 5*(n+1) = 5*n+5 by omega]
    simp only [Nat.factorial_succ (5*n+4), Nat.factorial_succ (5*n+3),
      Nat.factorial_succ (5*n+2), Nat.factorial_succ (5*n+1), Nat.factorial_succ (5*n),
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, P, x, C]
    ring
  have hs : 2*(x+1)^2*(4*x^2-1)*F^3*((A (n+1) : ℚ)+(A n : ℚ)) =
      (7*x+1)*G := sun n hn
  change
    (6*(x+1)^4*(2*x-1)*(2*x+1)*(3*x+1)*(3*x+2))*
        (((5*(n+1)).factorial : ℚ) /
          (((3*(n+1)).factorial : ℚ)*((n+1).factorial : ℚ)^2)*(A (n+1) : ℚ)) -
      (5*(5*x+1)*(5*x+2)*(5*x+3)*(5*x+4)*(7*x+1))*(C/F^5) +
      (10*(x+1)^2*(2*x-1)*(2*x+1)*(5*x+1)*(5*x+2)*(5*x+3)*(5*x+4))*
        (C/(G*F^2)*(A n : ℚ)) = 0
  calc
    _ = (5*P*C/(F^5*G)) *
        (2*(x+1)^2*(4*x^2-1)*F^3*((A (n+1) : ℚ)+(A n : ℚ)) -
          (7*x+1)*G) := by
      rw [fstep, gstep, cstep]
      dsimp only [P]
      field_simp [hF, hG, hn1, h31, h32]
      ring
    _ = 0 := by rw [sub_eq_zero.mpr hs, mul_zero]

end Tableau181199

theorem OMA.solution : OMA.R_oeis_a181199_R1.H1 := Tableau181199.finish

end
