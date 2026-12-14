import OMAReductions.R_mo_491521_R4

namespace Mo491521R4H2Proof

namespace BinaryJumps

open OMA.S_mo_491521

def Neighbor {n : ℕ} (a b : Fin n) : Prop := a.val + 1 = b.val ∨ b.val + 1 = a.val

theorem Neighbor.symm {n : ℕ} {a b : Fin n} (adj : Neighbor a b) : Neighbor b a := Or.symm adj

theorem jumps_update_le {n : ℕ} (word : Fin n → Fin 2) {p q : Fin n}
    (adj : Neighbor p q) (zero : word p = 0) (one : word q = 1) :
    jumps (Function.update word p 1) ≤ jumps word := by
  obtain ⟨a, b, hab, crossed⟩ : ∃ a b : Fin n, b.val = a.val + 1 ∧
      ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) := by
    rcases adj with h | h
    · exact ⟨p, q, h.symm, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨q, p, h.symm, Or.inr ⟨rfl, rfl⟩⟩
  let new := Function.update word p 1
  let oldEdges := Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ word i ≠ word j)
  let newEdges := Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ new i ≠ new j)
  change newEdges.card ≤ oldEdges.card
  have pq : p ≠ q := by
    intro eq
    cases adj <;> simp [eq] at *
  have aOld : a ∈ oldEdges := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, b, hab, ?_⟩
    rcases crossed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [zero, one]
  have aNotNew : a ∉ newEdges := by
    intro h
    obtain ⟨c, hc, jump⟩ := (Finset.mem_filter.mp h).2
    have eq : c = b := Fin.ext (hc.trans hab.symm)
    subst c
    apply jump
    rcases crossed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [new, pq.symm, one]
  have incident {x : Fin n} (hx : x ∈ newEdges) (ho : x ∉ oldEdges) :
      x.val = p.val ∨ x.val + 1 = p.val := by
    obtain ⟨c, hc, hne⟩ := (Finset.mem_filter.mp hx).2
    by_cases hxp : x = p
    · exact Or.inl (congrArg Fin.val hxp)
    by_cases hcp : c = p
    · subst c; exact Or.inr hc.symm
    exfalso
    apply ho
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, by simpa [new, hxp, hcp] using hne⟩
  let f (x : Fin n) := if x ∈ oldEdges then x else a
  apply Finset.card_le_card_of_injOn f
  · intro x _
    by_cases hx : x ∈ oldEdges <;> simp [f, hx, aOld]
  · intro x hx y hy he
    have hxa : x.val ≠ a.val := fun h => aNotNew (Fin.ext h ▸ hx)
    have hya : y.val ≠ a.val := fun h => aNotNew (Fin.ext h ▸ hy)
    by_cases xOld : x ∈ oldEdges <;> by_cases yOld : y ∈ oldEdges
    · simpa [f, xOld, yOld] using he
    · simp [f, xOld, yOld] at he
      exact False.elim (hxa (congrArg Fin.val he))
    · simp [f, xOld, yOld] at he
      exact False.elim (hya (congrArg Fin.val he.symm))
    · have hix := incident hx xOld
      have hiy := incident hy yOld
      apply Fin.ext
      rcases crossed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

end BinaryJumps


namespace WalkReflection

def height {n : ℕ} (word : Fin n → Bool) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), if word i then -1 else 1

def LastMinimum {n : ℕ} (word : Fin n → Bool) (j : Fin n) : Prop :=
  (∀ k ≤ n, height word j.val ≤ height word k) ∧
    ∀ k, j.val < k → k ≤ n → height word j.val < height word k

def flip {n : ℕ} (word : Fin n → Bool) (j : Fin n) : Fin n → Bool :=
  Function.update word j true

theorem height_succ {n : ℕ} (word : Fin n → Bool) (j : Fin n) :
    height word (j.val + 1) = height word j.val + (if word j then -1 else 1) := by
  have h : (Finset.univ.filter fun i : Fin n => i.val < j.val + 1) =
      insert j (Finset.univ.filter fun i : Fin n => i.val < j.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold height
  rw [h, Finset.sum_insert (by simp), add_comm]

theorem lastMinimum_exists {n : ℕ} (word : Fin n → Bool)
    (h : ∃ k ≤ n, height word k < height word n) :
    ∃ j : Fin n, LastMinimum word j := by
  let indices := Finset.range (n + 1)
  have hindices : indices.Nonempty := ⟨0, by simp [indices]⟩
  obtain ⟨a, ha, amin⟩ := Finset.exists_min_image indices (height word) hindices
  let minima := indices.filter fun k => height word k = height word a
  have hm : minima.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  let j := minima.max' hm
  obtain ⟨hj, he⟩ := Finset.mem_filter.mp (Finset.max'_mem minima hm)
  change j ∈ indices at hj
  change height word j = height word a at he
  have hjle : j ≤ n := by simpa [indices, Nat.lt_succ_iff] using hj
  have hjmin (k : ℕ) (hk : k ≤ n) : height word j ≤ height word k := by
    rw [he]
    exact amin k (by simpa [indices, Nat.lt_succ_iff] using hk)
  obtain ⟨k, hk, hkn⟩ := h
  have hjlt : j < n := by
    by_contra! hnj
    have eq : j = n := by omega
    have := hjmin k hk
    rw [eq] at this
    omega
  refine ⟨⟨j, hjlt⟩, hjmin, ?_⟩
  intro k hjk hkn'
  rcases lt_or_eq_of_le (hjmin k hkn') with hlt | hkmin
  · exact hlt
  · have hin : k ∈ minima := Finset.mem_filter.mpr
      ⟨by simpa [indices, Nat.lt_succ_iff] using hkn', hkmin.symm.trans he⟩
    have hkj := Finset.le_max' minima k hin
    change k ≤ j at hkj
    exact False.elim (not_le_of_gt hjk hkj)

theorem lastMinimum_zero {n : ℕ} {word : Fin n → Bool} {j : Fin n}
    (h : LastMinimum word j) : word j = false := by
  have hinc := h.2 (j.val + 1) (by omega) (by omega)
  rw [height_succ] at hinc
  cases he : word j <;> simp [he] at *

theorem predecessor_one {n : ℕ} {word : Fin n → Bool} {i j : Fin n}
    (hij : i.val + 1 = j.val) (h : LastMinimum word j) : word i = true := by
  have hmin := h.1 i.val (by omega)
  rw [← hij, height_succ] at hmin
  cases he : word i <;> simp [he] at *

theorem height_flip {n : ℕ} {word : Fin n → Bool} {j : Fin n}
    (zero : word j = false) (k : ℕ) :
    height (flip word j) k = height word k + if j.val < k then -2 else 0 := by
  classical
  have delta (i : Fin n) : (if flip word j i then (-1 : ℤ) else 1) =
      (if word i then -1 else 1) + if i = j then -2 else 0 := by
    by_cases h : i = j
    · subst i
      simp [flip, zero]
    · simp [flip, h]
  unfold height
  rw [Finset.sum_congr rfl (fun i _ => delta i), Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', Finset.mem_filter]

theorem firstMinimum_after_flip {n : ℕ} {word : Fin n → Bool} {j : Fin n}
    (h : LastMinimum word j) :
    height (flip word j) (j.val + 1) = height word j.val - 1 ∧
      (∀ k ≤ n, height (flip word j) (j.val + 1) ≤ height (flip word j) k) ∧
      ∀ k ≤ j.val, height (flip word j) (j.val + 1) < height (flip word j) k := by
  have zero := lastMinimum_zero h
  have atNext : height (flip word j) (j.val + 1) = height word j.val - 1 := by
    rw [height_flip zero, height_succ, if_pos (Nat.lt_succ_self j.val)]
    simp [zero]
    omega
  refine ⟨atNext, ?_, ?_⟩
  · intro k hk
    rw [atNext, height_flip zero]
    by_cases hlt : j.val < k
    · have hgt := h.2 k hlt hk
      rw [if_pos hlt]
      omega
    · have hlo := h.1 k hk
      rw [if_neg hlt]
      omega
  · intro k hk
    have hlo := h.1 k (by omega)
    rw [atNext, height_flip zero, if_neg (by omega)]
    omega

theorem flip_injective {n : ℕ} {word other : Fin n → Bool} {j l : Fin n}
    (hj : LastMinimum word j) (hl : LastMinimum other l)
    (same : flip word j = flip other l) : word = other := by
  obtain ⟨_, jmin, jfirst⟩ := firstMinimum_after_flip hj
  obtain ⟨_, lmin, lfirst⟩ := firstMinimum_after_flip hl
  rw [same] at jmin jfirst
  have hjl : j = l := by
    apply Fin.ext
    rcases lt_trichotomy j.val l.val with lt | eq | gt
    · exact False.elim ((not_lt_of_ge (jmin (l.val + 1) (by omega))) (lfirst _ (by omega)))
    · exact eq
    · exact False.elim ((not_lt_of_ge (lmin (j.val + 1) (by omega))) (jfirst _ (by omega)))
  subst l
  funext k
  by_cases hk : k = j
  · subst k
    rw [lastMinimum_zero hj, lastMinimum_zero hl]
  · simpa [flip, Function.update_of_ne hk] using congrFun same k

def Trace {n : ℕ} : ℕ → (Fin n → Bool) → (Fin n → Bool) → Prop
  | 0, word, result => word = result
  | k + 1, word, result =>
    ∃ previous j, Trace k word previous ∧ LastMinimum previous j ∧ result = flip previous j

theorem trace_source_unique {n k : ℕ} {word other result : Fin n → Bool}
    (hw : Trace k word result) (ho : Trace k other result) : word = other := by
  induction k generalizing result with
  | zero => exact hw.trans ho.symm
  | succ k ih =>
    obtain ⟨x, i, hx, hi, he⟩ := hw
    obtain ⟨y, j, hy, hj, hf⟩ := ho
    have eq := flip_injective hi hj (he.symm.trans hf)
    subst y
    exact ih hx hy

theorem trace_exists {n : ℕ} (word : Fin n → Bool) (r : ℕ) (m : ℤ)
    (minimum : ∀ i ≤ n, m ≤ height word i)
    (attained : ∃ i ≤ n, height word i = m)
    (enough : m + r ≤ height word n) :
    ∃ result, Trace r word result ∧ height result n = height word n - 2 * r ∧
      (∀ i ≤ n, m - r ≤ height result i) ∧ ∃ i ≤ n, height result i = m - r := by
  induction r with
  | zero => exact ⟨word, rfl, by simp, by simpa using minimum, by simpa using attained⟩
  | succ r ih =>
    obtain ⟨previous, htrace, hend, hmin, i, hi, hiEq⟩ := ih (by omega)
    obtain ⟨j, hj⟩ := lastMinimum_exists previous ⟨i, hi, by omega⟩
    have hlast : height previous j.val = m - r := by
      apply le_antisymm
      · exact (hj.1 i hi).trans_eq hiEq
      · exact hmin j.val (by omega)
    obtain ⟨hnext, hnextMin, _⟩ := firstMinimum_after_flip hj
    have hval : height (flip previous j) (j.val + 1) = m - (r + 1 : ℕ) := by
      rw [hnext, hlast]
      omega
    refine ⟨flip previous j, ⟨previous, j, htrace, hj, rfl⟩, ?_, ?_, ⟨j.val + 1, by omega, hval⟩⟩
    · rw [height_flip (lastMinimum_zero hj), if_pos j.isLt, hend]
      omega
    · intro k hk
      rw [← hval]
      exact hnextMin k hk

def zeros {n : ℕ} (word : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => word i = false).card

theorem height_final {n : ℕ} (word : Fin n → Bool) : height word n = 2 * (zeros word : ℤ) - n := by
  classical
  have hall : (Finset.univ.filter fun i : Fin n => i.val < n) = Finset.univ := by
    ext i
    simp
  have hstep (i : Fin n) : (if word i then (-1 : ℤ) else 1) =
      2 * (if word i = false then 1 else 0) - 1 := by
    cases word i <;> simp
  unfold height
  rw [hall, Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_filter]
  simp [zeros]

theorem reflect_zeros {n : ℕ} (word : Fin n → Bool) (lower : n ≤ 2 * zeros word) :
    ∃ result, Trace (2 * zeros word - n) word result ∧ zeros result = n - zeros word := by
  let indices := Finset.range (n + 1)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image indices (height word) ⟨0, by simp [indices]⟩
  let m := height word i
  have mmin (j : ℕ) (hj : j ≤ n) : m ≤ height word j :=
    hmin j (by simpa [indices, Nat.lt_succ_iff] using hj)
  have mnonpos : m ≤ 0 := by simpa [height] using mmin 0 (Nat.zero_le n)
  have enough : m + ((2 * zeros word - n : ℕ) : ℤ) ≤ height word n := by
    rw [height_final]
    omega
  obtain ⟨result, htrace, hend, _⟩ := trace_exists word (2 * zeros word - n) m mmin
    ⟨i, by simpa [indices, Nat.lt_succ_iff] using hi, rfl⟩ enough
  refine ⟨result, htrace, ?_⟩
  rw [height_final, height_final] at hend
  have hz : zeros word ≤ n := by
    simpa [zeros] using Finset.card_filter_le
      (Finset.univ : Finset (Fin n)) (fun i => word i = false)
  omega

end WalkReflection

namespace PinnedGeometry

open BinaryJumps

/-- Read left of the pivot in descending order and the rest in ascending order. -/
private def orient {n : ℕ} (p i : Fin n) : Fin n :=
  ⟨if i.val < p.val then p.val - (i.val + 1) else i.val, by
    have hp := p.isLt
    have hi := i.isLt
    split_ifs <;> omega⟩

private theorem orient_val {n : ℕ} (p i : Fin n) : (orient p i).val =
    if i.val < p.val then p.val - (i.val + 1) else i.val := rfl

private theorem orient_twice {n : ℕ} (p i : Fin n) : orient p (orient p i) = i := by
  apply Fin.ext
  rw [orient_val, orient_val]
  split_ifs <;> omega

private theorem orient_pivot {n : ℕ} (p : Fin n) : orient p p = p := by
  apply Fin.ext
  simp [orient_val]

def unpinned {n : ℕ} (pins : Finset (Fin n)) (p : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => orient p i ∉ pins

private theorem mem_unpinned {n : ℕ} (pins : Finset (Fin n)) (p i : Fin n) :
    i ∈ unpinned pins p ↔ orient p i ∉ pins := by simp [unpinned]

private noncomputable def axis {n : ℕ} (pins : Finset (Fin n)) (p : Fin n) :
    Fin (unpinned pins p).card ↪o Fin n := (unpinned pins p).orderEmbOfFin rfl

noncomputable def indexEquiv {n : ℕ} (pins : Finset (Fin n)) (p : Fin n) :
    Fin (unpinned pins p).card ≃ {x : Fin n // x ∉ pins} :=
  ((unpinned pins p).orderIsoOfFin rfl).toEquiv.trans {
    toFun := fun i => ⟨orient p i.val, (mem_unpinned pins p i.val).mp i.property⟩
    invFun := fun x => ⟨orient p x.val,
      (mem_unpinned pins p (orient p x.val)).mpr (by simpa only [orient_twice] using x.property)⟩
    left_inv := fun _ => Subtype.ext (orient_twice _ _)
    right_inv := fun _ => Subtype.ext (orient_twice _ _) }

noncomputable def position {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (i : Fin (unpinned pins p).card) : Fin n := (indexEquiv pins p i).val

private theorem position_eq {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (i : Fin (unpinned pins p).card) : position pins p i = orient p (axis pins p i) := rfl

theorem position_free {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (i : Fin (unpinned pins p).card) : position pins p i ∉ pins :=
  (indexEquiv pins p i).property

theorem position_injective {n : ℕ} (pins : Finset (Fin n)) (p : Fin n) :
    Function.Injective (position pins p) :=
  fun _ _ h => (indexEquiv pins p).injective (Subtype.ext h)

theorem position_hits {n : ℕ} (pins : Finset (Fin n)) (p x : Fin n) (hx : x ∉ pins) :
    ∃ i, position pins p i = x :=
  ⟨(indexEquiv pins p).symm ⟨x, hx⟩, congrArg Subtype.val ((indexEquiv pins p).apply_symm_apply ⟨x, hx⟩)⟩

theorem position_map {n : ℕ} (pins : Finset (Fin n)) (p : Fin n) :
    Finset.univ.map (⟨position pins p, position_injective pins p⟩ :
      Fin (unpinned pins p).card ↪ Fin n) = Finset.univ \ pins := by
  ext x
  simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, rfl⟩
    exact position_free pins p i
  · exact position_hits pins p x

theorem card_unpinned_add {n : ℕ} (pins : Finset (Fin n)) (p : Fin n) :
    (unpinned pins p).card + pins.card = n := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ pins)
  rw [← position_map pins p, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem position_predecessor {n : ℕ} (pins : Finset (Fin n)) (p : Fin n) (hp : p ∈ pins)
    (j : Fin (unpinned pins p).card) :
    (∃ x ∈ pins, Neighbor x (position pins p j)) ∨
      ∃ i : Fin (unpinned pins p).card, i.val + 1 = j.val ∧
        Neighbor (position pins p i) (position pins p j) := by
  let time := axis pins p j
  have htime : time ≠ p := fun h =>
    position_free pins p j (by simpa [position_eq, ← show time = axis pins p j from rfl, h, orient_pivot] using hp)
  have val_ne : time.val ≠ p.val := fun h => htime (Fin.ext h)
  have spatial : position pins p j = orient p time := rfl
  by_cases zero : time.val = 0
  · left
    refine ⟨p, hp, ?_⟩
    rw [spatial, Neighbor, orient_val]
    split_ifs <;> omega
  let prev : Fin n := ⟨time.val - 1, by have := time.isLt; omega⟩
  have step : prev.val + 1 = time.val := by dsimp [prev]; omega
  have adj : Neighbor (orient p prev) (position pins p j) := by
    rw [spatial, Neighbor, orient_val, orient_val]
    split_ifs <;> omega
  by_cases pinned : orient p prev ∈ pins
  · exact Or.inl ⟨_, pinned, adj⟩
  right
  let i := ((unpinned pins p).orderIsoOfFin rfl).symm ⟨prev, (mem_unpinned pins p prev).mpr pinned⟩
  have axis_i : axis pins p i = prev :=
    congrArg Subtype.val (((unpinned pins p).orderIsoOfFin rfl).apply_symm_apply
      ⟨prev, (mem_unpinned pins p prev).mpr pinned⟩)
  have ilt : i < j := (axis pins p).lt_iff_lt.mp (by rw [axis_i]; exact show prev.val < time.val by omega)
  have consecutive : i.val + 1 = j.val := by
    have lt : i.val < j.val := ilt
    by_contra h
    let mid : Fin (unpinned pins p).card := ⟨i.val + 1, by have := j.isLt; omega⟩
    have left := (axis pins p).strictMono (show i < mid from Nat.lt_succ_self _)
    have right := (axis pins p).strictMono (show mid < j from show i.val + 1 < j.val by omega)
    rw [axis_i] at left
    change prev.val < (axis pins p mid).val at left
    change (axis pins p mid).val < time.val at right
    omega
  exact ⟨i, consecutive, by simpa only [position_eq, axis_i] using adj⟩

end PinnedGeometry

namespace PinnedAssembly

open OMA.S_mo_491521 WalkReflection PinnedGeometry

private noncomputable def encode {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (word : Fin n → Fin 2) (i : Fin (unpinned pins p).card) : Bool :=
  decide (word (position pins p i) = 1)

private noncomputable def decode {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (bits : Fin (unpinned pins p).card → Bool) (x : Fin n) : Fin 2 :=
  if h : x ∉ pins then if bits ((indexEquiv pins p).symm ⟨x, h⟩) then 1 else 0 else 1

private theorem decode_pin {n : ℕ} {pins : Finset (Fin n)} {p x : Fin n}
    (bits : Fin (unpinned pins p).card → Bool) (h : x ∈ pins) : decode pins p bits x = 1 := by
  simp [decode, h]

private theorem decode_free {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (bits : Fin (unpinned pins p).card → Bool) (i : Fin (unpinned pins p).card) :
    decode pins p bits (position pins p i) = (if bits i then 1 else 0) := by
  unfold decode
  rw [dif_pos (position_free pins p i)]
  exact congrArg (fun x => if bits x then (1 : Fin 2) else 0) ((indexEquiv pins p).symm_apply_apply i)

private theorem encode_decode {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (bits : Fin (unpinned pins p).card → Bool) : encode pins p (decode pins p bits) = bits := by
  funext i
  unfold encode
  rw [decode_free]
  cases bits i <;> decide

private theorem word_ext {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    {u v : Fin n → Fin 2} (on : ∀ x ∈ pins, u x = v x)
    (off : ∀ i, u (position pins p i) = v (position pins p i)) : u = v := by
  funext x
  by_cases hx : x ∈ pins
  · exact on x hx
  obtain ⟨i, rfl⟩ := position_hits pins p x hx
  exact off i

private theorem decode_encode {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (word : Fin n → Fin 2) (on : ∀ x ∈ pins, word x = 1) :
    decode pins p (encode pins p word) = word := by
  refine word_ext pins p (fun x hx => (decode_pin _ hx).trans (on x hx).symm) fun i => ?_
  rw [decode_free]
  unfold encode
  generalize word (position pins p i) = a
  exact (show ∀ a : Fin 2, (if decide (a = 1) then 1 else 0) = a by decide) a

private theorem decode_flip {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (bits : Fin (unpinned pins p).card → Bool) (j : Fin (unpinned pins p).card) :
    decode pins p (WalkReflection.flip bits j) =
      Function.update (decode pins p bits) (position pins p j) 1 := by
  apply word_ext pins p
  · intro x hx
    have hne : x ≠ position pins p j := fun eq => position_free pins p j (eq ▸ hx)
    rw [Function.update_of_ne hne, decode_pin _ hx, decode_pin _ hx]
  · intro i
    by_cases h : i = j
    · subst i
      simp [decode_free, WalkReflection.flip]
    · have hpos : position pins p i ≠ position pins p j := fun eq => h (position_injective pins p eq)
      simp only [Function.update_of_ne hpos, decode_free, WalkReflection.flip, Function.update_of_ne h]

private theorem jumps_flip_le {n : ℕ} (pins : Finset (Fin n)) (p : Fin n) (hp : p ∈ pins)
    {bits : Fin (unpinned pins p).card → Bool} {j : Fin (unpinned pins p).card}
    (minimum : LastMinimum bits j) :
    jumps (decode pins p (WalkReflection.flip bits j)) ≤ jumps (decode pins p bits) := by
  rw [decode_flip]
  have zero : decode pins p bits (position pins p j) = 0 := by
    simp [decode_free, lastMinimum_zero minimum]
  rcases position_predecessor pins p hp j with ⟨x, hx, adj⟩ | ⟨i, step, adj⟩
  · exact BinaryJumps.jumps_update_le _ adj.symm zero (decode_pin bits hx)
  · exact BinaryJumps.jumps_update_le _ adj.symm zero (by simp [decode_free, predecessor_one step minimum])

private theorem trace_jumps_le {n : ℕ} (pins : Finset (Fin n)) (p : Fin n) (hp : p ∈ pins)
    {r : ℕ} {u v : Fin (unpinned pins p).card → Bool} (trace : Trace r u v) :
    jumps (decode pins p v) ≤ jumps (decode pins p u) := by
  induction r generalizing v with
  | zero =>
    change u = v at trace
    subst v
    rfl
  | succ r ih =>
    obtain ⟨previous, j, htrace, minimum, rfl⟩ := trace
    exact (jumps_flip_le pins p hp minimum).trans (ih htrace)

private theorem dist_split {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (word center : Fin n → Fin 2) (a b : Fin 2)
    (onWord : ∀ x ∈ pins, word x = a) (onCenter : ∀ x ∈ pins, center x = b)
    (off : ∀ x ∉ pins, center x = 1) :
    hammingDist word center = zeros (encode pins p word) + if a = b then 0 else pins.card := by
  let mismatch (x : Fin n) : ℕ := if word x ≠ center x then 1 else 0
  have off_sum : ∑ x ∈ Finset.univ \ pins, mismatch x = zeros (encode pins p word) := by
    rw [← position_map pins p, Finset.sum_map, zeros,
      Finset.card_eq_sum_ones (Finset.univ.filter fun i => encode pins p word i = false), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp [mismatch, encode, off _ (position_free pins p i)]
  have on_sum : ∑ x ∈ pins, mismatch x = if a = b then 0 else pins.card := by
    calc
      _ = ∑ _ ∈ pins, if a ≠ b then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [mismatch, onWord x hx, onCenter x hx]
      _ = _ := by by_cases h : a = b <;> simp [h]
  have all_sum : hammingDist word center = ∑ x, mismatch x := by
    rw [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [all_sum, ← Finset.sum_sdiff (Finset.subset_univ pins), off_sum, on_sum]

private def complement {n : ℕ} (word : Fin n → Fin 2) : Fin n → Fin 2 := fun i => 1 - word i

private theorem complement_twice {n : ℕ} (word : Fin n → Fin 2) :
    complement (complement word) = word := by
  funext i
  exact (show ∀ a : Fin 2, 1 - (1 - a) = a by decide) (word i)

private theorem complement_jumps {n : ℕ} (word : Fin n → Fin 2) :
    jumps (complement word) = jumps word := by
  have different : ∀ a b : Fin 2, 1 - a ≠ 1 - b ↔ a ≠ b := by decide
  simp only [jumps, complement, different]

private theorem complement_zeros {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (word : Fin n → Fin 2) :
    zeros (encode pins p (complement word)) + zeros (encode pins p word) = (unpinned pins p).card := by
  have opposite : ∀ a : Fin 2, (decide (1 - a = 1) = false) ↔ ¬ (decide (a = 1) = false) := by decide
  have filter_eq :
      (Finset.univ.filter fun i => encode pins p (complement word) i = false) =
        Finset.univ.filter fun i => ¬(encode pins p word i = false) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact opposite (word (position pins p i))
  rw [zeros, zeros, filter_eq, add_comm, Finset.card_filter_add_card_filter_not]
  simp

private theorem binary_cases (a : Fin 2) : a = 0 ∨ a = 1 :=
  (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) a

/-- Match the homogeneous words counted only at the given center to homogeneous
words counted only at the background. Complementation already suffices for
some words. The reflected words have strictly fewer free zeros than any of
the complemented words that were kept. -/
theorem uniform_injection {n k d : ℕ} (small : 2 * d + 1 < n) (y : Fin n → Fin 2)
    (pins : Finset (Fin n)) (p : Fin n) (hp : p ∈ pins)
    (pin_iff : ∀ i, i ∈ pins ↔ y i = 0) :
    let uniform (x : Fin n → Fin 2) := ∀ i j, y i = 0 → y j = 0 → x i = x j
    let marked := Finset.univ.filter fun x => jumps x ≤ k ∧ hammingDist x y ≤ d
    let constant := Finset.univ.filter fun x => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d
    ((marked \ constant).filter uniform).card ≤ ((constant \ marked).filter uniform).card := by
  classical
  let uniform (x : Fin n → Fin 2) := ∀ i j, y i = 0 → y j = 0 → x i = x j
  let ones : Fin n → Fin 2 := fun _ => 1
  let marked := Finset.univ.filter fun x => jumps x ≤ k ∧ hammingDist x y ≤ d
  let constant := Finset.univ.filter fun x => jumps x ≤ k ∧ hammingDist x ones ≤ d
  let lost := (marked \ constant).filter uniform
  let gained := (constant \ marked).filter uniform
  change lost.card ≤ gained.card
  let L := (unpinned pins p).card
  let D (x : Fin n → Fin 2) := zeros (encode pins p x)
  let C (x : Fin n → Fin 2) := D (complement x)
  let steps (x : Fin n → Fin 2) := if C x ≤ d then 0 else 2 * C x - L
  let rank (x : Fin n → Fin 2) := if C x ≤ d then C x else D x
  have split_n : L + pins.card = n := card_unpinned_add pins p
  have sum_zeros (x : Fin n → Fin 2) : C x + D x = L := complement_zeros pins p x
  have center_on (i : Fin n) (hi : i ∈ pins) : y i = 0 := (pin_iff i).mp hi
  have center_off (i : Fin n) (hi : i ∉ pins) : y i = 1 :=
    (binary_cases (y i)).resolve_left (fun h => hi ((pin_iff i).mpr h))
  have ones_on (i : Fin n) (_ : i ∈ pins) : ones i = 1 := rfl
  have ones_off (i : Fin n) (_ : i ∉ pins) : ones i = 1 := rfl
  have marked_mem (x : Fin n → Fin 2) :
      x ∈ marked ↔ jumps x ≤ k ∧ hammingDist x y ≤ d := by simp [marked]
  have constant_mem (x : Fin n → Fin 2) :
      x ∈ constant ↔ jumps x ≤ k ∧ hammingDist x ones ≤ d := by simp [constant]
  have lost_data (x : Fin n → Fin 2) (hx : x ∈ lost) :
      (∀ i ∈ pins, x i = 0) ∧ jumps x ≤ k ∧ D x ≤ d ∧ d < D x + pins.card := by
    obtain ⟨positions, same⟩ := Finset.mem_filter.mp hx
    obtain ⟨in_marked, out_constant⟩ := Finset.mem_sdiff.mp positions
    obtain ⟨jumps_le, near⟩ := (marked_mem x).mp in_marked
    have far : d < hammingDist x ones :=
      Nat.lt_of_not_ge (fun h => out_constant ((constant_mem x).mpr ⟨jumps_le, h⟩))
    have pinned (i : Fin n) (hi : i ∈ pins) : x i = x p := same i p (center_on i hi) (center_on p hp)
    have at_y := dist_split pins p x y (x p) 0 pinned center_on center_off
    have at_ones := dist_split pins p x ones (x p) 1 pinned ones_on ones_off
    change hammingDist x y = D x + _ at at_y
    change hammingDist x ones = D x + _ at at_ones
    rcases binary_cases (x p) with zero | one
    · refine ⟨fun i hi => (pinned i hi).trans zero, jumps_le, ?_, ?_⟩
      · simpa [at_y, zero] using near
      · simpa [at_ones, zero] using far
    · rw [at_y] at near
      rw [at_ones] at far
      simp [one] at near far
      omega
  have reflected (x : Fin n → Fin 2) (hx : x ∈ lost) :
      ∃ bits, Trace (steps x) (encode pins p (complement x)) bits ∧ zeros bits = rank x := by
    by_cases keep : C x ≤ d
    · exact ⟨encode pins p (complement x), by simp [steps, keep, Trace], by simp [rank, keep, C, D]⟩
    obtain ⟨_, _, near, _⟩ := lost_data x hx
    have sum := sum_zeros x
    have enough : L ≤ 2 * C x := by omega
    obtain ⟨bits, trace, hz⟩ := reflect_zeros (encode pins p (complement x)) enough
    change zeros bits = L - C x at hz
    refine ⟨bits, ?_, ?_⟩
    · simpa [steps, keep] using
        (show Trace (2 * C x - L) (encode pins p (complement x)) bits from trace)
    · simp [rank, keep]
      omega
  have rank_bounds (x : Fin n → Fin 2) (hx : x ∈ lost) :
      rank x ≤ d ∧ d < rank x + pins.card := by
    obtain ⟨_, _, near, far⟩ := lost_data x hx
    have sum := sum_zeros x
    by_cases keep : C x ≤ d
    · simp [rank, keep]
      omega
    · simpa [rank, keep] using And.intro near far
  have rank_recovers_branch (x : Fin n → Fin 2) (hx : x ∈ lost) :
      C x ≤ d ↔ L ≤ d + rank x := by
    obtain ⟨_, _, near, _⟩ := lost_data x hx
    have sum := sum_zeros x
    by_cases keep : C x ≤ d <;> simp [rank, keep] <;> omega
  let bits (x : Fin n → Fin 2) (hx : x ∈ lost) := Classical.choose (reflected x hx)
  have bits_spec (x : Fin n → Fin 2) (hx : x ∈ lost) :
      Trace (steps x) (encode pins p (complement x)) (bits x hx) ∧ zeros (bits x hx) = rank x :=
    Classical.choose_spec (reflected x hx)
  have comp_pinned (x : Fin n → Fin 2) (hx : x ∈ lost) (i : Fin n) (hi : i ∈ pins) :
      complement x i = 1 := by simp [complement, (lost_data x hx).1 i hi]
  let f (x : Fin n → Fin 2) := if hx : x ∈ lost then decode pins p (bits x hx) else x
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    change x ∈ lost at hx
    obtain ⟨trace, hz⟩ := bits_spec x hx
    obtain ⟨near, far⟩ := rank_bounds x hx
    let out := decode pins p (bits x hx)
    have on (i : Fin n) (hi : i ∈ pins) : out i = 1 := decode_pin _ hi
    have jump : jumps out ≤ k := by
      have h := trace_jumps_le pins p hp trace
      rw [decode_encode pins p (complement x) (comp_pinned x hx), complement_jumps] at h
      exact h.trans (lost_data x hx).2.1
    have out_ones : hammingDist out ones = rank x := by
      rw [dist_split pins p out ones 1 1 on ones_on ones_off]
      simp [out, encode_decode, hz]
    have out_y : hammingDist out y = rank x + pins.card := by
      rw [dist_split pins p out y 1 0 on center_on center_off]
      simp [out, encode_decode, hz]
    have huniform : uniform out := fun i j hi hj =>
      (on i ((pin_iff i).mpr hi)).trans (on j ((pin_iff j).mpr hj)).symm
    rw [show f x = out by simp [f, out, hx]]
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨
      (constant_mem out).mpr ⟨jump, out_ones.le.trans near⟩,
      fun h => (Nat.not_le_of_lt (far.trans_eq out_y.symm)) ((marked_mem out).mp h).2⟩, huniform⟩
  · intro x hx w hw he
    change x ∈ lost at hx
    change w ∈ lost at hw
    have equal : bits x hx = bits w hw := by
      have h : decode pins p (bits x hx) = decode pins p (bits w hw) := by simpa [f, hx, hw] using he
      simpa only [encode_decode] using congrArg (encode pins p) h
    obtain ⟨tx, zx⟩ := bits_spec x hx
    obtain ⟨tw, zw⟩ := bits_spec w hw
    have same_rank : rank x = rank w := zx.symm.trans ((congrArg zeros equal).trans zw)
    have keep : C x ≤ d ↔ C w ≤ d := by
      rw [rank_recovers_branch x hx, rank_recovers_branch w hw, same_rank]
    have step_eq : steps x = steps w := by
      by_cases h : C x ≤ d
      · simp [steps, h, keep.mp h]
      · have hw' : ¬ C w ≤ d := fun yes => h (keep.mpr yes)
        have xs := sum_zeros x
        have ws := sum_zeros w
        simp only [rank, if_neg h, if_neg hw'] at same_rank
        have count_eq : C x = C w := by omega
        simp [steps, hw', count_eq]
    have encoded := trace_source_unique tx (by rwa [step_eq, equal])
    have unencoded := congrArg (decode pins p) encoded
    rw [decode_encode pins p (complement x) (comp_pinned x hx),
      decode_encode pins p (complement w) (comp_pinned w hw)] at unencoded
    simpa only [complement_twice] using congrArg complement unencoded

end PinnedAssembly

end Mo491521R4H2Proof

theorem OMA.solution : OMA.R_mo_491521_R4.H2 := by
  classical
  have binary_cases := Mo491521R4H2Proof.PinnedAssembly.binary_cases
  intro n k d y _ small _
  let pins := Finset.univ.filter fun i : Fin n => y i = 0
  have pin_iff (i : Fin n) : i ∈ pins ↔ y i = 0 := by simp [pins]
  by_cases marks : pins.Nonempty
  · obtain ⟨p, hp⟩ := marks
    exact Mo491521R4H2Proof.PinnedAssembly.uniform_injection small y pins p hp pin_iff
  · have hy : y = fun _ => 1 := by
      funext i
      exact (binary_cases (y i)).resolve_left (fun h => marks ⟨i, (pin_iff i).mpr h⟩)
    simp [hy]

