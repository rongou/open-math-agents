import OMAReductions.R_mo_491521_R4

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


namespace TwoMarkGeometry

open OMA.S_mo_491521

def Neighbor {n : ℕ} (a b : Fin n) : Prop := a.val + 1 = b.val ∨ b.val + 1 = a.val

theorem Neighbor.symm {n : ℕ} {a b : Fin n} (adj : Neighbor a b) : Neighbor b a :=
  Or.symm adj

def freePosition {n : ℕ} (p q : Fin n) (hpq : p.val < q.val)
    (i : Fin (n - 2)) : Fin n :=
  ⟨if i.val < p.val then p.val - (i.val + 1)
    else if i.val < q.val - 1 then i.val + 1 else i.val + 2, by
      have hi := i.isLt
      have hp := p.isLt
      have hq := q.isLt
      split_ifs <;> omega⟩

private theorem position_val {n : ℕ} {p q : Fin n} {hpq : p.val < q.val}
    (i : Fin (n - 2)) : (freePosition p q hpq i).val =
      if i.val < p.val then p.val - (i.val + 1)
      else if i.val < q.val - 1 then i.val + 1 else i.val + 2 := rfl

theorem freePosition_avoids_marks {n : ℕ} (p q : Fin n) (hpq : p.val < q.val)
    (i : Fin (n - 2)) : freePosition p q hpq i ≠ p ∧ freePosition p q hpq i ≠ q := by
  rw [ne_eq, ne_eq, Fin.ext_iff, Fin.ext_iff, position_val]
  split_ifs <;> omega

theorem freePosition_injective {n : ℕ} (p q : Fin n) (hpq : p.val < q.val) :
    Function.Injective (freePosition p q hpq) := by
  intro i j he
  apply Fin.ext
  have hv := congrArg Fin.val he
  simp only [position_val] at hv
  split_ifs at hv <;> omega

theorem freePosition_hits {n : ℕ} (p q : Fin n) (hpq : p.val < q.val) (x : Fin n)
    (xp : x ≠ p) (xq : x ≠ q) : ∃ i : Fin (n - 2), freePosition p q hpq i = x := by
  have hpx : x.val ≠ p.val := fun h => xp (Fin.ext h)
  have hqx : x.val ≠ q.val := fun h => xq (Fin.ext h)
  have hp := p.isLt
  have hq := q.isLt
  have hx := x.isLt
  by_cases left : x.val < p.val
  · refine ⟨⟨p.val - (x.val + 1), by omega⟩, Fin.ext ?_⟩
    rw [position_val]
    dsimp only
    split_ifs <;> omega
  by_cases middle : x.val < q.val
  · refine ⟨⟨x.val - 1, by omega⟩, Fin.ext ?_⟩
    rw [position_val]
    dsimp only
    split_ifs <;> omega
  · refine ⟨⟨x.val - 2, by omega⟩, Fin.ext ?_⟩
    rw [position_val]
    dsimp only
    split_ifs <;> omega

noncomputable def indexEquiv {n : ℕ} (p q : Fin n) (hpq : p.val < q.val) :
    Fin (n - 2) ≃ {x : Fin n // x ≠ p ∧ x ≠ q} :=
  Equiv.ofBijective (fun i => ⟨freePosition p q hpq i, freePosition_avoids_marks p q hpq i⟩)
    ⟨fun _ _ h => freePosition_injective p q hpq (congrArg Subtype.val h),
      fun x => by
        obtain ⟨i, hi⟩ := freePosition_hits p q hpq x.val x.property.1 x.property.2
        exact ⟨i, Subtype.ext hi⟩⟩

theorem freePosition_predecessor {n : ℕ} (p q : Fin n) (hpq : p.val < q.val)
    (j : Fin (n - 2)) :
    Neighbor p (freePosition p q hpq j) ∨ Neighbor q (freePosition p q hpq j) ∨
      ∃ i : Fin (n - 2), i.val + 1 = j.val ∧
        Neighbor (freePosition p q hpq i) (freePosition p q hpq j) := by
  by_cases hz : j.val = 0
  · by_cases hp : p.val = 0
    · by_cases hq : q.val = 1
      · right; left
        unfold Neighbor
        rw [position_val]
        split_ifs <;> omega
      · left
        unfold Neighbor
        rw [position_val]
        split_ifs <;> omega
    · left
      unfold Neighbor
      rw [position_val]
      split_ifs <;> omega
  by_cases hp : j.val = p.val ∧ p.val < q.val - 1
  · left
    unfold Neighbor
    rw [position_val]
    split_ifs <;> omega
  by_cases hq : j.val = q.val - 1
  · right; left
    unfold Neighbor
    rw [position_val]
    split_ifs <;> omega
  right; right
  have hj := j.isLt
  refine ⟨⟨j.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
  unfold Neighbor
  rw [position_val, position_val]
  dsimp only
  split_ifs <;> omega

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

end TwoMarkGeometry

namespace TwoMarkAssembly

open OMA.S_mo_491521 WalkReflection TwoMarkGeometry

private theorem binary_zero {a : Fin 2} : a ≠ 1 → a = 0 := by fin_cases a <;> decide

private def encode {n : ℕ} {p q : Fin n} (order : p.val < q.val)
    (word : Fin n → Fin 2) (i : Fin (n - 2)) : Bool :=
  decide (word (freePosition p q order i) = 1)

private noncomputable def decode {n : ℕ} {p q : Fin n} (order : p.val < q.val)
    (bits : Fin (n - 2) → Bool) (x : Fin n) : Fin 2 :=
  if h : x ≠ p ∧ x ≠ q then
    if bits ((indexEquiv p q order).symm ⟨x, h⟩) then 1 else 0
  else 1

private theorem decode_p {n : ℕ} {p q : Fin n} (order : p.val < q.val) (bits : Fin (n - 2) → Bool) :
    decode order bits p = 1 := by simp [decode]

private theorem decode_q {n : ℕ} {p q : Fin n} (order : p.val < q.val) (bits : Fin (n - 2) → Bool) :
    decode order bits q = 1 := by simp [decode]

private theorem decode_free {n : ℕ} {p q : Fin n} (order : p.val < q.val)
    (bits : Fin (n - 2) → Bool) (i : Fin (n - 2)) :
    decode order bits (freePosition p q order i) = (if bits i then 1 else 0) := by
  unfold decode
  rw [dif_pos (freePosition_avoids_marks p q order i)]
  exact congrArg (fun x => if bits x then (1 : Fin 2) else 0) ((indexEquiv p q order).symm_apply_apply i)

private theorem encode_decode {n : ℕ} {p q : Fin n} (order : p.val < q.val)
    (bits : Fin (n - 2) → Bool) : encode order (decode order bits) = bits := by
  funext i
  unfold encode
  rw [decode_free]
  cases bits i <;> decide

private theorem ext_on_marks_and_free {n : ℕ} {p q : Fin n} (order : p.val < q.val)
    {u v : Fin n → Fin 2} (atP : u p = v p) (atQ : u q = v q)
    (off : ∀ i, u (freePosition p q order i) = v (freePosition p q order i)) : u = v := by
  funext x
  by_cases hp : x = p
  · simpa only [hp] using atP
  by_cases hq : x = q
  · simpa only [hq] using atQ
  obtain ⟨i, rfl⟩ := freePosition_hits p q order x hp hq
  exact off i

private theorem decode_encode {n : ℕ} {p q : Fin n} (order : p.val < q.val)
    (word : Fin n → Fin 2) (atP : word p = 1) (atQ : word q = 1) :
    decode order (encode order word) = word := by
  refine ext_on_marks_and_free order ((decode_p order _).trans atP.symm)
    ((decode_q order _).trans atQ.symm) fun i => ?_
  rw [decode_free]
  unfold encode
  generalize word (freePosition p q order i) = a
  exact (show ∀ a : Fin 2, (if decide (a = 1) then 1 else 0) = a by decide) a

private theorem decode_flip {n : ℕ} {p q : Fin n} (order : p.val < q.val)
    (bits : Fin (n - 2) → Bool) (j : Fin (n - 2)) :
    decode order (WalkReflection.flip bits j) =
      Function.update (decode order bits) (freePosition p q order j) 1 := by
  obtain ⟨hp, hq⟩ := freePosition_avoids_marks p q order j
  apply ext_on_marks_and_free order
  · rw [Function.update_of_ne hp.symm, decode_p, decode_p]
  · rw [Function.update_of_ne hq.symm, decode_q, decode_q]
  · intro i
    by_cases h : i = j
    · subst i
      simp [decode_free, WalkReflection.flip]
    · have hpos : freePosition p q order i ≠ freePosition p q order j :=
        fun eq => h (freePosition_injective p q order eq)
      simp only [Function.update_of_ne hpos, decode_free, WalkReflection.flip, Function.update_of_ne h]

private theorem jumps_flip_le {n : ℕ} {p q : Fin n} (order : p.val < q.val)
    {bits : Fin (n - 2) → Bool} {j : Fin (n - 2)} (minimum : LastMinimum bits j) :
    jumps (decode order (WalkReflection.flip bits j)) ≤ jumps (decode order bits) := by
  rw [decode_flip]
  have zero : decode order bits (freePosition p q order j) = 0 := by
    simp [decode_free, lastMinimum_zero minimum]
  rcases freePosition_predecessor p q order j with adj | adj | ⟨i, step, adj⟩
  · exact jumps_update_le _ (adj.symm) zero (decode_p order bits)
  · exact jumps_update_le _ (adj.symm) zero (decode_q order bits)
  · exact jumps_update_le _ (adj.symm) zero (by simp [decode_free, predecessor_one step minimum])

private theorem trace_jumps_le {n : ℕ} {p q : Fin n} (order : p.val < q.val)
    {r : ℕ} {u v : Fin (n - 2) → Bool} (trace : Trace r u v) :
    jumps (decode order v) ≤ jumps (decode order u) := by
  induction r generalizing v with
  | zero =>
    change u = v at trace
    subst v
    rfl
  | succ r ih =>
    obtain ⟨previous, j, htrace, minimum, rfl⟩ := trace
    exact (jumps_flip_le order minimum).trans (ih htrace)

private theorem dist_split {n : ℕ} {p q : Fin n} (order : p.val < q.val)
    (word center : Fin n → Fin 2) (off : ∀ x, x ≠ p → x ≠ q → center x = 1) :
    hammingDist word center = zeros (encode order word) +
      (if word p ≠ center p then 1 else 0) + (if word q ≠ center q then 1 else 0) := by
  let e : Fin (n - 2) ↪ Fin n := ⟨freePosition p q order, freePosition_injective p q order⟩
  let remaining := ((Finset.univ : Finset (Fin n)).erase q).erase p
  let mismatch (x : Fin n) : ℕ := if word x ≠ center x then 1 else 0
  have mapped : Finset.univ.map e = remaining := by
    ext x
    simp only [remaining, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, rfl⟩
      exact freePosition_avoids_marks p q order i
    · rintro ⟨xp, xq⟩
      exact freePosition_hits p q order x xp xq
  have hpq : p ≠ q := fun h => (Nat.ne_of_lt order) (congrArg Fin.val h)
  have sum_remaining : ∑ x ∈ remaining, mismatch x = zeros (encode order word) := by
    rw [← mapped, Finset.sum_map]
    unfold zeros
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hp, hq⟩ := freePosition_avoids_marks p q order i
    simp [mismatch, encode, e, off _ hp hq]
  have sum_all : hammingDist word center = ∑ x, mismatch x := by
    rw [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
  have sum_p := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n)).erase q)
    mismatch (a := p) (by simp [hpq])
  have sum_q := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n)))
    mismatch (a := q) (by simp)
  rw [sum_all, ← sum_q, ← sum_p]
  change (∑ x ∈ remaining, mismatch x) + mismatch p + mismatch q = _
  rw [sum_remaining]

private def complement {n : ℕ} (word : Fin n → Fin 2) : Fin n → Fin 2 := fun i => 1 - word i

private theorem complement_twice {n : ℕ} (word : Fin n → Fin 2) :
    complement (complement word) = word := by
  funext i
  exact (show ∀ a : Fin 2, 1 - (1 - a) = a by decide) (word i)

private theorem complement_jumps {n : ℕ} (word : Fin n → Fin 2) :
    jumps (complement word) = jumps word := by
  have different : ∀ a b : Fin 2, 1 - a ≠ 1 - b ↔ a ≠ b := by decide
  simp only [jumps, complement, different]

private theorem complement_zeros {n : ℕ} {p q : Fin n} (order : p.val < q.val)
    (word : Fin n → Fin 2) :
    zeros (encode order (complement word)) + zeros (encode order word) = n - 2 := by
  have opposite : ∀ a : Fin 2, (decide (1 - a = 1) = false) ↔ ¬ (decide (a = 1) = false) := by decide
  have filter_eq :
      (Finset.univ.filter fun i => encode order (complement word) i = false) =
        Finset.univ.filter fun i => ¬(encode order word i = false) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact opposite (word (freePosition p q order i))
  rw [zeros, zeros, filter_eq, add_comm, Finset.card_filter_add_card_filter_not]
  simp

private theorem two_marks_at {n k d : ℕ} (small : 2 * d + 1 < n) (y : Fin n → Fin 2)
    {p q : Fin n} (order : p.val < q.val) (yp : y p = 0) (yq : y q = 0)
    (off : ∀ x, x ≠ p → x ≠ q → y x = 1) : volume n k d y ≤ volume n k d (fun _ => 1) := by
  classical
  let ones : Fin n → Fin 2 := fun _ => 1
  let source := Finset.univ.filter fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x y ≤ d
  let target := Finset.univ.filter fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x ones ≤ d
  change source.card ≤ target.card
  let lost := source \ target
  let gained := target \ source
  have source_mem (x : Fin n → Fin 2) :
      x ∈ source ↔ jumps x ≤ k ∧ hammingDist x y ≤ d := by simp [source]
  have target_mem (x : Fin n → Fin 2) :
      x ∈ target ↔ jumps x ≤ k ∧ hammingDist x ones ≤ d := by simp [target]
  have lost_data (x : Fin n → Fin 2) (hx : x ∈ lost) :
      x p = 0 ∧ x q = 0 ∧ jumps x ≤ k ∧
      zeros (encode order x) ≤ d ∧ d < zeros (encode order x) + 2 := by
    obtain ⟨xsource, xtarget⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hj, near⟩ := (source_mem x).mp xsource
    have far : d < hammingDist x ones :=
      Nat.lt_of_not_ge (fun h => xtarget ((target_mem x).mpr ⟨hj, h⟩))
    rw [dist_split order x y off, yp, yq] at near
    rw [dist_split order x ones (fun _ _ _ => rfl)] at far
    have bit_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases bit_cases (x p) with hP | hP <;> rcases bit_cases (x q) with hQ | hQ <;>
      simp [ones, hP, hQ, hj] at near far ⊢ <;> omega
  have reflect (x : Fin n → Fin 2) (hx : x ∈ lost) :
      ∃ bits, Trace (2 * zeros (encode order (complement x)) - (n - 2))
          (encode order (complement x)) bits ∧ zeros bits = zeros (encode order x) := by
    obtain ⟨_, _, _, near, _⟩ := lost_data x hx
    have zeros_sum := complement_zeros order x
    obtain ⟨bits, trace, hz⟩ := reflect_zeros (encode order (complement x)) (by omega)
    exact ⟨bits, trace, by omega⟩
  let imageBits (x : Fin n → Fin 2) (hx : x ∈ lost) := Classical.choose (reflect x hx)
  have image_spec (x : Fin n → Fin 2) (hx : x ∈ lost) :=
    Classical.choose_spec (reflect x hx)
  let f (x : Fin n → Fin 2) := if hx : x ∈ lost then decode order (imageBits x hx) else x
  have hcard : lost.card ≤ gained.card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      change x ∈ lost at hx
      obtain ⟨xp, xq, hj, near, far⟩ := lost_data x hx
      obtain ⟨trace, hz⟩ := image_spec x hx
      change zeros (imageBits x hx) = zeros (encode order x) at hz
      have jump := trace_jumps_le order trace
      change jumps (decode order (imageBits x hx)) ≤
        jumps (decode order (encode order (complement x))) at jump
      rw [decode_encode order (complement x) (by simp [complement, xp]) (by simp [complement, xq]),
        complement_jumps] at jump
      let out := decode order (imageBits x hx)
      have distOnes : hammingDist out ones = zeros (encode order x) := by
        rw [dist_split order out ones (fun _ _ _ => rfl)]
        simp [out, ones, encode_decode, decode_p, decode_q, hz]
      have distY : hammingDist out y = zeros (encode order x) + 2 := by
        rw [dist_split order out y off]
        simp [out, yp, yq, encode_decode, decode_p, decode_q, hz]
      rw [show f x = out by simp [f, out, hx]]
      exact Finset.mem_sdiff.mpr ⟨(target_mem out).mpr ⟨jump.trans hj, distOnes.le.trans near⟩,
        fun h => (Nat.not_le_of_lt (far.trans_eq distY.symm)) ((source_mem out).mp h).2⟩
    · intro x hx w hw he
      change x ∈ lost at hx
      change w ∈ lost at hw
      have equal : imageBits x hx = imageBits w hw := by
        have h : decode order (imageBits x hx) = decode order (imageBits w hw) := by
          simpa [f, hx, hw] using he
        simpa only [encode_decode] using congrArg (encode order) h
      obtain ⟨tx, zx⟩ := image_spec x hx
      obtain ⟨tw, zw⟩ := image_spec w hw
      change _ = _ at zx zw
      have zero_eq : zeros (encode order x) = zeros (encode order w) :=
        zx.symm.trans ((congrArg zeros equal).trans zw)
      have count_eq : zeros (encode order (complement x)) = zeros (encode order (complement w)) := by
        have sx := complement_zeros order x
        have sw := complement_zeros order w
        omega
      change Trace _ _ (imageBits x hx) at tx
      change Trace _ _ (imageBits w hw) at tw
      have encoded := trace_source_unique tx (by rwa [count_eq, equal])
      have ⟨xp, xq, _⟩ := lost_data x hx
      have ⟨wp, wq, _⟩ := lost_data w hw
      have unencoded := congrArg (decode order) encoded
      rw [decode_encode order (complement x) (by simp [complement, xp]) (by simp [complement, xq]),
        decode_encode order (complement w) (by simp [complement, wp]) (by simp [complement, wq])]
        at unencoded
      simpa only [complement_twice] using congrArg complement unencoded
  have sc := Finset.card_sdiff_add_card_inter source target
  have tc := Finset.card_sdiff_add_card_inter target source
  rw [Finset.inter_comm target source] at tc
  change lost.card + _ = _ at sc
  change gained.card + _ = _ at tc
  omega

theorem two_marks {n k d : ℕ} (y : Fin n → Fin 2) (small : 2 * d + 1 < n)
    (two : hammingDist y (fun _ => 1) = 2) : volume n k d y ≤ volume n k d (fun _ => 1) := by
  let marks := Finset.univ.filter fun i : Fin n => y i ≠ 1
  change marks.card = 2 at two
  obtain ⟨a, b, hab, pair⟩ := Finset.card_eq_two.mp two
  have at_a : y a = 0 := by
    apply binary_zero
    exact (Finset.mem_filter.mp (show a ∈ marks by rw [pair]; simp)).2
  have at_b : y b = 0 := by
    apply binary_zero
    exact (Finset.mem_filter.mp (show b ∈ marks by rw [pair]; simp)).2
  have off (x : Fin n) (ha : x ≠ a) (hb : x ≠ b) : y x = 1 := by
    by_contra h
    have hx : x ∈ marks := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [pair, ha, hb] at hx
  rcases Nat.lt_or_gt_of_ne (fun eq => hab (Fin.ext eq)) with lt | gt
  · exact two_marks_at small y lt at_a at_b off
  · exact two_marks_at small y gt at_b at_a (fun x ha hb => off x hb ha)

end TwoMarkAssembly

namespace OMA.R_mo_491521_R4_H1_R1

open OMA.S_mo_491521

private theorem complement_twice {n : ℕ} (x : Fin n → Fin 2) :
    (fun i => 1 - (1 - x i)) = x := by
  funext i
  exact (show ∀ a : Fin 2, 1 - (1 - a) = a by decide) (x i)

private theorem complement_jumps {n : ℕ} (x : Fin n → Fin 2) :
    jumps (fun i => 1 - x i) = jumps x := by
  classical
  have different : ∀ a b : Fin 2, 1 - a ≠ 1 - b ↔ a ≠ b := by decide
  unfold jumps
  simp only [different]

private theorem complement_dist {n : ℕ} (x y : Fin n → Fin 2) :
    hammingDist (fun i => 1 - x i) y + hammingDist x y = n := by
  classical
  have opposite : ∀ a b : Fin 2, 1 - a ≠ b ↔ ¬ (a ≠ b) := by decide
  unfold hammingDist
  simp only [opposite]
  rw [add_comm, Finset.card_filter_add_card_filter_not]
  simp

/-- At the midpoint radius all centers have the same restricted volume. -/
private theorem midpoint_le {n k d : ℕ} (midpoint : n = 2 * d + 1)
    (y z : Fin n → Fin 2) : volume n k d y ≤ volume n k d z := by
  classical
  let source := Finset.univ.filter fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x y ≤ d
  let target := Finset.univ.filter fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x z ≤ d
  let f (x : Fin n → Fin 2) := if hammingDist x z ≤ d then x else fun i => 1 - x i
  change source.card ≤ target.card
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    have h := (Finset.mem_filter.mp (show x ∈ source from hx)).2
    change f x ∈ target
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases close : hammingDist x z ≤ d
    · simpa only [f, if_pos close] using And.intro h.1 close
    · simp only [f, if_neg close, complement_jumps]
      have complement := complement_dist x z
      exact ⟨h.1, by omega⟩
  · intro x hx w hw he
    have hxnear := (Finset.mem_filter.mp (show x ∈ source from hx)).2.2
    have hwnear := (Finset.mem_filter.mp (show w ∈ source from hw)).2.2
    by_cases hxz : hammingDist x z ≤ d <;> by_cases hwz : hammingDist w z ≤ d
    · simpa only [f, if_pos hxz, if_pos hwz] using he
    · have h : x = (fun i => 1 - w i) := by simpa only [f, if_pos hxz, if_neg hwz] using he
      have sum := complement_dist w y
      rw [← h] at sum
      omega
    · have h : (fun i => 1 - x i) = w := by simpa only [f, if_neg hxz, if_pos hwz] using he
      have sum := complement_dist x y
      rw [h] at sum
      omega
    · have h : (fun i => 1 - x i) = (fun i => 1 - w i) := by
        simpa only [f, if_neg hxz, if_neg hwz] using he
      simpa only [complement_twice] using congrArg (fun a : Fin n → Fin 2 => fun i => 1 - a i) h

end OMA.R_mo_491521_R4_H1_R1

open OMA.S_mo_491521

/-- At the midpoint complement pairs give equal volumes. Below it the weight
reflection outlined in the parent reduction handles both layouts of two marks. -/
theorem OMA.solution : OMA.R_mo_491521_R4.H1 := by
  intro n k d y small cases
  by_cases mid : n = 2 * d + 1
  · exact OMA.R_mo_491521_R4_H1_R1.midpoint_le mid y (fun _ => 1)
  · exact TwoMarkAssembly.two_marks y (by omega) (cases.resolve_left mid)

