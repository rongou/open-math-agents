import OMAStatements.S_mo_106542

open Finset OMA.S_mo_106542

namespace Grid106542

abbrev P (r : ℕ) := Fin (2 ^ r)
abbrev X (r : ℕ) := (Fin r × Fin r) ⊕ P r
abbrev I (r : ℕ) := Fin r × P r

def point {r : ℕ} (v : Bool) (a b : Fin r) : X r :=
  Sum.inl (if v then (b, a) else (a, b))

def block {r : ℕ} (v : Bool) (i : I r) : Finset (X r) :=
  insert (Sum.inr i.2) (univ.image fun b => point v i.1 b)

@[simp] lemma grid_mem {r : ℕ} (v : Bool) (a b : Fin r) (i : I r) :
    point v a b ∈ block v i ↔ a = i.1 := by
  cases v <;> simp [point, block, Prod.mk.injEq, eq_comm]

@[simp] lemma pad_mem {r : ℕ} (v : Bool) (q : P r) (i : I r) :
    Sum.inr q ∈ block v i ↔ q = i.2 := by
  cases v <;> simp [point, block]

lemma width {r : ℕ} (v : Bool) (i : I r) : (block v i).card ≤ r + 1 := by
  have h : Sum.inr i.2 ∉ univ.image (fun b => point v i.1 b) := by
    cases v <;> simp [point]
  rw [block, card_insert_of_notMem h]
  exact Nat.add_le_add_right (card_image_le.trans (by simp)) 1

lemma anti {r : ℕ} (v : Bool) (i j : I r) (h : block v i ⊆ block v j) : i = j := by
  apply Prod.ext
  · exact (grid_mem v i.1 i.1 j).mp (h (by simp))
  · exact (pad_mem v i.2 j).mp (h (by simp))

lemma cover {r : ℕ} (hr : 0 < r) (v : Bool) (x : X r) : ∃ i, x ∈ block v i := by
  let p : P r := ⟨0, by positivity⟩
  rcases x with ⟨a,b⟩ | q
  · cases v
    · exact ⟨(a,p), (grid_mem false a b (a,p)).mpr rfl⟩
    · exact ⟨(b,p), (grid_mem true b a (b,p)).mpr rfl⟩
  · exact ⟨(⟨0,hr⟩,q), by simp⟩

def exampleInstance {r : ℕ} (hr : 0 < r) : CrossInstance (X r) (I r) (I r) (r + 1) where
  rows := block false
  cols := block true
  rowAntichain := anti false
  colAntichain := anti true
  rowWidth := width false
  colWidth := width true
  rowCover := cover hr false
  colCover := cover hr true
  cross i j := ⟨point false i.1 j.1, (grid_mem false i.1 j.1 i).mpr rfl,
    (grid_mem true j.1 i.1 j).mpr rfl⟩

lemma grid_count {r : ℕ} (v : Bool) (a b : Fin r) : count (block v) (point v a b) ≤ 2 ^ r := by
  have h : (univ.filter fun i : I r => point v a b ∈ block v i) =
      (univ : Finset (P r)).image (fun q => (a,q)) := by
    ext i
    rcases i with ⟨c,q⟩
    simp [eq_comm]
  unfold count
  rw [h]
  exact card_image_le.trans (by simp)

lemma pad_count {r : ℕ} (v : Bool) (q : P r) : count (block v) (Sum.inr q) ≤ r := by
  have h : (univ.filter fun i : I r => Sum.inr q ∈ block v i) =
      (univ : Finset (Fin r)).image (fun a => (a,q)) := by
    ext i
    rcases i with ⟨c,p⟩
    simp [eq_comm]
  unfold count
  rw [h]
  exact card_image_le.trans (by simp)

lemma count_bound {r : ℕ} (v : Bool) (x : X r) : count (block v) x ≤ 2 ^ r := by
  rcases x with ⟨a,b⟩ | q
  · cases v
    · exact grid_count false a b
    · exact grid_count true b a
  · exact (pad_count v q).trans Nat.lt_two_pow_self.le

lemma pop_bound {r : ℕ} (hr : 0 < r) (v : Bool) (x : X r) :
    (r + 1) * count (block v) x ≤ 2 * Fintype.card (I r) := by
  have h : r + 1 ≤ 2 * r := by omega
  simpa [Fintype.card_prod, Nat.mul_assoc] using Nat.mul_le_mul h (count_bound v x)

lemma sizes {r : ℕ} (hr : 0 < r) :
    2 ^ (r + 1) ≤ Fintype.card (X r) ^ 2 ∧
    Fintype.card (I r) + Fintype.card (I r) ≤ Fintype.card (X r) ^ 2 := by
  let p := 2 ^ r
  let n := r * r + p
  have hp : r ≤ p := Nat.lt_two_pow_self.le
  have hrr : r ≤ r * r := by
    simpa using Nat.mul_le_mul_left r (show 1 ≤ r by omega)
  have hn : 2 * r ≤ n := by dsimp [n]; omega
  have hpn : p ≤ n := by dsimp [n]; omega
  have h2 : 2 ≤ n := by omega
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  change 2 ^ (r + 1) ≤ n ^ 2 ∧ r * p + r * p ≤ n ^ 2
  rw [pow_succ, pow_two, ← two_mul, ← Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul hpn h2, Nat.mul_le_mul hn hpn⟩

end Grid106542

open Grid106542

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106542.main) := by
  intro h
  obtain ⟨T, hT⟩ := h 2 2 2
  let r := T + 1
  have hr : 0 < r := Nat.succ_pos T
  have ht : T ≤ r + 1 := by dsimp [r]; omega
  obtain ⟨x, hx⟩ := hT (r + 1) ht (X r) (I r) (I r)
    (sizes hr).1 (sizes hr).2 (exampleInstance hr)
  exact hx.elim (not_lt_of_ge (pop_bound hr false x)) (not_lt_of_ge (pop_bound hr true x))
