import OMAStatements.S_mo_84854

open scoped BigOperators
open OMA.S_mo_84854

namespace OMA_Helpers

abbrev Flow (V : Type) := Fin 3 → V → V → ℝ

noncomputable def spike {V : Type} [DecidableEq V] (u : V) (x : V) : ℝ :=
  if x = u then 1 else 0

noncomputable def arc {V : Type} [DecidableEq V] (i : Fin 3) (u v : V) : Flow V :=
  fun j x y => spike i j * spike u x * spike v y

noncomputable def divergence {V : Type} [Fintype V] (i : Fin 3) : Flow V →ₗ[ℝ] V → ℝ where
  toFun f x := (∑ y, f i x y) - ∑ y, f i y x
  map_add' f g := by ext x; simp [Finset.sum_add_distrib]; ring
  map_smul' r f := by ext x; simp [Finset.mul_sum, mul_sub]

noncomputable def load {V : Type} : Flow V →ₗ[ℝ] V → V → ℝ where
  toFun f x y := ∑ i, (f i x y + f i y x)
  map_add' f g := by ext x y; simp [← Finset.sum_add_distrib]; congr 1; ext i; ring
  map_smul' r f := by ext x y; simp [Finset.mul_sum, mul_add]

noncomputable def charge {V : Type} [Fintype V] (w : V → V → ℝ) :
    (V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun c := (∑ x, ∑ y, w x y * c x y) / 2
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' r f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ r, ← Finset.mul_sum]
    ring

@[simp] theorem div_arc {V : Type} [Fintype V] [DecidableEq V]
    (i j : Fin 3) (u v x : V) :
    divergence i (arc j u v) x = spike j i * (spike u x - spike v x) := by
  simp [divergence, arc, spike, mul_sub, ← Finset.mul_sum, mul_assoc,
    mul_left_comm, mul_comm, Finset.sum_ite_eq', Finset.sum_ite_eq]

@[simp] theorem load_arc {V : Type} [DecidableEq V] (i : Fin 3) (u v x y : V) :
    load (arc i u v) x y = spike u x * spike v y + spike u y * spike v x := by
  simp [load, arc, spike, Finset.sum_add_distrib, ite_mul]

@[simp] theorem charge_arc {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (hw : ∀ x y, w x y = w y x) (i : Fin 3) (u v : V) :
    charge w (load (arc i u v)) = w u v := by
  change (∑ x, ∑ y, w x y * load (arc i u v) x y) / 2 = _
  simp [spike, mul_add, mul_ite, Finset.sum_add_distrib, hw v u]

theorem arc_nonneg {V : Type} [DecidableEq V] (i : Fin 3) (u v : V) : 0 ≤ arc i u v := by
  intro j x y
  simp only [arc, spike]
  split <;> split <;> split <;> norm_num

theorem potential {V : Type} [Fintype V] [DecidableEq V]
    (s t : Fin 3 → V) (R : Fin 3 → ℝ) (c w : V → V → ℝ)
    (p : Fin 3 → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (hw0 : ∀ x y, 0 ≤ w x y) (hp : ∀ i x y, p i x - p i y ≤ w x y)
    (f : Flow V) (hf : 0 ≤ f) (hc : load f ≤ c)
    (hd : ∀ i x, divergence i f x = R i * (spike (s i) x - spike (t i) x)) :
    ∑ i, (p i (s i) - p i (t i)) * R i ≤ charge w c := by
  have he (i : Fin 3) :
      (p i (s i) - p i (t i)) * R i =
        ∑ x, ∑ y, (p i x - p i y) * f i x y := by
    have hh : ∑ x, p i x * divergence i f x =
        (p i (s i) - p i (t i)) * R i := by
      simp only [hd, mul_sub, Finset.sum_sub_distrib]
      simp [spike, mul_ite, mul_comm, mul_sub]
    rw [← hh]
    simp only [divergence, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, sub_mul,
      Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  have hsym (i : Fin 3) :
      (∑ x, ∑ y, w x y * f i y x) = ∑ x, ∑ y, w x y * f i x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hw y x]
  calc
    _ = ∑ i, ∑ x, ∑ y, (p i x - p i y) * f i x y := Finset.sum_congr rfl fun i _ => he i
    _ ≤ ∑ i, ∑ x, ∑ y, w x y * f i x y :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hp i x y) (hf i x y)
    _ = charge w (load f) := by
      change _ = (∑ x, ∑ y, w x y * (∑ i, (f i x y + f i y x))) / 2
      simp only [Finset.mul_sum, mul_add]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V))
        (t := (Finset.univ : Finset (Fin 3)))]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_add_distrib, hsym]
      ring
    _ ≤ charge w c :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hc x y) (hw0 x y)) (by norm_num)


abbrev Vert (n : ℕ) := Fin 6 ⊕ Σ k : Fin n, Fin (k.val + 2) ⊕ Fin (k.val + 1)

def tl {n : ℕ} : Vert n := .inl 0
def tr {n : ℕ} : Vert n := .inl 1
def bl {n : ℕ} : Vert n := .inl 2
def br {n : ℕ} : Vert n := .inl 3
def aa {n : ℕ} : Vert n := .inl 4
def bb {n : ℕ} : Vert n := .inl 5

def src {n : ℕ} : Fin 3 → Vert n := ![bl, tl, aa]
def dst {n : ℕ} : Fin 3 → Vert n := ![tr, br, bb]

def L {n : ℕ} (k : Fin n) (j : Fin (k.val + 2)) : Vert n :=
  if j = 0 then aa else if j = Fin.last (k.val + 1) then bb else .inr ⟨k, .inl j⟩

def U {n : ℕ} (k : Fin n) (j : Fin (k.val + 1)) : Vert n := .inr ⟨k, .inr j⟩

noncomputable def M {n : ℕ} (k : Fin n) : ℝ := 2 * (k.val + 1 : ℕ)

@[simp] theorem L_zero {n : ℕ} (k : Fin n) : L k 0 = aa := by simp [L]

@[simp] theorem L_last {n : ℕ} (k : Fin n) : L k (Fin.last (k.val + 1)) = bb := by
  have h : Fin.last (k.val + 1) ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    simp at this
  simp [L, h]

noncomputable def route {V : Type} [DecidableEq V] (i : Fin 3) (a b c d : V) : Flow V :=
  arc i a b + arc i b c + arc i c d

@[simp] theorem div_route {V : Type} [Fintype V] [DecidableEq V]
    (i j : Fin 3) (a b c d x : V) :
    divergence i (route j a b c d) x = spike j i * (spike a x - spike d x) := by
  simp only [route, map_add, Pi.add_apply, div_arc]
  ring

noncomputable def across {n : ℕ} (l r : Vert n) : Flow (Vert n) :=
  route 0 bl l r tr + route 1 tl l r br

noncomputable def leftRoute {n : ℕ} (l : Vert n) : Flow (Vert n) :=
  route 0 bl l tl tr + route 1 tl l bl br

noncomputable def rightRoute {n : ℕ} (r : Vert n) : Flow (Vert n) :=
  route 0 bl br r tr + route 1 tl tr r br

noncomputable def endRoute {n : ℕ} : Flow (Vert n) :=
  arc 2 aa tl + arc 2 tl bb + arc 2 aa bl + arc 2 bl bb

noncomputable def bypass {n : ℕ} : Flow (Vert n) := arc 2 tl tr + arc 2 bl br

noncomputable def lowPair {n : ℕ} (l r l' : Vert n) : Flow (Vert n) :=
  (2 : ℝ) • (across l r + across l' r)

noncomputable def highPair {n : ℕ} (l r l' : Vert n) : Flow (Vert n) :=
  leftRoute l + rightRoute r + leftRoute l' + rightRoute r + (4 : ℝ) • (arc 2 l r + arc 2 r l')

noncomputable def low {n : ℕ} (k : Fin n) : Flow (Vert n) :=
  (∑ j : Fin (k.val + 1), lowPair (L k j.castSucc) (U k j) (L k j.succ)) +
    M k • (leftRoute aa + leftRoute bb)

noncomputable def high {n : ℕ} (k : Fin n) : Flow (Vert n) :=
  (∑ j : Fin (k.val + 1), highPair (L k j.castSucc) (U k j) (L k j.succ)) +
    (2 * M k) • endRoute

theorem M_pos {n : ℕ} (k : Fin n) : 0 < M k := by unfold M; positivity

theorem pair_load {n : ℕ} (l r l' : Vert n) :
    load (highPair l r l') = load (lowPair l r l') + (4 : ℝ) • load (bypass (n := n)) := by
  ext x y
  simp only [highPair, lowPair, across, leftRoute, rightRoute, route, bypass, map_add, map_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, load_arc]
  ring

theorem end_load {n : ℕ} :
    load (leftRoute (aa : Vert n) + leftRoute bb) =
      (2 : ℝ) • (load endRoute + load bypass) := by
  ext x y
  simp only [leftRoute, endRoute, bypass, route, map_add, map_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, load_arc]
  ring

theorem same_load {n : ℕ} (k : Fin n) : load (high k) = load (low k) := by
  rw [high, low, map_add, map_add, map_smul, map_smul, end_load, map_sum, map_sum]
  ext x y
  simp [pair_load, Finset.sum_add_distrib, nsmul_eq_mul, M]
  ring

theorem nonneg_low {n : ℕ} (k : Fin n) : 0 ≤ low k := by
  intro i x y
  simp only [low, lowPair, across, leftRoute, route, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have h (j : Fin 3) (u v : Vert n) : 0 ≤ arc j u v i x y := arc_nonneg j u v i x y
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro j hj
    apply_rules [add_nonneg, mul_nonneg, h] <;> norm_num <;> apply_rules [add_nonneg, h]
  · apply mul_nonneg
    · positivity [M_pos k]
    · apply_rules [add_nonneg, h]

theorem nonneg_high {n : ℕ} (k : Fin n) : 0 ≤ high k := by
  intro i x y
  simp only [high, highPair, leftRoute, rightRoute, endRoute, route, Finset.sum_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h (j : Fin 3) (u v : Vert n) : 0 ≤ arc j u v i x y := arc_nonneg j u v i x y
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro j hj
    apply_rules [add_nonneg, mul_nonneg, h] <;> norm_num <;> apply_rules [add_nonneg, h]
  · apply mul_nonneg
    · positivity [M_pos k]
    · apply_rules [add_nonneg, h]

theorem telescope {d : ℕ} (g : Fin (d + 1) → ℝ) :
    (∑ j : Fin d, (g j.castSucc - g j.succ)) = g 0 - g (Fin.last d) := by
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ g).symm.trans (Fin.sum_univ_castSucc g)
  linarith

noncomputable def lowRate {n : ℕ} (k : Fin n) : Fin 3 → ℝ := ![4 * M k, 4 * M k, 0]
noncomputable def highRate {n : ℕ} (k : Fin n) : Fin 3 → ℝ :=
  ![2 * M k, 2 * M k, 4 * (M k + 1)]

theorem div_low {n : ℕ} (k : Fin n) (i : Fin 3) (x : Vert n) :
    divergence i (low k) x = lowRate k i * (spike (src i) x - spike (dst i) x) := by
  fin_cases i <;>
    simp [low, lowPair, across, leftRoute, lowRate, src, dst, map_sum, spike,
      Finset.sum_apply, Finset.sum_add_distrib, M] <;> ring_nf <;> rfl

theorem div_high {n : ℕ} (k : Fin n) (i : Fin 3) (x : Vert n) :
    divergence i (high k) x = highRate k i * (spike (src i) x - spike (dst i) x) := by
  have h : (∑ j : Fin (k.val + 1), (spike (L k j.castSucc) x - spike (L k j.succ) x)) =
      spike aa x - spike bb x := by simpa using telescope (fun j => spike (L k j) x)
  fin_cases i
  · simp [high, highPair, leftRoute, rightRoute, endRoute, highRate, src, dst, map_sum,
      Finset.sum_apply, M, spike] <;> ring_nf <;> rfl
  · simp [high, highPair, leftRoute, rightRoute, endRoute, highRate, src, dst, map_sum,
      Finset.sum_apply, M, spike] <;> ring_nf <;> rfl
  · change divergence (2 : Fin 3) (high k) x = 4 * (M k + 1) * (spike aa x - spike bb x)
    have zero0 : spike (0 : Fin 3) 2 = 0 := if_neg (by decide)
    have zero1 : spike (1 : Fin 3) 2 = 0 := if_neg (by decide)
    have one2 : spike (2 : Fin 3) 2 = 1 := by simp [spike]
    have hp (l r l' : Vert n) :
        divergence 2 (highPair l r l') x = 4 * (spike l x - spike l' x) := by
      simp only [highPair, leftRoute, rightRoute, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, div_route, div_arc, zero0, zero1, one2]
      ring
    simp only [high, map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, hp, ← Finset.mul_sum,
      h, Pi.smul_apply, smul_eq_mul, endRoute, div_arc, one2]
    change _ = (4 * (M k + 1)) * (spike aa x - spike bb x)
    ring


noncomputable def leftPoint (q y : ℝ) : Fin 3 → ℝ := ![q / 2 + 1, q / 2 + 1, y]
noncomputable def rightPoint (q y : ℝ) : Fin 3 → ℝ := ![q / 2, q / 2, y]

noncomputable def coord {n : ℕ} (q : ℝ) : Vert n → Fin 3 → ℝ
  | .inl a => ![![1, q + 1, q / 2], ![0, q, q / 2], ![q + 1, 1, q / 2],
      ![q, 0, q / 2], leftPoint q q, leftPoint q 0] a
  | .inr ⟨k, .inl j⟩ => leftPoint q (q - 2 * j.val * (q / M k))
  | .inr ⟨k, .inr j⟩ => rightPoint q (q - (2 * j.val + 1) * (q / M k))

theorem coord_L {n : ℕ} (q : ℝ) (k : Fin n) (j : Fin (k.val + 2)) :
    coord q (L k j) = leftPoint q (q - 2 * j.val * (q / M k)) := by
  by_cases h : j = 0
  · subst j
    simp [coord, aa]
  by_cases h' : j = Fin.last (k.val + 1)
  · subst j
    have hm := ne_of_gt (M_pos k)
    have he : q - 2 * ((k.val + 1 : ℕ) : ℝ) * (q / M k) = 0 := by
      change q - M k * (q / M k) = 0
      field_simp
      ring
    rw [L_last]
    change leftPoint q 0 = _
    rw [show (Fin.last (k.val + 1)).val = k.val + 1 by rfl, he]
  · simp [L, h, h', coord]

noncomputable def weight {n : ℕ} (q : ℝ) (x y : Vert n) : ℝ :=
  max |coord q x 0 - coord q y 0|
    (max |coord q x 1 - coord q y 1| |coord q x 2 - coord q y 2|)

theorem weight_sym {n : ℕ} (q : ℝ) (x y : Vert n) : weight q x y = weight q y x := by
  unfold weight
  rw [abs_sub_comm (coord q x 0), abs_sub_comm (coord q x 1), abs_sub_comm (coord q x 2)]

theorem weight_dom {n : ℕ} (q : ℝ) (i : Fin 3) (x y : Vert n) :
    coord q x i - coord q y i ≤ weight q x y := by
  apply (le_abs_self _).trans
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem range_coordinate {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (k : Fin n) (d : ℝ)
    (hd : 0 ≤ d) (hd' : d ≤ M k) : 0 ≤ q - d * (q / M k) ∧ q - d * (q / M k) ≤ q := by
  have hn := div_nonneg hq (M_pos k).le
  have he : M k * (q / M k) = q := by field_simp [ne_of_gt (M_pos k)]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hd' hn]
  · linarith [mul_nonneg hd hn]

theorem range_left {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (k : Fin n) (j : Fin (k.val + 2)) :
    0 ≤ q - 2 * j.val * (q / M k) ∧ q - 2 * j.val * (q / M k) ≤ q := by
  apply range_coordinate q hq k _ (by positivity)
  have h : j.val ≤ k.val + 1 := by omega
  unfold M
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)

theorem range_right {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (k : Fin n) (j : Fin (k.val + 1)) :
    0 ≤ q - (2 * j.val + 1) * (q / M k) ∧ q - (2 * j.val + 1) * (q / M k) ≤ q := by
  apply range_coordinate q hq k _ (by positivity)
  have h : 2 * j.val + 1 ≤ 2 * (k.val + 1) := by omega
  unfold M
  exact_mod_cast h

theorem arm {q y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ q) :
    |q / 2 - y| ≤ q / 2 := abs_le.mpr ⟨by linarith, by linarith⟩

theorem left_weights {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (k : Fin n) (j : Fin (k.val + 2)) :
    weight q bl (L k j) = q / 2 ∧ weight q tl (L k j) = q / 2 := by
  obtain ⟨h, h'⟩ := range_left q hq k j
  have hw := arm h h'
  let y := q - 2 * j.val * (q / M k)
  simp only [weight, coord_L]
  have hplus : |q + 1 - (q / 2 + 1)| = q / 2 := by
    rw [show q + 1 - (q / 2 + 1) = q / 2 by ring, abs_of_nonneg (by positivity)]
  have hminus : |1 - (q / 2 + 1)| = q / 2 := by
    rw [show 1 - (q / 2 + 1) = -(q / 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
  constructor
  · change max |q + 1 - (q / 2 + 1)| (max |1 - (q / 2 + 1)| |q / 2 - y|) = q / 2
    rw [hplus, hminus, max_eq_left hw, max_self]
  · change max |1 - (q / 2 + 1)| (max |q + 1 - (q / 2 + 1)| |q / 2 - y|) = q / 2
    rw [hplus, hminus, max_eq_left hw, max_self]

theorem right_weights {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (k : Fin n) (j : Fin (k.val + 1)) :
    weight q br (U k j) = q / 2 ∧ weight q tr (U k j) = q / 2 := by
  obtain ⟨h, h'⟩ := range_right q hq k j
  have hw := arm h h'
  let y := q - (2 * j.val + 1) * (q / M k)
  have hplus : |q - q / 2| = q / 2 := by
    rw [show q - q / 2 = q / 2 by ring, abs_of_nonneg (by positivity)]
  have hminus : |0 - q / 2| = q / 2 := by
    rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  constructor
  · change max |q - q / 2| (max |0 - q / 2| |q / 2 - y|) = q / 2
    rw [hplus, hminus, max_eq_left hw, max_self]
  · change max |0 - q / 2| (max |q - q / 2| |q / 2 - y|) = q / 2
    rw [hplus, hminus, max_eq_left hw, max_self]

theorem bypass_weights {n : ℕ} (q : ℝ) :
    weight q (tl : Vert n) tr = 1 ∧ weight q (bl : Vert n) br = 1 := by
  constructor
  · change max |1 - 0| (max |q + 1 - q| |q / 2 - q / 2|) = 1
    norm_num
  · change max |q + 1 - q| (max |1 - 0| |q / 2 - q / 2|) = 1
    norm_num

theorem spine_weights {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (k : Fin n) (j : Fin (k.val + 1)) :
    weight q (L k j.castSucc) (U k j) = max 1 (q / M k) ∧
    weight q (L k j.succ) (U k j) = max 1 (q / M k) := by
  have hn : 0 ≤ q / M k := div_nonneg hq (M_pos k).le
  have h (v : Fin (k.val + 2)) : weight q (L k v) (U k j) =
      max 1 |q - 2 * v.val * (q / M k) - (q - (2 * j.val + 1) * (q / M k))| := by
    simp only [weight, coord_L]
    change max |q / 2 + 1 - q / 2| (max |q / 2 + 1 - q / 2|
      |q - 2 * v.val * (q / M k) - (q - (2 * j.val + 1) * (q / M k))|) = _
    rw [show q / 2 + 1 - q / 2 = 1 by ring, abs_one, ← max_assoc, max_self]
  constructor
  · rw [h]
    change max 1 |q - 2 * (j.val : ℝ) * (q / M k) -
      (q - (2 * (j.val : ℝ) + 1) * (q / M k))| = _
    rw [show q - 2 * (j.val : ℝ) * (q / M k) -
      (q - (2 * (j.val : ℝ) + 1) * (q / M k)) = q / M k by ring, abs_of_nonneg hn]
  · rw [h]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [show q - 2 * ((j.val : ℝ) + 1) * (q / M k) -
      (q - (2 * (j.val : ℝ) + 1) * (q / M k)) = -(q / M k) by ring, abs_neg, abs_of_nonneg hn]


noncomputable def score (q : ℝ) (R : Fin 3 → ℝ) : ℝ :=
  (q + 1) * (R 0 + R 1) + q * R 2

theorem cost_low {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (k : Fin n) :
    charge (weight q) (load (low k)) =
      4 * M k * (q + max 1 (q / M k)) + 4 * M k * (q + 1) := by
  obtain ⟨hb₀, hb₁⟩ := bypass_weights (n := n) q
  have hl (j : Fin (k.val + 2)) :
      weight q bl (L k j) = q / 2 ∧ weight q tl (L k j) = q / 2 ∧
      weight q (L k j) bl = q / 2 ∧ weight q (L k j) tl = q / 2 := by
    obtain ⟨a, b⟩ := left_weights q hq k j
    exact ⟨a, b, (weight_sym _ _ _).trans a, (weight_sym _ _ _).trans b⟩
  have hp (j : Fin (k.val + 1)) :
      charge (weight q) (load (lowPair (L k j.castSucc) (U k j) (L k j.succ))) =
        8 * (q + max 1 (q / M k)) := by
    have hr := right_weights q hq k j
    have hs := spine_weights q hq k j
    have hbr : weight q (U k j) br = q / 2 := (weight_sym _ _ _).trans hr.1
    have htr : weight q (U k j) tr = q / 2 := (weight_sym _ _ _).trans hr.2
    simp only [lowPair, across, route, map_add, map_smul, smul_eq_mul, charge_arc _ (weight_sym q),
      (hl j.castSucc).1, (hl j.castSucc).2.1, (hl j.succ).1, (hl j.succ).2.1, hbr, htr, hs.1, hs.2]
    ring
  have he (j : Fin (k.val + 2)) :
      charge (weight q) (load (leftRoute (L k j))) = 2 * (q + 1) := by
    obtain ⟨a, b, c, d⟩ := hl j
    simp only [leftRoute, route, map_add, charge_arc _ (weight_sym q), a, b, c, d, hb₀, hb₁]
    ring
  have ha := he 0
  have hb := he (Fin.last (k.val + 1))
  rw [L_zero] at ha
  rw [L_last] at hb
  simp [low, map_sum, hp, ha, hb, M]
  ring

theorem cost_switch {n : ℕ} (q : ℝ) (hq : 0 ≤ q) (k : Fin n) (b : Bool)
    (h : if b then M k ≤ q else q ≤ M k) :
    charge (weight q) (load (low k)) =
      score q (if b then highRate k else lowRate k) := by
  rw [cost_low q hq]
  cases b
  · have hh : q / M k ≤ 1 := (div_le_iff₀ (M_pos k)).2 (by simpa using h)
    rw [max_eq_left hh]
    change _ = (q + 1) * (4 * M k + 4 * M k) + q * 0
    ring
  · have hh : 1 ≤ q / M k := (le_div_iff₀ (M_pos k)).2 (by simpa using h)
    rw [max_eq_right hh]
    change _ = (q + 1) * (2 * M k + 2 * M k) + q * (4 * (M k + 1))
    have he : M k * (q / M k) = q := by field_simp [ne_of_gt (M_pos k)]
    linear_combination 4 * he

noncomputable def capacity (n : ℕ) : Vert n → Vert n → ℝ := ∑ k : Fin n, load (low k)
noncomputable def rates {n : ℕ} (b : Fin n → Bool) : Fin 3 → ℝ :=
  ∑ k, if b k then highRate k else lowRate k

theorem rates_nonneg {n : ℕ} (b : Fin n → Bool) (i : Fin 3) : 0 ≤ rates b i := by
  simp only [rates, Finset.sum_apply]
  apply Finset.sum_nonneg
  intro k _
  have := M_pos k
  split <;> fin_cases i
  all_goals first | exact mul_nonneg (by norm_num) (le_of_lt (M_pos k)) |
    exact mul_nonneg (by norm_num) (by linarith : 0 ≤ M k + 1) | exact le_rfl

theorem capacity_sym (n : ℕ) (u v : Vert n) : capacity n u v = capacity n v u := by
  simp only [capacity, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ i, (low k i u v + low k i v u)) = _
  simp [load, add_comm]

theorem capacity_nonneg (n : ℕ) (u v : Vert n) : 0 ≤ capacity n u v := by
  simp only [capacity, Finset.sum_apply]
  apply Finset.sum_nonneg
  intro k _
  change 0 ≤ ∑ i, (low k i u v + low k i v u)
  exact Finset.sum_nonneg fun i _ => add_nonneg (nonneg_low k i u v) (nonneg_low k i v u)

theorem flow_rates {n : ℕ} (b : Fin n → Bool) :
    ∃ f : Flow (Vert n), 0 ≤ f ∧ load f ≤ capacity n ∧
      ∀ i x, divergence i f x = rates b i * (spike (src i) x - spike (dst i) x) := by
  refine ⟨∑ k, if b k then high k else low k, ?_, ?_, ?_⟩
  · intro i u v
    simp only [Finset.sum_apply]
    apply Finset.sum_nonneg
    intro k _
    split <;> first | exact nonneg_high k i u v | exact nonneg_low k i u v
  · apply le_of_eq
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp [same_load]
  · intro i x
    simp only [map_sum, Finset.sum_apply, rates, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp [div_high, div_low]

def switches {n : ℕ} (k : Fin n) (b : Bool) (j : Fin n) : Bool :=
  if j = k then b else decide (j < k)

theorem cast_M_le {n : ℕ} {j k : Fin n} (h : j ≤ k) : M j ≤ M k := by
  have hh : j.val ≤ k.val := h
  unfold M
  gcongr

theorem score_eq {n : ℕ} (k : Fin n) (b : Bool) :
    score (M k) (rates (switches k b)) = charge (weight (M k)) (capacity n) := by
  have he (j : Fin n) : if switches k b j then M j ≤ M k else M k ≤ M j := by
    unfold switches
    by_cases h : j = k
    · subst j
      cases b <;> simp
    · by_cases hh : j < k
      · simp [h, hh, cast_M_le hh.le]
      · simp [h, hh, cast_M_le (le_of_not_gt hh)]
  simp only [capacity, rates, map_sum, score, Finset.sum_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (cost_switch (M k) (M_pos k).le j (switches k b j) (he j)).symm

theorem rate_delta {n : ℕ} (k : Fin n) (i : Fin 3) :
    rates (switches k true) i - rates (switches k false) i =
      highRate k i - lowRate k i := by
  simp only [rates, Finset.sum_apply, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · simp [switches]
  · intro j _ hj
    simp [switches, hj]
  · simp


theorem terminals_ne {n : ℕ} (i : Fin 3) : (src i : Vert n) ≠ dst i := by
  fin_cases i
  · exact fun h => (by decide : (2 : Fin 6) ≠ 1) (Sum.inl.inj h)
  · exact fun h => (by decide : (0 : Fin 6) ≠ 3) (Sum.inl.inj h)
  · exact fun h => (by decide : (4 : Fin 6) ≠ 5) (Sum.inl.inj h)

theorem spike_balance {V : Type} [DecidableEq V] (r : ℝ) {a b : V} (h : a ≠ b) (x : V) :
    r * (spike a x - spike b x) = if x = a then r else if x = b then -r else 0 := by
  by_cases ha : x = a
  · subst x
    simp [spike, h]
  · by_cases hb : x = b <;> simp [spike, ha, hb, Ne.symm h]

theorem transport {n m : ℕ} (e : Vert n ≃ Fin m) (R : Fin 3 → ℝ) :
    InFlowRegion (fun u v => capacity n (e.symm u) (e.symm v))
        (fun i => e (src i)) (fun i => e (dst i)) R ↔
      (∀ i, 0 ≤ R i) ∧ ∃ f : Flow (Vert n), 0 ≤ f ∧ load f ≤ capacity n ∧
        ∀ i x, divergence i f x = R i * (spike (src i) x - spike (dst i) x) := by
  constructor
  · rintro ⟨hR, f, hf, hc, hd⟩
    refine ⟨hR, fun i u v => f i (e u) (e v), fun i u v => hf i (e u) (e v), ?_, ?_⟩
    · intro u v
      simpa [load] using hc (e u) (e v)
    · intro i x
      rw [spike_balance _ (terminals_ne i)]
      change (∑ y, f i (e x) (e y)) - (∑ y, f i (e y) (e x)) = _
      rw [e.sum_comp (f i (e x)), e.sum_comp (fun z => f i z (e x))]
      simpa using hd i (e x)
  · rintro ⟨hR, f, hf, hc, hd⟩
    refine ⟨hR, fun i u v => f i (e.symm u) (e.symm v), fun i u v => hf i _ _, ?_, ?_⟩
    · intro u v
      exact hc (e.symm u) (e.symm v)
    · intro i x
      rw [e.symm.sum_comp (f i (e.symm x)), e.symm.sum_comp (fun z => f i z (e.symm x))]
      have h := hd i (e.symm x)
      rw [spike_balance _ (terminals_ne i)] at h
      simpa [divergence, e.symm_apply_eq] using h

theorem score_bound {n : ℕ} (k : Fin n) (R : Fin 3 → ℝ)
    (f : Flow (Vert n)) (hf : 0 ≤ f) (hc : load f ≤ capacity n)
    (hd : ∀ i x, divergence i f x = R i * (spike (src i) x - spike (dst i) x)) :
    score (M k) R ≤ charge (weight (M k)) (capacity n) := by
  have he : (∑ i, (coord (M k) (src (n := n) i) i - coord (M k) (dst (n := n) i) i) * R i) = score (M k) R := by
    rw [Fin.sum_univ_three]
    change (M k + 1 - 0) * R 0 + (M k + 1 - 0) * R 1 + (M k - 0) * R 2 = _
    unfold score
    ring
  rw [← he]
  exact potential src dst R (capacity n) (weight (M k)) (fun i x => coord (M k) x i)
    (weight_sym _) (fun x y => (abs_nonneg _).trans (le_max_left _ _)) (weight_dom _) f hf hc hd

theorem finite_row {N : ℕ} (a z b : Fin N → ℝ) (hz : ∀ j, z j ≤ b j)
    (ho : ∀ ε : ℝ, 0 < ε → ∃ j, b j < z j + ε * a j) :
    ∃ j, z j = b j ∧ 0 < a j := by
  by_contra h
  have hj (j : Fin N) : ∃ d : ℝ, 0 < d ∧ ∀ ε, 0 ≤ ε → ε ≤ d → z j + ε * a j ≤ b j := by
    by_cases ha : 0 < a j
    · have hlt : z j < b j := lt_of_le_of_ne (hz j) (fun he => h ⟨j, he, ha⟩)
      refine ⟨(b j - z j) / a j, div_pos (sub_pos.mpr hlt) ha, ?_⟩
      intro ε _ hε
      linarith [(le_div_iff₀ ha).mp hε]
    · refine ⟨1, by norm_num, ?_⟩
      intro ε hε _
      linarith [mul_nonpos_of_nonneg_of_nonpos hε (le_of_not_gt ha), hz j]
  have hs (s : Finset (Fin N)) :
      ∃ d : ℝ, 0 < d ∧ ∀ j ∈ s, ∀ ε, 0 ≤ ε → ε ≤ d → z j + ε * a j ≤ b j := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | insert j s _ ih =>
      obtain ⟨d, hd, hds⟩ := ih
      obtain ⟨d', hd', hdj⟩ := hj j
      refine ⟨min d d', lt_min hd hd', ?_⟩
      intro i hi ε hε hle
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hdj ε hε (hle.trans (min_le_right _ _))
      · exact hds i hi ε hε (hle.trans (min_le_left _ _))
  obtain ⟨ε, hε, hall⟩ := hs Finset.univ
  obtain ⟨j, hlt⟩ := ho ε hε
  exact (not_lt_of_ge (hall j (Finset.mem_univ j) ε hε.le le_rfl)) hlt

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_84854.main := by
  classical
  intro N
  let n := N + 1
  let m := Fintype.card (Vert n)
  let e : Vert n ≃ Fin m := Fintype.equivFin _
  let c (u v : Fin m) := capacity n (e.symm u) (e.symm v)
  let s (i : Fin 3) := e (src i)
  let t (i : Fin 3) := e (dst i)
  refine ⟨m, c, s, t, fun u v => capacity_sym _ _ _, fun u v => capacity_nonneg _ _ _,
    fun i h => terminals_ne i (e.injective h), ?_⟩
  rintro ⟨a, b, hab⟩
  have feasible (d : Fin n → Bool) : InFlowRegion c s t (rates d) :=
    (transport e _).2 ⟨rates_nonneg d, flow_rates d⟩
  have bound (k : Fin n) (R : Fin 3 → ℝ) (h : InFlowRegion c s t R) :
      score (M k) R ≤ charge (weight (M k)) (capacity n) := by
    obtain ⟨_, f, hf, hc, hd⟩ := (transport e R).1 h
    exact score_bound k R f hf hc hd
  have rows (k : Fin n) : ∃ j : Fin N,
      0 < a j 2 ∧ M k * (a j 0 + a j 1 - 2 * a j 2) = 2 * a j 2 := by
    let P := rates (switches k false)
    let Q := rates (switches k true)
    let z (j : Fin N) := ((∑ i, a j i * P i) + (∑ i, a j i * Q i)) / 2
    have hP := (hab P).mp (feasible (switches k false))
    have hQ := (hab Q).mp (feasible (switches k true))
    have hP' : score (M k) P = charge (weight (M k)) (capacity n) := score_eq k false
    have hQ' : score (M k) Q = charge (weight (M k)) (capacity n) := score_eq k true
    have hz (j : Fin N) : z j ≤ b j := by dsimp [z]; linarith [hP j, hQ j]
    have ho (ε : ℝ) (hε : 0 < ε) : ∃ j, b j < z j + ε * a j 2 := by
      let R (i : Fin 3) := (P i + Q i) / 2 + if i = 2 then ε else 0
      have h0 : R 0 = (P 0 + Q 0) / 2 := by
        simp [R, show (0 : Fin 3) ≠ 2 by decide]
      have h1 : R 1 = (P 1 + Q 1) / 2 := by
        simp [R, show (1 : Fin 3) ≠ 2 by decide]
      have h2 : R 2 = (P 2 + Q 2) / 2 + ε := by simp [R]
      have hh : score (M k) R = (score (M k) P + score (M k) Q) / 2 + M k * ε := by
        unfold score
        rw [h0, h1, h2]
        ring
      by_contra! h
      have hR : InFlowRegion c s t R := (hab R).mpr fun j => by
        have he : (∑ i, a j i * R i) = z j + ε * a j 2 := by
          simp only [z, Fin.sum_univ_three]
          rw [h0, h1, h2]
          ring
        rw [he]
        exact h j
      linarith [bound k R hR, mul_pos (M_pos k) hε]
    obtain ⟨j, hj, hpos⟩ := finite_row (fun j => a j 2) z b hz ho
    have he : (∑ i, a j i * Q i) = ∑ i, a j i * P i := by
      dsimp [z] at hj
      linarith [hP j, hQ j]
    have he' : (∑ i, a j i * (Q i - P i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, he, sub_self]
    have h0 : Q 0 - P 0 = -(2 * M k) := by
      change rates (switches k true) 0 - rates (switches k false) 0 = _
      rw [rate_delta]
      change 2 * M k - 4 * M k = _
      ring
    have h1 : Q 1 - P 1 = -(2 * M k) := by
      change rates (switches k true) 1 - rates (switches k false) 1 = _
      rw [rate_delta]
      change 2 * M k - 4 * M k = _
      ring
    have h2 : Q 2 - P 2 = 4 * (M k + 1) := by
      change rates (switches k true) 2 - rates (switches k false) 2 = _
      rw [rate_delta]
      change 4 * (M k + 1) - 0 = _
      ring
    rw [Fin.sum_univ_three, h0, h1, h2] at he'
    exact ⟨j, hpos, by linear_combination -he' / 2⟩
  choose j hj using rows
  have hinj : Function.Injective j := by
    intro k l ekl
    have hk := (hj k).2
    have hl := (hj l).2
    rw [← ekl] at hl
    have hne : a (j k) 0 + a (j k) 1 - 2 * a (j k) 2 ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hk
      linarith [(hj k).1]
    have he : M k = M l := mul_right_cancel₀ hne (hk.trans hl.symm)
    apply Fin.ext
    unfold M at he
    have hh : (k.val : ℝ) = (l.val : ℝ) := by push_cast at he; linarith
    exact_mod_cast hh
  have hc := Fintype.card_le_of_injective j hinj
  simp [n] at hc
