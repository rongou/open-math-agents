import OMAStatements.S_oeis_a296615

-- Problem: A296615: Lexicographically earliest sequence of distinct positive terms such that, for any n > 0, a(n) XOR a(n+1) is a cube.
-- Upstream: formal-conjectures statements/oeis-a296615.lean:0 (declaration OMA.S_oeis_a296615.main)
-- Credit: @wzwzwz9394
-- uses note #586477
-- The separated-cubes count in "holes" develops the argument in note #586477
-- on this problem (related reduction PR #136546).

/-!
A missing vertex forces many holes at larger scales. Conversely, most visited points of
each high block must have all their cube-XOR neighbors in the low block visited. An
exception can be charged to the next point, and distinct exceptions have distinct charges.

We prove a uniform bound for generating the low bits by XORs of cubes in a prescribed
high block. The top bits use a subinterval of cube roots. The low bits use invertibility
of cubing on odd residues. Three successive binary differences isolate each middle bit.

The Plünnecke–Ruzsa inequality then contracts the density of visited points. Starting at
a scale with many holes, we first amplify the ratio of holes to visited points, then get
geometric decay faster than is possible at the first exit of each block.
-/

/-! ## Finite blocks and their two key properties -/

namespace CubeWalk
open Finset
noncomputable def pool (V : Set ℕ) (r : ℕ) : Finset ℕ := by
  classical
  exact (range (2^r)).filter (· ∈ V)

def Charges (V : Set ℕ) : Prop :=
  ∀ r : ℕ, ∃ E : Finset ℕ, E.card ≤ (pool V r).card ∧
    ∀ x ∈ V, x ∉ E → ∀ j : ℕ, x ^^^ (j^3) < 2^r → x ^^^ (j^3) ∈ V

def Spans (r s t : ℕ) : Prop :=
  ∀ g z : ℕ, 1 ≤ g → g < 2^s → z < 2^r →
    ∃ l : List ℕ, l.length = t ∧
    (∀ x ∈ l, ∃ j : ℕ, j^3 = g * 2^r + x ∧ x < 2^r) ∧ l.foldr Nat.xor 0 = z
end CubeWalk

/-! ## Greedy choices, exceptional vertices and the first exit -/

namespace CubeWalk

open Finset OMA.S_oeis_a296615

private noncomputable def point (i : ℕ) : ℕ := (terms i).headD 0

private theorem walk_reverse (i : ℕ) :
    (terms i).reverse = (List.range (i+1)).map point := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [terms, List.reverse_cons, ih, List.range_succ (n := i+1), List.map_append]
    rfl

private theorem walk_index (i : ℕ) : a (i+1) = point i := by
  rw [a, if_neg (Nat.succ_ne_zero _), walk_reverse, List.getD_eq_getElem?_getD,
    Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

private theorem walk_mem (i m : ℕ) : m ∈ terms i ↔ ∃ j ≤ i, point j = m := by
  rw [← List.mem_reverse, walk_reverse, List.mem_map]
  simp only [List.mem_range, Nat.lt_succ_iff]

private theorem walk_source (i : ℕ) : point i ∈ Set.range a :=
  ⟨i+1, walk_index i⟩

private theorem walk_zero : 0 ∈ Set.range a := ⟨0, rfl⟩

private theorem walk_next (i : ℕ) :
    0 < point (i+1) ∧ point (i+1) ∉ terms i ∧ ∃ j : ℕ, point i ^^^ point (i+1) = j^3 := by
  let b := point i + (terms i).sum
  let m := point i ^^^ (2^b)^3
  have hb : b < 2^b := Nat.lt_two_pow_self
  have hm : b < m := by
    by_contra! h
    have e := Nat.xor_lt_two_pow (show point i < 2^b by unfold b at *; omega) (h.trans_lt hb)
    rw [show m = point i ^^^ (2^b)^3 by rfl, Nat.xor_xor_cancel_left] at e
    exact (Nat.not_lt_of_ge (Nat.le_self_pow (by decide : 3 ≠ 0) (2^b))) e
  have hm' : m ∉ terms i := by
    intro h
    have hh := List.le_sum_of_mem h
    unfold b at hm
    omega
  let S := {y : ℕ | 0 < y ∧ y ∉ terms i ∧ ∃ j : ℕ, point i ^^^ y = j^3}
  have hs : S.Nonempty :=
    ⟨m, by omega, hm', 2^b, Nat.xor_xor_cancel_left _ _⟩
  exact Nat.sInf_mem hs

private theorem walk_pos (i : ℕ) : 0 < point i := by
  cases i with
  | zero => exact Nat.zero_lt_one
  | succ i => exact (walk_next i).1

private theorem walk_ne {i j : ℕ} (h : i < j) : point i ≠ point j := by
  cases j with
  | zero => omega
  | succ j =>
    intro he
    exact (walk_next j).2.1 ((walk_mem j _).mpr ⟨i, by omega, he⟩)

private theorem walk_inj : Function.Injective point := by
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (walk_ne h he).elim
  · exact h
  · exact (walk_ne h he.symm).elim

theorem valid : Set.MapsTo OMA.S_oeis_a296615.a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    Set.InjOn OMA.S_oeis_a296615.a {n : ℕ | 1 ≤ n} := by
  constructor
  · rintro (_ | i) hi
    · exact False.elim ((by decide : ¬ 1 ≤ 0) hi)
    · rw [walk_index]
      exact walk_pos _
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [walk_index, walk_index] at he
        exact congrArg Nat.succ (walk_inj he)

private theorem greedy_bound (i j : ℕ) (hm : point i ^^^ j^3 ∉ Set.range a) :
    point (i+1) ≤ point i ^^^ j^3 := by
  let m := point i ^^^ j^3
  have hm0 : m ≠ 0 := fun e ↦ hm (e ▸ walk_zero : m ∈ Set.range a)
  have hmu : m ∉ terms i := by
    intro h
    obtain ⟨k, _, e⟩ := (walk_mem i m).mp h
    exact hm (e ▸ walk_source k : m ∈ Set.range a)
  let S := {y : ℕ | 0 < y ∧ y ∉ terms i ∧ ∃ j : ℕ, point i ^^^ y = j^3}
  exact Nat.sInf_le (s := S) (m := m)
    ⟨Nat.pos_of_ne_zero hm0, hmu, j, Nat.xor_xor_cancel_left _ _⟩

private noncomputable def predPoint (y : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, point (i+1) = y then point h.choose else 0

private theorem predPoint_succ (i : ℕ) : predPoint (point (i+1)) = point i := by
  have h : ∃ j, point (j+1) = point (i+1) := ⟨i, rfl⟩
  rw [predPoint, dif_pos h]
  exact congrArg point (Nat.succ.inj (walk_inj h.choose_spec))

private theorem predPoint_zero : predPoint 0 = 0 := by
  have h : ¬ ∃ j, point (j+1) = 0 := by
    rintro ⟨j, hj⟩
    exact (walk_pos (j+1)).ne' hj
  rw [predPoint, dif_neg h]

theorem charges : Charges (Set.range OMA.S_oeis_a296615.a) := by
  intro r
  let P := pool (Set.range a) r
  refine ⟨P.image predPoint, card_image_le, ?_⟩
  have memP (y : ℕ) (hy : y ∈ Set.range a) (h : y < 2^r) : y ∈ P := by
    classical
    exact mem_filter.mpr ⟨mem_range.mpr h, hy⟩
  rintro x ⟨(_ | i), rfl⟩ hx j hj
  · exact (hx (mem_image.mpr ⟨0, memP 0 walk_zero (by positivity), predPoint_zero⟩)).elim
  · rw [walk_index] at hx hj ⊢
    by_contra hm
    have hp := memP _ (walk_source (i+1)) ((greedy_bound i j hm).trans_lt hj)
    exact hx (mem_image.mpr ⟨_, hp, predPoint_succ i⟩)

private theorem walk_escapes (q : ℕ) : ∃ i, q ≤ point i := by
  by_contra! h
  have hm : Set.MapsTo point (range (q+1)) (range q) :=
    fun i _ ↦ mem_range.mpr (h i)
  have hc := card_le_card_of_injOn point hm walk_inj.injOn
  simp at hc

theorem visit (k : ℕ) : 2^k ≤ (pool (Set.range OMA.S_oeis_a296615.a) (3*k)).card := by
  classical
  let P := pool (Set.range a) (3*k)
  have memP (y : ℕ) (hy : y ∈ Set.range a) (h : y < 2^(3*k)) : y ∈ P :=
    mem_filter.mpr ⟨mem_range.mpr h, hy⟩
  have hex := walk_escapes (2^(3*k))
  have he := Nat.find_spec hex
  cases hfind : Nat.find hex with
  | zero =>
    rw [hfind] at he
    change 2^(3*k) ≤ 1 at he
    have h1 : 2^k ≤ 1 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 3*k by omega)).trans he
    exact h1.trans (card_pos.mpr ⟨0, memP 0 walk_zero (by positivity)⟩)
  | succ i =>
    rw [hfind] at he
    have hp : point i < 2^(3*k) :=
      lt_of_not_ge (Nat.find_min hex (show i < Nat.find hex by omega))
    let f := fun j : ℕ ↦ point i ^^^ j^3
    rw [← card_range (2^k)]
    apply card_le_card_of_injOn f
    · intro j hj
      have hcube : j^3 < 2^(3*k) := by
        rw [Nat.mul_comm 3 k, Nat.pow_mul]
        exact Nat.pow_lt_pow_left (mem_range.mp hj) (by decide)
      have hf := Nat.xor_lt_two_pow hp hcube
      refine memP _ ?_ hf
      by_contra hm
      exact (not_lt_of_ge he) ((greedy_bound i j hm).trans_lt hf)
    · intro j _ l _ e
      have h : j^3 = l^3 := Nat.xor_right_inj.mp e
      rcases lt_trichotomy j l with hj | hj | hj
      · exact ((Nat.pow_lt_pow_left hj (by decide : 3 ≠ 0)).ne h).elim
      · exact hj
      · exact ((Nat.pow_lt_pow_left hj (by decide : 3 ≠ 0)).ne h.symm).elim

end CubeWalk

/-! ## Distinct translates of holes by separated cubes -/

namespace CubeWalk

open Finset

private theorem hole_cube_sep {k r i j : ℕ} (hk : 1 ≤ k) (hr : r ≤ 2*k-1)
    (hi : 2^(k-1) ≤ i) (hij : i < j) : i^3 + 2^r ≤ j^3 := by
  have h : 2^r ≤ 2*i^2 := by
    calc
      2^r ≤ 2^(1+(k-1)*2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2*(2^(k-1))^2 := by rw [Nat.pow_add, Nat.pow_mul, Nat.pow_one]
      _ ≤ 2*i^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
  calc
    i^3 + 2^r ≤ (i+1)^3 := by nlinarith
    _ ≤ j^3 := Nat.pow_le_pow_left hij 3

private theorem hole_cube_blocks {k r i j : ℕ} (hk : 1 ≤ k) (hr : r ≤ 2*k-1)
    (hi : 2^(k-1) ≤ i) (hij : i < j) : i^3 / 2^r < j^3 / 2^r := by
  have hs := hole_cube_sep hk hr hi hij
  have hp : 0 < 2^r := by positivity
  have hm := Nat.mod_lt (j^3) hp
  have ha := Nat.mod_add_div (j^3) (2^r)
  have hb := Nat.mul_div_le (i^3) (2^r)
  by_contra! h
  have he := Nat.mul_le_mul_left (2^r) h
  omega

private theorem hole_count (V : Set ℕ) (r : ℕ) :
    (range (2^r) \ pool V r).card = 2^r - (pool V r).card := by
  classical
  have hs : pool V r ⊆ range (2^r) := filter_subset _ _
  rw [card_sdiff_of_subset hs, card_range]

theorem holes (V : Set ℕ) (hc : Charges V) (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ 2*k-1) :
    2^(k-1) * (2^r - (pool V r).card) ≤ 2^(3*k) - (pool V (3*k)).card + 2^r := by
  classical
  obtain ⟨E, hE, hclose⟩ := hc r
  let J := Ico (2^(k-1)) (2^k)
  let D := range (2^r) \ pool V r
  let T := range (2^(3*k)) \ pool V (3*k)
  let f := fun p : ℕ × ℕ ↦ p.2 ^^^ p.1^3
  have hjcard : J.card = 2^(k-1) := by
    have h : 2^k = 2^(k-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [show J = Ico (2^(k-1)) (2^k) by rfl, Nat.card_Ico, h]
    omega
  have hbound : E.card ≤ 2^r := by
    have hs : pool V r ⊆ range (2^r) := filter_subset _ _
    exact hE.trans ((card_le_card hs).trans_eq (card_range _))
  have hD {x : ℕ} (hx : x ∈ D) : x < 2^r ∧ x ∉ V := by
    obtain ⟨hx', hnot⟩ := mem_sdiff.mp hx
    exact ⟨mem_range.mp hx', fun hv ↦ hnot (mem_filter.mpr ⟨hx', hv⟩)⟩
  have maps : Set.MapsTo f (J ×ˢ D : Finset _) (T ∪ E : Finset _) := by
    rintro ⟨j, x⟩ h
    obtain ⟨hj, hx⟩ := mem_product.mp h
    have hcube : j^3 < 2^(3*k) := by
      rw [Nat.mul_comm 3 k, Nat.pow_mul]
      exact Nat.pow_lt_pow_left (mem_Ico.mp hj).2 (by decide)
    have hxv := hD hx
    have hx' : x < 2^(3*k) :=
      hxv.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hf := Nat.xor_lt_two_pow hx' hcube
    apply mem_union.mpr
    by_cases he : x ^^^ j^3 ∈ E
    · exact Or.inr he
    left
    apply mem_sdiff.mpr
    refine ⟨mem_range.mpr hf, ?_⟩
    intro hm
    have hv : x ^^^ j^3 ∈ V := (mem_filter.mp hm).2
    have hbad := hclose _ hv he j (by simpa using hxv.1)
    exact hxv.2 (by simpa using hbad)
  have inj : Set.InjOn f (J ×ˢ D : Finset _) := by
    rintro ⟨i, x⟩ hx ⟨j, y⟩ hy he
    obtain ⟨hi, hx'⟩ := mem_product.mp hx
    obtain ⟨hj, hy'⟩ := mem_product.mp hy
    change x ^^^ i^3 = y ^^^ j^3 at he
    have hq := congrArg (fun z : ℕ ↦ z / 2^r) he
    change (x ^^^ i^3) / 2^r = (y ^^^ j^3) / 2^r at hq
    rw [Nat.xor_div_two_pow, Nat.xor_div_two_pow, Nat.div_eq_of_lt (hD hx').1,
      Nat.div_eq_of_lt (hD hy').1, Nat.zero_xor, Nat.zero_xor] at hq
    rcases lt_trichotomy i j with h | h | h
    · exact ((hole_cube_blocks hk hr (mem_Ico.mp hi).1 h).ne hq).elim
    · subst j
      exact Prod.ext rfl (Nat.xor_left_inj.mp he)
    · exact ((hole_cube_blocks hk hr (mem_Ico.mp hj).1 h).ne hq.symm).elim
  calc
    2^(k-1) * (2^r - (pool V r).card) = (J ×ˢ D).card := by
      rw [card_product, hjcard, ← hole_count]
    _ ≤ (T ∪ E).card := card_le_card_of_injOn f maps inj
    _ ≤ T.card + E.card := card_union_le _ _
    _ ≤ 2^(3*k) - (pool V (3*k)).card + 2^r := by
      rw [← hole_count V (3*k)]
      exact Nat.add_le_add_left hbound _

end CubeWalk

/-! ## Obtaining an initial density deficit -/

namespace CubeWalk

noncomputable def miss (V : Set ℕ) (r : ℕ) := 2^r - (pool V r).card
def LiftLaw (V : Set ℕ) := ∀ k r : ℕ, 1 ≤ k → r ≤ 2*k-1 →
  2^(k-1) * miss V r ≤ miss V (3*k) + 2^r

theorem seedStep {V : Set ℕ} (law : LiftLaw V)
    (k r e : ℕ) (hk : 1 ≤ k) (hr : r ≤ 2*k-1) (hb : r+2 ≤ k+e)
    (h : 2^e ≤ miss V r) : 2^(k+e-2) ≤ miss V (3*k) := by
  have h1 := (Nat.mul_le_mul_left (2^(k-1)) h).trans (law k r hk hr)
  rw [← pow_add, show k-1+e = k+e-2+1 by omega, pow_succ] at h1
  have h2 : (2:ℕ)^r ≤ 2^(k+e-2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem seedGrow {V : Set ℕ} (law : LiftLaw V)
    (p : ℕ) (hp : 10^18 ≤ p) (hf : 1 ≤ miss V (3*p))
    (j : ℕ) (hj : j ≤ 50) :
    ∃ k : ℕ, 18*p ≤ k ∧ 3^j * (18*p) ≤ 2^j*k ∧ k ≤ 2^j * (18*p) ∧
      2^(3*k-(23*p+5*j)) ≤ miss V (3*k) := by
  induction j with
  | zero =>
    have a := seedStep law (4*p) (3*p) 0 (by omega) (by omega) (by omega) (by simpa using hf)
    have b := seedStep law (10*p) (3*(4*p)) (4*p+0-2) (by omega) (by omega) (by omega) a
    have c := seedStep law (18*p) (3*(10*p)) (10*p+(4*p+0-2)-2) (by omega) (by omega) (by omega) b
    refine ⟨18*p, le_rfl, by simp, by simp, ?_⟩
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) c
  | succ j ih =>
    obtain ⟨k, hk, hlo, hhi, hm⟩ := ih (by omega)
    let l := 3*k/2+1
    have hkl : k ≤ l ∧ 3*k ≤ 2*l ∧ l ≤ 2*k ∧ 2*l ≤ 3*k+2 := by dsimp [l]; omega
    have a := seedStep law l (3*k) (3*k-(23*p+5*j)) (by omega) (by dsimp [l]; omega)
      (by dsimp [l]; omega) hm
    refine ⟨l, by omega, ?_, ?_, ?_⟩
    · rw [pow_succ, pow_succ]
      calc
        _ = 3*(3^j * (18*p)) := by ring
        _ ≤ 3*(2^j*k) := Nat.mul_le_mul_left _ hlo
        _ = 2^j * (3*k) := by ring
        _ ≤ 2^j * (2*l) := Nat.mul_le_mul_left _ hkl.2.1
        _ = _ := by ring
    · rw [pow_succ]
      exact hkl.2.2.1.trans ((Nat.mul_le_mul_left 2 hhi).trans_eq (by ring))
    · exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) a

theorem seed {V : Set ℕ} (law : LiftLaw V) (m : ℕ) (hm : m ∉ V) :
    ∃ n k : ℕ, 10^18 ≤ n ∧ 10^6*(3*n) ≤ k ∧ k ≤ n^2 ∧
        2^(3*k-n) ≤ miss V (3*k) := by
  classical
  obtain ⟨p, hp, hpm⟩ : ∃ p : ℕ, 10^18 ≤ p ∧ m ≤ p := ⟨max (10^18) m,le_max_left _ _,le_max_right _ _⟩
  have hmp : m < 2^(3*p) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
  have hmiss : 1 ≤ miss V (3*p) := by
    have hlt : (pool V (3*p)).card < (Finset.range (2^(3*p))).card := by
      apply Finset.card_lt_card
      exact ⟨by unfold pool; exact Finset.filter_subset _ _,
        fun hs => hm ((Finset.mem_filter.mp (hs (Finset.mem_range.mpr hmp))).2)⟩
    rw [Finset.card_range] at hlt
    unfold miss
    omega
  obtain ⟨k,hk,hl,hu,hb⟩ := seedGrow law p hp hmiss 50 le_rfl
  norm_num at hl
  refine ⟨100*p,k,by omega,by omega,?_,?_⟩
  · norm_num at hu
    nlinarith [Nat.mul_le_mul_left p hp]
  · exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hb
end CubeWalk

/-! ## Generating every low-bit vector inside a prescribed high block -/

namespace CubeWalk

private def Cubic (k g x : ℕ) : Prop :=
  ∃ j : ℕ, j ^ 3 = g * 2 ^ (3 * k) + x ∧ x < 2 ^ (3 * k)

private def Gen (k g b x : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ b ∧ Even l.length ∧ (∀ u ∈ l, Cubic k g u) ∧ l.foldr Nat.xor 0 = x

private theorem fold_append (l l' : List ℕ) :
    (l ++ l').foldr Nat.xor 0 = l.foldr Nat.xor 0 ^^^ l'.foldr Nat.xor 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.xor_assoc]

private theorem Gen.nil (k g : ℕ) : Gen k g 0 0 :=
  ⟨[], by simp, by simp, by simp, rfl⟩

private theorem Gen.mono {k g b c x : ℕ} (p : Gen k g b x) (h : b ≤ c) :
    Gen k g c x := by
  obtain ⟨l, hl, h₁, h₂, h₃⟩ := p
  exact ⟨l, hl.trans h, h₁, h₂, h₃⟩

private theorem Gen.pair {k g x y : ℕ} (hx : Cubic k g x) (hy : Cubic k g y) :
    Gen k g 2 (x ^^^ y) := by
  refine ⟨[x, y], by simp, ⟨1, rfl⟩, ?_, by simp⟩
  simp [hx, hy]

private theorem Gen.add {k g b c x y : ℕ} (p : Gen k g b x) (q : Gen k g c y) :
    Gen k g (b + c) (x ^^^ y) := by
  obtain ⟨l, hl, h₁, h₂, rfl⟩ := p
  obtain ⟨r, hr, h₃, h₄, rfl⟩ := q
  refine ⟨l ++ r, by simpa using Nat.add_le_add hl hr, ?_, ?_, fold_append _ _⟩
  · simpa using h₁.add h₃
  · intro u hu
    exact (List.mem_append.mp hu).elim (h₂ u) (h₄ u)

private theorem xshift (x y b : ℕ) :
    (x ^^^ y) * 2 ^ b = x * 2 ^ b ^^^ y * 2 ^ b := by
  simpa only [Nat.shiftLeft_eq] using (Nat.shiftLeft_xor_distrib (a := x) (b := y) (i := b))

private theorem xmerge (x y b : ℕ) (hy : y < 2 ^ b) :
    x * 2 ^ b + y = x * 2 ^ b ^^^ y := by
  let c := x * 2 ^ b ^^^ y
  have h : c % 2 ^ b = y := by simp [c, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt hy]
  have h' : c / 2 ^ b = x := by simp [c, Nat.xor_div_two_pow, Nat.div_eq_of_lt hy]
  have t := Nat.mod_add_div c (2 ^ b)
  rw [h, h'] at t
  rw [Nat.add_comm, Nat.mul_comm _ x] at t
  exact t

private theorem bound_shift {w s v x : ℕ} (hv : v < 2 ^ w) (hx : x < 2 ^ s) :
    v * 2 ^ s + x < 2 ^ (w + s) := by
  rw [pow_add]
  have h := Nat.mul_le_mul_right (2 ^ s) hv
  rw [Nat.succ_mul] at h
  omega

private theorem rootBlock {w g : ℕ} (hw : 100 ≤ w) (hg : 1 ≤ g) (hb : g < 2 ^ w) :
    ∃ v : ℕ, v < 2 ^ (5 * w) ∧ g * 2 ^ (12 * w) ≤ v ^ 3 ∧
      (v + 1) ^ 3 < (g + 1) * 2 ^ (12 * w) := by
  have h : g * 2 ^ (12 * w) ≤ (2 ^ (5 * w - 1)) ^ 3 := by
    rw [← pow_mul]
    calc
      _ ≤ 2 ^ w * 2 ^ (12 * w) := Nat.mul_le_mul_right _ hb.le
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have ex : ∃ v : ℕ, g * 2 ^ (12 * w) ≤ v ^ 3 := ⟨_, h⟩
  let v := Nat.find ex
  have hv : v < 2 ^ (5 * w) :=
    (Nat.find_min' ex h).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hs : g * 2 ^ (12 * w) ≤ v ^ 3 := Nat.find_spec ex
  refine ⟨v, hv, hs, ?_⟩
  have hp : v ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hs
    exact (not_le_of_gt (show 0 < g * 2 ^ (12 * w) by positivity)) hs
  have hprev : (v - 1) ^ 3 < g * 2 ^ (12 * w) := lt_of_not_ge (Nat.find_min ex (by
    change v - 1 < v
    omega))
  have hsq : v ^ 2 < 2 ^ (10 * w) := by
    rw [show 10 * w = 5 * w * 2 by omega, pow_mul]
    exact Nat.pow_lt_pow_left hv (by decide)
  have hgap : 8 * 2 ^ (10 * w) ≤ 2 ^ (12 * w) := by
    change 2 ^ 3 * 2 ^ (10 * w) ≤ _
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : (v + 1) ^ 3 = (v - 1) ^ 3 + 6 * v ^ 2 + 2 := by
    have h0 : v = v - 1 + 1 := by omega
    conv => lhs; rw [h0]
    conv => rhs; arg 1; arg 2; rw [h0]
    ring
  rw [he, add_mul, one_mul]
  omega


private theorem block_cubic {w g v q : ℕ}
    (h₁ : g * 2 ^ (12 * w) ≤ v ^ 3) (h₂ : (v + 1) ^ 3 < (g + 1) * 2 ^ (12 * w))
    {b : ℕ} (hb : b < 2 ^ q) :
    Cubic (q + 4 * w) g ((v * 2 ^ q + b) ^ 3 % 2 ^ (3 * (q + 4 * w))) := by
  let j := v * 2 ^ q + b
  let t := 2 ^ (3 * (q + 4 * w))
  have ht : 0 < t := by unfold t; positivity
  have he : t = 2 ^ (12 * w) * (2 ^ q) ^ 3 := by
    unfold t
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hlo : g * t ≤ j ^ 3 := by
    rw [he, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ h₁).trans (by rw [← mul_pow]
                                                exact Nat.pow_le_pow_left (by unfold j; omega) _)
  have hhi : j ^ 3 < (g + 1) * t := by
    rw [he, ← mul_assoc]
    refine lt_trans ?_ (Nat.mul_lt_mul_of_pos_right h₂ (by positivity))
    rw [← mul_pow, Nat.succ_mul]
    exact Nat.pow_lt_pow_left (by unfold j; omega) (by decide)
  have heq : j ^ 3 / t = g := Nat.div_eq_of_lt_le hlo hhi
  refine ⟨j, ?_, Nat.mod_lt _ ht⟩
  have h := Nat.mod_add_div (j ^ 3) t
  rw [heq, add_comm, Nat.mul_comm _ g] at h
  exact h.symm

private theorem block_root {w g k : ℕ} (hw : 100 ≤ w) (hg : 1 ≤ g) (hb : g < 2 ^ w)
    (hk : 4 * w ≤ k) :
    ∃ v : ℕ, v < 2 ^ (5 * w) ∧ ∀ b < 2 ^ (k - 4 * w),
      Cubic k g ((v * 2 ^ (k - 4 * w) + b) ^ 3 % 2 ^ (3 * k)) := by
  obtain ⟨v, hv, h₁, h₂⟩ := rootBlock hw hg hb
  refine ⟨v, hv, fun b h ↦ ?_⟩
  simpa only [Nat.sub_add_cancel hk] using block_cubic h₁ h₂ h

private theorem some_cubic {w g k : ℕ} (hw : 100 ≤ w) (hg : 1 ≤ g) (hb : g < 2 ^ w)
    (hk : 4 * w ≤ k) : ∃ x, Cubic k g x := by
  obtain ⟨v, _, h⟩ := block_root hw hg hb hk
  exact ⟨_, h 0 (by positivity)⟩

private theorem xcoord {k b d : ℕ} (a c : ℕ) (hb : b < 2 ^ k) (hd : d < 2 ^ k) :
    (a * 2 ^ k + b) ^^^ (c * 2 ^ k + d) = (a ^^^ c) * 2 ^ k + (b ^^^ d) := by
  rw [xmerge _ _ _ hb, xmerge _ _ _ hd, xmerge _ _ _ (Nat.xor_lt_two_pow hb hd), xshift]
  ac_rfl

private theorem cube_delta {a v : ℕ} (h : 1 < 2 ^ a) (h₁ : 3 * v < 2 ^ a)
    (h₂ : 3 * v ^ 2 < 2 ^ a) :
    (v * 2 ^ a) ^ 3 ^^^ (v * 2 ^ a + 1) ^ 3 =
      (3 * v ^ 2 * 2 ^ a + 3 * v) * 2 ^ a + 1 := by
  have h₀ : 0 < 2 ^ a := by omega
  rw [show (v * 2 ^ a + 1) ^ 3 = ((v ^ 3 * 2 ^ a + 3 * v ^ 2) * 2 ^ a +
        3 * v) * 2 ^ a + 1 by ring,
    show (v * 2 ^ a) ^ 3 = ((v ^ 3 * 2 ^ a + 0) * 2 ^ a + 0) * 2 ^ a + 0 by ring,
    xcoord _ _ h₀ h, xcoord _ _ h₀ h₁, xcoord _ _ h₀ h₂]
  simp

private theorem sizable {a b v : ℕ} (hv : v < 2 ^ b) (ha : 2 * b + 3 ≤ a) :
    3 * v < 2 ^ a ∧ 3 * v ^ 2 < 2 ^ a := by
  have h₂ : 3 * v ^ 2 < 2 ^ a := by
    calc
      _ < 3 * (2 ^ b) ^ 2 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left hv (by decide)) (by decide)
      _ ≤ 2 ^ 3 * (2 ^ b) ^ 2 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) v)) h₂, h₂⟩


private def entry (k g a c v : ℕ) : Prop :=
  ∀ e < 2, Cubic k g ((((v * 2 ^ a + e) * 2 ^ c) ^ 3) % 2 ^ (3 * k))

private theorem pair_mask {k g a c v : ℕ} (he : entry k g a c v) (h : 1 < 2 ^ a)
    (h₁ : 3 * v < 2 ^ a) (h₂ : 3 * v ^ 2 < 2 ^ a) :
    Gen k g 2 (((3 * v ^ 2 * 2 ^ a + 3 * v) * 2 ^ a + 1) * 2 ^ (3 * c) %
      2 ^ (3 * k)) := by
  have f := Gen.pair (he 0 (by decide)) (he 1 (by decide))
  rw [Nat.add_zero, ← Nat.xor_mod_two_pow, mul_pow, mul_pow (_ + 1),
    ← pow_mul, Nat.mul_comm c 3, ← xshift, cube_delta h h₁ h₂] at f
  exact f

private theorem delta_square {b x : ℕ} (hb : 3 < 2 ^ b) (hx : 6 * x < 2 ^ b) :
    3 * (x * 2 ^ b) ^ 2 ^^^ 3 * (x * 2 ^ b + 1) ^ 2 =
      6 * x * 2 ^ b + 3 := by
  have hp : 0 < 2 ^ b := by omega
  rw [show 3 * (x * 2 ^ b + 1) ^ 2 = (3 * x ^ 2 * 2 ^ b + 6 * x) * 2 ^ b + 3 by ring,
    show 3 * (x * 2 ^ b) ^ 2 = (3 * x ^ 2 * 2 ^ b + 0) * 2 ^ b + 0 by ring,
    xcoord _ _ hp hb, xcoord _ _ hp hx]
  simp

private theorem delta_linear {b x t : ℕ} (ht : t < 2 ^ b) :
    t * (x * 2 ^ b) ^^^ t * (x * 2 ^ b + 1) = t := by
  have hp : 0 < 2 ^ b := by omega
  rw [mul_add, mul_one, ← mul_assoc, show t * x * 2 ^ b ^^^ (t * x * 2 ^ b + t) =
      (t * x * 2 ^ b + 0) ^^^ (t * x * 2 ^ b + t) by simp, xcoord _ _ hp ht]
  simp

private theorem four_mask {k g a b c x : ℕ}
    (he : ∀ i < 2, entry k g a c (x * 2 ^ b + i))
    (ha : 1 < 2 ^ a) (hb : 3 < 2 ^ b) (hx : 6 * x < 2 ^ b)
    (hs : ∀ i < 2, 3 * (x * 2 ^ b + i) < 2 ^ a ∧ 3 * (x * 2 ^ b + i) ^ 2 < 2 ^ a) :
    Gen k g 4 (((((6 * x * 2 ^ b + 3) * 2 ^ a + 3) * 2 ^ a) * 2 ^ (3 * c)) %
      2 ^ (3 * k)) := by
  have h₀ := hs 0 (by decide)
  have h₁ := hs 1 (by decide)
  have f := (pair_mask (he 0 (by decide)) ha h₀.1 h₀.2).add
    (pair_mask (he 1 (by decide)) ha h₁.1 h₁.2)
  rw [← Nat.xor_mod_two_pow, ← xshift, xcoord _ _ ha ha, xcoord _ _ h₀.1 h₁.1] at f
  simp only [Nat.add_zero] at f
  rw [delta_square hb hx, delta_linear hb] at f
  simpa using f

private theorem eight_mask {k g a b c h t v : ℕ}
    (he : ∀ u ≤ t, ∀ i < 2, entry k g a c ((v * 2 ^ h + u) * 2 ^ b + i))
    (ha : 3 < 2 ^ a) (hb : 3 < 2 ^ b) (ht : 6 * t < 2 ^ h)
    (hx : ∀ u ≤ t, 6 * (v * 2 ^ h + u) < 2 ^ b)
    (hs : ∀ u ≤ t, ∀ i < 2, 3 * ((v * 2 ^ h + u) * 2 ^ b + i) < 2 ^ a ∧
      3 * ((v * 2 ^ h + u) * 2 ^ b + i) ^ 2 < 2 ^ a) :
    Gen k g 8 (6 * t * 2 ^ (3 * c + 2 * a + b) % 2 ^ (3 * k)) := by
  have f := (four_mask (he 0 (Nat.zero_le _)) (by omega) hb (hx 0 (Nat.zero_le _))
    (hs 0 (Nat.zero_le _))).add (four_mask (he t le_rfl) (by omega) hb (hx t le_rfl) (hs t le_rfl))
  have hp : 0 < 2 ^ h := by omega
  have heq : 6 * (v * 2 ^ h + 0) ^^^ 6 * (v * 2 ^ h + t) = 6 * t := by
    rw [mul_add, mul_add, mul_zero, ← mul_assoc, xcoord _ _ hp ht]
    simp
  rw [← Nat.xor_mod_two_pow, ← xshift, ← xshift, xcoord _ _ ha ha, xcoord _ _ hb hb,
    heq, Nat.xor_self, Nat.add_zero, Nat.add_zero] at f
  rw [show 6 * t * 2 ^ (3 * c + 2 * a + b) = 6 * t * 2 ^ b * 2 ^ a * 2 ^ a * 2 ^ (3 * c) by
    rw [show 3 * c + 2 * a + b = b + a + a + 3 * c by omega, pow_add, pow_add _ (b + a),
      pow_add _ b]
    ring]
  exact f


private theorem two_lt {a : ℕ} (ha : 8 ≤ a) : 42 < 2 ^ a :=
  lt_of_lt_of_le (by decide : 42 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) ha)

private theorem get_mask {k n g : ℕ} (hn : 10 ^ 12 ≤ n) (hl : 10 ^ 6 * n ≤ k)
    (hg : 1 ≤ g) (hb : g < 2 ^ n) (j t : ℕ) (ht : t ≤ 7)
    (hlo : 3 * k ≤ j + 37200 * n + 1) (hhi : j + 1200 * n ≤ 3 * k + 2) :
    Gen k g 8 ((6 * t * 2 ^ j) % 2 ^ (3 * k)) := by
  let q := k - 4 * n
  obtain ⟨v, hv, hblock⟩ := block_root (by omega : 100 ≤ n) hg hb (by omega : 4 * n ≤ k)
  let h := (3 * q - j) / 31
  let δ := (3 * q - j) % 31
  let a := 20 * h + δ
  let b := 4 * h
  let c := q - 25 * h - δ
  have hh : 30 * n ≤ h := by unfold h q; omega
  have hhu : h ≤ 1200 * n := by unfold h q; omega
  have hq : h + b + a + c = q := by unfold b a c δ q; omega
  have hj : 3 * c + 2 * a + b = j := by unfold c b a h δ q; omega
  have h₁ : 42 < 2 ^ h := two_lt (by omega)
  have ha : 3 < 2 ^ a := lt_trans (by decide : 3 < 42) (two_lt (by unfold a; omega))
  have hb' : 3 < 2 ^ b := lt_trans (by decide : 3 < 42) (two_lt (by unfold b; omega))
  have hx : ∀ u ≤ t, 6 * (v * 2 ^ h + u) < 2 ^ b := by
    intro u hu
    have hv' := bound_shift (x := u) hv (by omega : u < 2 ^ h)
    calc
      _ ≤ 2 ^ 3 * (v * 2 ^ h + u) := Nat.mul_le_mul_right _ (by decide)
      _ < 2 ^ 3 * 2 ^ (5 * n + h) := Nat.mul_lt_mul_of_pos_left hv' (by decide)
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold b; omega)
  rw [← hj]
  refine eight_mask (v := v) (h := h) ?_ ha hb' (by omega) hx ?_
  · intro u hu i hi e he
    have hi' : i < 2 ^ b := by omega
    have he' : e < 2 ^ a := by omega
    have hlow := bound_shift (bound_shift (by omega : u < 2 ^ h) hi') he'
    have hfull : ((u * 2 ^ b + i) * 2 ^ a + e) * 2 ^ c < 2 ^ q := by
      rw [← hq, pow_add _ (h + b + a)]
      exact Nat.mul_lt_mul_of_pos_right hlow (by positivity)
    have heq : (((v * 2 ^ h + u) * 2 ^ b + i) * 2 ^ a + e) * 2 ^ c =
        v * 2 ^ q + ((u * 2 ^ b + i) * 2 ^ a + e) * 2 ^ c := by
      rw [← hq, pow_add _ (h + b + a), pow_add _ (h + b), pow_add _ h]
      ring
    rw [heq]
    exact hblock _ hfull
  · intro u hu i hi
    exact sizable (bound_shift (bound_shift hv (by omega : u < 2 ^ h)) (by omega : i < 2 ^ b))
      (by unfold a b; omega)

private theorem bit_mask {k n g : ℕ} (hn : 10 ^ 12 ≤ n) (hl : 10 ^ 6 * n ≤ k)
    (hg : 1 ≤ g) (hb : g < 2 ^ n) (i : ℕ) (hlo : 3 * k ≤ i + 37200 * n)
    (hhi : i + 1200 * n ≤ 3 * k) : Gen k g 24 (2 ^ i) := by
  have x := get_mask hn hl hg hb (i - 1) 7 (by decide) (by omega) (by omega)
  have y := get_mask hn hl hg hb (i + 2) 1 (by decide) (by omega) (by omega)
  have z := get_mask hn hl hg hb (i + 1) 1 (by decide) (by omega) (by omega)
  have h := (x.add y).add z
  have h₁ : 6 * 7 * 2 ^ (i - 1) = 21 * 2 ^ i := by
    have he : 2 ^ i = 2 ^ (i - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
    rw [he]
    ring
  have h₂ : 6 * 1 * 2 ^ (i + 2) = 24 * 2 ^ i := by rw [pow_add]; ring
  have h₃ : 6 * 1 * 2 ^ (i + 1) = 12 * 2 ^ i := by rw [pow_add]; ring
  rw [h₁, h₂, h₃, ← Nat.xor_mod_two_pow, ← Nat.xor_mod_two_pow,
    ← xshift, ← xshift, show (21 : ℕ) ^^^ 24 ^^^ 12 = 1 by decide, one_mul,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : i < 3 * k))] at h
  exact h


private theorem odd_power (m : ℕ) : ∃ q : ℕ, 3 * q = 2 ^ (2 * m + 1) + 1 := by
  induction m with
  | zero => exact ⟨1, rfl⟩
  | succ m ih =>
    obtain ⟨q, h⟩ := ih
    refine ⟨4 * q - 1, ?_⟩
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, pow_add]
    omega

private theorem odd_root {z : ℕ} (hz : Odd z) (m : ℕ) :
    ∃ u < 2 ^ m, u ^ 3 % 2 ^ m = z % 2 ^ m := by
  obtain ⟨q, hq⟩ := odd_power m
  have hf := Nat.ModEq.pow_totient ((Nat.coprime_two_right.mpr hz).pow_right (2 * m + 2))
  rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < 2 * m + 2),
    show 2 * m + 2 - 1 = 2 * m + 1 by omega, show (2 : ℕ) - 1 = 1 by decide,
    Nat.mul_one] at hf
  have he := (hf.of_dvd (pow_dvd_pow 2 (by omega : m ≤ 2 * m + 2))).mul_right z
  refine ⟨z ^ q % 2 ^ m, Nat.mod_lt _ (by positivity), ?_⟩
  rw [← Nat.pow_mod, ← pow_mul, Nat.mul_comm q, hq, pow_succ]
  simpa only [one_mul, Nat.ModEq] using he

private theorem cube_residue {k w g m : ℕ} (hw : 100 ≤ w) (hg : 1 ≤ g)
    (hb : g < 2 ^ w) (hm : m + 4 * w ≤ k) {u : ℕ} (hu : u < 2 ^ m) :
    ∃ x, Cubic k g x ∧ x % 2 ^ m = u ^ 3 % 2 ^ m := by
  obtain ⟨v, _, h⟩ := block_root hw hg hb (by omega : 4 * w ≤ k)
  have hp : 2 ^ m ∣ 2 ^ (k - 4 * w) := pow_dvd_pow 2 (by omega)
  refine ⟨_, h u (hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega))), ?_⟩
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : m ≤ 3 * k))]
  have eq : v * 2 ^ (k - 4 * w) + u ≡ u [MOD 2 ^ m] := by
    unfold Nat.ModEq
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hp v), Nat.zero_add,
      Nat.mod_mod]
  exact eq.pow 3

private theorem low_pair {k w g m : ℕ} (hw : 100 ≤ w) (hg : 1 ≤ g)
    (hb : g < 2 ^ w) (hm : m + 4 * w ≤ k) (hm' : 0 < m) (z : ℕ) :
    ∃ x, Gen k g 2 x ∧ x % 2 ^ m = z % 2 ^ m := by
  let b := if z % 2 = 0 then 1 else 0
  have hodd : Odd (z ^^^ b) := by
    rw [Nat.odd_iff, Nat.xor_mod_two_eq]
    unfold b
    split <;> omega
  have hb' : b < 2 ^ m := by
    have h : 1 < 2 ^ m := Nat.one_lt_two_pow hm'.ne'
    unfold b
    split <;> omega
  have he : b ^ 3 = b := by unfold b; split <;> simp
  obtain ⟨u, hu, hu'⟩ := odd_root hodd m
  obtain ⟨x, hx, hx'⟩ := cube_residue hw hg hb hm hu
  obtain ⟨y, hy, hy'⟩ := cube_residue hw hg hb hm hb'
  refine ⟨_, Gen.pair hx hy, ?_⟩
  rw [Nat.xor_mod_two_pow, hx', hy', hu', he, ← Nat.xor_mod_two_pow,
    Nat.xor_xor_cancel_right]

private theorem Gen.lift {k g b x : ℕ} (p : Gen k g b x) (d : ℕ) :
    Gen (k + d) g b (x * 2 ^ (3 * d)) := by
  obtain ⟨l, hl, he, hc, rfl⟩ := p
  let f := fun t : ℕ ↦ t * 2 ^ (3 * d)
  refine ⟨l.map f, by simpa using hl, by simpa using he, ?_, ?_⟩
  · intro t ht
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, hj, hy'⟩ := hc y hy
    refine ⟨j * 2 ^ d, ?_, ?_⟩
    · unfold f
      rw [mul_pow, hj, ← pow_mul, Nat.mul_comm d 3, mul_add 3, pow_add]
      ring
    · rw [mul_add 3, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hy' (by positivity)
  · clear hl he hc
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.foldr_cons, Nat.xor_eq, ih, xshift, f]


private theorem Gen.lt {k g b x : ℕ} (p : Gen k g b x) : x < 2 ^ (3 * k) := by
  obtain ⟨l, hl, hv, h, rfl⟩ := p
  clear hl hv
  induction l with
  | nil => exact Nat.two_pow_pos _
  | cons a l ih =>
    rw [List.foldr_cons, Nat.xor_eq]
    obtain ⟨_, _, h₀⟩ := h a (by simp)
    exact Nat.xor_lt_two_pow h₀ (ih fun t ht ↦ h t (by simp [ht]))

private theorem recursive_size {m k : ℕ} (h : k ≤ (m + 1 + 100) ^ 5) :
    k - k / 6 ≤ (m + 100) ^ 5 := by
  have ht : 5 * (m + 1 + 100) ^ 5 + 6 ≤ 6 * (m + 100) ^ 5 := by
    ring_nf
    omega
  omega

private theorem low_span (n g m k z : ℕ) (hn : 10 ^ 12 ≤ n) (hg : 1 ≤ g)
    (hb : g < 2 ^ (1201 * n)) (hk : k ≤ (m + 100) ^ 5) :
    ∃ x, Gen k g (2 * m) x ∧ 2 ^ (3 * (k - 12000 * n)) ∣ (z ^^^ x) := by
  induction m generalizing k z with
  | zero =>
    have h : k - 12000 * n = 0 := by omega
    exact ⟨_, Gen.nil _ _, by simp [h]⟩
  | succ m ih =>
    by_cases h : k ≤ 12000 * n
    · exact ⟨_, (Gen.nil k g).mono (Nat.zero_le _), by simp [Nat.sub_eq_zero_of_le h]⟩
    let d := k / 6
    have hd : 0 < d := by unfold d; omega
    have hs : 3 * d + 4 * (1201 * n) ≤ k := by unfold d; omega
    obtain ⟨x, hx, hx'⟩ := low_pair (by omega : 100 ≤ 1201 * n) hg hb hs (by omega) z
    let u := (z ^^^ x) / 2 ^ (3 * d)
    have he : u * 2 ^ (3 * d) = z ^^^ x := by
      have hm : (z ^^^ x) % 2 ^ (3 * d) = 0 := by
        rw [Nat.xor_mod_two_pow, hx', Nat.xor_self]
      exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
    obtain ⟨y, hy, hy'⟩ := ih (k - d) u (recursive_size hk)
    have hy₂ := hy.lift d
    rw [Nat.sub_add_cancel (by omega : d ≤ k)] at hy₂
    refine ⟨_, (hx.add hy₂).mono (by omega), ?_⟩
    have hu := Nat.mul_dvd_mul_right hy' (2 ^ (3 * d))
    rw [← pow_add, xshift, he, Nat.xor_assoc] at hu
    exact dvd_trans (pow_dvd_pow 2 (by omega)) hu

private theorem middle_span {k n g : ℕ} (hn : 10 ^ 12 ≤ n) (hl : 10 ^ 6 * n ≤ k)
    (hg : 1 ≤ g) (hb : g < 2 ^ n) (i d z : ℕ) (hlo : 3 * k ≤ i + 37200 * n)
    (hhi : i + d + 1200 * n ≤ 3 * k) (hz : z < 2 ^ (i + d)) (hd : 2 ^ i ∣ z) :
    Gen k g (24 * d) z := by
  induction d generalizing z with
  | zero =>
    have h₀ : z = 0 := Nat.eq_zero_of_dvd_of_lt hd (by simpa using hz)
    rw [h₀]
    exact Gen.nil _ _
  | succ d ih =>
    by_cases h : z < 2 ^ (i + d)
    · exact (ih z (by omega) h hd).mono (by omega)
    let b := z - 2 ^ (i + d)
    have hb' : b < 2 ^ (i + d) := by
      rw [← Nat.add_assoc, pow_succ] at hz
      unfold b
      omega
    have he : 2 ^ (i + d) ^^^ b = z := by
      have e := xmerge 1 b _ hb'
      rw [one_mul] at e
      rw [← e]
      unfold b
      omega
    have hd' : 2 ^ i ∣ b := Nat.dvd_sub hd (pow_dvd_pow 2 (by omega))
    rw [← he, Nat.mul_succ, Nat.add_comm (24 * d)]
    exact (bit_mask hn hl hg hb (i + d) (by omega) (by omega)).add
      (ih b (by omega) hb' hd')


private theorem high_embed {k u d g t x : ℕ} (hk : 3 * k = d + 3 * u)
    (ht : t < 2 ^ d) (hx : Cubic u (g * 2 ^ d + t) x) :
    Cubic k g (t * 2 ^ (3 * u) + x) := by
  obtain ⟨j, hj, h⟩ := hx
  refine ⟨j, ?_, ?_⟩
  · rw [hj, hk, pow_add]; ring
  · rw [hk]
    exact bound_shift ht h

private theorem high_span {k n g : ℕ} (hn : 10 ^ 12 ≤ n) (hl : 10 ^ 6 * n ≤ k)
    (hg : 1 ≤ g) (hb : g < 2 ^ n) (z : ℕ) (hz : z < 2 ^ (3 * k)) :
    ∃ x, Gen k g 2 x ∧ z ^^^ x < 2 ^ (3 * (k - 400 * n)) := by
  let u := k - 400 * n
  let d := 1200 * n
  have hk : 3 * k = d + 3 * u := by unfold d u; omega
  have hw : 100 ≤ n + d := by omega
  have hu : 4 * (n + d) ≤ u := by unfold d u; omega
  have make : ∀ t < 2 ^ d, ∃ x, Cubic k g x ∧ x / 2 ^ (3 * u) = t := by
    intro t ht
    have hp : 1 ≤ g * 2 ^ d + t := Nat.one_le_iff_ne_zero.mpr (by positivity)
    obtain ⟨x, hx⟩ := some_cubic hw hp (bound_shift hb ht) hu
    have h := high_embed hk ht hx
    have hx' : x < 2 ^ (3 * u) := by obtain ⟨_, _, h'⟩ := hx; exact h'
    refine ⟨_, h, ?_⟩
    rw [Nat.mul_comm t, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hx',
      Nat.add_zero]
  obtain ⟨x, hx, hx'⟩ := make (z / 2 ^ (3 * u)) (by
    rwa [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, ← hk])
  obtain ⟨y, hy, hy'⟩ := make 0 (by positivity)
  refine ⟨_, Gen.pair hx hy, ?_⟩
  apply Nat.lt_of_div_eq_zero (Nat.two_pow_pos (3 * u))
  rw [Nat.xor_div_two_pow, Nat.xor_div_two_pow, hx', hy', Nat.xor_zero, Nat.xor_self]

private theorem Gen.embed {k u d g b z : ℕ} (p : Gen u (g * 2 ^ d) b z)
    (hk : 3 * k = d + 3 * u) : Gen k g b z := by
  obtain ⟨l, hl, he, hc, h⟩ := p
  refine ⟨l, hl, he, ?_, h⟩
  intro x hx
  have h' := high_embed (g := g) (t := 0) hk (by positivity) (x := x)
    (by simpa using hc x hx)
  simpa using h'

private theorem span_bound (k n g z : ℕ) (hn : 10 ^ 12 ≤ n) (hl : 10 ^ 6 * n ≤ k)
    (hu : k ≤ n ^ 5) (hg : 1 ≤ g) (hb : g < 2 ^ n) (hz : z < 2 ^ (3 * k)) :
    Gen k g (10 ^ 6 * n) z := by
  obtain ⟨x, hx, hx'⟩ := high_span hn hl hg hb z hz
  let u := k - 400 * n
  let d := 1200 * n
  have hk : 3 * k = d + 3 * u := by unfold d u; omega
  have hp : 1 ≤ g * 2 ^ d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h' : g * 2 ^ d < 2 ^ (1201 * n) := by
    rw [show 1201 * n = n + d by unfold d; omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hb (by positivity)
  have hu' : u ≤ (n + 100) ^ 5 := (Nat.sub_le _ _).trans
    (hu.trans (Nat.pow_le_pow_left (by omega) _))
  obtain ⟨y, hy, hy'⟩ := low_span n _ n _ (z ^^^ x) hn hp h' hu'
  let i := 3 * (u - 12000 * n)
  have hi : i + 36000 * n = 3 * u := by unfold i u; omega
  have he : (z ^^^ x ^^^ y) < 2 ^ (i + 36000 * n) := by
    rw [hi]
    exact Nat.xor_lt_two_pow hx' hy.lt
  have hmid := middle_span hn hl hg hb i (36000 * n) _ (by unfold d at hk; omega)
      (by unfold d at hk; omega) he hy'
  have f := hmid.add (hx.add (hy.embed hk))
  rw [Nat.xor_assoc z, Nat.xor_xor_cancel_right] at f
  exact f.mono (by omega)

private theorem pad {k g t x : ℕ} (c : ∃ y, Cubic k g y) (he : Even t)
    (p : Gen k g t x) :
    ∃ l : List ℕ, l.length = t ∧ (∀ u ∈ l, Cubic k g u) ∧ l.foldr Nat.xor 0 = x := by
  obtain ⟨y, hy⟩ := c
  obtain ⟨l, hl, he', hc, hx⟩ := p
  have h : Even (t - l.length) := by
    obtain ⟨r, hr⟩ := he
    obtain ⟨s, hs⟩ := he'
    exact ⟨r - s, by omega⟩
  obtain ⟨m, hm⟩ := h
  have fill (d : ℕ) :
      ∃ r : List ℕ, r.length = d + d ∧ (∀ u ∈ r, Cubic k g u) ∧ r.foldr Nat.xor 0 = 0 := by
    induction d with
    | zero => exact ⟨[], rfl, by simp, rfl⟩
    | succ d ih =>
      obtain ⟨r, h₁, h₂, h₃⟩ := ih
      refine ⟨y :: y :: r, by simp [h₁]; omega, ?_, by simp [h₃]⟩
      simpa [hy] using h₂
  obtain ⟨r, hr, hc', hr'⟩ := fill m
  refine ⟨l ++ r, by rw [List.length_append]; omega, ?_, ?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).elim (hc u) (hc' u)
  · rw [fold_append, hx, hr', Nat.xor_zero]

theorem span (k n g z : ℕ) (hn : 10 ^ 12 ≤ n) (hl : 10 ^ 6 * n ≤ k) (hu : k ≤ n ^ 5)
    (hg : 1 ≤ g) (hb : g < 2 ^ n) (hz : z < 2 ^ (3 * k)) :
    ∃ l : List ℕ, l.length = 10 ^ 6 * n ∧
      (∀ x ∈ l, ∃ j : ℕ, j ^ 3 = g * 2 ^ (3 * k) + x ∧ x < 2 ^ (3 * k)) ∧
      l.foldr Nat.xor 0 = z := by
  exact pad (some_cubic (by omega : 100 ≤ n) hg hb (by omega : 4 * n ≤ k))
    ⟨500000 * n, by omega⟩ (span_bound k n g z hn hl hu hg hb hz)

end CubeWalk

/-! ## Expansion by cubes and the exceptional set -/

namespace CubeWalk

open Finset

namespace Expansion

open scoped Pointwise Classical

private theorem bits_inj : Function.Injective Nat.testBit := by
  intro a b h
  exact Nat.eq_of_testBit_eq (congrFun h)

private theorem bits_xor (a b : ℕ) :
    Nat.testBit (a ^^^ b) = Nat.testBit a + Nat.testBit b := by
  funext i
  exact Nat.testBit_xor a b i

/-- List XORs give sums in the additive group of binary sequences. -/
private theorem fold_mem (C : Finset ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x ∈ C) :
    Nat.testBit (l.foldr Nat.xor 0) ∈ l.length • C.image Nat.testBit := by
  classical
  induction l with
  | nil =>
    rw [List.length_nil, zero_smul, mem_zero]
    funext i
    exact Nat.zero_testBit i
  | cons a l ih =>
    rw [List.length_cons, succ_nsmul, add_comm, List.foldr_cons, Nat.xor_eq, bits_xor]
    exact mem_add.mpr ⟨_, mem_image_of_mem _ (hl a (by simp)), _,
      ih (fun x hx ↦ hl x (by simp [hx])), rfl⟩

/-- The Plünnecke–Ruzsa bound after clearing the finite-set denominator. -/
private theorem growth (M W C : Finset ℕ) (r t : ℕ) (ht : 0 < t)
    (hadd : ∀ x ∈ W, ∀ y ∈ C, x ^^^ y ∈ M)
    (hspan : ∀ z < 2 ^ r, ∃ l : List ℕ, l.length = t ∧ (∀ x ∈ l, x ∈ C) ∧
      l.foldr Nat.xor 0 = z) :
    2 ^ r * W.card ^ t ≤ M.card ^ t * W.card := by
  classical
  obtain hW | hW := W.eq_empty_or_nonempty
  · simp [hW, ht.ne']
  let A := W.image Nat.testBit
  let B := C.image Nat.testBit
  have hA : A.Nonempty := hW.image _
  have hsizeA : A.card = W.card := card_image_of_injective W bits_inj
  have hupper : (A + B).card ≤ M.card := by
    rw [← card_image_of_injective M bits_inj]
    apply card_le_card
    rw [add_subset_iff]
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    rw [← bits_xor]
    exact mem_image_of_mem _ (hadd u hu v hv)
  have hlower : 2 ^ r ≤ (t • B).card := by
    calc
      2 ^ r = ((range (2 ^ r)).image Nat.testBit).card := by
        rw [card_image_of_injective _ bits_inj, card_range]
      _ ≤ (t • B).card := by
        apply card_le_card
        rw [image_subset_iff]
        intro z hz
        obtain ⟨l, hlen, hl, heq⟩ := hspan z (mem_range.mp hz)
        rw [← heq, ← hlen]
        exact fold_mem C l hl
  have hPR := pluennecke_ruzsa_inequality_nsmul_add hA B t
  have hpos : 0 < (A.card : ℚ≥0) := by exact_mod_cast card_pos.mpr hA
  rw [div_pow, div_mul_eq_mul_div] at hPR
  have hnat : (t • B).card * A.card ^ t ≤ (A + B).card ^ t * A.card := by
    exact_mod_cast (le_div_iff₀ (pow_pos hpos t)).mp hPR
  rw [← hsizeA]
  exact (Nat.mul_le_mul_right _ hlower).trans
    (hnat.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hupper t)))

private theorem xor_prefix (g r x y : ℕ) (hx : x < 2 ^ r) (hy : y < 2 ^ r) :
    (g * 2 ^ r + x) ^^^ (g * 2 ^ r + y) = x ^^^ y := by
  have h : (g * 2 ^ r + x) ^^^ (g * 2 ^ r + y) < 2 ^ r := by
    apply Nat.lt_of_div_eq_zero (Nat.two_pow_pos r)
    rw [Nat.xor_div_two_pow, mul_comm g, Nat.mul_add_div (Nat.two_pow_pos r),
      Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.xor_self]
  rw [← Nat.mod_eq_of_lt h, Nat.xor_mod_two_pow, mul_comm g, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

end Expansion

theorem expand (V : Set ℕ) (hc : Charges V) (r s t : ℕ) (ht : 0 < t) (sp : Spans r s t) :
    ∃ w : ℕ, (pool V (r+s)).card ≤ 2 * (pool V r).card + 2^s * w ∧
      2^r * w^t ≤ (pool V r).card^t * w := by
  classical
  obtain ⟨E, hE, hcharge⟩ := hc r
  let G := range (2 ^ s)
  let W (g : ℕ) := (range (2 ^ r)).filter fun x ↦
    1 ≤ g ∧ g * 2 ^ r + x ∈ V ∧ g * 2 ^ r + x ∉ E
  have hG : G.Nonempty := ⟨0, mem_range.mpr (Nat.two_pow_pos s)⟩
  obtain ⟨g, hg, hmax⟩ := exists_max_image G (fun b ↦ (W b).card) hG
  refine ⟨(W g).card, ?_, ?_⟩
  · let block (b : ℕ) := (W b).image (fun x ↦ b * 2 ^ r + x)
    have hblocks : (G.biUnion block).card ≤ 2 ^ s * (W g).card := by
      have hsize : G.card = 2 ^ s := card_range _
      rw [← hsize]
      exact card_biUnion_le_card_mul _ _ _ fun b hb ↦ card_image_le.trans (hmax b hb)
    have hsub : pool V (r + s) ⊆ (pool V r ∪ E) ∪ G.biUnion block := by
      intro x hx
      obtain ⟨hrange, hV⟩ := mem_filter.mp hx
      have hlt := mem_range.mp hrange
      by_cases hex : x ∈ E
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hex)))
      by_cases hsmall : x < 2 ^ r
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
          (mem_filter.mpr ⟨mem_range.mpr hsmall, hV⟩))))
      have hquot : x / 2 ^ r ∈ G := by
        apply mem_range.mpr
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← pow_add, add_comm]
        exact hlt
      have hpos : 1 ≤ x / 2 ^ r := by
        by_contra! hzero
        exact hsmall (Nat.lt_of_div_eq_zero (Nat.two_pow_pos r) (Nat.lt_one_iff.mp hzero))
      have hid : x / 2 ^ r * 2 ^ r + x % 2 ^ r = x := by
        rw [mul_comm, Nat.div_add_mod]
      apply mem_union.mpr
      right
      refine mem_biUnion.mpr ⟨x / 2 ^ r, hquot, mem_image.mpr ⟨x % 2 ^ r, ?_, hid⟩⟩
      apply mem_filter.mpr
      rw [hid]
      exact ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)), hpos, hV, hex⟩
    calc
      _ ≤ ((pool V r ∪ E) ∪ G.biUnion block).card := card_le_card hsub
      _ ≤ (pool V r ∪ E).card + (G.biUnion block).card := card_union_le _ _
      _ ≤ 2 * (pool V r).card + 2 ^ s * (W g).card :=
        Nat.add_le_add ((card_union_le _ _).trans (by omega)) hblocks
  · by_cases hgpos : 1 ≤ g
    · let C := (range (2 ^ r)).filter fun y ↦
        ∃ j : ℕ, j ^ 3 = g * 2 ^ r + y ∧ y < 2 ^ r
      apply Expansion.growth (pool V r) (W g) C r t ht
      · intro x hx y hy
        obtain ⟨hx, _, hV, hne⟩ := mem_filter.mp hx
        obtain ⟨hy, j, hj, _⟩ := mem_filter.mp hy
        have hxy := Nat.xor_lt_two_pow (mem_range.mp hx) (mem_range.mp hy)
        have hid : (g * 2 ^ r + x) ^^^ (j ^ 3) = x ^^^ y := by
          rw [hj]
          exact Expansion.xor_prefix _ _ _ _ (mem_range.mp hx) (mem_range.mp hy)
        refine mem_filter.mpr ⟨mem_range.mpr hxy, ?_⟩
        rw [← hid]
        exact hcharge _ hV hne j (by rwa [hid])
      · intro z hz
        obtain ⟨l, hlen, hl, heq⟩ := sp g z hgpos (mem_range.mp hg) hz
        refine ⟨l, hlen, ?_, heq⟩
        intro x hx
        obtain ⟨j, hj, hlt⟩ := hl x hx
        exact mem_filter.mpr ⟨mem_range.mpr hlt, j, hj, hlt⟩
    · have hempty : W g = ∅ := by
        ext x
        simp [W, hgpos]
      simp [hempty, ht.ne']

end CubeWalk

/-! ## Iteration of the density estimate -/

namespace CubeWalk

open Finset

private noncomputable def density (V : Set ℕ) (k : ℕ) : ℚ :=
  (pool V (3 * k)).card / 2 ^ (3 * k)

private theorem density_bounds (V : Set ℕ) (v : ∀ k : ℕ, 2 ^ k ≤ (pool V (3 * k)).card)
    (k : ℕ) : 0 < density V k ∧ density V k ≤ 1 ∧ 1 / 2 ^ (2 * k) ≤ density V k := by
  have hu : (pool V (3 * k)).card ≤ 2 ^ (3 * k) := by
    classical
    exact (card_le_card (show pool V (3 * k) ⊆ range (2 ^ (3 * k)) from
      filter_subset _ _)).trans_eq (card_range _)
  have hl : (2 : ℚ) ^ k ≤ (pool V (3 * k)).card := by exact_mod_cast v k
  have hp : (0 : ℚ) < (pool V (3 * k)).card := lt_of_lt_of_le (by positivity) hl
  unfold density
  refine ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hu), ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ = (2 : ℚ) ^ k * 2 ^ (2 * k) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)

private def Progress (t : ℕ) (K a c : ℚ) : Prop :=
  ∃ b : ℚ, 0 ≤ b ∧ c * K ≤ 2 * a + K * b ∧ b ^ t ≤ a ^ t * b

private theorem progress_of_nat {t r s u w u' : ℕ}
    (h : u' ≤ 2 * u + 2 ^ s * w) (hw : 2 ^ r * w ^ t ≤ u ^ t * w) :
    Progress t (2 ^ s) (u / 2 ^ r) (u' / 2 ^ (r + s)) := by
  let R := (2 : ℚ) ^ r
  let S := (2 : ℚ) ^ s
  have hp : 0 < R := by unfold R; positivity
  have hq : 0 < S := by unfold S; positivity
  have h₁ : (u' : ℚ) ≤ 2 * u + S * w := by unfold S; exact_mod_cast h
  have h₂ : R * (w : ℚ) ^ t ≤ (u : ℚ) ^ t * w := by unfold R; exact_mod_cast hw
  refine ⟨(w : ℚ) / R, by positivity, ?_, ?_⟩
  · rw [pow_add]
    change (u' : ℚ) / (R * S) * S ≤ 2 * (u / R) + S * (w / R)
    field_simp
    linarith
  · change ((w : ℚ) / R) ^ t ≤ ((u : ℚ) / R) ^ t * (w / R)
    rw [div_pow, div_pow, div_mul_div_comm]
    have h₃ : 0 < R ^ t := by positivity
    rw [div_le_div_iff₀ h₃ (by positivity)]
    exact (show (w : ℚ) ^ t * (R ^ t * R) = R * w ^ t * R ^ t by ring).trans_le
      (mul_le_mul_of_nonneg_right h₂ h₃.le)

private theorem density_step (V : Set ℕ) (hc : Charges V) (n k : ℕ)
    (hn : 10 ^ 18 ≤ n) (hl : 10 ^ 6 * (3 * n) ≤ k) (hu : k ≤ (3 * n) ^ 5) :
    Progress (10 ^ 6 * (3 * n)) (2 ^ (3 * n)) (density V k) (density V (k + n)) := by
  have hs : Spans (3 * k) (3 * n) (10 ^ 6 * (3 * n)) :=
    fun g z hg hb hz ↦ span k (3 * n) g z (by omega) hl hu hg hb hz
  obtain ⟨w, h₁, h₂⟩ := expand V hc _ _ _ (by omega) hs
  unfold density
  rw [mul_add 3 k n]
  exact progress_of_nat h₁ h₂

private theorem factor_bound {t : ℕ} {a b : ℚ} (ht : 1 < t) (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (h : b ^ t ≤ a ^ t * b) : b ≤ a ∧ a * (1 - a) ≤ (t : ℚ) * (a - b) := by
  have hba : b ≤ a := by
    rcases hb.eq_or_lt with h₀ | h₀
    · exact h₀.symm.trans_le ha.le
    have hc : b ^ (t - 1) ≤ a ^ t := by
      apply (mul_le_mul_iff_left₀ h₀).mp
      rwa [← pow_succ, Nat.sub_add_cancel (show 1 ≤ t by omega)]
    have he : a ^ t ≤ a ^ (t - 1) := by
      calc
        _ = a ^ (t - 1) * a := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ha'
    exact (pow_le_pow_iff_left₀ hb ha.le (by omega : t - 1 ≠ 0)).mp (hc.trans he)
  have hh : (b / a) ^ t ≤ a := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact h.trans ((mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ a ^ t)).trans_eq
      (mul_comm _ _))
  have hh' : -2 ≤ b / a - 1 := by linarith [show 0 ≤ b / a by positivity]
  have hber := one_add_mul_le_pow hh' t
  rw [add_sub_cancel] at hber
  have hε := mul_le_mul_of_nonneg_left (hber.trans hh) ha.le
  have eq : a * (1 + (t : ℚ) * (b / a - 1)) = a + t * (b - a) := by
    field_simp
  rw [eq] at hε
  exact ⟨hba, by linarith⟩

private theorem ratio_gain {t : ℕ} {K a c : ℚ} (ht : 1 < t) (hK : 0 < K)
    (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 < c) (hgap : 4 * (t : ℚ) ≤ (1 - a) * K)
    (h : Progress t K a c) :
    c ≤ a ∧ ((1 - a) / a) * (1 + 1 / (2 * t)) ≤ (1 - c) / c := by
  obtain ⟨b, hb, hb', hpow⟩ := h
  obtain ⟨_, hdiff⟩ := factor_bound ht ha ha' hb hpow
  have ht' : (0 : ℚ) < t := by positivity
  have hdrop : a * (1 - a) ≤ 2 * (t : ℚ) * (a - c) := by
    apply (mul_le_mul_iff_left₀ hK).mp
    linarith only [mul_le_mul_of_nonneg_left hgap ha.le,
      mul_le_mul_of_nonneg_right hb' ht'.le, mul_le_mul_of_nonneg_right hdiff hK.le]
  have hca : c ≤ a := by
    have h₀ : 0 ≤ a * (1 - a) := mul_nonneg ha.le (sub_nonneg.mpr ha')
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h₀.trans hdrop) (by positivity))
  refine ⟨hca, ?_⟩
  have hh := (mul_le_mul_of_nonneg_right hca (sub_nonneg.mpr ha')).trans hdrop
  field_simp
  linarith


private theorem ratio_iter {t D : ℕ} {K : ℚ} (ht : 1 < t) (hK : 0 < K)
    (a : ℕ → ℚ) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hgap : 4 * (t : ℚ) ≤ (1 - a 0) * K)
    (hs : ∀ i < D, Progress t K (a i) (a (i + 1))) (i : ℕ) (hi : i ≤ D) :
    a i ≤ a 0 ∧ (1 - a 0) / a 0 * (1 + 1 / (2 * (t : ℚ))) ^ i ≤ (1 - a i) / a i := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    have gap := hgap.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left h₁ 1) hK.le)
    obtain ⟨h₃, h₄⟩ := ratio_gain ht hK (ha i).1 (ha i).2 (ha (i + 1)).1 gap (hs i hi)
    refine ⟨h₃.trans h₁, ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans h₄

private theorem get_small {n t D : ℕ} (ht : 1 < t)
    (hD : D = 2 * t * (n + 3 * n * t))
    (a : ℕ → ℚ) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hgap : 4 * (t : ℚ) ≤ (1 - a 0) * 2 ^ (3 * n))
    (h₀ : 1 / 2 ^ n ≤ 1 - a 0)
    (hs : ∀ i < D, Progress t (2 ^ (3 * n)) (a i) (a (i + 1))) :
    a D ≤ 1 / ((2 : ℚ) ^ (3 * n)) ^ t := by
  have hrec := (ratio_iter ht (by positivity) a ha hgap hs D le_rfl).2
  have ht' : 0 < (t : ℚ) := by positivity
  have hd : 2 ≤ (1 + 1 / (2 * (t : ℚ))) ^ (2 * t) := by
    have h := one_add_mul_le_pow
      (show (-2 : ℚ) ≤ 1 / (2 * (t : ℚ)) by linarith [show 0 < 1 / (2 * (t : ℚ)) by positivity])
      (2 * t)
    refine le_trans ?_ h
    push_cast
    field_simp
    linarith
  have h₂ : ((2 : ℚ) ^ (3 * n)) ^ t ≤ (1 - a D) / a D := by
    rw [hD, pow_mul, ← hD] at hrec
    refine le_trans ?_ hrec
    have h₁ : 1 / 2 ^ n ≤ (1 - a 0) / a 0 :=
      h₀.trans ((le_div_iff₀ (ha 0).1).mpr
        (mul_le_of_le_one_right (sub_nonneg.mpr (ha 0).2) (ha 0).2))
    calc
      _ = (1 / 2 ^ n) * (2 : ℚ) ^ (n + 3 * n * t) := by
        rw [pow_add, pow_mul _ (3 * n) t]
        field_simp
      _ ≤ _ := mul_le_mul h₁ (pow_le_pow_left₀ (by norm_num) hd _)
        (by positivity) ((show (0 : ℚ) ≤ 1 / 2 ^ n by positivity).trans h₁)
  have haD := (ha D).1
  rw [le_div_iff₀ haD] at h₂
  rw [le_div_iff₀ (by positivity)]
  linarith

private theorem progress_fast {t : ℕ} {K a c : ℚ} (ht : 1 < t) (hK : 0 < K)
    (ha : 0 < a) (ha' : a ≤ 1) (h : Progress t K a c) (hl : a ≤ 1 / K ^ t) :
    c ≤ a * (4 / K) := by
  obtain ⟨b, hb, h₁, h₂⟩ := h
  have hba := (factor_bound ht ha ha' hb h₂).1
  have h₃ : b ≤ a / K := by
    apply (pow_le_pow_iff_left₀ hb (by positivity) (by omega : t ≠ 0)).mp
    rw [div_pow, ← mul_one_div]
    exact h₂.trans (mul_le_mul_of_nonneg_left (hba.trans hl) (by positivity))
  rw [le_div_iff₀ hK] at h₃
  rw [← mul_div_assoc, le_div_iff₀ hK]
  linarith

private theorem fast_iter {t D L : ℕ} {K : ℚ} (ht : 1 < t) (hK : 4 ≤ K)
    (a : ℕ → ℚ) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hl : a D ≤ 1 / K ^ t)
    (hs : ∀ i < D + L, Progress t K (a i) (a (i + 1))) :
    a (D + L) ≤ (4 / K) ^ L := by
  have hk : 0 < K := by linarith
  suffices ∀ i ≤ L, a (D + i) ≤ 1 / K ^ t ∧ a (D + i) ≤ (4 / K) ^ i from
    (this L le_rfl).2
  intro i hi
  induction i with
  | zero => simpa using And.intro hl (ha D).2
  | succ i ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    have h := progress_fast ht hk (ha _).1 (ha _).2 (hs (D + i) (by omega)) h₁
    have hu : 4 / K ≤ 1 := (div_le_one hk).mpr hK
    rw [← Nat.add_assoc, pow_succ]
    exact ⟨h.trans ((mul_le_of_le_one_right (ha _).1.le hu).trans h₁),
      h.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))⟩


private theorem initial_hole {V : Set ℕ} {n k : ℕ} (hn : n ≤ 3 * k)
    (h : 2 ^ (3 * k - n) ≤ miss V (3 * k)) :
    (1 : ℚ) / 2 ^ n ≤ 1 - density V k := by
  unfold miss at h
  have h₁ : 2 ^ (3 * k - n) + (pool V (3 * k)).card ≤ 2 ^ (3 * k) := by
    have hp : 0 < 2 ^ (3 * k - n) := by positivity
    omega
  have h₂ : (2 : ℚ) ^ (3 * k - n) + (pool V (3 * k)).card ≤ 2 ^ (3 * k) := by
    exact_mod_cast h₁
  have he : (1 : ℚ) / 2 ^ n = 2 ^ (3 * k - n) / 2 ^ (3 * k) := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
      Nat.sub_add_cancel hn]
  unfold density
  rw [he, le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
  exact h₂

private theorem initial_gap {n t : ℕ} {a : ℚ} (hn : 10 ^ 18 ≤ n) (ht : t = 10 ^ 6 * (3 * n))
    (h₀ : 1 / 2 ^ n ≤ 1 - a) : 4 * (t : ℚ) ≤ (1 - a) * 2 ^ (3 * n) := by
  have h : 4 * t ≤ 2 ^ (2 * n) := by
    have h' : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    calc
      _ = 12000000 * n := by omega
      _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul (by omega) h'
      _ = _ := by rw [← pow_add, two_mul]
  calc
    _ ≤ (2 : ℚ) ^ (2 * n) := by exact_mod_cast h
    _ = 1 / 2 ^ n * (2 : ℚ) ^ (3 * n) := by
      rw [show 3 * n = n + 2 * n by omega, pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h₀ (by positivity)

private theorem depth_bound {n k t D L : ℕ} (hn : 10 ^ 18 ≤ n) (hk : k ≤ n ^ 2)
    (ht : t = 10 ^ 6 * (3 * n)) (hD : D = 2 * t * (n + 3 * n * t)) (hL : L = 4 * (D + n)) :
    k + n * (D + L) ≤ (3 * n) ^ 5 := by
  refine (Nat.add_le_add_right hk _).trans ?_
  rw [hL, hD, ht]
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hn
  ring_nf
  omega

private theorem fast_end {n k D L : ℕ} (hn : 10 ^ 18 ≤ n) (hk : k ≤ n ^ 2)
    (hL : L = 4 * (D + n)) :
    ((4 : ℚ) / 2 ^ (3 * n)) ^ L < 1 / 2 ^ (2 * (k + n * (D + L))) := by
  have he : 2 * L + 2 * (k + n * (D + L)) < 3 * n * L := by
    rw [hL]
    nlinarith [Nat.mul_le_mul_right D hn]
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
    show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_mul]
  exact pow_lt_pow_right₀ (by norm_num) he

private theorem all_visited (V : Set ℕ) (hc : Charges V)
    (v : ∀ k : ℕ, 2 ^ k ≤ (pool V (3 * k)).card) (m : ℕ) : m ∈ V := by
  by_contra hm
  have law : LiftLaw V := holes V hc
  obtain ⟨n, k, hn, hl, hu, he⟩ := seed law m hm
  let t := 10 ^ 6 * (3 * n)
  let D := 2 * t * (n + 3 * n * t)
  let L := 4 * (D + n)
  let a := fun i : ℕ ↦ density V (k + n * i)
  have ha : ∀ i, 0 < a i ∧ a i ≤ 1 := fun i ↦
    ⟨(density_bounds V v _).1, (density_bounds V v _).2.1⟩
  have h₀ : 1 / 2 ^ n ≤ 1 - a 0 := by
    simpa only [a, Nat.mul_zero, Nat.add_zero] using initial_hole (by omega : n ≤ 3 * k) he
  have ht : 1 < t := by unfold t; omega
  have hgap := initial_gap hn (rfl : t = _) h₀
  have hmax := depth_bound hn hu (rfl : t = _) (rfl : D = _) (rfl : L = _)
  have hs : ∀ i < D + L, Progress t (2 ^ (3 * n)) (a i) (a (i + 1)) := by
    intro i hi
    unfold a
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact density_step V hc n _ hn (by omega)
      ((Nat.add_le_add_left (Nat.mul_le_mul_left n hi.le) k).trans hmax)
  have hsmall := get_small ht (rfl : D = _) a ha hgap h₀ (fun i hi ↦ hs i (by omega))
  have hK : (4 : ℚ) ≤ 2 ^ (3 * n) := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hfinal := fast_iter ht hK a ha hsmall hs
  exact (not_lt_of_ge ((density_bounds V v _).2.2.trans hfinal)) (fast_end hn hu (rfl : L = _))

theorem covers : Set.SurjOn OMA.S_oeis_a296615.a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  intro m hm
  obtain ⟨i, hi⟩ := all_visited _ charges visit m
  refine ⟨i, ?_, hi⟩
  change 1 ≤ m at hm
  change 1 ≤ i
  by_contra! h
  have hi' : i = 0 := by omega
  rw [hi'] at hi
  change 0 = m at hi
  omega

end CubeWalk

theorem OMA.solution : type_of% @OMA.S_oeis_a296615.main := by
  exact ⟨CubeWalk.valid.1, CubeWalk.valid.2, CubeWalk.covers⟩
