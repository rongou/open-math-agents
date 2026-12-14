import OMAReductions.R_oeis_a338089_R1
import Mathlib

namespace K8A338089

def dig (x e : Nat) : Nat := x / 4 ^ e % 4

def allD (A : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | k+1, x => allD A k x && A k (dig x k)

def sh (b : Bool) (m s : Nat) : Nat := if b then m <<< s else 0

def mask (A : Nat → Nat → Bool) : Nat → Nat
  | 0 => 1
  | k+1 =>
    sh (A k 0) (mask A k) (0 * 4 ^ k) ||| sh (A k 1) (mask A k) (1 * 4 ^ k) |||
    sh (A k 2) (mask A k) (2 * 4 ^ k) ||| sh (A k 3) (mask A k) (3 * 4 ^ k)

theorem pow4_pos (k : Nat) : 0 < 4 ^ k := Nat.pow_pos (by decide)

theorem dig_add (y v e j : Nat) : dig (y + v * 4 ^ (e + 1 + j)) e = dig y e := by
  unfold dig
  have h : v * 4 ^ (e + 1 + j) = 4 ^ e * (4 * (v * 4 ^ j)) := by
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
    rw [Nat.mul_comm v, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (4 ^ j) v]
  rw [h, Nat.add_mul_div_left _ _ (pow4_pos e), Nat.add_mul_mod_self_left]

theorem dig_add' (y v e k : Nat) (h : e < k) : dig (y + v * 4 ^ k) e = dig y e := by
  obtain ⟨j, rfl⟩ : ∃ j, k = e + 1 + j := ⟨k - e - 1, by omega⟩
  exact dig_add y v e j

theorem dig_top (y v k : Nat) (hy : y < 4 ^ k) (hv : v < 4) : dig (y + v * 4 ^ k) k = v := by
  unfold dig
  rw [Nat.add_mul_div_right _ _ (pow4_pos k), Nat.div_eq_of_lt hy, Nat.zero_add,
    Nat.mod_eq_of_lt hv]

theorem allD_add (A : Nat → Nat → Bool) (y v k : Nat) :
    ∀ j, j ≤ k → allD A j (y + v * 4 ^ k) = allD A j y := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [allD]
    rw [ih (by omega), dig_add' y v j k (by omega)]

theorem sh_bit (b : Bool) (m s x : Nat) :
    (sh b m s).testBit x = (b && decide (s ≤ x) && m.testBit (x - s)) := by
  unfold sh
  cases b
  · rw [if_neg Bool.false_ne_true, Nat.zero_testBit, Bool.false_and, Bool.false_and]
  · rw [if_pos rfl, Nat.testBit_shiftLeft, Bool.true_and]

theorem one_bit (x : Nat) : (1 : Nat).testBit x = decide (x < 1) := by
  cases x with
  | zero => rfl
  | succ i =>
    rw [Nat.testBit_succ, show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit]
    exact (decide_eq_false (by omega)).symm

theorem mask_bit (A : Nat → Nat → Bool) :
    ∀ k x, (mask A k).testBit x = (decide (x < 4 ^ k) && allD A k x) := by
  intro k
  induction k with
  | zero => intro x; simp only [mask, allD, one_bit, Nat.pow_zero, Bool.and_true]
  | succ k ih =>
    intro x
    have hP := pow4_pos k
    simp only [mask, Nat.testBit_or, sh_bit, ih, allD]
    rw [Nat.pow_succ]
    obtain ⟨y, v, hy, rfl⟩ : ∃ y v, y < 4 ^ k ∧ x = y + v * 4 ^ k :=
      ⟨x % 4 ^ k, x / 4 ^ k, Nat.mod_lt _ hP, by rw [Nat.mul_comm]; exact (Nat.mod_add_div x _).symm⟩
    rw [allD_add A y v k k (Nat.le_refl _)]
    by_cases hv : v < 4
    · match v, hv with
      | 0, _ =>
      rw [dig_top y 0 k hy (by decide)]
      have a0 : 0 * 4 ^ k ≤ y + 0 * 4 ^ k := by omega
      have b0 : y + 0 * 4 ^ k - 0 * 4 ^ k = y := by omega
      have a1 : ¬ (1 * 4 ^ k ≤ y + 0 * 4 ^ k) := by omega
      have a2 : ¬ (2 * 4 ^ k ≤ y + 0 * 4 ^ k) := by omega
      have a3 : ¬ (3 * 4 ^ k ≤ y + 0 * 4 ^ k) := by omega
      have hlt : y + 0 * 4 ^ k < 4 ^ k * 4 := by omega
      simp only [a0, b0, a1, a2, a3, hlt, hy, decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, Bool.true_and, Bool.and_true]
      cases A k 0 <;> cases allD A k y <;> rfl
      | 1, _ =>
      rw [dig_top y 1 k hy (by decide)]
      have a0 : 0 * 4 ^ k ≤ y + 1 * 4 ^ k := by omega
      have c0 : ¬ (y + 1 * 4 ^ k - 0 * 4 ^ k < 4 ^ k) := by omega
      have a1 : 1 * 4 ^ k ≤ y + 1 * 4 ^ k := by omega
      have b1 : y + 1 * 4 ^ k - 1 * 4 ^ k = y := by omega
      have a2 : ¬ (2 * 4 ^ k ≤ y + 1 * 4 ^ k) := by omega
      have a3 : ¬ (3 * 4 ^ k ≤ y + 1 * 4 ^ k) := by omega
      have hlt : y + 1 * 4 ^ k < 4 ^ k * 4 := by omega
      simp only [a0, c0, a1, b1, a2, a3, hlt, hy, decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, Bool.true_and, Bool.and_true]
      cases A k 1 <;> cases allD A k y <;> rfl
      | 2, _ =>
      rw [dig_top y 2 k hy (by decide)]
      have a0 : 0 * 4 ^ k ≤ y + 2 * 4 ^ k := by omega
      have c0 : ¬ (y + 2 * 4 ^ k - 0 * 4 ^ k < 4 ^ k) := by omega
      have a1 : 1 * 4 ^ k ≤ y + 2 * 4 ^ k := by omega
      have c1 : ¬ (y + 2 * 4 ^ k - 1 * 4 ^ k < 4 ^ k) := by omega
      have a2 : 2 * 4 ^ k ≤ y + 2 * 4 ^ k := by omega
      have b2 : y + 2 * 4 ^ k - 2 * 4 ^ k = y := by omega
      have a3 : ¬ (3 * 4 ^ k ≤ y + 2 * 4 ^ k) := by omega
      have hlt : y + 2 * 4 ^ k < 4 ^ k * 4 := by omega
      simp only [a0, c0, a1, c1, a2, b2, a3, hlt, hy, decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, Bool.true_and, Bool.and_true]
      cases A k 2 <;> cases allD A k y <;> rfl
      | 3, _ =>
      rw [dig_top y 3 k hy (by decide)]
      have a0 : 0 * 4 ^ k ≤ y + 3 * 4 ^ k := by omega
      have c0 : ¬ (y + 3 * 4 ^ k - 0 * 4 ^ k < 4 ^ k) := by omega
      have a1 : 1 * 4 ^ k ≤ y + 3 * 4 ^ k := by omega
      have c1 : ¬ (y + 3 * 4 ^ k - 1 * 4 ^ k < 4 ^ k) := by omega
      have a2 : 2 * 4 ^ k ≤ y + 3 * 4 ^ k := by omega
      have c2 : ¬ (y + 3 * 4 ^ k - 2 * 4 ^ k < 4 ^ k) := by omega
      have a3 : 3 * 4 ^ k ≤ y + 3 * 4 ^ k := by omega
      have b3 : y + 3 * 4 ^ k - 3 * 4 ^ k = y := by omega
      have hlt : y + 3 * 4 ^ k < 4 ^ k * 4 := by omega
      simp only [a0, c0, a1, c1, a2, c2, a3, b3, hlt, hy, decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, Bool.true_and, Bool.and_true]
      cases A k 3 <;> cases allD A k y <;> rfl
      | _ + 4, hv => omega
    · have hw : 4 * 4 ^ k ≤ v * 4 ^ k := Nat.mul_le_mul_right _ (by omega)
      have hlt : ¬ (y + v * 4 ^ k < 4 ^ k * 4) := by omega
      have c0 : ¬ (y + v * 4 ^ k - 0 * 4 ^ k < 4 ^ k) := by omega
      have c1 : ¬ (y + v * 4 ^ k - 1 * 4 ^ k < 4 ^ k) := by omega
      have c2 : ¬ (y + v * 4 ^ k - 2 * 4 ^ k < 4 ^ k) := by omega
      have c3 : ¬ (y + v * 4 ^ k - 3 * 4 ^ k < 4 ^ k) := by omega
      simp only [c0, c1, c2, c3, hlt, decide_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or]


theorem allD_true (A : Nat → Nat → Bool) (x : Nat) :
    ∀ k, (∀ e, e < k → A e (dig x e) = true) → allD A k x = true := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    simp only [allD, ih (fun e he => h e (by omega)), h k (by omega), Bool.and_self]

def allow (d p : Nat) (e v : Nat) : Bool :=
  if e < d then (v != p && v != (p + 1) % 4) else if e = d then v == p else true

def mv (n R d p : Nat) : Nat :=
  if p < 3 then (R &&& mask (allow d p) n) <<< 4 ^ d
  else (R &&& mask (allow d p) n) >>> (3 * 4 ^ d)

def moves (n R : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => moves n R d ||| mv n R d 0 ||| mv n R d 1 ||| mv n R d 2 ||| mv n R d 3

def nxt (n R : Nat) : Nat := R ||| moves n R n

def layer (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => nxt n (layer n k)

theorem moves_bit (n R y d p : Nat) (hp : p < 4) :
    ∀ k, d < k → (mv n R d p).testBit y = true → (moves n R k).testBit y = true := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hd h
    simp only [moves, Nat.testBit_or]
    by_cases hk : d < k
    · simp only [ih hk h, Bool.true_or]
    · have : d = k := by omega
      subst this
      match p, hp with
      | 0, _ => simp only [h, Bool.or_true, Bool.true_or]
      | 1, _ => simp only [h, Bool.or_true, Bool.true_or]
      | 2, _ => simp only [h, Bool.or_true, Bool.true_or]
      | 3, _ => simp only [h, Bool.or_true, Bool.true_or]

def encK (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => encK f k + f k * 4 ^ k

theorem encK_lt (f : Nat → Nat) (hf : ∀ e, f e < 4) : ∀ k, encK f k < 4 ^ k := by
  intro k
  induction k with
  | zero => exact pow4_pos 0
  | succ k ih =>
    simp only [encK, Nat.pow_succ]
    have : f k * 4 ^ k ≤ 3 * 4 ^ k := Nat.mul_le_mul_right _ (by have := hf k; omega)
    omega

theorem dig_encK (f : Nat → Nat) (hf : ∀ e, f e < 4) : ∀ k e, e < k → dig (encK f k) e = f e := by
  intro k
  induction k with
  | zero => intro e h; omega
  | succ k ih =>
    intro e he
    simp only [encK]
    by_cases h : e < k
    · rw [dig_add' _ _ _ _ h, ih e h]
    · have : e = k := by omega
      subst this
      exact dig_top _ _ _ (encK_lt f hf e) (hf e)

theorem encK_congr (f g : Nat → Nat) : ∀ k, (∀ e, e < k → g e = f e) → encK g k = encK f k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    simp only [encK, ih (fun e he => h e (by omega)), h k (by omega)]

theorem encK_upd (f g : Nat → Nat) (d : Nat) (hfg : ∀ e, e ≠ d → g e = f e) :
    ∀ k, d < k → encK g k + f d * 4 ^ d = encK f k + g d * 4 ^ d := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hd
    simp only [encK]
    by_cases h : d < k
    · have := ih h
      rw [hfg k (by omega)]
      omega
    · have : d = k := by omega
      subst this
      rw [encK_congr f g d (fun e he => hfg e (by omega))]
      omega

open OMA.S_oeis_a338089

def gv {n : Nat} (s : Fin n → Fin 4) (e : Nat) : Nat := if h : e < n then (s ⟨e, h⟩).val else 0

theorem gv_lt {n : Nat} (s : Fin n → Fin 4) (e : Nat) : gv s e < 4 := by
  unfold gv; split
  · exact (s _).isLt
  · decide

def enc {n : Nat} (s : Fin n → Fin 4) : Nat := encK (gv s) n

theorem step_bit {n : Nat} (s u : Fin n → Fin 4) (R : Nat) (h : Step s u)
    (hR : R.testBit (enc s) = true) : (nxt n R).testBit (enc u) = true := by
  obtain ⟨d, hd, rfl⟩ := h
  have hdig : ∀ e (he : e < n), dig (enc s) e = (s ⟨e, he⟩).val := by
    intro e he
    unfold enc
    rw [dig_encK _ (gv_lt s) n e he]
    unfold gv; rw [dif_pos he]
  have hlt : enc s < 4 ^ n := encK_lt _ (gv_lt s) n
  have hmask : (mask (allow d.val (s d).val) n).testBit (enc s) = true := by
    rw [mask_bit]
    simp only [hlt, decide_true, Bool.true_and]
    apply allD_true
    intro e he
    rw [hdig e he]
    unfold allow
    by_cases h1 : e < d.val
    · have := hd ⟨e, he⟩ h1
      have h2 : (s ⟨e, he⟩).val ≠ (s d).val := fun h => this.1 (Fin.ext h)
      have h3 : (s ⟨e, he⟩).val ≠ ((s d).val + 1) % 4 := by
        intro h; apply this.2; apply Fin.ext; rw [Fin.val_add]; exact h
      rw [if_pos h1]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨h2, h3⟩
    · by_cases h4 : e = d.val
      · subst h4
        rw [if_neg (Nat.lt_irrefl _), if_pos rfl]
        exact beq_self_eq_true _
      · rw [if_neg h1, if_neg h4]
  have hup : ∀ e, e ≠ d.val → gv (Function.update s d (s d + 1)) e = gv s e := by
    intro e he
    unfold gv
    split
    · rename_i h
      rw [Function.update_apply, if_neg]
      intro h'; apply he; rw [← h']
    · rfl
  have hupd : gv (Function.update s d (s d + 1)) d.val = ((s d).val + 1) % 4 := by
    unfold gv
    rw [dif_pos d.isLt, Function.update_apply, if_pos rfl, Fin.val_add]
    rfl
  have he := encK_upd (gv s) (gv (Function.update s d (s d + 1))) d.val hup n d.isLt
  rw [hupd] at he
  have hsd : gv s d.val = (s d).val := by unfold gv; rw [dif_pos d.isLt]
  rw [hsd] at he
  unfold nxt
  rw [Nat.testBit_or]
  apply Bool.or_eq_true_iff.mpr
  right
  apply moves_bit n R _ d.val (s d).val (s d).isLt n d.isLt
  unfold mv
  have hp := (s d).isLt
  by_cases hp3 : (s d).val < 3
  · rw [if_pos hp3, Nat.testBit_shiftLeft]
    have e1 : ((s d).val + 1) % 4 = (s d).val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [e1, Nat.add_mul, Nat.one_mul] at he
    have e2 : enc (Function.update s d (s d + 1)) = enc s + 4 ^ d.val := by
      unfold enc; omega
    rw [e2, Nat.testBit_and, Nat.add_sub_cancel, hR, hmask]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_add_left _ _), rfl⟩
  · rw [if_neg hp3, Nat.testBit_shiftRight]
    have e3 : (s d).val = 3 := by omega
    rw [e3] at he
    have e2 : 3 * 4 ^ d.val + enc (Function.update s d (s d + 1)) = enc s := by
      unfold enc
      rw [show (3 + 1) % 4 = 0 from rfl, Nat.zero_mul, Nat.add_zero] at he
      omega
    rw [e2, Nat.testBit_and, hR, hmask]
    rfl

theorem reach_bit {n : Nat} : ∀ k (s t : Fin n → Fin 4) (j : Nat), Reach k s t →
    (layer n j).testBit (enc s) = true → (layer n (j + k)).testBit (enc t) = true := by
  intro k
  induction k with
  | zero => intro s t j h hb; cases h; exact hb
  | succ k ih =>
    intro s t j h hb
    obtain ⟨u, hs, hr⟩ := h
    have := ih u t (j + 1) hr (step_bit s u _ hs hb)
    rw [show j + (k + 1) = j + 1 + k by omega]
    exact this

theorem layer_mono (n : Nat) (x : Nat) : ∀ i j, i ≤ j → (layer n i).testBit x = true →
    (layer n j).testBit x = true := by
  intro i j hij hb
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact hb
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact hb
    · simp only [layer, nxt, Nat.testBit_or, ih (by omega), Bool.true_or]

theorem enc_zero (n : Nat) : enc (fun _ : Fin n => (0 : Fin 4)) = 0 := by
  unfold enc
  have : ∀ k, encK (gv (fun _ : Fin n => (0 : Fin 4))) k = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      have hg : gv (fun _ : Fin n => (0 : Fin 4)) k = 0 := by unfold gv; split <;> rfl
      simp only [encK, ih, hg, Nat.zero_mul, Nat.zero_add]
  exact this n

theorem enc_three (n : Nat) : enc (fun _ : Fin n => (3 : Fin 4)) = 4 ^ n - 1 := by
  unfold enc
  have : ∀ k, k ≤ n → encK (gv (fun _ : Fin n => (3 : Fin 4))) k + 1 = 4 ^ k := by
    intro k; induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro hk
      simp only [encK]
      have h1 := ih (by omega)
      have h2 : gv (fun _ : Fin n => (3 : Fin 4)) k = 3 := by unfold gv; rw [dif_pos (show k < n by omega)]; rfl
      rw [h2, Nat.pow_succ]; omega
  have := this n (Nat.le_refl _)
  omega

theorem lower (n m : Nat) (hm : (layer n m).testBit (4 ^ n - 1) = false) :
    ∀ k, Reach k (fun _ : Fin n => (0 : Fin 4)) (fun _ => 3) → m < k := by
  intro k hk
  have h0 : (layer n 0).testBit (enc (fun _ : Fin n => (0 : Fin 4))) = true := by
    rw [enc_zero]; simp only [layer]; rfl
  have := reach_bit k _ _ 0 hk h0
  rw [Nat.zero_add, enc_three] at this
  apply Nat.lt_of_not_le
  intro hle
  have := layer_mono n _ k m hle this
  rw [hm] at this
  exact Bool.noConfusion this

theorem L7 : ∀ k, Reach k (fun _ : Fin 7 => (0 : Fin 4)) (fun _ => 3) → 232 < k :=
  lower 7 232 (by decide +kernel)
theorem L6 : ∀ k, Reach k (fun _ : Fin 6 => (0 : Fin 4)) (fun _ => 3) → 133 < k :=
  lower 6 133 (by decide +kernel)
theorem L5 : ∀ k, Reach k (fun _ : Fin 5 => (0 : Fin 4)) (fun _ => 3) → 74 < k :=
  lower 5 74 (by decide +kernel)


def movable {n : Nat} (s : Fin n → Fin 4) (d : Fin n) : Bool :=
  (List.finRange n).all fun e => decide (d ≤ e) || (s e != s d && s e != s d + 1)

def pathOK {n : Nat} : List (Fin n) → (Fin n → Fin 4) → (Fin n → Fin 4) → Bool
  | [], s, t => (List.finRange n).all fun i => s i == t i
  | d :: l, s, t => movable s d && pathOK l (Function.update s d (s d + 1)) t

theorem pathOK_reach {n : Nat} : ∀ (l : List (Fin n)) (s t : Fin n → Fin 4),
    pathOK l s t = true → Reach l.length s t := by
  intro l
  induction l with
  | nil =>
    intro s t h
    simp only [pathOK, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at h
    exact funext h
  | cons d l ih =>
    intro s t h
    simp only [pathOK, Bool.and_eq_true] at h
    refine ⟨_, ⟨d, ?_, rfl⟩, ih _ _ h.2⟩
    intro e he
    have h1 := h.1
    simp only [movable, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
    rcases h1 e with h2 | h2
    · exact absurd he (Fin.not_lt.mpr h2)
    · exact h2

theorem pathOK_reach' {n : Nat} (l : List (Fin n)) (k : Nat) (s t : Fin n → Fin 4)
    (h : (pathOK l s t && l.length == k) = true) : Reach k s t := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2]; exact pathOK_reach l s t h.1

def path5_0 : List (Fin 5) := [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 0, 0, 2, 3, 0, 0, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 1, 2]
def path5_1 : List (Fin 5) := [0, 0, 4, 1, 0, 1, 0, 0, 3, 2, 0, 0, 1, 3, 0, 0, 2, 1, 0, 2, 1, 0, 1, 0, 0]
def path5 : List (Fin 5) := path5_0 ++ path5_1
theorem U5 : Reach 75 (fun _ : Fin 5 => (0 : Fin 4)) (fun _ => 3) :=
  pathOK_reach' path5 _ _ _ (by decide +kernel)
def path6_0 : List (Fin 6) := [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 1, 3, 0, 0, 4, 1, 1, 2, 0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 0, 1]
def path6_1 : List (Fin 6) := [1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 2]
def path6_2 : List (Fin 6) := [0, 0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 1, 0, 0]
def path6 : List (Fin 6) := path6_0 ++ path6_1 ++ path6_2
theorem U6 : Reach 134 (fun _ : Fin 6 => (0 : Fin 4)) (fun _ => 3) :=
  pathOK_reach' path6 _ _ _ (by decide +kernel)
def path7_0 : List (Fin 7) := [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 0, 0, 3, 2, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 0]
def path7_1 : List (Fin 7) := [3, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 1, 3, 0, 0, 4, 1]
def path7_2 : List (Fin 7) := [1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 1, 3, 0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 4, 1, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1, 3, 0, 1, 3]
def path7_3 : List (Fin 7) := [0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 0, 2, 1, 0, 0, 3, 2, 0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0]
def path7_4 : List (Fin 7) := [0, 4, 1, 1, 3, 0, 0, 2, 1, 1, 4, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 1, 0, 0]
def path7 : List (Fin 7) := path7_0 ++ path7_1 ++ path7_2 ++ path7_3 ++ path7_4
theorem U7 : Reach 233 (fun _ : Fin 7 => (0 : Fin 4)) (fun _ => 3) :=
  pathOK_reach' path7 _ _ _ (by decide +kernel)
end K8A338089

theorem OMA.solution : OMA.R_oeis_a338089_R1.H2 := by
  have key : ∀ (n M : ℕ), (∀ k, OMA.S_oeis_a338089.Reach k (fun _ : Fin n => (0 : Fin 4)) (fun _ => 3) → M ≤ k) →
      OMA.S_oeis_a338089.Reach M (fun _ : Fin n => (0 : Fin 4)) (fun _ => 3) →
      OMA.S_oeis_a338089.a n = M := by
    intro n M lo up
    unfold OMA.S_oeis_a338089.a
    apply Nat.le_antisymm (Nat.sInf_le up)
    refine le_csInf ?_ ?_
    · exact ⟨M, up⟩
    · intro k hk
      exact lo k hk
  refine ⟨key 5 75 ?_ K8A338089.U5, key 6 134 ?_ K8A338089.U6, key 7 233 ?_ K8A338089.U7⟩
  · intro k h; have := K8A338089.L5 k h; omega
  · intro k h; have := K8A338089.L6 k h; omega
  · intro k h; have := K8A338089.L7 k h; omega
