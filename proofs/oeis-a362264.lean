import OMAStatements.S_oeis_a362264
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Set.Finite.Lattice

open Nat List

namespace A

-- Each block has three low decimal digits. The Boolean selects the digit
-- filling all the remaining places, either 9 or 0.
abbrev Block := Bool × Fin 1000

def f (b : Bool) : ℕ := if b then 9 else 0

def bd (k : ℕ) (p : Block) : List ℕ :=
  digitsAppend 10 3 p.2.val ++ replicate k (f p.1)

lemma bl (k : ℕ) (p : Block) : (bd k p).length = k + 3 := by
  rw [bd, length_append, length_replicate,
    length_digitsAppend (by decide) 3 p.2.isLt, add_comm]

lemma bb (k : ℕ) (p : Block) (d : ℕ) (h : d ∈ bd k p) : d < 10 := by
  rcases mem_append.mp h with h | h
  · exact lt_of_mem_digitsAppend (by decide) 3 d h
  · obtain ⟨_, rfl⟩ := mem_replicate.mp h
    cases p.1 <;> decide

lemma bs (k : ℕ) (p : Block) : k * f p.1 ≤ (bd k p).sum := by
  simp [bd, sum_replicate]

lemma nv (k : ℕ) :
    (ofDigits 10 (replicate k 9) : ℕ) + 1 = 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [replicate_succ, ofDigits_cons, pow_succ, ← ih]
    ring

def bv (t : ℤ) (p : Block) : ℤ :=
  (p.2.val : ℤ) + (if p.1 then t - 1000 else 0)

lemma bve (k : ℕ) (p : Block) :
    ((ofDigits 10 (bd k p) : ℕ) : ℤ) = bv (10 ^ (k + 3)) p := by
  rcases p with ⟨b, a⟩
  rw [bd, ofDigits_append, length_digitsAppend (by decide : 1 < 10) 3 a.isLt,
    digitsAppend, ofDigits_append_replicate_zero, ofDigits_digits]
  cases b with
  | false => simp [f, bv]
  | true =>
    have hn : ((ofDigits 10 (replicate k 9) : ℕ) : ℤ) + 1 = (10 : ℤ) ^ k := by
      exact_mod_cast nv k
    simp only [f, if_true, bv, cast_add, cast_mul,
      cast_pow, cast_ofNat, pow_add]
    linarith

def blk : List Block :=
  [(false,400), (true,960), (true,960), (true,961), (true,962),
   (true,963), (true,964), (true,965), (true,966), (true,967),
   (true,968), (true,969), (true,970), (true,971), (true,972),
   (true,973), (true,974), (true,975), (true,976), (true,977),
   (false,818), (true,978), (true,976), (true,975), (true,974),
   (true,973), (true,972), (true,971), (true,970), (true,969),
   (true,968), (true,967), (true,966), (true,965), (true,964),
   (true,963), (true,962), (true,961), (true,960), (true,959)]

def expansion (k : ℕ) (ps : List Block) : List ℕ :=
  ps.flatMap (bd k) ++ [9, 9, 3]

def v (t : ℤ) : List Block → ℤ
  | [] => 399
  | p :: ps => bv t p + t * v t ps

lemma ec (k : ℕ) (p : Block) (ps : List Block) :
    expansion k (p :: ps) = bd k p ++ expansion k ps := by
  simp [expansion]

lemma ev (k : ℕ) (ps : List Block) :
    ((ofDigits 10 (expansion k ps) : ℕ) : ℤ) = v (10 ^ (k + 3)) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [ec, ofDigits_append, cast_add, cast_mul, cast_pow,
      bl, bve, ih]
    rfl

lemma re (k : ℕ) (ps : List Block) :
    digits 10 (ofDigits 10 (expansion k ps)) = expansion k ps := by
  apply digits_ofDigits _ (by decide)
  · intro d hd
    rcases mem_append.mp hd with hd | hd
    · obtain ⟨p, _, hp⟩ := mem_flatMap.mp hd
      exact bb k p d hp
    · simp only [mem_cons, not_mem_nil, or_false] at hd
      omega
  · intro h
    unfold expansion
    rw [getLast_append_of_right_ne_nil _ _ (by decide)]
    decide

lemma el (k : ℕ) (ps : List Block) :
    (expansion k ps).length = ps.length * (k + 3) + 3 := by
  induction ps with
  | nil => simp [expansion]
  | cons p ps ih =>
    rw [ec, length_append, bl, ih, length_cons, add_mul]
    omega

lemma es (k : ℕ) (ps : List Block) :
    k * (ps.map (fun p => f p.1)).sum ≤ (expansion k ps).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [ec, sum_append, map_cons, sum_cons, mul_add]
    exact Nat.add_le_add (bs k p) ih

def rt (t : ℤ) : ℤ :=
  20 * (t ^ 20 + 1) -
    (t + t^2 + t^3 + t^4 + t^5 + t^6 + t^7 + t^8 + t^9 + t^10 +
     t^11 + t^12 + t^13 + t^14 + t^15 + t^16 + t^17 + t^18 + t^19)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma sv (t : ℤ) : (rt t)^2 = v t blk := by
  norm_num [rt, v, blk, bv]
  ring

lemma wt (k : ℕ) : ∃ n : ℕ,
    (digits 10 (n ^ 2)).length = 40 * (k + 3) + 3 ∧
    k * 342 ≤ (digits 10 (n ^ 2)).sum := by
  let t : ℤ := 10 ^ (k + 3)
  refine ⟨(rt t).natAbs, ?_⟩
  have he : (rt t).natAbs ^ 2 = ofDigits 10 (expansion k blk) := by
    apply Int.ofNat_inj.mp
    rw [cast_pow, Int.natAbs_pow_two, ev, sv]
  rw [he, re, el]
  exact ⟨rfl, es k blk⟩

end A

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a362264.main) := by
  intro hf
  let lengthOfSquare := fun n : ℕ => (digits 10 (n ^ 2)).length
  obtain ⟨B, hB⟩ := (hf.image lengthOfSquare).bddAbove
  obtain ⟨n, hl, hs⟩ := A.wt (B + 200)
  have hn : 83 * (digits 10 (n ^ 2)).length < 10 * (digits 10 (n ^ 2)).sum := by
    omega
  have hb : lengthOfSquare n ≤ B := hB ⟨n, hn, rfl⟩
  change (digits 10 (n ^ 2)).length ≤ B at hb
  omega
