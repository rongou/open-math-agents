import OMAStatements.S_oeis_a337300

/-!
# OEIS A337300: the first disagreement with shortest permutation supersequences

The numerical values are known; see Newey, STAN-CS-73-340 (1973), OEIS A062714,
and the eight-letter computation in https://github.com/vsg/A136094.
We verify the needed bounds independently. No external computation is an axiom.
In particular the argument does not rely on a minimum-frequency classification
of shortest words.

For each putative word of length one below the target, split at its midpoint.
Sort the symbols by multiplicity on each side, breaking ties using their final
occurrence on the left. A missing permutation on a left subset forces complete
coverage of the complementary set on the right. Keeping the last chosen
symbol produces stronger obligations with a prescribed first symbol. The
solver uses one byte per visited search node: zero requests an exhaustive
branch, while a nonzero byte proposes an obstruction among the active heads.
All certificates are checked by kernel reduction; the correctness proof works
for arbitrary input data. At eight letters only the lower bound 52 is needed.
-/

/-! ## Sphere4Packed -/

section
namespace Sphere4Packed

/-- Base 2^w little-endian packing. Width is a theorem parameter, not an unchecked promise. -/
def pack (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => 2^w * pack w n (fun i => f (i+1)) + f 0

def square (w n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  pack (w*n) n (fun i => pack w n (f i))

theorem pack_lt {w n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^w) :
    pack w n f < 2^(w*n) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h0 := h 0 (Nat.zero_lt_succ _)
    have h1 := ih (f := fun i => f (i+1)) (fun i hi => h _ (Nat.succ_lt_succ hi))
    rw [pack, Nat.mul_succ, pow_add, Nat.mul_comm (2^(w*n))]
    exact lt_of_lt_of_le (Nat.add_lt_add_left h0 _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1)

theorem bit_pack {w n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^w)
    {i r : ℕ} (hi : i < n) (hr : r < w) :
    (pack w n f).testBit (w*i+r) = (f i).testBit r := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [pack,Nat.testBit_two_pow_mul_add _ (h 0 (Nat.zero_lt_succ _))]
    cases i with
    | zero => simp [hr]
    | succ i =>
      have he : w*(i+1)+r = w*i+r+w := by ring
      rw [he,if_neg (by omega),Nat.add_sub_cancel]
      exact ih (f := fun i => f (i+1)) (fun i hi => h _ (Nat.succ_lt_succ hi))
        (Nat.lt_of_succ_lt_succ hi)

theorem bit_square {w n : ℕ} {f : ℕ → ℕ → ℕ}
    (h : ∀ i < n, ∀ j < n, f i j < 2^w)
    {i j r : ℕ} (hi : i < n) (hj : j < n) (hr : r < w) :
    (square w n f).testBit (w*n*i+(w*j+r)) = (f i j).testBit r := by
  have hr' : w*j+r < w*n := lt_of_lt_of_le (Nat.add_lt_add_left hr _)
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj)
  unfold square
  rw [bit_pack (fun i h' => pack_lt (h i h')) hi hr',bit_pack (h i hi) hj hr]

theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    pack w n f + pack w n g = pack w n (fun k => f k + g k) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [← ih (fun k => f (k+1)) (fun k => g (k+1))]
    ring

theorem pack_scale (w n a : ℕ) (f : ℕ → ℕ) :
    a * pack w n f = pack w n (fun k => a*f k) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [← ih (fun k => f (k+1))]
    ring

theorem pack_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    pack w n f = pack w n g := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,ih (fun i hi => h (i+1) (Nat.succ_lt_succ hi)),h 0 (by omega)]

theorem square_add (w n : ℕ) (f g : ℕ → ℕ → ℕ) :
    square w n f + square w n g = square w n (fun i j => f i j + g i j) := by
  simp only [square,pack_add]

theorem square_scale (w n a : ℕ) (f : ℕ → ℕ → ℕ) :
    a * square w n f = square w n (fun i j => a*f i j) := by
  simp only [square,pack_scale]

theorem square_congr {w n : ℕ} {f g : ℕ → ℕ → ℕ}
    (h : ∀ i < n, ∀ j < n, f i j = g i j) :
    square w n f = square w n g :=
  pack_congr fun i hi => pack_congr (h i hi)

theorem square_outer (w n : ℕ) (f g : ℕ → ℕ) :
    pack (w*n) n f * pack w n g = square w n (fun i j => f i * g j) := by
  rw [Nat.mul_comm,pack_scale]
  apply pack_congr
  intro i _
  rw [Nat.mul_comm,pack_scale]

/-- The diagonal mask keeps one bit per row, at the (i,i)-th lane. -/
def diagMask (t k : ℕ) := pack ((t+1)*(k+1)) k (fun _ => 2^t)

def bias (t k : ℕ) := square (t+1) k (fun _ _ => 2^t)

def diagCert (t k left right U V : ℕ) : Bool :=
  let mask := diagMask t k &&& (2^t * (U * V))
  (mask &&& (bias t k + left - right)) == mask

theorem test_diag {t k i : ℕ} (hi : i < k) :
    (diagMask t k).testBit ((t+1)*k*i+((t+1)*i+t)) = true := by
  have hn : t < (t+1)*(k+1) := by rw [Nat.mul_succ]; omega
  have hp : 2^t < (2 : ℕ)^((t+1)*(k+1)) :=
    Nat.pow_lt_pow_right (by decide) hn
  unfold diagMask
  rw [show (t+1)*k*i+((t+1)*i+t) = (t+1)*(k+1)*i+t by ring,
    bit_pack (fun _ _ => hp) hi hn]
  exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (le_refl _)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t))

theorem diagCert_sound {t k : ℕ} {f g : ℕ → ℕ → ℕ} {u v : ℕ → ℕ}
    (hu : ∀ i < k, u i ≤ 1) (hv : ∀ i < k, v i ≤ 1)
    (hf : ∀ i < k, ∀ j < k, f i j < 2^t)
    (hg : ∀ i < k, ∀ j < k, g i j < 2^t)
    (cert : diagCert t k (square (t+1) k f) (square (t+1) k g)
      (pack ((t+1)*k) k u) (pack (t+1) k v) = true)
    (i : ℕ) (hi : i < k) (hui : u i = 1) (hvi : v i = 1) :
    g i i ≤ f i i := by
  let F := fun i j => 2^t + f i j - g i j
  have hF : ∀ i < k, ∀ j < k, F i j < 2^(t+1) := by
    intro i hi j hj
    have h := hf i hi j hj
    dsimp [F]
    rw [pow_succ]
    omega
  have e : bias t k + square (t+1) k f = square (t+1) k F + square (t+1) k g := by
    unfold bias
    rw [square_add,square_add]
    apply square_congr
    intro i hi j hj
    have h := hg i hi j hj
    dsimp [F]
    omega
  have hp : 2^t < (2:ℕ)^(t+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t)
  have hM : ∀ i < k, ∀ j < k, 2^t * (u i * v j) < 2^(t+1) := by
    intro i hi j hj
    have h := Nat.mul_le_mul (hu i hi) (hv j hj)
    have hh : 2^t * (u i * v j) ≤ 2^t := by simpa using Nat.mul_le_mul_left (2^t) h
    exact lt_of_le_of_lt hh hp
  unfold diagCert at cert
  simp only [beq_iff_eq, square_outer, square_scale, e, Nat.add_sub_cancel] at cert
  have h := congrArg (fun q : ℕ => q.testBit ((t+1)*k*i+((t+1)*i+t))) cert
  simp only [Nat.testBit_and, test_diag hi, bit_square hM hi hi (Nat.lt_succ_self t),
    hui,hvi,Nat.mul_one, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (le_refl _) hp,
    bit_square hF hi hi (Nat.lt_succ_self t), Bool.true_and] at h
  have hh := Nat.ge_two_pow_of_testBit h
  have hh' := hg i hi i hi
  dsimp [F] at hh
  omega


theorem pack_zero (w n : ℕ) : pack w n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack,ih,mul_zero,add_zero]

theorem square_zero (w n : ℕ) : square w n (fun _ _ => 0) = 0 := by
  simp only [square, pack_zero]

theorem square_sum {I : Type*} (s : Finset I) (w n : ℕ) (f : I → ℕ → ℕ → ℕ) :
    (∑ a ∈ s, square w n (f a)) = square w n (fun i j => ∑ a ∈ s, f a i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [square_zero]
  | @insert a s h ih => simp only [Finset.sum_insert h,ih,square_add]

theorem bilinear_pack {I : Type*} (s : Finset I) (w n : ℕ) (a : I → ℕ)
    (f g : I → ℕ → ℕ) :
    (∑ l ∈ s, a l * (pack (w*n) n (f l) * pack w n (g l))) =
      square w n (fun i j => ∑ l ∈ s, a l * (f l i * g l j)) := by
  simp only [square_outer,square_scale,square_sum]
/-- A bilinear form stored as a short list of (coefficient, row column, column column). -/
abbrev Poly := List (ℤ × ℕ × ℕ)

def evalNat (neg : Bool) (x y : ℕ → ℕ) : Poly → ℕ
  | [] => 0
  | (z,a,b)::p => (if neg then -z else z).toNat * (x a * y b) + evalNat neg x y p

def evalInt (x y : ℕ → ℕ) : Poly → ℤ
  | [] => 0
  | (z,a,b)::p => z * ((x a:ℤ) * (y b:ℤ)) + evalInt x y p

theorem evalInt_eq (x y : ℕ → ℕ) (p : Poly) :
    evalInt x y p = (evalNat false x y p:ℤ) - (evalNat true x y p:ℤ) := by
  induction p with
  | nil => simp [evalNat,evalInt]
  | cons head p ih =>
    obtain ⟨z,a,b⟩ := head
    have hz : (z.toNat:ℤ) - ((-z).toNat:ℤ) = z := by omega
    simp only [evalInt,evalNat,ih,↓reduceIte,Bool.false_eq_true,Int.natCast_add,Int.natCast_mul]
    linear_combination -((x a : ℤ)*(y b:ℤ))*hz

theorem evalNat_mono {x y X Y : ℕ → ℕ} (hx : ∀ i, x i ≤ X i) (hy : ∀ i, y i ≤ Y i)
    (neg : Bool) (p : Poly) : evalNat neg x y p ≤ evalNat neg X Y p := by
  induction p with
  | nil => rfl
  | cons head p ih =>
    obtain ⟨z,a,b⟩ := head
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hx a) (hy b))) ih

theorem eval_pack (t k : ℕ) (neg : Bool) (x y : ℕ → ℕ → ℕ) (p : Poly) :
    evalNat neg (fun a => pack (t*k) k (fun i => x i a)) (fun b => pack t k (fun j => y j b)) p =
      square t k (fun i j => evalNat neg (x i) (y j) p) := by
  induction p with
  | nil => simp [evalNat,square_zero]
  | cons head p ih =>
    obtain ⟨z,a,b⟩ := head
    simp only [evalNat,ih, square_outer,square_scale,square_add]

def bound (t : ℕ) (X Y : ℕ → ℕ) (p : Poly) : Bool :=
  decide (evalNat false X Y p < 2^t ∧ evalNat true X Y p < 2^t)

def evalCheck (t k U V : ℕ) (A B : ℕ → ℕ) (p : Poly) : Bool :=
  diagCert t k (evalNat false A B p) (evalNat true A B p) U V

theorem lane_sound {t k : ℕ} {p : Poly} {x y : ℕ → ℕ → ℕ} {u v X Y : ℕ → ℕ}
    (hu : ∀ i < k, u i ≤ 1) (hv : ∀ i < k, v i ≤ 1)
    (hx : ∀ i < k, ∀ a, x i a ≤ X a)
    (hy : ∀ i < k, ∀ b, y i b ≤ Y b)
    (hb : bound t X Y p = true)
    (hc : evalCheck t k (pack ((t+1)*k) k u) (pack (t+1) k v)
      (fun a => pack ((t+1)*k) k (fun i => x i a))
      (fun b => pack (t+1) k (fun j => y j b)) p = true)
    (i : ℕ) (hi : i < k) (hui : u i = 1) (hvi : v i = 1) :
    0 ≤ evalInt (x i) (y i) p := by
  unfold bound at hb
  have hb' := of_decide_eq_true hb
  unfold evalCheck at hc
  rw [eval_pack _ _ false x y,eval_pack _ _ true x y] at hc
  have ht := diagCert_sound hu hv
    (f := fun i j => evalNat false (x i) (y j) p)
    (g := fun i j => evalNat true (x i) (y j) p)
    (fun i hi j hj => lt_of_le_of_lt (evalNat_mono (hx i hi) (hy j hj) _ _) hb'.1)
    (fun i hi j hj => lt_of_le_of_lt (evalNat_mono (hx i hi) (hy j hj) _ _) hb'.2)
    hc i hi hui hvi
  rw [evalInt_eq]
  omega

end Sphere4Packed
end

/-! ## A337Pack -/

section
open scoped BigOperators

namespace A337

def bitCode (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2^i

def lane (x s : ℕ) : ℕ := (x >>> (8*s)) % 256

def Packed (n x : ℕ) (f : Finset ℕ → ℕ) : Prop :=
  x < 256^(2^n) ∧ ∀ S ⊆ Finset.range n, lane x (bitCode S)=f S

theorem testBit_bitCode (S : Finset ℕ) (i : ℕ) :
    (bitCode S).testBit i = true ↔ i ∈ S := by
  calc
    (bitCode S).testBit i = true ↔ i ∈ (bitCode S).bitIndices :=
      Nat.mem_bitIndices.symm
    _ ↔ i ∈ (bitCode S).bitIndices.toFinset := List.mem_toFinset.symm
    _ ↔ i ∈ S := by rw [show (bitCode S).bitIndices.toFinset = S from
      Finset.equivBitIndices.apply_symm_apply S]

private theorem sum_range_lt (n : ℕ) : (∑ i ∈ Finset.range n, 2^i) < 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem bitCode_lt_iff (S : Finset ℕ) (n : ℕ) :
    bitCode S < 2^n ↔ S ⊆ Finset.range n := by
  constructor
  · intro h i hi
    apply Finset.mem_range.mpr
    by_contra! hn
    have hb := (testBit_bitCode S i).2 hi
    have hp : 2^i ≤ bitCode S := Nat.ge_two_pow_of_testBit hb
    exact (not_le_of_gt h) ((Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hp)
  · intro h
    calc
      bitCode S ≤ ∑ i ∈ Finset.range n, 2^i :=
        Finset.sum_le_sum_of_subset_of_nonneg h (by intros; exact Nat.zero_le _)
      _ < 2^n := sum_range_lt n

theorem exists_bitCode {s n : ℕ} (hs : s < 2^n) :
    ∃ S ⊆ Finset.range n, bitCode S = s := by
  refine ⟨Finset.equivBitIndices s, ?_, ?_⟩
  · apply (bitCode_lt_iff _ _).1
    change Finset.equivBitIndices.symm (Finset.equivBitIndices s) < 2^n
    simpa using hs
  · exact Finset.equivBitIndices.symm_apply_apply s

end A337
end

/-! ## A337Constants -/

section
namespace A337

def lim : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | 4 => 12
  | 5 => 19 | 6 => 28 | 7 => 39 | _ => 52

def packLanes : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | m+1, f => packLanes m f + f m * 256^m

def constLane (n v : ℕ) : ℕ := packLanes (2^n) (fun _ => v)
def inLane (n i : ℕ) : ℕ := packLanes (2^n) (fun s => if s.testBit i then 1 else 0)
def outLane (n i : ℕ) : ℕ := packLanes (2^n) (fun s => if s.testBit i then 0 else 1)
def limLane (n : ℕ) : ℕ := packLanes (2^n) (fun s => lim s.bitIndices.length)
def revLimLane (n : ℕ) : ℕ := packLanes (2^n) (fun s => lim (n - s.bitIndices.length))
def fourLane (n : ℕ) : ℕ := packLanes (2^n) (fun s => if s.bitIndices.length = 4 then 128 else 0)
def revFourLane (n : ℕ) : ℕ :=
  packLanes (2^n) (fun s => if n - s.bitIndices.length = 4 then 128 else 0)

theorem lim_le (n : ℕ) : lim n ≤ 52 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | _+8 => exact le_rfl

theorem packLanes_lt (m : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 256) :
    packLanes m f < 256^m := by
  induction m with
  | zero => simp [packLanes]
  | succ m ih =>
    rw [packLanes, pow_succ]
    have h := Nat.mul_le_mul_right (256^m) (show f m ≤ 255 from by have := hf m; omega)
    omega

theorem lane_packLanes (m : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 256)
    (s : ℕ) (hs : s < m) : lane (packLanes m f) s = f s := by
  have he : (2:ℕ)^(8*s) = 256^s := by rw [pow_mul]; rfl
  induction m with
  | zero => omega
  | succ m ih =>
    rw [lane, Nat.shiftRight_eq_div_pow, he, packLanes]
    by_cases h : s = m
    · subst s
      rw [Nat.mul_comm (f m), Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (packLanes_lt m f hf), Nat.zero_add, Nat.mod_eq_of_lt (hf m)]
    · have hsm : s < m := by omega
      have hm : m = s + (m-s-1+1) := by omega
      have he' : (256:ℕ)^m = 256^s * (256^(m-s-1) * 256) := by
        conv_lhs => rw [hm]
        rw [pow_add, pow_succ]
      rw [he', ← Nat.mul_assoc, Nat.mul_comm (f m), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (by positivity)]
      have hin : f m * (256^(m-s-1) * 256) = 256 * (f m * 256^(m-s-1)) := by ac_rfl
      rw [hin, Nat.add_mul_mod_self_left]
      simpa only [lane, Nat.shiftRight_eq_div_pow, he] using ih hsm

theorem packed_of_formula (n : ℕ) (f : ℕ → ℕ) (g : Finset ℕ → ℕ)
    (hf : ∀ i, f i < 256)
    (hg : ∀ S ⊆ Finset.range n, f (bitCode S) = g S) :
    Packed n (packLanes (2^n) f) g := by
  refine ⟨packLanes_lt _ _ hf, ?_⟩
  intro S hS
  rw [lane_packLanes _ _ hf _ ((bitCode_lt_iff S n).2 hS), hg S hS]

theorem card_bitCode (S : Finset ℕ) : (bitCode S).bitIndices.length = S.card := by
  have e : (bitCode S).bitIndices.toFinset = S :=
    Finset.equivBitIndices.apply_symm_apply S
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup, e]

theorem packed_constLane (n v : ℕ) (hv : v < 256) :
    Packed n (constLane n v) (fun _ => v) :=
  packed_of_formula n _ _ (fun _ => hv) (fun _ _ => rfl)

theorem packed_inLane (n i : ℕ) :
    Packed n (inLane n i) (fun S => if i ∈ S then 1 else 0) := by
  apply packed_of_formula
  · intro s
    split <;> decide
  · intro S _
    simp only [testBit_bitCode]

theorem packed_outLane (n i : ℕ) :
    Packed n (outLane n i) (fun S => if i ∈ S then 0 else 1) := by
  apply packed_of_formula
  · intro s
    split <;> decide
  · intro S _
    simp only [testBit_bitCode]

theorem packed_limLane (n : ℕ) :
    Packed n (limLane n) (fun S => lim S.card) := by
  apply packed_of_formula
  · intro s
    exact (lim_le _).trans_lt (by decide)
  · intro S _
    rw [card_bitCode]

private theorem card_compl {n : ℕ} {S : Finset ℕ} (hs : S ⊆ Finset.range n) :
    (Finset.range n \ S).card = n - S.card := by
  simpa only [Finset.card_range] using Finset.card_sdiff_of_subset hs

theorem packed_revLimLane (n : ℕ) :
    Packed n (revLimLane n) (fun S => lim (Finset.range n \ S).card) := by
  apply packed_of_formula
  · intro s
    exact (lim_le _).trans_lt (by decide)
  · intro S hs
    rw [card_bitCode, card_compl hs]

theorem packed_fourLane (n : ℕ) :
    Packed n (fourLane n) (fun S => if S.card = 4 then 128 else 0) := by
  apply packed_of_formula
  · intro s
    split <;> decide
  · intro S _
    rw [card_bitCode]

theorem packed_revFourLane (n : ℕ) :
    Packed n (revFourLane n) (fun S => if (Finset.range n \ S).card = 4 then 128 else 0) := by
  apply packed_of_formula
  · intro s
    split <;> decide
  · intro S hs
    rw [card_bitCode, card_compl hs]

end A337
end

/-! ## A337FastConstant -/

section
namespace A337

private def inLane7 : ℕ → ℕ
  | 0 => 0x100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100
  | 1 => 0x101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000
  | 2 => 0x101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000
  | 3 => 0x101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000
  | 4 => 0x101010101010101010101010101010100000000000000000000000000000000010101010101010101010101010101010000000000000000000000000000000001010101010101010101010101010101000000000000000000000000000000000101010101010101010101010101010100000000000000000000000000000000
  | 5 => 0x101010101010101010101010101010101010101010101010101010101010101000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | i => inLane 7 i

private theorem inLane7_eq (i : ℕ) : inLane7 i = inLane 7 i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +kernel
  | _+7 => rfl

private def inLane8 : ℕ → ℕ
  | 0 => 0x1000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100
  | 1 => 0x1010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000
  | 2 => 0x1010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000
  | 3 => 0x1010101010101010000000000000000010101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000
  | 4 => 0x1010101010101010101010101010101000000000000000000000000000000000101010101010101010101010101010100000000000000000000000000000000010101010101010101010101010101010000000000000000000000000000000001010101010101010101010101010101000000000000000000000000000000000101010101010101010101010101010100000000000000000000000000000000010101010101010101010101010101010000000000000000000000000000000001010101010101010101010101010101000000000000000000000000000000000101010101010101010101010101010100000000000000000000000000000000
  | 5 => 0x1010101010101010101010101010101010101010101010101010101010101010000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | i => inLane 8 i

private theorem inLane8_eq (i : ℕ) : inLane8 i = inLane 8 i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +kernel
  | _+8 => rfl

def fastInLane (n i : ℕ) : ℕ :=
  if n = 8 then inLane8 i else if n = 7 then inLane7 i else inLane n i

theorem fastInLane_eq : fastInLane = inLane := by
  funext n i
  by_cases h8 : n = 8
  · subst n; simp [fastInLane, inLane8_eq]
  by_cases h7 : n = 7
  · subst n; simp [fastInLane, inLane7_eq]
  · simp [fastInLane,h8,h7]

private def outLane7 : ℕ → ℕ
  | 0 => 0x1000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 1 => 0x10100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101
  | 2 => 0x1010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101
  | 3 => 0x10101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101
  | 4 => 0x1010101010101010101010101010101000000000000000000000000000000000101010101010101010101010101010100000000000000000000000000000000010101010101010101010101010101010000000000000000000000000000000001010101010101010101010101010101
  | 5 => 0x10101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101
  | 6 => 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
  | i => outLane 7 i

private theorem outLane7_eq (i : ℕ) : outLane7 i = outLane 7 i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +kernel
  | _+7 => rfl

private def outLane8 : ℕ → ℕ
  | 0 => 0x10001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
  | 1 => 0x101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101000001010000010100000101
  | 2 => 0x10101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101
  | 3 => 0x101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101000000000000000001010101010101010000000000000000010101010101010100000000000000000101010101010101
  | 4 => 0x10101010101010101010101010101010000000000000000000000000000000001010101010101010101010101010101000000000000000000000000000000000101010101010101010101010101010100000000000000000000000000000000010101010101010101010101010101010000000000000000000000000000000001010101010101010101010101010101000000000000000000000000000000000101010101010101010101010101010100000000000000000000000000000000010101010101010101010101010101010000000000000000000000000000000001010101010101010101010101010101
  | 5 => 0x101010101010101010101010101010101010101010101010101010101010101000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101
  | 6 => 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
  | 7 => 0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
  | i => outLane 8 i

private theorem outLane8_eq (i : ℕ) : outLane8 i = outLane 8 i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide +kernel
  | _+8 => rfl

def fastOutLane (n i : ℕ) : ℕ :=
  if n = 8 then outLane8 i else if n = 7 then outLane7 i else outLane n i

theorem fastOutLane_eq : fastOutLane = outLane := by
  funext n i
  by_cases h8 : n = 8
  · subst n; simp [fastOutLane, outLane8_eq]
  by_cases h7 : n = 7
  · subst n; simp [fastOutLane, outLane7_eq]
  · simp [fastOutLane,h8,h7]

def fastFourLane (n : ℕ) : ℕ :=
  if n = 8 then 0x80000000000000008000000080008080000000000000000080000000800080800000000080008080000080800080000000000000000000008000000080008080000000008000808000008080008000000000000080008080000080800080000000008080008000000080000000000000000000000000000080000000800080800000000080008080000080800080000000000000800080800000808000800000000080800080000000800000000000000000000080008080000080800080000000008080008000000080000000000000000080800080000000800000000000000080000000000000000000000000000000
  else if n = 7 then 0x80000000800080800000000080008080000080800080000000000000800080800000808000800000000080800080000000800000000000000000000080008080000080800080000000008080008000000080000000000000000080800080000000800000000000000080000000000000000000000000000000
  else fourLane n

private theorem fastFourLane_at7 : fastFourLane 7 = fourLane 7 := by decide +kernel
private theorem fastFourLane_at8 : fastFourLane 8 = fourLane 8 := by decide +kernel

theorem fastFourLane_eq : fastFourLane = fourLane := by
  funext n
  by_cases h8 : n = 8
  · subst n; exact fastFourLane_at8
  by_cases h7 : n = 7
  · subst n; exact fastFourLane_at7
  · simp [fastFourLane, h8, h7]

def fastRevFourLane (n : ℕ) : ℕ :=
  if n = 8 then 0x80000000000000008000000080008080000000000000000080000000800080800000000080008080000080800080000000000000000000008000000080008080000000008000808000008080008000000000000080008080000080800080000000008080008000000080000000000000000000000000000080000000800080800000000080008080000080800080000000000000800080800000808000800000000080800080000000800000000000000000000080008080000080800080000000008080008000000080000000000000000080800080000000800000000000000080000000000000000000000000000000
  else if n = 7 then 0x8000000000000000800000008000808000000000000000008000000080008080000000008000808000008080008000000000000000000000800000008000808000000000800080800000808000800000000000008000808000008080008000000000808000800000008000000000000000
  else revFourLane n

private theorem fastRevFourLane_at7 : fastRevFourLane 7 = revFourLane 7 := by decide +kernel
private theorem fastRevFourLane_at8 : fastRevFourLane 8 = revFourLane 8 := by decide +kernel

theorem fastRevFourLane_eq : fastRevFourLane = revFourLane := by
  funext n
  by_cases h8 : n = 8
  · subst n; exact fastRevFourLane_at8
  by_cases h7 : n = 7
  · subst n; exact fastRevFourLane_at7
  · simp [fastRevFourLane, h8, h7]

def fastLimLane (n : ℕ) : ℕ :=
  if n = 8 then 0x3427271c271c1c13271c1c131c13130c271c1c131c13130c1c13130c130c0c07271c1c131c13130c1c13130c130c0c071c13130c130c0c07130c0c070c070703271c1c131c13130c1c13130c130c0c071c13130c130c0c07130c0c070c0707031c13130c130c0c07130c0c070c070703130c0c070c0707030c07070307030301271c1c131c13130c1c13130c130c0c071c13130c130c0c07130c0c070c0707031c13130c130c0c07130c0c070c070703130c0c070c0707030c070703070303011c13130c130c0c07130c0c070c070703130c0c070c0707030c07070307030301130c0c070c0707030c070703070303010c070703070303010703030103010100
  else if n = 7 then 0x271c1c131c13130c1c13130c130c0c071c13130c130c0c07130c0c070c0707031c13130c130c0c07130c0c070c070703130c0c070c0707030c070703070303011c13130c130c0c07130c0c070c070703130c0c070c0707030c07070307030301130c0c070c0707030c070703070303010c070703070303010703030103010100
  else limLane n

private theorem fastLimLane_at7 : fastLimLane 7 = limLane 7 := by decide +kernel
private theorem fastLimLane_at8 : fastLimLane 8 = limLane 8 := by decide +kernel

theorem fastLimLane_eq : fastLimLane = limLane := by
  funext n
  by_cases h8 : n = 8
  · subst n; exact fastLimLane_at8
  by_cases h7 : n = 7
  · subst n; exact fastLimLane_at7
  · simp [fastLimLane, h8, h7]

def fastRevLimLane (n : ℕ) : ℕ :=
  if n = 8 then 0x1010301030307010303070307070c010303070307070c0307070c070c0c13010303070307070c0307070c070c0c130307070c070c0c13070c0c130c13131c010303070307070c0307070c070c0c130307070c070c0c13070c0c130c13131c0307070c070c0c13070c0c130c13131c070c0c130c13131c0c13131c131c1c27010303070307070c0307070c070c0c130307070c070c0c13070c0c130c13131c0307070c070c0c13070c0c130c13131c070c0c130c13131c0c13131c131c1c270307070c070c0c13070c0c130c13131c070c0c130c13131c0c13131c131c1c27070c0c130c13131c0c13131c131c1c270c13131c131c1c27131c1c271c272734
  else if n = 7 then 0x1010301030307010303070307070c010303070307070c0307070c070c0c13010303070307070c0307070c070c0c130307070c070c0c13070c0c130c13131c010303070307070c0307070c070c0c130307070c070c0c13070c0c130c13131c0307070c070c0c13070c0c130c13131c070c0c130c13131c0c13131c131c1c27
  else revLimLane n

private theorem fastRevLimLane_at7 : fastRevLimLane 7 = revLimLane 7 := by decide +kernel
private theorem fastRevLimLane_at8 : fastRevLimLane 8 = revLimLane 8 := by decide +kernel

theorem fastRevLimLane_eq : fastRevLimLane = revLimLane := by
  funext n
  by_cases h8 : n = 8
  · subst n; exact fastRevLimLane_at8
  by_cases h7 : n = 7
  · subst n; exact fastRevLimLane_at7
  · simp [fastRevLimLane, h8, h7]

private theorem packLanes_const_scale (m v : ℕ) :
    packLanes m (fun _ => v) = v * packLanes m (fun _ => 1) := by
  induction m with
  | zero => simp [packLanes]
  | succ m ih =>
    simp [packLanes, ih, Nat.mul_add]

theorem constLane_scale (n v : ℕ) : constLane n v = v * constLane n 1 :=
  packLanes_const_scale (2^n) v

private def tick7 : ℕ := 0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
private theorem tick7_eq : tick7 = constLane 7 1 := by decide +kernel
private def tick8 : ℕ := 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
private theorem tick8_eq : tick8 = constLane 8 1 := by decide +kernel

def fastConstLane (n v : ℕ) : ℕ :=
  if n = 8 then v * tick8 else if n = 7 then v * tick7 else constLane n v

theorem fastConstLane_eq : fastConstLane = constLane := by
  funext n v
  by_cases h8 : n = 8
  · subst n; simp [fastConstLane,tick8_eq,constLane_scale 8 v]
  by_cases h7 : n = 7
  · subst n; simp [fastConstLane,tick7_eq,constLane_scale 7 v]
  · simp [fastConstLane,h8,h7]

end A337
end

/-! ## A337Caps -/

section
namespace A337
open scoped BigOperators

def Univ (A : Finset ℕ) (w : List ℕ) : Prop :=
  ∀ v : List ℕ, v.Nodup → v.toFinset = A → v.Sublist w

def capSum (A : Finset ℕ) (w : List ℕ) : ℕ :=
  ∑ a ∈ A, w.count a

end A337
end

/-! ## A337EnumDef -/

section
namespace A337

def suffixLo (p q : List ℕ) : ℕ :=
  let j := q.length
  if 0 < j ∧ p.getD (j-1) 0 = p.getD j 0 then q.getD (j-1) 1 else 1

/-- The remaining fuel is the exact number of entries to append. -/
def enumSuffix (keep : List ℕ → List ℕ → ℕ → Bool)
    (poss : List ℕ → List ℕ → Bool) (p : List ℕ) :
    ℕ → List ℕ → ℕ → Bool
  | 0, q, rem => rem == 0 && keep p q rem && poss p q
  | r+1, q, rem =>
    if r+1 > rem then false else
      keep p q rem &&
      let lo := if r = 0 then max (suffixLo p q) rem else suffixLo p q
      (List.range' lo (rem-r+1-lo)).any fun x =>
        enumSuffix keep poss p r (q ++ [x]) (rem-x)

/-- Choose the positive nondecreasing left counts, then enumerate right counts. -/
def enumPrefix (Q : ℕ) (keep : List ℕ → List ℕ → ℕ → Bool)
    (poss : List ℕ → List ℕ → Bool) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, p, rem, _ => rem == 0 && enumSuffix keep poss p p.length [] Q
  | r+1, p, rem, lo =>
    (List.range' lo (rem/(r+1)+1-lo)).any fun x =>
      enumPrefix Q keep poss r (p ++ [x]) (rem-x) x

def enumerate (n P Q : ℕ) (keep : List ℕ → List ℕ → ℕ → Bool)
    (poss : List ℕ → List ℕ → Bool) : Bool :=
  enumPrefix Q keep poss n [] P 1

end A337
end

/-! ## A337ReadDef -/

section
namespace A337

/-- Data are consumed in list order. Zero is sticky and represents an invalid certificate. -/
def readAll : List ℕ → (ℕ → ℕ → ℕ) → ℕ → ℕ
  | [], _, d => d
  | a :: as, f, d => if d = 0 then 0 else readAll as f (f a d)

def readSuffix (keep : List ℕ → List ℕ → ℕ → Bool)
    (poss : List ℕ → List ℕ → ℕ → ℕ) (p : List ℕ) :
    ℕ → List ℕ → ℕ → ℕ → ℕ
  | 0, q, rem, d =>
    if d = 0 then 0 else
      if rem == 0 && keep p q rem then poss p q d else d
  | r+1, q, rem, d =>
    if r+1 > rem then d else
      if keep p q rem then
        let lo := if r = 0 then max (suffixLo p q) rem else suffixLo p q
        readAll (List.range' lo (rem-r+1-lo))
          (fun x => readSuffix keep poss p r (q ++ [x]) (rem-x)) d
      else d

def readPrefix (Q : ℕ) (keep : List ℕ → List ℕ → ℕ → Bool)
    (poss : List ℕ → List ℕ → ℕ → ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, p, rem, _, d => if rem = 0 then readSuffix keep poss p p.length [] Q d else d
  | r+1, p, rem, lo, d => readAll (List.range' lo (rem/(r+1)+1-lo))
      (fun x => readPrefix Q keep poss r (p ++ [x]) (rem-x) x) d

def readSearch (n P Q : ℕ) (keep : List ℕ → List ℕ → ℕ → Bool)
    (poss : List ℕ → List ℕ → ℕ → ℕ) (d : ℕ) : ℕ :=
  readPrefix Q keep poss n [] P 1 d

end A337
end

/-! ## A337BadDef -/

section
namespace A337

def Prior (n : ℕ) : Prop :=
  ∀ (A : Finset ℕ) (w : List ℕ), A.card < n → Univ A w → lim A.card ≤ capSum A w

def badMask (n : ℕ) (right : Bool) (i : ℕ) : ℕ :=
  if right then outLane n i else inLane n i

def badLoad (n : ℕ) (right : Bool) (counts : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => badLoad n right counts k + counts[k]?.getD 0 * badMask n right k

def badEq (n : ℕ) (right : Bool) (counts : List ℕ) : ℕ → ℕ
  | 0 => if right then revFourLane n else fourLane n
  | k+1 =>
      if counts[k]?.getD 0 = 3 then badEq n right counts k
      else badEq n right counts k &&& (128 * badMask n (!right) k)

def bad (n : ℕ) (right : Bool) (counts : List ℕ) : ℕ :=
  let flag := constLane n 128
  let base := if right then revLimLane n else limLane n
  let v := flag - base + badLoad n right counts n
  badEq n right counts n ||| (flag - (flag &&& v))

end A337
end

/-! ## A337FeasDef -/

section
namespace A337

def feasReserve (q todo : List ℕ) : List ℕ :=
  q.mapIdx fun i c => c - if i ∈ todo then 1 else 0

def feasTodo (n : ℕ) (g : List ℕ) : List ℕ :=
  (List.range n).filter fun i => g[i]?.getD 0 != 0

def feasGo (n : ℕ) (g q : List ℕ) : ℕ → List ℕ → Bool
  | 0, todo => todo.isEmpty
  | k+1, todo =>
    if todo.isEmpty then true else
    let f := bad n true (feasReserve q todo)
    match todo.find? (fun i => (f &&& g[i]?.getD 0) == 0) with
    | none => false
    | some i => feasGo n g q k (todo.erase i)

def feasible (n : ℕ) (g q : List ℕ) : Bool :=
  let todo := feasTodo n g
  todo.all (fun i => q[i]?.getD 0 != 0) && feasGo n g q n todo

end A337
end

/-! ## A337BlockDef -/

section
namespace A337

def blockTodo (n tag : ℕ) : List ℕ :=
  (List.range n).filter (fun i => tag.testBit i)

def blocked (n : ℕ) (g q : List ℕ) (tag : ℕ) : Bool :=
  let todo := blockTodo n tag
  !todo.isEmpty &&
    (todo.all (fun i => g[i]?.getD 0 != 0) &&
      (todo.any (fun i => q[i]?.getD 0 == 0) ||
        let b := bad n true (feasReserve q todo)
        todo.all (fun i => (b &&& g[i]?.getD 0) != 0)))

end A337
end

/-! ## A337PackOps -/

section
namespace A337

theorem lane_lt (x s : ℕ) : lane x s < 256 := Nat.mod_lt _ (by decide)

theorem lane_testBit (x s r : ℕ) (hr : r < 8) :
    (lane x s).testBit r = x.testBit (8*s+r) := by
  unfold lane
  rw [show (256 : ℕ) = 2^8 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [hr]

theorem lane_ext {x y : ℕ} {s t : ℕ}
    (h : ∀ r < 8, x.testBit (8*s+r) = y.testBit (8*t+r)) :
    lane x s = lane y t := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 8
  · rw [lane_testBit _ _ _ hr,lane_testBit _ _ _ hr,h r hr]
  · have h' : (8 : ℕ) ≤ r := by omega
    have hb : (256 : ℕ) ≤ 2^r := Nat.pow_le_pow_right Nat.zero_lt_two h'
    rw [Nat.testBit_lt_two_pow ((lane_lt x s).trans_le hb),
      Nat.testBit_lt_two_pow ((lane_lt y t).trans_le hb)]

theorem lane_pack {m i : ℕ} {g : ℕ → ℕ}
    (hg : ∀ j < m, g j < 256) (hi : i < m) :
    lane (Sphere4Packed.pack 8 m g) i = g i := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 8
  · rw [lane_testBit _ _ _ hr,Sphere4Packed.bit_pack (by exact hg) hi hr]
  · have h' : (8 : ℕ) ≤ r := by omega
    have hb : (256 : ℕ) ≤ 2^r := Nat.pow_le_pow_right Nat.zero_lt_two h'
    rw [Nat.testBit_lt_two_pow ((lane_lt _ _).trans_le hb),
      Nat.testBit_lt_two_pow ((hg _ hi).trans_le hb)]

theorem lane_pack_eq (m x : ℕ) (hx : x < 256^m) :
    Sphere4Packed.pack 8 m (lane x) = x := by
  have htail : Sphere4Packed.pack 8 m (lane x) < 2^(8*m) :=
    Sphere4Packed.pack_lt (fun i _ => lane_lt x i)
  have hx' : x < 2^(8*m) := by rw [pow_mul]; exact hx
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8*m
  · have hi : j/8 < m := by omega
    have hr : j%8 < 8 := by omega
    have he : j = 8*(j/8)+j%8 := by omega
    nth_rw 1 2 [he]
    rw [Sphere4Packed.bit_pack (fun i _ => lane_lt x i) hi hr,
      lane_testBit x _ _ hr]
  · have hb : 2^(8*m) ≤ 2^j :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    rw [Nat.testBit_lt_two_pow (htail.trans_le hb),Nat.testBit_lt_two_pow (hx'.trans_le hb)]

theorem packed_pack {n : ℕ} {f : Finset ℕ → ℕ} {g : ℕ → ℕ}
    (hg : ∀ j < 2^n, g j < 256)
    (h : ∀ S ⊆ Finset.range n, g (bitCode S) = f S) :
    Packed n (Sphere4Packed.pack 8 (2^n) g) f := by
  refine ⟨?_,?_⟩
  · rw [show (256 : ℕ) = 2^8 by decide,← pow_mul]
    exact Sphere4Packed.pack_lt hg
  · intro S hS
    rw [lane_pack hg ((bitCode_lt_iff S n).2 hS),h S hS]

theorem Packed.add {n x y : ℕ} {f g : Finset ℕ → ℕ}
    (hx : Packed n x f) (hy : Packed n y g)
    (h : ∀ S ⊆ Finset.range n, f S + g S < 256) :
    Packed n (x+y) (fun S => f S + g S) := by
  rw [← lane_pack_eq (2^n) x hx.1,← lane_pack_eq (2^n) y hy.1,
    Sphere4Packed.pack_add]
  apply packed_pack
  · intro j hj
    obtain ⟨S,hS,rfl⟩ := exists_bitCode hj
    simp only [hx.2 S hS,hy.2 S hS]
    exact h S hS
  · intro S hS
    simp only [hx.2 S hS,hy.2 S hS]

theorem Packed.mul {n x : ℕ} {f : Finset ℕ → ℕ}
    (hx : Packed n x f) (c : ℕ)
    (h : ∀ S ⊆ Finset.range n, c * f S < 256) :
    Packed n (c*x) (fun S => c * f S) := by
  rw [← lane_pack_eq (2^n) x hx.1,Sphere4Packed.pack_scale]
  apply packed_pack
  · intro j hj
    obtain ⟨S,hS,rfl⟩ := exists_bitCode hj
    simpa only [hx.2 S hS] using h S hS
  · intro S hS
    simp only [hx.2 S hS]

theorem Packed.sub {n x y : ℕ} {f g : Finset ℕ → ℕ}
    (hx : Packed n x f) (hy : Packed n y g)
    (h : ∀ S ⊆ Finset.range n, g S ≤ f S) :
    Packed n (x-y) (fun S => f S-g S) := by
  have hh : Sphere4Packed.pack 8 (2^n) (fun j => lane x j-lane y j) + y = x := by
    conv_lhs =>
      arg 2
      rw [← lane_pack_eq (2^n) y hy.1]
    rw [Sphere4Packed.pack_add]
    conv_rhs => rw [← lane_pack_eq (2^n) x hx.1]
    apply Sphere4Packed.pack_congr
    intro j hj
    obtain ⟨S,hS,rfl⟩ := exists_bitCode hj
    simp only [hx.2 S hS,hy.2 S hS]
    exact Nat.sub_add_cancel (h S hS)
  rw [show x-y = Sphere4Packed.pack 8 (2^n) (fun j => lane x j-lane y j) by omega]
  apply packed_pack
  · intro j hj
    exact (Nat.sub_le _ _).trans_lt (lane_lt _ _)
  · intro S hS
    simp only [hx.2 S hS,hy.2 S hS]

theorem lane_and (x y s : ℕ) : lane (x &&& y) s = (lane x s &&& lane y s) := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [lane,show (256 : ℕ) = 2^8 by decide,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Nat.testBit_and]
  cases decide (r < 8) <;> simp

theorem lane_or (x y s : ℕ) : lane (x ||| y) s = (lane x s ||| lane y s) := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [lane,show (256 : ℕ) = 2^8 by decide,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Nat.testBit_or]
  cases decide (r < 8) <;> simp

theorem Packed.and {n x y : ℕ} {f g : Finset ℕ → ℕ}
    (hx : Packed n x f) (hy : Packed n y g) :
    Packed n (x &&& y) (fun S => f S &&& g S) := by
  refine ⟨?_,?_⟩
  · have hy' : y < 2^(8*2^n) := by rw [pow_mul]; exact hy.1
    change (x &&& y) < (2^8)^(2^n)
    rw [← pow_mul]
    exact Nat.and_lt_two_pow x hy'
  · intro S hS
    rw [lane_and,hx.2 S hS,hy.2 S hS]

theorem Packed.or {n x y : ℕ} {f g : Finset ℕ → ℕ}
    (hx : Packed n x f) (hy : Packed n y g) :
    Packed n (x ||| y) (fun S => f S ||| g S) := by
  refine ⟨?_,?_⟩
  · have hx' : x < 2^(8*2^n) := by rw [pow_mul]; exact hx.1
    have hy' : y < 2^(8*2^n) := by rw [pow_mul]; exact hy.1
    change (x ||| y) < (2^8)^(2^n)
    rw [← pow_mul]
    exact Nat.or_lt_two_pow hx' hy'
  · intro S hS
    rw [lane_or,hx.2 S hS,hy.2 S hS]

theorem Packed.zero_iff {n x : ℕ} {f : Finset ℕ → ℕ}
    (hx : Packed n x f) : x=0 ↔ ∀ S ⊆ Finset.range n, f S=0 := by
  constructor
  · rintro rfl S hS
    simpa [lane] using (hx.2 S hS).symm
  · intro h
    rw [← lane_pack_eq (2^n) x hx.1, ← Sphere4Packed.pack_zero 8 (2^n)]
    apply Sphere4Packed.pack_congr
    intro j hj
    obtain ⟨S,hS,rfl⟩ := exists_bitCode hj
    rw [hx.2 S hS,h S hS]

end A337
end

/-! ## A337PackShift -/

section
namespace A337

theorem bitCode_injective : Function.Injective bitCode :=
  Finset.equivBitIndices.symm.injective

theorem bitCode_insert {S : Finset ℕ} {i : ℕ} (h : i ∉ S) :
    bitCode (insert i S) = 2^i + bitCode S := by
  simp [bitCode,Finset.sum_insert h]

theorem bitCode_erase {S : Finset ℕ} {i : ℕ} (h : i ∈ S) :
    bitCode S = 2^i + bitCode (S.erase i) := by
  rw [← bitCode_insert (Finset.notMem_erase i S),Finset.insert_erase h]

theorem lane_eq_zero_of_ge {m x s : ℕ} (hx : x < 256^m) (hs : m ≤ s) :
    lane x s = 0 := by
  have hx' : x < 2^(8*m) := by rw [pow_mul]; exact hx
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.zero_testBit]
  by_cases hr : r < 8
  · rw [lane_testBit _ _ _ hr]
    apply Nat.testBit_lt_two_pow
    exact hx'.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  · apply Nat.testBit_lt_two_pow
    exact (lane_lt _ _).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 8 ≤ r))

theorem lt_of_high_lanes_zero {m x : ℕ} (h : ∀ s ≥ m, lane x s = 0) :
    x < 256^m := by
  change x < (2^8)^m
  rw [← pow_mul]
  by_contra! hn
  obtain ⟨j,hj,hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow hn
  have hr : j % 8 < 8 := by omega
  have hb' : (lane x (j/8)).testBit (j%8) = true := by
    rw [lane_testBit _ _ _ hr,show 8*(j/8)+j%8=j by omega]
    exact hb
  rw [h _ (by omega),Nat.zero_testBit] at hb'
  contradiction

theorem lane_shift (x d j : ℕ) :
    lane (x <<< (8*d)) j = if d ≤ j then lane x (j-d) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 8
  · rw [lane_testBit _ _ _ hr,Nat.testBit_shiftLeft]
    by_cases hj : d ≤ j
    · rw [if_pos hj,lane_testBit _ _ _ hr]
      have h1 : 8*d ≤ 8*j+r := by omega
      have h2 : 8*j+r-8*d=8*(j-d)+r := by omega
      simp [h1,h2]
    · rw [if_neg hj,Nat.zero_testBit]
      have h1 : ¬ 8*d ≤ 8*j+r := by omega
      simp [h1]
  · have h' : 256 ≤ 2^r := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 8 ≤ r)
    rw [Nat.testBit_lt_two_pow ((lane_lt _ _).trans_le h')]
    split
    · exact (Nat.testBit_lt_two_pow ((lane_lt _ _).trans_le h')).symm
    · exact (Nat.zero_testBit r).symm

theorem Packed.shiftInsert {n x : ℕ} {f : Finset ℕ → ℕ}
    (hx : Packed n x f) {i : ℕ} (hi : i < n)
    (h : ∀ S ⊆ Finset.range n, i ∈ S → f S = 0) :
    Packed n (x <<< (8*2^i)) (fun S => if i ∈ S then f (S.erase i) else 0) := by
  have hI : i ∈ Finset.range n := Finset.mem_range.2 hi
  refine ⟨lt_of_high_lanes_zero ?_,?_⟩
  · intro j hj
    rw [lane_shift]
    split
    · rename_i hd
      by_cases ht : j-2^i < 2^n
      · obtain ⟨S,hS,he⟩ := exists_bitCode ht
        have hiS : i ∈ S := by
          by_contra hn
          have hs' : insert i S ⊆ Finset.range n := by
            intro k hk
            rcases Finset.mem_insert.mp hk with e | hk
            · simpa [e] using hI
            · exact hS hk
          have hlt := (bitCode_lt_iff (insert i S) n).2 hs'
          rw [bitCode_insert hn,he] at hlt
          omega
        rw [← he,hx.2 S hS,h S hS hiS]
      · exact lane_eq_zero_of_ge hx.1 (by omega)
    · rfl
  · intro S hS
    change lane (x <<< (8*2^i)) (bitCode S) = (if i ∈ S then f (S.erase i) else 0)
    rw [lane_shift]
    by_cases hm : i ∈ S
    · rw [if_pos hm,bitCode_erase hm,if_pos (by omega : 2^i ≤ 2^i + bitCode (S.erase i))]
      rw [show 2^i+bitCode (S.erase i)-2^i=bitCode (S.erase i) by omega]
      exact hx.2 (S.erase i) ((Finset.erase_subset i S).trans hS)
    · rw [if_neg hm]
      split
      · rename_i hd
        have ht : bitCode S - 2^i < 2^n :=
          (Nat.sub_le _ _).trans_lt ((bitCode_lt_iff S n).2 hS)
        obtain ⟨T,hT,he⟩ := exists_bitCode ht
        have hiT : i ∈ T := by
          by_contra hn
          have eq : bitCode (insert i T) = bitCode S := by
            rw [bitCode_insert hn,he]
            omega
          exact hm (bitCode_injective eq ▸ Finset.mem_insert_self _ _)
        rw [← he,hx.2 T hT,h T hT hiT]
      · rfl

end A337
end

/-! ## A337Project -/

section
namespace A337

def project (n m i : ℕ) : ℕ := (m &&& (128*outLane n i)) <<< (8*2^i)

theorem Packed.congr {n x : ℕ} {f g : Finset ℕ → ℕ}
    (h : Packed n x f) (e : ∀ S ⊆ Finset.range n, f S = g S) : Packed n x g :=
  ⟨h.1,fun S hS => (h.2 S hS).trans (e S hS)⟩

theorem packed_zero (n : ℕ) : Packed n 0 (fun _ => 0) := by
  constructor
  · positivity
  · simp [lane]

theorem project_packed {n m i : ℕ} {f : Finset ℕ → ℕ}
    (hi : i < n) (hM : Packed n m f) :
    Packed n (project n m i) (fun S => if i ∈ S then (f (S.erase i) &&& 128) else 0) := by
  have ho := (packed_outLane n i).mul 128 (by intro S _; split <;> decide)
  have ha := hM.and ho
  have hs := ha.shiftInsert hi (by intro S _ hS; simp [hS])
  apply hs.congr
  intro S _
  by_cases hS : i ∈ S
  · simp [hS,Finset.notMem_erase]
  · simp [hS]

theorem project_flags {n m i : ℕ} {f : Finset ℕ → ℕ}
    (hi : i < n) (hM : Packed n m f)
    (hf : ∀ S ⊆ Finset.range n, f S = 0 ∨ f S = 128) :
    Packed n (project n m i) (fun S => if i ∈ S then f (S.erase i) else 0) := by
  apply (project_packed hi hM).congr
  intro S hS
  by_cases hm : i ∈ S
  · rcases hf _ ((Finset.erase_subset i S).trans hS) with he | he <;> simp [hm,he]
  · simp [hm]

end A337
end

/-! ## A337ExtDef -/

section
namespace A337

def advance (n : ℕ) (g : List ℕ) (y : ℕ) : List ℕ :=
  (List.range n).map fun z => if z=y then 0 else
    g[z]?.getD 0 ||| project n (g[y]?.getD 0) z

def active (n : ℕ) (g : List ℕ) : List ℕ :=
  (List.range n).filter fun i => g[i]?.getD 0 != 0

def expend (q : List ℕ) (y : ℕ) : List ℕ :=
  q.set y (q[y]?.getD 0-1)

def extend (n : ℕ) (g q : List ℕ) (depth : ℕ) : Bool :=
  if feasible n g q then
    match depth with
    | 0 => true
    | d+1 =>
      let a := active n g
      if a.isEmpty then true else
        a.any fun y => extend n (advance n g y) (expend q y) d
  else false
termination_by structural depth

end A337
end

/-! ## A337ReadExtendDef -/

section
namespace A337

def readExtend (n : ℕ) (g q : List ℕ) (depth data : ℕ) : ℕ :=
  if 0 < data % 256 then
    if blocked n g q (data % 256) then data / 256 else 0
  else
    match depth with
    | 0 => 0
    | d+1 =>
      let l := active n g
      if l.isEmpty then 0 else
        readAll l (fun y t => readExtend n (advance n g y) (expend q y) d t) (data/256)
termination_by structural depth

end A337
end

/-! ## A337KeepDef -/

section
namespace A337

def keepMandatory (n j : ℕ) : ℕ :=
  badLoad n true ((List.range n).map fun i => if j ≤ i then 1 else 0) n

def keepSpare (n j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if j ≤ i then keepSpare n j i ||| outLane n i else keepSpare n j i

def keep (n : ℕ) (p q : List ℕ) (rem : ℕ) : Bool :=
  if rem < n-q.length then false else
    let flag := constLane n 128
    let maxSums := badLoad n true q n + keepMandatory n q.length
      + (rem-(n-q.length)) * keepSpare n q.length n
    let v := flag - revLimLane n + maxSums
    bad n false p &&& (flag - (flag &&& v)) == 0

end A337
end

/-! ## A337LeftDef -/

section
namespace A337

def mix (n m : ℕ) (g : List ℕ) : List ℕ :=
  (List.range n).map fun x => g[x]?.getD 0 ||| project n m x

def allow (p q todo : List ℕ) (x : ℕ) : Bool :=
  !(decide (0 < x) && todo.contains (x-1) &&
    (p[x-1]?.getD 0 == p[x]?.getD 0) && (q[x-1]?.getD 0 == q[x]?.getD 0))

def left (n : ℕ) (p q : List ℕ) : ℕ → List ℕ → ℕ → List ℕ → Bool
  | 0, _, m, g => extend n (mix n m g) q 12
  | k+1, todo, m, g =>
    feasible n (mix n m g) q &&
      let b := bad n false (feasReserve p todo)
      todo.any fun x =>
        allow p q todo x &&
          let v := project n b x
          left n p q k (todo.erase x) (m ||| v) (g.set x v)

def poss (n : ℕ) (p q : List ℕ) : Bool :=
  left n p q n (List.range n) (bad n false p) (List.replicate n 0)

def boundedSearch (n : ℕ) : Bool :=
  let P := (lim n - 1) / 2
  enumerate n P (lim n - 1 - P) (keep n) (poss n)

end A337
end

/-! ## A337ReadLeftDef -/

section
namespace A337

def readLeft (n : ℕ) (p q : List ℕ) : ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, m, g, data => readExtend n (mix n m g) q 12 data
  | k+1, todo, m, g, data =>
    if 0 < data % 256 then
      if blocked n (mix n m g) q (data % 256) then data/256 else 0
    else
      let b := bad n false (feasReserve p todo)
      readAll todo (fun x t =>
        if allow p q todo x then
          let v := project n b x
          readLeft n p q k (todo.erase x) (m ||| v) (g.set x v) t
        else t) (data / 256)

def readPoss (n : ℕ) (p q : List ℕ) (data : ℕ) : ℕ :=
  readLeft n p q n (List.range n) (bad n false p) (List.replicate n 0) data

open Classical in
noncomputable def residual (n : ℕ) (p q : List ℕ) : Bool :=
  decide (∀ d, readPoss n p q d = 0)

theorem residual_spec {n : ℕ} {p q : List ℕ} :
    residual n p q = true ↔ ∀ d, readPoss n p q d = 0 := by
  simp [residual]

end A337
end

/-! ## A337ReadK -/

section
namespace A337

def kBadMask (n : ℕ) (right : Bool) (i : ℕ) : ℕ :=
  if right then fastOutLane n i else fastInLane n i

def kBadLoad (n : ℕ) (right : Bool) (counts : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => kBadLoad n right counts k + counts[k]?.getD 0 * kBadMask n right k

def kBadEq (n : ℕ) (right : Bool) (counts : List ℕ) : ℕ → ℕ
  | 0 => if right then fastRevFourLane n else fastFourLane n
  | k+1 =>
      if counts[k]?.getD 0 = 3 then kBadEq n right counts k
      else kBadEq n right counts k &&& (128 * kBadMask n (!right) k)

def kBad (n : ℕ) (right : Bool) (counts : List ℕ) : ℕ :=
  let flag := fastConstLane n 128
  let base := if right then fastRevLimLane n else fastLimLane n
  let v := flag - base + kBadLoad n right counts n
  kBadEq n right counts n ||| (flag - (flag &&& v))

def kProject (n m i : ℕ) : ℕ := (m &&& (128*fastOutLane n i)) <<< (8*2^i)

def kAdvance (n : ℕ) (g : List ℕ) (y : ℕ) : List ℕ :=
  (List.range n).map fun z => if z=y then 0 else
    g[z]?.getD 0 ||| kProject n (g[y]?.getD 0) z

def kMix (n m : ℕ) (g : List ℕ) : List ℕ :=
  (List.range n).map fun x => g[x]?.getD 0 ||| kProject n m x

def kBlocked (n : ℕ) (g q : List ℕ) (tag : ℕ) : Bool :=
  let todo := blockTodo n tag
  !todo.isEmpty &&
    (todo.all (fun i => g[i]?.getD 0 != 0) &&
      (todo.any (fun i => q[i]?.getD 0 == 0) ||
        let b := kBad n true (feasReserve q todo)
        todo.all (fun i => (b &&& g[i]?.getD 0) != 0)))

def kReadExtend (n : ℕ) (g q : List ℕ) (depth data : ℕ) : ℕ :=
  if 0 < data % 256 then
    if kBlocked n g q (data % 256) then data / 256 else 0
  else
    match depth with
    | 0 => 0
    | d+1 =>
      let l := active n g
      if l.isEmpty then 0 else
        readAll l (fun y t => kReadExtend n (kAdvance n g y) (expend q y) d t) (data/256)
termination_by structural depth

def kReadLeft (n : ℕ) (p q : List ℕ) : ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, m, g, data => kReadExtend n (kMix n m g) q 12 data
  | k+1, todo, m, g, data =>
    if 0 < data % 256 then
      if kBlocked n (kMix n m g) q (data % 256) then data/256 else 0
    else
      let b := kBad n false (feasReserve p todo)
      readAll todo (fun x t =>
        if allow p q todo x then
          let v := kProject n b x
          kReadLeft n p q k (todo.erase x) (m ||| v) (g.set x v) t
        else t) (data / 256)

def kReadPoss (n : ℕ) (p q : List ℕ) (data : ℕ) : ℕ :=
  kReadLeft n p q n (List.range n) (kBad n false p) (List.replicate n 0) data

theorem kBadMask_eq : kBadMask = badMask := by
  unfold kBadMask badMask
  rw [fastOutLane_eq,fastInLane_eq]

theorem kBadLoad_eq : kBadLoad = badLoad := by
  funext n r c m
  induction m with
  | zero => rfl
  | succ m ih => simp only [kBadLoad,badLoad,ih,kBadMask_eq]

theorem kBadEq_eq : kBadEq = badEq := by
  funext n r c m
  induction m with
  | zero => simp only [kBadEq,badEq,fastRevFourLane_eq,fastFourLane_eq]
  | succ m ih => simp only [kBadEq,badEq,ih,kBadMask_eq]

theorem kBad_eq : kBad = bad := by
  unfold kBad bad
  rw [fastConstLane_eq,fastRevLimLane_eq,fastLimLane_eq,kBadLoad_eq,kBadEq_eq]

theorem kProject_eq : kProject = project := by
  unfold kProject project
  rw [fastOutLane_eq]

theorem kAdvance_eq : kAdvance = advance := by
  unfold kAdvance advance
  rw [kProject_eq]

theorem kMix_eq : kMix = mix := by
  unfold kMix mix
  rw [kProject_eq]

theorem kBlocked_eq : kBlocked = blocked := by
  unfold kBlocked blocked
  rw [kBad_eq]

theorem kReadExtend_eq : kReadExtend = readExtend := by
  funext n g q k d
  induction k generalizing g q d with
  | zero => simp only [kReadExtend,readExtend,kBlocked_eq]
  | succ k ih => simp only [kReadExtend,readExtend,kBlocked_eq,kAdvance_eq,ih]

theorem kReadLeft_eq : kReadLeft = readLeft := by
  funext n p q k todo m g d
  induction k generalizing todo m g d with
  | zero => simp only [kReadLeft,readLeft,kReadExtend_eq,kMix_eq]
  | succ k ih => simp only [kReadLeft,readLeft,kBlocked_eq,kMix_eq,kBad_eq,kProject_eq,ih]

theorem kReadPoss_eq : kReadPoss = readPoss := by
  unfold kReadPoss readPoss
  rw [kReadLeft_eq,kBad_eq]

end A337
end

/-! ## A337FastKeep -/

section
namespace A337

/-- Read-only lane tables used throughout a right-count enumeration. -/
structure KeepTable where
  flag : ℕ
  base : ℕ
  mandatory : ℕ → ℕ
  spare : ℕ → ℕ
  out : ℕ → ℕ

def keepTable (n : ℕ) : KeepTable where
  flag := constLane n 128
  base := revLimLane n
  mandatory := keepMandatory n
  spare := fun j => keepSpare n j n
  out := outLane n

def fastKeep (n : ℕ) (t : KeepTable) (missing load j rem : ℕ) : Bool :=
  if rem < n-j then false else
    let maxSums := load + t.mandatory j + (rem-(n-j))*t.spare j
    let v := t.flag - t.base + maxSums
    missing &&& (t.flag - (t.flag &&& v)) == 0

def suffixFast (n : ℕ) (t : KeepTable) (poss : List ℕ → List ℕ → Bool)
    (p : List ℕ) (missing : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, q, rem, load => rem == 0 && fastKeep n t missing load q.length rem && poss p q
  | r+1, q, rem, load =>
    if r+1 > rem then false else
      fastKeep n t missing load q.length rem &&
      let lo := if r = 0 then max (suffixLo p q) rem else suffixLo p q
      (List.range' lo (rem-r+1-lo)).any fun x =>
        suffixFast n t poss p missing r (q ++ [x]) (rem-x) (load + x*t.out q.length)

def fastKeepEnum (n : ℕ) (t : KeepTable) (poss : List ℕ → List ℕ → Bool)
    (p : List ℕ) (Q : ℕ) : Bool :=
  suffixFast n t poss p (bad n false p) n [] Q 0

private theorem badLoad_prefix {n k : ℕ} {r : Bool} {u v : List ℕ}
    (h : ∀ i < k, u[i]?.getD 0 = v[i]?.getD 0) :
    badLoad n r u k = badLoad n r v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [badLoad,ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem badLoad_pad {n k : ℕ} {r : Bool} {u : List ℕ} (hk : u.length ≤ k) :
    badLoad n r u k = badLoad n r u u.length := by
  induction k with
  | zero =>
    have hu : u.length = 0 := by omega
    rw [hu]
  | succ k ih =>
    by_cases he : u.length = k+1
    · rw [he]
    · have hle : u.length ≤ k := by omega
      simp [badLoad,List.getElem?_eq_none hle,ih hle]

theorem badLoad_snoc {n : ℕ} {r : Bool} {q : List ℕ} (x : ℕ) (hq : q.length < n) :
    badLoad n r (q++[x]) n = badLoad n r q n + x * badMask n r q.length := by
  rw [badLoad_pad (by simpa using hq),List.length_append]
  simp only [List.length_singleton,badLoad]
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  simp only [List.getElem?_cons_zero,Option.getD_some]
  have h := badLoad_prefix (n := n) (r := r) (k := q.length) (u := q++[x]) (v := q)
    (fun i hi => by rw [List.getElem?_append_left hi])
  rw [h,badLoad_pad (Nat.le_of_lt hq)]

theorem fastKeep_eq_keep (n : ℕ) (p q : List ℕ) (rem : ℕ) :
    fastKeep n (keepTable n) (bad n false p) (badLoad n true q n) q.length rem
      = keep n p q rem := rfl

theorem suffixFast_eq_enumSuffix {n r rem : ℕ} {p q : List ℕ}
    (poss : List ℕ → List ℕ → Bool) (h : q.length+r = n) :
    suffixFast n (keepTable n) poss p (bad n false p) r q rem (badLoad n true q n)
      = enumSuffix (keep n) poss p r q rem := by
  induction r generalizing q rem with
  | zero => simp [suffixFast,enumSuffix,fastKeep_eq_keep]
  | succ r ih =>
    simp only [suffixFast,enumSuffix,fastKeep_eq_keep]
    by_cases hr : r+1 > rem
    · simp [hr]
    · simp only [if_neg hr]
      congr 1
      apply congrArg _
      funext x
      have hq : q.length < n := by omega
      change suffixFast n (keepTable n) poss p (bad n false p) r
          (q++[x]) (rem-x) (badLoad n true q n + x*badMask n true q.length)
        = enumSuffix (keep n) poss p r (q++[x]) (rem-x)
      rw [← badLoad_snoc x hq]
      apply ih
      simp only [List.length_append,List.length_singleton]
      omega

theorem fastKeepEnum_eq_enumSuffix (n : ℕ) (poss : List ℕ → List ℕ → Bool)
    (p : List ℕ) (Q : ℕ) :
    fastKeepEnum n (keepTable n) poss p Q = enumSuffix (keep n) poss p n [] Q := by
  have hz : badLoad n true [] n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [badLoad_pad (by simp : ([] : List ℕ).length ≤ n+1)]
      rfl
  unfold fastKeepEnum
  rw [← hz]
  exact suffixFast_eq_enumSuffix poss (by simp)

end A337
end

/-! ## A337FastKeepTables -/

section
namespace A337

def mandatory8 : ℕ → ℕ
  | 0 => 495059700842074404487853626245534870142989496545899895699970248041979255303139014201324287754712899969184935384004758167612106847194432194595242430513497436070293103331389426618900907115137419510341848385916205620803403912036938902391070570017412949728342028696278365150710485906713977413704580883683035077183212187108229101894779561404999799080311285093270986379990055743210662605149985918467822950136259588869116717644330138173714066304167071346850078217781531750643526770432340282560486462979804095078183959469463156602718551630778800318358362909999486214909855565038836570047752570370103845907795049470953224
  | 1 => 1933797564268540434830406764800118324204073951629902076252457128350581482006933737492725817993384234253708391986782742356601252466562795112704055806115378839334419158031738486602169793253661109547499741923414466812525470858640952260024650455710493474711970680923134466532933582901269568926181568447963962177271340390164824475309434197178489934722271049991485989697759118032876800488960296277259238162854282911329219079260215878782332844158741379600553334386594217613456049278449846531538546188298434443736067798498054976930846307623255369620662957463630022896395041147334248459006425486421108537598152987248391
  | 2 => 29507409115879821374196837763757815196621164250789783813884613416686974647476614066260526046462554098624421153865778627513390238544145052006394335816321850305118137435637066780997737782660594936341073419085171991791267222019852626099998299297795062567673309934376723610132831540012856968015431875137901571708157890803398714475277905253801691824483790365529495047363868501089794270524317862639692110044334172019525859496132230042450957616201432753039972255768401732470607827910189328197612449418547630766851560629841239138718504879871019482114767111795920069311336080817623778878311007121575971276529731078
  | 3 => 6870229057008358969492194687653676853707656889998172410148486638115888850194995799949732852368183283156650458733607108604037748864101664175567983883220587459355390368968755692899149679635979675619085868859920543739703064070939897056983418209026421520142007660482230289527976753080456871062704470956746325956146626237362779006820613483943313693973867228038677436038783487054344544027255915288096156447238397878418550386976399179948421906987160530475188412343963758765243323720633630965994241095942243771441413442018342026907863368978572285071558391046511016972646126037219360682642337760637420805
  | 4 => 372435863454075064335175936062293999963499884841902418599219436590530063869399427693817408034542845082279672089796926543563742672634143584289073506606555415948556684571772345558001312301924214308207215207018815058596223224765401157255649944958762345898988982585341551560433699768327431058848337089097027529111677526848162559510027068336548012618396227804082949029159458393695981122283494061108668707480553826923747638541719658254476205584960049200890505374566206005765043707659045514832490195179865183937879107826809319597428717341635783747390182404120764454040462498925380612
  | 5 => 1094490633834715201599304603600255187866227197433961774964664782305998671680803901136082750462258272634704018797578698264192738846421871764645962348927175729034694880798790593165762238555395862218559367416311856105418458401734429836665365473942569143715368155639957863682147146642712683757554939244884196966400247043071197341536605596693281113777869443269316429475076581135433155948195033387225648459672253024036173862770871626888740197744837644886854832219924477833927525120567596830642390247833176269978933615600565277033964913243128579
  | 6 => 9452205595768755249333790611875741619263110776257603730822255055157872123889424316349353035715082547699799083454462763873970262661941013039096521521140292750804758193653432254003066972226201959517041345636814980618028807285900388664554459302351011627442414279773728147566562177574970307497232015559944589687774027126084449177073749162984173710619839034005856419971042529099483902790543571692844115609519253626207332379970419856390577283188939438444856507236866
  | 7 => 704977699946006238325217721878048915144304697624433950091882671206794807080395933853758734597676611847529858352436836696701136348291829892128813453488133821089285856568099942260008704318612133801776795890529434387600590911146913260682012198199322498679805924253279600940969591915606730607197475802447937793
  | 8 => 0
  | j => keepMandatory 8 j

def spare8 : ℕ → ℕ
  | 0 => 495052176337484793209480341431831371943077553151278860786310438534385035828245877653143403975534826343270802097455545641760409913457275139324267040233582768392017116533409866601565529264547366832047451568383387994436155310089150676498745317684990356473370800429477712054037620887577601234797064937560208111548932803150556716003139932392226861134438971129386060938691875908869886530460482753527245601473301420434185105981339726678896310543836487506184093339970699007768469434908397820544685994591472479621301203747804809054013438547074121296193706592975449380263513104062953502532452184512134623063049228110594305
  | 1 => 1933797563818299973474532583718091296652646691997183049946525150524941546204085459582591421779432915403401570693185725163126601224442481012985418125912432689031316861458632291412365348689638151687685357688997609353266231680035744830073223897206993579974104689177647312711084456592100004823426034912344562935738018762306862171887265360907136176306402230974164300541765140269022994259611260755965803130755083673571035570239608307339438713061861279321031614609260542999095583730110928986502679666372939373520707827139862535367239994324508286313256666378810349141654348062745912119267391345750525871340036047307009
  | 2 => 29507409115879821372597237910737477060739848205523423003334429176711144198670737603494131802054335257009911662188502886400247211066322036941305818571661875748158521445596806204412313059839449336054769251846276998188266474609920422822162229876815697936616587664453846934678412728761291577505890425298226363155182171055707735777088399672044924565222202010714176949184648746780746372369556591124966478435593928124558037875970585744315165909757404774796014627216499984727410640413069595130961298620192556358653378710019875112415161046211369114887339269696202837244481629375395387562063466579445280019226624257
  | 3 => 6870229057008358969492194687653676853687467101384751266644901869984144391182516143539485475526735013585982765580644571781216005577315119314311495649549615510776294731906802906750774257778993187484976195694477529774482006814777949550692511228103120330864700410620739435469362123115288926639102964032959743206198832731625935010865423752005427276068879759571090561613591561741369397465502049570196885251345561846289326873601084981187052538096300506684001215551164928993072975523087567447442863746591041879414901768327661583296759297654817140402118505373644371806756041332938565770644570370075590913
  | 4 => 372435863454075064335175936062293999963499884841902418599219436590530063869396211274924656503220019671266466072109725095612073633521798899114325641105566000301911617993851755993517548610344138607280820913330477576774356894831840634091277591821403572420193739109063094380766498112376968877612559056435717576283492146720280455643351823647890790030313434300420945365127257082496828444884392777158599083423948252786590583374218807574145328711227501881008968679469789462832420160424429377587686264413097921597623763297484456854427120698682449821622855884670188033743487377680171265
  | 5 => 1094490633834715201599304603600255187866227197433961774964664782305998671680803901136082750462258272634704018797578698264192738846421871764645962348927175647403854138332915440810936141582175951510620173167646716347674533667553569654152319548481189246164626329113191451132273088317607431312457938766136998734470383381726718263229529107536230345734871504927481044469802648066676624927920576785007005869539920999149747385230895036354392415508294986051727825278034305608328152753697551486949382108032133861156419110783445148349487907168387329
  | 6 => 9452205595768755249333790611875741619263110776257603730822255055157872123889424316349353035715082547699799083454462763873970262661941013039096521521140292750804758193653432254003066972226201959517041345636814980618028807285900388664554459302351011627442414279773728147566562177574970307497232015559944589687721447487143497815898949064951993921884625834709415661627028562653516200711823779626954412479452965674481717249827337304022914997651894066105901020938497
  | 7 => 704977699946006238325217721878048915144304697624433950091882671206794807080395933853758734597676611847529858352436836696701136348291829892128813453488133821089285856568099942260008704318612133801776795890529434387600590911146913260682012198199322498679805924253279600940969591915606730607197475802447937793
  | 8 => 0
  | j => keepSpare 8 j 8

def out8 : ℕ → ℕ
  | 0 => 493125903277805864053023219480734751818785422594269993623717790913628673821132080463831561936719515734931226992017975425255505594727869399482538374707382057230958684173357688132298737321883758400794348643992791153990878441178297950131045919561702456253630058015355230684177552323812707844778399315235071115005940846718064277419470127207821309145589014043279500390292296625177785804661025622190563711973405305957787498565069922294931733460008329967249524883394937533030070721153890436028947916791505660634447891670965101625787705323155544948737699952535856192013460523891502321588746144883682737370196896483704833
  | 1 => 1933768056859424555009032567962354566388877330465651286468643243737164795032286260878659557467337771699609767565628876577973739076324250967652049411779562517484114039894302849535388795515878448952563400849995381640533679591418932407398550457411195679649403007613200089809323450069729556069213553016088824275699632232274021076594958919273236133030446566201120460202711754164375710694689771959396598470744238577157199553400719746552290393201125178167800294414338449211723578670621936342210348575849015896105300946937425135691707589118375498601180842696518226976325729811253430835227547175413986961626876457517313
  | 2 => 29507409109009592317188478794265620508967487397082126923886441006538488009360725216065530246512821246256237870709128168779783129940107303142292671640753866421897549976281676412028982089761445256705093743466086122931346678280149562029058402240811644358646888414234715949650601250484880214934975004075197100751411564847252088237915126246981078340540476671555627819325191065051010783469973318612436194756238015572287461617713679655474558436253010846052811725293213320126644069144946004476978818452553389670909316858399825696700162852963156113136194826724361678264825063844977652841091646438933633515892310273
  | 3 => 6870229057008358969119758824199601789372480953935878410184986753273986431595776363359202788498783855462833050699064263521758076774304737632004241210586443875066316862362200276950592995064207330061084556557996329431495848863921081998387194984261020362886357715523467943628987770495115319502270771188418894897298289148265751477708935957095151134463840159702129423420387259250261594998096456894400175324954903817309881679495845353024674268445440872220712206759003709564352818346067424960229197388283198256608923246838476842969984261151762965474129673704875233225255943633098596228601875261712040193
  | 4 => 372435863454075064335175936062293999962405394208067703397620131986929808681533200496383446259578180299973673418116122642427659922171885311654369487808976717684363945725350473793355349952997038579172520326220024465430460986210005295037090577542450489793570524183607121723768334294384861915132968933457069665429530380205449875752472129091663815651995980761011751687622852797002700008505624617839352278005477245788314482593524624867250557125287796176854331511795334378876303509914207869945635362959940706103951582706241722766786327093802607477411248788520199177006497585682252033
  | 5 => 1094490633834715201599304603600255187866227197433961774964664782305998671680794448930486981707008938844092143055959435153416481242691049509590804476803286304718345527763075510618062439471941399454685397153649915092379361880213289543914560715748915711461365088667731661722630105297075868776936910437598296577735692583768846329909163182413507385630302881091741459167579349119873211358507259360099564010495179274873189689060251787854734341324866602357755348317133934262234681004958077577016182915453205850122543038317376337595520056735891713
  | 6 => 9452205595768755249333790611875741619263110776257603730822255055157872123889424316349353035715082547699799083454462763873970262661941013039096521521140292045827058247647193928785345094177286815212343721202864888735357600491093308268620605543616413950830566749915375710729865476438622015667339886746491101553952937840227881077131489154279855098486037257209965890536654928508572755877282889680645916287020573820283079100369478886798661676458332240969054059299073
  | 7 => 704977699946006238325217721878048915144304697624433950091882671206794807080395933853758734597676611847529858352436836696701136348291829892128813453488133821089285856568099942260008704318612133801776795890529434387600590911146913260682012198199322498679805924253279600940969591915606730607197475802447937793
  | 8 => 126733357142396107061626967406548831217427853606727388361295472264802569172030944679204711417736915543877325336948619684290664937845062435667012362299797188708356381832552925850000775491724125909004147601506147326575655759382822573183678801327357531257182924909946294285833630947219865916108048624015413276556526797606542519296803822692410076450416376609122831600305120232670690951797883584902974873977165163631151387131222970029797455499222140801583127895032498945988728175336549842059439614615416954783053108159438031117827440268050975051825588887801715041347459354640116096648307759235106463504140602396312142081
  | j => outLane 8 j

def tab8 : KeepTable := ⟨16221869714226701703888251828038250395830765261661105710245820449894728854019960918938203061470325189616297643129423319589205112044167991765377582374374040154669616874566774508800099262940688116352530892992786857801683937201001289367510886569901764000919414388473125668586704761244142837261830223873972899399235430093637442469990889304628489785653296205967722444839055389781848441830129098867580783869077140944787377552796540163814074303900434022602640370564159865086557206443078379783608270670773370212230797844408067983081912354310524806633675377638619525292474797393934860370983393182093627328529997106727954186368, 495067225346667519583046801130735197700126666694264054193560203462451379817568654689926384647573807972663449413955928938107834583726778120862699736675778765496953357169860696435182927691065806921651577677519018893399441693486830922780076152850958767590859889637700935595044495137952117809226776889678856718198158137659967135546340375823863804528107377092430020611165921826694157039900608282949366471102226720523448350153501939856208211158192499878305039417146064829180215257400637880859202359844134311535674779219341347173071530631189782686623431348010797763440301627797615933079791913856078061643345775032739636, mandatory8, spare8, out8⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem tab8_eq : tab8 = keepTable 8 := by
  unfold tab8 keepTable
  congr 1
  · funext j
    by_cases hj : j ≤ 8
    · interval_cases j <;> decide +kernel
    · unfold mandatory8
      split <;> omega
  · funext j
    by_cases hj : j ≤ 8
    · interval_cases j <;> decide +kernel
    · unfold spare8
      split <;> omega
  · funext j
    by_cases hj : j ≤ 8
    · interval_cases j <;> decide +kernel
    · unfold out8
      split <;> omega

end A337
end

/-! ## A337FastRead -/

section
namespace A337

def readSuffixFast (n : ℕ) (t : KeepTable)
    (poss : List ℕ → List ℕ → ℕ → ℕ) (p : List ℕ) (missing : ℕ) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, q, rem, load, data =>
    if data = 0 then 0 else
      if rem == 0 && fastKeep n t missing load q.length rem then poss p q data else data
  | r+1, q, rem, load, data =>
    if r+1 > rem then data else
      if fastKeep n t missing load q.length rem then
        let lo := if r = 0 then max (suffixLo p q) rem else suffixLo p q
        readAll (List.range' lo (rem-r+1-lo))
          (fun x => readSuffixFast n t poss p missing r (q ++ [x]) (rem-x)
            (load+x*t.out q.length)) data
      else data

theorem readSuffixFast_eq_readSuffix {n r rem data : ℕ} {p q : List ℕ}
    (poss : List ℕ → List ℕ → ℕ → ℕ) (h : q.length+r = n) :
    readSuffixFast n (keepTable n) poss p (bad n false p) r q rem
      (badLoad n true q n) data = readSuffix (keep n) poss p r q rem data := by
  induction r generalizing q rem data with
  | zero => simp [readSuffixFast,readSuffix,fastKeep_eq_keep]
  | succ r ih =>
    simp only [readSuffixFast,readSuffix,fastKeep_eq_keep]
    have he :
        (fun x t => readSuffixFast n (keepTable n) poss p (bad n false p) r
          (q ++ [x]) (rem-x) (badLoad n true q n + x*(keepTable n).out q.length) t)
          = (fun x t => readSuffix (keep n) poss p r (q ++ [x]) (rem-x) t) := by
      funext x t
      have hq : q.length < n := by omega
      change readSuffixFast n (keepTable n) poss p (bad n false p) r
          (q++[x]) (rem-x) (badLoad n true q n + x*badMask n true q.length) t
        = readSuffix (keep n) poss p r (q++[x]) (rem-x) t
      rw [← badLoad_snoc x hq]
      apply ih
      simp only [List.length_append,List.length_singleton]
      omega
    rw [he]
    rfl

def readFastEnum (n : ℕ) (t : KeepTable) (poss : List ℕ → List ℕ → ℕ → ℕ)
    (p : List ℕ) (Q data : ℕ) : ℕ :=
  readSuffixFast n t poss p (bad n false p) n [] Q 0 data

theorem readFastEnum_eq_readSuffix (n : ℕ) (poss : List ℕ → List ℕ → ℕ → ℕ)
    (p : List ℕ) (Q data : ℕ) :
    readFastEnum n (keepTable n) poss p Q data = readSuffix (keep n) poss p n [] Q data := by
  have hz (k : ℕ) : badLoad n true [] k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [badLoad] using ih
  unfold readFastEnum
  rw [← hz n]
  exact readSuffixFast_eq_readSuffix poss (by simp)

theorem readFastEnum_tab8_eq_readSuffix (poss : List ℕ → List ℕ → ℕ → ℕ)
    (p : List ℕ) (Q data : ℕ) :
    readFastEnum 8 tab8 poss p Q data = readSuffix (keep 8) poss p 8 [] Q data := by
  rw [tab8_eq,readFastEnum_eq_readSuffix]

end A337
end

/-! ## A337FastPrefix -/

section
namespace A337

def readPrefixFast (n Q : ℕ) (t : KeepTable)
    (poss : List ℕ → List ℕ → ℕ → ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, p, rem, _, d => if rem = 0 then readFastEnum n t poss p Q d else d
  | r+1, p, rem, lo, d => readAll (List.range' lo (rem/(r+1)+1-lo))
      (fun x => readPrefixFast n Q t poss r (p ++ [x]) (rem-x) x) d

def readSearchFast (n P Q : ℕ) (t : KeepTable)
    (poss : List ℕ → List ℕ → ℕ → ℕ) (d : ℕ) : ℕ :=
  readPrefixFast n Q t poss n [] P 1 d

theorem readPrefixFast_eq_readPrefix {n r rem lo data : ℕ} {p : List ℕ}
    (Q : ℕ) (poss : List ℕ → List ℕ → ℕ → ℕ) (h : p.length+r=n) :
    readPrefixFast n Q (keepTable n) poss r p rem lo data =
      readPrefix Q (keep n) poss r p rem lo data := by
  induction r generalizing p rem lo data with
  | zero =>
    have he : p.length=n := by simpa using h
    simp [readPrefixFast,readPrefix,readFastEnum_eq_readSuffix,he]
  | succ r ih =>
    simp only [readPrefixFast,readPrefix]
    have he :
        (fun x d => readPrefixFast n Q (keepTable n) poss r (p ++ [x]) (rem-x) x d) =
          (fun x d => readPrefix Q (keep n) poss r (p ++ [x]) (rem-x) x d) := by
      funext x d
      apply ih
      simp only [List.length_append,List.length_singleton]
      omega
    rw [he]

theorem readSearchFast_eq_readSearch (n P Q : ℕ)
    (poss : List ℕ → List ℕ → ℕ → ℕ) (d : ℕ) :
    readSearchFast n P Q (keepTable n) poss d = readSearch n P Q (keep n) poss d :=
  readPrefixFast_eq_readPrefix Q poss (by simp)

theorem readSearchFast_tab8_eq_readSearch (P Q : ℕ)
    (poss : List ℕ → List ℕ → ℕ → ℕ) (d : ℕ) :
    readSearchFast 8 P Q tab8 poss d = readSearch 8 P Q (keep 8) poss d := by
  rw [tab8_eq,readSearchFast_eq_readSearch]

abbrev tab7 : KeepTable := keepTable 7

theorem readSearchFast_tab7_eq_readSearch (P Q : ℕ)
    (poss : List ℕ → List ℕ → ℕ → ℕ) (d : ℕ) :
    readSearchFast 7 P Q tab7 poss d = readSearch 7 P Q (keep 7) poss d :=
  readSearchFast_eq_readSearch 7 P Q poss d

end A337
end

/-! ## A337Enum -/

section
namespace A337

private theorem enum_mul_length_le_sum (a : ℕ) (l : List ℕ)
    (h : ∀ b ∈ l, a ≤ b) : a * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := h b (by simp)
    have h' : ∀ x ∈ l, a ≤ x := fun x hx => h x (by simp [hx])
    have hh := ih h'
    simp only [List.length_cons, Nat.mul_succ, List.sum_cons]
    omega

private theorem enum_sub_sum (l : List ℕ) (j : ℕ) (h : j < l.length) :
    (l.drop j).sum = l[j] + (l.drop (j+1)).sum := by
  rw [← List.cons_getElem_drop_succ (h := h)]
  rfl

private theorem enumSuffix_complete (keep : List ℕ → List ℕ → ℕ → Bool)
    (poss : List ℕ → List ℕ → Bool) (p q : List ℕ)
    (hqpos : ∀ x ∈ q, 0 < x)
    (hqord : ∀ i j, i < j → j < q.length → p.getD i 0 = p.getD j 0 →
      q.getD i 0 ≤ q.getD j 0)
    (hkeep : ∀ j ≤ q.length, keep p (q.take j) (q.drop j).sum = true)
    (hposs : poss p q = true) :
    ∀ r j, j+r = q.length →
      enumSuffix keep poss p r (q.take j) (q.drop j).sum = true := by
  intro r
  induction r with
  | zero =>
    intro j hj
    have hle : q.length ≤ j := by omega
    have hkb := hkeep j (by omega)
    simp only [enumSuffix, List.take_of_length_le hle, List.drop_eq_nil_of_le hle,
      List.sum_nil] at hkb ⊢
    simp [hkb, hposs]
  | succ r ih =>
    intro j hj
    have hjq : j < q.length := by omega
    have hx : 0 < q[j] := hqpos _ (List.getElem_mem hjq)
    have hremLo : r+1 ≤ (q.drop j).sum := by
      have hh := enum_mul_length_le_sum 1 (q.drop j)
        (fun a ha => hqpos a (List.mem_of_mem_drop ha))
      simp only [List.length_drop, Nat.one_mul] at hh
      omega
    have hLo : suffixLo p (q.take j) ≤ q[j] := by
      have hl : (q.take j).length = j := by simp [Nat.min_eq_left (Nat.le_of_lt hjq)]
      unfold suffixLo
      simp only [hl]
      split
      next hs =>
        have hij : j-1 < j := by omega
        have hidx := hqord _ _ hij hjq hs.2
        have hx1 : (q.take j).getD (j-1) 1 = q.getD (j-1) 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hij,
            List.getElem?_eq_getElem (show j-1 < q.length by omega), Option.getD_some]
        rw [hx1]
        simpa only [List.getD_eq_getElem q 0 hjq] using hidx 
      next => omega
    let x := q[j]
    let rem := (q.drop j).sum
    let lo := if r = 0 then max (suffixLo p (q.take j)) rem else suffixLo p (q.take j)
    have htlen : (q.drop (j+1)).length = r := by simp; omega
    have htail : r ≤ (q.drop (j+1)).sum := by
      have hh := enum_mul_length_le_sum 1 (q.drop (j+1))
        (fun a ha => hqpos a (List.mem_of_mem_drop ha))
      simpa only [htlen, Nat.one_mul] using hh
    have hrem : rem = x + (q.drop (j+1)).sum := enum_sub_sum q j hjq
    have hlx : lo ≤ x := by
      by_cases hr : r = 0
      · have hnil : q.drop (j+1) = [] := List.length_eq_zero_iff.mp (htlen.trans hr)
        have he : rem = x := by simp [hrem, hnil]
        simp [lo, hr, he, x, hLo]
      · simpa [lo, hr, x] using hLo
    change (if r+1 > rem then false else keep p (q.take j) rem &&
      (List.range' lo (rem-r+1-lo)).any (fun a =>
        enumSuffix keep poss p r (q.take j ++ [a]) (rem-a))) = true
    rw [if_neg (by omega), Bool.and_eq_true]
    refine ⟨hkeep j (by omega), List.any_eq_true.mpr ⟨x, ?_, ?_⟩⟩
    · rw [List.mem_range'_1]
      omega
    · have hsub : rem - x = (q.drop (j+1)).sum := by omega
      rw [hsub, show q.take j ++ [x] = q.take (j+1) from (List.take_succ_eq_append_getElem hjq).symm]
      exact ih (j+1) (by omega)

private theorem enumPrefix_complete (keep : List ℕ → List ℕ → ℕ → Bool)
    (poss : List ℕ → List ℕ → Bool) (p : List ℕ) (Q : ℕ)
    (hpord : ∀ i j, i < j → j < p.length → p.getD i 0 ≤ p.getD j 0)
    (hs : enumSuffix keep poss p p.length [] Q = true) :
    ∀ r j lo, j+r = p.length → (∀ y ∈ p.drop j, lo ≤ y) →
      enumPrefix Q keep poss r (p.take j) (p.drop j).sum lo = true := by
  intro r
  induction r with
  | zero =>
    intro j lo hj _
    have hle : p.length ≤ j := by omega
    simp [enumPrefix, List.take_of_length_le hle, List.drop_eq_nil_of_le hle, hs]
  | succ r ih =>
    intro j lo hj hlo
    have hjp : j < p.length := by omega
    let x := p[j]
    let rem := (p.drop j).sum
    have hxmem : x ∈ p.drop j := by
      exact (List.cons_getElem_drop_succ (h := hjp)) ▸ List.mem_cons_self
    have hlox : lo ≤ x := hlo x hxmem
    have hsum : rem = x + (p.drop (j+1)).sum := enum_sub_sum p j hjp
    have hbiff (j' : ℕ) (h' : j ≤ j') (hj' : j' < p.length) : x ≤ p[j'] := by
      by_cases he : j = j'
      · subst j'
        exact le_rfl
      · simpa only [x, List.getD_eq_getElem p 0 hjp, List.getD_eq_getElem p 0 hj'] using
          hpord j j' (by omega) hj'
    have hsBound (y : ℕ) (hy : y ∈ p.drop j) : x ≤ y := by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      have hk' : j+k < p.length := by
        simp only [List.length_drop] at hk
        omega
      simpa [Nat.add_comm] using hbiff (j+k) (by omega) hk'
    have hU : x ≤ rem/(r+1) := by
      have hh := enum_mul_length_le_sum x (p.drop j) hsBound
      have hlength : (p.drop j).length = r+1 := by simp; omega
      rw [hlength] at hh
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hh
    change (List.range' lo (rem/(r+1)+1-lo)).any (fun a =>
      enumPrefix Q keep poss r (p.take j ++ [a]) (rem-a) a) = true
    refine List.any_eq_true.mpr ⟨x, ?_, ?_⟩
    · rw [List.mem_range'_1]
      omega
    · have hsub : rem-x = (p.drop (j+1)).sum := by omega
      rw [hsub, show p.take j ++ [x] = p.take (j+1) from (List.take_succ_eq_append_getElem hjp).symm]
      refine ih (j+1) x (by omega) fun y hy => hsBound y ?_
      exact (List.drop_sublist_drop_left p (show j ≤ j+1 by omega)).subset hy

theorem enumerate_complete {n P Q : ℕ} {p q : List ℕ}
    {keep : List ℕ → List ℕ → ℕ → Bool} {poss : List ℕ → List ℕ → Bool}
    (hp : p.length = n) (hq : q.length = n) (hP : p.sum = P) (hQ : q.sum = Q)
    (hppos : ∀ x ∈ p, 0 < x) (hqpos : ∀ x ∈ q, 0 < x)
    (hpord : ∀ i j, i < j → j < n → p.getD i 0 ≤ p.getD j 0)
    (hqord : ∀ i j, i < j → j < n → p.getD i 0 = p.getD j 0 →
      q.getD i 0 ≤ q.getD j 0)
    (hkeep : ∀ j ≤ n, keep p (q.take j) (q.drop j).sum = true)
    (hposs : poss p q = true) : enumerate n P Q keep poss = true := by
  have hs := enumSuffix_complete keep poss p q hqpos
    (by simpa [hq] using hqord) (by simpa [hq] using hkeep) hposs n 0 (by omega)
  have hs' : enumSuffix keep poss p p.length [] Q = true := by simpa [hp, hQ] using hs
  have hh := enumPrefix_complete keep poss p Q (by simpa [hp] using hpord) hs'
    n 0 1 (by omega) (fun y hy => hppos y (List.mem_of_mem_drop hy))
  simpa [enumerate, hP] using hh

end A337
end

/-! ## A337Read -/

section
namespace A337

@[simp] theorem readAll_zero (l : List ℕ) (f : ℕ → ℕ → ℕ) : readAll l f 0 = 0 := by
  cases l <;> simp [readAll]

theorem readAll_zero_of_mem {l : List ℕ} {f : ℕ → ℕ → ℕ} {x : ℕ}
    (hx : x ∈ l) (h : ∀ d, f x d = 0) : ∀ d, readAll l f d = 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    intro d
    by_cases hd : d = 0
    · simp [hd]
    rw [readAll, if_neg hd]
    rcases List.mem_cons.mp hx with he | hm
    · subst a
      rw [h, readAll_zero]
    · exact ih hm (f a d)

theorem readAll_append (l r : List ℕ) (f : ℕ → ℕ → ℕ) (d : ℕ) :
    readAll (l ++ r) f d = readAll r f (readAll l f d) := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append, readAll, readAll]
    split
    · simp
    · exact ih (f a d)

theorem readSuffix_zero_of_enum
    {keep : List ℕ → List ℕ → ℕ → Bool}
    {poss₀ : List ℕ → List ℕ → Bool}
    {poss : List ℕ → List ℕ → ℕ → ℕ}
    (hp : ∀ p q, poss₀ p q = true → ∀ d, poss p q d = 0)
    (p : List ℕ) (r : ℕ) :
    ∀ q rem, enumSuffix keep poss₀ p r q rem = true →
      ∀ d, readSuffix keep poss p r q rem d = 0 := by
  induction r with
  | zero =>
    intro q rem h d
    have he : (rem == 0 && keep p q rem) = true := by
      exact (Bool.and_eq_true_iff.mp h).1
    have hv : poss₀ p q = true := (Bool.and_eq_true_iff.mp h).2
    simp [readSuffix, he, hp p q hv]
  | succ r ihr =>
    intro q rem h d
    rw [enumSuffix] at h
    by_cases hb : rem < r+1
    · simp [hb] at h
    rw [if_neg hb, Bool.and_eq_true] at h
    rw [readSuffix, if_neg hb, if_pos h.1]
    obtain ⟨x, hx, hh⟩ := List.any_eq_true.mp h.2
    exact readAll_zero_of_mem
      (f := fun z => readSuffix keep poss p r (q ++ [z]) (rem-z))
      hx (ihr (q ++ [x]) (rem-x) hh) d

theorem readPrefix_zero_of_enum
    {keep : List ℕ → List ℕ → ℕ → Bool}
    {poss₀ : List ℕ → List ℕ → Bool}
    {poss : List ℕ → List ℕ → ℕ → ℕ}
    (hp : ∀ p q, poss₀ p q = true → ∀ d, poss p q d = 0)
    (Q r : ℕ) :
    ∀ p rem lo, enumPrefix Q keep poss₀ r p rem lo = true →
      ∀ d, readPrefix Q keep poss r p rem lo d = 0 := by
  induction r with
  | zero =>
    intro p rem lo h d
    simp only [enumPrefix, Bool.and_eq_true, beq_iff_eq] at h
    rw [readPrefix, if_pos h.1]
    exact readSuffix_zero_of_enum hp p p.length [] Q h.2 d
  | succ r ihr =>
    intro p rem lo h d
    rw [enumPrefix] at h
    rw [readPrefix]
    obtain ⟨x, hx, hh⟩ := List.any_eq_true.mp h
    exact readAll_zero_of_mem
      (f := fun z => readPrefix Q keep poss r (p ++ [z]) (rem-z) z)
      hx (ihr (p ++ [x]) (rem-x) x hh) d

theorem readSearch_sound
    {keep : List ℕ → List ℕ → ℕ → Bool}
    {poss₀ : List ℕ → List ℕ → Bool}
    {poss : List ℕ → List ℕ → ℕ → ℕ}
    (hp : ∀ p q, poss₀ p q = true → ∀ d, poss p q d = 0)
    {n P Q d : ℕ} (hd : readSearch n P Q keep poss d ≠ 0) :
    enumerate n P Q keep poss₀ = false := by
  cases h : enumerate n P Q keep poss₀
  · rfl
  · exact (hd (readPrefix_zero_of_enum hp Q n [] P 1 h d)).elim

theorem readSearch_zero_of_witness {n P Q : ℕ} {p q : List ℕ}
    {keep : List ℕ → List ℕ → ℕ → Bool} {poss : List ℕ → List ℕ → ℕ → ℕ}
    (hp : p.length = n) (hq : q.length = n) (hP : p.sum = P) (hQ : q.sum = Q)
    (hppos : ∀ x ∈ p, 0 < x) (hqpos : ∀ x ∈ q, 0 < x)
    (hpord : ∀ i j, i < j → j < n → p.getD i 0 ≤ p.getD j 0)
    (hqord : ∀ i j, i < j → j < n → p.getD i 0 = p.getD j 0 →
      q.getD i 0 ≤ q.getD j 0)
    (hkeep : ∀ j ≤ n, keep p (q.take j) (q.drop j).sum = true)
    (hposs : ∀ d, poss p q d = 0) : ∀ d, readSearch n P Q keep poss d = 0 := by
  let poss₀ : List ℕ → List ℕ → Bool := fun p' q' => decide (p' = p ∧ q' = q)
  have hbridge (p' q' : List ℕ) (h : poss₀ p' q' = true) : ∀ d, poss p' q' d = 0 := by
    obtain ⟨rfl,rfl⟩ : p' = p ∧ q' = q := of_decide_eq_true h
    exact hposs
  have h := enumerate_complete hp hq hP hQ hppos hqpos hpord hqord hkeep
    (poss := poss₀) (by simp [poss₀])
  exact readPrefix_zero_of_enum hbridge Q n [] P 1 h

end A337
end

/-! ## A337Branch -/

section
namespace A337

theorem enumSuffix_false_of_children
    (keep : List ℕ → List ℕ → ℕ → Bool) (poss : List ℕ → List ℕ → Bool)
    (p : List ℕ) (r : ℕ) (q : List ℕ) (rem : ℕ)
    (h : ∀ x,
      (if r = 0 then max (suffixLo p q) rem else suffixLo p q) ≤ x →
      x ≤ rem-r → enumSuffix keep poss p r (q ++ [x]) (rem-x) = false) :
    enumSuffix keep poss p (r+1) q rem = false := by
  rw [enumSuffix]
  split
  · rfl
  · have hAny : (List.range' (if r = 0 then max (suffixLo p q) rem else suffixLo p q)
        (rem-r+1-(if r = 0 then max (suffixLo p q) rem else suffixLo p q))).any
      (fun x => enumSuffix keep poss p r (q ++ [x]) (rem-x)) = false := by
        rw [List.any_eq_false]
        intro x hx
        rw [List.mem_range'_1] at hx
        have hx' := h x hx.1 (by omega)
        simp [hx']
    simp [hAny]

theorem enumSuffix_false_of_budget
    (keep : List ℕ → List ℕ → ℕ → Bool) (poss : List ℕ → List ℕ → Bool)
    (p : List ℕ) (r : ℕ) (q : List ℕ) (rem : ℕ) (h : rem < r) :
    enumSuffix keep poss p r q rem = false := by
  cases r
  · omega
  · rw [enumSuffix, if_pos h]

theorem enumSuffix_false_of_keep
    (keep : List ℕ → List ℕ → ℕ → Bool) (poss : List ℕ → List ℕ → Bool)
    (p : List ℕ) (r : ℕ) (q : List ℕ) (rem : ℕ)
    (h : keep p q rem = false) : enumSuffix keep poss p r q rem = false := by
  cases r
  · simp [enumSuffix, h]
  · rw [enumSuffix]
    split <;> simp [h]

theorem enumPrefix_false_of_children (Q : ℕ)
    (keep : List ℕ → List ℕ → ℕ → Bool) (poss : List ℕ → List ℕ → Bool)
    (r : ℕ) (p : List ℕ) (rem lo : ℕ)
    (h : ∀ x, lo ≤ x → x ≤ rem/(r+1) →
      enumPrefix Q keep poss r (p ++ [x]) (rem-x) x = false) :
    enumPrefix Q keep poss (r+1) p rem lo = false := by
  rw [enumPrefix, List.any_eq_false]
  intro x hx
  rw [List.mem_range'_1] at hx
  have hx' := h x hx.1 (by omega)
  simp [hx']

theorem enumPrefix_zero_false_of_suffix (Q : ℕ)
    (keep : List ℕ → List ℕ → ℕ → Bool) (poss : List ℕ → List ℕ → Bool)
    (p : List ℕ) (rem lo : ℕ)
    (h : enumSuffix keep poss p p.length [] Q = false) :
    enumPrefix Q keep poss 0 p rem lo = false := by
  simp [enumPrefix, h]

end A337
end

/-! ## A337ReadBranch -/

section
namespace A337

theorem enumSuffix_false_of_read
    {keep : List ℕ → List ℕ → ℕ → Bool} {poss₀ : List ℕ → List ℕ → Bool}
    {poss : List ℕ → List ℕ → ℕ → ℕ}
    (hp : ∀ p q, poss₀ p q = true → ∀ d, poss p q d = 0)
    {p q : List ℕ} {r rem d : ℕ}
    (h : readSuffix keep poss p r q rem d ≠ 0) :
    enumSuffix keep poss₀ p r q rem = false := by
  cases he : enumSuffix keep poss₀ p r q rem
  · rfl
  · exact False.elim (h (readSuffix_zero_of_enum hp p r q rem he d))

theorem enumPrefix_false_of_read
    {Q : ℕ} {keep : List ℕ → List ℕ → ℕ → Bool}
    {poss₀ : List ℕ → List ℕ → Bool} {poss : List ℕ → List ℕ → ℕ → ℕ}
    (hp : ∀ p q, poss₀ p q = true → ∀ d, poss p q d = 0)
    {p : List ℕ} {r rem lo d : ℕ}
    (h : readPrefix Q keep poss r p rem lo d ≠ 0) :
    enumPrefix Q keep poss₀ r p rem lo = false := by
  cases he : enumPrefix Q keep poss₀ r p rem lo
  · rfl
  · exact False.elim (h (readPrefix_zero_of_enum hp Q r p rem lo he d))

def suffixChildren (p : List ℕ) (r : ℕ) (q : List ℕ) (rem : ℕ) : List ℕ :=
  let lo := if r = 0 then max (suffixLo p q) rem else suffixLo p q
  List.range' lo (rem-r+1-lo)

/-- Unrelated data streams may certify different children of a suffix node. -/
theorem enumSuffix_false_of_split_reads
    {keep : List ℕ → List ℕ → ℕ → Bool} {poss₀ : List ℕ → List ℕ → Bool}
    {poss : List ℕ → List ℕ → ℕ → ℕ}
    (hp : ∀ p q, poss₀ p q = true → ∀ d, poss p q d = 0)
    {p q : List ℕ} {r rem : ℕ} (data : ℕ → ℕ)
    (h : (suffixChildren p r q rem).all (fun x =>
      readSuffix keep poss p r (q ++ [x]) (rem-x) (data x) != 0) = true) :
    enumSuffix keep poss₀ p (r+1) q rem = false := by
  apply enumSuffix_false_of_children
  intro x hLo hHi
  have hx : x ∈ suffixChildren p r q rem := by
    unfold suffixChildren
    rw [List.mem_range'_1]
    exact ⟨hLo, by omega⟩
  exact enumSuffix_false_of_read hp (by simpa using List.all_eq_true.mp h x hx)

/-- Unrelated data streams may certify different children of a prefix node. -/
theorem enumPrefix_false_of_split_reads
    {Q : ℕ} {keep : List ℕ → List ℕ → ℕ → Bool}
    {poss₀ : List ℕ → List ℕ → Bool} {poss : List ℕ → List ℕ → ℕ → ℕ}
    (hp : ∀ p q, poss₀ p q = true → ∀ d, poss p q d = 0)
    {p : List ℕ} {r rem lo : ℕ} (data : ℕ → ℕ)
    (h : (List.range' lo (rem/(r+1)+1-lo)).all (fun x =>
      readPrefix Q keep poss r (p ++ [x]) (rem-x) x (data x) != 0) = true) :
    enumPrefix Q keep poss₀ (r+1) p rem lo = false := by
  apply enumPrefix_false_of_children
  intro x hLo hHi
  have hx : x ∈ List.range' lo (rem/(r+1)+1-lo) := by
    rw [List.mem_range'_1]
    omega
  exact enumPrefix_false_of_read hp (by simpa using List.all_eq_true.mp h x hx)

end A337
end

/-! ## A337Merge -/

section
namespace A337

/-- Open-ended consecutive range. The data-independent predicate is
shared by every leaf in the range. -/
def AllSpan (P : ℕ → Prop) (lo len : ℕ) : Prop :=
  ∀ x, lo ≤ x → x < lo + len → P x

theorem allNil {P : ℕ → Prop} {lo : ℕ} : AllSpan P lo 0 := by
  intro x h₁ h₂
  omega

theorem allCons {P : ℕ → Prop} {lo len : ℕ}
    (h : P lo) (hs : AllSpan P (lo+1) len) : AllSpan P lo (len+1) := by
  intro x h₁ h₂
  by_cases he : x = lo
  · subst x; exact h
  · exact hs x (by omega) (by omega)

/-- Optional balanced reducer. The right branch starts at the end of
the left branch, reducing proof-term depth to logarithmic depth. -/
theorem allAppend {P : ℕ → Prop} {lo l r : ℕ}
    (hl : AllSpan P lo l) (hr : AllSpan P (lo+l) r) : AllSpan P lo (l+r) := by
  intro x h₁ h₂
  by_cases hh : x < lo+l
  · exact hl x h₁ hh
  · exact hr x (by omega) (by omega)

theorem prefix_false_of_span (Q : ℕ)
    (keep : List ℕ → List ℕ → ℕ → Bool) (poss : List ℕ → List ℕ → Bool)
    (r : ℕ) (p : List ℕ) (rem lo : ℕ)
    (h : AllSpan (fun x => enumPrefix Q keep poss r (p ++ [x]) (rem-x) x = false)
      lo (rem/(r+1)+1-lo)) :
    enumPrefix Q keep poss (r+1) p rem lo = false := by
  apply enumPrefix_false_of_children
  intro x hLo hHi
  exact h x hLo (by omega)

def suffixFirst (p : List ℕ) (r : ℕ) (q : List ℕ) (rem : ℕ) : ℕ :=
  if r = 0 then max (suffixLo p q) rem else suffixLo p q

theorem suffix_false_of_span
    (keep : List ℕ → List ℕ → ℕ → Bool) (poss : List ℕ → List ℕ → Bool)
    (p : List ℕ) (r : ℕ) (q : List ℕ) (rem : ℕ)
    (h : AllSpan (fun x => enumSuffix keep poss p r (q ++ [x]) (rem-x) = false)
      (suffixFirst p r q rem) (rem-r+1-suffixFirst p r q rem)) :
    enumSuffix keep poss p (r+1) q rem = false := by
  apply enumSuffix_false_of_children
  intro x hLo hHi
  exact h x hLo (by unfold suffixFirst; omega)


end A337
end

/-! ## A337Check -/

section
namespace A337

def kReadP : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,p,rem,_,d =>
    if rem = 0 then
      readSuffixFast 8 tab8 (kReadPoss 8) p (kBad 8 false p) 8 [] 26 0 d
    else d
  | r+1,p,rem,lo,d => readAll (List.range' lo (rem/(r+1)+1-lo))
      (fun x => kReadP r (p ++ [x]) (rem-x) x) d

theorem kReadP_eq :
    kReadP = readPrefixFast 8 26 tab8 (kReadPoss 8) := by
  funext r p rem lo d
  induction r generalizing p rem lo d with
  | zero => simp only [kReadP,readPrefixFast,readFastEnum,kBad_eq]
  | succ r ih =>
    have he : kReadP r = readPrefixFast 8 26 tab8 (kReadPoss 8) r := by
      funext u v w e
      exact ih u v w e
    simp only [kReadP,readPrefixFast,he]

theorem checkP (r : ℕ) (p : List ℕ) (rem lo d : ℕ)
    (hl : p.length + r = 8) (h : kReadP r p rem lo d ≠ 0) :
    enumPrefix 26 (keep 8) (residual 8) r p rem lo = false := by
  rw [kReadP_eq,kReadPoss_eq,tab8_eq,readPrefixFast_eq_readPrefix _ _ hl] at h
  exact enumPrefix_false_of_read (fun _ _ h₁ => residual_spec.mp h₁) h

def kReadQ (p : List ℕ) (r : ℕ) (q : List ℕ) (rem d : ℕ) : ℕ :=
  readSuffixFast 8 tab8 (kReadPoss 8) p (kBad 8 false p) r q rem
    (kBadLoad 8 true q 8) d

theorem checkQ (p : List ℕ) (r : ℕ) (q : List ℕ) (rem d : ℕ)
    (hl : q.length + r = 8) (h : kReadQ p r q rem d ≠ 0) :
    enumSuffix (keep 8) (residual 8) p r q rem = false := by
  unfold kReadQ at h
  rw [kReadPoss_eq,kBad_eq,kBadLoad_eq,tab8_eq,readSuffixFast_eq_readSuffix _ hl] at h
  exact enumSuffix_false_of_read (fun _ _ h₁ => residual_spec.mp h₁) h



def kReadP7 : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,p,rem,_,d =>
    if rem = 0 then
      readSuffixFast 7 tab7 (kReadPoss 7) p (kBad 7 false p) 7 [] 19 0 d
    else d
  | r+1,p,rem,lo,d => readAll (List.range' lo (rem/(r+1)+1-lo))
      (fun x => kReadP7 r (p ++ [x]) (rem-x) x) d

theorem kReadP7_eq :
    kReadP7 = readPrefixFast 7 19 tab7 (kReadPoss 7) := by
  funext r p rem lo d
  induction r generalizing p rem lo d with
  | zero => simp only [kReadP7,readPrefixFast,readFastEnum,kBad_eq]
  | succ r ih =>
    have he : kReadP7 r = readPrefixFast 7 19 tab7 (kReadPoss 7) r := by
      funext u v w e
      exact ih u v w e
    simp only [kReadP7,readPrefixFast,he]

theorem checkP7 (r : ℕ) (p : List ℕ) (rem lo d : ℕ)
    (hl : p.length + r = 7) (h : kReadP7 r p rem lo d ≠ 0) :
    enumPrefix 19 (keep 7) (residual 7) r p rem lo = false := by
  rw [kReadP7_eq,kReadPoss_eq,show tab7 = keepTable 7 from rfl,readPrefixFast_eq_readPrefix _ _ hl] at h
  exact enumPrefix_false_of_read (fun _ _ h₁ => residual_spec.mp h₁) h

def kReadQ7 (p : List ℕ) (r : ℕ) (q : List ℕ) (rem d : ℕ) : ℕ :=
  readSuffixFast 7 tab7 (kReadPoss 7) p (kBad 7 false p) r q rem
    (kBadLoad 7 true q 7) d

theorem checkQ7 (p : List ℕ) (r : ℕ) (q : List ℕ) (rem d : ℕ)
    (hl : q.length + r = 7) (h : kReadQ7 p r q rem d ≠ 0) :
    enumSuffix (keep 7) (residual 7) p r q rem = false := by
  unfold kReadQ7 at h
  rw [kReadPoss_eq,kBad_eq,kBadLoad_eq,show tab7 = keepTable 7 from rfl,readSuffixFast_eq_readSuffix _ hl] at h
  exact enumSuffix_false_of_read (fun _ _ h₁ => residual_spec.mp h₁) h

end A337
end

/-! ## A337Req -/

section
namespace A337

def Demand (w : List ℕ) (x : ℕ) (T : Finset ℕ) : Prop :=
  ∀ v : List ℕ, v.Nodup → v.toFinset = T → (x :: v).Sublist w

private theorem cat_nodup {A : Finset ℕ} {u v : List ℕ}
    (hu : u.Nodup) (hv : v.Nodup) (hU : u.toFinset = A)
    (hV : ∀ a ∈ v, a ∉ A) : (u ++ v).Nodup := by
  refine List.nodup_append.mpr ⟨hu, hv, ?_⟩
  intro a hau b hb e
  subst b
  exact hV a hb (hU ▸ List.mem_toFinset.mpr hau)

theorem sublist_right_of_not_left {u v L R : List ℕ}
    (h : (u ++ v).Sublist (L ++ R)) (hu : ¬ u.Sublist L) : v.Sublist R := by
  obtain ⟨a, b, e, ha, hb⟩ := List.sublist_append_iff.mp h
  have hU : u.IsPrefix (u ++ v) := ⟨v, rfl⟩
  have hA : a.IsPrefix (u ++ v) := ⟨b, e.symm⟩
  by_cases hle : u.length ≤ a.length
  · exact False.elim (hu ((List.prefix_of_prefix_length_le hU hA hle).sublist.trans ha))
  · have hV : v.IsSuffix (u ++ v) := ⟨u, rfl⟩
    have hB : b.IsSuffix (u ++ v) := ⟨a, e.symm⟩
    have he : v.length ≤ b.length := by
      have hn := congrArg List.length e
      simp only [List.length_append] at hn
      omega
    exact (List.suffix_of_suffix_length_le hV hB he).sublist.trans hb

private theorem not_univ_witness {A : Finset ℕ} {w : List ℕ} (h : ¬ Univ A w) :
    ∃ v : List ℕ, v.Nodup ∧ v.toFinset = A ∧ ¬ v.Sublist w := by
  simp only [Univ, Classical.not_forall, Classical.not_imp] at h
  obtain ⟨v, hn, hV, hs⟩ := h
  exact ⟨v, hn, hV, hs⟩

theorem univ_compl_right {A S : Finset ℕ} {L R : List ℕ}
    (h : Univ A (L ++ R)) (hSA : S ⊆ A) (hL : ¬ Univ S L) : Univ (A \ S) R := by
  classical
  obtain ⟨u, hu, hU, hw⟩ := not_univ_witness hL
  intro v hv hV
  have hn : (u ++ v).Nodup := cat_nodup hu hv hU (by
    intro a ha
    exact (Finset.mem_sdiff.mp (hV ▸ List.mem_toFinset.mpr ha)).2)
  have hs : (u ++ v).toFinset = A := by
    rw [List.toFinset_append, hU, hV, Finset.union_sdiff_of_subset hSA]
  exact sublist_right_of_not_left (h (u ++ v) hn hs) hw

theorem sublist_drop_first {x : ℕ} {u w : List ℕ} (h : (x :: u).Sublist w) :
    u.Sublist (w.drop (w.idxOf x + 1)) := by
  induction w with
  | nil => simp at h
  | cons y w ih =>
    by_cases he : y = x
    · subst y
      simpa using List.cons_sublist_cons.mp h
    · have hh : (x :: u).Sublist w := by
        rcases List.sublist_cons_iff.mp h with hh | ⟨r, hr, _⟩
        · exact hh
        · exact False.elim (he (List.cons.inj hr).1.symm)
      simpa [List.idxOf_cons_ne _ he, Nat.succ_eq_add_one] using ih hh

theorem sublist_before_last {x : ℕ} {u L : List ℕ} (h : (u ++ [x]).Sublist L) :
    u.Sublist (L.take (L.length - 1 - L.reverse.idxOf x)) := by
  have hr : (x :: u.reverse).Sublist L.reverse := by
    simpa using h.reverse
  have hd := (sublist_drop_first hr).reverse
  simpa [List.reverse_drop, Nat.sub_sub, Nat.add_comm] using hd

theorem univ_of_univ_last {A S : Finset ℕ} {x : ℕ} {L R : List ℕ}
    (h : Univ A (L ++ R)) (hx : x ∉ S) (hA : insert x S ⊆ A)
    (hl : ¬ Univ S (L.take (L.length - 1 - L.reverse.idxOf x))) :
    Univ (A \ insert x S) R := by
  classical
  obtain ⟨u, hu, hU, hw⟩ := not_univ_witness hl
  have hn : (u ++ [x]).Nodup := cat_nodup hu (by simp) hU (by simpa using hx)
  have hs : (u ++ [x]).toFinset = insert x S := by
    simp [List.toFinset_append, hU]
  intro v hv hV
  have hnm := cat_nodup hn hv hs (by
    intro a ha
    exact (Finset.mem_sdiff.mp (hV ▸ List.mem_toFinset.mpr ha)).2)
  have hsm : ((u ++ [x]) ++ v).toFinset = A := by
    rw [List.toFinset_append, hs, hV, Finset.union_sdiff_of_subset hA]
  exact sublist_right_of_not_left (h _ hnm hsm) (fun hm => hw (sublist_before_last hm))

theorem demand_of_univ {A : Finset ℕ} {x : ℕ} {R : List ℕ}
    (h : Univ A R) (hx : x ∈ A) : Demand R x (A.erase x) := by
  intro v hv hV
  refine h (x :: v) ?_ ?_
  · refine List.nodup_cons.mpr ⟨?_, hv⟩
    intro hm
    exact Finset.notMem_erase x A (hV ▸ List.mem_toFinset.mpr hm)
  · rw [List.toFinset_cons, hV, Finset.insert_erase hx]

theorem demand_of_univ_last {A S : Finset ℕ} {x : ℕ} {L R : List ℕ}
    (h : Univ A (L ++ R)) (hx : x ∉ S) (hA : insert x S ⊆ A)
    (hl : ¬ Univ S (L.take (L.length - 1 - L.reverse.idxOf x))) :
    Demand R x (A \ insert x S) := by
  classical
  obtain ⟨u, hu, hU, hw⟩ := not_univ_witness hl
  intro v hv hV
  have hn : (u ++ [x]).Nodup := cat_nodup hu (by simp) hU (by simpa using hx)
  have hs : (u ++ [x]).toFinset = insert x S := by
    simp [List.toFinset_append, hU]
  have hnm := cat_nodup hn hv hs (by
    intro a ha
    exact (Finset.mem_sdiff.mp (hV ▸ List.mem_toFinset.mpr ha)).2)
  have hsm : ((u ++ [x]) ++ v).toFinset = A := by
    rw [List.toFinset_append, hs, hV, Finset.union_sdiff_of_subset hA]
  have bad : ¬ u.Sublist (L.take (L.length - 1 - L.reverse.idxOf x)) := hw
  have hh : (u ++ (x :: v)).Sublist (L ++ R) := by
    simpa [List.append_assoc] using h _ hnm hsm
  obtain ⟨a, b, e, ha, hb⟩ := List.sublist_append_iff.mp hh
  have hpre : (u ++ [x]).IsPrefix (u ++ (x :: v)) :=
    ⟨v, by simp [List.append_assoc]⟩
  have hpa : a.IsPrefix (u ++ (x :: v)) := ⟨b, e.symm⟩
  have hlt : a.length < (u ++ [x]).length := by
    by_contra! hn
    exact bad (sublist_before_last ((List.prefix_of_prefix_length_le hpre hpa hn).sublist.trans ha))
  have hvS : (x :: v).IsSuffix (u ++ (x :: v)) := ⟨u, rfl⟩
  have hBS : b.IsSuffix (u ++ (x :: v)) := ⟨a, e.symm⟩
  have hlen : (x :: v).length ≤ b.length := by
    have he := congrArg List.length e
    simp only [List.length_append, List.length_cons, List.length_nil] at hlt he ⊢
    omega
  exact (List.suffix_of_suffix_length_le hvS hBS hlen).sublist.trans hb

theorem demand_mem {R : List ℕ} {x : ℕ} {T : Finset ℕ}
    (h : Demand R x T) : x ∈ R := by
  exact (h (T.sort (· ≤ ·)) (T.sort_nodup _) (T.sort_toFinset _)).subset (by simp)

theorem demand_univ_drop {R : List ℕ} {x : ℕ} {T : Finset ℕ}
    (h : Demand R x T) : Univ T (R.drop (R.idxOf x + 1)) := by
  intro v hv hV
  exact sublist_drop_first (h v hv hV)

theorem demand_cons_ne {R : List ℕ} {x y : ℕ} {T : Finset ℕ}
    (h : Demand (y :: R) x T) (hne : x ≠ y) : Demand R x T := by
  intro v hv hV
  rcases List.sublist_cons_iff.mp (h v hv hV) with hs | ⟨_, he, _⟩
  · exact hs
  · exact False.elim (hne (List.cons.inj he).1)

theorem demand_cons_self {R : List ℕ} {x : ℕ} {T : Finset ℕ}
    (h : Demand (x :: R) x T) : Univ T R := by
  intro v hv hV
  exact List.cons_sublist_cons.mp (h v hv hV)

theorem cap_right {R : List ℕ} {x y : ℕ} (_hx : x ∈ R) (hy : y ∈ R)
    (hle : R.idxOf y ≤ R.idxOf x) :
    (R.drop (R.idxOf x + 1)).count y + 1 ≤ R.count y := by
  have hm : y ∈ R.take (R.idxOf x + 1) :=
    (List.mem_take_iff_idxOf_lt hy).mpr (by omega)
  have hp := List.count_pos_iff.mpr hm
  have he := congrArg (List.count y) (List.take_append_drop (R.idxOf x + 1) R)
  rw [List.count_append] at he
  omega

theorem cap_left {L : List ℕ} {x y : ℕ} (hx : x ∈ L) (hy : y ∈ L)
    (hle : L.reverse.idxOf y ≤ L.reverse.idxOf x) :
    (L.take (L.length - 1 - L.reverse.idxOf x)).count y + 1 ≤ L.count y := by
  have hd := cap_right (List.mem_reverse.mpr hx) (List.mem_reverse.mpr hy) hle
  have e : (L.reverse.drop (L.reverse.idxOf x + 1)).reverse =
      L.take (L.length - 1 - L.reverse.idxOf x) := by
    simp [List.reverse_drop, Nat.sub_sub, Nat.add_comm]
  rw [← e, List.count_reverse]
  simpa using hd

end A337
end

/-! ## A337MaskDef -/

section
namespace A337

def DemandMask (n : ℕ) (g R : List ℕ) : Prop :=
  ∀ i < n, g[i]?.getD 0 < 256^(2^n) ∧
    ∀ S ⊆ Finset.range n,
      lane (g[i]?.getD 0) (bitCode S) = 0 ∨
        (lane (g[i]?.getD 0) (bitCode S) = 128 ∧ i ∈ S ∧
          Demand R i (Finset.range n \ S))

end A337
end

/-! ## A337Upper -/

section
namespace A337Upper

def cover {n : ℕ} (s : List (Fin n)) : Prop :=
  ∀ p : List (Fin n), p.Nodup ∧ p.length = n → p.Sublist s

def formula (n : ℕ) : ℕ :=
  let k := Nat.log 2 n
  n ^ 2 - k * (n + 1) + 2 * (2 ^ k - 1)

def check {n : ℕ} (s : List (Fin n)) : Bool :=
  (List.finRange n).permutations'.all (fun p => p.isSublist s)

theorem check_sound {n : ℕ} (s : List (Fin n)) (hs : check s = true) : cover s := by
  intro p hp
  have hall : p.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hp.1, hp.2, Fintype.card_fin])
  have hperm : p.Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup hp.1 (List.nodup_finRange n)).mpr (fun v => ?_)
    exact ⟨fun _ => List.mem_finRange v, fun _ =>
      List.mem_toFinset.mp (by rw [hall]; exact Finset.mem_univ v)⟩
  exact List.isSublist_iff_sublist.mp
    (List.all_eq_true.mp hs p (List.mem_permutations'.mpr hperm))

def w1 : List (Fin 1) := [0]
def w2 : List (Fin 2) := [0,1,0]
def w3 : List (Fin 3) := [0,1,2,0,1,0,2]
def w4 : List (Fin 4) := [0,1,2,3,0,1,2,0,3,1,0,2]
def w5 : List (Fin 5) := [0,1,2,3,4,0,1,2,3,0,4,1,2,0,3,4,1,0,2]
def w6 : List (Fin 6) := [0,1,2,3,4,5,0,1,2,3,4,0,5,1,2,3,0,4,5,1,2,0,3,4,5,1,0,2]
def w7 : List (Fin 7) := [0,1,2,3,4,5,6,0,1,2,3,4,5,0,6,1,2,3,4,0,5,1,2,6,3,0,4,5,1,2,0,3,6,4,5,1,2,0,3]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem good1 : check w1 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem good2 : check w2 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem good3 : check w3 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem good4 : check w4 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem good5 : check w5 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem good6 : check w6 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private theorem good7 : check w7 = true := by decide +kernel

theorem witness (n : ℕ) (hn : 1 ≤ n) (ht : n ≤ 7) :
    ∃ s : List (Fin n), s.length = formula n ∧ cover s := by
  interval_cases n
  · exact ⟨w1, by decide +kernel, check_sound _ good1⟩
  · exact ⟨w2, by decide +kernel, check_sound _ good2⟩
  · exact ⟨w3, by decide +kernel, check_sound _ good3⟩
  · exact ⟨w4, by decide +kernel, check_sound _ good4⟩
  · exact ⟨w5, by decide +kernel, check_sound _ good5⟩
  · exact ⟨w6, by decide +kernel, check_sound _ good6⟩
  · exact ⟨w7, by decide +kernel, check_sound _ good7⟩

theorem upper (n : ℕ) (hn : 1 ≤ n) (ht : n ≤ 7) :
    sInf {m : ℕ | ∃ s : List (Fin n), s.length = m ∧ cover s} ≤ formula n := by
  apply csInf_le
  · exact ⟨0, fun x _ => Nat.zero_le x⟩
  · exact witness n hn ht

end A337Upper
end

/-! ## A337Lower -/

section
namespace A337
open scoped BigOperators

theorem exact_to_lower {n L : ℕ} (hL : 1 ≤ L)
    (h : ∀ w : List ℕ, w.length = L - 1 → ¬ Univ (Finset.range n) w) :
    ∀ w : List ℕ, Univ (Finset.range n) w → L ≤ w.length := by
  intro w hu
  by_contra! hw
  let u := w ++ List.replicate (L - 1 - w.length) 0
  have hl : u.length = L - 1 := by
    simp [u]
    omega
  apply h u hl
  intro v hn hv
  exact (hu v hn hv).trans (List.sublist_append_left _ _)

theorem transport_lower {n L : ℕ}
    (h : ∀ w : List (Fin n), A337Upper.cover w → L ≤ w.length) :
    ∀ A : Finset ℕ, ∀ w : List ℕ, A.card = n → Univ A w → L ≤ capSum A w := by
  classical
  intro A w hA hu
  let e : Fin n ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  let f : Fin n → ℕ := fun i => e i
  let ren : ℕ → Option (Fin n) := fun x => if hx : x ∈ A then some (e.symm ⟨x,hx⟩) else none
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have hlen (w : List ℕ) : (w.filterMap ren).length = capSum A w := by
    induction w with
    | nil => simp [capSum]
    | cons x w ih =>
      have hx : capSum A (x :: w) = capSum A w + (if x ∈ A then 1 else 0) := by
        simp [capSum, List.count_cons, beq_iff_eq, Finset.sum_add_distrib, Nat.add_comm]
      by_cases hxA : x ∈ A
      · simp [ren, hxA, hx, ← ih]
      · simp [ren, hxA, hx, ← ih]
  rw [← hlen w]
  apply h
  intro p hp
  have hall : p.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hp.1, hp.2, Fintype.card_fin])
  have hmap : (p.map f).toFinset = A := by
    ext x
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact (e i).property
    · intro hx
      refine ⟨e.symm ⟨x,hx⟩, List.mem_toFinset.mp (by rw [hall]; exact Finset.mem_univ _), ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  have hw := (hu _ (hp.1.map hf) hmap).filterMap ren
  have hback : (p.map f).filterMap ren = p := by
    rw [List.filterMap_map]
    change p.filterMap (ren ∘ f) = p
    have key (i : Fin n) : (ren ∘ f) i = some i := by simp [f, ren]
    rw [show ren ∘ f = some from funext key, List.filterMap_some]
  rwa [hback] at hw

theorem to_fin_lower {n L : ℕ}
    (h : ∀ w : List ℕ, Univ (Finset.range n) w → L ≤ w.length) :
    ∀ w : List (Fin n), A337Upper.cover w → L ≤ w.length := by
  cases n with
  | zero =>
    intro w _
    have h0 : Univ (Finset.range 0) [] := by
      intro p _ hp
      have he : p = [] := by
        by_contra! hn
        obtain ⟨x,q,rfl⟩ := List.exists_cons_of_ne_nil hn
        have : x ∈ (Finset.range 0) := hp ▸ List.mem_toFinset.mpr (by simp)
        simp at this
      simp [he]
    exact (h [] h0).trans (Nat.zero_le _)
  | succ n =>
    intro w hw
    let f : ℕ → Fin (n+1) := fun a => ⟨a % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    have hu : Univ (Finset.range (n+1)) (w.map Fin.val) := by
      intro v hv hV
      have hvlt (a : ℕ) (ha : a ∈ v) : a < n+1 :=
        Finset.mem_range.mp (hV ▸ List.mem_toFinset.mpr ha)
      have hf (a : ℕ) (ha : a ∈ v) : (f a).val = a := Nat.mod_eq_of_lt (hvlt a ha)
      have hn : (v.map f).Nodup := hv.map_on (fun x hx y hy eq => by
        simpa [hf x hx, hf y hy] using congrArg Fin.val eq)
      have hl : (v.map f).length = n+1 := by
        rw [List.length_map, ← List.toFinset_card_of_nodup hv, hV, Finset.card_range]
      have sub := (hw _ ⟨hn,hl⟩).map Fin.val
      rw [List.map_map] at sub
      have eq : v.map (Fin.val ∘ f) = v := by
        conv_rhs => rw [← List.map_id v]
        exact List.map_congr_left (fun a ha => hf a ha)
      rwa [eq] at sub
    simpa using h _ hu

theorem exact_to_fin_lower {n L : ℕ} (hL : 1 ≤ L)
    (h : ∀ w : List ℕ, w.length = L - 1 → ¬ Univ (Finset.range n) w) :
    ∀ w : List (Fin n), A337Upper.cover w → L ≤ w.length :=
  to_fin_lower (exact_to_lower hL h)

theorem exact_to_cap_lower {n L : ℕ} (hL : 1 ≤ L)
    (h : ∀ w : List ℕ, w.length = L - 1 → ¬ Univ (Finset.range n) w) :
    ∀ A : Finset ℕ, ∀ w : List ℕ, A.card = n → Univ A w → L ≤ capSum A w :=
  transport_lower (exact_to_fin_lower hL h)

private theorem last_new (w : List ℕ) (A : Finset ℕ) (ha : A.Nonempty)
    (hw : ∀ a ∈ A, a ∈ w) :
    ∃ (u : List ℕ) (a : ℕ) (v : List ℕ),
      w = u ++ a :: v ∧ a ∈ A ∧ a ∉ u ∧ (∀ b ∈ A.erase a, b ∈ u) := by
  induction w generalizing A with
  | nil =>
    obtain ⟨a, ha⟩ := ha
    exact False.elim (by simpa using hw a ha)
  | cons x w ih =>
    by_cases hx : x ∈ A
    · by_cases ht : (A.erase x).Nonempty
      · obtain ⟨u,a,v,he,ha,hn,hu⟩ := ih (A.erase x) ht (fun b hb => by
          rcases List.mem_cons.mp (hw b (Finset.mem_of_mem_erase hb)) with he | he
          · exact ((Finset.ne_of_mem_erase hb) he).elim
          · exact he)
        refine ⟨x::u,a,v,by simp [he],Finset.mem_of_mem_erase ha,?_,?_⟩
        · intro hh
          rcases List.mem_cons.mp hh with he | he
          · exact (Finset.ne_of_mem_erase ha) he
          · exact hn he
        · intro b hb
          by_cases hb' : b = x
          · simp [hb']
          · exact List.mem_cons_of_mem _ (hu _ (Finset.mem_erase.mpr
              ⟨Finset.ne_of_mem_erase hb, Finset.mem_erase.mpr ⟨hb', Finset.mem_of_mem_erase hb⟩⟩))
      · refine ⟨[],x,w,rfl,hx,List.not_mem_nil,?_⟩
        intro b hb
        exact (ht ⟨b,hb⟩).elim
    · obtain ⟨u,a,v,he,ha,hn,hu⟩ := ih A ha (fun b hb => by
        rcases List.mem_cons.mp (hw b hb) with he | he
        · exact (hx (he ▸ hb)).elim
        · exact he)
      refine ⟨x::u,a,v,by simp [he],ha,?_,fun b hb => List.mem_cons_of_mem _ (hu _ hb)⟩
      simp [hn, show a ≠ x from fun h => hx (h ▸ ha)]

theorem four (A : Finset ℕ) (w : List ℕ) (hu : Univ A w) (ha : A.card = 4)
    (hc : ∀ a ∈ A, w.count a ≤ 3)
    (h3 : ∀ (B : Finset ℕ) (v : List ℕ), B.card = 3 → Univ B v → 7 ≤ capSum B v) : False := by
  have hsub : A.toList.Sublist w := hu _ A.nodup_toList A.toList_toFinset
  obtain ⟨u,a,v,he,hma,hn,hmem⟩ :=
    last_new w A (Finset.card_pos.mp (by omega)) (fun b hb => hsub.subset (Finset.mem_toList.mpr hb))
  have hbcard : (A.erase a).card = 3 := by rw [Finset.card_erase_of_mem hma, ha]
  have hv : Univ (A.erase a) v := by
    intro p hp heq
    have hp' : (a::p).Nodup := List.nodup_cons.mpr ⟨fun hh => by
      have := List.mem_toFinset.mpr hh
      rw [heq] at this
      exact (Finset.ne_of_mem_erase this) rfl, hp⟩
    have he' : (a::p).toFinset = A := by
      ext b
      simp only [List.mem_toFinset, List.mem_cons]
      rw [← List.mem_toFinset, heq, Finset.mem_erase]
      by_cases h : b = a <;> simp [h, hma]
    have hh := hu _ hp' he'
    rw [he] at hh
    obtain ⟨p₁,p₂,heq,h₁,h₂⟩ := List.sublist_append_iff.mp hh
    cases p₁ with
    | nil =>
      simp only [List.nil_append] at heq
      exact List.cons_sublist_cons.mp (heq ▸ h₂)
    | cons b q =>
      have hab : a = b := by injection heq
      exact (hn (h₁.subset (by simp [hab]))).elim
  have hmin := h3 _ _ hbcard hv
  have hmax : capSum (A.erase a) v ≤ 6 := by
    calc capSum (A.erase a) v ≤ ∑ x ∈ A.erase a, (2 : ℕ) := by
          apply Finset.sum_le_sum
          intro b hb
          have hh := hc b (Finset.mem_of_mem_erase hb)
          have hpos := List.count_pos_iff.mpr (hmem b hb)
          rw [he, List.count_append, List.count_cons] at hh
          omega
         _ = 6 := by simp [hbcard]
  omega

end A337
end

/-! ## A337Bad -/

section
namespace A337
open scoped BigOperators

def badSide (n : ℕ) (right : Bool) (S : Finset ℕ) : Finset ℕ :=
  if right then Finset.range n \ S else S

private theorem badSide_subset {n : ℕ} {r : Bool} {S : Finset ℕ}
    (hs : S ⊆ Finset.range n) : badSide n r S ⊆ Finset.range n := by
  cases r
  · exact hs
  · exact Finset.sdiff_subset

private theorem packed_congr_bad {n x : ℕ} {f g : Finset ℕ → ℕ}
    (h : Packed n x f) (he : ∀ S ⊆ Finset.range n, f S = g S) : Packed n x g :=
  ⟨h.1, fun S hs => (h.2 S hs).trans (he S hs)⟩

private theorem packed_mask (n : ℕ) (r : Bool) {i : ℕ} (hi : i < n) :
    Packed n (badMask n r i) (fun S => if i ∈ badSide n r S then 1 else 0) := by
  classical
  cases r
  · exact packed_inLane _ _
  · refine packed_congr_bad (packed_outLane _ _) (fun S _ => ?_)
    by_cases h : i ∈ S <;> simp [badSide, h, hi]

def loadSum (n : ℕ) (r : Bool) (C : List ℕ) (k : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if i ∈ badSide n r S then C[i]?.getD 0 else 0

private theorem loadSum_bound {n k : ℕ} {r : Bool} {C : List ℕ} {S : Finset ℕ}
    (hk : k ≤ n) (hc : (∑ i ∈ Finset.range n, C[i]?.getD 0) ≤ 60) :
    loadSum n r C k S ≤ 60 := by
  unfold loadSum
  apply le_trans _ hc
  calc (∑ i ∈ Finset.range k, if i ∈ badSide n r S then C[i]?.getD 0 else 0)
      ≤ ∑ i ∈ Finset.range k, C[i]?.getD 0 := by
          apply Finset.sum_le_sum
          intro i _
          split <;> omega
    _ ≤ ∑ i ∈ Finset.range n, C[i]?.getD 0 :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hk)

private theorem coeff_bound {n i : ℕ} {C : List ℕ} (hi : i < n)
    (hc : (∑ i ∈ Finset.range n, C[i]?.getD 0) ≤ 60) : C[i]?.getD 0 ≤ 60 :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)).trans hc

theorem packed_badLoad (n : ℕ) (r : Bool) (C : List ℕ) (k : ℕ) (hk : k ≤ n)
    (hc : (∑ i ∈ Finset.range n, C[i]?.getD 0) ≤ 60) :
    Packed n (badLoad n r C k) (loadSum n r C k) := by
  classical
  induction k with
  | zero =>
    have hz (m : ℕ) : packLanes m (fun _ => 0) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => simp [packLanes, ih]
    have h0 : Packed n 0 (fun _ => 0) := by
      simpa only [constLane,hz] using packed_constLane n 0 (by decide)
    exact packed_congr_bad h0 (fun S _ => by simp [loadSum])
  | succ k ih =>
    have hi : k < n := hk
    have hcoef := coeff_bound hi hc
    have hp := (packed_mask n r hi).mul (C[k]?.getD 0) (by
      intro S _
      split <;> simp <;> omega)
    have hp' : Packed n (C[k]?.getD 0 * badMask n r k)
        (fun S => if k ∈ badSide n r S then C[k]?.getD 0 else 0) := by
      refine packed_congr_bad hp (fun S _ => ?_)
      split <;> simp
    have ha := (ih (Nat.le_of_lt hi)).add hp' (by
      intro S _
      have hz : loadSum n r C (k+1) S ≤ 60 := loadSum_bound hk hc
      simpa only [loadSum, Finset.sum_range_succ] using hz.trans_lt (by decide : 60 < 256))
    rw [badLoad]
    exact packed_congr_bad ha (fun S _ => by simp only [loadSum, Finset.sum_range_succ])

private theorem badSide_other {n i : ℕ} {S : Finset ℕ} (r : Bool) (hi : i < n) :
    i ∈ badSide n (!r) S ↔ i ∉ badSide n r S := by
  cases r <;> simp [badSide,hi]

private theorem packed_badEq (n : ℕ) (r : Bool) (C : List ℕ) (k : ℕ) (hk : k ≤ n) :
    Packed n (badEq n r C k) (fun S =>
      if (badSide n r S).card = 4 ∧ (∀ i < k, i ∈ badSide n r S → C[i]?.getD 0 = 3)
      then 128 else 0) := by
  classical
  induction k with
  | zero =>
    cases r
    · simpa [badEq,badSide] using packed_fourLane n
    · simpa [badEq,badSide] using packed_revFourLane n
  | succ k ih =>
    have hi : k < n := hk
    have p := ih (Nat.le_of_lt hi)
    rw [badEq]
    have fact (S : Finset ℕ) :
        (∀ i < k+1, i ∈ badSide n r S → C[i]?.getD 0 = 3) ↔
          (∀ i < k, i ∈ badSide n r S → C[i]?.getD 0 = 3) ∧
            (k ∈ badSide n r S → C[k]?.getD 0 = 3) := by
      constructor
      · intro h
        exact ⟨fun i hi hm => h i (by omega) hm, h k (by omega)⟩
      · rintro ⟨h₁,h₂⟩ i hi hm
        by_cases he : i = k
        · subst i; exact h₂ hm
        · exact h₁ i (by omega) hm
    split
    · rename_i h
      refine packed_congr_bad p (fun S _ => ?_)
      have hiff : ((badSide n r S).card = 4 ∧ ∀ i < k+1, i ∈ badSide n r S → C[i]?.getD 0 = 3) ↔
          ((badSide n r S).card = 4 ∧ ∀ i < k, i ∈ badSide n r S → C[i]?.getD 0 = 3) := by
        constructor
        · exact fun a => ⟨a.1, ((fact S).mp a.2).1⟩
        · exact fun a => ⟨a.1, (fact S).mpr ⟨a.2,fun _ => h⟩⟩
      by_cases u : (badSide n r S).card = 4 ∧ ∀ i < k, i ∈ badSide n r S → C[i]?.getD 0 = 3
      · rw [if_pos u, if_pos (hiff.mpr u)]
      · rw [if_neg u, if_neg (fun f => u (hiff.mp f))]
    · rename_i h
      have hmask := (packed_mask n (!r) hi).mul 128 (by intro S _; split <;> decide)
      refine packed_congr_bad (p.and hmask) (fun S _ => ?_)
      have hh := badSide_other (S := S) r hi
      by_cases hm : k ∈ badSide n r S
      · have ho : k ∉ badSide n (!r) S := fun h₀ => hh.mp h₀ hm
        have H : ¬ ((badSide n r S).card = 4 ∧ ∀ i < k+1, i ∈ badSide n r S → C[i]?.getD 0 = 3) :=
          fun h₀ => h (((fact S).mp h₀.2).2 hm)
        rw [if_neg ho, if_neg H]
        simp
      · have ho := hh.mpr hm
        have hiff : ((badSide n r S).card = 4 ∧ ∀ i < k+1, i ∈ badSide n r S → C[i]?.getD 0 = 3) ↔
            ((badSide n r S).card = 4 ∧ ∀ i < k, i ∈ badSide n r S → C[i]?.getD 0 = 3) :=
          ⟨fun a => ⟨a.1, ((fact S).mp a.2).1⟩,
            fun a => ⟨a.1, (fact S).mpr ⟨a.2,fun hh => (hm hh).elim⟩⟩⟩
        rw [if_pos ho, Nat.mul_one]
        by_cases u : (badSide n r S).card = 4 ∧ ∀ i < k, i ∈ badSide n r S → C[i]?.getD 0 = 3
        · rw [if_pos u, if_pos (hiff.mpr u)]
          decide
        · rw [if_neg u, if_neg (fun f => u (hiff.mp f))]
          decide

theorem highflag (x : Fin 256) :
    (128 : ℕ) &&& x.val = (if x.val < 128 then 0 else 128) := by
  have h : ∀ y : Fin 256, (128 : ℕ) &&& y.val = (if y.val < 128 then 0 else 128) := by
    decide +kernel
  exact h x

theorem bad_packed (n : ℕ) (r : Bool) (C : List ℕ)
    (hc : (∑ i ∈ Finset.range n, C[i]?.getD 0) ≤ 60) :
    Packed n (bad n r C) (fun S =>
      let T := badSide n r S
      if (∑ i ∈ T, C[i]?.getD 0) < lim T.card ∨
          (T.card = 4 ∧ ∀ i ∈ T, C[i]?.getD 0 = 3)
      then 128 else 0) := by
  classical
  have F := packed_constLane n 128 (by decide)
  have E := packed_badEq n r C n le_rfl
  have P := packed_badLoad n r C n le_rfl hc
  have B : Packed n (if r then revLimLane n else limLane n)
      (fun S => lim (badSide n r S).card) := by
    cases r
    · exact packed_limLane n
    · exact packed_revLimLane n
  have X := (F.sub B (fun S _ => (lim_le _).trans (by decide))).add P (by
    intro S _
    have hh : loadSum n r C n S ≤ 60 := loadSum_bound le_rfl hc
    omega)
  have J := F.and X
  have K := F.sub J (by
    intro S _
    let x := 128 - lim (badSide n r S).card + loadSum n r C n S
    have hx : x < 256 := by
      have hh : loadSum n r C n S ≤ 60 := loadSum_bound le_rfl hc
      dsimp [x]; omega
    change (128 : ℕ) &&& x ≤ 128
    rw [highflag ⟨x,hx⟩]
    split <;> decide)
  unfold bad
  refine packed_congr_bad (E.or K) (fun S hs => ?_)
  let T := badSide n r S
  have hT : T ⊆ Finset.range n := badSide_subset hs
  have hl : loadSum n r C n S = ∑ i ∈ T, C[i]?.getD 0 := by
    unfold loadSum
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hT h,h⟩⟩
  have he : (∀ i < n, i ∈ T → C[i]?.getD 0 = 3) ↔
      (∀ i ∈ T, C[i]?.getD 0 = 3) :=
    ⟨fun h i hi => h i (Finset.mem_range.mp (hT hi)) hi, fun h i _ hi => h i hi⟩
  have hh : loadSum n r C n S ≤ 60 := loadSum_bound le_rfl hc
  have hlim : lim T.card ≤ 52 := lim_le _
  let x := 128 - lim T.card + loadSum n r C n S
  have hx : x < 256 := by dsimp [x]; omega
  have hx' : x < 128 ↔ (∑ i ∈ T, C[i]?.getD 0) < lim T.card := by
    dsimp [x]; omega
  change ((if T.card = 4 ∧ (∀ i < n, i ∈ T → C[i]?.getD 0 = 3) then 128 else 0) |||
    (128 - ((128 : ℕ) &&& x))) = (if (∑ i ∈ T, C[i]?.getD 0) < lim T.card ∨
      (T.card = 4 ∧ ∀ i ∈ T, C[i]?.getD 0 = 3) then 128 else 0)
  rw [highflag ⟨x,hx⟩]
  simp only [he, hx']
  by_cases h₁ : (∑ i ∈ T, C[i]?.getD 0) < lim T.card
  · by_cases h₂ : T.card = 4 ∧ (∀ i ∈ T, C[i]?.getD 0 = 3)
    · rw [if_pos h₁, if_pos h₂, if_pos (Or.inl h₁)]
      decide
    · rw [if_pos h₁, if_neg h₂, if_pos (Or.inl h₁)]
      decide
  · by_cases h₂ : T.card = 4 ∧ (∀ i ∈ T, C[i]?.getD 0 = 3)
    · rw [if_neg h₁, if_pos h₂, if_pos (Or.inr h₂)]
      decide
    · rw [if_neg h₁, if_neg h₂, if_neg (fun j => j.elim h₁ h₂)]
      decide

theorem bad_sound {n : ℕ} {r : Bool} {C : List ℕ} {S : Finset ℕ}
    (_hn : 4 ≤ n) (hp : Prior n) (hs : S ⊆ Finset.range n)
    (ht : (badSide n r S).card < n)
    (hc : (∑ i ∈ Finset.range n, C[i]?.getD 0) ≤ 60)
    (hb : lane (bad n r C) (bitCode S) ≠ 0)
    (w : List ℕ) (hw : ∀ i ∈ badSide n r S, w.count i ≤ C[i]?.getD 0) :
    ¬ Univ (badSide n r S) w := by
  classical
  intro hu
  have hval := (bad_packed n r C hc).2 S hs
  rw [hval] at hb
  change (if (∑ i ∈ badSide n r S, C[i]?.getD 0) < lim (badSide n r S).card ∨
      ((badSide n r S).card = 4 ∧ ∀ i ∈ badSide n r S, C[i]?.getD 0 = 3)
      then 128 else 0) ≠ 0 at hb
  split at hb
  next hh =>
    rcases hh with hlt | ⟨h4, h3⟩
    · have hlow := hp _ _ ht hu
      have hcap : capSum (badSide n r S) w ≤ ∑ i ∈ badSide n r S, C[i]?.getD 0 :=
        Finset.sum_le_sum hw
      unfold capSum at hcap hlow
      omega
    · apply four _ _ hu h4 (fun i hi => (hw i hi).trans_eq (h3 i hi))
      intro A v ha hv
      have hl := hp A v (by omega) hv
      simpa [ha,lim] using hl
  next _ => exact hb rfl

end A337
end

/-! ## A337Union -/

section
namespace A337
open scoped BigOperators

def UnionMask (n m : ℕ) (R : List ℕ) : Prop :=
  m < 256^(2^n) ∧ ∀ S ⊆ Finset.range n,
    lane m (bitCode S) = 0 ∨
      (lane m (bitCode S) = 128 ∧ Univ (Finset.range n \ S) R)

theorem union_or {n m k : ℕ} {R : List ℕ}
    (hm : UnionMask n m R) (hk : UnionMask n k R) :
    UnionMask n (m ||| k) R := by
  have hx : Packed n m (fun S => lane m (bitCode S)) := ⟨hm.1, fun _ _ => rfl⟩
  have hy : Packed n k (fun S => lane k (bitCode S)) := ⟨hk.1, fun _ _ => rfl⟩
  refine ⟨(hx.or hy).1, ?_⟩
  intro S hS
  rw [lane_or]
  rcases hm.2 S hS with h0 | ⟨h1, hu⟩ <;>
    rcases hk.2 S hS with h2 | ⟨h3, hv⟩
  · left; simp [h0, h2]
  · right; exact ⟨by simp [h0, h3], hv⟩
  · right; exact ⟨by simp [h1, h2], hu⟩
  · right; exact ⟨by simp [h1, h3], hu⟩

theorem union_project {n m i : ℕ} {R : List ℕ}
    (hm : UnionMask n m R) (hi : i < n) :
    project n m i < 256^(2^n) ∧ ∀ S ⊆ Finset.range n,
      lane (project n m i) (bitCode S) = 0 ∨
        (lane (project n m i) (bitCode S) = 128 ∧ i ∈ S ∧
          Demand R i (Finset.range n \ S)) := by
  have hp : Packed n m (fun S => lane m (bitCode S)) := ⟨hm.1, fun _ _ => rfl⟩
  have he : ∀ S ⊆ Finset.range n, lane m (bitCode S) = 0 ∨ lane m (bitCode S) = 128 := by
    intro S hS
    rcases hm.2 S hS with h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have H := project_flags hi hp he
  refine ⟨H.1, ?_⟩
  intro S hS
  rw [H.2 S hS]
  by_cases hiS : i ∈ S
  · simp only [if_pos hiS]
    rcases hm.2 (S.erase i) ((Finset.erase_subset i S).trans hS) with hz | ⟨ha, hu⟩
    · exact Or.inl hz
    · right
      refine ⟨ha, hiS, ?_⟩
      have he : (Finset.range n \ S.erase i).erase i = Finset.range n \ S := by
        ext j
        by_cases e : j = i
        · subst j; simp [hiS]
        · simp [Finset.mem_erase, e]
      rw [← he]
      exact demand_of_univ hu (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi, Finset.notMem_erase i S⟩)
  · simp [hiS]

theorem union_mix_map {n m : ℕ} {g R : List ℕ} (hm : UnionMask n m R)
    (hg : DemandMask n g R) :
    DemandMask n ((List.range n).map (fun x => g[x]?.getD 0 ||| project n m x)) R := by
  intro i hi
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  obtain ⟨hb, hG⟩ := hg i hi
  obtain ⟨hp, hP⟩ := union_project hm hi
  have hgb : Packed n (g[i]?.getD 0) (fun S => lane (g[i]?.getD 0) (bitCode S)) :=
    ⟨hb, fun _ _ => rfl⟩
  have hpb : Packed n (project n m i) (fun S => lane (project n m i) (bitCode S)) :=
    ⟨hp, fun _ _ => rfl⟩
  refine ⟨(hgb.or hpb).1, ?_⟩
  intro S hS
  rw [lane_or]
  rcases hG S hS with h0 | ⟨h1, hiS, hu⟩ <;>
    rcases hP S hS with h2 | ⟨h3, hjS, hv⟩
  · left; simp [h0, h2]
  · right; exact ⟨by simp [h0, h3], hjS, hv⟩
  · right; exact ⟨by simp [h1, h2], hiS, hu⟩
  · right; exact ⟨by simp [h1, h3], hiS, hu⟩

theorem union_mix {n m : ℕ} {g R : List ℕ} (hm : UnionMask n m R)
    (hg : DemandMask n g R) : DemandMask n (mix n m g) R :=
  union_mix_map hm hg

theorem update_demand {n : ℕ} {g R : List ℕ} (hg : DemandMask n g R)
    (hgl : g.length = n) {i v : ℕ} (hi : i < n) (hv : v < 256^(2^n))
    (hm : ∀ S ⊆ Finset.range n,
      lane v (bitCode S) = 0 ∨
        (lane v (bitCode S) = 128 ∧ i ∈ S ∧ Demand R i (Finset.range n \ S))) :
    DemandMask n (g.set i v) R := by
  intro j hj
  by_cases hij : i = j
  · subst j
    rw [List.getElem?_set_self (by simpa [hgl] using hi)]
    exact ⟨hv, hm⟩
  · rw [List.getElem?_set_ne hij]
    exact hg j hj

theorem univ_empty (R : List ℕ) : Univ ∅ R := by
  intro v _ hv
  have h := (List.toFinset_eq_empty_iff v).mp hv
  subst v
  exact List.nil_sublist _

theorem bad_initial {n : ℕ} {p L R : List ℕ}
    (hn : 4 ≤ n) (hp : Prior n) (h : Univ (Finset.range n) (L ++ R))
    (hL : ∀ i < n, L.count i = p[i]?.getD 0)
    (hpsum : (∑ i ∈ Finset.range n, p[i]?.getD 0) ≤ 60) :
    UnionMask n (bad n false p) R := by
  have H := bad_packed n false p hpsum
  refine ⟨H.1, ?_⟩
  intro S hS
  by_cases hz : lane (bad n false p) (bitCode S) = 0
  · exact Or.inl hz
  · right
    refine ⟨?_, ?_⟩
    · have he := H.2 S hS
      rw [he] at hz ⊢
      change (if (∑ i ∈ S, p[i]?.getD 0) < lim S.card ∨
        (S.card = 4 ∧ ∀ i ∈ S, p[i]?.getD 0 = 3) then 128 else 0) ≠ 0 at hz
      change (if (∑ i ∈ S, p[i]?.getD 0) < lim S.card ∨
        (S.card = 4 ∧ ∀ i ∈ S, p[i]?.getD 0 = 3) then 128 else 0) = 128
      split
      · rfl
      · rename_i hfalse
        exact False.elim (hz (if_neg hfalse))
    · by_cases heq : S = Finset.range n
      · subst S
        simpa only [Finset.sdiff_self] using univ_empty R
      have hlt : S.card < n := by
        simpa only [Finset.card_range] using Finset.card_lt_card (lt_of_le_of_ne hS heq)
      apply univ_compl_right h hS
      exact bad_sound (r := false) (C := p) hn hp hS hlt hpsum hz L (fun i hi => le_of_eq (hL i (Finset.mem_range.mp (hS hi))))

end A337
end

/-! ## A337Pivot -/

section
namespace A337
open scoped BigOperators

theorem bad_last_step {n x : ℕ} {L R counts : List ℕ}
    (hn : 4 ≤ n) (hp : Prior n) (hu : Univ (Finset.range n) (L ++ R))
    (hx : x < n) (hc : (∑ i ∈ Finset.range n, counts[i]?.getD 0) ≤ 60)
    (hs : ∀ i < n, (L.take (L.length - 1 - L.reverse.idxOf x)).count i ≤
      counts[i]?.getD 0) :
    let v := project n (bad n false counts) x
    UnionMask n v R ∧
      (∀ S ⊆ Finset.range n, lane v (bitCode S) = 0 ∨
        (lane v (bitCode S) = 128 ∧ x ∈ S ∧ Demand R x (Finset.range n \ S))) := by
  classical
  dsimp only
  let b := bad n false counts
  let v := project n b x
  have hB := bad_packed n false counts hc
  have hP : Packed n b (fun S => lane b (bitCode S)) := ⟨hB.1, fun _ _ => rfl⟩
  have hflag : ∀ S ⊆ Finset.range n, lane b (bitCode S) = 0 ∨ lane b (bitCode S) = 128 := by
    intro S hS
    change lane (bad n false counts) (bitCode S) = 0 ∨ _
    rw [hB.2 S hS]
    dsimp only
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hV := project_flags hx hP hflag
  have step : ∀ S ⊆ Finset.range n, lane v (bitCode S) = 0 ∨
      (lane v (bitCode S) = 128 ∧ x ∈ S ∧
        Univ (Finset.range n \ S) R ∧ Demand R x (Finset.range n \ S)) := by
    intro S hS
    rw [hV.2 S hS]
    by_cases hxs : x ∈ S
    · simp only [if_pos hxs]
      have hSe : S.erase x ⊆ Finset.range n := (Finset.erase_subset x S).trans hS
      rcases hflag (S.erase x) hSe with hz | hone
      · exact Or.inl hz
      · right
        refine ⟨hone, hxs, ?_⟩
        have hxe : x ∉ S.erase x := Finset.notMem_erase x S
        have heq : S.erase x ≠ Finset.range n := by
          intro e
          apply hxe
          rw [e]
          exact Finset.mem_range.mpr hx
        have hcard : (badSide n false (S.erase x)).card < n := by
          change (S.erase x).card < n
          simpa only [Finset.card_range] using
            Finset.card_lt_card (lt_of_le_of_ne hSe heq)
        have hbad : lane (bad n false counts) (bitCode (S.erase x)) ≠ 0 := by
          change lane b (bitCode (S.erase x)) ≠ 0
          rw [hone]
          decide
        have hfalse := bad_sound (r := false) (C := counts) hn hp hSe hcard hc hbad
          (L.take (L.length - 1 - L.reverse.idxOf x))
          (fun i hi => hs i (Finset.mem_range.mp (hSe hi)))
        have hA : insert x (S.erase x) ⊆ Finset.range n := by
          simpa only [Finset.insert_erase hxs] using hS
        have hU := univ_of_univ_last hu hxe hA hfalse
        have hD := demand_of_univ_last hu hxe hA hfalse
        simpa only [Finset.insert_erase hxs] using And.intro hU hD
    · simp [hxs]
  exact ⟨⟨hV.1, fun S hS => (step S hS).imp id (fun h => ⟨h.1, h.2.2.1⟩)⟩,
    fun S hS => (step S hS).imp id (fun h => ⟨h.1, h.2.1, h.2.2.2⟩)⟩

end A337
end

/-! ## A337ExtCore -/

section
namespace A337

theorem advance_get {n y z : ℕ} {g : List ℕ} (hz : z < n) :
    (advance n g y)[z]?.getD 0 =
      if z=y then 0 else g[z]?.getD 0 ||| project n (g[y]?.getD 0) z := by
  simp [advance,List.getElem?_range hz]

theorem advance_sound {n y : ℕ} {g R : List ℕ} (hy : y < n)
    (hG : DemandMask n g (y :: R)) :
    DemandMask n (advance n g y) R := by
  intro z hz
  rw [advance_get hz]
  by_cases hyz : z=y
  · subst z
    simp only [if_pos rfl]
    refine ⟨by exact (packed_zero n).1,?_⟩
    intro S hS
    exact Or.inl (by simp [lane])
  · simp only [if_neg hyz]
    let fy := fun S => lane (g[y]?.getD 0) (bitCode S)
    let fz := fun S => lane (g[z]?.getD 0) (bitCode S)
    have hyP : Packed n (g[y]?.getD 0) fy := ⟨(hG y hy).1, by intros; rfl⟩
    have hzP : Packed n (g[z]?.getD 0) fz := ⟨(hG z hz).1, by intros; rfl⟩
    have hflag : ∀ S ⊆ Finset.range n, fy S = 0 ∨ fy S = 128 := by
      intro S hS
      rcases (hG y hy).2 S hS with h | h
      · exact Or.inl h
      · exact Or.inr h.1
    have pr := project_flags hz hyP hflag
    have hp := hzP.or pr
    refine ⟨hp.1,?_⟩
    intro S hS
    rw [hp.2 S hS]
    change (fz S ||| (if z ∈ S then fy (S.erase z) else 0)) = 0 ∨
      ((fz S ||| (if z ∈ S then fy (S.erase z) else 0)) = 128 ∧ z ∈ S ∧
        Demand R z (Finset.range n \ S))
    rcases (hG z hz).2 S hS with hz0 | ⟨hz1,hzS,hDz⟩
    · have ez : fz S = 0 := hz0
      by_cases hzS : z ∈ S
      · simp only [if_pos hzS,ez,Nat.zero_or]
        have hsub := (Finset.erase_subset z S).trans hS
        rcases (hG y hy).2 (S.erase z) hsub with hy0 | ⟨hy1,hyS,hDy⟩
        · exact Or.inl hy0
        · refine Or.inr ⟨hy1,hzS,?_⟩
          have hzT : z ∈ Finset.range n \ S.erase z :=
            Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hz,Finset.notMem_erase z S⟩
          have hU := demand_cons_self hDy
          have hh := demand_of_univ hU hzT
          have eq : (Finset.range n \ S.erase z).erase z = Finset.range n \ S := by
            ext k
            by_cases hk : k=z
            · subst k
              simp [hzS]
            · simp [Finset.mem_sdiff,Finset.mem_erase,hk]
          simpa only [eq] using hh
      · simp [ez,hzS]
    · have ez : fz S = 128 := hz1
      have hsub := (Finset.erase_subset z S).trans hS
      have hf := hflag _ hsub
      refine Or.inr ⟨?_,hzS,demand_cons_ne hDz hyz⟩
      rcases hf with e | e <;> simp [ez,hzS,e]

theorem shift_demand_inactive {n y : ℕ} {g R : List ℕ}
    (hy : y ∉ active n g) (hG : DemandMask n g (y :: R)) :
    DemandMask n g R := by
  intro i hi
  refine ⟨(hG i hi).1,?_⟩
  intro S hS
  rcases (hG i hi).2 S hS with h | ⟨hf,his,hd⟩
  · exact Or.inl h
  · by_cases hn : i=y
    · subst i
      have he : g[y]?.getD 0 = 0 := by
        by_contra! hg
        apply hy
        simp [active,hi,hg]
      simp [he,lane] at hf
    · exact Or.inr ⟨hf,his,demand_cons_ne hd hn⟩

private theorem expend_length (q : List ℕ) (y : ℕ) :
    (expend q y).length = q.length := List.length_set

private theorem expend_count {n y : ℕ} {q R : List ℕ}
    (hy : y < n) (hl : q.length=n)
    (h : ∀ i<n, (y::R).count i ≤ q[i]?.getD 0) :
    ∀ i<n, R.count i ≤ (expend q y)[i]?.getD 0 := by
  intro i hi
  have hh := h i hi
  by_cases e : i=y
  · subst i
    rw [expend,List.getElem?_set_self (hl ▸ hy)]
    simp only [Option.getD_some,List.count_cons_self] at *
    omega
  · rw [expend,List.getElem?_set_ne (Ne.symm e)]
    simpa [List.count_cons,e,Ne.symm e] using hh

private theorem expend_sum_range (n : ℕ) (q : List ℕ) (y : ℕ) :
    (∑ i ∈ Finset.range n, (expend q y)[i]?.getD 0) ≤
      (∑ i ∈ Finset.range n, q[i]?.getD 0) := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases e : i = y
  · subst i
    by_cases h : y < q.length
    · rw [expend,List.getElem?_set_self h]
      exact Nat.sub_le _ _
    · simp [expend,h]
  · rw [expend,List.getElem?_set_ne (Ne.symm e)]

theorem active_mem_right {n : ℕ} {g R : List ℕ} {y : ℕ}
    (hG : DemandMask n g R) (hy : y ∈ active n g) : y ∈ R := by
  have hy' : y < n ∧ g[y]?.getD 0 ≠ 0 := by simpa [active] using hy
  by_contra hn
  have hP : Packed n (g[y]?.getD 0) (fun S => lane (g[y]?.getD 0) (bitCode S)) :=
    ⟨(hG y hy'.1).1, by intros; rfl⟩
  apply hy'.2
  apply hP.zero_iff.2
  intro S hS
  rcases (hG y hy'.1).2 S hS with h | ⟨_,_,h⟩
  · exact h
  · exact False.elim (hn (demand_mem h))

theorem extend_sound_of_feasible {n : ℕ} {g q R : List ℕ}
    (hfeas : ∀ g q R : List ℕ, (∑ i ∈ Finset.range n, q[i]?.getD 0) ≤ 60 →
      (∀ i<n, R.count i ≤ q[i]?.getD 0) → DemandMask n g R → feasible n g q = true)
    (hqLen : q.length = n) (hqSum : (∑ i ∈ Finset.range n, q[i]?.getD 0) ≤ 60)
    (hR : ∀ i<n, R.count i ≤ q[i]?.getD 0) (hG : DemandMask n g R)
    (depth : ℕ) : extend n g q depth = true := by
  induction depth generalizing g q R with
  | zero =>
    have hs := hfeas g q R hqSum hR hG
    simp [extend,hs]
  | succ d ih =>
    induction R with
    | nil =>
      have he : active n g = [] := by
        cases ha : active n g with
        | nil => rfl
        | cons a as =>
          have hm : a ∈ active n g := by rw [ha]; simp
          have hfalse := active_mem_right hG hm
          simp at hfalse
      have hs := hfeas g q [] hqSum hR hG
      simp [extend,hs,he]
    | cons y R ihR =>
      by_cases hy : y ∈ active n g
      · have hy' : y < n := (by simpa [active] using hy : y < n ∧ g[y]?.getD 0 ≠ 0).1
        have hs := hfeas g q (y::R) hqSum hR hG
        have he : (active n g).isEmpty = false := by
          cases ha : active n g with
          | nil => simp [ha] at hy
          | cons a as => simp
        have hgo := ih (g := advance n g y) (q := expend q y) (R := R)
          ((expend_length q y).trans hqLen)
          ((expend_sum_range n q y).trans hqSum)
          (expend_count hy' hqLen hR) (advance_sound hy' hG)
        have hh : (active n g).any
            (fun z => extend n (advance n g z) (expend q z) d) = true :=
          List.any_eq_true.2 ⟨y,hy,hgo⟩
        simp [extend,hs,he,hh]
      · exact ihR (fun i hi => ((List.sublist_cons_self y R).count_le i).trans (hR i hi))
          (shift_demand_inactive hy hG)

end A337
end

/-! ## A337Feas -/

section
namespace A337
open scoped BigOperators

def FeasBadSafe (n : ℕ) : Prop :=
  ∀ C : List ℕ, (∑ i ∈ Finset.range n, C[i]?.getD 0) ≤ 60 →
    bad n true C < 256^(2^n) ∧
    ∀ S ⊆ Finset.range n, S.Nonempty → ∀ w : List ℕ,
      (∀ i ∈ Finset.range n \ S, w.count i ≤ C[i]?.getD 0) →
      Univ (Finset.range n \ S) w →
      lane (bad n true C) (bitCode S) = 0

private theorem reserve_coeff (q D : List ℕ) (i : ℕ) :
    (feasReserve q D)[i]?.getD 0 = q[i]?.getD 0 - if i ∈ D then 1 else 0 := by
  unfold feasReserve
  rw [List.getElem?_mapIdx]
  cases h : q[i]? <;> simp [h]

private theorem reserve_sum {n : ℕ} {q D : List ℕ}
    (h : (∑ i ∈ Finset.range n, q[i]?.getD 0) ≤ 60) :
    (∑ i ∈ Finset.range n, (feasReserve q D)[i]?.getD 0) ≤ 60 := by
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro i _
  rw [reserve_coeff]
  exact Nat.sub_le _ _

private theorem mem_of_active {n : ℕ} {g R : List ℕ}
    (hG : DemandMask n g R) {i : ℕ} (hi : i < n) (hactive : g[i]?.getD 0 ≠ 0) :
    i ∈ R := by
  by_contra hm
  apply hactive
  have hp : Packed n (g[i]?.getD 0) (fun S => lane (g[i]?.getD 0) (bitCode S)) :=
    ⟨(hG i hi).1, fun _ _ => rfl⟩
  apply hp.zero_iff.mpr
  intro S hS
  rcases (hG i hi).2 S hS with hz | ⟨_, _, hd⟩
  · exact hz
  · exact False.elim (hm (demand_mem hd))

private theorem exists_compatible {n : ℕ} {g q R todo : List ℕ}
    (hBad : FeasBadSafe n) (hq : (∑ i ∈ Finset.range n, q[i]?.getD 0) ≤ 60)
    (hR : ∀ i < n, R.count i ≤ q[i]?.getD 0) (hG : DemandMask n g R)
    (ht : ∀ i ∈ todo, i < n ∧ g[i]?.getD 0 ≠ 0) (hne : todo ≠ []) :
    ∃ i ∈ todo, (bad n true (feasReserve q todo) &&& g[i]?.getD 0) = 0 := by
  classical
  have hne' : todo.toFinset.Nonempty := by
    cases todo with
    | nil => contradiction
    | cons x xs => exact ⟨x, by simp⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image todo.toFinset (fun j => R.idxOf j) hne'
  have hit : i ∈ todo := List.mem_toFinset.mp hi
  have hin := (ht i hit).1
  have him : i ∈ R := mem_of_active hG hin (ht i hit).2
  let C := feasReserve q todo
  let B := bad n true C
  have hC := hBad C (reserve_sum hq)
  have hdrop : ∀ j < n, (R.drop (R.idxOf i + 1)).count j ≤ C[j]?.getD 0 := by
    intro j hj
    change _ ≤ (feasReserve q todo)[j]?.getD 0
    rw [reserve_coeff]
    by_cases hjt : j ∈ todo
    · have hjm := mem_of_active hG hj (ht j hjt).2
      have hd := cap_right him hjm (hmax j (List.mem_toFinset.mpr hjt))
      simp only [if_pos hjt]
      have hqj := hR j hj
      omega
    · simp only [if_neg hjt, Nat.sub_zero]
      exact ((List.drop_sublist _ _).count_le _).trans (hR j hj)
  refine ⟨i, hit, ?_⟩
  have hbPack : Packed n B (fun S => lane B (bitCode S)) := ⟨hC.1, fun _ _ => rfl⟩
  have hgPack : Packed n (g[i]?.getD 0) (fun S => lane (g[i]?.getD 0) (bitCode S)) :=
    ⟨(hG i hin).1, fun _ _ => rfl⟩
  apply (hbPack.and hgPack).zero_iff.mpr
  intro S hS
  rcases (hG i hin).2 S hS with hz | ⟨_, his, hd⟩
  · simp [hz]
  · have hz := hC.2 S hS ⟨i, his⟩ _ (by
      intro j hj
      exact hdrop j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)) (demand_univ_drop hd)
    change lane (bad n true C) (bitCode S) &&& _ = 0
    simp [hz]

private theorem feas_go_sound {n : ℕ} {g q R : List ℕ}
    (hBad : FeasBadSafe n) (hq : (∑ i ∈ Finset.range n, q[i]?.getD 0) ≤ 60)
    (hR : ∀ i < n, R.count i ≤ q[i]?.getD 0) (hG : DemandMask n g R)
    (k : ℕ) (todo : List ℕ) (hl : todo.length ≤ k)
    (ht : ∀ i ∈ todo, i < n ∧ g[i]?.getD 0 ≠ 0) :
    feasGo n g q k todo = true := by
  induction k generalizing todo with
  | zero =>
    cases todo with
    | nil => rfl
    | cons x xs => simp at hl
  | succ k ih =>
    by_cases hne : todo = []
    · subst todo; rfl
    · have hE : todo.isEmpty = false := by cases todo <;> simp_all
      obtain ⟨i, hi, hz⟩ := exists_compatible hBad hq hR hG ht hne
      let p := fun j : ℕ => (bad n true (feasReserve q todo) &&& g[j]?.getD 0) == 0
      obtain ⟨j, hj⟩ : ∃ j, todo.find? p = some j := by
        have hs : (todo.find? p).isSome := List.find?_isSome.mpr ⟨i, hi, by simp [p, hz]⟩
        cases hfind : todo.find? p with
        | none => simp [hfind] at hs
        | some a => exact ⟨a, rfl⟩
      have hjt := List.mem_of_find?_eq_some hj
      have hy : (todo.erase j).length ≤ k := by
        rw [List.length_erase_of_mem hjt]
        omega
      rw [feasGo, hE]
      simp only [Bool.false_eq_true, if_false]
      change (match todo.find? p with | none => false | some j => feasGo n g q k (todo.erase j)) = true
      rw [hj]
      exact ih _ hy (fun i hi => ht i (List.mem_of_mem_erase hi))

theorem feasible_sound_generic {n : ℕ} {g q R : List ℕ}
    (hBad : FeasBadSafe n) (hq : (∑ i ∈ Finset.range n, q[i]?.getD 0) ≤ 60)
    (hR : ∀ i < n, R.count i ≤ q[i]?.getD 0) (hG : DemandMask n g R) :
    feasible n g q = true := by
  have ht : ∀ i ∈ feasTodo n g, i < n ∧ g[i]?.getD 0 ≠ 0 := by
    intro i hi
    simpa [feasTodo] using hi
  have hl : (feasTodo n g).length ≤ n := by
    simpa [feasTodo] using (List.length_filter_le (fun i => g[i]?.getD 0 != 0) (List.range n))
  have hA : (feasTodo n g).all (fun i => q[i]?.getD 0 != 0) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hp := List.count_pos_iff.mpr (mem_of_active hG (ht i hi).1 (ht i hi).2)
    have hh := hR i (ht i hi).1
    simp
    omega
  dsimp only [feasible]
  rw [hA]
  simp [feas_go_sound hBad hq hR hG n _ hl ht]

theorem feasible_sound {n : ℕ} {g q R : List ℕ}
    (hn : 4 ≤ n) (hp : Prior n) (hqSum : (∑ i ∈ Finset.range n, q[i]?.getD 0) ≤ 60)
    (hR : ∀ i < n, R.count i ≤ q[i]?.getD 0) (hG : DemandMask n g R) :
    feasible n g q = true := by
  apply feasible_sound_generic _ hqSum hR hG
  intro C hc
  refine ⟨(bad_packed n true C hc).1, ?_⟩
  intro S hS hne w hw hu
  by_contra hbad
  have hcard : (badSide n true S).card < n := by
    have hpS := Finset.card_pos.mpr hne
    simp only [badSide, if_true, Finset.card_sdiff_of_subset hS, Finset.card_range]
    omega
  exact bad_sound hn hp hS hcard hc hbad w hw hu

end A337
end

/-! ## A337Block -/

section
namespace A337
open scoped BigOperators

theorem blocked_false {n : ℕ} {g q R : List ℕ} (hn : 4 ≤ n) (hp : Prior n)
    (hq : (∑ i ∈ Finset.range n, q[i]?.getD 0) ≤ 60)
    (hR : ∀ i < n, R.count i ≤ q[i]?.getD 0) (hG : DemandMask n g R)
    (tag : ℕ) : blocked n g q tag = false := by
  classical
  cases hB : blocked n g q tag with
  | false => rfl
  | true =>
    exfalso
    let t := blockTodo n tag
    let g' := (List.range n).map fun i => if tag.testBit i then g[i]?.getD 0 else 0
    have he : ∀ i < n, g'[i]?.getD 0 = if tag.testBit i then g[i]?.getD 0 else 0 := by
      intro i hi
      simp only [g', List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    change (!t.isEmpty &&
      (t.all (fun i => g[i]?.getD 0 != 0) &&
        (t.any (fun i => q[i]?.getD 0 == 0) ||
          (t.all (fun i => (bad n true (feasReserve q t) &&& g[i]?.getD 0) != 0))))) = true at hB
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hB
    obtain ⟨hNE, hAct, hBlock⟩ := hB
    have hG' : DemandMask n g' R := by
      intro i hi
      rw [he i hi]
      split
      · exact hG i hi
      · exact ⟨by positivity, fun _ _ => Or.inl (by simp [lane])⟩
    have hTodo : feasTodo n g' = t := by
      unfold feasTodo t blockTodo
      apply List.filter_congr
      intro i hi
      rw [he i (List.mem_range.mp hi)]
      cases eb : tag.testBit i with
      | false => simp only [Bool.false_eq_true, if_false, bne_self_eq_false]
      | true =>
        have hm : i ∈ t := List.mem_filter.mpr ⟨hi, eb⟩
        simpa [eb] using List.all_eq_true.mp hAct i hm
    have hf := feasible_sound hn hp hq hR hG'
    have hGood : (t.all (fun i => q[i]?.getD 0 != 0)) = true ∧
        feasGo n g' q n t = true := by
      simpa only [feasible, hTodo, Bool.and_eq_true] using hf
    rcases hBlock with h0 | hfails
    · obtain ⟨i, hi, hz⟩ := List.any_eq_true.mp h0
      have h := List.all_eq_true.mp hGood.1 i hi
      simp_all
    · have hFind : t.find? (fun i : ℕ =>
          (bad n true (feasReserve q t) &&& g'[i]?.getD 0) == 0) = none := by
        apply List.find?_eq_none.mpr
        intro i hi hyes
        have hmem : i < n ∧ tag.testBit i = true := by
          simpa [t, blockTodo] using hi
        rw [he i hmem.1, if_pos hmem.2] at hyes
        have hnz := List.all_eq_true.mp hfails i hi
        simp_all
      cases n with
      | zero => omega
      | succ k =>
        have hE : t.isEmpty = false := by
          cases he : t.isEmpty <;> simp_all
        simp [feasGo, hE, hFind] at hGood

end A337
end

/-! ## A337ReadExtend -/

section
namespace A337
private theorem read_expend_length (q : List ℕ) (y : ℕ) :
    (expend q y).length = q.length := List.length_set

private theorem read_expend_count {n y : ℕ} {q R : List ℕ}
    (hy : y < n) (hl : q.length=n)
    (h : ∀ i<n, (y::R).count i ≤ q[i]?.getD 0) :
    ∀ i<n, R.count i ≤ (expend q y)[i]?.getD 0 := by
  intro i hi
  have hh := h i hi
  by_cases e : i=y
  · subst i
    rw [expend,List.getElem?_set_self (hl ▸ hy)]
    simp only [Option.getD_some,List.count_cons_self] at *
    omega
  · rw [expend,List.getElem?_set_ne (Ne.symm e)]
    simpa [List.count_cons,e,Ne.symm e] using hh

private theorem read_expend_sum_range (n : ℕ) (q : List ℕ) (y : ℕ) :
    (∑ i ∈ Finset.range n, (expend q y)[i]?.getD 0) ≤
      (∑ i ∈ Finset.range n, q[i]?.getD 0) := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases e : i = y
  · subst i
    by_cases h : y < q.length
    · rw [expend,List.getElem?_set_self h]
      exact Nat.sub_le _ _
    · simp [expend,h]
  · rw [expend,List.getElem?_set_ne (Ne.symm e)]


theorem readExtend_sound {n : ℕ} {g q R : List ℕ} (hn : 4 ≤ n) (hp : Prior n)
    (hqLen : q.length = n) (hqSum : (∑ i ∈ Finset.range n, q[i]?.getD 0) ≤ 60)
    (hR : ∀ i<n, R.count i ≤ q[i]?.getD 0) (hG : DemandMask n g R)
    (depth data : ℕ) : readExtend n g q depth data = 0 := by
  induction depth generalizing g q R data with
  | zero =>
    by_cases ht : 0 < data % 256
    · simp [readExtend,ht,blocked_false hn hp hqSum hR hG]
    · simp [readExtend,ht]
  | succ d ih =>
    induction R with
    | nil =>
      have he : active n g = [] := by
        cases ha : active n g with
        | nil => rfl
        | cons a as =>
          have hm : a ∈ active n g := by rw [ha]; simp
          have hfalse := active_mem_right hG hm
          simp at hfalse
      by_cases ht : 0 < data % 256
      · simp [readExtend,ht,blocked_false hn hp hqSum hR hG]
      · simp [readExtend,ht,he]
    | cons y R ihR =>
      by_cases hy : y ∈ active n g
      · have hy' : y < n := (by simpa [active] using hy : y < n ∧ g[y]?.getD 0 ≠ 0).1
        by_cases ht : 0 < data % 256
        · simp [readExtend,ht,blocked_false hn hp hqSum hR hG]
        · have he : (active n g).isEmpty = false := by
            cases ha : active n g with
            | nil => simp [ha] at hy
            | cons a as => simp
          have hgo (t : ℕ) := ih (g := advance n g y) (q := expend q y) (R := R) (data := t)
            ((read_expend_length q y).trans hqLen)
            ((read_expend_sum_range n q y).trans hqSum)
            (read_expend_count hy' hqLen hR) (advance_sound hy' hG)
          have hh : readAll (active n g)
              (fun z t => readExtend n (advance n g z) (expend q z) d t) (data/256) = 0 :=
            readAll_zero_of_mem hy hgo _
          simp [readExtend,ht,he,hh]
      · exact ihR (fun i hi => ((List.sublist_cons_self y R).count_le i).trans (hR i hi))
          (shift_demand_inactive hy hG)

end A337
end

/-! ## A337CountDef -/

section
namespace A337

def Ordered (n : ℕ) (L R : List ℕ) : Prop :=
  ∀ i j, i < j → j < n →
    L.count i ≤ L.count j ∧ (L.count i = L.count j → R.count i ≤ R.count j) ∧
      (L.count i = L.count j → R.count i = R.count j → L.reverse.idxOf j ≤ L.reverse.idxOf i)

/-- A word's multiplicities, indexed by the alphabet in increasing order. -/
def counts (n : ℕ) (w : List ℕ) : List ℕ :=
  (List.range n).map fun i => w.count i

@[simp] theorem counts_length (n : ℕ) (w : List ℕ) : (counts n w).length = n := by
  simp [counts]

theorem counts_getD {n i : ℕ} (w : List ℕ) (hi : i < n) :
    (counts n w).getD i 0 = w.count i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [counts]

theorem counts_entry_pos {n : ℕ} {w : List ℕ}
    (h : ∀ i < n, 0 < w.count i) : ∀ c ∈ counts n w, 0 < c := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  exact h i (List.mem_range.mp hi)

theorem counts_sum {n : ℕ} {w : List ℕ} (h : ∀ i ∈ w, i < n) :
    (counts n w).sum = w.length := by
  have hr : (List.range n).toFinset = Finset.range n := by
    ext i
    simp
  have hf : w.toFinset ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr (h i (List.mem_toFinset.mp hi))
  unfold counts
  rw [← List.sum_toFinset _ List.nodup_range, hr, ← List.sum_toFinset_count_eq_length]
  symm
  apply Finset.sum_subset hf
  intro i _ hi
  exact List.count_eq_zero.mpr (fun hm => hi (List.mem_toFinset.mpr hm))

end A337
end

/-! ## A337Sort -/

section
namespace A337

private theorem radix_mono {a b x y B : ℕ}
    (hy : y < B) (h : a * B + x ≤ b * B + y) : a ≤ b := by
  by_contra! h'
  have h'' := Nat.mul_le_mul_right B (show b + 1 ≤ a by omega)
  rw [Nat.add_mul, Nat.one_mul] at h''
  omega

private theorem idx_map (f : ℕ → ℕ) (hf : Function.Injective f) (x : ℕ) (l : List ℕ) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.idxOf_cons, hf.beq_eq, ih]

private theorem normalized_univ {n : ℕ} {w : List ℕ}
    (U : Univ (Finset.range n) w) (f : ℕ ≃ ℕ)
    (hf : ∀ x, f x < n ↔ x < n) : Univ (Finset.range n) (w.map f) := by
  intro v hv hV
  let v' := v.map f.symm
  have hv' : v'.Nodup := hv.map f.symm.injective
  have hV' : v'.toFinset = Finset.range n := by
    ext x
    rw [List.mem_toFinset, Finset.mem_range]
    have hmem : x ∈ v' ↔ f x ∈ v := by
      change x ∈ v.map f.symm ↔ f x ∈ v
      constructor
      · intro hx
        obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hx
        simpa [← hxy] using hy
      · intro hx
        exact List.mem_map.mpr ⟨f x, hx, f.symm_apply_apply x⟩
    rw [hmem, ← List.mem_toFinset, hV, Finset.mem_range, hf]
  have hun := (U v' hv' hV').map f
  simpa [v', List.map_map, Function.comp_def] using hun

theorem normalize {n P Q : ℕ} {w : List ℕ}
    (U : Univ (Finset.range n) w) (hw : ∀ i ∈ w, i < n) (h : w.length = P + Q) :
    ∃ L R : List ℕ, Univ (Finset.range n) (L ++ R) ∧ L.length = P ∧ R.length = Q ∧
      (∀ i ∈ L ++ R, i < n) ∧ ∀ i j, i < j → j < n →
      L.count i ≤ L.count j ∧ (L.count i = L.count j → R.count i ≤ R.count j) ∧
      (L.count i = L.count j → R.count i = R.count j → L.reverse.idxOf j ≤ L.reverse.idxOf i) := by
  let A := w.take P
  let C := w.drop P
  have hA : A.length = P := by simp [A, List.length_take, h]
  have hC : C.length = Q := by simp [C, List.length_drop, h]
  have hAC : A ++ C = w := List.take_append_drop _ _
  let B := P + Q + 1
  let dep : ℕ → ℕ := fun a => P - A.reverse.idxOf a
  let key : ℕ → ℕ := fun a => (A.count a * B + C.count a) * B + dep a
  let cmp : ℕ → ℕ → Bool := fun a b => decide (key a ≤ key b)
  let s := (List.range n).mergeSort cmp
  have hp : s.Perm (List.range n) := List.mergeSort_perm _ _
  have hs : s.length = n := hp.length_eq.trans List.length_range
  have hn : s.Nodup := hp.nodup_iff.mpr List.nodup_range
  have hm (x : ℕ) : x ∈ s ↔ x < n := hp.mem_iff.trans List.mem_range
  have ho : s.Pairwise (fun a b => cmp a b) := by
    apply List.pairwise_mergeSort
    · intro a b c
      simp only [cmp, decide_eq_true_eq]
      exact Nat.le_trans
    · intro a b
      simpa [cmp, Bool.or_eq_true] using Nat.le_total (key a) (key b)
  have hidx (x : ℕ) (hx : x < n) : s.idxOf x < s.length :=
    List.idxOf_lt_length_iff.mpr ((hm x).mpr hx)
  let e : ℕ ≃ ℕ :=
    { toFun := fun x => if x < n then s.idxOf x else x
      invFun := fun x => if hx : x < n then s[x]'(hs ▸ hx) else x
      left_inv := by
        intro x
        dsimp
        split
        next hx =>
          rw [dif_pos (hs ▸ hidx x hx)]
          exact List.getElem_idxOf (hidx x hx)
        next => rfl
      right_inv := by
        intro x
        dsimp
        split
        next hx =>
          have hm' := (hm _).mp (List.getElem_mem (l := s) (hs ▸ hx))
          rw [if_pos hm']
          exact hn.idxOf_getElem _ _
        next => rfl }
  have he (x : ℕ) : e x < n ↔ x < n := by
    by_cases hx : x < n
    · simp [e, hx, hs ▸ hidx x hx]
    · simp [e, hx]
  refine ⟨A.map e, C.map e, ?_, by simpa using hA, by simpa using hC, ?_, ?_⟩
  · rw [← List.map_append, hAC]
    exact normalized_univ U e he
  · rw [← List.map_append, hAC]
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact (he j).mpr (hw j hj)
  · intro i j hij hj
    have hi : i < n := lt_trans hij hj
    let a := s[i]'(hs ▸ hi)
    let b := s[j]'(hs ▸ hj)
    have hea : e a = i := by
      have ha := (hm a).mp (List.getElem_mem (l := s) (hs ▸ hi))
      simpa [e, a, ha] using hn.idxOf_getElem i (hs ▸ hi)
    have heb : e b = j := by
      have hb := (hm b).mp (List.getElem_mem (l := s) (hs ▸ hj))
      simpa [e, b, hb] using hn.idxOf_getElem j (hs ▸ hj)
    have hk : key a ≤ key b := by
      have hk' := List.pairwise_iff_getElem.mp ho i j (hs ▸ hi) (hs ▸ hj) hij
      simpa [cmp, a, b] using hk'
    have hd : dep b < B := by simp [B, dep]; omega
    have hc : C.count b < B := by
      have := List.count_le_length (a := b) (l := C)
      omega
    have hmid := radix_mono hd hk
    have hl := radix_mono hc hmid
    rw [← hea, ← heb]
    simp only [List.count_map_of_injective _ _ e.injective, ← List.map_reverse, idx_map _ e.injective]
    refine ⟨hl, ?_, ?_⟩
    · intro hh
      rwa [hh, Nat.add_le_add_iff_left] at hmid
    · intro hh hh'
      have hd' : dep a ≤ dep b := by simpa [key, hh, hh'] using hk
      have ha : A.reverse.idxOf a ≤ P := by simpa [hA] using List.idxOf_le_length (a := a) (l := A.reverse)
      have hb : A.reverse.idxOf b ≤ P := by simpa [hA] using List.idxOf_le_length (a := b) (l := A.reverse)
      dsimp [dep] at hd'
      omega

theorem capSum_le_length_sort (S : Finset ℕ) (R : List ℕ) : capSum S R ≤ R.length := by
  induction R with
  | nil => simp [capSum]
  | cons a R ih =>
    classical
    simp only [capSum, List.count_cons, beq_iff_eq, List.length_cons] at *
    rw [Finset.sum_add_distrib]
    have hs : (∑ x ∈ S, (if a = x then 1 else 0 : ℕ)) ≤ 1 := by
      by_cases ha : a ∈ S
      · rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hxa
          simp [Ne.symm hxa]
        · exact fun hn => (hn ha).elim
      · have hz : (∑ x ∈ S, (if a = x then 1 else 0 : ℕ)) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hax : a ≠ x := fun he => ha (he ▸ hx)
          simp [hax]
        omega
    omega

theorem left_count_pos_of_cap {n Q i : ℕ} {L R : List ℕ} {g : ℕ → ℕ}
    (U : Univ (Finset.range n) (L ++ R)) (hi : i < n)
    (hR : R.length = Q) (hQ : Q < g (n - 1))
    (lower : ∀ S v, S.card = n - 1 → Univ S v → g (n - 1) ≤ capSum S v) :
    0 < L.count i := by
  by_contra! hh
  have hnot : i ∉ L := List.count_eq_zero.mp (by omega)
  let S := (Finset.range n).erase i
  have hi' : i ∈ Finset.range n := Finset.mem_range.mpr hi
  have hcard : S.card = n - 1 := by simp [S, Finset.card_erase_of_mem hi']
  have hu : Univ S R := by
    intro v hv hvS
    have hni : i ∉ v := by
      rw [← List.mem_toFinset, hvS]
      exact Finset.notMem_erase i _
    have hV : (i :: v).toFinset = Finset.range n := by
      rw [List.toFinset_cons, hvS]
      exact Finset.insert_erase hi'
    have ht := U (i :: v) (List.nodup_cons.mpr ⟨hni, hv⟩) hV
    clear U hh
    induction L with
    | nil => exact List.sublist_of_cons_sublist (by simpa using ht)
    | cons a l ih =>
      simp only [List.mem_cons, not_or] at hnot
      exact ih hnot.2 (by
        rw [List.cons_append, List.cons_sublist_cons'] at ht
        exact ht.resolve_right (fun he => hnot.1 he.1))
  have hb := lower S R hcard hu
  have hc := capSum_le_length_sort S R
  omega

theorem right_count_pos_of_cap {n P i : ℕ} {L R : List ℕ} {g : ℕ → ℕ}
    (U : Univ (Finset.range n) (L ++ R)) (hi : i < n)
    (hL : L.length = P) (hP : P < g (n - 1))
    (lower : ∀ S v, S.card = n - 1 → Univ S v → g (n - 1) ≤ capSum S v) :
    0 < R.count i := by
  have hU : Univ (Finset.range n) (R.reverse ++ L.reverse) := by
    intro v hv hV
    have hV' : v.reverse.toFinset = Finset.range n := by
      ext x
      simp [← hV]
    simpa using (U v.reverse (List.nodup_reverse.mpr hv) hV').reverse
  have hp := left_count_pos_of_cap hU hi (by simpa using hL) hP lower
  simpa using hp

end A337
end

/-! ## A337Keep -/

section
namespace A337
open scoped BigOperators

private theorem sum_getD (q : List ℕ) :
    (∑ i ∈ Finset.range q.length, q[i]?.getD 0) = q.sum := by
  induction q with
  | nil => simp
  | cons a q ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ← ih]
    simp [Nat.add_comm]

private theorem sum_tail (q : List ℕ) (j : ℕ) (hj : j ≤ q.length) :
    (∑ i ∈ Finset.range q.length \ Finset.range j, q[i]?.getD 0) = (q.drop j).sum := by
  have he (i : ℕ) (hi : i ∈ Finset.range j) : (q.take j)[i]?.getD 0 = q[i]?.getD 0 :=
    congrArg (fun o : Option ℕ => o.getD 0) (List.getElem?_take_of_lt (Finset.mem_range.mp hi))
  have hj' : (q.take j).length = j := by simp [List.length_take, Nat.min_eq_left hj]
  have ht := sum_getD (q.take j)
  rw [hj', Finset.sum_congr rfl he] at ht
  have hd := Finset.sum_sdiff (s₁ := Finset.range j) (s₂ := Finset.range q.length)
    (f := fun i => q[i]?.getD 0) (Finset.range_mono hj)
  rw [ht, sum_getD] at hd
  have hwhole := congrArg List.sum (List.take_append_drop j q)
  rw [List.sum_append] at hwhole
  omega

private theorem twoSlice (n j : ℕ) (q : List ℕ) (hq : q.length = n)
    (hj : j ≤ n) (hp : ∀ i < n, 0 < q[i]?.getD 0)
    (T : Finset ℕ) (hT : T ⊆ Finset.range n) :
    let D := Finset.range n \ Finset.range j
    let M := D ∩ T
    let v := (∑ i ∈ T, (q.take j)[i]?.getD 0) + M.card +
      ((q.drop j).sum - (n-j)) * (if M.Nonempty then 1 else 0)
    n-j ≤ (q.drop j).sum ∧ (∑ i ∈ T, q[i]?.getD 0) ≤ v ∧ v ≤ q.sum := by
  classical
  dsimp only
  let D := Finset.range n \ Finset.range j
  let M := D ∩ T
  let f := fun i : ℕ => q[i]?.getD 0
  let P := ∑ i ∈ T, (q.take j)[i]?.getD 0
  let Q := (q.drop j).sum
  change n-j ≤ Q ∧ (∑ i ∈ T, f i) ≤ P + M.card +
    (Q-(n-j)) * (if M.Nonempty then 1 else 0) ∧
    P + M.card + (Q-(n-j)) * (if M.Nonempty then 1 else 0) ≤ q.sum
  have dcard : D.card = n-j := by
    simp [D, Finset.card_sdiff_of_subset (Finset.range_mono hj)]
  have dsum : ∑ i ∈ D, f i = Q := by
    have hh := sum_tail q j (hq ▸ hj)
    simpa only [hq, D, f, Q] using hh
  have one (B : Finset ℕ) (hB : B ⊆ Finset.range n) : B.card ≤ ∑ i ∈ B, f i := by
    simpa using Finset.sum_le_sum (f := fun _ : ℕ => (1:ℕ)) (g := f)
      (fun i hi => hp i (Finset.mem_range.mp (hB hi)))
  have dpos := one D Finset.sdiff_subset
  rw [dcard, dsum] at dpos
  have hMD : M ⊆ D := Finset.inter_subset_left
  have hMT : M ⊆ T := Finset.inter_subset_right
  have hsplit : (∑ i ∈ T, f i) = P + ∑ i ∈ M, f i := by
    have he := Finset.sum_sdiff (f := f) hMT
    have heq : (∑ i ∈ T \ M, f i) = P := by
      have e : T \ M = T.filter (fun i => i < j) := by
        ext x
        have hx (h : x ∈ T) : x < n := Finset.mem_range.mp (hT h)
        simp only [Finset.mem_sdiff, Finset.mem_filter, M, D, Finset.mem_inter, Finset.mem_range]
        by_cases h : x ∈ T <;> simp [h, hx]
      rw [e]
      dsimp only [P]
      calc
        _ = ∑ i ∈ T.filter (fun i => i < j), (q.take j)[i]?.getD 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          exact (congrArg (fun o : Option ℕ => o.getD 0)
            (List.getElem?_take_of_lt (Finset.mem_filter.mp hi).2)).symm
        _ = _ := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro x _ hn
          have hle : j ≤ x := by simpa [Finset.mem_filter, ‹x ∈ T›] using hn
          simp [List.getElem?_take_eq_none hle]
    omega
  have hmcard := Finset.card_le_card hMD
  rw [dcard] at hmcard
  refine ⟨dpos, ?_, ?_⟩
  · rw [hsplit]
    by_cases hM : M.Nonempty
    · have hu := Finset.sum_sdiff (f := f) hMD
      have hl := one (D \ M) (Finset.sdiff_subset.trans (show D ⊆ Finset.range n from Finset.sdiff_subset))
      rw [Finset.card_sdiff_of_subset hMD, dcard] at hl
      rw [dsum] at hu
      simp [hM]
      omega
    · have hMe : M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hM
      simp [hMe]
  · have hh : P ≤ (q.take j).sum := by
      have hx : (∑ i ∈ T, (q.take j)[i]?.getD 0) ≤
          ∑ i ∈ Finset.range n, (q.take j)[i]?.getD 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hT (by intros; exact Nat.zero_le _)
      have hy : (∑ i ∈ Finset.range n, (q.take j)[i]?.getD 0) = (q.take j).sum := by
        rw [← sum_getD (q.take j)]
        symm
        apply Finset.sum_subset (Finset.range_mono (by rw [List.length_take, hq, Nat.min_eq_left hj]; exact hj))
        intro x _ hn
        have hle : (q.take j).length ≤ x :=
          Nat.le_of_not_gt (fun hx => hn (Finset.mem_range.mpr hx))
        simp [List.getElem?_eq_none hle]
      exact hx.trans_eq hy
    have hw := congrArg List.sum (List.take_append_drop j q)
    rw [List.sum_append] at hw
    by_cases he : M.Nonempty
    · simp [he]
      omega
    · simp [he]
      omega


private theorem congr_keep {n x : ℕ} {f g : Finset ℕ → ℕ} (hx : Packed n x f)
    (he : ∀ S ⊆ Finset.range n, f S = g S) : Packed n x g :=
  ⟨hx.1, fun S hs => (hx.2 S hs).trans (he S hs)⟩

private theorem keepSpare_packed (n j k : ℕ) (hk : k ≤ n) :
    Packed n (keepSpare n j k)
      (fun S => if ((Finset.range k \ Finset.range j) ∩ (Finset.range n \ S)).Nonempty then 1 else 0) := by
  classical
  induction k with
  | zero =>
    refine ⟨by positivity, ?_⟩
    intro S hs
    simp [keepSpare, lane]
  | succ k ih =>
    have hkn : k < n := hk
    have h := ih (by omega)
    rw [keepSpare]
    by_cases hjk : j ≤ k
    · rw [if_pos hjk]
      refine congr_keep (h.or (packed_outLane n k)) (fun S hs => ?_)
      have hiff : ((Finset.range (k + 1) \ Finset.range j) ∩
          (Finset.range n \ S)).Nonempty ↔
          ((Finset.range k \ Finset.range j) ∩
          (Finset.range n \ S)).Nonempty ∨ k ∉ S := by
        simp only [Finset.Nonempty, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_range]
        constructor
        · rintro ⟨i, ⟨hi, hj⟩, hn, hm⟩
          by_cases e : i < k
          · exact Or.inl ⟨i, ⟨e,hj⟩,hn,hm⟩
          · have eq : i = k := by omega
            exact Or.inr (eq ▸ hm)
        · rintro (⟨i, ⟨hi,hj⟩,hn,hm⟩ | ho)
          · exact ⟨i, ⟨by omega,hj⟩,hn,hm⟩
          · exact ⟨k,⟨by omega,by omega⟩,hkn,ho⟩
      by_cases E : ((Finset.range k \ Finset.range j) ∩
          (Finset.range n \ S)).Nonempty <;> by_cases I : k ∈ S <;> simp [hiff, E, I]
    · rw [if_neg hjk]
      refine congr_keep h (fun S hs => ?_)
      have he : Finset.range (k+1) \ Finset.range j = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (Finset.range_mono (by omega))
      have he' : Finset.range k \ Finset.range j = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (Finset.range_mono (by omega))
      simp [he, he']

private theorem sum_counts_bound (n : ℕ) (q : List ℕ) (w : List ℕ)
    (h : ∀ i < n, q[i]?.getD 0 = w.count i) :
    (∑ i ∈ Finset.range n, q[i]?.getD 0) ≤ w.length := by
  calc
    _ = capSum (Finset.range n) w :=
      Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))
    _ ≤ _ := capSum_le_length_sort _ _

private theorem packed_badLoad_right (n : ℕ) (q : List ℕ)
    (hc : (∑ i ∈ Finset.range n, q[i]?.getD 0) ≤ 60) :
    Packed n (badLoad n true q n) (fun S => ∑ i ∈ Finset.range n \ S, q[i]?.getD 0) := by
  refine congr_keep (packed_badLoad n true q n le_rfl hc) (fun S hs => ?_)
  rw [loadSum, ← Finset.sum_filter]
  simp only [badSide, if_true]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  tauto

private theorem keepMandatory_packed (n j : ℕ) (hn : n ≤ 60) :
    Packed n (keepMandatory n j)
      (fun S => ((Finset.range n \ Finset.range j) ∩ (Finset.range n \ S)).card) := by
  classical
  let q := (List.range n).map fun i => if j ≤ i then 1 else 0
  have get (i : ℕ) (hi : i < n) : q[i]?.getD 0 = if j ≤ i then 1 else 0 := by
    simp [q, hi]
  have hlim : (∑ i ∈ Finset.range n, q[i]?.getD 0) ≤ 60 := by
    refine le_trans (Finset.sum_le_sum (g := fun _ => 1) (fun i hi => ?_)) (by simpa)
    rw [get i (Finset.mem_range.mp hi)]
    split <;> omega
  refine congr_keep (packed_badLoad_right n q hlim) (fun S hs => ?_)
  calc
    (∑ i ∈ Finset.range n \ S, q[i]?.getD 0) =
        ∑ i ∈ Finset.range n \ S, if j ≤ i then 1 else 0 :=
      Finset.sum_congr rfl (fun i hi => get i (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1))
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_one]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_range]
      simp only [not_lt]
      tauto


private theorem sum_take_le (q : List ℕ) (n j : ℕ) (hq : q.length = n) :
    (∑ i ∈ Finset.range n, (q.take j)[i]?.getD 0) ≤ q.sum := by
  rw [← sum_getD q, hq]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : i < j
  · rw [List.getElem?_take_of_lt h]
  · rw [List.getElem?_take_eq_none (by omega)]
    exact Nat.zero_le _

theorem keep_sound {n : ℕ} {p q L R : List ℕ} (hn : 4 ≤ n) (hp : Prior n)
    (hu : Univ (Finset.range n) (L ++ R)) (hpl : p.length = n) (hql : q.length = n)
    (hc : ∀ i < n, p[i]?.getD 0 = L.count i ∧ q[i]?.getD 0 = R.count i ∧ 0 < R.count i)
    (hlen : L.length+R.length ≤ 60) :
    ∀ j ≤ n, keep n p (q.take j) ((q.drop j).sum) = true := by
  classical
  intro j hj
  let E := Finset.range n
  let D := E \ Finset.range j
  let T := fun S : Finset ℕ => E \ S
  let M := fun S : Finset ℕ => D ∩ T S
  let P := fun S : Finset ℕ => ∑ i ∈ T S, (q.take j)[i]?.getD 0
  let Q := (q.drop j).sum
  let A := fun S : Finset ℕ => P S + (M S).card + (Q - (n-j)) * (if (M S).Nonempty then 1 else 0)
  have hP := sum_counts_bound n p L (fun i hi => (hc i hi).1)
  have hR := sum_counts_bound n q R (fun i hi => (hc i hi).2.1)
  have hp60 : (∑ i ∈ E, p[i]?.getD 0) ≤ 60 := by dsimp [E]; omega
  have hq60 : q.sum ≤ 60 := by rw [← sum_getD q, hql]; omega
  have hpos : ∀ i < n, 0 < q[i]?.getD 0 := fun i hi => (hc i hi).2.1 ▸ (hc i hi).2.2
  have hn60 : n ≤ 60 := by
    have hh := Finset.sum_le_sum (f := fun _ : ℕ => (1:ℕ)) (g := fun i : ℕ => q[i]?.getD 0)
      (s := E) (fun i hi => hpos i (Finset.mem_range.mp hi))
    simp [E] at hh
    omega
  have hslice (S : Finset ℕ) :
      n-j ≤ Q ∧ (∑ i ∈ T S, q[i]?.getD 0) ≤ A S ∧ A S ≤ q.sum :=
    twoSlice n j q hql hj hpos (T S) Finset.sdiff_subset
  have qlen : (q.take j).length = j := by simp [List.length_take, hql, Nat.min_eq_left hj]
  have H := packed_badLoad_right n (q.take j) ((sum_take_le q n j hql).trans hq60)
  have K := keepMandatory_packed n j hn60
  have O := (keepSpare_packed n j n le_rfl).mul (Q-(n-j)) (by
    intro S hs
    have hm := (hslice S).2.2
    change (Q-(n-j)) * (if (M S).Nonempty then 1 else 0) < 256
    dsimp only [A] at hm
    omega)
  have HK := H.add K (by
    intro S hs
    have hm := (hslice S).2.2
    change P S + (M S).card < 256
    dsimp only [A] at hm
    omega)
  have HKO := HK.add O (by
    intro S hs
    change A S < 256
    exact ((hslice S).2.2.trans hq60).trans_lt (by decide))
  have flag := packed_constLane n 128 (by decide)
  have F := flag.sub (packed_revLimLane n) (fun S _ => (lim_le _).trans (by decide))
  have V := F.add HKO (by
    intro S hs
    change 128 - lim (T S).card + A S < 256
    have hh := (hslice S).2.2.trans hq60
    omega)
  have U := flag.and V
  have W := flag.sub U (by
    intro S hs
    change 128 &&& (128 - lim (T S).card + A S) ≤ 128
    exact Nat.and_le_left)
  have B := bad_packed n false p hp60
  unfold keep
  rw [qlen, if_neg (not_lt_of_ge (hslice ∅).1), beq_iff_eq]
  apply (B.and W).zero_iff.mpr
  intro S hs
  let X := 128 - lim (T S).card + A S
  change (if (∑ i ∈ S, p[i]?.getD 0) < lim S.card ∨
      (S.card = 4 ∧ ∀ i ∈ S, p[i]?.getD 0 = 3) then 128 else 0) &&&
    (128 - (128 &&& X)) = 0
  by_cases hb : lane (bad n false p) (bitCode S) = 0
  · rw [B.2 S hs] at hb
    exact (congrArg (fun v : ℕ => v &&& (128 - (128 &&& X))) hb).trans (by simp)
  · have hL : S.card < n ∨ S = E := by
      by_cases hS : S = E
      · exact Or.inr hS
      · exact Or.inl (by simpa only [E, Finset.card_range] using
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hS⟩))
    have hr : lim (T S).card ≤ A S := by
      rcases hL with hl | rfl
      · have hbad := bad_sound (r := false) hn hp hs hl hp60 hb L (fun i hi =>
          ((hc i (Finset.mem_range.mp (hs hi))).1).ge)
        have hRu : Univ (T S) R := univ_compl_right hu hs hbad
        have hTc : (T S).card < n := by
          have he : S.Nonempty := by
            by_contra hno
            have e := Finset.not_nonempty_iff_eq_empty.mp hno
            have hh := B.2 S hs
            rw [e] at hh
            have hz : lane (bad n false p) (bitCode ∅) = 0 := by
              simpa [badSide, lim] using hh
            exact hb (e.symm ▸ hz)
          simpa only [T, E, Finset.card_sdiff_of_subset hs, Finset.card_range] using
            (show n - S.card < n by have := Finset.card_pos.mpr he; omega)
        have hlow := hp (T S) R hTc hRu
        have heq : capSum (T S) R = ∑ i ∈ T S, q[i]?.getD 0 :=
          Finset.sum_congr rfl (fun i hi => ((hc i (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1)).2.1).symm)
        exact (hlow.trans_eq heq).trans (hslice S).2.1
      · simp [T, lim]
    have hx : X < 256 := by
      have hm := (hslice S).2.2.trans hq60
      dsimp only [X]
      omega
    have hX : ¬ X < 128 := by
      have hl := lim_le (T S).card
      dsimp only [X]
      omega
    rw [highflag ⟨X,hx⟩, if_neg hX]
    simp

end A337
end

/-! ## A337Finish -/

section
namespace A337

private theorem in_range_pad {n : ℕ} (hn : 0 < n) {w : List ℕ}
    (U : Univ (Finset.range n) w) :
    ∃ w' : List ℕ, Univ (Finset.range n) w' ∧ w'.length = w.length ∧
      ∀ i ∈ w', i < n := by
  let w₀ := w.filter fun i => decide (i < n)
  have hle : w₀.length ≤ w.length := List.filter_sublist.length_le
  refine ⟨w₀ ++ List.replicate (w.length - w₀.length) 0, ?_, ?_, ?_⟩
  · intro v hv hV
    have hf := (U v hv hV).filter (fun i => decide (i < n))
    have he : v.filter (fun i => decide (i < n)) = v := by
      apply List.filter_eq_self.mpr
      intro i hi
      apply decide_eq_true
      apply Finset.mem_range.mp
      rw [← hV]
      exact List.mem_toFinset.mpr hi
    rw [he] at hf
    exact hf.trans (List.sublist_append_left _ _)
  · simp [List.length_append]
    omega
  · intro i hi
    rcases List.mem_append.mp hi with hx | hx
    · simpa [w₀] using (List.mem_filter.mp hx).2
    · simpa [List.eq_of_mem_replicate hx] using hn

private theorem cut_numeric {n : ℕ} (hn : 4 ≤ n) (h8 : n ≤ 8) :
    (lim n - 1) / 2 < lim (n-1) ∧
    lim n - 1 - (lim n - 1) / 2 < lim (n-1) ∧ lim n - 1 ≤ 51 := by
  interval_cases n <;> decide

theorem finish_of_keep {n P Q : ℕ} {poss : List ℕ → List ℕ → Bool}
    (hn : 4 ≤ n) (h8 : n ≤ 8) (hp : Prior n)
    (hP : P = (lim n - 1)/2) (hQ : Q = lim n - 1 - P)
    (hposs : ∀ L R : List ℕ, Univ (Finset.range n) (L++R) →
      (∀ i < n, 0 < L.count i ∧ 0 < R.count i) → (L++R).length ≤ 51 →
      Ordered n L R → (∀ i ∈ L++R, i < n) → poss (counts n L) (counts n R) = true)
    (hkeep : ∀ L R : List ℕ, Univ (Finset.range n) (L++R) →
      (∀ i < n, 0 < L.count i ∧ 0 < R.count i) → (L++R).length ≤ 51 →
      Ordered n L R → (∀ i ∈ L++R, i < n) →
      ∀ j ≤ n, keep n (counts n L) ((counts n R).take j) ((counts n R).drop j).sum = true)
    (hfalse : enumerate n P Q (keep n) poss = false) :
    ∀ w : List ℕ, w.length = lim n - 1 → ¬ Univ (Finset.range n) w := by
  intro w hw U
  have hPQ : P + Q = lim n - 1 := by omega
  obtain ⟨v, hV, hv, hvin⟩ := in_range_pad (show 0 < n by omega) U
  have hvl : v.length = P + Q := by omega
  obtain ⟨L, R, hU, hL, hR, hmem, hord⟩ := normalize hV hvin hvl
  obtain ⟨hpLim, hqLim, htot⟩ := cut_numeric hn h8
  have hpLim' : P < lim (n-1) := by simpa [hP] using hpLim
  have hqLim' : Q < lim (n-1) := by simpa [hQ, hP] using hqLim
  have hprior (A : Finset ℕ) (z : List ℕ) (hA : A.card = n-1) (hu : Univ A z) :
      lim (n-1) ≤ capSum A z := by
    rw [← hA]
    exact hp A z (by omega) hu
  have hpos (i : ℕ) (hi : i < n) : 0 < L.count i ∧ 0 < R.count i :=
    ⟨left_count_pos_of_cap hU hi hR hqLim' hprior,
      right_count_pos_of_cap hU hi hL hpLim' hprior⟩
  have hlen : (L ++ R).length ≤ 51 := by
    simp [hL, hR, hPQ, htot]
  have hLs : (counts n L).sum = P := (counts_sum (fun i hi => hmem i (List.mem_append_left _ hi))).trans hL
  have hRs : (counts n R).sum = Q := (counts_sum (fun i hi => hmem i (List.mem_append_right _ hi))).trans hR
  have ht := enumerate_complete (counts_length n L) (counts_length n R) hLs hRs
    (counts_entry_pos (fun i hi => (hpos i hi).1))
    (counts_entry_pos (fun i hi => (hpos i hi).2))
    (fun i j hij hj => by
      rw [counts_getD L (lt_trans hij hj), counts_getD L hj]
      exact (hord i j hij hj).1)
    (fun i j hij hj => by
      rw [counts_getD L (lt_trans hij hj), counts_getD L hj,
        counts_getD R (lt_trans hij hj), counts_getD R hj]
      exact (hord i j hij hj).2.1)
    (hkeep L R hU hpos hlen hord hmem)
    (hposs L R hU hpos hlen hord hmem)
  rw [hfalse] at ht
  cases ht

theorem finish {n P Q : ℕ} {poss : List ℕ → List ℕ → Bool}
    (hn : 4 ≤ n) (h8 : n ≤ 8) (hp : Prior n)
    (hP : P = (lim n - 1)/2) (hQ : Q = lim n - 1 - P)
    (hposs : ∀ L R : List ℕ, Univ (Finset.range n) (L++R) →
      (∀ i < n, 0 < L.count i ∧ 0 < R.count i) → (L++R).length ≤ 51 →
      Ordered n L R → (∀ i ∈ L++R, i < n) → poss (counts n L) (counts n R) = true)
    (hfalse : enumerate n P Q (keep n) poss = false) :
    ∀ w : List ℕ, w.length = lim n - 1 → ¬ Univ (Finset.range n) w := by
  apply finish_of_keep hn h8 hp hP hQ hposs _ hfalse
  intro L R hu hpos hl _ _
  apply keep_sound hn hp hu (counts_length _ _) (counts_length _ _)
  · intro i hi
    refine ⟨?_, ?_, (hpos i hi).2⟩
    · simpa only [← List.getD_eq_getElem?_getD] using counts_getD L hi
    · simpa only [← List.getD_eq_getElem?_getD] using counts_getD R hi
  · simp only [List.length_append] at hl
    omega

end A337
end

/-! ## A337SmallLower -/

section
namespace A337

private theorem finite_check {n m : ℕ} (hn : 0 < n) (T : List (List ℕ))
    (hT : ∀ p ∈ T, p.Nodup ∧ p.toFinset = Finset.range n)
    (hc : ∀ f : Fin m → Fin n, ¬ ∀ p ∈ T, p.Sublist ((List.ofFn f).map Fin.val)) :
    ∀ w : List ℕ, w.length = m → ¬ Univ (Finset.range n) w := by
  intro w hw hu
  let r : ℕ → Fin n := fun a => ⟨a % n, Nat.mod_lt _ hn⟩
  let f : Fin m → Fin n := fun i => r (w.get ⟨i.val, by simpa only [hw] using i.isLt⟩)
  apply hc f
  intro p hp
  have hs := (hu p (hT p hp).1 (hT p hp).2).map (fun a => (r a).val)
  have hleft : p.map (fun a => (r a).val) = p := by
    conv_rhs => rw [← List.map_id p]
    apply List.map_congr_left
    intro a ha
    exact Nat.mod_eq_of_lt (Finset.mem_range.mp ((hT p hp).2 ▸ List.mem_toFinset.mpr ha))
  have hf : List.ofFn f = w.map r := by
    cases hw
    change List.ofFn (r ∘ w.get) = w.map r
    rw [← List.map_ofFn, List.ofFn_get]
  rw [hf, List.map_map]
  rwa [hleft] at hs

private theorem check2 :
    ∀ f : Fin 2 → Fin 2,
      ¬ ∀ p ∈ ([[0,1], [1,0]] : List (List ℕ)), p.Sublist ((List.ofFn f).map Fin.val) := by
  decide +kernel

private theorem check3 :
    ∀ f : Fin 6 → Fin 3,
      ¬ ∀ p ∈ ([[0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]] : List (List ℕ)),
        p.Sublist ((List.ofFn f).map Fin.val) := by
  decide +kernel

theorem small_lower (n : ℕ) (hn : n ≤ 3) (w : List ℕ)
    (hw : Univ (Finset.range n) w) : lim n ≤ w.length := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact Nat.zero_le _
  · exact (hw [0] (by decide) (by decide)).length_le
  · exact exact_to_lower (L := 3) (by decide)
      (finite_check (n := 2) (m := 2) (by decide) [[0,1], [1,0]] (by decide) check2) w hw
  · exact exact_to_lower (L := 7) (by decide)
      (finite_check (n := 3) (m := 6) (by decide)
        [[0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]] (by decide) check3) w hw

end A337
end

/-! ## A337Final -/

section
namespace A337

noncomputable def shortest (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : List (Fin n), s.length = m ∧ A337Upper.cover s}

private theorem member_sublist_flatten {α : Type} (p : List α) (l : List (List α))
    (h : p ∈ l) : p.Sublist l.flatten := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    rw [List.flatten_cons]
    rcases List.mem_cons.mp h with h | h
    · subst q
      exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

theorem cover_exists (n : ℕ) : ∃ s : List (Fin n), A337Upper.cover s := by
  refine ⟨(List.finRange n).permutations'.flatten, ?_⟩
  intro p hp
  have hall : p.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hp.1, hp.2, Fintype.card_fin])
  have hperm : p.Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup hp.1 (List.nodup_finRange n)).mpr (fun v => ?_)
    exact ⟨fun _ => List.mem_finRange v, fun _ =>
      List.mem_toFinset.mp (by rw [hall]; exact Finset.mem_univ v)⟩
  exact member_sublist_flatten _ _ (List.mem_permutations'.mpr hperm)

theorem final
    (hstep : ∀ n : ℕ, 4 ≤ n → n ≤ 8 → Prior n →
      ∀ w : List ℕ, w.length = lim n - 1 → ¬ Univ (Finset.range n) w) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 7 → A337Upper.formula n = shortest n) ∧
      A337Upper.formula 8 ≠ shortest 8 := by
  have lower : ∀ n : ℕ, n ≤ 8 → ∀ w : List (Fin n), A337Upper.cover w → lim n ≤ w.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn3 : n ≤ 3
      · exact to_fin_lower (small_lower n hn3)
      · have hp : Prior n := by
          intro A w hA hw
          exact transport_lower (ih A.card hA (by omega)) A w rfl hw
        have hpos : 1 ≤ lim n := by
          interval_cases n <;> decide
        exact exact_to_fin_lower hpos (hstep n (by omega) hn hp)
  have lb (n : ℕ) (hn : n ≤ 8) : lim n ≤ shortest n := by
    unfold shortest
    apply le_csInf
    · obtain ⟨s,hs⟩ := cover_exists n
      exact ⟨s.length, s, rfl, hs⟩
    · rintro m ⟨s,rfl,hs⟩
      exact lower n hn s hs
  constructor
  · intro n hn hn7
    have h : lim n = A337Upper.formula n := by
      interval_cases n <;> decide
    apply le_antisymm _ (A337Upper.upper n hn hn7)
    rw [← h]
    exact lb n (by omega)
  · have he := lb 8 (by decide)
    change 52 ≤ shortest 8 at he
    change 51 ≠ shortest 8
    omega

end A337
end

/-! ## A337ReadLeft -/

section
namespace A337
open scoped BigOperators

private theorem lreserve (v D : List ℕ) (i : ℕ) :
    (feasReserve v D)[i]?.getD 0 = v[i]?.getD 0 - if i ∈ D then 1 else 0 := by
  unfold feasReserve
  rw [List.getElem?_mapIdx]
  cases v[i]? <;> simp

private theorem readLeft_sound {n : ℕ} {L R p q : List ℕ}
    (hn : 4 ≤ n) (hp : Prior n) (hu : Univ (Finset.range n) (L++R))
    (hpos : ∀ i < n, i ∈ L)
    (hL : ∀ i < n, L.count i = p[i]?.getD 0)
    (hR : ∀ i < n, R.count i = q[i]?.getD 0)
    (hql : q.length = n)
    (hsP : (∑ i ∈ Finset.range n, p[i]?.getD 0) ≤ 60)
    (hsQ : (∑ i ∈ Finset.range n, q[i]?.getD 0) ≤ 60)
    (hord : Ordered n L R)
    (k : ℕ) (todo : List ℕ) (m : ℕ) (g : List ℕ)
    (hk : todo.length = k) (ht : ∀ i ∈ todo, i < n)
    (hm : UnionMask n m R) (hgl : g.length = n) (hg : DemandMask n g R) :
    ∀ d, readLeft n p q k todo m g d = 0 := by
  have hRle : ∀ i < n, R.count i ≤ q[i]?.getD 0 := fun i hi => (hR i hi).le
  induction k generalizing todo m g with
  | zero =>
    intro d
    rw [readLeft]
    exact readExtend_sound hn hp hql hsQ hRle (union_mix hm hg) 12 d
  | succ k ih =>
    have hne : todo.toFinset.Nonempty := by
      cases todo with
      | nil => simp at hk
      | cons x xs => exact ⟨x, by simp⟩
    obtain ⟨x, hx, hmx⟩ :=
      Finset.exists_max_image todo.toFinset (fun j => L.reverse.idxOf j) hne
    have hxt := List.mem_toFinset.mp hx
    have hxn := ht x hxt
    have hallow : allow p q todo x = true := by
      by_cases hxp : 0 < x
      · by_cases hb : x-1 ∈ todo
        · have hpp := hL (x-1) (ht _ hb)
          have hqq := hR (x-1) (ht _ hb)
          have hneq : ¬(p[x-1]?.getD 0 = p[x]?.getD 0 ∧
              q[x-1]?.getD 0 = q[x]?.getD 0) := by
            rintro ⟨he, hf⟩
            have hl := hord (x-1) x (by omega) hxn
            have hr := hl.2.2 (hpp.trans (he.trans (hL x hxn).symm))
              (hqq.trans (hf.trans (hR x hxn).symm))
            have hidx := Nat.le_antisymm hr (hmx (x-1) (List.mem_toFinset.mpr hb))
            have hid := (List.idxOf_inj (List.mem_reverse.mpr (hpos x hxn))).mp hidx
            omega
          simp [allow,hxp,hb]
          exact not_and_or.mp hneq
        · simp [allow,hb]
      · simp [allow,hxp]
    have hc : (∑ i ∈ Finset.range n, (feasReserve p todo)[i]?.getD 0) ≤ 60 := by
      apply le_trans _ hsP
      apply Finset.sum_le_sum
      intro i _
      rw [lreserve]
      exact Nat.sub_le _ _
    have hbud : ∀ i < n, (L.take (L.length - 1 - L.reverse.idxOf x)).count i ≤
        (feasReserve p todo)[i]?.getD 0 := by
      intro i hi
      rw [lreserve, ← hL i hi]
      by_cases hit : i ∈ todo
      · rw [if_pos hit]
        have hcap := cap_left (hpos x hxn) (hpos i hi) (hmx i (List.mem_toFinset.mpr hit))
        omega
      · simp only [if_neg hit,Nat.sub_zero]
        exact (List.take_sublist _ _).count_le _
    obtain ⟨hv, hdm⟩ := bad_last_step hn hp hu hxn hc hbud
    intro d
    rw [readLeft]
    split
    · rw [blocked_false hn hp hsQ hRle (union_mix hm hg)]
      simp
    apply readAll_zero_of_mem hxt
    intro t
    simp only [hallow, if_true]
    exact ih (todo.erase x) _ _ (by rw [List.length_erase_of_mem hxt, hk]; omega)
      (fun i hi => ht i (List.mem_of_mem_erase hi)) (union_or hm hv)
      (by simp [hgl]) (update_demand hg hgl hxn hv.1 hdm) t

theorem residual_sound {n : ℕ} (hn : 4 ≤ n) (hp : Prior n) (L R : List ℕ)
    (hu : Univ (Finset.range n) (L++R))
    (hpos : ∀ i < n, 0 < L.count i ∧ 0 < R.count i) (hlen : (L++R).length ≤ 51)
    (hord : Ordered n L R) (_hall : ∀ i ∈ L++R, i < n) :
    residual n (counts n L) (counts n R) = true := by
  have hc (W : List ℕ) (i : ℕ) (hi : i < n) : W.count i = (counts n W)[i]?.getD 0 := by
    rw [← List.getD_eq_getElem?_getD, counts_getD W hi]
  have hs (W : List ℕ) (h : W.length ≤ 51) :
      (∑ i ∈ Finset.range n, (counts n W)[i]?.getD 0) ≤ 60 := by
    apply le_trans _ (le_trans h (show 51 ≤ 60 by decide))
    apply le_trans _ (capSum_le_length_sort (Finset.range n) W)
    apply Finset.sum_le_sum
    intro i hi
    exact (hc W i (Finset.mem_range.mp hi)).symm.le
  rw [List.length_append] at hlen
  have hsl := hs L (by omega)
  apply residual_spec.mpr
  refine readLeft_sound hn hp hu (fun i hi => List.count_pos_iff.mp (hpos i hi).1)
    (hc L) (hc R) (counts_length _ _) hsl (hs R (by omega)) hord n (List.range n)
    _ _ (List.length_range) (fun i hi => List.mem_range.mp hi)
    (bad_initial hn hp hu (hc L) hsl) (List.length_replicate) ?_
  intro i hi
  simp only [List.getElem?_replicate,hi,if_true,Option.getD_some]
  exact ⟨(packed_zero n).1,fun _ _ => Or.inl (by simp [lane])⟩

theorem certifyRead
    (h : ∀ n, 4 ≤ n → n ≤ 8 → enumerate n ((lim n-1)/2) (lim n-1-(lim n-1)/2) (keep n) (residual n) = false) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 7 → A337Upper.formula n = shortest n) ∧
      A337Upper.formula 8 ≠ shortest 8 := by
  apply final
  intro n hn h8 hp
  exact finish hn h8 hp rfl rfl (residual_sound hn hp) (h n hn h8)

end A337
end

/-! ## A337Calc47 -/

section
-- These certificate declarations are definitions so each kernel check completes
-- before the next block is elaborated; the result type is a proposition.
namespace A337

theorem fastCheck (n P Q d : ℕ)
    (h : readSearchFast n P Q (keepTable n) (kReadPoss n) d ≠ 0) :
    enumerate n P Q (keep n) (residual n) = false := by
  rw [readSearchFast_eq_readSearch,kReadPoss_eq] at h
  exact readSearch_sound (fun _ _ h₁ => residual_spec.mp h₁) h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def calc4 : enumerate 4 5 6 (keep 4) (residual 4) = false :=
  fastCheck 4 5 6 0x10f0c0d0009000f0f0b0000 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def calc5 : enumerate 5 9 9 (keep 5) (residual 5) = false :=
  fastCheck 5 9 9 0x11f1f051f00001e1f001f1f041d001f041d001f19001f1f19001f1f19001f1f19001f18190010 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def calc6 : enumerate 6 13 14 (keep 6) (residual 6) = false :=
  fastCheck 6 13 14 0x13f30313300003f3133002300003f3f2300003f30323f00223f003f3f263f003f003e3e31330033370000003e3e3e3f003e3e3e3f003f3e3f3f270000003f3f3f3f253f00003f3e3e3f3133002300003f3e3f2300003f3f3f3f21003f3f3f3f253f00003f3e3e3f003f3e3f00 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_8 : enumPrefix 19 (keep 7) (residual 7) 1 [1,2,2,2,2,2] 8 2 = false :=
  checkP7 1 [1,2,2,2,2,2] 8 2 0x14040404040404040 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_9 : enumPrefix 19 (keep 7) (residual 7) 1 [1,2,2,2,2,3] 7 3 = false :=
  checkP7 1 [1,2,2,2,2,3] 7 3 0x140404040404040404040404040404040 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_10 : enumPrefix 19 (keep 7) (residual 7) 1 [1,2,2,2,2,4] 6 4 = false :=
  checkP7 1 [1,2,2,2,2,4] 6 4 0x17f7f7e7f7f2300007f7f7e7f7f6300007f7f7e7f7f4300007f7f7f7f7f7f657f00007f7f7f7f7f7f657f00007f7f7e7e21007f7f7e7e61007f7f7e7e41007f7f7e7f7f6300007f7f7e7f7f6300007f7f7e7f7f6300007f7e7e7f614300007f7f7f7f7f61007f7f7f7f7f61007f7f7f7f61007f7f7f7f61007f7f7f7f7f61657f00007f7f7e7e7f007f7f7e7e7f00407f7f7e7f007f7f7e7f007f7e7e7f0040 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_11 : enumPrefix 19 (keep 7) (residual 7) 1 [1,2,2,2,2,5] 5 5 = false :=
  checkP7 1 [1,2,2,2,2,5] 5 5 0x17f7e7f6300007f7f7e7f7f4300007f7f7f7f7f7f657f00007f7e7e61007f7f7e7e41007f7f7e7f7f6300007f7f7e7f7f6300007f7f7f7f7f61007f7f7f61007f7f7f7f61007f7f7e7e7f007f7e7f007f7f7e7f00 rfl (by decide +kernel)

def b7_7 : enumPrefix 19 (keep 7) (residual 7) 2 [1,2,2,2,2] 10 2 = false :=
  by
    refine prefix_false_of_span 19 (keep 7) (residual 7) 1 [1,2,2,2,2] 10 2 ?_
    exact (allCons b7_8 (allCons b7_9 (allCons b7_10 (allCons b7_11 allNil))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_13 : enumPrefix 19 (keep 7) (residual 7) 1 [1,2,2,2,3,3] 6 3 = false :=
  checkP7 1 [1,2,2,2,3,3] 6 3 0x17f7e7e7f5143000040407f7e7e7e7f00407f7e7e7f007f7e7e7e7f007f7e7e7f004040 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_14 : enumPrefix 19 (keep 7) (residual 7) 1 [1,2,2,2,3,4] 5 4 = false :=
  checkP7 1 [1,2,2,2,3,4] 5 4 0x17f7f7e7e7f7f312300007f7f7e7e7f7f716300007f7f7e7e7f7f514300007f7f7f7f7f7f7f6300007f7f7f7f7f7f7f6300007f7f7f7f7f7f7f71657f00007f7f7f7f7f7f7f71657f00007f7f7e7e7e21007f7f7e7e7e61007f7f7e7e7e41007f7f7f7f7f61007f7f7f7f7f61007f7f7e7e7f7f316300007f7f7e7e7f7f716300007f7e7e7e7f61514300007f7f7e7e7f7f716300007f7f7e7e7f7f716300007f7f7e7e7f7f714300007f7f7e7e7f7f714300007f7f7f7f61007f7f7f7f61007f7f7f7f61007f7f7f7f7f7f61007f7f7f7f7f7f41007f7f7f7f7f61007f7f7f7f7f7f7171657f00007f7f7f7f7f61007f7f7f7f7f7f7f71657f00007f7f7f7f7f7f7f71657f00007f7f7e7e7e7f007f7e7e7e7e7f007f7f7e7e7e7f007f7f7e7e7e7f007f7e7e7e7f007f7e7e7e7f007f7f7e7e7f007f7e7e7e7f007f7e7e7e7f007f7f7e7e7f007f7f7e7e7f007f7f7e7e7f00 rfl (by decide +kernel)

def b7_12 : enumPrefix 19 (keep 7) (residual 7) 2 [1,2,2,2,3] 9 3 = false :=
  by
    refine prefix_false_of_span 19 (keep 7) (residual 7) 1 [1,2,2,2,3] 9 3 ?_
    exact (allCons b7_13 (allCons b7_14 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_15 : enumPrefix 19 (keep 7) (residual 7) 2 [1,2,2,2,4] 8 4 = false :=
  checkP7 2 [1,2,2,2,4] 8 4 0x17f7f7e7f7f7300007f7f7e7e71007f7e7e7f717f73770000007f7e7e7f517f73770000007f7f7f71757f00007f7e7e7e7f007f7e7e7e7f007e7e7f007f7e7e7e7f007f7e7e7f00 rfl (by decide +kernel)

def b7_6 : enumPrefix 19 (keep 7) (residual 7) 3 [1,2,2,2] 12 2 = false :=
  by
    refine prefix_false_of_span 19 (keep 7) (residual 7) 2 [1,2,2,2] 12 2 ?_
    exact (allCons b7_7 (allCons b7_12 (allCons b7_15 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_16 : enumPrefix 19 (keep 7) (residual 7) 3 [1,2,2,3] 11 3 = false :=
  checkP7 3 [1,2,2,3] 11 3 0x17f7e7e7e7f79797b00007f7e7e7e7f71696300007f7f7e7e7e7f7f51694300007f7f7f7f7969657f00007e7f7e7e7f007f7e7e7e7e7f007f7e7e7e7e7f007e7e7e7f007e7e7e7e7e7f007e7e7e7f007f7e7e7e7f007f7e7e7e7f007f7f7e7e7e7f007f7e7e7f797b00007f7e7e7e7f51497f537b470000007f7f7f7f7f48457f00007e7f7f7e7e7f007f7f7e7e7f007f7e7e7e7f007f7e7e7e7e7f007f7e7e7e7f007f7e7e7f007f7e7e7e7f007f7e7e7e7e7f007f7e7e7e7f00 rfl (by decide +kernel)

def b7_5 : enumPrefix 19 (keep 7) (residual 7) 4 [1,2,2] 14 2 = false :=
  by
    refine prefix_false_of_span 19 (keep 7) (residual 7) 3 [1,2,2] 14 2 ?_
    exact (allCons b7_6 (allCons b7_16 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_17 : enumPrefix 19 (keep 7) (residual 7) 4 [1,2,3] 13 3 = false :=
  checkP7 4 [1,2,3] 13 3 0x17c7c7f7e7e7e7f7d597d4b007d4300007f7f7f7d457f00007c7e7e7e7e7f007f7f7e7e7f007e7e7e7f007f7e7e7e7e7f007f7e7e7e7f00 rfl (by decide +kernel)

def b7_4 : enumPrefix 19 (keep 7) (residual 7) 5 [1,2] 16 2 = false :=
  by
    refine prefix_false_of_span 19 (keep 7) (residual 7) 4 [1,2] 16 2 ?_
    exact (allCons b7_5 (allCons b7_17 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_18 : enumPrefix 19 (keep 7) (residual 7) 5 [1,3] 15 3 = false :=
  checkP7 5 [1,3] 15 3 0x17f7f090b7f0000007f7f057f00007e7e0d7f007f00007e7f00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_2 : enumPrefix 19 (keep 7) (residual 7) 6 [1] 18 1 = false :=
  by
    refine prefix_false_of_span 19 (keep 7) (residual 7) 5 [1] 18 1 ?_
    exact (allCons (checkP7 5 [1,1] 17 1 0x1 rfl (by decide +kernel)) (allCons b7_4 (allCons b7_18 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_23 : enumPrefix 19 (keep 7) (residual 7) 2 [2,2,2,2,2] 9 2 = false :=
  checkP7 2 [2,2,2,2,2] 9 2 0x17f7f7f7f310021007f7f7f7f710061007f7f7f70510041007f7f7f7f6300007f7f7f7f6300007f7f7f7f6300007f7f7f7f6300007f7f7f7f727f00627f007f7f7f70727f00627f007f7f627f007f7f627f007f7f627f007f7f7f7f310021007f7f7f7f710061007f7f7f705100410040407f7f7f7f6300007f7f7f7f6300007f7f7f7f6300007f607f6143000040407f7f7f7f727f00627f007f7f7f70727f00627f0040407f7f627f007f7f627f007f607f62467f007f00404040404040 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_25 : enumPrefix 19 (keep 7) (residual 7) 1 [2,2,2,2,3,3] 5 3 = false :=
  checkP7 1 [2,2,2,2,3,3] 5 3 0x17f7f7f7f7f18790071007f7f7f18790071007f7f307f7f38290021007f7f707f7f78690061007f7f507f6858490041007f7f7f7f7f7f690061007f7f7f7f687f690061007f7f7f7f7300007f7f7f7f31007f7f316300007f7f7f7f71007f7f714300007f7f7051007f514300007f7f7f7f71007f7f716300007f7f7f7f71007f7f716300007f7f7f7f71007f7f714300007f7f7f7f71007f7f714300007f7f7f61007f7f7f61007f7f7f61007f7f707f78784a7f00427f007f507f587f5a4e7f007f00427f007f7f707f7f786a7f00627f007f7f707f68787f6a7a4e7f007f00427f007f70427f007f7f7f7f727f00427f007f607f70727f007f7272467f007f007f507f72467f007f007f7f70627f007f7f707f7f72467f007f007f7f707f7f72467f007f00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_26 : enumPrefix 19 (keep 7) (residual 7) 1 [2,2,2,2,3,4] 4 4 = false :=
  checkP7 1 [2,2,2,2,3,4] 4 4 0x17f7f287f790071007f7f7f7f2818790071007f707f78690061007f7f507f7f58490041007f7f7f7f7f7f690061007f7f7f7f7300007f7f7f7f7f7f7300007f7f71007f716300007f7f7f7051007f7f516300007f7f7f7f71007f7f716300007f7f7f7f71007f7f716300007f7f61007f7f7f61007f7078786a7f00627f007f7f707f7f786a7f00627f007f70627f007f7f7f70727f00627f007f70627f007f7f70627f00 rfl (by decide +kernel)

def b7_24 : enumPrefix 19 (keep 7) (residual 7) 2 [2,2,2,2,3] 8 3 = false :=
  by
    refine prefix_false_of_span 19 (keep 7) (residual 7) 1 [2,2,2,2,3] 8 3 ?_
    exact (allCons b7_25 (allCons b7_26 allNil))

def b7_22 : enumPrefix 19 (keep 7) (residual 7) 3 [2,2,2,2] 11 2 = false :=
  by
    refine prefix_false_of_span 19 (keep 7) (residual 7) 2 [2,2,2,2] 11 2 ?_
    exact (allCons b7_23 (allCons b7_24 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_27 : enumPrefix 19 (keep 7) (residual 7) 3 [2,2,2,3] 10 3 = false :=
  checkP7 3 [2,2,2,3] 10 3 0x1787f7f7f787f7c147c7f24157d4700007f7f7f797f25157d47004300007f7f787f147c7f157d4700007f7f797f157d47004300007f7f487f1879007f79794300007f7f1879007f794300007f7f7f7f79007f7f794300007f7f7f7f7f7f79007f7f7f794300007f7f7f7f7f7f79007f7f7f794300007f7f7f7f79007f7f794300007f7f7f7100787f787c0c467f00427f007f7808427f007f087f7a467f007f007f7f78427f00 rfl (by decide +kernel)

def b7_21 : enumPrefix 19 (keep 7) (residual 7) 4 [2,2,2] 13 2 = false :=
  by
    refine prefix_false_of_span 19 (keep 7) (residual 7) 3 [2,2,2] 13 2 ?_
    exact (allCons b7_22 (allCons b7_27 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b7_28 : enumPrefix 19 (keep 7) (residual 7) 4 [2,2,3] 12 3 = false :=
  checkP7 4 [2,2,3] 12 3 0x17f7f11157f07000300007f7f097f0300007c7c0a0e7f000b7f0000197f0b007f0b7f0000007c0d7f007f00007c067f007f00 rfl (by decide +kernel)

def b7_20 : enumPrefix 19 (keep 7) (residual 7) 5 [2,2] 15 2 = false :=
  by
    refine prefix_false_of_span 19 (keep 7) (residual 7) 4 [2,2] 15 2 ?_
    exact (allCons b7_21 (allCons b7_28 allNil))

def b7_19 : enumPrefix 19 (keep 7) (residual 7) 6 [2] 17 2 = false :=
  by
    refine prefix_false_of_span 19 (keep 7) (residual 7) 5 [2] 17 2 ?_
    exact (allCons b7_20 allNil)

def b7_1 : enumPrefix 19 (keep 7) (residual 7) 7 [] 19 1 = false :=
  by
    refine prefix_false_of_span 19 (keep 7) (residual 7) 6 [] 19 1 ?_
    exact (allCons b7_2 (allCons b7_19 allNil))

def calc7 : enumerate 7 19 19 (keep 7) (residual 7) = false := b7_1
end A337
end

/-! ## A337Calc8 -/

section
-- These certificate declarations are definitions so each kernel check completes
-- before the next block is elaborated; the result type is a proposition.
namespace A337

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_9 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,2,2,2] 12 2 = false :=
  checkP 1 [1,2,2,2,2,2,2] 12 2 0x18080808080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_10 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,2,2,3] 11 3 = false :=
  checkP 1 [1,2,2,2,2,2,3] 11 3 0x180808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_11 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,2,2,4] 10 4 = false :=
  checkP 1 [1,2,2,2,2,2,4] 10 4 0x1c080808080c0808080c080808080c08080808080c0808080c080808080c0808080c080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_12 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,2,2,5] 9 5 = false :=
  checkP 1 [1,2,2,2,2,2,5] 9 5 0x1c080808080c0808080c080808080c08080808080c0808080c080808080c0808080c080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_13 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,2,2,6] 8 6 = false :=
  checkP 1 [1,2,2,2,2,2,6] 8 6 0x1c080808080c0808080c080808080c08080808080c0808080c080808080c0c0808080c0c080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_14 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,2,2,7] 7 7 = false :=
  checkP 1 [1,2,2,2,2,2,7] 7 7 0x1fffffeffffc30000808080c0808080fffffefec100808080fffec100fffffeffffc30000808080c0808080ffffffffc100808080c0808080fffffeff00808080 rfl (by decide +kernel)

def b8_8 : enumPrefix 26 (keep 8) (residual 8) 2 [1,2,2,2,2,2] 14 2 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [1,2,2,2,2,2] 14 2 ?_
    exact (allCons b8_9 (allCons b8_10 (allCons b8_11 (allCons b8_12 (allCons b8_13 (allCons b8_14 allNil))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_16 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,2,3,3] 10 3 = false :=
  checkP 1 [1,2,2,2,2,3,3] 10 3 0x18080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_17 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,2,3,4] 9 4 = false :=
  checkP 1 [1,2,2,2,2,3,4] 9 4 0x1c08080808080808080808080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_18 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,2,3,5] 8 5 = false :=
  checkP 1 [1,2,2,2,2,3,5] 8 5 0x1c080808080c0808080c0808080c080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_19 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,2,3,6] 7 6 = false :=
  checkP 1 [1,2,2,2,2,3,6] 7 6 0x140fffffefeffffe1c30000fffffefeffffe1c3000080808040fffffefefeff00fffffefefeff0080804040fffffefeff00fffffefeff00808040fffffefeff00fffffefeff00fffffefeff008080 rfl (by decide +kernel)

def b8_15 : enumPrefix 26 (keep 8) (residual 8) 2 [1,2,2,2,2,3] 13 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [1,2,2,2,2,3] 13 3 ?_
    exact (allCons b8_16 (allCons b8_17 (allCons b8_18 (allCons b8_19 allNil))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_21 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,2,4,4] 8 4 = false :=
  checkP 1 [1,2,2,2,2,4,4] 8 4 0x1808080808080808080808080808080808080808080808080808080808080808080808080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_27 : enumSuffix (keep 8) (residual 8) [1,2,2,2,2,4,5,7] 7 [1] 25 = false :=
  checkQ [1,2,2,2,2,4,5,7] 7 [1] 25 0x1fffffffefeff00fffffffefeff00fffffffefeff00fffffffefeff00fffffffefeff00fffffffefeff00fffffffefeff00fffffffefeff00fffffffefeff00fffffffefeff00fffffefefeff00fffffefefeff0080fffffffeff00fffffffeff00fffffffeff00fffffffeff00fffffffeff00fffffffeff00fffffffeff00fffffffeff00fffffffeff00fffffffeff00fffffffeff00fffffefeff00fffffefeff00fffffefeff00fffffffeff00fffffefeff00fffffefeff00fffffefeff0080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_28 : enumSuffix (keep 8) (residual 8) [1,2,2,2,2,4,5,7] 7 [2] 24 = false :=
  checkQ [1,2,2,2,2,4,5,7] 7 [2] 24 0x1fffffffefe6100fffffffefee100fffffffefea100fffffffefe6100fffffffefefffffffffffff300e30000fffffffefefffffffffffff300e30000fffffffefea100fffffffefe6100fffffffefefffffffffffff300e30000fffffffefee100fffffffefefffffffff1fff300e30000fffffffefe8100fffffffefee100fffffffefefffffffffff1f300e30000fffffffefefffffffffff1f300e30000fffffffefe810080fffffffefec100fffffefefec100fffffefefe81008080fffffffe6100fffffffee100fffffffea100fffffffe6100fffffffeffffffe30000fffffffeffffffe30000fffffffea100fffffffe6100fffffffeffffffe30000fffffffeffffffe30000fffffffeffffffe30000fffffffeffffffe30000fffffffe6100fffffffeffffffe30000fffffffeffffffe30000fffffffeffffffe30000fffffffeffffffe30000fffffffeffffffe30000fffffffee100fffffffeffffffe30000fffffefeffffe1e30000fffffefeffffe1e30000fffffefeffffa1e3000080fffffffec100fffffefec100fffffefeffffe1e30000fffffefeffffa1e300008080ffffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffffe10080ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe10080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_29 : enumSuffix (keep 8) (residual 8) [1,2,2,2,2,4,5,7] 7 [3] 23 = false :=
  checkQ [1,2,2,2,2,4,5,7] 7 [3] 23 0x1fffffffeffffff630000fffffffeffffffe30000fffffffeffffffa30000fffffffeffffff630000fffffffeffffffffffffe7000000fffffffeffffffffffffe7000000fffffffeffffffa30000fffffffeffffff630000fffffffeffffffffffffe7000000fffffffeffffffe30000fffffffeffffffffffffe7000000fffffffeffffff830000fffffffeffffffe30000fffffffeffffffffffffe7000000fffffffeffffffffffffe7000000fffffffeffffff83000080fffffffeffffffc30000fffffefeffffe1c30000fffffefeffffa18300008080ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffe1e5ff0000ffffffffffffffe1e5ff000080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_26 : enumSuffix (keep 8) (residual 8) [1,2,2,2,2,4,5,7] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [1,2,2,2,2,4,5,7] 7 [] 26 ?_
    exact (allCons b8_27 (allCons b8_28 (allCons b8_29 (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [4] 22 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [5] 21 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,5,7] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_25 : enumPrefix 26 (keep 8) (residual 8) 0 [1,2,2,2,2,4,5,7] 0 7 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [1,2,2,2,2,4,5,7] 0 7 b8_26

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_22 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,2,4,5] 7 5 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [1,2,2,2,2,4,5] 7 5 ?_
    exact (allCons (checkP 0 [1,2,2,2,2,4,5,5] 2 5 0x1 rfl (by decide +kernel)) (allCons (checkP 0 [1,2,2,2,2,4,5,6] 1 6 0x1 rfl (by decide +kernel)) (allCons b8_25 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_49 : enumSuffix (keep 8) (residual 8) [1,2,2,2,2,4,6,6] 7 [1] 25 = false :=
  checkQ [1,2,2,2,2,4,6,6] 7 [1] 25 0x1fffffffefeff00fffffefeff00fffffffefeff00fffffffefeff00fffffffefeff00fffefefeff00fffffefefeff0080fffffffeff00fffffeff00fffffffeff00fffffffeff00fffffffeff00fffefeff00fffffefeff00fffffefeff00fffffefeff00fffffefeff0080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_50 : enumSuffix (keep 8) (residual 8) [1,2,2,2,2,4,6,6] 7 [2] 24 = false :=
  checkQ [1,2,2,2,2,4,6,6] 7 [2] 24 0x1fffffefee100fffffffefea100fffffffefefffffffffffff300e30000fffffffefea100fffffefee100fffffffefefffffffffffff300e30000fffffffefe8100fffffffefefffffffffff1f300e30000fffffffefe8100fffefefec100fffffefefe8100fffffee100fffffffea100fffffffeffffffe30000fffffffea100fffffeffffe30000fffffffeffffffe30000fffffffeffffffe30000fffffffeffffffe30000fffffffeffffffe30000fffffffeffffffe30000fffefeffe1e30000fffffefeffffe1e30000fffffefeffffa1e30000fffffefeffffe1e30000fffffefeffffe1e30000ffffffffffffe100ffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffe100ffffffffffffe100ffffffffffe100ffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_51 : enumSuffix (keep 8) (residual 8) [1,2,2,2,2,4,6,6] 7 [3] 23 = false :=
  checkQ [1,2,2,2,2,4,6,6] 7 [3] 23 0x1fffffeffffe30000fffffffeffffffa30000fffffffeffffffffffffe7000000fffffffeffffffa30000fffffeffffe30000fffffffeffffffffffffe7000000fffffffeffffffa30000fffffffeffffffffffffe7000000fffffffeffffffe30000fffefeffe1c30000fffffefeffffe1c30000ffffffffffffffffe5ff0000ffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffe1e5ff0000ffffffffffffffe1e5ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_48 : enumSuffix (keep 8) (residual 8) [1,2,2,2,2,4,6,6] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [1,2,2,2,2,4,6,6] 7 [] 26 ?_
    exact (allCons b8_49 (allCons b8_50 (allCons b8_51 (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [4] 22 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [5] 21 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,2,4,6,6] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_47 : enumPrefix 26 (keep 8) (residual 8) 0 [1,2,2,2,2,4,6,6] 0 6 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [1,2,2,2,2,4,6,6] 0 6 b8_48

def b8_46 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,2,4,6] 6 6 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [1,2,2,2,2,4,6] 6 6 ?_
    exact (allCons b8_47 allNil)

def b8_20 : enumPrefix 26 (keep 8) (residual 8) 2 [1,2,2,2,2,4] 12 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [1,2,2,2,2,4] 12 4 ?_
    exact (allCons b8_21 (allCons b8_22 (allCons b8_46 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_68 : enumPrefix 26 (keep 8) (residual 8) 2 [1,2,2,2,2,5] 11 5 = false :=
  checkP 2 [1,2,2,2,2,5] 11 5 0x1fffffeffff630000fffffffeffffff630000fffffffeffffffffffffe7000000fffffeffffe30000fffffffeffffffe30000fffffffeffffffffffffe7000000fffffffeffffffffffffe7000000fffffeffffe30000fffffffeffffffc30000fffffffeffffffc30000fffffffeffffffc30000ffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000ffffffffffffffffe5ff0000fffffefe6100fffffffefe6100fffffffefefffffffffffff300e30000fffffefee100fffffffefee100fffffffefefffffffffff1f300e30000fffffffefefffffffffff1f300e30000fffffefe8100fffffffefec100fffffffefec100fffffffefe8100fffffffe6100fffffeffffe30000fffffffe6100fffffffeffffffe30000fffffffeffffffe30000fffffeffffe30000fffffffee100fffffffeffffffe30000fffffffeffffffe30000fffffffeffffffe30000fffffeffffe30000fffffffec100fffffffec100fffffffeffffffe30000fffffffeffffffe30000ffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffffe100ffffffffffe100ffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100ffffffffffe100fffffefeff00fffffffefeff00fffffffefeff00fffffefeff00fffffffefeff00fffffffefeff00fffffffefeff0080fffffffeff00fffffeff00fffffffeff00fffffffeff00fffffffeff00fffffeff00fffffffeff00fffffffeff00fffffffeff00fffffffeff0080 rfl (by decide +kernel)

def b8_7 : enumPrefix 26 (keep 8) (residual 8) 3 [1,2,2,2,2] 16 2 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 2 [1,2,2,2,2] 16 2 ?_
    exact (allCons b8_8 (allCons b8_15 (allCons b8_20 (allCons b8_68 allNil))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_71 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,3,3,3] 9 3 = false :=
  checkP 1 [1,2,2,2,3,3,3] 9 3 0x1808080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_72 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,3,3,4] 8 4 = false :=
  checkP 1 [1,2,2,2,3,3,4] 8 4 0x180808080808080808080808080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_73 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,3,3,5] 7 5 = false :=
  checkP 1 [1,2,2,2,3,3,5] 7 5 0x1fffffefeffffd1c30000fffffefeffffd1c30000fffffefeffff91c300008080fffffefefeff00fffffefefeff00fffffefefeff0080fffffefeff00fffffefeff00fffffefeff00fffffefeff00fffffefefeff00fffffefefeff00fffffefefeff0080fffffefeff00fffffefeff00fffffefeff00fffffefeff0080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_74 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,3,3,6] 6 6 = false :=
  checkP 1 [1,2,2,2,3,3,6] 6 6 0x1fffefeffd1c30000fffffefeffff91c3000080fffefefeff00fffffefefeff0080fffffefeff00fffffefeff00fffefefeff00fffffefefeff0080fffffefeff00fffffefeff0080 rfl (by decide +kernel)

def b8_70 : enumPrefix 26 (keep 8) (residual 8) 2 [1,2,2,2,3,3] 12 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [1,2,2,2,3,3] 12 3 ?_
    exact (allCons b8_71 (allCons b8_72 (allCons b8_73 (allCons b8_74 allNil))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_76 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,3,4,4] 7 4 = false :=
  checkP 1 [1,2,2,2,3,4,4] 7 4 0x1fffffefefffff1e30000fffffffefeffffffd1e30000fffffefefeffffe191e30000fffefefeffa191e30000fffffffefec100fffffefefeffffe1d1e30000fffffefefeffffa191e300008080fffffefefeff00fffffffefefeff00fffffefefefeff00fffefefefeff00fffffffefeff00fffffefeff00fffffffefeff00fffefefefeff00fffefefeff00fffffffefeff00fffefefeff00fffffffefeff00fffffefefeff00fffefefefeff00fffefefeff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_77 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,3,4,5] 6 5 = false :=
  checkP 1 [1,2,2,2,3,4,5] 6 5 0x1fffffffefe6100fffffffefee100fffffffefea100fffffffefeffffff71e30000fffffffefefffffffffffff300e30000fffffffefefffffffff1fff300e30000fffffffefeffffffb1e30000fffffffefeffffff71e30000fffffffefefffffffffffff300e30000fffffffefefffffff1e30000fffffffefefffffffff1fff300e30000fffffffefeffffff91e30000fffffffefefffffff1e30000fffffefefeffffe1fffff1f300e30000fffffefefeffffe1fffff1f300e30000fffffefefeffffa191e3000080fffffefefeffffe1d1e30000fffffefefeffffe1d1e30000fffffefefeffffa191e3000080fffffffefefeff00fffffffefefeff00fffffffefefeff00fffffffefefeff00fffffffefefeff00fffffffefefeff00fffffefefefeff00fffffefefefeff00fffffefefefeff00fffffffefeff00fffffffefeff00fffffefefeff00fffffefefeff00fffffefefeff00fffffefefeff00fffffefefeff00fffffefefeff00fffffefefeff00fffffffefeff00fffffffefeff00fffffffefeff00fffffffefeff00fffffffefeff00fffffffefeff00fffffefefeff00fffffefefeff00fffffefefeff00fffffffefeff00fffffefefeff00fffffefefeff00fffffefefeff00fffffefefeff00 rfl (by decide +kernel)

def b8_75 : enumPrefix 26 (keep 8) (residual 8) 2 [1,2,2,2,3,4] 11 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [1,2,2,2,3,4] 11 4 ?_
    exact (allCons b8_76 (allCons b8_77 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_78 : enumPrefix 26 (keep 8) (residual 8) 2 [1,2,2,2,3,5] 10 5 = false :=
  checkP 2 [1,2,2,2,3,5] 10 5 0x1fffefefff1e30000fffffffefefffffffffff1f300e30000fffffefefffff1e30000fffffefeffffd1e30000fffffffefeffffffd1e30000fffefefeff00fffffffefefeff00fffffefefeff00fffefeff00fffffffefeff00fffffefeff00fffffefeff00fffffefeff00fffffffefeff00fffffefeff00 rfl (by decide +kernel)

def b8_69 : enumPrefix 26 (keep 8) (residual 8) 3 [1,2,2,2,3] 15 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 2 [1,2,2,2,3] 15 3 ?_
    exact (allCons b8_70 (allCons b8_75 (allCons b8_78 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_81 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,4,4,4] 6 4 = false :=
  checkP 1 [1,2,2,2,4,4,4] 6 4 0x1fffffffefffffff30000fffffefffff30000fffffffefeffffff91830000fffffefeffff91830000fffffefeffffd1c30000fffffefeffff91830000fffffefeffff91f30000fffffffffffffff1f5ff0000fffffffffff1f5ff0000fffffffefef100fffffefef100fffffffefefefffffff1fffff9f9fb00f30000fffffefefefffff1fff9f9fb00f30000fffffefefeffffd1ffffd9fb00f30000fffffefefeffffd1ffffd9fb00f30000fffffefefe8100fffffefffff30000fffffefefffff1f30000fffffefefffff1f30000fffffefefffff1f30000fffefefff1f30000fffffefefffff1f30000fffffefefeffffe1d1f30000fffffefefeffffe191f30000fffefefeffa191f30000fffffefeffffd1f30000fffffefeffffd1f30000fffffefeffff91f30000fffefefeffc191f30000fffffffffffff100fffffffffff100fffffffff100fffffffffff100fffffffffff100fffffffffff100fffffffff100fffffefefeff00fffffefefeff00fffffefefeff00fffefefeff00fffefeff00fffffefefeff00fffefefeff00fffffefeff00fffffefeff00fffefefeff00fffefeff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_85 : enumSuffix (keep 8) (residual 8) [1,2,2,2,4,4,5,5] 7 [1] 25 = false :=
  checkQ [1,2,2,2,4,4,5,5] 7 [1] 25 0x1fffffefeff00fffffefefeff00fffffffefefeff00fffefefeff00fffffefefeff00fffffefeff00fffffefeff00fffffefeff00fffffffefeff00fffefefeff00fffffefefeff00fffffefeff00fffffefeff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_86 : enumSuffix (keep 8) (residual 8) [1,2,2,2,4,4,5,5] 7 [2] 24 = false :=
  checkQ [1,2,2,2,4,4,5,5] 7 [2] 24 0x1fffffffefef100fffffffffefefffffffffff9fff9fb00f30000fffffffefef100fffffffefefffffffff9f9fb00f30000fffffefefefffff1fffff9fb00f30000fffffffefefeffffffb1ffe9ffb9fb00f30000fffffffefefefffffff1fff9fff9fb00f30000fffffffefefeffffffb1ffe9ffb9fb00f30000fffffefefefffff1fff9f9fb00f30000fffffffefefefffffff1fff9f9f9fb00f30000fffffffffefef100fffffefefeffffd1ffffd9fb00f30000fffffffefef100fffffefffff30000fffffffefffffff30000fffffefefffff1f30000fffffffefeffffffb1f30000fffffffefefffffff1f30000fffffffefeffffffb1f30000fffefefff1f30000fffffefefffff1f30000fffffffefffffff30000fffffefefffff1f30000fffffffefeffffffb1f30000fffffffefefffffffff1fff300f30000fffffffefeffffffb1f30000fffffefefffff1f30000fffffffefefffffffff1fff300f30000fffffffefeffffffb1f30000fffffefefeffffe1fffff1f300f30000fffffffefefffffff1f30000fffffffffef100fffefeffd1f30000fffffefeffffd1f30000fffffffef100fffffffffffffff100fffffffffff100fffffffffffff100fffffffffff100fffffffffffff100fffffffffff100fffffffffffff100fffffffffff100fffffffffff100 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_87 : enumSuffix (keep 8) (residual 8) [1,2,2,2,4,4,5,5] 7 [3] 23 = false :=
  checkQ [1,2,2,2,4,4,5,5] 7 [3] 23 0x1fffffffefffffff30000fffffffffeffffffff830000fffffffefffffff30000fffffffeffffff830000fffffefeffff11e30000fffffffefeffffff11a30000fffffffefeffffff11fffffff3f7000000fffffffefeffffff11830000fffffefeffff11fffff3f7000000fffffffefeffffff11fffffff3f7000000fffffffffefffffffff30000fffffefeffff11ffffd3f7000000fffffffefffffff30000fffffffffffffffffff1f5ff0000fffffffffff1f5ff0000fffffffffffffff1f5ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_84 : enumSuffix (keep 8) (residual 8) [1,2,2,2,4,4,5,5] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [1,2,2,2,4,4,5,5] 7 [] 26 ?_
    exact (allCons b8_85 (allCons b8_86 (allCons b8_87 (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [4] 22 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [5] 21 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,2,2,2,4,4,5,5] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_83 : enumPrefix 26 (keep 8) (residual 8) 0 [1,2,2,2,4,4,5,5] 0 5 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [1,2,2,2,4,4,5,5] 0 5 b8_84

def b8_82 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,2,4,4,5] 5 5 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [1,2,2,2,4,4,5] 5 5 ?_
    exact (allCons b8_83 allNil)

def b8_80 : enumPrefix 26 (keep 8) (residual 8) 2 [1,2,2,2,4,4] 10 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [1,2,2,2,4,4] 10 4 ?_
    exact (allCons b8_81 (allCons b8_82 allNil))

def b8_79 : enumPrefix 26 (keep 8) (residual 8) 3 [1,2,2,2,4] 14 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 2 [1,2,2,2,4] 14 4 ?_
    exact (allCons b8_80 allNil)

def b8_6 : enumPrefix 26 (keep 8) (residual 8) 4 [1,2,2,2] 18 2 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 3 [1,2,2,2] 18 2 ?_
    exact (allCons b8_7 (allCons b8_69 (allCons b8_79 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_107 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,3,3,3,3] 8 3 = false :=
  checkP 1 [1,2,2,3,3,3,3] 8 3 0x1808080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_108 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,3,3,3,4] 7 4 = false :=
  checkP 1 [1,2,2,3,3,3,4] 7 4 0x1fffffefeffffc9c30000fffffefeffff89c30000fffefefefff989c3000080fffffefeff00fffffefeff0080fffffefefeff00fffffefefeff00fffefefefeff00fffffefeff00fffffefeff00fffffefefeff00fffefefefeff00fffffefefeff00fffefefefeff00fffefefefeff00fffffefeff00fffffefeff00fffefefeff00fffefefeff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_109 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,3,3,3,5] 6 5 = false :=
  checkP 1 [1,2,2,3,3,3,5] 6 5 0x1fffffefefffff9fb0000fffffefeffffffffd9cb00c30000fffffefeffffffffd9cb00c30000fffffefeffff89c30000f8fefffffefeff00fffffefeff00fffffefeff00f8fffffefefeff00fffffefefeff00fffffefefeff00fffefefefeff00fffffefeff00fffffefeff00fffffefefeff00fffffefefeff00fffffefefeff00fffffefefeff00fffffefefeff00fffffefefeff00fffffefefeff00fffffefeff00fffffefeff00fffffefeff00fffffefeff00fffffefeff00 rfl (by decide +kernel)

def b8_106 : enumPrefix 26 (keep 8) (residual 8) 2 [1,2,2,3,3,3] 11 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [1,2,2,3,3,3] 11 3 ?_
    exact (allCons b8_107 (allCons b8_108 (allCons b8_109 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_111 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,3,3,4,4] 6 4 = false :=
  checkP 1 [1,2,2,3,3,4,4] 6 4 0x1fffffefefffffffff9fb00fb0000fffffffefeffffffe9fb0000fffffefefefffff9fffff9f9eb00e30000fffefefefff9fff9f9eb00e30000fffffefefeffffe1c9e30000fffffefefeffffa189e30000fffefefefefff9a189e30000f8fefffffffefeff00fffffefeff00fffffefefeff00fffffefefeff00f8fefffefefeff00fffffffefefeff00fffffefefefeff00fffefefefeff00fffffefefeff00fffefefeff00fffffefefeff00fffffffefefeff00fffefefefefeff00fffefefefeff00fffffffefeff00fffefefeff00fffffffefeff00fffffefefeff00fffefefefeff00fffefefeff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_112 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,2,3,3,4,5] 5 5 = false :=
  checkP 1 [1,2,2,3,3,4,5] 5 5 0x1fffffefeffffe9e30000fffffffefeffffffa9e30000fffffffefefffffffff9fff9eb00e30000fffffffefeffffff89e30000fffefefefff9fff9f9eb00e30000fffffefefefffff9fff9f9f9eb00e30000fffffffefefffffff9fb0000fffffefefeffffffffe9fb00ffffe9d9eb00e30000fffffefefefffff9f9fb0000fffffefeff00fffefffefeff00fffffffefeff00fffefffefeff00fffefefeff00fffffefefeff00fefffffefefeff00fffefffefefeff00fffefefefeff00fffefefefefeff00fffffefeff00fffffefefeff00fffffefefeff00fffffefefefeff00fffefefefeff00fffffefefefeff00fffffefeff00fffffffefeff00fffefefeff00fffffefefeff00fffffefefeff00fffffefefeff00 rfl (by decide +kernel)

def b8_110 : enumPrefix 26 (keep 8) (residual 8) 2 [1,2,2,3,3,4] 10 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [1,2,2,3,3,4] 10 4 ?_
    exact (allCons b8_111 (allCons b8_112 allNil))

def b8_105 : enumPrefix 26 (keep 8) (residual 8) 3 [1,2,2,3,3] 14 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 2 [1,2,2,3,3] 14 3 ?_
    exact (allCons b8_106 (allCons b8_110 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_113 : enumPrefix 26 (keep 8) (residual 8) 3 [1,2,2,3,4] 13 4 = false :=
  checkP 3 [1,2,2,3,4] 13 4 0x1fffffffefefefffffff9fffdf5fdf700f30000fffffefefefffff9fff5fdff15ff0000f30000fffffffffefefefffffffff9fffde595fdf700f30000fffffffefefefffffff9ffa595fdf700f30000fffffffefefefffffff9fffdd5fdf700f30000fffffffefefefffffff9fffd95fdf700f30000fffffffefefefffffff9fffd95fdf700f30000fffffefefefffff9fffff9fb00fb0000fffffffefefffffffffff9fb00fb0000fffffefefefffff9f9f30000fffefefefff9f9f30000fffffefefefffff9fff9fb00fffff9fb00fb0000fffffffefefefffffff1fffff9f9fb00fb0000fffffefefefefffff9fffff9f9fb00fffff9f9fb00f30000fffefefefefff9fff9f9fb00fff9f9fb00f30000fffffffefef100fffffefefeffffd1ffffd9fb00f30000fffffefefeffff91ffffd9fb00f30000fffffefefefffff9f9f30000fefffffefeff00fefefffffffefefeff00fffffefefeff00fffffefefeff00fffffefefeff00fefffffffefeff00fffffefeff00fffffffefefeff00fffffefefeff00fefffefefefeff00fffefefefeff00fffffffefefeff00fffffffefefeff00fffffffefefeff00fffffefefeff00fffffefefeff00fffefefeff00fffefefefeff00fffffefefeff00fffefefefeff00fffefefeff00 rfl (by decide +kernel)

def b8_104 : enumPrefix 26 (keep 8) (residual 8) 4 [1,2,2,3] 17 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 3 [1,2,2,3] 17 3 ?_
    exact (allCons b8_105 (allCons b8_113 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_114 : enumPrefix 26 (keep 8) (residual 8) 4 [1,2,2,4] 16 4 = false :=
  checkP 4 [1,2,2,4] 16 4 0x1f8fffffffeffff09fb0000f8f8f8fffffefefefffff9fdfd0dff00fb0000f8fffffffefffffffb0000fffffffefffffffb0000fffffffefffffffb0000f8fffffffff900f8fffffefeff00fefefef8fffffeff00 rfl (by decide +kernel)

def b8_5 : enumPrefix 26 (keep 8) (residual 8) 5 [1,2,2] 20 2 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 4 [1,2,2] 20 2 ?_
    exact (allCons b8_6 (allCons b8_104 (allCons b8_114 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_119 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,3,3,3,3,3] 7 3 = false :=
  checkP 1 [1,2,3,3,3,3,3] 7 3 0x180808080808080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_120 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,3,3,3,3,4] 6 4 = false :=
  checkP 1 [1,2,3,3,3,3,4] 6 4 0x1fffffffffffd84ff0000fffffffffffd84ff000080fffffefefffffdff0000fffefefefffdfffdcdc700ffffc7000000fffefefefffdfffd8cc700ffffc700000080fffffefefeffffc9fdffffcbff000000fffffefefeffff88fdffffffffdbff00dbff00ff000000fffffefefeffff88fdc3000080ffffffffffc100fffffffffffffdfdfde5ff00c5ff0000fffffffffffffdfde0e5fde0e50000c5ff0000fffffffffffd84ff0000fffffffffffdfffd8cff00ff0000fffffffffffdc5ff0000ffffffffffc100fefffefefeff00fffefefeff00fffefefeff0080fefffefefeff00fffefefefeff00fffffefefeff00fffefefefeff00fffefefefeff00fffffefeff00fffefefeff00fffefefeff00fffefefeff00fffffefefeff00fffffefefeff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_121 : enumPrefix 26 (keep 8) (residual 8) 1 [1,2,3,3,3,3,5] 5 5 = false :=
  checkP 1 [1,2,3,3,3,3,5] 5 5 0x1fffffffdfdcdff00ff0000fffffffffdfdfdfd8cff00ff0000fcfefefefdfdccc700ffc7000000fffefefefffdfffd8cc700ffffc7000000fcfffffefefeffffffffd9fdffffdbff0000fdffffffffdbff00ff000000fffffefefeffff88fdc30000ffffffffffc100fffffffffdfde5fde50000c5ff0000fffffffffffffdfdfde5ff00c5ff0000fffffffffdfdfdfd0cff00ff0000fffffffffffdc5ff0000ffffffffffc100fefefeff00fefefefeff00fcfffefefefeff00fefefefeff00fffefefefeff00fefefefeff00fffefefeff00fffffefefeff00 rfl (by decide +kernel)

def b8_118 : enumPrefix 26 (keep 8) (residual 8) 2 [1,2,3,3,3,3] 10 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [1,2,3,3,3,3] 10 3 ?_
    exact (allCons b8_119 (allCons b8_120 (allCons b8_121 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_122 : enumPrefix 26 (keep 8) (residual 8) 2 [1,2,3,3,3,4] 9 4 = false :=
  checkP 2 [1,2,3,3,3,4] 9 4 0x1fcfffffffffffdfdfde5ff0000fffffffffdfdfdfdedff00ff0000fffffffffffffda185ff0000fffffffffffffda185ff0000fcfcfcfefefefefefdfdfdfdfdfdede700e30000fefefefefdfdfdfdede700e30000fffffefefefffffdfdff0000fffefefefefffdfffde5ff00fffde5cde700e30000fffefefefefffdfffda5ff00fffda58ce700e30000fcfffffefefefffffffff9fdeb00fde30000fffffffefefeffffffe9fde30000fffffffefefefffffffffde999fdeb00fde30000fffffefefeffffffa899fdeb00fde30000fffffffefefeffffffc9fde30000fffffffefefefffffffffde999fdeb00fde30000fffffffefefeffffff88fde30000fcffffffffffffe100ffffffffffe100fffffffffdfde5ff0000ffffffffffe100fffffffffffdfdfde5ff0000fffffffffdfde5ff0000ffffffffffe100fcfcfefefefefeff00fefefefeff00fefffefefefeff00fffefefefeff00fffefefefeff00fcfcfefefefefefeff00fefefefefeff00fefefefeff00fefefefefeff00fefefefefeff00fefefefeff00fffffffefefeff00fffffefefeff00 rfl (by decide +kernel)

def b8_117 : enumPrefix 26 (keep 8) (residual 8) 3 [1,2,3,3,3] 13 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 2 [1,2,3,3,3] 13 3 ?_
    exact (allCons b8_118 (allCons b8_122 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_123 : enumPrefix 26 (keep 8) (residual 8) 3 [1,2,3,3,4] 12 4 = false :=
  checkP 3 [1,2,3,3,4] 12 4 0x1fcfffffffffffdfdf105ff0000fcfcfefefefefefdfdfdfdf5ff00fdfdf50dff00f30000fcfcfffffffefefffffffdf30000fffffffffefefffffffffdf30000fffffffffefefffffffffdf30000fcfffffffff100fffffffffff100fcfefefefefeff00fcfcfefcfefefefeff00fffffffefeff00 rfl (by decide +kernel)

def b8_116 : enumPrefix 26 (keep 8) (residual 8) 4 [1,2,3,3] 16 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 3 [1,2,3,3] 16 3 ?_
    exact (allCons b8_117 (allCons b8_123 allNil))

def b8_115 : enumPrefix 26 (keep 8) (residual 8) 5 [1,2,3] 19 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 4 [1,2,3] 19 3 ?_
    exact (allCons b8_116 allNil)

def b8_4 : enumPrefix 26 (keep 8) (residual 8) 6 [1,2] 22 2 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 5 [1,2] 22 2 ?_
    exact (allCons b8_5 (allCons b8_115 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_135 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,3,3,6] 7 [1] 25 = false :=
  checkQ [1,3,3,3,3,3,3,6] 7 [1] 25 0x1fffefeff00fffefeff00fffefeff00fffeff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_136 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,3,3,6] 7 [2] 24 = false :=
  checkQ [1,3,3,3,3,3,3,6] 7 [2] 24 0x1fffefeff00fffefeff00fffefeffffffc70000ffffc70087000000fffeffffff8f00000000fffefefeffffe0e5ff00a5ff0085ff0000fffefefeffffc5ff0085ff0000fffefefeffffffcdff00ff00ffffcdff008dff00ff0000fffefeffff8dff00ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_137 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,3,3,6] 7 [3] 23 = false :=
  checkQ [1,3,3,3,3,3,3,6] 7 [3] 23 0x1fffffffefeffffffc70000ffffc70087000000fffeffff87000000ffffffffffffe1e5ff00a5ff0085ff0000ffffffffffffc5ff0085ff0000fffefefeffffc5ffc7000085ffffc70087000000fffefeffff8dff8f0000ffff8f00000000ffffffff8100ffffffff8100ffffffffffffffd9ffdbff0000ffffdbff00ff000089ffffcbff008bff000000ffffffff89ff8bff000000ffffffff8100ffffffff8100ffffffffffffc5ff0085ff0000ffffffff85ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_138 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,3,3,6] 7 [4] 22 = false :=
  checkQ [1,3,3,3,3,3,3,6] 7 [4] 22 0x1fffffeffffff8f00000000ffffffffffffffcdff00ff00ffffcdff008dff00ff0000fffefeffff8dff8f0000ffff8f00000000ffffffffffffc9ffcbff000089ffffcbff008bff000000ffffffffff99ff9bff0000ffff9bff00ff000000ffffffffffffc5ff0085ff0000ffffffffff8dff00ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_139 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,3,3,6] 7 [5] 21 = false :=
  checkQ [1,3,3,3,3,3,3,6] 7 [5] 21 0x1ffffffffffff8dff00ff0000ffffffff89ff8bff000000ffffffff85ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_134 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,3,3,6] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [1,3,3,3,3,3,3,6] 7 [] 26 ?_
    exact (allCons b8_135 (allCons b8_136 (allCons b8_137 (allCons b8_138 (allCons b8_139 (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,3,6] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_133 : enumPrefix 26 (keep 8) (residual 8) 0 [1,3,3,3,3,3,3,6] 0 6 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [1,3,3,3,3,3,3,6] 0 6 b8_134

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_129 : enumPrefix 26 (keep 8) (residual 8) 1 [1,3,3,3,3,3,3] 6 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [1,3,3,3,3,3,3] 6 3 ?_
    exact (allCons (checkP 0 [1,3,3,3,3,3,3,3] 3 3 0x1 rfl (by decide +kernel)) (allCons (checkP 0 [1,3,3,3,3,3,3,4] 2 4 0x1 rfl (by decide +kernel)) (allCons (checkP 0 [1,3,3,3,3,3,3,5] 1 5 0x1 rfl (by decide +kernel)) (allCons b8_133 allNil))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_158 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,3,4,5] 7 [1] 25 = false :=
  checkQ [1,3,3,3,3,3,4,5] 7 [1] 25 0x1fefefefefeff00fffefefeff00fefefefefeff00fffefefeff00fefefefefeff00fefefefeff00fffefefeff00fefefefeff00fefefeff00fefefeff00fffefeff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_159 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,3,4,5] 7 [2] 24 = false :=
  checkQ [1,3,3,3,3,3,4,5] 7 [2] 24 0x1fefffefefeff00fffefefeffffffffb0ffb3009300830000fefffefefeff00fffefefeffffffffa300830000fefefefefeffffa0e1e300e300c30000fffefefeffffffe300c300ffffe300ffe3a70000ffc3ffe3a70087000000fffefefeffffffffffffa70000ffffffffa70087000000fefefefeffffffffffc7cf00000000fefefeffffffc70000ffffc700ffc78f00000000fffefeffffffc70000ffffc700ffc78f00000000fffefeffffffff87000000fffffefefec100fffefefefeffc1ffd190f190f590fdff00ff00ff0095ff0085ff0000fffffefefec100fffefefefeffc1ffe1a5ff0085ff0000fefffefefeffffa0e0e5ff00e5e5edff00ff00ffffe5e5edff00cdff00ff0000fffefefefeffffe0e5ff00c5ff00e0e5ff00e0e5ff00e5e5adff00ff00ffc5e5e5adff008dff00ff0000fffefefefeffffffe5ff00c5ff00ffffe5ff00ffe5adff00ff00ffc5ffe5adff008dff00ff0000fefffefeffffffffcdff00ff0000fefefefeffc0c0cdff00ff00ffc0cdff008dff00ff0000fffefefeffffffcdff00ff00ffffcdff008dff00ff0000fffefefeffffc5ff00ffc58dff00ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_160 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,3,4,5] 7 [3] 23 = false :=
  checkQ [1,3,3,3,3,3,4,5] 7 [3] 23 0x1ffffffffffffffffffb1ffb3009300830000ffffffff8100ffffffffffffffffffa300830000ffffffff8100fefffefefeffffffe300c300ffffe300ffe3ffe7af000000ffc3ffe3ffe7af000007000000fffefefeffffffe300c300ffffe300a300830000ffffffffffffffffa300830000fefefefeffc1c3c70000ffc3c700ffc78f00000000fffefeffffc300ffc3ffc78f00000000fffefeffffffc70000ffffc70087000000ffffffffff830000ffffffffffffc1ffd1b1f1b5f5bdff00ff00ffd5b5f5bdff009dff00ff0005ff0000ffffffffff8100ffffffffffffc1ffe1ffe5adff00ff0005ff0000ffffffffff8100fffffefefeffc1e1e5ff00c5ff00a0e1e5edff00ff00a5e5edff00adff00ff00ffc5a565adff008dff00ff0000fffefefefeffc1ffe1ffe5adffe7af0000ffe3ffe7af000000ffc5ffe5adffe7af00008d8700ffc3ffe3a70087000000ffffffffffffffffe5ff00c5ff00ffffe5ff00a5ffffa7000085ffffffffa70087000000fefffefeffc5ff00c5ff00ffc58dff00ff0000fffefefeffc5ff00c5ffc70000ffc58dffc78f0000ffffc700ffc78f00000000fffefefeffffc5ffc70000ffc58dffc78f0000ffffc700ffc78f00000000ffffffffffffc5ff0085ffff87000000ffffffffffffc1ffd1fff1b1f9fbfbff0000fff3fbfbff00ff000099ffd3fff3bbff009bff000089830000ffffffffffffc1ffe1a9ffe3abff000089830000ffffffffffffc1ffffe9ffebff0000a9ffffebff00abff000089ffc3ffe3abff008bff000000ffffffffffffc1ffe1ffe9b9ffebbbff0000ffe3ffebbbff00ff000089ffc3ffe3abff008bff000000ffffffffffc0c0d9c0dbff0000c0c0dbff00ff000089ffc0cbff008bff000000ffffffffffffffd9ffdbff0000ffffdbff00ff000089ffffcbff008bff000000ffffffffffc189ffc38bff000000ffffffffff8100ffffffffff8100ffffffffffffc1fde1a5ff0085ff0000ffffffffffffc1ffe1a5ff0085ff0000ffffffffffc0c5ff0085ff0000fffffffffffdc5ff0085ff0000ffffffffffc185ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_161 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,3,4,5] 7 [4] 22 = false :=
  checkQ [1,3,3,3,3,3,4,5] 7 [4] 22 0x1ffffffffffffffffffffffa70000ffffffffa70087000000ffffffffffffffffa300830000fefffefeffffffc70000ffffc700ffc78f00000000fffefeffffffc70000ffffc70087000000ffffffffffffff87000000ffffffffffffffffe5ff00c5ff00ffffe5ff00ffe5adff00ff00ffc5ffe5adff008dff00ff0000ffffffffffffffffe5ff00c5ff00ffffe5ff00a5ffffa7000085ffffffffa70087000000fffffefeffc1c5cdff00ff00ffc5cdff008dff00ff0000fffefefeffffc5ffc70000ffc58dffc78f0000ffffc700ffc78f00000000ffffffffffffffcdff00ff00ffffcdff008dffff8f0000ffffffff8f00000000ffffffffffffc1ffe1a9ffe3abff000089ffc3ffe3abff008bff000000ffffffffffffc9ffcbff000089ffffcbff008bff000000ffffffffffffc9ffcbff0000ffc999ffcb9bff0000ffffcbff00ffcb9bff00ff000000ffffffffffffc1ffe1a5ff0085ff0000fffffffffffdc5ff0085ff0000ffffffffffffc5ff00ffc58dff00ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_162 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,3,4,5] 7 [5] 21 = false :=
  checkQ [1,3,3,3,3,3,4,5] 7 [5] 21 0x1ffffffffffffffff87000000ffffffffff830000ffffffffffffc5ff00ffc58dff00ff0000ffffffffffffc5ff0085ffff87000000ffffffffffc189ffc38bff000000ffffffffffc185ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_157 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,3,4,5] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [1,3,3,3,3,3,4,5] 7 [] 26 ?_
    exact (allCons b8_158 (allCons b8_159 (allCons b8_160 (allCons b8_161 (allCons b8_162 (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,3,4,5] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_156 : enumPrefix 26 (keep 8) (residual 8) 0 [1,3,3,3,3,3,4,5] 0 5 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [1,3,3,3,3,3,4,5] 0 5 b8_157

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_154 : enumPrefix 26 (keep 8) (residual 8) 1 [1,3,3,3,3,3,4] 5 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [1,3,3,3,3,3,4] 5 4 ?_
    exact (allCons (checkP 0 [1,3,3,3,3,3,4,4] 1 4 0x1 rfl (by decide +kernel)) (allCons b8_156 allNil))

def b8_128 : enumPrefix 26 (keep 8) (residual 8) 2 [1,3,3,3,3,3] 9 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [1,3,3,3,3,3] 9 3 ?_
    exact (allCons b8_129 (allCons b8_154 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_181 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,4,4,4] 7 [1] 25 = false :=
  checkQ [1,3,3,3,3,4,4,4] 7 [1] 25 0x1fefefefeff00fefefefefeff00fefefefeff00fefefefefeff00fefefefeff00fefefeff00fefefefeff00fe rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_184 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,4,4,4] 6 [2,2] 22 = false :=
  checkQ [1,3,3,3,3,4,4,4] 6 [2,2] 22 0x1fffffefefd00fffefefefeffe148e958f95cfdff00ff004ced5cfdff00ff00ff00fde54ced5cfdff00ff00ff00ff0000fffefefefeffe1d1f1d5f55dff00ff00f1d5f55dff00f51dff00ff00ffe554f51dff000dff00ff0000fefefefee170743dff00ff00743dff001dff00ff00e5743dff001dff000dff00ff0000fffefefefefefffffffff1f1f5ff00e5ff00f1f5fd105d4dbfcd4040ed400050507d500090dd80d0d0fdd0000000ff00ff00f1f5fd105d4dbfcd45b7c5e7f3e544b6c4e6f6f2e40000fbed4cbeccee44b6c4e6f2e4f600faec000010507d100090dd8090d0fd90000000ff00f5fd105d4d0d8daf05a785a7f3a5e600fbadee00cd450585a7b7f3a5e600c5e7f3e5440484a6b6f2a4be00c4e6f6f2e40000fbed4c0c8cae04a684a6f2a4f600faacbe00ccee440484a6b6f2a4be00c4e6f2e4f600faec000010107d100090dd809090fd90000000fdff00ff00ff0050f1f1f5ff00d4f5fd145d4d04cd45fbed040055107d140094dd80d590fd94000000fdff00ff0054f51dff00ff00ffffe5d4f5fd145d4d04cd45fbed040055107d140094dd80d590fd94000000fdff00ff0054f51dff000dff00ff0000fefefefee0bddd6565607d6400a080e5e5e0fde40000bfdf6565fb7d6400a080e5e5e0fde4000000bfdf6565fb7d6400a080e5e5e0fde400000000edff00ff00bddd6565607d64008080e5e5e0fde40000bfdf6565fb7d64008080e5e5e0fde4000000bfdf6565fb7d64008080e5e5e0fde400000000edff00edff00ff00e0bddd6565607d6400a080e5e5e0fde40000bfdf6565fb7d6400a080e5e5e0fde4000000bfdf6565fb7d6400a080e5e5e0fde400000000edff00ff0060e4edff0064edff00ff00e4edff00edff00e4edff0064edff000dff00ff0000fefefefeffffe5ff00ffe50dff00ff0000fffefefefeffffffffe5ff00ffffe50dff00ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_185 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,4,4,4] 6 [2,3] 21 = false :=
  checkQ [1,3,3,3,3,4,4,4] 6 [2,3] 21 0x1fefffefefec100fefffefefec100fefefefeffe150f152f356f71f000000ffe352f356f71f0000ffe756f71f000f00000000fefffefefefeffffffd0ffd30050ffd3ffd700d3ffd70000ffffffd3ffd700d3ffd700c7000000fefe60e300e366ef000f00000000fefefefeffffffffffffe70000ffffffffe700ffffe70f00000000fefefefeffffffffc7000000fffefefeffffffffffffc7000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_182 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,4,4,4] 7 [2] 24 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [1,3,3,3,3,4,4,4] 6 [2] 24 ?_
    exact (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,1] 23 0x1 rfl (by decide +kernel)) (allCons b8_184 (allCons b8_185 (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,4] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,5] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,6] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,7] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,8] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,9] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,10] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,11] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,12] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,13] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,14] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,15] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,16] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,17] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 6 [2,18] 6 0x1 rfl (by decide +kernel)) allNil))))))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_201 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,4,4,4] 7 [3] 23 = false :=
  checkQ [1,3,3,3,3,4,4,4] 7 [3] 23 0x1fffffefffefefeffff50ff53ffd70000ffff53ffd700c7000000fefefeffffffe70000ffffe700ffe70f00000000fefffefefeffffffffffffc7000000ffffffffffc30000fffefefefeffff71f5ff00e5ff005071f5ff0054f51dff00ff00ffe554f51dff000dff00ff0000fefefe6064edff00ff0064edff000de700ffe7000000fffefefefeffffffffe5ff00ffffe50dff00ff0000ffffffffffffe5ff00c5ffffc7000000ffffffffff3019f30009e30000ffffffffffff09e30000ffffffffffe109ffe3cbff000000fffffffffd30f5ff00e5ff0000fffffffffdfde5ff0000ffffffffffe1c5ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_202 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,4,4,4] 7 [4] 22 = false :=
  checkQ [1,3,3,3,3,4,4,4] 7 [4] 22 0x1fffefffefeffffffffc7000000fffefefeffffe5ff00ffe50dff00ff0000ffffffffff19eb00e30000fffffffde5ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_203 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,4,4,4] 7 [5] 21 = false :=
  checkQ [1,3,3,3,3,4,4,4] 7 [5] 21 0x1ff rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_180 : enumSuffix (keep 8) (residual 8) [1,3,3,3,3,4,4,4] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [1,3,3,3,3,4,4,4] 7 [] 26 ?_
    exact (allCons b8_181 (allCons b8_182 (allCons b8_201 (allCons b8_202 (allCons b8_203 (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [1,3,3,3,3,4,4,4] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_179 : enumPrefix 26 (keep 8) (residual 8) 0 [1,3,3,3,3,4,4,4] 0 4 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [1,3,3,3,3,4,4,4] 0 4 b8_180

def b8_178 : enumPrefix 26 (keep 8) (residual 8) 1 [1,3,3,3,3,4,4] 4 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [1,3,3,3,3,4,4] 4 4 ?_
    exact (allCons b8_179 allNil)

def b8_177 : enumPrefix 26 (keep 8) (residual 8) 2 [1,3,3,3,3,4] 8 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [1,3,3,3,3,4] 8 4 ?_
    exact (allCons b8_178 allNil)

def b8_127 : enumPrefix 26 (keep 8) (residual 8) 3 [1,3,3,3,3] 12 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 2 [1,3,3,3,3] 12 3 ?_
    exact (allCons b8_128 (allCons b8_177 allNil))

def b8_126 : enumPrefix 26 (keep 8) (residual 8) 4 [1,3,3,3] 15 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 3 [1,3,3,3] 15 3 ?_
    exact (allCons b8_127 allNil)

def b8_125 : enumPrefix 26 (keep 8) (residual 8) 5 [1,3,3] 18 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 4 [1,3,3] 18 3 ?_
    exact (allCons b8_126 allNil)

def b8_124 : enumPrefix 26 (keep 8) (residual 8) 6 [1,3] 21 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 5 [1,3] 21 3 ?_
    exact (allCons b8_125 allNil)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_2 : enumPrefix 26 (keep 8) (residual 8) 7 [1] 24 1 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 6 [1] 24 1 ?_
    exact (allCons (checkP 6 [1,1] 23 1 0x1 rfl (by decide +kernel)) (allCons b8_4 (allCons b8_124 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_223 : enumPrefix 26 (keep 8) (residual 8) 2 [2,2,2,2,2,2] 13 2 = false :=
  checkP 2 [2,2,2,2,2,2] 13 2 0x1404040ffffffffe100c100ffffffffe100c100808080404040ffffffffc30000ffffc100ffffffffc30000808080404040c0808080404040ffffc2ff00ffffc2ff00808080c080808080c08080808080c0808080c080808080c080808080c08080808080c0808080c080808080c080808080c08080808080c0808080c08080808080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_225 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,2,2,3,3] 9 3 = false :=
  checkP 1 [2,2,2,2,2,3,3] 9 3 0x1808080808080808080808080808080808080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_226 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,2,2,3,4] 8 4 = false :=
  checkP 1 [2,2,2,2,2,3,4] 8 4 0x180808080808080808080808080808080808080808080808080808080808080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_227 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,2,2,3,5] 7 5 = false :=
  checkP 1 [2,2,2,2,2,3,5] 7 5 0x1ffffffffffff71006100fffffffffffff100e100ffffffffffffb100a100ffffffffffff71006100fffffffffffffffffff30000fffffffffffff300e30000fffffffffffffffffff30000fffffffffffff300e30000ffffffffffffb100a100ffffffffffff71006100fffffffffffffffffff30000fffffffffffff300e30000fffffffffffff100e100fffffffffffffffffff30000fffffffffffff300e30000ffffffffffff91008100fffffffffffff100e100fffffffffff0fffff1f30000fffffffffff1f300e30000fffffffffff0fffff1f30000fffffffffff1f300e30000ffffffffffb09100810080fffffffffff0d100c100ffffe0fffff0d100c100ffffa0ffffb0910081008080ffffff6100ffffffe100ffffffa100ffffff6100ffffffffffffe30000ffffffffffffe30000ffffffa100ffffff6100ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffff6100ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffffe100ffffffffffffe30000ffffe0ffffe1e30000ffffa0ffffe1e30000ffffa0ffffa1e3000080ffffffc100ffffe0c100ffffa0ffffe1e30000ffffa0ffffa1e300008080fffffffffffff2ff00e2ff00fffffffffffff2ff00e2ff00fffffffffffff2ff00e2ff00fffffffffffff2ff00e2ff00fffffffffffff2ff00e2ff00fffffffffffff2ff00e2ff00fffffffffff0f2ff00e2ff00fffffffffff0f2ff00e2ff00fffffffffff0f2ff00e2ff00fffffffffff0f2ff00e2ff00ffffe0fffff0f2ff00e2ff00ffffe0fffff0f2ff00e2ff0080ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffe0e2ff00ffffe0e2ff00ffffa0e2ff00ffffffe2ff00ffffe0e2ff00ffffe0e2ff00ffffa0e2ff0080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_228 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,2,2,3,6] 6 6 = false :=
  checkP 1 [2,2,2,2,2,3,6] 6 6 0x1fffffffff100e100ffffffffffffb100a100fffffffffffffffffff30000fffffffffffff300e30000ffffffffffffb100a100fffffffff100e100fffffffffffffffffff30000fffffffffffff300e30000ffffffffffff91008100fffffffffff0fffff1f30000fffffffffff1f300e30000ffffffffffb09100810080ffe0fff0d100c100ffffa0ffffb0910081008080ffffe100ffffffa100ffffffffffffe30000ffffffa100ffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffe0ffe1e30000ffffa0ffffe1e30000ffffa0ffffa1e3000080ffffffffe100ffffe1e30000ffffa0ffffa1e300008080fffffffffffff2ff00e2ff00fffffffff2ff00e2ff00fffffffffffff2ff00e2ff00fffffffffff0f2ff00e2ff00fffffffffff0f2ff00e2ff00ffe0fff0f2ff00e2ff00ffffe0fffff0f2ff00e2ff0080ffffffe2ff00ffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffe0e2ff00ffffe0e2ff00ffffa0e2ff00ffffe0e2ff00ffffa0e2ff0080 rfl (by decide +kernel)

def b8_224 : enumPrefix 26 (keep 8) (residual 8) 2 [2,2,2,2,2,3] 12 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [2,2,2,2,2,3] 12 3 ?_
    exact (allCons b8_225 (allCons b8_226 (allCons b8_227 (allCons b8_228 allNil))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_230 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,2,2,4,4] 7 4 = false :=
  checkP 1 [2,2,2,2,2,4,4] 7 4 0x1ffffffff71006100ffffffffffff71006100fffffffffffffffffff30000fffffffffffff300e30000fffffffff100e100fffffffffffff100e100fffffffffffffffffff30000fffffffffffff300e30000fffffffffff0fffff1f30000fffffffffff1f300e30000ffffffb091008100ffffffffffffd100c100fffffffffff0d100c100ffffffffffb0910081008080ffffff6100ffffffffe30000ffffff6100ffffffffffffe30000ffffffffffffe30000ffffffffe30000ffffffe100ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffffffe30000ffffffc100ffffffc100ffffffffffffe30000ffffffffffffe300008080fffffffff2ff00e2ff00fffffffffffff2ff00e2ff00fffffffffffff2ff00e2ff00fffffff0f2ff00e2ff00fffffffffffff2ff00e2ff00fffffffffff0f2ff00e2ff00fffffffff0f0f2ff00e2ff0080ffffffe2ff00ffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff0080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_231 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,2,2,4,5] 6 5 = false :=
  checkP 1 [2,2,2,2,2,4,5] 6 5 0x1ffffffffffff71006100fffffffffffff100e100ffffffffffffb100a100ffffffffffff71006100fffffffffffffffffff30000fffffffffffff300e30000fffffffffffffffffff30000fffffffffffff300e30000ffffffffffffb100a100ffffffffffff71006100fffffffffffffffffff30000fffffffffffff300e30000fffffffffffff100e100fffffffffffffffffff30000fffffffffffff300e30000ffffffffffff91008100fffffffffffff100e100fffffffffff0fffff1f30000fffffffffff1f300e30000fffffffffff0fffff1f30000fffffffffff1f300e30000ffffffffffb09100810080fffffffffff0d100c100fffffffffff0d100c100ffffffffffb0910081008080ffffff6100ffffffe100ffffffa100ffffff6100ffffffffffffe30000ffffffffffffe30000ffffffa100ffffff6100ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffff6100ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffffe100ffffffffffffe30000ffffffffffffe30000ffffffffffffe30000ffffffffffffe3000080ffffffc100ffffffc100ffffffffffffe30000ffffffffffffe300008080fffffffffffff2ff00e2ff00fffffffffffff2ff00e2ff00fffffffffffff2ff00e2ff00fffffffffffff2ff00e2ff00fffffffffffff2ff00e2ff00fffffffffffff2ff00e2ff00fffffffffff0f2ff00e2ff00fffffffffff0f2ff00e2ff00fffffffffff0f2ff00e2ff00fffffffffff0f2ff00e2ff00fffffffffff0f2ff00e2ff00fffffffffff0f2ff00e2ff0080ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff00ffffffe2ff0080 rfl (by decide +kernel)

def b8_229 : enumPrefix 26 (keep 8) (residual 8) 2 [2,2,2,2,2,4] 11 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [2,2,2,2,2,4] 11 4 ?_
    exact (allCons b8_230 (allCons b8_231 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_232 : enumPrefix 26 (keep 8) (residual 8) 2 [2,2,2,2,2,5] 10 5 = false :=
  checkP 2 [2,2,2,2,2,5] 10 5 0x1fffff100e100fffffffffffffffffff30000fffffffffffff300e30000fffffffff100e100ffffffffd100c100ffffffffffffd100c100ffffffffe30000ffffffffe30000ffffffffffffe30000ffffe100ffffffc100ffffffc100fffffffff2ff00e2ff00fffffffff2ff00e2ff00fffffffffffff2ff00e2ff00ffffe2ff00ffffe2ff00ffffffe2ff00ffffffe2ff00 rfl (by decide +kernel)

def b8_222 : enumPrefix 26 (keep 8) (residual 8) 3 [2,2,2,2,2] 15 2 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 2 [2,2,2,2,2] 15 2 ?_
    exact (allCons b8_223 (allCons b8_224 (allCons b8_229 (allCons b8_232 allNil))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_235 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,2,3,3,3] 8 3 = false :=
  checkP 1 [2,2,2,2,3,3,3] 8 3 0x1808080808080808080808080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_236 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,2,3,3,4] 7 4 = false :=
  checkP 1 [2,2,2,2,3,3,4] 7 4 0x1fffffffffffffffff900f100ffffffffffffffb889008100fffffffffffff900f100fffffffffff8f900f100ffffffffc89889008100ffffffffffffffb8a900a100ffffffffffffff9889008100ffffff90ffc8ff9889008100ffffffffffffe89889008100ffffff90ffc8a89889008100ffffff90ffc8a89889008100ffffffffffd8c900c100ffff90ffff9889008100ffff90ffc8988900810080ffffff7100fffffff100ffffff8100fffffffff100ffffffff8100fffffffff100fffffffffffffffff30000ffffff90ffffffb1f30000fffffff100fffffffffffff30000ffff90fffff1f30000ffff90ffff91f30000ffffffffa100ffffffff8100ffffff90ffffffb1f30000ffffffff8100ffffff90ffffff91f30000ffffff90ffffff91f30000ffffffff8100ffffa090ffffe191f30000ffffa090ffffa191f30000ffffa090ffffa191f30000ffffffc100ffff90ffffd1f30000ffff90ffff91f30000ffff90ffff91f3000080fffffffffffff8f8faff00f2ff00fffffffffff8faff00f2ff00fffff0fff8f8faff00f2ff00fffffff2ff00fffffff2ff00fffffffff2ff00fffffffff2ff00fffff090f2ff00fffffff2ff00ffff90f2ff00ffff90f2ff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_241 : enumSuffix (keep 8) (residual 8) [2,2,2,2,3,3,5,6] 7 [1] 25 = false :=
  checkQ [2,2,2,2,3,3,5,6] 7 [1] 25 0x1fffffff0fffff8f8faff00f2ff00fffffff0fffff8f8faff00f2ff00fffff0fffff8faff00f2ff00fffff0fffff8faff00f2ff00fffff0fffff8faff00f2ff00fffff0f2ff00fffff0f2ff00ffffff10f2ff00ffffff10f2ff00fffff010f2ff00fffff0f0f2ff00fffff010f2ff00fffff0f2ff00ffff10f2ff00ffff10f2ff00ffff90f2ff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_242 : enumSuffix (keep 8) (residual 8) [2,2,2,2,3,3,5,6] 7 [2] 24 = false :=
  checkQ [2,2,2,2,3,3,5,6] 7 [2] 24 0x1ffffffffffffff7849004100fffffffffffffff8f900f100ffffffffffffffb889008100ffffffffff5849004100fffffffffff8f900f100fffffffffff8f900f100ffffffffff9889008100ffffff10ffffff1869006100ffffff10ffffff18e900e100ffffff10ffffff18a900a100ffffff10ffffff1849004100ffffff10ffffff18fffff9f9fb0000fffffff1fffff9f9fb00f30000ffffff10ffffff18fffff9f9fb0000fffffff1fffff9f9fb00f30000ffffff10ffffff1889008100ffffffffffffff58f900f100ffffff10ffff6818fffff9f9fb0000fffffff1fffff9f9fb00f30000ffffff10ffffe818fffff9f9fb0000fffffff1fffff9f9fb00f30000ffffff10ffffa818fffff9f9fb0000fffffff1fffff9f9fb00f30000ffffff90ffffa89889008100ffffffffff58f900f100ffff10ffff18ffffd9ffffffc9c9c9ff00ff00ff000000ffffd1ffffd9ffffffc9c9c9ff00ff00ff0000f30000ffff10ffff18ffffd9ffffffc9c9c9ff00ff00ff000000ffffd1ffffd9ffffffc9c9c9ff00ff00ff0000f30000ffff90ffff988900810080ffffff4100fffffff100ffffff8100ffffff104100ffffff10e100ffffff108100ffffff10ffffff71f30000ffffff10fffffff1f30000ffffff10fffffff1f30000ffffff10ffffffb1f30000fffffffffffff30000ffff10fffff1f30000ffff10fffff1f30000ffff10fffff1f30000ffff90ffff91f30000ffffffffffff71006100fffffffffffff100e100ffffffffffffb100a100ffffffffffff7100ffffff71f30000fffffffffffffffffff30000fffffffffffff300f30000fffffffffffffffffff30000fffffffffffff300f30000ffffffffffffb100ffffffb1f30000ffffffffffff7100ffffff71f30000fffffffffffffffffff30000fffffffffffff300f30000fffffffffffff100fffffff1f30000fffffffffffffffffff30000fffffffffffff300f30000ffffffffffff9100ffffff91f30000fffffffff100fffffffffffff100fffffff1f30000ffff20fffff0fffff1f30000ffffe1fffff1f300f30000ffff20fffff0fffff1f30000ffffe1fffff1f300f30000ffffa0ffffb09100ffffa191f30000ffffa090ffffa191f30000fffffff100fffffffff0d100ffffd1f30000fffffffff0d100ffffd1f30000ffffffffb09100ffff91f30000ffff90ffff91f3000080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_240 : enumSuffix (keep 8) (residual 8) [2,2,2,2,3,3,5,6] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,2,2,3,3,5,6] 7 [] 26 ?_
    exact (allCons b8_241 (allCons b8_242 (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [3] 23 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [4] 22 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [5] 21 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,3,5,6] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_239 : enumPrefix 26 (keep 8) (residual 8) 0 [2,2,2,2,3,3,5,6] 0 6 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [2,2,2,2,3,3,5,6] 0 6 b8_240

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_237 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,2,3,3,5] 6 5 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [2,2,2,2,3,3,5] 6 5 ?_
    exact (allCons (checkP 0 [2,2,2,2,3,3,5,5] 1 5 0x1 rfl (by decide +kernel)) (allCons b8_239 allNil))

def b8_234 : enumPrefix 26 (keep 8) (residual 8) 2 [2,2,2,2,3,3] 11 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [2,2,2,2,3,3] 11 3 ?_
    exact (allCons b8_235 (allCons b8_236 (allCons b8_237 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_261 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,2,3,4,4] 6 4 = false :=
  checkP 1 [2,2,2,2,3,4,4] 6 4 0x1ffffffffb8ff99009100fffffffffffff900f100ffffffffffd8a8ff89008100ffffffffa8ff89008100ffffffffff7869006100fffffffffffffff8f900f100fffffffff8f8f900f100ffffffffffffa8d889008100ffffffffffc8a89889008100ffffffffa89889008100ffffff10ffffff1869006100ffff10ffff18fffff9fb0000fffff1fffff9fb00f30000ffffff10ffffff18e900e100ffffff10ffffe818fff9f9f9fb0000fffffff1fff9f9f9fb00f30000ffff10ffa818fff9f9fb0000fffff1fff9f9fb00f30000ffffff10ffffe818c900c100ffffff10ffffa81889008100ffffff90ffc8a8988900810080ffffff9100fffffff100ffffffff8100fffffffffffff30000ffffff6100fffffffff100fffffffffffff30000ffffffff8100fffffffffffffffff30000fffffffffffff30000ffffff106100ffff10fffff1f30000ffffff10e100ffffff10fffffff1f30000ffff10fffff1f30000ffffff108100ffffff10ffffffd1f30000ffffff90ffffff91f30000ffff90ffff91f30000ffffffff71006100ffffffffffff71006100fffffffffffffffffff30000fffffffffffff300f30000fffffffff100fffff1f30000fffffffffffff100e100fffffffffff0fffff1f30000fffffffffff1f300f30000fffffffffff0fffff1f30000fffffffffff1f300f30000ffffffb09100ffff91f30000fffffffffff0d100c100fffffffffff0d100ffffffd1f30000ffffffffffb09100ffffff91f30000ffffff90ffffff91f3000080fffffffff8f8faff00f2ff00fffff0fffff8faff00f2ff00fffffff0fff8f8f8faff00f2ff00fffff0fff8f8faff00f2ff00fffffff2ff00fffff0f2ff00fffffff0f2ff00fffff0f2ff00ffffff10f2ff00fffff0f2ff00ffffff10f2ff00ffffff10f2ff00ffff90f2ff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_265 : enumSuffix (keep 8) (residual 8) [2,2,2,2,3,4,5,5] 7 [1] 25 = false :=
  checkQ [2,2,2,2,3,4,5,5] 7 [1] 25 0x1fffffffffffff8f8faff00f2ff00fffffff0fffff8f8faff00f2ff00fffff0fff8f8faff00f2ff00fffffff0fffff8f8faff00f2ff00fffffffff2ff00fffffff0f2ff00fffff0f2ff00fffffff0f2ff00ffffff10f2ff00fffff0f2ff00ffffff10f2ff00ffffff10f2ff00fffffff0f2ff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_266 : enumSuffix (keep 8) (residual 8) [2,2,2,2,3,4,5,5] 7 [2] 24 = false :=
  checkQ [2,2,2,2,3,4,5,5] 7 [2] 24 0x1ffffffff28ffd900d100ffffffffffff28ff99009100fffffffff8fff900f100ffffffffffffb8ff89008100ffffffffffff28fffffff9f9fb0000fffffffffffff9f9fb00f30000ffffffffffff28ff89008100fffffffffff8f900f100ffffffffffffffb889008100fffffffffffff8f8f900f100ffffffffffffa89889008100ffffffff28d8fff9f9fb0000fffffffff9f9fb00f30000ffffffffffff2898fffff9f9fb0000fffffffffffff9f9fb00f30000ffffffffffffa8fff900f100ffff10ffff18e900e100ffffff10ffffff18a900a100ffffff10ffffff18fffff9f9fb0000fffffff1fffff9f9fb00f30000ffffff10ffffff1889008100ffff10ffe818fff9f9fb0000fffff1fff9f9fb00f30000ffffff10ffffa818fffff9f9fb0000fffffff1fffff9f9fb00f30000ffffffffffffff98f900f100ffffff10ffff2818ffffe9d9fb0000ffffffd1ffffe9d9fb00f30000ffffffffffffa898f900f100ffffffd100ffffffff9100ffffffd100ffffffff8100fffffffffffffffff30000fffffffffffffffff30000fffffff100ffffffff8100fffffffffffffffff30000fffffffffffffffff30000fffffffffffff30000fffffffffffffffff30000fffffffffffffffff30000ffff10e100ffffff108100ffffff10fffffff1f30000ffffff10ffffffb1f30000ffff10fffff1f30000ffffff10fffffff1f30000fffffffffffffffff30000ffffff10ffffffd1f30000fffffffffffffffff30000fffffffff100fffffffff100e100ffffffffffffb100a100fffffffffffffffffff30000fffffffffffff300f30000ffffffffffffb100ffffffb1f30000fffffffff100fffff1f30000fffffffffffffffffff30000fffffffffffff300f30000ffffffffffffb100ffffffb1f30000fffffffffff0fffff1f30000fffffffffff1f300f30000fffffffffffff100fffffff1f30000fffffffff100fffffff0d100ffffd1f30000fffffffffff0d100ffffffd1f30000fffffffff100 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_264 : enumSuffix (keep 8) (residual 8) [2,2,2,2,3,4,5,5] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,2,2,3,4,5,5] 7 [] 26 ?_
    exact (allCons b8_265 (allCons b8_266 (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [3] 23 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [4] 22 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [5] 21 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,2,3,4,5,5] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_263 : enumPrefix 26 (keep 8) (residual 8) 0 [2,2,2,2,3,4,5,5] 0 5 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [2,2,2,2,3,4,5,5] 0 5 b8_264

def b8_262 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,2,3,4,5] 5 5 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [2,2,2,2,3,4,5] 5 5 ?_
    exact (allCons b8_263 allNil)

def b8_260 : enumPrefix 26 (keep 8) (residual 8) 2 [2,2,2,2,3,4] 10 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [2,2,2,2,3,4] 10 4 ?_
    exact (allCons b8_261 (allCons b8_262 allNil))

def b8_233 : enumPrefix 26 (keep 8) (residual 8) 3 [2,2,2,2,3] 14 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 2 [2,2,2,2,3] 14 3 ?_
    exact (allCons b8_234 (allCons b8_260 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_284 : enumPrefix 26 (keep 8) (residual 8) 3 [2,2,2,2,4] 13 4 = false :=
  checkP 3 [2,2,2,2,4] 13 4 0x1ffffffffff78fffff9fb0000fffffffffff9fb00f30000fffffffffffffffffffb0000fffffffffffffb00f30000fffffffffff8f900f100fffffff8f900f100ffffffffffffff18ffffff79fb0000ffffffffffffff79fb00f30000ffffffffff18fffff9fb0000fffffffffff9fb00f30000fffffffffffffffff900f100ffffffffffffff18fffffff9fb0000fffffffffffffff9fb00f30000ffffffffffffe818fff9f9f9fb0000fffffffffff9f9f9fb00f30000ffffffffa818fff9f9fb0000fffffffff9f9fb00f30000fffffffffffff900f100ffffffffff18fff9d9fb0000fffffffff9d9fb00f30000ffffffffff18fff9d9fb0000fffffffff9d9fb00f30000ffffffffff98f900f100fffffffff30000fffffffffffffffff30000fffffffffffff30000fffffffffffff30000fffffffffffff30000fffffffffffff30000fffffffff30000fffffffffffff30000fffffffffffffffff30000fffffffffffffffff30000fffffffffffff30000fffffffff100fffffffffffffffff30000fffffffffffffffff30000fffffffffffffffff30000fffffffffffff30000fffffff100fffffffffffff30000fffffffffffff30000fffffffffffff30000fffffff100fffffffff8f8faff00f2ff00fffffffffff8faff00f2ff00fffffffff8f8faff00f2ff00fffffff8faff00f2ff00fffff2ff00fffffffff2ff00fffffff2ff00fffffff2ff00fffffff2ff00fffffff2ff00fffff2ff00 rfl (by decide +kernel)

def b8_221 : enumPrefix 26 (keep 8) (residual 8) 4 [2,2,2,2] 17 2 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 3 [2,2,2,2] 17 2 ?_
    exact (allCons b8_222 (allCons b8_233 (allCons b8_284 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_288 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,3,3,3,3] 7 3 = false :=
  checkP 1 [2,2,2,3,3,3,3] 7 3 0x1ffff88848100ffff88848100ffff888481008080808080fffff882ff00fffff882ff00fffff882ff0080 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_289 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,3,3,3,4] 6 4 = false :=
  checkP 1 [2,2,2,3,3,3,4] 6 4 0x1ffffffffc4ffff0cfd00f900f8ffc0ff08ffc4fc0c85008100fffffffffffffc0cfd00f900ffc0ff08ffc4fc0c85008100fffffffffffffc0cfd00f900ffffff08fffcfc0cffc5fde5adff008dff0000fff9f9f9ffc5a58dff00fb0000ffc0ff08ffc4fc0cffc5ffe5fdedbdeded8404ad84ada4bbdbebf37b79fa00a980a9a0f9a800fdac0000000000ff00ffcdfdedbdeded8404ad84ada4bbdbebf37b79fa00a980a9a0f9a800fdac00000000009dff00ff00008100ffffffffff0cfd00f900ffff08fffc0cfdc48dff0000fff9f9fdc58dff00fb0000ffff08fffc0cffc4ffffddff009dff00ff0000fff9f9ffc58dff00fb000080ffffff4100f8ffff088100fffffffffff900fffffffffffffffff900c100ffffff10ffc8ffb889008100fffffffff900fffffffffffff900fffffff9fb0000ffff10fff8f8f900fffff9f9fb0000ffff10ffc8988900fffff989fb0000fffffffff900ffffffffe8ffb8a9008100fffffffff900ffffffffe8ff988900fffff989fb0000ffffffffc8ff988900fffff989fb0000fffffffff900ffff20ffffe8988900fffff989fb0000ffff20ffc8a8988900fffff989fb0000ffffa0ffc8a8988900fffff989fb0000fffffff900ffffffffd8c900ffffc9fb0000ffffffff988900ffff89fb0000ffffffc8988900ffff89fb000080f8fff8fff882ff00fff8fff882ff00fffffff8fffafa8afec6e6e6aee6e6eeeea626ae02eea67fbfdfeff7fdfa007fbfdfeff7fbfc00fe0000000000008eff00ff00ff00fff8fff882ff00fffff8fffa8afec68ec6c6cecede000000ff00ff00fffff8fffa8afec6fece9efecedede82029ede8e827fbfdfeff7fdfa007fbfdfeff7fbfc00fe000000000000fec6fecedede82029ede82827fbfdfeff7fdfa007fbfdfeff7fbfc00fe00000000000000ff00ff0080fffff8faff00fffff8faff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_290 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,3,3,3,5] 5 5 = false :=
  checkP 1 [2,2,2,3,3,3,5] 5 5 0x1f8ffc0ff08ffc4fc0c85008100ffff08fffc0ce500e100ffc0ff08ffc4fc0c85008100ffffff08fffcfc0cffc5fde5fdedfdff00ff00ffcdfdedfdff00fdff00ff0000fff9f9f9ffc5fde52dff000dff00fb0000ffc0ff08ffc4fc0cffc5ffe5fdedbdff00ff00ffcdfdedbdff009dff00ff00008100ff08fc0cc444ddff00ff0000f9f9c50dff00fb0000ffff08fffc0cffc4ffc49dff00ff0000fff9f9ffc50dff00fb0000f8f8ffff088100ffff10fffff8f900c100ffffff10ffffffb889008100ffff10fffff8f900fffff9f9fb0000ffff10ffff988900fffff989fb0000ffffffff18e900e100ffffffffffff18a9008100ffffffffffff18fffff9f9fb0000fffff9fffff9f9fb00fb0000ffffffffffff188900fffff989fb0000ff20ffe818fff9f9fb0000fff9fff9f9fb00fb0000ffff20ffffa818fffff9f9fb0000fffff9fffff9f9fb00fb0000ffffffffffff98f900fffff9f9fb0000ffffffff18ffffd9fb0000ffffffffd9fb00fb0000ffffffff98f900fffff9fb0000f8f8fff8fff882ff00fffff8e2ff00fff8fff882ff00fffffff8fefafa0afec6e6e6eeeefeeeeefe0000e6e6eeeefe000000feceeeeefeeeeefe0000feff00ff00ff00ff00fff8fff882ff00fff8fa0ac6cedecede0000c6cede000000ff00ff00fffff8fefa0afec6fece9efecededefe000000fec6fecededefe00000000ff00ff00f8fffff8faff00 rfl (by decide +kernel)

def b8_287 : enumPrefix 26 (keep 8) (residual 8) 2 [2,2,2,3,3,3] 10 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [2,2,2,3,3,3] 10 3 ?_
    exact (allCons b8_288 (allCons b8_289 (allCons b8_290 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_296 : enumSuffix (keep 8) (residual 8) [2,2,2,3,3,4,4,5] 7 [1] 25 = false :=
  checkQ [2,2,2,3,3,4,4,5] 7 [1] 25 0x1f8f8fff8ffffa2fa06ff00ff00fff8fff8ffa2fa8a06ff00ff00f8fffff8fff8fffaa2fa8a06ff00ff00fff8fff8ffa2fa8a06ff00ff00f8fff8e2ff6a06ff00ff00fffffff8fafafaea86e626ee86e626ee0000ff00ff00fffff8fafa0ae626eeaefeeeaefe0000e626eeaefe000000ff00ff00fffff8f8fffaa28a06ff00ff00fffff8f8fffaa28a06ff00ff00f8f8fffffff8faff00fffffff8faff00fffff8faff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_299 : enumSuffix (keep 8) (residual 8) [2,2,2,3,3,4,4,5] 5 [2,2,2] 20 = false :=
  checkQ [2,2,2,3,3,4,4,5] 5 [2,2,2] 20 0x1fffffffff900fffffff900fffffffffff900fffffffff900fffffffffffffffffb0000fffffffffff900fffffffffffffffffffffb0000ffffff08fffff9f9fb0000fffffffffffffffffb0000f8fffffffff900fffffffffffffffffb0000ffffff08fffffff9fb0000ffff08fffff9fb0000fffffffff900fffffffff900fffffffffff900ffffffffb8ff9900fffff999fb0000fffffffffff900fffffffffffff900fffff9f9fb0000fffffffffff900ffffffffffd8a8ff8900fffffff989fb0000ffffffffa8ff8900fffff989fb0000ffff10ffff786900fffff969fb0000fffffffffff900ffffff10fffffff8f900fffffff9f9fb0000ffff10fff8f8f900fffff9f9fb0000fffffffffff900ffffff10ffffa8d88900fffffff989fb0000ffffff10ffc8a8988900fffffff989fb0000ffffffffa8fff900fffff9f9fb0000ffffffffffff186900ffffff69fb0000ffffffff18fffff9fb0000fffffffff9fb00fb0000fffffffff900ffffffffffff18e900ffffffe9fb0000ffffffffffe818fff9f9f9fb0000fffffffff9f9f9fb00fb0000ffffffa818fff9f9fb0000fffffff9f9fb00fb0000fffffffff900ffffffffffe818c900ffffffc9fb0000ffffffffffa8188900ffffff89fb0000ffffffffffa898f900fffffff9fb0000f8 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_300 : enumSuffix (keep 8) (residual 8) [2,2,2,3,3,4,4,5] 5 [2,2,3] 19 = false :=
  checkQ [2,2,2,3,3,4,4,5] 5 [2,2,3] 19 0x1fffffffffffffffffffffd00f900fffffffffffffcfcfd00f900f8ffffffff84ff24fffd00f900f8ff20ffff24fcffa5fdadfdbd8c0cbd9d8c0408b99988b7d7ef7373f5fe00b19180f3f19000f99800fd9c0000fd000000ff00ff0000fff9f9ffa58dff00fb0000fffffffffffffc0cfd00f900ffffffff84fffc0cfd00f900ffffffffffffff24fc0cfd00f900ff20ff08ff24fc0cffa5fdb59dff008dff0000fff9f9f9ffa5958dff00fb0000ffffffffff84fffffc0cfd00f900f8ffffffffffffff24fc0cfd00f900ffff20ff08fffc24fc0cff44a5fdd4b59dff008dff0000fff9f9f9f9ffc5a5958dff00fb0000ff20ff08ff24fc0cffa5fdb5fdbdff00ff00ffadfdbdff00ff00ff0000fff9f9f9ffa5958dff00fb000080ff0884ff0ce5fd6dff0000f9fff9e5fd6dff00fb0000ffffffff84ffff0cfd00f900ffffff08fcfcfc0cfdfdfdedff0000fffffff9fdfdfdedff00fb0000ffff08fcfc0cfd24fdadfdff00ff0000fff9f9fda50dff00fb0000ffffffffffff240cfd00f900ffff2008fffc240cfd44a58dff0000fff9f9f9fdc5a58dff00fb0000ffff2008fffc240cffc4a5fdfdedddff00ad9dff00ff0000fff9f9f9ffc5a58dff00fb0000f8 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_298 : enumSuffix (keep 8) (residual 8) [2,2,2,3,3,4,4,5] 6 [2,2] 22 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,2,3,3,4,4,5] 5 [2,2] 22 ?_
    exact (allCons b8_299 (allCons b8_300 (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,4] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,5] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,6] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,7] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,8] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,9] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,10] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,11] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,12] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,13] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,14] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,15] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,16] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 5 [2,2,17] 5 0x1 rfl (by decide +kernel)) allNil))))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_297 : enumSuffix (keep 8) (residual 8) [2,2,2,3,3,4,4,5] 7 [2] 24 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,2,3,3,4,4,5] 6 [2] 24 ?_
    exact (allCons b8_298 (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,3] 21 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,4] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,5] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,6] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,7] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,8] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,9] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,10] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,11] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,12] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,13] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,14] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,15] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,16] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,17] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 6 [2,18] 6 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_295 : enumSuffix (keep 8) (residual 8) [2,2,2,3,3,4,4,5] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,2,3,3,4,4,5] 7 [] 26 ?_
    exact (allCons b8_296 (allCons b8_297 (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [3] 23 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [4] 22 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [5] 21 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,2,3,3,4,4,5] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_294 : enumPrefix 26 (keep 8) (residual 8) 0 [2,2,2,3,3,4,4,5] 0 5 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [2,2,2,3,3,4,4,5] 0 5 b8_295

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_292 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,2,3,3,4,4] 5 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [2,2,2,3,3,4,4] 5 4 ?_
    exact (allCons (checkP 0 [2,2,2,3,3,4,4,4] 1 4 0x1 rfl (by decide +kernel)) (allCons b8_294 allNil))

def b8_291 : enumPrefix 26 (keep 8) (residual 8) 2 [2,2,2,3,3,4] 9 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [2,2,2,3,3,4] 9 4 ?_
    exact (allCons b8_292 allNil)

def b8_286 : enumPrefix 26 (keep 8) (residual 8) 3 [2,2,2,3,3] 13 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 2 [2,2,2,3,3] 13 3 ?_
    exact (allCons b8_287 (allCons b8_291 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_348 : enumPrefix 26 (keep 8) (residual 8) 3 [2,2,2,3,4] 12 4 = false :=
  checkP 3 [2,2,2,3,4] 12 4 0x1ffffffff14fcfd00f900f8ffffffffffff14fcfd00f900f8ffff1008fcfc140cfdfdf50dff0000fffff9f9fdfdf50dff00fb0000ff1008ff140cfdd50dff0000fff9f9fdd50dff00fb0000ffffff08ffff140cf500f100fffffff900fffffffffffffb0000fffffffff900f8fffffffffffffffffb0000fffffffffffffb0000fffffffff100fffffffffffffb0000fffffffffffffffffb0000fffffffffffffffffb0000fffffffffffffffffb0000fffffffff100f8f8fffff8f8fafaf20a06ff00ff00fff8f8ffd20a06ff00ff00f8fffffaff00fffffffaff00 rfl (by decide +kernel)

def b8_285 : enumPrefix 26 (keep 8) (residual 8) 4 [2,2,2,3] 16 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 3 [2,2,2,3] 16 3 ?_
    exact (allCons b8_286 (allCons b8_348 allNil))

def b8_220 : enumPrefix 26 (keep 8) (residual 8) 5 [2,2,2] 19 2 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 4 [2,2,2] 19 2 ?_
    exact (allCons b8_221 (allCons b8_285 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_359 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 7 [1] 25 = false :=
  checkQ [2,2,3,3,3,3,3,6] 7 [1] 25 0x1fffcff86ff00ff00fffcfcfffec6ff0086ff00ff00fffcffff8eff00ff00ff00fffc8482ff00fffc8482ff00fffc84fffec6fec6000086ff00ff00ff84ff86ff00ff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_361 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 6 [2,2] 22 = false :=
  checkQ [2,2,3,3,3,3,3,6] 6 [2,2] 22 0x1fffc84fffffde5ff00a5ff0085ff0000fffc84fffdc5ff0085ff0000fffc84ffffffcdff00ff00ffffcdff008dff00ff0000ff84ffff8dff00ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_362 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 6 [2,3] 21 = false :=
  checkQ [2,2,3,3,3,3,3,6] 6 [2,3] 21 0x1fffcfcfffee2e6ff00a6ff0086ff00ff00fffcfcfffec6ff0086ff00ff00fffcfcfffec6ffc7000086ffffc700870000ffffffcdc700ffc70000ffffcdc7008d8700ffffc70087000000fffcffff8eff8f0000ffff8f000000ffffff9d8f00ff8f0000ffff8f00000000fffc888482ffffffe9ffe300a9ffa30089ff830000fffc888482ffffc9ffc30089ff830000fffc8884ffffffdaffdeff00ffbb4aebf37bf95a0080cacac2fbc0da0000bfdfeff77bfdfe0080cacac2fbc0da000000bb4aebf37bf95a0080cacac2fbc0da0000bb4aebf37bf95a003b0aabb37bb91a008a8a82bb809a00cacac2fbc0da000000bfdfeff77bfdfe0080cacac2fbc0da0000bfdfeff77bfdfe007f8a8af7bbfd9a00cacac2fbc0da00000000ff0000ffffdeff00ff00ffffbb42ebf37bf95a0080c2c2c2fbc0da0000bfdfeff77bfdfe0080c2c2c2fbc0da000000bb42ebf37bf95a0080c2c2c2fbc0da0000bb42ebf37bf95a003b02abb37bb91a00828282bb809a00c2c2c2fbc0da000000bfdfeff77bfdfe0080c2c2c2fbc0da0000bfdfeff77bfdfe007f8282f7bbfd9a00c2c2c2fbc0da00000000ff00ff00008affffceff008eff00ffffcbff008bff0000ffffffd9ffcb00ffffcbff0000ffffd9ffcb0099ff8b00ffffffcbff008bff000000ff8884ff8aff8eff00ff8bff0000ffff99ff8b00ffff8bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_363 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 6 [2,4] 20 = false :=
  checkQ [2,2,3,3,3,3,3,6] 6 [2,4] 20 0x1fffcfcfffefeceff00ff00fffeceff008eff00ff00ff00fffcffff8eff8f0000ffff8f000000ffff8dff8f0000ffff8f00000000fffcfcfcffffcaffceff00ffcbff00008affffceff008eff00ffffcbff008bff0000ffffc9ffffcbff000089ffffffcbff008bff000000fffcfcffff9aff9eff00ff9bff0000ffff9eff00ff00ffff9bff00ff0000ffff99ffff9bff0000ffffff9bff00ff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_364 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 6 [2,5] 19 = false :=
  checkQ [2,2,3,3,3,3,3,6] 6 [2,5] 19 0x1fffcffff8eff00ff00ff00fffcfcff8aff8eff00ff8bff0000ff89ffff8bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_360 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 7 [2] 24 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 6 [2] 24 ?_
    exact (allCons b8_361 (allCons b8_362 (allCons b8_363 (allCons b8_364 (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [2,6] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [2,7] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [2,8] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [2,9] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [2,10] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [2,11] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [2,12] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [2,13] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [2,14] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [2,15] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [2,16] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [2,17] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [2,18] 6 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_379 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 6 [3,3] 20 = false :=
  checkQ [2,2,3,3,3,3,3,6] 6 [3,3] 20 0x1fffffffcfcfffdfdcdc700c3c70000fffdcdc7008d8700ffc3c70087000000fffcffff8d8700ff87000000ffffffffffffe1e9ffe300a9ffa30089ff830000ffffffffffffc9ffc30089ff830000fffcfcfcffffc9ffcdc700c30089ffffcdc7008d8700830000fffcfcffff99ff9d8f008b00ffff9d8f00ff8f0000ff8bff8f00000000ffffff848100ffffff848100ffffff84ffffd1ffd5ffffd7ff0000ffffb7d7e77373f5f60080c1c1f3f3c1c0000000b7d7e77373f5f60080c1c1f3f3c1c00000b7d7e77373f5f6003797a77733b5b6008181b3b3818000c1c1f3f3c1c000000000ffb7d7e77773f5f60080c1c1f7f3c1c00000b7d7e77773f5f6003797a77733b5b6008181b7b3818000c1c1f7f3c1c0000000ff0000ffffb7d7e77773f5f60080c1c1f7f3c1c00000b7d7e77773f5f6003797a77733b5b6008181b7b3818000c1c1f7f3c1c0000000ff00ff00000091ffffd5ffc70095ff8700830000ffff84ff91ff95ff8700830000fffff8ff8100fffff8ff8100fffff8ffffffc9ffc30089ff830000fff8ffff89ff830000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_380 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 6 [3,4] 19 = false :=
  checkQ [2,2,3,3,3,3,3,6] 6 [3,4] 19 0x1fffffcffffff9e8f00ff8f0000ffff8f000000ffff8dff8f0000ffff8f00000000ffffffffffffffdaffcb00ffc3cbff0000ffffdaffcb009aff8b00ffffc3cbff008bff0000ffffc9ffc3cbff000089ffffc3cbff008bff000000fffcfcffff9aff9e8f008b00ffff9e8f00ff8f0000ff8bff8f000000ff89ff8dff8f0000ff8bff8f00000000ffffffffffffd2ffd6ffc700c30092ffffd6ffc70096ff870083008100ffffffffffb2ffb6ff97009300ffffb6ff9700ffff97ff0000ff93ff97ff000000ff91ff95ffff97ff0000ff93ff97ff00000000ffffffffffffcaffc3008aff83008100ffffffffff9aff8b00ffff8bff0000ff89ffff8bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_381 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 6 [3,5] 18 = false :=
  checkQ [2,2,3,3,3,3,3,6] 6 [3,5] 18 0x1ffffffffffff9aff8b00ffff8bff0000ff89ffff8bff000000ffffffff92ff96ff870083008100ffffffff8aff83008100 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_378 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 7 [3] 23 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 6 [3] 23 ?_
    exact (allCons b8_379 (allCons b8_380 (allCons b8_381 (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [3,6] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [3,7] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [3,8] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [3,9] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [3,10] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [3,11] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [3,12] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [3,13] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [3,14] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [3,15] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [3,16] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 6 [3,17] 6 0x1 rfl (by decide +kernel)) allNil)))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_394 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 7 [4] 22 = false :=
  checkQ [2,2,3,3,3,3,3,6] 7 [4] 22 0x1ffffffffffff99ffff9bff0000ffffff9bff00ff000000ffffffff91ff95ffff97ff0000ff93ff97ff00000000ffffffff89ffff8bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_358 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 7 [] 26 ?_
    exact (allCons b8_359 (allCons b8_360 (allCons b8_378 (allCons b8_394 (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [5] 21 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,3,6] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_357 : enumPrefix 26 (keep 8) (residual 8) 0 [2,2,3,3,3,3,3,6] 0 6 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [2,2,3,3,3,3,3,6] 0 6 b8_358

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_353 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,3,3,3,3,3] 6 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [2,2,3,3,3,3,3] 6 3 ?_
    exact (allCons (checkP 0 [2,2,3,3,3,3,3,3] 3 3 0x1 rfl (by decide +kernel)) (allCons (checkP 0 [2,2,3,3,3,3,3,4] 2 4 0x1 rfl (by decide +kernel)) (allCons (checkP 0 [2,2,3,3,3,3,3,5] 1 5 0x1 rfl (by decide +kernel)) (allCons b8_357 allNil))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_414 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 7 [1] 25 = false :=
  checkQ [2,2,3,3,3,3,4,5] 7 [1] 25 0x1fcfffefcfefec6ff00ff00fffcfcffc286ff00ff00fcfffefcfcfefea262e6ff00c6ff00ff00fffcfcfcffc2fee2a6ff0086ff00ff00fcfffefcfefefefe0eff00ff00ff00fffcfcfefec6ff00fec60eff00ff00ff00fffcfcffffc6ff00ffc68eff00ff00ff00fcfffffc42ff00fefefcfcc2ff00ffc0fc8482ff00fcfffefcfcc2ff00ffc0fc8482ff00fcfffefcfcfefee2e226e2e226000006ff00ff00fffcfcfffcfc8c06ff00fec2e2e226e2e226000006ff00ff00ffc0fc84ffc2fee2a6ff0086ff00ff00fcfffefcfefe06ff00ff00fffcfffc8c06ff00fec0c6c0c6000006ff00ff00fffcfffc8c06ff00fefec6fec6000006ff00ff00fffcfcffc286ff00ff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_416 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 6 [2,2] 22 = false :=
  checkQ [2,2,3,3,3,3,4,5] 6 [2,2] 22 0x1c0ffffc4ffff0cfd00fdfffdfdff0000fffffcfcc100ffc0fcffc4fc0c8500ffc1ffd1fdf1b5ff0095ff0085ff0000fcfffffcfffffc0cfd00c100ffc0fcffc4fc0c8500ffc1fde1a5ff0085ff0000fcfffffcfffffc0cfd00fdfffdfdff0000fffcfcfffcfc0cffc5248dff0000fffffde5ff00c5ff00fdfde5ff00fde5adff00ff00ffc5fde5adff008dff00ff0000ffc0fcffc4fc0cffc5a48dff0000ffffffe5ff00c5ff00ffffe5ff00fde5adff00ff00ffc5fde5adff008dff00ff0000fcffffffff0cfd00fdfffdff0000fffcfffc0cfdc48dff0000fdc0c0cdff00ff00fdc0cdff008dff00ff0000fffcfffc0cffc48dff0000ffffffcdff00ff00ffffcdff008dff00ff0000fffcfcffffc5ff00ffc58dff00ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_423 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 2 [2,3,2,3,3,3] 10 = false :=
  checkQ [2,2,3,3,3,3,4,5] 2 [2,3,2,3,3,3] 10 0x1fffffffcfeff0afec2ff0bff0000ffffffffc3ff0bff000000fffc08fffcfcfec68eff00ff00fec0c0dac0deff00c0407b8a8a82bb809a00cacac2fbc0da0000407f8aeff7bbfd9a00cacac2fbc0da000000407b8a8a82bb809a00cacac2fbc0da0000403bdfeff77bfdfe008a8a82bb809a00cacac2fbc0da000000407f8aeff7bbfd9a00cacac2fbc0da0000407f8aeff7bbfd9a00cacac2fbc0da00000000ff0000c0c0deff00ff00c0c0407b828282bb809a00c2c2c2fbc0da0000407f82eff7bbfd9a00c2c2c2fbc0da000000407b828282bb809a00c2c2c2fbc0da0000403bdfeff77bfdfe00828282bb809a00c2c2c2fbc0da000000407f82eff7bbfd9a00c2c2c2fbc0da0000407f82eff7bbfd9a00c2c2c2fbc0da00000000ff00ff00000afec0ceff008eff00c0cbff00c0cbff000bff0000ffc0c9ffc0cbff000089ffc0cbff00c0cbff000bff000000fffc08fffcfcffc68eff00ff00ffffffdaffdeff00ffbb4aebf37bf95a0080cacac2fbc0da0000bfdfeff77bfdfe0080cacac2fbc0da000000bb4aebf37bf97a0080cacac2fbc0fa0000bb4aebf37bf97a007f8aeff7bbfdba00cacac2fbc0fa000000ff00ff0000ffffdeff00ff00ffffbb42ebf37bf95a0080c2c2c2fbc0da0000bfdfeff77bfdfe0080c2c2c2fbc0da000000bb42ebf37bf97a0080c2c2c2fbc0fa0000bb42ebf37bf97a007f82eff7bbfdba00c2c2c2fbc0fa000000ff00ff00ff00000affffceff008eff00ffffcbff000bff0000ffffffd9ffcb00ffffcbff0000ffffd9ffcb0099ff8b00ffffffcbff000bff000000fffcfcfcffc20affc68eff00ffc38bff0000ffffc9ffc300ffc999ff8b00ffffc38bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_427 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 1 [2,3,2,3,3,4,3] 6 = false :=
  checkQ [2,2,3,3,3,3,4,5] 1 [2,3,2,3,3,4,3] 6 0x1ffc0fc0884ffc2ffe2feeabafeeebeff00ebeb3bdb2af37bf93a00bb80aaa2fba0ba00003b8a2a227b203a00bb80aaa2fba0ba000000fbff00ff0000ffe6feeebeff00ff00ffe3ebeb3bdb22f37bf93a00bb80a2a2fba0ba00003b029b8282dbbd59edf5797dfc0099d98080f998009a0022227b203a00bb80a2a2fba0ba000000fbff00ff00ff00000affc6ffe6aeff008eff00ffc3ffe3abff008bff0000ffffffe9ffe300c9ffc300ffffe9ffe300ffe9b9ffab00ffffe3abff0000ffc9ffe9b9ffab0099ff8b00ffffc3ffe3abff008bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_429 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 0 [2,3,2,3,3,4,4,5] 0 = false :=
  checkQ [2,2,3,3,3,3,4,5] 0 [2,3,2,3,3,4,4,5] 0 0x1fffcfc08fffcfcfcffc6a68eff00ff00ffc2e2eafee2bbdb62627bf96a00a280e2e2fba0ea0000bfdf62f77bfd6a00a280e2e2fba0ea00000022db62627bf96a00a280e2e2fba0ea0000bfdfeff77bfd6a00a280e2e2fba0ea000000bfdf62f77bfd6a00a280e2e2fba0ea0000bfdfeff77bfd6a00a280e2e2fba0ea00000000ff0000e2eafeeeff00e2e2e2627fdfa2f7bbfdba00427f9b82f7bbfd9a00c2c2db40da00e2e2fb60fa000000ff00ff0000aafefeeeff00aeff00e2bbdb22627bf96a00a280a2e2fba0ea0000bfdf22f77bfd6a00a280a2e2fba0ea00000022db22227bf96a00a280a2a2fba0ea0000bfdfeff77bfd6a00a280a2a2fba0ea000000bfdf22f77bfd6a00a280a2e2fba0ea0000bfdfeff77bfd6a00a280a2a2fba0ea00000000ff00e2e2e2627fdfa2f7bbfdba00427f9b82f7bbfd9a00c2c2db40da00e2e2fb60fa000000ff00ff00bbdb22627bf96a00a27b8282c2db80ca00a2e2fba0ea0000bfdf22f77bfd6a00a27f8282f7dbfdca00a2e2fba0ea00000022db22227bf96a00a27b828282db80ca00a2a2fba0ea0000bfdfeff77bfd6a00a27b828282db80ca00a2a2fba0ea000000bfdf22f77bfd6a00a27f8282f7dbfdca00a2e2fba0ea0000bfdfeff77bfd6a00a27f8282f7dbfdca00a2a2fba0ea00000000bbdb22627bf96a00a27b8282c2db7980d980c0f9c800ca00a2e2fb20ea0000bfdf22f77bfd6a00a27fbf82f7dbfdca00a2e2fb20ea000000bbdb22627bf97a00a2bb5b02425bd95a008282c2dbb95949a9494069ed480040797d580080d980c0f9d800da00a2e2fb20fa0000bbdb22627bf97a007fdfa2f7bbfdba00bb5b02425bd95a007f9b82f7bbfd9a0082c2dbb95949a9494069ed480040797d58007d9980f5b9bd9800d980c0f9d800da00a2e2fb20fa000000ff0022db22227bf97a00a2025b02027bd95a00828282db80da00a2a2fba0fa0000bfdfeff77bfd3a00a2bf5beff77bfdfe00828282db809a00a2a2fba0ba00000022db22227bf97a00a2025b02025bd95a00828282db199909ad89e5a9adec00f5b9bdfc0059490989afe5a9adec004940e9ed480051119101a581e7a1a5e400b7b1b5f400d140f1f55000797d580080d98080f9d800da00a2a2fb20fa000022db22227bf97a007fdfa2f7bbfdba00025b02025bd95a005f9b82f79bfd9a008282db199909ad89e5a9adec00f5b9bdfc0059490989afe5a9adec004940e9ed480051119101a581e7a1a5e400b7b1b5f400d140f1f55000797d58007d9980f5b9bd9800d98080f9d800da00a2a2fb20fa000000bfdfeff77bfd3a00a27f8282f7dbfd9a00a2a2fba0ba0000bfdfeff77bfd7a007fdfa2f7bbfdba009f5fcff75bfd5a005f9f82f79bfd9a0082f7dbfdda00a2a2fb20fa00000000ff00ff00000affc6fee6aeff008eff00ffc3e3e32bff000bff0000ffffffe9ffe300c9ffc300ffffe9ffe300a9ffe3e3abff000089ffffc3e3e32bff000bff000000 rfl (by decide +kernel)

def b8_428 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 1 [2,3,2,3,3,4,4] 5 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 0 [2,3,2,3,3,4,4] 5 ?_
    exact (allCons b8_429 allNil)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_430 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 1 [2,3,2,3,3,4,5] 4 = false :=
  checkQ [2,2,3,3,3,3,4,5] 1 [2,3,2,3,3,4,5] 4 0x1fffffffffcfeffa2e2eafee2627bdba2a2bbf9ba0040e2e2fb60fa0000ff006222dba2a2bbf9ba0040e2e2fb60fa00006222dba2a2bbf9ba0040e2e2fb60fa000000ff00ff0000aafea2e2627bdba2a2bbf9ba0040e2e2fb60fa0000ff006222dba2a2bbf9ba0040e2e2fb60fa00006222dba2a2bbf9ba0040e2e2fb60fa000000ff00ff00a2627bdba2a2bbf9ba0042bbc2c2db40b9d9c0c0f9d800da00e2e2fb20fa0000ff006222dba2a2bbf9ba0042bbc2c2db40b9d9c0c0f9d800da00e2e2fb20fa00006222dba2a2bbf9ba0042bbc2c2db40b9d9c0c0f9d800da00e2e2fb20fa000000ff00a26222dba2a2bbf9ba0042029b82829bd99a00c2c2db401959edf5797dfc00998080b9bd9800d9c0c0f9d800da00e2e2fb20fa00006222dba2a2bbf9ba0042029b82829bd99a00c2c2db401919edf5797dfc00998080b9bd9800d9c0c0f9d800da00e2e2fb20fa000000ff00ff00ff00000afec3ffe3e32bff000bff0000ffffffffffc3ffe3e32bff000bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_424 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 2 [2,3,2,3,3,4] 9 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 1 [2,3,2,3,3,4] 9 ?_
    exact (allCons (checkQ [2,2,3,3,3,3,4,5] 1 [2,3,2,3,3,4,1] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 1 [2,3,2,3,3,4,2] 7 0x1 rfl (by decide +kernel)) (allCons b8_427 (allCons b8_428 (allCons b8_430 (allCons (checkQ [2,2,3,3,3,3,4,5] 1 [2,3,2,3,3,4,6] 3 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 1 [2,3,2,3,3,4,7] 2 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 1 [2,3,2,3,3,4,8] 1 0x1 rfl (by decide +kernel)) allNil))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_434 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 2 [2,3,2,3,3,5] 8 = false :=
  checkQ [2,2,3,3,3,3,4,5] 2 [2,3,2,3,3,5] 8 0x1fffffffffcffffa262aafea262a222227bbb82c2db79b9d980c0f9d800da00a2e2fb20fa0000ff00222202bb82c2dbbd596dad49e569ed4800f5797d5800b9d980c0f9d800da00a2e2fb20fa0000222202bb82c2dbbd596dad49e569ed4800f5797d5800b9d980c0f9d800da00a2e2fb20fa000000ff00a2222202028282dbbd59edf5797d58007d9980f5b9bd9800d98080f9d800da00a2a2fb20fa0000222202028282dbbd59edf5797d58007d9980f5b9bd9800d98080f9d800da00a2a2fb20fa000000ff00ff00ff00000afec300c100ffc0fc0884ffc2fee2aafee6aeff00a2e3a2eba2fbff00ff00ff00000a868300ffc1ffe1a9ffa30089ff830000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_422 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 3 [2,3,2,3,3] 13 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 2 [2,3,2,3,3] 13 ?_
    exact (allCons b8_423 (allCons b8_424 (allCons b8_434 (allCons (checkQ [2,2,3,3,3,3,4,5] 2 [2,3,2,3,3,6] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 2 [2,3,2,3,3,7] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 2 [2,3,2,3,3,8] 5 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 2 [2,3,2,3,3,9] 4 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 2 [2,3,2,3,3,10] 3 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 2 [2,3,2,3,3,11] 2 0x1 rfl (by decide +kernel)) allNil)))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_441 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 3 [2,3,2,3,4] 12 = false :=
  checkQ [2,2,3,3,3,3,4,5] 3 [2,3,2,3,4] 12 0x1fffffffffcc2fffe0afe4300ffffffffff430000fffffffcfcffff9252b272bafef3009afed3000ac6c300c100ffc0fc0884ffc2ffd2b2f2b2fafefeb2fe0000b2b232ba129aef92dafdda0022aadfa2eafdea00b2fa10fa000000b232ba129aef92dafd920022aadfa2eafda200b2fa10b20000000000fef6fefeb2fe0000ff00b2b2b232b212bfef92dbfdda0022bfdfa2ebfdea00b2fb10fa000000ff00b2b232b21292ef92dbfdda0022a2dfa2ebfdea00b2fb10fa000000b232b21292ef92dbfd920022a2dfa2ebfda200b2fb10b200000000ff00009affd6fef6beff009eff00ffd392f392fb9212bb129bef92dbfd920002abdf82ebfda20092fb10b200000000ff00dbdb92fb9212bb129bef92dbfd9a0002ab028bcfd7cbfd8a00f7ebfdaa0092fb10ba00000000ff00ff00000a868300ffc1ffd1fff1b9ffb0f3b0fb30bb7f9bef91db9190007fabdfa1eba1a000b1fbb1b0000030bb7f9bef91db9190007fabdfa1eba1a000b1fbb1b000000000ff000099ff930089ff830000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_421 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 4 [2,3,2,3] 16 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 3 [2,3,2,3] 16 ?_
    exact (allCons b8_422 (allCons b8_441 (allCons (checkQ [2,2,3,3,3,3,4,5] 3 [2,3,2,3,5] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 3 [2,3,2,3,6] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 3 [2,3,2,3,7] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 3 [2,3,2,3,8] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 3 [2,3,2,3,9] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 3 [2,3,2,3,10] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 3 [2,3,2,3,11] 5 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 3 [2,3,2,3,12] 4 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 3 [2,3,2,3,13] 3 0x1 rfl (by decide +kernel)) allNil)))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_419 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 5 [2,3,2] 19 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 4 [2,3,2] 19 ?_
    exact (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [2,3,2,2] 17 0x1 rfl (by decide +kernel)) (allCons b8_421 (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [2,3,2,4] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [2,3,2,5] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [2,3,2,6] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [2,3,2,7] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [2,3,2,8] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [2,3,2,9] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [2,3,2,10] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [2,3,2,11] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [2,3,2,12] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [2,3,2,13] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [2,3,2,14] 5 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [2,3,2,15] 4 0x1 rfl (by decide +kernel)) allNil))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_463 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 5 [2,3,3] 18 = false :=
  checkQ [2,2,3,3,3,3,4,5] 5 [2,3,3] 18 0x1fcffffff42ffffffff430000fcfffffcc2fffe06ff00ff00fffcfcfcffc2fed2b2f2b6f6beb6f6b636b61696ef9612fdde0026a6dfa622fdee00b63210fe0000000000ff00fed6b6f6beb6f6b636b61696ef9612fdde0026a60686cf86dbfdce00a6fbfdee00b63210fe00000000009eff00ff0006ff00ff00ffc0fc8482ffffffffffffb5b30095930085830000fcfffcfcfcffc2fee2fee6aeff00ff0006ff00ff00ffc0fc8482ffffffffa5a30085830000fcfffcfcfcfec2e2e6ff00c6ff00a2e2e6eee700e300a6e6eee700aee700e300fec6a666aee7000ec700c300fffffdfdc30000fffcfcfcffc2fee2fee6aee7e7ef2fdf2626fbfd2e00af80a6a6a2a0ae000000ef3fdf2626fbfd2e00bf1f1f0606fbfd0e009f8686821d1d04f5f97dfc009d9d8484808c008e00a6a6a220bdbf1deff7fb7dfe009d848480dd8c00a4a4a0ac00ae0000ff00000000ffe3e7e7ef2fdf2222fbfd2e00af80a2a2a2a0ae000000ef3fdf2222fbfd2e00bf1f1f0202fbfd0e009f8282821d1d6d0d0de5e9edec00f5f97dfc009d9d8080808c008e00a2a2a220bdbf1deff7fb7dfe009d808080dd8c00a0a0a0ac00ae0000ff0000000000ffc6fee6aee7e7a6efa6ff000000000e8700ffc3ffe3a700870000ffffffe5e300c5c300ffffe5e300fde5ada700ffe3a70000ffc5fde5ada7008d8700ffc3ffe3a70087000000ffc0fc84ffffffe6ff00c6ff00ffffe6ff00a6ffffa7000086ffffffffa700870000ffffffffffffada700ffffa70000ffffffffada7008d8700ffffffffa70087000000fcfffcfcfec2c6ff00fec60ec7ff0f0000ffc700ffc7ff0f000000fdfffdc3ffc7ff0f00000000fffcfcfec6ff00c6ffc70000fec60effc70f0000ffffc700ffc70f000000ffffffcdc700ffc70000ffffcdc7008dffc78f0000ffffc700ffc70f00000000fffcfcffffc6ffc70000ffc60effc78f0000ffffc700ffc78f000000ffffffcdc700ffc70000ffffcdc700ffcd9d8f00ffc78f0000ffffc700ffc78f00000000fffcfcffffc6ff0086ffff870000ffffffff8d8700ffff87000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_417 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 6 [2,3] 21 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 5 [2,3] 21 ?_
    exact (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,1] 20 0x1 rfl (by decide +kernel)) (allCons b8_419 (allCons b8_463 (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,4] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,5] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,6] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,7] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,8] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,9] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,10] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,11] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,12] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,13] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,14] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,15] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [2,3,16] 5 0x1 rfl (by decide +kernel)) allNil))))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_477 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 6 [2,4] 20 = false :=
  checkQ [2,2,3,3,3,3,4,5] 6 [2,4] 20 0x1fcfffcfcfcfffffee6ff00c6ff00fefee6ff00fee6feeebeff00ff00ff00ffc6fee6feeebeff00ff000eff00ff00ff00fffcfcfcffffffe6ff00c6ff00ffffe6ff00a6ffffa7000086ffffffffa700870000ffffffffa5ffffa7000085ffffffffa70087000000fcfffcfcfec2c6ceff00ff00fec6ceff00fece9ecf00c700ffffc70000fffffdffffc7000000fffcfcffffc6ffc70000ffc6ffce9e8f00ffc78f0000ffffc700ffc78f000000ffffc5ffc70000ffc58dffc78f0000ffffc700ffc78f00000000fffcfcffffffceff00ff00ffffceff008effff8f0000ffffffff8f000000ffffffff8dffff8f0000ffffffff8f00000000fffffffffcffffa262aaeafafeeb00bafeeb00fee300ffffaa6abafeeb009afecb00fec300c100fffcfcfcfcffc2ffe2feeabafeeebeff00ebeba2fbff00ff0000ffe6feeebeff00ff00ffe3ebeba2fbff00ff00ff0000ffcafeeabafeeebeff00ebebaafbff00ff00009a8e8b00ffc6ffe6aeff008eff00ffc3ffe3abff008bff0000ffc1ffe1a9ffffe3abff000089ffffc3ffe3abff008bff000000fffffffcfefffeff9afecbffdbff0000feffcbff00ffcbffdbff00ff0000ffffffffc3ff0bff000000fffcfcfcffffcaffceff00ffcbff0000ffca9affce9eff00ffcb9bff0000ffffceff00ffce9eff00ff00ffffcbff00ffcb9bff00ff0000ffffc9ffffcbff000089ffffffcbff00ffcb9bff00ff000000fffcfcfcffffcaffceff00ffcbff0000ffca9affce9eff00ffcb9bff0000ffffceff00ffce9eff00ff00ffffcbff00ffcb9bff00ff0000ffffc9ffffcbff0000ffc999ffffcb9bff0000ffffffcbff00ffcb9bff00ff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_478 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 6 [2,5] 19 = false :=
  checkQ [2,2,3,3,3,3,4,5] 6 [2,5] 19 0x1fcfffcfcffffc6ff00ffc60eff00ff00ff00fffcfcffffc6ff0086ffff870000ffff85ffff87000000fffffffcffffffff9afecb00fec300c100fffcfcfcffc2ffca9a8e8b00ffc68eff00ffc38bff0000ffc189ffffc38bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_415 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 7 [2] 24 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 6 [2] 24 ?_
    exact (allCons b8_416 (allCons b8_417 (allCons b8_477 (allCons b8_478 (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [2,6] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [2,7] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [2,8] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [2,9] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [2,10] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [2,11] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [2,12] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [2,13] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [2,14] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [2,15] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [2,16] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [2,17] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [2,18] 6 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_494 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 5 [3,3,1] 19 = false :=
  checkQ [2,2,3,3,3,3,4,5] 5 [3,3,1] 19 0x1ffffffffffc100fff8fff8ff8100fff8fff8ff8100fffffff8ffffc1a189ff030000fff8fff8ffffc1ffe1a9ffa30089ff830000fffff8ffffc189ff030000fffff8fffffbc9ffc30089ff030000ffffffffffc189ff830000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_496 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 4 [3,3,2,2] 16 = false :=
  checkQ [2,2,3,3,3,3,4,5] 4 [3,3,2,2] 16 0x1fffffffffffffff5030000ffffff84ffc19185030000ffffffff84ffc1a19185030000ffffffff84ffc1a19185030000ffffffff84ffc1ffe1b1ffe5b5ffffe7b7ff0000ffe3b7d7e77373f5f600b380a1f3f3a1a0000000b7d7e77373f5f600b380a1f3f3a1a0000033d7e77373f5f600b380a1f3f3a1a000000000f3f7f7ff0000ffe7f7f7ff00ff00000091ffc5ffe5b5ffa70095ff8700030000ffffff84ffc19185030000ffffff84ffffd1ffd5ffffd7ff0000ffffb7d7e77373f5f60080c1c1f3f3c1c0000000b7d7e77773f5f60080c1c1f7f3c1c00000ff0000ffb7d7e77773f5f60080c1c1f7f3c1c00000ff00ff0000ffffb7d7e77773f5f60080c1c1f7f3c1c00000ff00ff00ff00000091ffffd5ffc70095ff8700030000ffffffffffc191ffc595ff8700030000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_497 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 4 [3,3,2,3] 15 = false :=
  checkQ [2,2,3,3,3,3,4,5] 4 [3,3,2,3] 15 0x1ffffffffffc1ffff09ff030000ffffffffffffc1ffd1b1f1b9ffb3f3bbff000099ff93d3b3f3bbff009bff000009ff030000ffc0ffff848100ffffffffffffc1ffe1a9ffa1e3ebfb21bb019b8181db813a1a6e2a0ae66aecee00f67afc7e009a9a8080fa800000a1a1fba120000000ff00ebfb21bb019b8181db813a1a6e2a0ae66aecee00f67afc7e009a9a8080fa800000a1a1fba120000000fbff00ff00ff000009ff030000ffc0ffff848100fffffffffcffc1e1e9ffe300c9ffc300a1e1e9fde3ebff0000a9fda1e3ebff00ebfb21bb019b8181db811a5a6e0a4ae66aecee00f67afc7e009ada8080fa800000a1a1fba120000000ff00ebfb21bb019b8181db811a5a6e0a4ae66aecee00f67afc7e009ada8080fa800000a1a1fba120000000fb21bb019b8181db81fe00a1a1fba1200000fb0000ff00ff000009fdc3c3a363a3ebfbff00a3fba3fb0000ff00ff000bff000000fffcfcfcfcffc1ffe1a9ffe5adffe7af0000e3ebfb3b9b21217b21ba00bb80a1a1fba1a0000000ff00ff00e3ebfb3b9b21217b21ba00bb80a1a1fba1a0000000ef00ebfb3b9b21213b21ba00bb80a1a1bba1a0000000fb3fdf21f73bfdfe00bf1f1f01f71bfdfe009f81819b811e1eeef61afc7e009e9e80809a800000a1a1bba120bebf1eeff71afd7e009e80809a80de00a0a0baa0000000ff0000efef3fdf21f73bfdfe00bf1f1f01f71bfdfe009f81819b811e1e6e0e0ee6eaecee00f6fafc7e009e9e80809a800000a1a1bba120bebf1eeff7fbfd7e009e80809a80de00a0a0baa0000000ff000000ffe7efef3fdf21f73bfdfe00bf1f1f01f71bfdfe009f81819b811e1e6e0e0ee6eaecee00f6fafc7e009e9e80809a800000a1a1bba120bebf1eeff7fbfd7e009e80809a80de00a0a0baa0000000ff0000000000ffc9a9998d0b00ffc5ffe5ada7008d8700ffc3a3e3a3eba3fba3ff0000efefa3ff000000ffe7efefa3ff000000000b87000000ffc0ffff84ffffffe9ffe300c9ffc300ffffe9ffe300a9ffffada700a30089ffffffffada7008d8700830000fffffffcfdc1c9ffc30009fdc3c30bff000000fffcfcfcffc9ffc300c9ffcdc700c300ffc9998d0b00ffffcdc7008dffc78f0000c3c30bffc78f00000000fffcfcfcffffc9ffcdc700c300ffc999ffcd9d8f000b00ffffcdc700ffcd9d8f00ffc78f0000ffc30bffc78f00000000ffffffffffffc9ffc30089ffff8d8700830000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_495 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 5 [3,3,2] 18 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 4 [3,3,2] 18 ?_
    exact (allCons b8_496 (allCons b8_497 (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [3,3,2,4] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [3,3,2,5] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [3,3,2,6] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [3,3,2,7] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [3,3,2,8] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [3,3,2,9] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [3,3,2,10] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [3,3,2,11] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [3,3,2,12] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [3,3,2,13] 5 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 4 [3,3,2,14] 4 0x1 rfl (by decide +kernel)) allNil)))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_509 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 5 [3,3,3] 17 = false :=
  checkQ [2,2,3,3,3,3,4,5] 5 [3,3,3] 17 0x1ffffffffffffff45430000ffffffffffffffffffb1ffb5b30095930085830000ffffffbc8100ffffffffffffffffffa5a30085830000ffffffbc8100fcfffcfcfcfffffde5e300c5c300fdfde5e300fde5ada7e7af0000a3e3a7e7af000000ffc5fde5ada7e7af00000d0700ffc3a3e3a7e7afefafff0000000007000000fffcfcfcffffffe5e300c5c300ffffe5e300a5a30085830000ffffffbcffffffffa5a30085830000fcfffcfcfdc1c5cdc700c3c70000fdc5cdc7000dc7c70f0000c3c700c3c700c7c70f00000000fffcfcffffc5c300ffc5ffcd9d0f00ffc70f0000ffc3ffc70f00000000fffcfcffffffcdc700ffc70000ffffcdc7008d8700ffffc70087000000ffffffffff85830000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_493 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 6 [3,3] 20 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 5 [3,3] 20 ?_
    exact (allCons b8_494 (allCons b8_495 (allCons b8_509 (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [3,3,4] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [3,3,5] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [3,3,6] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [3,3,7] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [3,3,8] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [3,3,9] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [3,3,10] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [3,3,11] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [3,3,12] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [3,3,13] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [3,3,14] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 5 [3,3,15] 5 0x1 rfl (by decide +kernel)) allNil)))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_522 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 6 [3,4] 19 = false :=
  checkQ [2,2,3,3,3,3,4,5] 6 [3,4] 19 0x1ffffffffffffffffffffffaea700a3ffa70000ffffffffaea7008e8700ffffa3ffa700870000ffffffffa5a3ffa7000085ffffa3ffa70087000000ffffffffffffffffa6a3008683008100fcfffcfcffffffcec700ffc70000ffffcec700ffce9e0f00ffc70f0000ffffc700ffc70f000000ffffc5ffc70000ffc50dffc70f0000ffffc700ffc70f00000000fffcfcffffffcec700ffc70000ffffcec7008e8700ffffc700870000ffffc5ffc7000085ffffc70087000000ffffffffffffff8e8700ffff870000ffff85ffff87000000ffffffffffffffffeaffe300caffc300ffffeaffe300ffeabaffabebbbff0000ffa3e3abebbbff00ff0000ffcaffeabaffabebbbff00009aff0b00ffffc3a3e3abebbbff00ff000bff0000ffc1ffe1a9ffa3e3abff000009ffffc3a3e3abebbbff00ff000bff000000ffffffffffffffffeaffe300caffc300ffffeaffe300aaffffaea700a3008affffffffaea7008e870083008100fffffffcffc2cadaffcb00ffc3cbff0000ffcadaffcb009afecbcb9bff0000fec3cbff00c3cbff00cbcb9bff00ff0000ffc1c9ffc3cbff000009fd83c3cbff00cbcb9bff00ff000000fffcfcfcffffcaffcec700c300ffca9affce9e8f00ffcb9b8f0000ffffcec700ffce9e8f00ffc78f0000ffc3ffcb9b8f00ffc78f000000ffc1ffc9998dffcb9b8f0000ffc58dffc78f0000ffc3ffcb9b8f00ffc78f00000000ffffffffffffffdaffcb00ffffcbff0000ffffdaffcb009affff9e8f008b00ffffffff9e8f00ffff8f0000ffffcbff008bffff8f000000ffffc9ffffcbff000089ffff8dffff8f0000ffffcbff008bffff8f00000000ffffffffffffc2ffe2b2ffe6b6ffffe7b7ff0000ffe3a2f3f7f7ff0000ffe7f7f7ff00ff00000092ffc6ffe6b6ffa70096ff8700ffc3ffe3a3f3f7f7ff0000ffe7f7f7ff00ff000093870000ffc1a19185ffc3ffe3a3f3f7f7ff0000ffe7f7f7ff00ff00009387000000ffffffffffffd2ffd6ffc700c30092ffffd6ffc70096ffffc797ff0000ffc393ffc797ff000000ffc19185ffc393ffc797ff00000000ffffffffffffd2ffd6ffc700c300ffd2b2ffd6b6ff97009300ffffd6ffc700ffd6b6ff9700ffffc797ff0000ffc393ffc797ff000000ffc191ffc595ffffc797ff0000ffc393ffc797ff00000000ffffffffffffc2ffe2aaffa3008aff83008100fffffffffffbcaffc3008afffbc38bff0000ffc189fffbc38bff000000ffffffffffffcaffc300ffca9aff8b00ffffc38bff0000ffc189ffffc38bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_523 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 6 [3,5] 18 = false :=
  checkQ [2,2,3,3,3,3,4,5] 6 [3,5] 18 0x1ffffffffffffffff8e8700ffff870000ffff85ffff87000000ffffffffff8683008100ffffffffffffcaffc300ffca9aff0b00ffffc30bff0000ffc109ffffc30bff000000ffffffffffffcaffc3008affff8e870083008100ffffffffffc292ffc696ff8700ffc393870000ffc19185ffc39387000000ffffffffffc28aff83008100 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_492 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 7 [3] 23 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 6 [3] 23 ?_
    exact (allCons b8_493 (allCons b8_522 (allCons b8_523 (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [3,6] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [3,7] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [3,8] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [3,9] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [3,10] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [3,11] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [3,12] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [3,13] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [3,14] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [3,15] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [3,16] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 6 [3,17] 6 0x1 rfl (by decide +kernel)) allNil)))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_536 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 7 [4] 22 = false :=
  checkQ [2,2,3,3,3,3,4,5] 7 [4] 22 0x1ffffffffffffffff8dffff8f0000ffffffff8f00000000ffffffffff85ffff87000000ffffffffffffc9ffffcbff0000ffc999ffffcb9bff0000ffffffcbff00ffcb9bff00ff000000ffffffffffffc9ffffcbff000089ffff8dffff8f0000ffffcbff008bffff8f00000000ffffffffffc191ffc595ffffc797ff0000ffc393ffc797ff00000000ffffffffffc189ffffc38bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_413 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 7 [] 26 ?_
    exact (allCons b8_414 (allCons b8_415 (allCons b8_492 (allCons b8_536 (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [5] 21 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,3,4,5] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_412 : enumPrefix 26 (keep 8) (residual 8) 0 [2,2,3,3,3,3,4,5] 0 5 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [2,2,3,3,3,3,4,5] 0 5 b8_413

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_410 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,3,3,3,3,4] 5 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [2,2,3,3,3,3,4] 5 4 ?_
    exact (allCons (checkP 0 [2,2,3,3,3,3,4,4] 1 4 0x1 rfl (by decide +kernel)) (allCons b8_412 allNil))

def b8_352 : enumPrefix 26 (keep 8) (residual 8) 2 [2,2,3,3,3,3] 9 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [2,2,3,3,3,3] 9 3 ?_
    exact (allCons b8_353 (allCons b8_410 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_556 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 7 [1] 25 = false :=
  checkQ [2,2,3,3,3,4,4,4] 7 [1] 25 0x1fffcfcfee2fee60eff00ff00ff00fcfffcfcfcfee252f256f61eff00ff00e6e656f61eff000eff00ff00ff00fcfcfc62e6ff00e60eff00ff00ff00fffffcfcfefefefe26ff00fefe260eff00ff00ff00fcfefcfcfcfee24aea5afa1eff000eff0006ff00ff00fffcfffcffa2fe06ff00ff00fffcfcfcfee252f216ff0006ff00ff00fcfcfcfce27236ff0016ff0006ff00ff00fffffcfcfcfefe22d2f2f6fe125e4e02ce02424c7fdfeff7fbbcbe00ccec7fbfdfeffbe4f60040fc00ee001252107e0092de8092d290fe000000f612564602c60242447fdfeff7fbbcbe00c4ec7fbfdfeffbe4f60040fc00ee001252107e0092d68092d290fe00000000f6fe125e4e02ce02024c7fdfeff7fbacbe00ccec7fbfdfeffbe4f6007fbfdfeff7f8fa00fc00ee001212107e0092de80929290fe000000fe125e4e02ce02027fbfdfecf7fbfc00ee001212107e0092de80929290fe0000125eee1212fc7e0092de80929290fe00000000f6125646bfdff7fbfdee001252107e0092d68092d290fe000000f612564ebfdff7fbfdee001212107e0092d680929290fe00001256ee1212fc7e0092d680929290fe0000000000d2f2f6bfdfeff7fbfd7e0092d68092d290fe000000f6bfdfeff7fbfd7e0092d680929290fe0000bfdfeff7fbfd7e0092d680929290fe000000000000523216ff0006ff00ff00fcfcfcfcfcec06ff00e2e2e226e2e226000006ff00ff00ffffe422ff00ffe4cc06ff00fe2206ff00ff00fffffcfcfefe2206ff00ff00fc rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_558 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 6 [2,2] 22 = false :=
  checkQ [2,2,3,3,3,4,4,4] 6 [2,2] 22 0x1fffffce100ffffffffff24fffffd00e100fffcfcfcffe1fdfdfdfdff00ff0000ffffe0ff24fd00ffff24fffd00fffdfdfdff0000fcfffffc24fd00fcff24fc0cfd00fffdfdfdff0000fcfcfcfcfd71f5ff00f5ff00fdf5edff00ff0000fffffffffc24fd00fcffff24fc0cfd00fffdfdfdfdff0000fcfcfcfcfc0cfdfdedff0000fdfdfdfdedff00ff0000ffff24fde5ff0000ff240cfde5cdff0000fdfde5ff00fde5cdff00ff0000ffffffff24fd00ffff240cfd00fffdfdfdff0000fc rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_567 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 2 [2,3,2,3,3,3] 10 = false :=
  checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,3,3] 10 0x1ff2008fffcfcfee6ceff00ff00fe220afee6ceff00c0e3cbff00230bff0000ffe1c9ffc0e3cbff00230bff000000fffffffffcfffe220afeff42230bff0000ffffffffffffc3230bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_570 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 0 [2,3,2,3,3,4,4,5] 0 = false :=
  checkQ [2,2,3,3,3,4,4,4] 0 [2,3,2,3,3,4,4,5] 0 0x1ffff08fffffcfefeeeff00ff00e2eafee2bbdb62627b206a00a280e2e2fba0ea0000bfdf62f77bfd6a00a280e2e2fba0ea00000022db62627b207a00a280e2e2fba0fa000022db62627b207a00a280e2e2fba0fa000000ff00ff0000eafee2bbdb62627b206a00a280e2e2fba0ea0000bfdf62f77bfd6a00a280e2e2fba0ea00000022db62627b207a00a280e2e2fba0fa000022db62627b207a00a280e2e2fba0fa000000ff00ff00bbdb62627b79b9d96060f968006a008080e2e2fb80ea0000bfdf62f77bfd6a008080e2e2fb80ea0000003bdf22f73bfd3a00db62627b7939dd20f5b9bd3800d96060f978007a008080e2e2fb80fa00003bdf22f73bfd3a00db62627b7939dd20f5b9bd3800d96060f978007a008080e2e2fb80fa000000ff003bdf22f73bfd3a005bbf42f7dbfd5a0062627b7939dd20f5b9bd380059bd40f5d9dd58006060f978007a008080e2e2fb80fa00003bdf22f73bfd3a005bbf42f7dbfd5a0062627b7939dd20f5b9bd380059bd40f5d9dd58006060f978007a008080e2e2fb80fa0000003fdfaff73bfd3a00dfeff77bfd7a008080e2e2fb80fa00000000ff00ff0000e2eafee2bbdb62627b206a00a280e2e2fba0ea0000bfdf62f77bfd6a00a280e2e2fba0ea00000022db62627b207a00a280e2e2fba0fa000022db62627b207a00a280e2e2fba0fa000000ff00ff000062eafee2bbdb62627b206a00a280e2e2fba0ea0000bfdf62f77bfd6a00a280e2e2fba0ea00000022db62627b207a00a280e2e2fba0fa000022db62627b207a00a280e2e2fba0fa000000ff00ff0062bbdb62627b206a00a27b82c2c2db7980d9c0c0f9c800ca00e2e2fb20ea0000bfdf62f77bfd6a00a27fbfc2f7dbfdca00e2e2fb20ea00000022db62627b207a00a27b82c2c2db7980d9c0c0f9d800da00e2e2fb20fa000022db62627b207a00a27f82c2f7dbfdda00e2e2fb20fa000000ff00bbdb62627b206a00a27b82c2c2db7980d9c0c0f9c800ca00e2e2fb20ea0000bfdf62f77bfd6a00a27fbfc2f7dbfdca00e2e2fb20ea000000bbdb62627b207a00a2bb5b42425b59b9d94040f958005a0082c2c2dbb9594040797d580080d9c0c0f9d800da00e2e2fb20fa0000bbdb62627b207a0022bf5f42f75bfd5a00bfc2f7dbfdda00e2e2fb20fa000000ff0022db62627b207a00a2025b42427b59199909ad89e5a9edec00f5b9bdfc00d94040f958005a0082c2c2db199909ad89e5a9edec00f5b9bdfc00594040797d580080d9c0c0f9d800da00e2e2fb20fa000022db62627b207a00a27f82eff7dbfdda00e2e2fb20fa00000022db62627b207a00a2025b42425b59199909ad89e5a9edec00f5b9bdfc00d94040f958005a0082c2c2db199909ad89e5a9edec00f5b9bdfc00594040797d580080d9c0c0f9d800da00e2e2fb20fa000022db62627b207a0022bf5f6ff75bfd5a00bfeff7dbfdda00e2e2fb20fa000000ff00ff00ff00000afefeeeff00e2ebff00ebff00e2ebff00622bff000bff0000ffffe9ffe3e3e32bff000bff000000 rfl (by decide +kernel)

def b8_569 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 1 [2,3,2,3,3,4,4] 5 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 0 [2,3,2,3,3,4,4] 5 ?_
    exact (allCons b8_570 allNil)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_568 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 2 [2,3,2,3,3,4] 9 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 1 [2,3,2,3,3,4] 9 ?_
    exact (allCons b8_569 (allCons (checkQ [2,2,3,3,3,4,4,4] 1 [2,3,2,3,3,4,5] 4 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 1 [2,3,2,3,3,4,6] 3 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 1 [2,3,2,3,3,4,7] 2 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 1 [2,3,2,3,3,4,8] 1 0x1 rfl (by decide +kernel)) allNil)))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_564 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 3 [2,3,2,3,3] 13 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 2 [2,3,2,3,3] 13 ?_
    exact (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,3,1] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,3,2] 11 0x1 rfl (by decide +kernel)) (allCons b8_567 (allCons b8_568 (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,3,5] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,3,6] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,3,7] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,3,8] 5 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,3,9] 4 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,3,10] 3 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,3,11] 2 0x1 rfl (by decide +kernel)) allNil)))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_585 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 2 [2,3,2,3,4,3] 9 = false :=
  checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,4,3] 9 0x1fffffffffffcfffe22d2f2fafeba5aea527af87a0092da80d2fa90fa0000125a4abecaf6eafc0200527a10120092da80d2fa909200000000fafe125aea127af87a0092da8092fa90fa0000125a4a02caf7ebfd0200127a10120092da8092fa9092000000125aea127af87a0092da8092fa90fa000012dfeff77afd7a0092da8092fa90fa000000bf5aeff77afd120092da8092fa9092000012dfeff77afd120092da8092fa90920000000000febb52eb127bf97a0092d28092fb90fa0000ff00bb52eb127bf97a0092d28092fb90fa000012524bbfcb02ebfd4200127b10520092d28092fb90d2000000ff00bb52eb127bf97a0092d28092fb90fa0000ff001252eb127bf97a0092d28092fb90fa000012dfef127bfd7a0092d28092fb90fa000000ff001252eb127bf97a0092d28092fb90fa000012524b02cb02ebfd0200127b10120092d28092fb90920000001252eb127bf97a0092d28092fb90fa000012dfeff77bfd7a0092d28092fb90fa000000bf52eff77bfd120092d28092fb9092000012dfeff77bfd120092d28092fb909200000000ff000052f21afef3fb125b4bbbcb43eb49b9c9e941f940004200537b10520092db7b82cbc3eb80c200d3fb90d2000000ff00f3fb125b4b02cb43eb490989a901b9bd08bc88a834541444bfcec6fbc4ee00d610d4de00207630747e00b480a0b0f4f600b8fc0000c9e941f9480888a83454bfefd6fbd4de00207630747e00b480a0b0b4f600b8bcbe00c8e840f8fc00000200537b10120092db7b82cbc3eb808200d3fb9092000000fbbf5beff77bfd120092db7f82cb83ebfd820093fb9092000012dfeff77bfd120092db7f82cb83ebfd820093fb909200000000ff0052f31bff00000afeff4223f3fb125b4bbbcb43eb49b9c9e941f940004200537b10520092db7b82cbc3eb80c200d3fb90d2000000ff00f3fb125b4b02cb43eb490989a901b9bdfc00c9e941f9480888a83456bfefd6fb14de00207630347e00b480a0b0b4f600b8bcbe00c8e840f8fc00000200537b10120092db7b82cbc3eb808200d3fb9092000000fbbf5beff77bfdfe0092db7f82cb83ebfd820093fb9092000012dfeff77bfdfe0092db7f82cb83ebfd820093fb909200000000ff0052331bff000bff0000ffffffffffffffc323d3f3fb135b4b03cb43eb4901c9e941f9480888a83456bfefd6fb14de00207630347e00b480a0b0b4f600b8bcbe00c8e840f8fc00000200537b10120093db7b83cbc3eb808200d3fb9092000000fbbf5beff77bfdfe0093db7f83cb83ebfdfe0093fb9092000013dfeff77bfdfe0093db7f83cb83ebfdfe0093fb909200000000ff0053331bff000bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_586 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 2 [2,3,2,3,4,4] 8 = false :=
  checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,4,4] 8 0x1fffcfcfc6272fafef300eafee300727afefa7a3a5abfeff7dbfd5a006a2a4abfcaf7dbfd4a0022eb206a0032fb307a000000ff0000f6f3fb7b325bbfef12dbfd52006b224bbfcb02dbfd420022eb20620032fb3072000000ff00fb7b325bbfeff7dbfd5a006b224bbfcbf7dbfd4a0022eb206a0032fb307a000000ff00ff00001af6f3fb7b325bbfef53dbfd52006b224bbfcb43dbfd420063eb20620073fb3072000000ff003bff001bff00000afef6eeff00e3f3fb7b325bbfef53dbfd52006b224bbfcb43dbfd420063eb20620073fb3072000000ff003bff001bff000bff0000fff1e9ffe3733bff001bff000bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_582 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 3 [2,3,2,3,4] 12 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 2 [2,3,2,3,4] 12 ?_
    exact (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,4,1] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,4,2] 10 0x1 rfl (by decide +kernel)) (allCons b8_585 (allCons b8_586 (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,4,5] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,4,6] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,4,7] 5 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,4,8] 4 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,4,9] 3 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 2 [2,3,2,3,4,10] 2 0x1 rfl (by decide +kernel)) allNil))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_593 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 3 [2,3,2,3,5] 11 = false :=
  checkQ [2,2,3,3,3,4,4,4] 3 [2,3,2,3,5] 11 0x1fffffffffcff2252f21afe52f31bff00000afeffe352f31bff000bff0000ffffffffffffe353f31bff000bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_563 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 4 [2,3,2,3] 16 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 3 [2,3,2,3] 16 ?_
    exact (allCons b8_564 (allCons b8_582 (allCons b8_593 (allCons (checkQ [2,2,3,3,3,4,4,4] 3 [2,3,2,3,6] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 3 [2,3,2,3,7] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 3 [2,3,2,3,8] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 3 [2,3,2,3,9] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 3 [2,3,2,3,10] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 3 [2,3,2,3,11] 5 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 3 [2,3,2,3,12] 4 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 3 [2,3,2,3,13] 3 0x1 rfl (by decide +kernel)) allNil)))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_602 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 4 [2,3,2,4] 15 = false :=
  checkQ [2,2,3,3,3,4,4,4] 4 [2,3,2,4] 15 0x1fffffffffcfffffefefefb00f900fffcfffcff224aea5afafe5afbff0000fe4aeb5afbff00ff0000fffefeff00ffe34aeb5afbff00ff00ff0000fff9ffffffe34beb5bfbff00ff00ff000000fffffffcff22fefeffa30aff0000ffffffffffa30bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_561 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 5 [2,3,2] 19 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 4 [2,3,2] 19 ?_
    exact (allCons (checkQ [2,2,3,3,3,4,4,4] 4 [2,3,2,2] 17 0x1 rfl (by decide +kernel)) (allCons b8_563 (allCons b8_602 (allCons (checkQ [2,2,3,3,3,4,4,4] 4 [2,3,2,5] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 4 [2,3,2,6] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 4 [2,3,2,7] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 4 [2,3,2,8] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 4 [2,3,2,9] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 4 [2,3,2,10] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 4 [2,3,2,11] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 4 [2,3,2,12] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 4 [2,3,2,13] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 4 [2,3,2,14] 5 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 4 [2,3,2,15] 4 0x1 rfl (by decide +kernel)) allNil))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_614 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 5 [2,3,3] 18 = false :=
  checkQ [2,2,3,3,3,4,4,4] 5 [2,3,3] 18 0x1fffcfffcff22feff26feff00e300e100fffcfffcffe24afe5afede5affdf0000cecb0006c300c100fffffcffffffc2fefe068300ffffffffff830000fcfffcfffffffe52fed652ffd7000006c300c100fffcfcfcfefe72f6f30026e3005272f6f30056f61e56f71f0000d3f3d7f75f0000f3d7f75f00f71f000000fe2656f61e56f71f00000ee7e756f71f000f0000ffe3d3f3d7f75f0000f3d7f75f00f71f0000e7e7d7f75f00f71f000f000000fffdfdfdffe353f357f71f0000e7e757f71f000f00000000fcfffffcfffffffefed2fed6d2ffff125fc75252d5560092df80d2d290d6000000ff125fcf5252dd560092df80d2d290d60000bf5feff7fbfd560092df80d2d290d600000000000052fed6d2ffd70052ffd7000006ffc3ffd3d3ff1700070000ffffffffffffc3ffd3d3ff170007000000fcfc6266eee700e30066eee7000ee70f0000e3e70f000000fdfdede7ef0000e3e70f00000000fffffcfcfefefefe26ffe3270000fefe260ee746270f0000ffffe3e7e7cf0000ffe32700e7e7e7cf00270f000000fffdfdfdffc3ffe32700e7c7270f00000000fcfffffcfee6ff00ff0004fefee6ff0006c0ffc700ff070000ffffc5c0ffc700ff07000000fffffcfffffefe06ffc2ff070000ffffffffffc3ff07000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_559 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 6 [2,3] 21 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 5 [2,3] 21 ?_
    exact (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,1] 20 0x1 rfl (by decide +kernel)) (allCons b8_561 (allCons b8_614 (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,4] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,5] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,6] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,7] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,8] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,9] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,10] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,11] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,12] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,13] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,14] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,15] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [2,3,16] 5 0x1 rfl (by decide +kernel)) allNil))))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_628 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 6 [2,4] 20 = false :=
  checkQ [2,2,3,3,3,4,4,4] 6 [2,4] 20 0x1fcfffcfffffffe52fe56fede56ffdf0000d300fffe56fede56ffdf0000cec700c300c100fffcfcfefefeeee700e300fefeeee700feee1e4eef1f0000e7e7cfef5f00ef1f000000ffe3e7e7cfef5f00ef1f00000000fffdfdffe3e7e70f00000000fcfffffcfffffefefffefeceffc7ffcf0000ffffffc700ffffc7ffcf000000ffffffffffc3ff07000000fffffffcffff0afefb00f900fffffffffcffff72fafef300eafee3005272fafef3005afafe5afbff0000fed3f3dbfbff00ff00f3dbfbff00fbff00ff00004aea5afafe5afbff0000feebeb5afbff00ff0000feffe3d3f3dbfbff00ff00f3dbfbff00fbff00ff00ebebdbfbff00fbff00ff00ff0000ffffffffffffe353f31bff000bff000000fffcfc626afafeeb00fee3006afafeeb001aeeeb1bff0000feeeff00e3eb1bff00ff0000ffe9ffe3eb1bff00ff000000fffffffffcfffefffeeafeffe3ebff0000fefeea1afeeb4aeb1bff0000feffffe3ebebdbff00ff00ffe3ebff00ebebebdbff00eb1bff00ff0000ffffffffffffc3230bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_629 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 6 [2,5] 19 = false :=
  checkQ [2,2,3,3,3,4,4,4] 6 [2,5] 19 0x1fcfffcfffffefffecec700c300c100fffffffcffffeafee300feea1afeebeb1bff0000feffe3ebeb1bff00ff0000ffffffffffe30bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_557 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 7 [2] 24 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 6 [2] 24 ?_
    exact (allCons b8_558 (allCons b8_559 (allCons b8_628 (allCons b8_629 (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [2,6] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [2,7] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [2,8] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [2,9] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [2,10] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [2,11] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [2,12] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [2,13] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [2,14] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [2,15] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [2,16] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [2,17] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [2,18] 6 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_645 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 5 [3,3,1] 19 = false :=
  checkQ [2,2,3,3,3,4,4,4] 5 [3,3,1] 19 0x1fffffffffbf9f9ff030000fffffffff9f1e9ff030000fffff8fff9f9e9ff030000fff8f8ffffe1c9ff030000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_646 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 5 [3,3,2] 18 = false :=
  checkQ [2,2,3,3,3,4,4,4] 5 [3,3,2] 18 0x1fffffffcff21fdfdff238b2b9b3bff00ff00ff000000fffffffffff9ffdd030000fffffffffcff2151f159f9fd1b00fdd3f3dbfb5b11db4bbfcb43eb41fe0053fb511000005b11db4bbfcb43eb41fe0053fb511000000000ff00f31bff000009fd4123d3f3fbff00dbfb5b01db4bbfcb43eb41fe0053fb515a1a9aee12bafcbe00da4abeca42ea40ee0052fa500000005b01db4bbfcb43eb41fe0053fb515a1a9aee12bafcbe00da4abeca42ea40ee0052fa500000000000ff00331bff000bff000000fffcfc61e9fd61ebff0000e919ed0b00fdede7ef000061ebfb7b215bbf0343db59bddd0141d9fc00fe002363fb792159bd0141d9d9fc002161f920007a205abe0242da58bcdc48accc40c8edec0040d8fc00da002262fa2000000000ef00fb7b215b010303db5901dd0101d9fc00fe002323fb792159010101d9d9fc002121f920007a205a7f9e02f79afdbe000202da587d9c6dad8ce588adac00f598bdbc00dc486d8cade588adac00cc40c8edec0050759465a584e580a5a400b590b5b400d440d0f5f400d8fc00da002222fa20000000007b215b010303db5901dd0101d9fc00fe002323fb792159010101d9ddfc002121f920007a205a7f9e02f79afdbe000202da587d9c6dad8ce588adac00f598bdbc00dc486d8cade588adac00cc40c8edec0050759465a584e580a5a400b590b5b400d440d0f5f400d8fc00de002222fa200000000000ef00e7000be7ef00000000fffffffffcfffd2109fdc1e3ebfb015b03437b5901590141f958189808ac88e4a8acac00f4b8bcbc00d8480888aee4a8acac00c840e8ecec0040f8fc00005a1a9a02f6bafcbe00da0242fa58189808ac88e4a8acac00f4b8bcbc00d8480888ade4a8acac00c840e8ecec0040f8fc00000081db83c3fb8080000000ff00ebfb015b03037b5901590101f958189808ac88e4a8acac00f4b8bcbc00d8480888aee4a8acac00c840e8ecec0050109024cf6f6620242400a480e6a0a4a400b6b0b4b400d040f0f4f400f8fc00005a1a9a02f6bafcbe00da0202fa58189808ac88e4a8acac00f4b8bcbc00d8480888ade4a8acac00c840e8ecec0050109024cf6f6520242400a480e5a0a4a400b5b0b4b400d040f0f4f400f8fc00000081db8383fb8080000000fbff00ff00ff00c1e3c1ebc1fbff00ff00ff00230bff000000ffe0ffc4ffe1c9c5030000ffffffff31f51300e5030000ffffffe4ffff11e5030000ffffffc4ffe111c5030000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_647 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 5 [3,3,3] 17 = false :=
  checkQ [2,2,3,3,3,4,4,4] 5 [3,3,3] 17 0x1ffffffffffffffc1ffff05030000ffffffffc100fffcfffcfffffffd51fdd551ffd7000005c3ff53ff170007000000fffcfcfdfd25e3270000fd250d45270f0000c3e3c7e7cfef4f01dfcf4141414e0e9e8e06b696860204b49484f530db6b20cb61eb6160007179717000b09080f1f1f000f400b6000aba9a8a0208b8988830d56520c5e5616160007571717000b09080f1f1f000f9f800fa000cbc9c8c04b4948430db6b20cb61eb6160007171717000b09080f1f1f000f5f40008b8988830d76720c7e7616160007171717000b09080f1f1f000f9f800fc00be00dece404040000000ff00000000e32700c7e7cfef4f01dfcf47414d01ddcd45414c0c9c8c0408b8988830d76720c7e7636060007373707000b09080f3f0f000f8f800bcbc00dccc4440fc00004e0e9e8e060aba9a8a0208b8988830d56520c5e5616060007571707000b09080f1f0f000f9f800fa000cbc9c8c0408b8988830d76720c7e7616060007371707000b09080f1f0f000f8f800fc00be00dece46404c0c9c8c0408b8988830d76720c7e7636060007373707000b09080f3f0f000f8f800bcbc00dccc4440fc00000000ff000000270f00000000fcfffffcfffffdfd05c3c3ff07000000ffffdcffffc5030000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_644 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 6 [3,3] 20 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 5 [3,3] 20 ?_
    exact (allCons b8_645 (allCons b8_646 (allCons b8_647 (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [3,3,4] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [3,3,5] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [3,3,6] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [3,3,7] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [3,3,8] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [3,3,9] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [3,3,10] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [3,3,11] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [3,3,12] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [3,3,13] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [3,3,14] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 5 [3,3,15] 5 0x1 rfl (by decide +kernel)) allNil)))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_660 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 6 [3,4] 19 = false :=
  checkQ [2,2,3,3,3,4,4,4] 6 [3,4] 19 0x1fffcfffcfffffefffecec7ffcf0000c3ffc700ffc7ffcf000000fffd0543ffc7ffcf00000000fffffffcffffeafee3ebff0000feea1afe4aeb1bff0000fec3e3cbebdbfbff00ff00ff00e3ebff00cbebdbfbff00ff00eb1bff00ff0000ff2109fd41e3ebff00cbebdbfbff00ff00eb1bff00ff000000fffffffffff61300e662f3f700f700e70013e70000ff11e52313e7000000fffffffaeaffe3ebff0000f9e9ffe3ebff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_661 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 6 [3,5] 18 = false :=
  checkQ [2,2,3,3,3,4,4,4] 6 [3,5] 18 0x1ff rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_643 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 7 [3] 23 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 6 [3] 23 ?_
    exact (allCons b8_644 (allCons b8_660 (allCons b8_661 (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [3,6] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [3,7] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [3,8] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [3,9] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [3,10] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [3,11] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [3,12] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [3,13] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [3,14] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [3,15] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [3,16] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 6 [3,17] 6 0x1 rfl (by decide +kernel)) allNil)))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_674 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 7 [4] 22 = false :=
  checkQ [2,2,3,3,3,4,4,4] 7 [4] 22 0x1ff rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_555 : enumSuffix (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 7 [] 26 ?_
    exact (allCons b8_556 (allCons b8_557 (allCons b8_643 (allCons b8_674 (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [5] 21 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,2,3,3,3,4,4,4] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_554 : enumPrefix 26 (keep 8) (residual 8) 0 [2,2,3,3,3,4,4,4] 0 4 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [2,2,3,3,3,4,4,4] 0 4 b8_555

def b8_553 : enumPrefix 26 (keep 8) (residual 8) 1 [2,2,3,3,3,4,4] 4 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [2,2,3,3,3,4,4] 4 4 ?_
    exact (allCons b8_554 allNil)

def b8_552 : enumPrefix 26 (keep 8) (residual 8) 2 [2,2,3,3,3,4] 8 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [2,2,3,3,3,4] 8 4 ?_
    exact (allCons b8_553 allNil)

def b8_351 : enumPrefix 26 (keep 8) (residual 8) 3 [2,2,3,3,3] 12 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 2 [2,2,3,3,3] 12 3 ?_
    exact (allCons b8_352 (allCons b8_552 allNil))

def b8_350 : enumPrefix 26 (keep 8) (residual 8) 4 [2,2,3,3] 15 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 3 [2,2,3,3] 15 3 ?_
    exact (allCons b8_351 allNil)

def b8_349 : enumPrefix 26 (keep 8) (residual 8) 5 [2,2,3] 18 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 4 [2,2,3] 18 3 ?_
    exact (allCons b8_350 allNil)

def b8_219 : enumPrefix 26 (keep 8) (residual 8) 6 [2,2] 21 2 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 5 [2,2] 21 2 ?_
    exact (allCons b8_220 (allCons b8_349 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_700 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,3,5] 7 [1] 25 = false :=
  checkQ [2,3,3,3,3,3,3,5] 7 [1] 25 0x1fffee0e2e0e20000a2ff0082ff00fffefec6ff00ff0082ff00fffefec6ff00ff00fffec6ff0086ff00ff00ffff86ff00ff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_701 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,3,5] 7 [2] 24 = false :=
  checkQ [2,3,3,3,3,3,3,5] 7 [2] 24 0x1fffee0e2e6ff00ff00fee2e6ff00a6ff00ff00fffee2e6ff00a6ff0086ff00ff00fffefec6ff00ff00fffec6ff0086ff00ff00fffefec6ffc70000ffffc7000000fffec6ffc7000086ffffc700870000ffffffc70000ffffc70087000000ffffff8eff8f0000ffff8f000000ffffff8f00000000ffffe0e0ecfeeeff00e0e06020bf1deff7fb7dfe009d848480dd8c00a4a4a0bdac00401ddfeff7fb7dfe009d848480bd8c00c4c4c0ddcc00e4e4e0fdec00006020bf1deff7fb7dfe009d848480dd8c00a4a4a0bdac00401ddfeff7fb7dfe009d848480bd8c00c4c4c0ddcc00e4e4e0fdec000000607fdfa4a4fbbdac007fbfc4c4fbddcc00e4e4e0fdec0000607fdfa4a4fbbdac007fbfc4c4fbddcc00e4e4e0fdec00000000ff0000fefeeeff00ff00e0e0e06020bf1deff7fb7dfe009d808080dd8c00a0a0a0bdac00401ddfeff7fb7dfe009d808080bd8c00c0c0c0ddcc00e0e0e0fdec00006020bf1deff7fb7dfe009d808080dd8c00a0a0a0bdac00401ddfeff7fb7dfe009d808080bd8c00c0c0c0ddcc00e0e0e0fdec000000607fdfa0a0fbbdac007fbfc0c0fbddcc00e0e0e0fdec0000607fdfa0a0fbbdac007fbfc0c0fbddcc00e0e0e0fdec00000000ff00ff0000a4fffee6ff00a6ff00ffe0e5ff00a5ff000084fffffee6ff00a6ff0086ff00ffffe0e5ff00a5ff0085ff0000fffefeccfeceff00c0cdff0000fefeceff00ff00c0c0cdff00ff000084fffec6ff0086ff00ffc0c5ff0085ff0000ffffffccffceff00ffcdff0000ffffceff00ff00ffffcdff00ff0000ffffccffceff00ffcdff00008cffffceff008eff00ffffcdff008dff0000ffffffceff00ff00ffffceff008eff00ff00ffffffcdff00ff00ffffcdff008dff00ff0000ffff8cff8eff00ff8dff0000ffff8eff00ff00ffff8dff00ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_703 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,3,5] 6 [3,1] 22 = false :=
  checkQ [2,3,3,3,3,3,3,5] 6 [3,1] 22 0x1fffffce4ffe100a4ffa10084ff8100ffffc4ffc0c5ff000084ff8100ffffffccffc500fffdc5ff0000ffffccffc5008cff8500fffffdc5ff0085ff0000ffff8cff8500ffff85ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_704 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,3,5] 6 [3,2] 21 = false :=
  checkQ [2,3,3,3,3,3,3,5] 6 [3,2] 21 0x1ffffe0e4ecffe500ffe1e5ff0000ffe4ecffe500acffa500ffa1e1e5ff00a5ff0000ffffe4ecffe500acffa5008cff8500ffffa1e1e5ff00a5ff0085ff0000ffffffccffc500ffc5ff00c5ff0000ffffccffc5008cff8500ffffc1c5ff0085ff0000ffffffccffcec700c500ffffcec700ffc70000c5ff00c5ffc7000000ffffccffcec700c5008cffffcec7008e87008500ffffffcec700ffc70000ffffcec7008e8700ffffc700870000ffc5ff00c5ffc7000085ffffc70087000000ffffff9cff9e8f008d00ffff9e8f00ff8f0000ff8dff8f000000ffffff9e8f00ff8f0000ffff8f000000ffff8dff8f0000ffff8f00000000ffffffe8ffeaffe0ebff0000e0e0e06020bf1beff77b19fe009b8080db998000a0a0b9b9a000401bdfeff77b19fe009b8080bb998000c0c0d9d9c000e0e0f9f9e000006020bf1beff77b19fe009b8080db998000a0a0b9b9a000401bdfeff77b19fe009b8080bb998000c0c0d9d9c000e0e0f9f9e000000000e06020bf1beff77bfdfe009b8080db998000a0a0bbb9a000401bdfeff77bfdfe009b8080bb998000c0c0dbd9c000e0e0fbf9e000006020bf1beff77bfdfe009b8080db998000a0a0bbb9a000401bdfeff77bfdfe009b8080bb998000c0c0dbd9c000e0e0fbf9e0000000ff0000e0e06020bf1beff77bfdfe009b8080db998000a0a0bbb9a000401bdfeff77bfdfe009b8080bb998000c0c0dbd9c000e0e0fbf9e000006020bf1beff77bfdfe009b8080db998000a0a0bbb9a000401bdfeff77bfdfe009b8080bb998000c0c0dbd9c000e0e0fbf9e0000000ff00ff000000a8ffffeaffe300aaffa300a10088ffffffeaffe300aaffa3008aff83008100ffffc8ffcaffc0cbff0000c0c9c0cbff00000088ffffcaffc3008aff83008100ffffffd8ffdaffcb00c900ffffdaffcb00ffffcbff0000ffc9ffcbff000000ffffd8ffdaffcb00c90098ffffdaffcb009aff8b008900ffffffdaffcb00ffffcbff0000ffffdaffcb009aff8b00ffffffcbff008bff0000ffffc9ffcbff000089ffffcbff008bff000000ffff98ff9aff8b008900ffff9aff8b00ffff8bff0000ff89ff8bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_705 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,3,5] 6 [3,3] 20 = false :=
  checkQ [2,3,3,3,3,3,3,5] 6 [3,3] 20 0x1fffffffefefecec700c3c70000c1c3c7000000fffefecec700c3c70000fffecec7008e8700ffc3c700870000ffc1c3c70000ffc3c70087000000ffffff8e8700ff870000ffff87000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_702 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,3,5] 7 [3] 23 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,3,3,3,3,3,3,5] 6 [3] 23 ?_
    exact (allCons b8_703 (allCons b8_704 (allCons b8_705 (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,4] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,5] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,6] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,7] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,8] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,9] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,10] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,11] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,12] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,13] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,14] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,15] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,16] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 6 [3,17] 6 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_720 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,3,5] 7 [4] 22 = false :=
  checkQ [2,3,3,3,3,3,3,5] 7 [4] 22 0x1ffffffff8eff8f0000ffff8f000000ffffff8f00000000ffffffccffc5cdff0000ffc1c5cdff00ff0000ffffccffc5cdff00008cffffc5cdff008dff0000ffffc1c5cdff00ff00ffc5cdff008dff00ff0000ffff8cff8eff8f0000ff8dff8f000000ffff8eff8f0000ffff8f000000ffff8dff8f0000ffff8f00000000ffffc8ffcaffffcbff0000ffc9ffcbff00000088ffffcaffffcbff00008affffffcbff008bff0000ffffc9ffcbff000089ffffcbff008bff000000ffff98ff9affff9bff0000ff99ff9bff000000ffff9affff9bff0000ffffff9bff00ff0000ffff99ff9bff0000ffff9bff00ff000000ffffc4fffdc5ff000084fffffdc5ff0085ff0000ffff8cffff8dff0000ffffff8dff00ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_721 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,3,5] 7 [5] 21 = false :=
  checkQ [2,3,3,3,3,3,3,5] 7 [5] 21 0x1ffffff8cffff8dff0000ffffff8dff00ff0000ff88ff8affff8bff0000ff89ff8bff000000ff84ffff85ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_699 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,3,5] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,3,3,3,3,3,3,5] 7 [] 26 ?_
    exact (allCons b8_700 (allCons b8_701 (allCons b8_702 (allCons b8_720 (allCons b8_721 (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,3,5] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_698 : enumPrefix 26 (keep 8) (residual 8) 0 [2,3,3,3,3,3,3,5] 0 5 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [2,3,3,3,3,3,3,5] 0 5 b8_699

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_695 : enumPrefix 26 (keep 8) (residual 8) 1 [2,3,3,3,3,3,3] 5 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [2,3,3,3,3,3,3] 5 3 ?_
    exact (allCons (checkP 0 [2,3,3,3,3,3,3,3] 2 3 0x1 rfl (by decide +kernel)) (allCons (checkP 0 [2,3,3,3,3,3,3,4] 1 4 0x1 rfl (by decide +kernel)) (allCons b8_698 allNil)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_739 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 7 [1] 25 = false :=
  checkQ [2,3,3,3,3,3,4,4] 7 [1] 25 0x1fe5070f2ff00d2ff00c2ff00ffc0fe82ff00fee0e2e0e20000e2ff00c2ff00fffefefeff00fefee0e2e0e2000060e2e226ff00ff00fefee2e226ff0006ff00ff00fffefefeff00fefe06ff00ff00fefefefe06ff00ff00fffefeff00 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_747 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 2 [2,2,3,3,3,3] 10 = false :=
  checkQ [2,3,3,3,3,3,4,4] 2 [2,2,3,3,3,3] 10 0x1fefe0cfeceff00c0cdff000dff0000fefeceff00ff00c0c0cdff00ff00c0cdff000dff00ff0000fffefffe0cfeffc40dff0000fffefeff00ffffffcdff00ff00ffffcdff000dff00ff0000fffefefeffffc5ff00ffc58dff00ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_748 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 2 [2,2,3,3,3,4] 9 = false :=
  checkQ [2,3,3,3,3,3,4,4] 2 [2,2,3,3,3,4] 9 0x1fffee0ecfeadcd6464607d6c00a080e4e4e0fdec0000adcd6464607d6c00a080e4e4e0fdec000000ff0000ecfeadcd6464607d6c00a080e4e4e0fdec0000adcd6464607d6c00a080e4e4e0fdec000000ff0020cd6464207d6c00a080e4e4a0fdec000020cd6464207d6c00a080e4e4a0fdec00000020dd6464207d6c00a080e4e4a0fdec0000bfdfeff7fb7d6c00a080e4e4a0fdec000000bfdf64f7fb7d6c00a080e4e4a0fdec0000bfdfeff7fb7d6c00a080e4e4a0fdec00000000ff0000fee0adcd2020607d6c00a080a0a0e0fdec0000adcd2020607d6c00a080a0a0e0fdec000000ff0020cd2020207d6c00a080a0a0a0fdec000020cd2020207d6c00a080a0a0a0fdec00000020dd2020207d6c00a080a0a0a0fdec0000bfdfeff7fb7d6c00a080a0a0a0fdec000000bfdf20f7fb7d6c00a080a0a0a0fdec0000bfdfeff7fb7d6c00a080a0a0a0fdec00000000ff00ff000060e4ecfee424cd6464207d6c00a480e4e4a0fdec000024cd6464207d6c00a480e4e4a0fdec00000024dd6464207d6c00a480e4e4a0fdec0000bfdfeff7fb7d6c00a480e4e4a0fdec000000bfdf64f7fb7d6c00a480e4e4a0fdec0000bfdfeff7fb7d6c00a480e4e4a0fdec00000000ff000064ecfee4edff0064edff0000fee0edff00edff00ff00e0e0edff00ff00edff00edff00edff00edff00edff00ff0000fffee4ecfee424cd6464e97d6c00a480e4e4a0fdec000024cd6464e97d6c00a480e4e4a0fdec00000024dd6464f97d6c00a480e4e4a0fdec0000bfdfeff7fb7d6c00a480e4e4a0fdec000000bfdf64f7fb7d6c00a480e4e4a0fdec0000bfdfeff7fb7d6c00a480e4e4a0fdec00000000ff000064ecfee4edff0064edff00000cfeffc5e5e52dff000dff0000fffefefeff00ffffe0e5ff00c5ff00e0e5ff00e0e5ff00e5e52dff00ff00ffc5e5e52dff000dff00ff0000fffefefefeffffffe5ff00c5ff00ffffe5ff00e5e5adff00ff00ffc5e5e5adff008dff00ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_749 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 2 [2,2,3,3,3,5] 8 = false :=
  checkQ [2,3,3,3,3,3,4,4] 2 [2,2,3,3,3,5] 8 0x1ffe0e4ecfee4642044adc4c440ddcc00e4e460fdec0000642044adc4c440ddcc00e4e460fdec000000642044bdc4c440dddc00e4e460fdfc0000ff00ff00ff0000fee060206dad4040c0ddcc006060e0fdec000060206dad4040c0ddcc006060e0fdec000000ff00602040ad404040ddcc00606060fdec0000602040ad404040ddcc00606060fdec000000602040bd404040dddc00606060fdfc0000ff00ff00ff00ff0000e4ecfee4642044adc4c440ddcc00e4e460fdec0000642044adc4c440ddcc00e4e460fdec000000642044bdc4c440dddc00e4e460fdfc0000ff00ff00ff0000ecfee4edff00edff0000fee0edff00edff00ff00edff00edff00edff00ff0000ff64ecfe64edff00000cfec500c2c100fffefefefeffc1a0e1a5ff0085ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_746 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 3 [2,2,3,3,3] 13 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 2 [2,2,3,3,3] 13 ?_
    exact (allCons b8_747 (allCons b8_748 (allCons b8_749 (allCons (checkQ [2,3,3,3,3,3,4,4] 2 [2,2,3,3,3,6] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 2 [2,2,3,3,3,7] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 2 [2,2,3,3,3,8] 5 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 2 [2,2,3,3,3,9] 4 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 2 [2,2,3,3,3,10] 3 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 2 [2,2,3,3,3,11] 2 0x1 rfl (by decide +kernel)) allNil)))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_756 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 3 [2,2,3,3,4] 12 = false :=
  checkQ [2,3,3,3,3,3,4,4] 3 [2,2,3,3,4] 12 0x1ff507074fcfe74fdff0000fef1005474fcfe74fdff0000dcfed500fed100ff5474fcfe74fdff0000dcfed5000cc6c500c2c100ffc0feffc4fe0cfe8500fffefefeff00ffc1ffd1f1f510b5907da580a1a1eda000b1b1fdb0000010b5907da580a1a1eda000b1b1fdb000000010b5907fa5dfa1a1eda000b1b1fdb0000010b5907fa5dfa1a1eda000b1b1fdb000000000ff00f1b5ff0095ff0085ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_745 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 4 [2,2,3,3] 16 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 3 [2,2,3,3] 16 ?_
    exact (allCons b8_746 (allCons b8_756 (allCons (checkQ [2,3,3,3,3,3,4,4] 3 [2,2,3,3,5] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 3 [2,2,3,3,6] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 3 [2,2,3,3,7] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 3 [2,2,3,3,8] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 3 [2,2,3,3,9] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 3 [2,2,3,3,10] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 3 [2,2,3,3,11] 5 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 3 [2,2,3,3,12] 4 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 3 [2,2,3,3,13] 3 0x1 rfl (by decide +kernel)) allNil)))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_744 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 5 [2,2,3] 19 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 4 [2,2,3] 19 ?_
    exact (allCons b8_745 (allCons (checkQ [2,3,3,3,3,3,4,4] 4 [2,2,3,4] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 4 [2,2,3,5] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 4 [2,2,3,6] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 4 [2,2,3,7] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 4 [2,2,3,8] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 4 [2,2,3,9] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 4 [2,2,3,10] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 4 [2,2,3,11] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 4 [2,2,3,12] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 4 [2,2,3,13] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 4 [2,2,3,14] 5 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 4 [2,2,3,15] 4 0x1 rfl (by decide +kernel)) allNil)))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_742 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 6 [2,2] 22 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 5 [2,2] 22 ?_
    exact (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,2] 20 0x1 rfl (by decide +kernel)) (allCons b8_744 (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,4] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,5] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,6] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,7] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,8] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,9] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,10] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,11] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,12] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,13] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,14] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,15] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,16] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [2,2,17] 5 0x1 rfl (by decide +kernel)) allNil))))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_792 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 6 [2,3] 21 = false :=
  checkQ [2,3,3,3,3,3,4,4] 6 [2,3] 21 0x1fffffec2ff00feffc2fe06ff00ff00fffffefeff00fe82ffffffffb0ffb3009300830000fffefefeff00fffefefeffffa0ffa300830000fe606266ee66ef0000e300e1e300e30000fe6266ee66ef0000e300fe66ee66ef00000ec700c300ffe1e300e300c30000fffefefeffffffe300c300ffffe300e3e3a70000ffc3e3e3a70087000000fffefefeffffffffffffa70000ffffffffa70087000000fefefefefefe0ec7c70f0000ffffc700c7c70f000000ffffffc70000ffffc700c7c70f00000000fffefeffffffc70000ffffc700ffc78f00000000fffefeffffffff87000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_740 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 7 [2] 24 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 6 [2] 24 ?_
    exact (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,1] 23 0x1 rfl (by decide +kernel)) (allCons b8_742 (allCons b8_792 (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,4] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,5] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,6] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,7] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,8] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,9] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,10] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,11] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,12] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,13] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,14] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,15] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,16] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,17] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [2,18] 6 0x1 rfl (by decide +kernel)) allNil))))))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_809 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 6 [3,1] 22 = false :=
  checkQ [2,3,3,3,3,3,4,4] 6 [3,1] 22 0x1fdfcc4ffc100fffcfffcff8100fffcfcffc100ffffffffff8100fffffcfcfffdc1e1e125ff0005ff0000ffffffffffffc1fde1a5ff0085ff0000ffffccff0500ffc0c5ff0005ff0000fffffcfffdfdc5ff0005ff0000ffffffffffc185ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_811 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 5 [3,2,2] 19 = false :=
  checkQ [2,3,3,3,3,3,4,4] 5 [3,2,2] 19 0x1fffffffffa0900c2ff517139f30019d30009c30000ffffffffffffffffff8300ffc1ffd1b1f139b1f3bbff000019ffd3b1f3bbff009bff000009830000ffffffc2ff612961ebff000009c30000ffffffffffffc1a1e129a1e3abff000009830000ffffffffffffffffffffc3e3e32bff000bff0000ffc1e12159bf01f7d9d9fe00216179792000a180a1e1f9f9a0000000bbdb21617b79fa00a180a1e1fbf9a00000ff00002159bf01f7d9d9fe00212179792000a180a1a1f9f9a00000002159bf01f7dbd9fe00212179792000a180a1a1f9f9a00000bfdfeff77979fe00a180a1a1f9f9a000000000bbdb21617b79fa00a180a1e1fbf9a00000ff0021db21217b79fa00a180a1a1fbf9a00000bfdfeff77b79fe00a180a1a1fbf9a0000000ff0000e1bbdb21617b79fa00a180a1e1fbf9a00000ff0021db21217b79fa00a180a1a1fbf9a00000bfdfeff77b79fe00a180a1a1fbf9a0000000ff00ff0000e1e1e16121019b0101db99be1aeef67a187e009a9aae0a6ee66a086e008a8a80ea88ee00b612e67672107600929280f290f600fa9800002121bbb9200041019b0101bb99bedeeef67a187e009a9aaece6ee66a086e008a8a80ea88ee00b6d6e67672107600929280f290f600fa9800004141dbd940006161fbf9600000ff0000e16121019b0101db99be1a6eae0ae66aec6e00f67afc7e009a9aae0a6ee66aec6e008a8a80ea88ee00b61266a602e662e466007672f47600929280f290f600fa9800002121bbb9200041019b0101bb99bede6eaecee66aec6e00f67afc7e009a9aaece6ee66aec6e008a8a80ea88ee00b6d666a6c6e662e466007672f47600929280f290f600fa9800004141dbd940006161fbf9600000ff00ff0000e1e16121019b0101db99be1a6eae0ae66aec6e00f67afc7e009a9aae0a6ee66aec6e008a8a80ea88ee00b61266a602e662e466007672f47600929280f290f600fa9800002121bbb9200041019b0101bb99bede6eaecee66aec6e00f67afc7e009a9aaece6ee66aec6e008a8a80ea88ee00b6d666a6c6e662e466007672f47600929280f290f600fa9800004141dbd940006161fbf9600000ff00ff00ff000029e1ebff00e1ebff002bff000009ffc3e3e32bff000bff000000ffffffffffffc1ffe129ffe3abff000009ffc3ffe3abff008bff000000ffffd8ca0900ffcaffc0cbff000bff0000c0c9c0cbff000009c0cbff000bff000000ffffffffffffffffc30bff0000ffffc9ffcbff000009ffffcbff000bff000000ffffffffffc109ffc38bff000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_812 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 5 [3,2,3] 18 = false :=
  checkQ [2,3,3,3,3,3,4,4] 5 [3,2,3] 18 0x1ffffffc4ffc100ffffc4ff0cff0500ffffc191d1b1f1b5f53dff00ff0095d5b5f53dff001dff00ff0005ff0000ffffffffffc100ffffffffffff83008100ffffffffffffc1a1e1e5edfd21bd019d858581dd3c0c0404fa7c7e009c8c848480fc0000a5a5a1fd20000000ff00ff00e52dff00ff0005ff0000ffffffffff8100ff6064ecfe64edff0000fee1e5edff00ff00e5edff00edff00ff0000ff64ecfe64edff00000cfec5652dff000dff0000fffefec300c1e1e5ff00c5ff00e1e5ed6d2d0d9d8d0101dd0c9c9c8c04949484bb106bab4b8bcf42cb40420062eb6062007272707200909080f2f0f200f4f60008989888b71067a74787cfc742404200e7626062007272707200909080f2f0f200f8fa00fc0000ad2121bd20004d0d9d8d0101bd0c9c9c8c04949484bbdb6babcb62eb6062007272707200909080f2f0f200f4f60008989888b7d767a7c7e7626062007272707200909080f2f0f200f8fa00fc0000cd4141dd4000ed6161fd6000006d2ddf212121bdfe004d0d9d0101fbbdfe00414141dd4000616161fd60000000ed6d2ddf212121bdfe004dbf414141dd4000616161fd6000000000e700e300e5ed6d2d0d9d8d0501dd0c9c9c8c0408989888b71067a74787cfc742404200e7626062007372707200909080f2f0f200f8fa00fc0000ad2521bd20004d0d9d8d0501bd0c9c9c8c0408989888b7d767a7c7e7626062007372707200909080f2f0f200f8fa00fc0000cd4541dd4c0c9c8c040898988810d7672787afa723202200c7e7636062007373707200909080f3f0f200f8fa00bcbc00dccc4440dc0000ed6561fd6c204c7f9ceff7fbbcbc00cc4440dcdc00ec6460fc0000006d2ddf252521bdfe004d0d9d0505fbbdfe00454541dd4c0c9c0404fabcbe00dc444440dc0000656561fd6c204c7f9ceff7fbbcbe00444440dcde00646460fc00000000ed6d2ddf252521bdfe004dbf454541dd4cbede444440dc0000656561fd6c204cbe444440dcde00646460fc0000000000e7002de700e300c5652de7000dc700c30000fffefefefeffc1e1e5edfd3d0d9d0101fbddfe002121217d2000bd80a1a1a1fda0000000ff00ff00ff00e1e5edfd3d0d9d0505fbddfe002525217d2000bd80a5a5a1fda0000000ef00e700e52de7e7af0000ffe3e7e7af000000ffc5a5e52de7e7af00000d8700ffc3ffe3a70087000000ffffffffffffffffe5ff00c5ff00ffffe5ff00a5ffffa7000085ffffffffa70087000000fffefffe0cfec5c50dff0000fffefeffc3ffc70f000000c5ff00c5ff00c5ff00c5ffc70000c5c50dffc70f0000ffffc700ffc70f00000000fffefefeffffc5ffc70000ffc50dffc78f0000ffffc700ffc78f00000000ffffffffffffc5ff0085ffff87000000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_810 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 6 [3,2] 21 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 5 [3,2] 21 ?_
    exact (allCons b8_811 (allCons b8_812 (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [3,2,4] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [3,2,5] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [3,2,6] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [3,2,7] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [3,2,8] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [3,2,9] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [3,2,10] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [3,2,11] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [3,2,12] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [3,2,13] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [3,2,14] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [3,2,15] 6 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 5 [3,2,16] 5 0x1 rfl (by decide +kernel)) allNil)))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_826 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 6 [3,3] 20 = false :=
  checkQ [2,3,3,3,3,3,4,4] 6 [3,3] 20 0x1ffffffffffffff868300ffff91ffb1ffb3009300830000ffffffbe8100ffffffffffffffa1ffa300830000ffffffff8100fffefefeffffe1e300c300a1e1e300a3e3a7e72f000000ffc3a3e3a7e72f000007000000fffefefeffffffe300c300ffa300ffe300a300830000ffffffffffffbfffa300830000fefefe0ec70f0000c3c700c70f000000c1c3c70000c3c700c70f00000000fffefeffffc300ffc3ffc70f00000000fffefeffffffc70000ffffc70087000000ffffffffff830000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_808 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 7 [3] 23 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 6 [3] 23 ?_
    exact (allCons b8_809 (allCons b8_810 (allCons b8_826 (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,4] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,5] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,6] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,7] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,8] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,9] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,10] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,11] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,12] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,13] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,14] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,15] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,16] 7 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 6 [3,17] 6 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_841 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 7 [4] 22 = false :=
  checkQ [2,3,3,3,3,3,4,4] 7 [4] 22 0x1ffffffffffffffa1ffa3ffa70000ffffa3ffa70087000000ffffffffffffbfffa300830000fffefeffffffc70000ffffc700ffc70f00000000fffefeffffffc70000ffffc70087000000ffffffffffffff87000000ffffffffffffffe1e5ff00c5ff00a1e1e5ff00a5e5aded3dff00ff00ff00ffc5a5e5aded3dff00ff000dff00ff0000ffffffffffffffffe5ff00c5ff00ffffe5ff00a5ffffa7000085ffffffffa70087000000ffff0cfe45cdddff00ff0000fffeffc70000c1c5cdff00ff00c5cdff00cd1dcf00c700ffc7000000fffefefeffffc5ffc70000ffc5ffcd1d8f00ffc78f0000ffffc700ffc78f00000000ffffffffffffffcdff00ff00ffffcdff008dffff8f0000ffffffff8f00000000ffffffc2ff61e9f9f9ff0000eb0039eb00e300ff6939eb0019cb00c30000ffffffffffffc1ffe1a1e939ebebbbff0000ffe3ebebbbff00ff0000ffc9a9e939ebebbbff0000198b00ffc3ffe3abff008bff000000ffffffffffffffffc30bff0000ffffc9ffcbff0000ffc919ffcb1bff0000ffffcbff00ffcb1bff00ff000000ffffffffffffc9ffcbff0000ffc919ffcb9bff0000ffffcbff00ffcb9bff00ff000000fffcfcfffd61e5ff00c5ff0000ffffffffffffc1fde1a5ff0085ff0000fffffcfffdfdc5ff00fdc50dff00ff0000ffffffffffffc5ff00ffc58dff00ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_842 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 7 [5] 21 = false :=
  checkQ [2,3,3,3,3,3,4,4] 7 [5] 21 0x1ffffffffffffffff87000000ffffffffff830000ffffffffffffc5ff00ffc50dff00ff0000ffffffffffffc5ff0085ffff87000000ffffc2ffff19cb00c30000ffffffffffc1ffc9198b00ffc38bff000000fffcfffdc5ff0000ffffffffffc185ff0000 rfl (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_738 : enumSuffix (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 8 [] 26 = false :=
  by
    refine suffix_false_of_span (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 7 [] 26 ?_
    exact (allCons b8_739 (allCons b8_740 (allCons b8_808 (allCons b8_841 (allCons b8_842 (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [6] 20 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [7] 19 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [8] 18 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [9] 17 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [10] 16 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [11] 15 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [12] 14 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [13] 13 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [14] 12 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [15] 11 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [16] 10 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [17] 9 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [18] 8 0x1 rfl (by decide +kernel)) (allCons (checkQ [2,3,3,3,3,3,4,4] 7 [19] 7 0x1 rfl (by decide +kernel)) allNil)))))))))))))))))))

def b8_737 : enumPrefix 26 (keep 8) (residual 8) 0 [2,3,3,3,3,3,4,4] 0 4 = false :=
  enumPrefix_zero_false_of_suffix 26 (keep 8) (residual 8) [2,3,3,3,3,3,4,4] 0 4 b8_738

def b8_736 : enumPrefix 26 (keep 8) (residual 8) 1 [2,3,3,3,3,3,4] 4 4 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 0 [2,3,3,3,3,3,4] 4 4 ?_
    exact (allCons b8_737 allNil)

def b8_694 : enumPrefix 26 (keep 8) (residual 8) 2 [2,3,3,3,3,3] 8 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 1 [2,3,3,3,3,3] 8 3 ?_
    exact (allCons b8_695 (allCons b8_736 allNil))

def b8_693 : enumPrefix 26 (keep 8) (residual 8) 3 [2,3,3,3,3] 11 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 2 [2,3,3,3,3] 11 3 ?_
    exact (allCons b8_694 allNil)

def b8_692 : enumPrefix 26 (keep 8) (residual 8) 4 [2,3,3,3] 14 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 3 [2,3,3,3] 14 3 ?_
    exact (allCons b8_693 allNil)

def b8_691 : enumPrefix 26 (keep 8) (residual 8) 5 [2,3,3] 17 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 4 [2,3,3] 17 3 ?_
    exact (allCons b8_692 allNil)

def b8_690 : enumPrefix 26 (keep 8) (residual 8) 6 [2,3] 20 3 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 5 [2,3] 20 3 ?_
    exact (allCons b8_691 allNil)

def b8_218 : enumPrefix 26 (keep 8) (residual 8) 7 [2] 23 2 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 6 [2] 23 2 ?_
    exact (allCons b8_219 (allCons b8_690 allNil))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
def b8_857 : enumPrefix 26 (keep 8) (residual 8) 7 [3] 22 3 = false :=
  checkP 7 [3] 22 3 0x1ffffffc0c1c3c7000000ffc1c3c70000ffc3c70087000000ffffff87000000ffa0e0e2e6ff00ff00a2e2e6ff00a6ff00ff00ffa2e2e6ff00a6ff0086ff00ff00ffc6ff00ff00c6ff00c6ff00ff00ffc2c6ff0086ff00ff00ffc6ff00ff00c6ff00c6ffc70000ffffc7000000ffc6ff00c6ffc7000086ffffc700870000ffffffc70000ffffc70087000000ffffff8eff8f0000ffff8f000000ffffff8f00000000ffffe0e0ece0edff0000e0e0edff00ff0000a4ffe0e5ff00a5ff000084ffffe0e5ff00a5ff0085ff0000ffc0c0ccc0cdff0000c0c0cdff00ff000084ffc0c5ff0085ff0000ffffffccffcdff0000ffffcdff00ff0000ffffccffcdff00008cffffcdff008dff0000ffffffcdff00ff00ffffcdff008dff00ff0000ffff8cff8dff0000ffff8dff00ff0000fffee0e2ff00a2ff0082ff00ffc0c0c6ff00ff0082ff00fffefec6ff00ff00fffec6ff0086ff00ff00ffff86ff00ff00 rfl (by decide +kernel)

def b8_1 : enumPrefix 26 (keep 8) (residual 8) 8 [] 25 1 = false :=
  by
    refine prefix_false_of_span 26 (keep 8) (residual 8) 7 [] 25 1 ?_
    exact (allCons b8_2 (allCons b8_218 (allCons b8_857 allNil)))

def calc8 : enumerate 8 25 26 (keep 8) (residual 8) = false := b8_1
end A337
end

theorem OMA.solution : type_of% @OMA.S_oeis_a337300.main := by
  apply A337.certifyRead
  intro n hn h8
  interval_cases n
  · exact A337.calc4
  · exact A337.calc5
  · exact A337.calc6
  · exact A337.calc7
  · exact A337.calc8
