import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1
import Mathlib
/-!
Packed certificate arithmetic adapted from W22Vega13 in
proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.lean
(open-math-agents, Apache-2.0, revision db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23).
The witness normalization, mixture rule and half-selector decoder below
also handle variable mass; no hypotheses of the sibling step are used.
-/
namespace H1Mix.AffineSelectors
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def line (A : V → V → ℤ) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, (A i j : ℝ) * w j
noncomputable def energy (R : V → V → Prop) [DecidableRel R] (s : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then s i * s j else 0
theorem energy_div (R : V → V → Prop) [DecidableRel R] (L : V → ℝ) (D : ℝ) :
    energy R (fun i => L i / D) = energy R L / D ^ 2 := by
  unfold energy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, div_mul_div_comm, pow_two]
  · simp only [if_neg h, zero_div]
end H1Mix.AffineSelectors
namespace H1Mix.PackedRadix
abbrev Coeff (n : ℕ) := Fin n → ℤ
def pack (base : ℤ) : {n : ℕ} → Coeff n → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + base * pack base (fun i => f i.succ)
theorem pack_add (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i + g i) = pack base f + pack base g := by
  induction n with
  | zero => simp only [pack, add_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_zero (base : ℤ) (n : ℕ) : pack base (fun _ : Fin n => (0 : ℤ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, mul_zero, add_zero]
def checkGuards (base guard : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, value => decide (guard ≤ value % base) && checkGuards base guard n (value / base)
theorem checkGuards_sound (base guard : ℤ) {n : ℕ} (f : Coeff n)
    (hb : 0 < base) (hbound : ∀ i, 0 ≤ guard + f i ∧ guard + f i < base)
    (hc : checkGuards base guard n (pack base (fun i => guard + f i)) = true) :
    ∀ i, 0 ≤ f i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail : Coeff n := fun i => f i.succ
    let tv : ℤ := pack base (fun i => guard + tail i)
    change (decide (guard ≤ (guard + f 0 + base * tv) % base) &&
      checkGuards base guard n ((guard + f 0 + base * tv) / base)) = true at hc
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : 0 ≤ f 0 := by
      have hh' := of_decide_eq_true hhead
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hbound 0).1 (hbound 0).2] at hh'
      linarith
    have hq : (guard + f 0 + base * tv) / base = tv := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt hb),
        Int.ediv_eq_zero_of_lt (hbound 0).1 (hbound 0).2, zero_add]
    rw [hq] at htail
    have htail' : ∀ i, 0 ≤ tail i := ih tail (fun i => hbound i.succ) htail
    exact Fin.cases hh (fun i => htail' i)
end H1Mix.PackedRadix
namespace H1Mix.QuadraticCertificate
open scoped BigOperators
abbrev Linear (n : ℕ) := Fin n → ℤ
abbrev Quadratic (n : ℕ) := Fin n → Fin n → ℤ
noncomputable def evalLinear {n : ℕ} (l : Linear n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (l i : ℝ) * x i
noncomputable def eval {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (q i j : ℝ) * x i * x j
def add {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j + r i j
def sub {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j - r i j
def scale {n : ℕ} (a : ℕ) (q : Quadratic n) : Quadratic n := fun i j => (a : ℤ) * q i j
def transpose {n : ℕ} (q : Quadratic n) : Quadratic n := fun i j => q j i
def outer {n : ℕ} (l m : Linear n) : Quadratic n := fun i j => l i * m j
theorem eval_add {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (add q r) x = eval q x + eval r x := by
  simp only [eval, add, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_sub {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (sub q r) x = eval q x - eval r x := by
  simp only [eval, sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_scale {n : ℕ} (a : ℕ) (q : Quadratic n) (x : Fin n → ℝ) :
    eval (scale a q) x = (a : ℝ) * eval q x := by
  simp only [eval, scale, Int.cast_mul, Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem eval_transpose {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) :
    eval (transpose q) x = eval q x := by
  unfold eval transpose
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem eval_outer {n : ℕ} (l m : Linear n) (x : Fin n → ℝ) :
    eval (outer l m) x = evalLinear l x * evalLinear m x := by
  calc
    _ = ∑ i, ∑ j, ((l i : ℝ) * x i) * ((m j : ℝ) * x j) := by
      unfold eval outer
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul]
      ring
    _ = _ := by
      unfold evalLinear
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
theorem eval_nonneg_of_coefficients {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ eval q x := by
  unfold eval
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (Int.cast_nonneg (hq i j)) (hx i)) (hx j)
theorem eval_nonneg_of_symmetric_coefficients {n : ℕ}
    (q : Quadratic n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : ∀ i j, i ≤ j → 0 ≤ q i j + q j i) : 0 ≤ eval q x := by
  have hall (i j : Fin n) : 0 ≤ q i j + q j i := by
    by_cases hij : i ≤ j
    · exact hq i j hij
    · simpa only [add_comm] using hq j i (le_of_not_ge hij)
  have hs := eval_nonneg_of_coefficients (add q (transpose q)) x hx hall
  rw [eval_add, eval_transpose] at hs
  linarith
def combination {n : ℕ} (terms : List (ℕ × Quadratic n)) : Quadratic n :=
  fun i j => (terms.map fun t => (t.1 : ℤ) * t.2 i j).sum
theorem combination_cons {n : ℕ} (t : ℕ × Quadratic n)
    (terms : List (ℕ × Quadratic n)) :
    combination (t :: terms) = add (scale t.1 t.2) (combination terms) := by
  funext i j
  simp only [combination, List.map_cons, List.sum_cons, add, scale]
theorem eval_combination {n : ℕ} (terms : List (ℕ × Quadratic n)) (x : Fin n → ℝ) :
    eval (combination terms) x = (terms.map fun t => (t.1 : ℝ) * eval t.2 x).sum := by
  induction terms with
  | nil =>
    simp only [combination, List.map_nil, List.sum_nil, eval, Int.cast_zero,
      zero_mul, Finset.sum_const_zero]
  | cons t terms ih =>
    rw [combination_cons, eval_add, eval_scale, ih]
    simp only [List.map_cons, List.sum_cons]
theorem eval_combination_nonneg {n : ℕ} (terms : List (ℕ × Quadratic n))
    (x : Fin n → ℝ) (ht : ∀ t ∈ terms, 0 ≤ eval t.2 x) :
    0 ≤ eval (combination terms) x := by
  rw [eval_combination]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg t.1) (ht t ht')
abbrev ProductTerm (m : ℕ) := ℕ × Fin m × Fin m
abbrev SquareTerm (n : ℕ) := ℕ × Linear n
def products {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer (forms t.2.1) (forms t.2.2)))
def squares {n : ℕ} (terms : List (SquareTerm n)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer t.2 t.2))
def generators {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Quadratic n :=
  add (add (products forms pt) (squares st)) (scale d density)
theorem eval_products_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) : 0 ≤ eval (products forms terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_nonneg (hf u.2.1) (hf u.2.2)
theorem eval_squares_nonneg {n : ℕ} (terms : List (SquareTerm n))
    (x : Fin n → ℝ) : 0 ≤ eval (squares terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_self_nonneg _
theorem eval_generators_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) (hd : 0 ≤ eval density x) :
    0 ≤ eval (generators forms pt st d density) x := by
  rw [generators, eval_add, eval_add, eval_scale]
  exact add_nonneg (add_nonneg (eval_products_nonneg forms pt x hf)
    (eval_squares_nonneg st x)) (mul_nonneg (Nat.cast_nonneg d) hd)
end H1Mix.QuadraticCertificate
namespace H1Mix.AffineEnergy
open scoped BigOperators
open H1Mix.QuadraticCertificate
open H1Mix.AffineSelectors
def sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n) : Quadratic n :=
  fun i j => ∑ k ∈ s, f k i j
theorem eval_sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n)
    (x : Fin n → ℝ) : eval (sumMatrices s f) x = ∑ k ∈ s, eval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sumMatrices, Finset.sum_empty, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have hi : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [hi, eval_add, ih, Finset.sum_insert hk]
def pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (A : Quadratic n) :
    Quadratic n :=
  sumMatrices Finset.univ (fun i => sumMatrices Finset.univ (fun j =>
    if R i j then outer (A i) (A j) else (fun _ _ => 0)))
theorem eval_pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (A : Quadratic n) (x : Fin n → ℝ) : eval (pullback R A) x = energy R (line A x) := by
  unfold pullback energy
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, eval_outer, line, evalLinear]
  · simp only [if_neg h, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
end H1Mix.AffineEnergy
namespace H1Mix
def z13 (f : Fin 13 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12
theorem z13_eq (f : Fin 13 → ℤ) : z13 f = ∑ i, f i := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, z13, ← add_assoc]
  rfl
end H1Mix

namespace H1Mix.AffineCoeffBound
open scoped BigOperators
open QuadraticCertificate AffineEnergy
abbrev Cap (q : Quadratic 13) (b : ℤ) := ∀ i j, |q i j| ≤ b
def linNorm (l : Linear 13) : ℤ := z13 fun i => |l i|
def matNorm (A : Quadratic 13) : ℤ := z13 fun i => linNorm (A i)
theorem norm_nonneg (l : Linear 13) : 0 ≤ linNorm l := by
  rw [linNorm, z13_eq]
  exact Finset.sum_nonneg fun i _ => abs_nonneg (l i)
theorem entry_le (l : Linear 13) (i : Fin 13) : |l i| ≤ linNorm l := by
  rw [linNorm, z13_eq]
  exact Finset.single_le_sum (fun k _ => abs_nonneg (l k)) (Finset.mem_univ i)
theorem cap_outer (l m : Linear 13) : Cap (outer l m) (linNorm l * linNorm m) := by
  intro i j
  rw [outer, abs_mul]
  exact mul_le_mul (entry_le l i) (entry_le m j) (abs_nonneg _) (norm_nonneg l)
theorem cap_add {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (add q r) (a+b) := fun i j => (abs_add_le _ _).trans (add_le_add (hq i j) (hr i j))
theorem cap_sub {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (sub q r) (a+b) := by
  intro i j
  change |q i j - r i j| ≤ a + b
  have h := abs_sub_le (q i j) 0 (r i j)
  simp only [sub_zero, zero_sub, abs_neg] at h
  exact h.trans (add_le_add (hq i j) (hr i j))
theorem cap_scale {b : ℤ} {q : Quadratic 13} (a : ℕ) (hq : Cap q b) :
    Cap (scale a q) ((a : ℤ)*b) := by
  intro i j
  unfold scale
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
  exact mul_le_mul_of_nonneg_left (hq i j) (Int.natCast_nonneg a)
theorem cap_sum {K : Type*} (s : Finset K) (f : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ k ∈ s, Cap (f k) (b k)) : Cap (sumMatrices s f) (∑ k ∈ s, b k) := by
  intro i j
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => h k hk i j)
theorem cap_pull (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Quadratic 13) :
    Cap (pullback R A) ((matNorm A)^2) := by
  have he : (matNorm A)^2 = ∑ i, ∑ j, linNorm (A i) * linNorm (A j) := by
    simp only [matNorm, z13_eq, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply cap_sum
  intro i _
  apply cap_sum
  intro j _
  by_cases h : R i j
  · simp only [if_pos h]
    exact cap_outer _ _
  · simp only [if_neg h]
    intro _ _
    simpa only [abs_zero] using mul_nonneg (norm_nonneg (A i)) (norm_nonneg (A j))
theorem cap_combination {K : Type*} (ts : List K) (a : K → ℕ) (q : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ t ∈ ts, Cap (q t) (b t)) :
    Cap (combination (ts.map fun v => (a v,q v))) ((ts.map fun v => (a v : ℤ)*b v).sum) := by
  induction ts with
  | nil => intro i j; simp only [List.map_nil, List.sum_nil, combination, abs_zero, le_refl]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, combination_cons]
    exact cap_add (cap_scale _ (h t List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem t hu))
def genBound {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (B : ℤ) : ℤ :=
  (pt.map (fun t => (t.1:ℤ)*(linNorm (forms t.2.1)*linNorm (forms t.2.2)))).sum +
  (st.map (fun t => (t.1:ℤ)*(linNorm t.2*linNorm t.2))).sum + (d:ℤ)*B
theorem cap_generators {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Quadratic 13) (B : ℤ) (hd : Cap density B) :
    Cap (generators forms pt st d density) (genBound forms pt st d B) := by
  apply cap_add _ (cap_scale d hd)
  apply cap_add
  · exact cap_combination pt Prod.fst (fun t => outer (forms t.2.1) (forms t.2.2))
      (fun t => linNorm (forms t.2.1) * linNorm (forms t.2.2)) (fun _ _ => cap_outer _ _)
  · exact cap_combination st Prod.fst (fun t => outer t.2 t.2)
      (fun t => linNorm t.2 * linNorm t.2) (fun _ _ => cap_outer _ _)
end H1Mix.AffineCoeffBound

namespace H1Mix.SidonPacking
open scoped BigOperators
abbrev Q := QuadraticCertificate.Quadratic 13
abbrev L := QuadraticCertificate.Linear 13
def mark : Fin 13 → ℕ := ![0, 7, 8, 17, 21, 36, 47, 63, 69, 81, 101, 104, 106]
theorem mark_le (i : Fin 13) : mark i ≤ 106 := by revert i; decide
def slot (i j : Fin 13) : Fin 213 :=
  ⟨mark i + mark j, by have hi := mark_le i; have hj := mark_le j; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem marks_sidon : ∀ i j a b : Fin 13,
    mark i + mark j = mark a + mark b → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  decide +kernel
theorem slot_eq_iff (i j a b : Fin 13) :
    slot i j = slot a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    exact marks_sidon i j a b (congrArg Fin.val h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Fin.ext
      exact Nat.add_comm _ _
def coefficients (q : Q) (k : Fin 213) : ℤ :=
  ∑ i, ∑ j, if k = slot i j then q i j else 0
def linearValue (base : ℤ) (l : L) : ℤ := z13 fun i => l i * base ^ mark i
def matrixValue (base : ℤ) (q : Q) : ℤ := ∑ i, ∑ j, q i j * base ^ (mark i + mark j)
theorem pack_single (base : ℤ) {n : ℕ} (k : Fin n) (v : ℤ) :
    PackedRadix.pack base (fun i => if i = k then v else 0) = v * base ^ k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [PackedRadix.pack, Fin.succ_ne_zero, ↓reduceIte,
        PackedRadix.pack_zero, mul_zero, add_zero, Fin.val_zero, pow_zero, mul_one]
    · have hz : (0 : Fin (n + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [PackedRadix.pack, if_neg hz, zero_add, Fin.succ_inj,
        ih, Fin.val_succ, pow_succ]
      ring
theorem pack_sum (base : ℤ) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → PackedRadix.Coeff n) :
    PackedRadix.pack base (fun i => ∑ a ∈ s, f a i) =
      ∑ a ∈ s, PackedRadix.pack base (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PackedRadix.pack_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [PackedRadix.pack_add, ih]
theorem pack_coefficients (base : ℤ) (q : Q) :
    PackedRadix.pack base (coefficients q) = matrixValue base q := by
  unfold coefficients matrixValue
  rw [pack_sum]
  simp_rw [pack_sum, pack_single]
  rfl
theorem matrixValue_outer (base : ℤ) (l m : L) :
    matrixValue base (QuadraticCertificate.outer l m) = linearValue base l * linearValue base m := by
  unfold matrixValue linearValue QuadraticCertificate.outer
  simp only [z13_eq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring
theorem pack_outer (base : ℤ) (l m : L) :
    PackedRadix.pack base (coefficients (QuadraticCertificate.outer l m)) =
      linearValue base l * linearValue base m := by
  rw [pack_coefficients, matrixValue_outer]
theorem coefficients_slot (q : Q) (i j : Fin 13) :
    coefficients q (slot i j) = if i = j then q i i else q i j + q j i := by
  by_cases hdiag : i = j
  · subst j
    have he (a b : Fin 13) :
        (if slot i i = slot a b then q a b else 0) =
          if a = i then (if b = i then q i i else 0) else 0 := by
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b; simp
        · simp [slot_eq_iff, hb, Ne.symm hb]
      · by_cases hb : b = i
        · subst b; simp [slot_eq_iff, ha, Ne.symm ha]
        · simp [slot_eq_iff, ha, Ne.symm ha, Ne.symm hb]
    unfold coefficients
    simp_rw [he]
    simp
  · have he (a b : Fin 13) :
        (if slot i j = slot a b then q a b else 0) =
          (if a = i then (if b = j then q i j else 0) else 0) +
          (if a = j then (if b = i then q j i else 0) else 0) := by
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [slot_eq_iff, eq_comm]
    unfold coefficients
    simp_rw [he, Finset.sum_add_distrib]
    simp [hdiag]
end H1Mix.SidonPacking

namespace H1Mix.AffinePackedValue
open scoped BigOperators
open QuadraticCertificate AffineEnergy SidonPacking
theorem mv_add (base : ℤ) (q r : Q) :
    matrixValue base (add q r) = matrixValue base q + matrixValue base r := by
  simp only [matrixValue, add, add_mul, Finset.sum_add_distrib]
theorem mv_sub (base : ℤ) (q r : Q) :
    matrixValue base (sub q r) = matrixValue base q - matrixValue base r := by
  simp only [matrixValue, sub, sub_mul, Finset.sum_sub_distrib]
theorem mv_scale (base : ℤ) (a : ℕ) (q : Q) :
    matrixValue base (scale a q) = (a : ℤ) * matrixValue base q := by
  simp only [matrixValue, scale, mul_assoc, Finset.mul_sum]
theorem mv_sum {K : Type*} (base : ℤ) (s : Finset K) (f : K → Q) :
    matrixValue base (sumMatrices s f) = ∑ k ∈ s, matrixValue base (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [matrixValue, sumMatrices, Finset.sum_empty, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have he : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [he, mv_add, ih, Finset.sum_insert hk]
def policyVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) : ℤ :=
  z13 fun i => z13 fun j => if R i j then linearValue base (A i) * linearValue base (A j) else 0
theorem mv_pull (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) :
    matrixValue base (pullback R A) = policyVal base R A := by
  unfold pullback policyVal
  simp only [z13_eq]
  rw [mv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mv_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, matrixValue_outer]
  · simp only [if_neg h, matrixValue, zero_mul, Finset.sum_const_zero]
theorem mv_combination (base : ℤ) (ts : List (ℕ × Q)) :
    matrixValue base (combination ts) = (ts.map (fun t => (t.1 : ℤ) * matrixValue base t.2)).sum := by
  induction ts with
  | nil => simp only [combination, matrixValue, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    rw [combination_cons, mv_add, mv_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def genVal {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (pt.map (fun t => (t.1 : ℤ) * (linearValue base (forms t.2.1) * linearValue base (forms t.2.2)))).sum +
  (st.map (fun t => (t.1 : ℤ) * (linearValue base t.2 * linearValue base t.2))).sum +
  (d : ℤ) * densityValue
theorem mv_generators {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Q) :
    matrixValue base (generators forms pt st d density) =
      genVal base forms pt st d (matrixValue base density) := by
  simp only [generators, products, squares, genVal, mv_add, mv_scale, mv_combination,
    List.map_map, Function.comp_def, matrixValue_outer]
end H1Mix.AffinePackedValue

namespace H1Mix.PackedGuardMask
def mask (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ bits + 2 ^ (bits + 1) * mask bits n
theorem guard_lt_base (bits : ℕ) : (2 : ℕ) ^ bits < 2 ^ (bits + 1) := by
  have h : 0 < (2 : ℕ) ^ bits := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega
theorem mask_mod (bits n : ℕ) : mask bits (n + 1) % 2 ^ (bits + 1) = 2 ^ bits := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (guard_lt_base bits)]
theorem mask_div (bits n : ℕ) : mask bits (n + 1) / 2 ^ (bits + 1) = mask bits n := by
  rw [mask, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (guard_lt_base bits), Nat.zero_add]
theorem mask_implies_guards (bits n value : ℕ)
    (hm : value &&& mask bits n = mask bits n) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ)
      n (value : ℤ) = true := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih =>
    have head := congrArg (fun z : ℕ => z % 2 ^ (bits + 1)) hm
    change (value &&& mask bits (n + 1)) % 2 ^ (bits + 1) =
      mask bits (n + 1) % 2 ^ (bits + 1) at head
    rw [Nat.and_mod_two_pow, mask_mod] at head
    have hhead : 2 ^ bits ≤ value % 2 ^ (bits + 1) := by
      rw [← head]
      exact Nat.and_le_left
    have tail := congrArg (fun z : ℕ => z >>> (bits + 1)) hm
    change (value &&& mask bits (n + 1)) >>> (bits + 1) =
      mask bits (n + 1) >>> (bits + 1) at tail
    rw [Nat.shiftRight_and_distrib] at tail
    simp only [Nat.shiftRight_eq_div_pow, mask_div] at tail
    have ht := ih (value / 2 ^ (bits + 1)) tail
    rw [PackedRadix.checkGuards]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact_mod_cast hhead
    · simpa only [Int.natCast_ediv] using ht
def check (bits n : ℕ) (value : ℤ) : Bool :=
  decide (0 ≤ value) && decide (value.toNat &&& mask bits n = mask bits n)
theorem check_sound (bits n : ℕ) (value : ℤ) (hc : check bits n value = true) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ) n value = true := by
  obtain ⟨hv', hm'⟩ := Bool.and_eq_true_iff.mp hc
  have hv : 0 ≤ value := of_decide_eq_true hv'
  have hm : value.toNat &&& mask bits n = mask bits n := of_decide_eq_true hm'
  have h := mask_implies_guards bits n value.toNat hm
  rwa [Int.toNat_of_nonneg hv] at h
end H1Mix.PackedGuardMask

namespace H1Mix.FastPacked
def guard (bits : ℕ) : ℤ := ((2 : ℕ) ^ bits : ℕ)
def base (bits : ℕ) : ℤ := ((2 : ℕ) ^ (bits + 1) : ℕ)
end H1Mix.FastPacked
namespace H1Mix.SidonResidual
open SidonPacking
theorem coefficient_bounds (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M) (k : Fin 213) :
    -(2*M) ≤ coefficients q k ∧ coefficients q k ≤ 2*M := by
  by_cases h : ∃ (i j : Fin 13), k = slot i j
  · obtain ⟨i, j, rfl⟩ := h
    rw [coefficients_slot]
    by_cases hdiag : i = j
    · subst j
      simp only [if_true]
      have hb := hEntries i i
      omega
    · simp only [if_neg hdiag]
      have hb := hEntries i j
      have hb' := hEntries j i
      omega
  · have empty (i j : Fin 13) : k ≠ slot i j := fun he => h ⟨i, j, he⟩
    simp only [coefficients, if_neg (empty _ _), Finset.sum_const_zero]
    omega
theorem pack_constant_guard (bits n : ℕ) :
    PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) =
      (PackedGuardMask.mask bits n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change FastPacked.guard bits + FastPacked.base bits *
      PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) = _
    rw [ih, PackedGuardMask.mask]
    simp only [Nat.cast_add, Nat.cast_mul, FastPacked.guard, FastPacked.base]
def maskedValue (bits : ℕ) (q : Q) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) + matrixValue (FastPacked.base bits) q
theorem eval_nonneg_of_mask (bits : ℕ) (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M)
    (hGuard : 2*M < FastPacked.guard bits)
    (hMask : PackedGuardMask.check bits 213 (maskedValue bits q) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ QuadraticCertificate.eval q x := by
  have hb : FastPacked.base bits = 2 * FastPacked.guard bits := by
    simp only [FastPacked.base, FastPacked.guard, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbase : 0 < FastPacked.base bits := by rw [hb]; omega
  have he : PackedRadix.pack (FastPacked.base bits)
      (fun k => FastPacked.guard bits + coefficients q k) = maskedValue bits q := by
    calc
      _ = PackedRadix.pack (FastPacked.base bits) (fun _ : Fin 213 => FastPacked.guard bits) +
          PackedRadix.pack (FastPacked.base bits) (coefficients q) :=
        PackedRadix.pack_add _ _ _
      _ = _ := by rw [pack_constant_guard, pack_coefficients]; rfl
  have hc := PackedGuardMask.check_sound bits 213 (maskedValue bits q) hMask
  have hn := PackedRadix.checkGuards_sound (FastPacked.base bits) (FastPacked.guard bits)
    (coefficients q) hbase (fun k => by
      have hu := coefficient_bounds M q hM hEntries k
      omega) (by rw [he]; exact hc)
  apply QuadraticCertificate.eval_nonneg_of_symmetric_coefficients q x hx
  intro i j _
  have hpos := hn (slot i j)
  rw [coefficients_slot] at hpos
  by_cases h : i = j
  · subst j
    simp only [if_true] at hpos
    omega
  · simpa only [if_neg h] using hpos
end H1Mix.SidonResidual



/- Verification of variable-mass mixtures over a common cone. -/

namespace H1Mix
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking
abbrev V := Fin 13
variable {m : ℕ}
structure Imp (m : ℕ) where
  den : ℕ := 1
  terms : List (ℕ × Fin m) := []
def lin (f : Fin m → L) (ts : List (ℕ × Fin m)) : L :=
  fun i => (ts.map fun t => (t.1 : ℤ) * f t.2 i).sum
def Imp.check (c : Imp m) (f : Fin m → L) (goal : L) : Bool :=
  decide (0 < c.den ∧ ∀ i, lin f c.terms i ≤ (c.den : ℤ) * goal i)
theorem lin_pos (f : Fin m → L) (ts : List (ℕ × Fin m)) (x : V → ℝ)
    (hf : ∀ j, 0 ≤ evalLinear (f j) x) : 0 ≤ evalLinear (lin f ts) x := by
  induction ts with
  | nil => simp [lin, evalLinear]
  | cons t ts ih =>
    have e : evalLinear (lin f (t::ts)) x =
        (t.1 : ℝ) * evalLinear (f t.2) x + evalLinear (lin f ts) x := by
      simp only [lin, evalLinear, List.map_cons, List.sum_cons, Int.cast_add,
        Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    rw [e]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf _)) ih
theorem Imp.sound {c : Imp m} {f : Fin m → L} {goal : L} {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : c.check f goal = true) : 0 ≤ evalLinear goal x := by
  obtain ⟨hd, h⟩ := of_decide_eq_true hc
  apply nonneg_of_mul_nonneg_right _ (show 0 < (c.den : ℝ) from Nat.cast_pos.mpr hd)
  apply (lin_pos f c.terms x hf).trans
  simp only [evalLinear, Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (hx i)
def total (A : Q) : L := fun j => 2 * (z13 fun i => A i j)
theorem total_eval (A : Q) (x : V → ℝ) : evalLinear (total A) x = 2 * (∑ i, line A x i) := by
  simp only [total, z13_eq, evalLinear, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, mul_assoc, ← Finset.mul_sum]
  simp only [line, Finset.sum_mul]
  rw [Finset.sum_comm]
structure Policy (m : ℕ) where
  weight : ℕ
  den : ℕ
  A : Q
  mass : Imp m
  lo : V → Imp m
  hi : V → Imp m
def Policy.check (p : Policy m) (f : Fin m → L) : Bool :=
  decide (0 < p.weight ∧ 0 < p.den ∧
    p.mass.check f (fun i => total p.A i - p.den) = true ∧
    ∀ i, (p.lo i).check f (p.A i) = true ∧
      (p.hi i).check f (fun j => (if i = j then (p.den : ℤ) else 0) - p.A i j) = true)

variable (R : V → V → Prop) [DecidableRel R]
def gap (A : Q) : Q := sub (outer (total A) (total A)) (scale 25 (pullback R A))
def Goal (x : V → ℝ) := ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
    25 * energy R s ≤ 1
theorem good_policy (p : Policy m) (f : Fin m → L) (x : V → ℝ) (hs : ∑ i, x i = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : p.check f = true) (hg : 0 ≤ eval (gap R p.A) x) : Goal R x := by
  obtain ⟨_, hd, hm, hl⟩ := of_decide_eq_true hc
  let D := 2 * ∑ i, line p.A x i
  have hde : (p.den : ℝ) ≤ D := by
    have h := Imp.sound hx hf hm
    rw [← sub_nonneg]
    unfold D
    rw [← total_eval]
    simpa only [evalLinear, Int.cast_sub, Int.cast_natCast, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_one] using h
  have hd0 : 0 < D := (Nat.cast_pos.mpr hd).trans_le hde
  refine ⟨fun i => line p.A x i / D, fun i => ⟨div_nonneg (Imp.sound hx hf (hl i).1) hd0.le, ?_⟩, ?_, ?_⟩
  · apply (div_le_iff₀ hd0).mpr
    rw [mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right hde (hx i))
    have hi := Imp.sound hx hf (hl i).2
    rw [← sub_nonneg]
    simpa [evalLinear, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, ite_mul, line] using hi
  · rw [← Finset.sum_div, div_eq_iff hd0.ne']
    unfold D
    ring
  · rw [energy_div, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hd0), one_mul]
    simpa only [gap, eval_sub, eval_outer, total_eval, eval_scale, eval_pullback, Nat.cast_ofNat,
      sub_nonneg, D, sq] using hg

theorem sum_nonpos (s : List ℝ) (h : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s with
  | nil => exact le_rfl
  | cons t ts ih =>
    rw [List.sum_cons]
    exact add_nonpos (h t List.mem_cons_self) (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

end H1Mix


namespace H1Mix
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking
variable {m : ℕ}
variable (R : V → V → Prop) [DecidableRel R]
def gapBound (A : Q) : ℤ := linNorm (total A) * linNorm (total A) + 25*(matNorm A)^2
theorem cap_gap (A : Q) : Cap (gap R A) (gapBound A) := by
  simpa only [gap, gapBound, Nat.cast_ofNat] using
    cap_sub (cap_outer (total A) (total A)) (cap_scale 25 (cap_pull R A))
def gapVal (base : ℤ) (A : Q) : ℤ :=
  linearValue base (total A) * linearValue base (total A) - 25 * policyVal base R A
theorem mv_gap (base : ℤ) (A : Q) :
    matrixValue base (gap R A) = gapVal R base A := by
  simp only [gap, gapVal, mv_sub, mv_scale, mv_pull, matrixValue_outer, Nat.cast_ofNat]
def H (weight mask : ℕ) (pivot : V) (lo hi : Imp m) : Policy m :=
  ⟨weight,2,(fun i j =>
    if i = pivot then (if mask.testBit j.val then -1 else 1)
    else if i = j && mask.testBit i.val then 2 else 0),
    ⟨1,[]⟩,(fun i => if i = pivot then lo else ⟨1,[]⟩),
    (fun i => if i = pivot then hi else ⟨1,[]⟩)⟩
def N (weight mask : ℕ) (mass : Imp m) : Policy m :=
  ⟨weight,1,(fun i j => if i = j && mask.testBit i.val then 1 else 0),
    mass,(fun _ => ⟨1,[]⟩),(fun _ => ⟨1,[]⟩)⟩
end H1Mix
/- Keep the independent part of a support and shrink the other vertices.
The quadratic lower bound on the reciprocal works for all real parameters. -/
namespace H1Mix
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking Finset
variable (R : V → V → Prop) [DecidableRel R]

theorem chooseRates (a m e t : ℝ) (hm : 1 / 2 ≤ m)
    (hp : e ≤ 1 + (m-1/2)*(2*t-t^2*(1/2-a))) :
    ∃ b c : ℝ, (0 ≤ b ∧ b ≤ 1) ∧ (0 ≤ c ∧ c ≤ 1) ∧
      b*a+c*(m-a) = 1/2 ∧ c*e ≤ 1 := by
  by_cases ha : 1/2 ≤ a
  · have h : 0 < a := by linarith
    refine ⟨(1/2)/a, 0, ⟨by positivity, (div_le_iff₀ h).2 (by linarith)⟩,
      ⟨le_rfl,zero_le_one⟩, ?_, by norm_num⟩
    rw [div_mul_cancel₀ _ h.ne',zero_mul,add_zero]
  · have h : 0 < m-a := by linarith
    have r : 0 ≤ 1/2-a := by linarith
    refine ⟨1,(1/2-a)/(m-a),⟨zero_le_one, le_rfl⟩,
      ⟨div_nonneg r h.le,(div_le_iff₀ h).2 (by linarith)⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ h.ne']; ring
    · rw [div_mul_eq_mul_div, div_le_iff₀ h]
      have ht := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (1-t*(1/2-a)))
      linarith only [ht,mul_le_mul_of_nonneg_left hp r]

theorem fill (x y : V → ℝ) (P : V → Bool)
    (hi : ∀ i j, P i = true → P j = true → ¬ R i j)
    (hx : ∀ i, 0 ≤ y i ∧ y i ≤ x i) (hm : 1 / 2 ≤ ∑ i, y i) (t : ℝ)
    (hp : 25 * energy R y ≤ 1 + ((∑ i, y i)-1/2)*
      (2*t-t^2*(1/2-∑ i, if P i then y i else 0))) : Goal R x := by
  obtain ⟨b,c,hb,hc,h1,h2⟩ := chooseRates _ _ _ _ hm hp
  let f (i : V) := if P i then b else c
  have hf (i : V) : 0 ≤ f i ∧ f i ≤ 1 := by unfold f; split <;> assumption
  refine ⟨fun i => f i * y i, fun i => ⟨mul_nonneg (hf i).1 (hx i).1,
    (mul_le_of_le_one_left (hx i).1 (hf i).2).trans (hx i).2⟩, ?_, ?_⟩
  · rw [← h1, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold f
    cases h : P i <;> simp [h]
  · have he : energy R (fun i => f i * y i) ≤ c * energy R y := by
      simp only [energy,mul_sum]
      apply sum_le_sum;intro i _
      apply sum_le_sum;intro j _
      by_cases hij : R i j
      · rw [if_pos hij,if_pos hij,mul_mul_mul_comm]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hx i).1 (hx j).1)
        by_cases hpi : P i = true
        · have hpj : P j ≠ true := fun h => hi i j hpi h hij
          rw [show f j = c by simp [f,hpj]]
          exact mul_le_of_le_one_left hc.1 (hf i).2
        · rw [show f i = c by simp [f,hpi]]
          exact mul_le_of_le_one_right hc.1 (hf j).2
      · simp only [if_neg hij, mul_zero, le_refl]
    linarith only [he,h2]
end H1Mix

/- An integer quadratic form, four times the proportional-fill margin. -/
namespace H1Mix.DProof
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking Finset
abbrev Bits := V → Bool
def part (T : Bits) : Q := fun i j => if i = j then (if T i then 1 else 0) else 0
def one : L := fun _ => 1
def surplus (T : Bits) : L := fun i => if T i then 1 else -1
def price (T P : Bits) (t : ℕ) : L := fun i =>
  4 * (t : ℤ) - (t : ℤ)^2 * (1-2*(if P i && T i then (1 : ℤ) else 0))
theorem ypart (T : Bits) (x : V → ℝ) (i : V) :
    line (part T) x i = if T i then x i else 0 := by
  by_cases h : T i = true <;> simp [line, part, h, ite_mul]
theorem one_ev (x : V → ℝ) (hs : ∑ i, x i = 1) : evalLinear one x = 1 := by
  simpa [one,evalLinear] using hs
theorem surplus_ev (T : Bits) (x : V → ℝ) (hs : ∑ i, x i = 1) :
    evalLinear (surplus T) x = 2*(∑ i, line (part T) x i)-1 := by
  unfold evalLinear
  conv_rhs => rhs; rw [← hs]
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [ypart];unfold surplus
  by_cases h : T i = true <;> simp [h]; ring
theorem price_ev (T P : Bits) (t : ℕ) (x : V → ℝ) (hs : ∑ i, x i = 1) :
    evalLinear (price T P t) x =
    4*(t:ℝ)-(t:ℝ)^2*(1-2*(∑ i, if P i then line (part T) x i else 0)) := by
  have h : (∑ i, ((price T P t i : ℤ) : ℝ) * x i) =
      (∑ i, (4*(t:ℝ)*x i - (t:ℝ)^2*(x i-2*(if P i then line (part T) x i else 0)))) := by
    apply sum_congr rfl; intro i _
    rw [ypart]
    by_cases u : T i = true <;> by_cases v : P i = true <;> simp [price,u,v] <;> ring
  unfold evalLinear
  rw [h,sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,← mul_sum,hs,mul_one]
variable (R : V → V → Prop) [DecidableRel R]
def delta (T P : Bits) (t : ℕ) : Q :=
  sub (add (scale 4 (outer one one)) (outer (surplus T) (price T P t)))
    (scale 100 (pullback R (part T)))
theorem valid {m : ℕ} (f : Fin m → L) (x : V → ℝ) (hs : ∑ i, x i = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (T P : Bits) (t : ℕ) (c : Imp m)
    (h : c.check f (surplus T) = true)
    (hi : ∀ i j, P i = true → P j = true → ¬ R i j)
    (hg : 0 ≤ eval (delta R T P t) x) : Goal R x := by
  have he := Imp.sound hx hf h
  rw [surplus_ev T x hs] at he
  apply fill R x (line (part T) x) P hi _ (by linarith only [he]) t
  · rw [delta,eval_sub,eval_add,eval_scale,eval_scale,eval_outer,eval_outer,eval_pullback,
      one_ev x hs,surplus_ev T x hs,price_ev T P t x hs] at hg
    push_cast at hg
    linarith only [hg]
  · intro i
    rw [ypart];split <;> simp [hx]
def db (T P : Bits) (t : ℕ) : ℤ :=
  (4*(linNorm one * linNorm one) + linNorm (surplus T)*linNorm (price T P t)) +
    100*(matNorm (part T))^2
def dv (base : ℤ) (T P : Bits) (t : ℕ) : ℤ :=
  4*(linearValue base one * linearValue base one)+
    linearValue base (surplus T)*linearValue base (price T P t) -
    100*policyVal base R (part T)
theorem cap_delta (T P : Bits) (t : ℕ) : Cap (delta R T P t) (db T P t) := by
  simpa only [db,delta,Nat.cast_ofNat] using
    cap_sub (cap_add (cap_scale 4 (cap_outer one one))
      (cap_outer (surplus T) (price T P t))) (cap_scale 100 (cap_pull R (part T)))
theorem mv_delta (base : ℤ) (T P : Bits) (t : ℕ) :
    matrixValue base (delta R T P t) = dv R base T P t := by
  simp only [delta,dv,mv_sub,mv_add,mv_scale,mv_pull,matrixValue_outer,Nat.cast_ofNat]
end H1Mix.DProof

/- Packed checker with proportional-fill (D), pivot (H), and normalization (Q) policies. -/
namespace H1Mix.DProof
open QuadraticCertificate AffineSelectors AffineEnergy AffinePackedValue AffineCoeffBound SidonPacking
variable {m : ℕ}
theorem hpivot (w b : ℕ) (u : V) (l h : Imp m) (f : Fin m → L)
    (hw : 0 < w) (hu : b.testBit u.val = false)
    (hl : l.check f ((H w b u l h).A u) = true)
    (hh : h.check f (fun j => (if u = j then 2 else 0) - (H w b u l h).A u j) = true) :
    (H w b u l h).check f = true := by
  apply decide_eq_true
  refine ⟨hw,by simp [H],?_,?_⟩
  · apply decide_eq_true
    refine ⟨by simp [H], fun j => ?_⟩
    have ht : total (H w b u l h).A j = 2 := by
      rw [total,z13_eq]
      have e (i : V) : (H w b u l h).A i j =
          (if i = u then (if b.testBit j.val then (-1:ℤ) else 1) else 0) +
          (if i = j then (if b.testBit j.val then (2:ℤ) else 0) else 0) := by
        by_cases hi : i = u
        · subst i
          by_cases hj : u = j
          · subst j; simp [H,hu]
          · simp [H,hj]
        · by_cases hj : i = j
          · subst j; simp [H,hi]
          · simp [H,hi,hj]
      simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      cases b.testBit j.val <;> norm_num
    simp only [ht]
    simp [H,lin]
  · intro i
    by_cases hi : i = u
    · subst i
      simpa [H] using And.intro hl hh
    · constructor <;> apply decide_eq_true <;> refine ⟨by simp [H,hi],fun j => ?_⟩ <;>
        by_cases hj : i = j
      · subst j; cases hb : b.testBit i.val <;> simp [H,hi,lin,hb]
      · simp [H,hi,lin,hj]
      · subst j; cases hb : b.testBit i.val <;> simp [H,hi,lin,hb]
      · simp [H,hi,lin,hj]
inductive Pick (m : ℕ) where
  | norm (p : Policy m)
  | pivot (w b : ℕ) (u : V) (l h : Imp m)
  | keep (weight : ℕ) (T P : Bits) (t : ℕ) (c : Imp m)
def Pick.weight : Pick m → ℕ
  | .norm p => p.weight
  | .pivot w _ _ _ _ => w
  | .keep w _ _ _ _ => w
def Pick.bound : Pick m → ℤ
  | .norm p => gapBound p.A
  | .pivot w b u l h => gapBound (H w b u l h).A
  | .keep _ T P t _ => db T P t
variable (R : V → V → Prop) [DecidableRel R]
def Pick.form : Pick m → Q
  | .norm p => gap R p.A
  | .pivot w b u l h => gap R (H w b u l h).A
  | .keep _ T P t _ => delta R T P t
def Pick.value (base : ℤ) : Pick m → ℤ
  | .norm p => gapVal R base p.A
  | .pivot w b u l h => gapVal R base (H w b u l h).A
  | .keep _ T P t _ => dv R base T P t
def Pick.check (p : Pick m) (f : Fin m → L) : Bool :=
  match p with
  | .norm a => a.check f
  | .pivot w b u l h => decide (0 < w ∧ b.testBit u.val = false ∧
    l.check f ((H w b u l h).A u) = true ∧
    h.check f (fun j => (if u = j then 2 else 0) - (H w b u l h).A u j) = true)
  | .keep w T P _ c => decide (0 < w ∧ c.check f (surplus T) = true ∧
      ∀ i j, P i = true → P j = true → ¬ R i j)
theorem Pick.pos (p : Pick m) (f : Fin m → L) (hc : p.check R f = true) : 0 < p.weight := by
  cases p with
  | norm a => exact (of_decide_eq_true (show a.check f = true from hc)).1
  | pivot w b u l h => rw [check] at hc; exact (of_decide_eq_true hc).1
  | keep w T P t c =>
    rw [check] at hc
    exact (of_decide_eq_true hc).1
theorem cap_pick (p : Pick m) : Cap (p.form R) p.bound := by
  cases p with
  | norm a => exact cap_gap R a.A
  | pivot w b u l h => exact cap_gap R (H w b u l h).A
  | keep _ T P t _ => exact cap_delta R T P t
theorem mv_pick (base : ℤ) (p : Pick m) :
    matrixValue base (p.form R) = p.value R base := by
  cases p with
  | norm a => exact mv_gap R base a.A
  | pivot w b u l h => exact mv_gap R base (H w b u l h).A
  | keep _ T P t _ => exact mv_delta R base T P t
theorem good (p : Pick m) (f : Fin m → L) (x : V → ℝ) (hs : ∑ i, x i = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : p.check R f = true) (hg : 0 ≤ eval (p.form R) x) : Goal R x := by
  cases p with
  | norm a => exact good_policy R a f x hs hx hf hc hg
  | pivot w b u l h =>
    rw [Pick.check] at hc
    obtain ⟨hw,hu,hl,hh⟩ := of_decide_eq_true hc
    exact good_policy R (H w b u l h) f x hs hx hf (hpivot w b u l h f hw hu hl hh) hg
  | keep w T P t c =>
    rw [Pick.check] at hc
    obtain ⟨_,h,hi⟩ := of_decide_eq_true hc
    exact valid R f x hs hx hf T P t c h hi hg
def left (ps : List (Pick m)) : Q :=
  combination (ps.map fun p => (p.weight, p.form R))
theorem mixture (ps : List (Pick m)) (f : Fin m → L) (x : V → ℝ) (hs : ∑ i, x i = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hn : ps ≠ []) (hc : ∀ p ∈ ps, p.check R f = true) (hg : 0 ≤ eval (left R ps) x) : Goal R x := by
  by_contra h
  have bad (p : Pick m) (hp : p ∈ ps) : (p.weight : ℝ) * eval (p.form R) x < 0 := by
    have hw := Pick.pos R p f (hc p hp)
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hw) (lt_of_not_ge fun he =>
      h (good R p f x hs hx hf (hc p hp) he))
  have neg : eval (left R ps) x < 0 := by
    simp only [left, eval_combination, List.map_map, Function.comp_def]
    cases ps with
    | nil => exact (hn rfl).elim
    | cons t ts =>
      rw [List.map_cons,List.sum_cons]
      apply add_neg_of_neg_of_nonpos (bad t List.mem_cons_self)
      apply sum_nonpos
      intro u hu
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      exact (bad p (List.mem_cons_of_mem _ hp)).le
  exact (not_lt_of_ge hg) neg
structure Packet (m : ℕ) where
  bits : ℕ
  ps : List (Pick m)
  pt : List (ProductTerm m)
  st : List (SquareTerm 13) := []
def Packet.bound (c : Packet m) (f : Fin m → L) : ℤ :=
  (c.ps.map fun p => (p.weight : ℤ) * p.bound).sum + genBound f c.pt c.st 0 0
def Packet.masked (c : Packet m) (f : Fin m → L) : ℤ :=
  (PackedGuardMask.mask c.bits 213 : ℤ) +
    ((c.ps.map fun p => (p.weight : ℤ) * p.value R (FastPacked.base c.bits)).sum -
      genVal (FastPacked.base c.bits) f c.pt c.st 0 0)
def Packet.check (c : Packet m) (f : Fin m → L) : Bool :=
  !c.ps.isEmpty && c.ps.all (fun p => p.check R f) &&
    decide (2 * c.bound f < FastPacked.guard c.bits) &&
      PackedGuardMask.check c.bits 213 (c.masked R f)
theorem Packet.sound (c : Packet m) (f : Fin m → L) (hc : c.check R f = true)
    (x : V → ℝ) (hs : ∑ i, x i = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (f j) x) : Goal R x := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨hn,hp⟩, hguard⟩, hmask⟩
  apply mixture R c.ps f x hs hx hf hn hp
  let den : Q := fun _ _ => 0
  let q := sub (left R c.ps) (generators f c.pt c.st 0 den)
  have hcap : Cap q (c.bound f) := by
    apply cap_sub _ (cap_generators f c.pt c.st 0 den 0 (fun i j => le_of_eq (abs_zero)))
    exact cap_combination c.ps Pick.weight (fun p => p.form R) (fun p => p.bound)
      fun p _ => cap_pick R p
  have hm : PackedGuardMask.check c.bits 213 (SidonResidual.maskedValue c.bits q) = true := by
    have hZ : matrixValue (FastPacked.base c.bits) den = 0 := by simp [matrixValue,den]
    simpa only [q, left, SidonResidual.maskedValue, mv_sub, mv_combination, mv_pick, List.map_map,
      Function.comp_def, mv_generators, hZ, masked] using hmask
  have hM0 : 0 ≤ c.bound f := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask c.bits (c.bound f) q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hm x hx
  unfold q at hpos
  rw [eval_sub] at hpos
  exact (eval_generators_nonneg f c.pt c.st 0 den x hf (by simp [den,eval])).trans (sub_nonneg.mp hpos)

def unpack (stride data : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => data % stride :: unpack stride (data/stride) n

def deltas (n small wide skip : ℕ) (data index : ℕ) : ℕ → List (ProductTerm (n+1))
  | 0 => []
  | k+1 =>
    let a := if data%2=0 then 2^skip else (n+1)*(n+1)
    let b := if data/2%2=0 then 2^small else 2^wide
    let idx := index+data/4%a
    let weight := data/(4*a)%b+1
    (weight,Fin.ofNat (n+1) (idx/(n+1)),Fin.ofNat (n+1) idx) ::
      deltas n small wide skip (data/(4*a*b)) (idx+1) k

def products (n data : ℕ) : List (ProductTerm (n+1)) :=
  deltas n (data/128%512) (data/65536%512) (data/33554432%16)
    (data/536870912) 0 (data%128)

def signed (b d : ℕ) : ℤ := ((d % (2^(b+1)) : ℕ) : ℤ) - (2^b : ℕ)
def table (n b t : ℕ) (i : Fin n) (j : V) : ℤ :=
  signed b (t / 2^((13*i.val+j.val)*(b+1)))
def unpackL (b t : ℕ) : L := fun j => signed b (t / 2^(j.val*(b+1)))
def insert (b p t : ℕ) : ℕ := p%2^(13*(b+1)) + 2^(13*(b+1))*t
theorem lowDigit (b p t j : ℕ) (hj : j < 13) :
    signed b (insert b p t / 2^(j*(b+1))) = signed b (p / 2^(j*(b+1))) := by
  have h : j*(b+1) + (b+1) + ((12-j)*(b+1)) = 13*(b+1) := by
    have e : j + 1 + (12-j) = 13 := by omega
    simpa only [add_mul, one_mul] using congrArg (fun a => a * (b+1)) e
  have hmod (z : ℕ) :
      (z%2^(13*(b+1))) / 2^(j*(b+1)) % 2^(b+1) = z / 2^(j*(b+1)) % 2^(b+1) := by
    rw [← h,pow_add 2 (j*(b+1)+(b+1)),pow_add 2 (j*(b+1)),
      mul_assoc,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  unfold signed
  have u : insert b p t % 2^(13*(b+1)) = p % 2^(13*(b+1)) := by
    rw [insert,Nat.add_mul_mod_self_left,Nat.mod_mod]
  rw [← hmod (insert b p t), u, hmod]
theorem table_first (n b p t : ℕ) :
    table (n+1) b (insert b p t) 0 = unpackL b p := by
  funext j
  simp only [table, Fin.val_zero, mul_zero, zero_add, unpackL, lowDigit _ _ _ _ j.isLt]
theorem table_rest (n b p t : ℕ) (i : Fin n) :
    table (n+1) b (insert b p t) i.succ = table n b t i := by
  funext j
  have h : (13*i.succ.val+j.val)*(b+1)=13*(b+1)+(13*i.val+j.val)*(b+1) := by
    rw [Fin.val_succ]; ring
  have he : insert b p t / 2^(13*(b+1)) = t := by
    rw [insert, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]
  simp only [table,h,pow_add,← Nat.div_div_eq_div_mul,he]
theorem table_ok (n b p t : ℕ) (x : V → ℝ) (h : 0 ≤ evalLinear (unpackL b p) x)
    (hf : ∀ i, 0 ≤ evalLinear (table n b t i) x) :
    ∀ i, 0 ≤ evalLinear (table (n+1) b (insert b p t) i) x := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [table_first] using h
  | succ j => simpa only [table_rest] using hf j

def readImp (n d : ℕ) : Imp (n+1) × ℕ :=
  if d%2 = 0 then (⟨1,[(1,Fin.ofNat (n+1) (d/2))]⟩,d/(2*(n+1)))
  else
    let count := d/2%16
    if count = 0 then (⟨1,[]⟩,d/32)
    else
      let w := d/32%64+1
      let den := d/2048%2^w+1
      let rest := d/(2048*2^w)
      let stride := (n+1)*2^w
      (⟨den,(unpack stride rest count).map fun u => (u/(n+1)+1,Fin.ofNat (n+1) u)⟩,rest / stride^count)
def policy (n d : ℕ) : Pick (n+1) :=
  let tag := d%16
  let mask := d/16%8192
  let a := readImp n (d/131072)
  if tag = 0 then .norm (N a.2 mask a.1)
  else if tag = 14 then .keep (a.2/131072) (fun i => mask.testBit i.val)
    (fun i => (a.2%8192).testBit i.val) (a.2/8192%16) a.1
  else
    let b := readImp n a.2
    .pivot b.2 mask (Fin.ofNat 13 (tag-1)) a.1 b.1
def sqrs (d : ℕ) : List (SquareTerm 13) :=
  let count := d%128
  let b := d/128%64
  let w := d/8192%512
  let Q := 2^(13*(b+1))
  (unpack (Q*2^w) (d/4194304) count).map fun u => (u/Q,unpackL b u)

def decode (n : ℕ) (ps : List ℕ) (pt st : ℕ) : Packet (n+1) :=
  ⟨56,ps.map (policy n),products n pt,sqrs st⟩
def negative (b p : ℕ) : ℕ :=
  2^(b+1)*((2^(13*(b+1))-1)/(2^(b+1)-1))-p
inductive Tree where
  | win (ps : List ℕ) (pt st : ℕ)
  | cut (p : ℕ) (l r : Tree)

def Tree.check (b n t : ℕ) : Tree → Bool
  | .win ps pt st => (decode n ps pt st).check R (table (n+1) b t)
  | .cut p l r =>
    let q := negative b p
    decide (∀ j, unpackL b q j = -unpackL b p j) &&
      l.check b (n+1) (insert b p t) && r.check b (n+1) (insert b q t)
theorem Tree.sound (tree : Tree) (b n t : ℕ) (hc : tree.check R b n t = true)
    (x : V → ℝ) (hs : ∑ i, x i = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (table (n+1) b t j) x) : Goal R x := by
  induction tree generalizing n t with
  | win ps pt st =>
    exact Packet.sound R (decode n ps pt st) (table (n+1) b t) hc x hs hx hf
  | cut p l r il ir =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases h : 0 ≤ evalLinear (unpackL b p) x
    · exact il _ _ hc.1.2 (table_ok _ _ _ _ _ h hf)
    · have he : evalLinear (unpackL b (negative b p)) x = -evalLinear (unpackL b p) x := by
        unfold evalLinear
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hc.1.1 j, Int.cast_neg, neg_mul]
      exact ir _ _ hc.2 (table_ok _ _ _ _ _ (he.ge.trans' (neg_nonneg.mpr (le_of_not_ge h))) hf)
end H1Mix.DProof
namespace EdgeTree128
open Finset
abbrev V := Fin 5 ⊕ Fin 8
abbrev Vertex := V
def idx : V ≃ Fin 13 := finSumFinEquiv
def pull (v : V → ℝ) : Fin 13 → ℝ := v ∘ idx.symm
def Adj (x y : Vertex) : Prop :=
  match x, y with
  | Sum.inl p, Sum.inl q =>
      2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
instance instDecidableAdj : DecidableRel Adj := fun x y => by
  cases x <;> cases y <;> unfold Adj <;> infer_instance

def StrictCaps (v : V → ℝ) :=
  ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ Adj x y) → (∑ z ∈ S, v z) < 2 / 5
end EdgeTree128
namespace Erdos128H1Face
open EdgeTree128
noncomputable def energy (w : V → ℝ) := H1Mix.AffineSelectors.energy Adj w
def H1On (D : (V → ℝ) → Prop) := ∀ w : V → ℝ, D w →
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 → 0 < w (.inl 4) →
    w (.inr 1) ≤ w (.inr 0) → w (.inr 3) ≤ w (.inr 0) →
    w (.inr 4) ≤ w (.inr 3) → (∑ p : Fin 5, w (.inl p)) ≤ 1 / 2 →
    4 < 25 * energy w → StrictCaps w →
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧ 25 * energy s ≤ 1
end Erdos128H1Face
namespace Sparse128
open H1Mix.AffineSelectors

namespace Bridge
open Finset EdgeTree128
abbrev I := Fin 13
def g (i j : I) := Adj (idx.symm i) (idx.symm j)
local instance (i j : I) : Decidable (g i j) := by unfold g; infer_instance
def Independent (S : Finset I) := ∀ i ∈ S, ∀ j ∈ S, ¬ g i j
instance (S : Finset I) : Decidable (Independent S) := by unfold Independent; infer_instance
theorem caps {v : V → ℝ} (hc : StrictCaps v) (S : Finset I) (hi : Independent S) :
    ∑ i ∈ S, pull v i < 2/5 := by
  have h := hc (S.map idx.symm.toEmbedding) (by
    intro x hx y hy
    obtain ⟨i,hi',rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj',rfl⟩ := mem_map.mp hy
    exact hi _ hi' _ hj')
  simpa only [pull, Function.comp_apply, sum_map, Equiv.coe_toEmbedding] using h


theorem result (v : V → ℝ) (h : H1Mix.Goal g (pull v)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ v z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * Erdos128H1Face.energy s ≤ 1 := by
  obtain ⟨s,hc,hm,he⟩ := h
  refine ⟨fun i => s (idx i), fun z => ?_, (idx.sum_comp s).trans hm, ?_⟩
  · simpa [pull] using hc (idx z)
  · unfold Erdos128H1Face.energy energy
    rw [← idx.symm.sum_comp]
    have hq : (∑ i : Fin 13, ∑ j : V, if Adj (idx.symm i) j then
        s (idx (idx.symm i)) * s (idx j) else 0) = energy g s := by
      apply sum_congr rfl; intro i _
      rw [← idx.symm.sum_comp]
      apply sum_congr rfl; intro j _
      simp only [Equiv.apply_symm_apply,g]
    rw [hq]; exact he
end Bridge
end Sparse128
namespace H1Route
open H1Mix H1Mix.QuadraticCertificate H1Mix.SidonPacking Finset
open EdgeTree128 (idx pull)
open Sparse128.Bridge (g)
abbrev Vert := EdgeTree128.V
local instance : DecidableRel g := Sparse128.Bridge.instDecidableG

def e (j : V) : L := fun i => if i = j then 1 else 0
def sub (s t : L) : L := fun i => s i - t i
def cap (S : Finset V) : L := fun i => 2 - if i ∈ S then 5 else 0
def pent : L := fun i => 1 - if i.val < 5 then 2 else 0
def sets : Fin 21 → Finset V :=
  ![{2,3,5,8},{3,4,5,8},{0,1,6,9},{0,4,6,9},{0,1,7,10},{1,2,7,10},{2,3,7,10},
    {0,4,6,11},{3,4,8,11},{4,6,8,11},{1,2,10,11},{0,1,6,10,11},{2,3,8,10,11},
    {6,8,10,11},{3,4,5,12},{1,2,7,12},{2,3,5,7,12},{0,4,9,12},{4,5,9,12},
    {0,1,7,9,12},{5,7,9,12}]
set_option maxHeartbeats 5000000 in
theorem sets_ind : ∀ i, Sparse128.Bridge.Independent (sets i) := by decide +kernel

def initial (k : Fin 41) : L :=
  if h : k.val < 2 then fun _ => 0
  else if h : k.val < 15 then e ⟨k.val-2,by omega⟩
  else if h : k.val < 36 then cap (sets ⟨k.val-15,by omega⟩)
  else match k.val with
    | 36 => sub (e 5) (e 6)
    | 37 => sub (e 5) (e 8)
    | 38 => sub (e 8) (e 9)
    | 39 => pent
    | _ => e 4
theorem ev_e (x : V → ℝ) (j : V) : evalLinear (e j) x = x j := by
  simp [evalLinear,e,ite_mul]
theorem ev_sub (x : V → ℝ) (s t : L) :
    evalLinear (sub s t) x = evalLinear s x - evalLinear t x := by
  simp [evalLinear,sub,sub_mul, sum_sub_distrib]
theorem ev_cap (x : V → ℝ) (S : Finset V) :
    evalLinear (cap S) x = 2 * (∑ i, x i) - 5 * (∑ i ∈ S, x i) := by
  simp [evalLinear,cap,sub_mul,sum_sub_distrib,ite_mul,mul_sum]
theorem ev_pent (v : Vert → ℝ) :
    evalLinear pent (pull v) = (∑ i, pull v i) - 2 * (∑ i : Fin 5, v (.inl i)) := by
  have h : ∑ i, (if i.val < 5 then pull v i else 0) = ∑ i : Fin 5, v (.inl i) := by
    rw [← idx.sum_comp, Fintype.sum_sum_type]
    simp only [pull,Function.comp_apply,Equiv.symm_apply_apply]
    have f : ∀ i : Fin 5, (idx (.inl i)).val < 5 := by decide
    have g₁ : ∀ i : Fin 8, ¬ (idx (.inr i)).val < 5 := by decide
    simp [f, g₁]
  rw [← h]
  simp [evalLinear,pent,sub_mul,sum_sub_distrib,ite_mul,mul_sum,mul_ite]
theorem init_ok (v : Vert → ℝ) (hn : ∀ z, 0 ≤ v z) (hm : ∑ i, pull v i = 1)
    (h6 : pull v 6 ≤ pull v 5) (h8 : pull v 8 ≤ pull v 5) (h9 : pull v 9 ≤ pull v 8)
    (hp : ∑ i : Fin 5, v (.inl i) ≤ 1/2) (hc : EdgeTree128.StrictCaps v) :
    ∀ k, 0 ≤ evalLinear (initial k) (pull v) := by
  intro k
  unfold initial
  split_ifs with h h1 h2
  · simp [evalLinear]
  · rw [ev_e]; apply hn
  · rw [ev_cap,hm]; have := Sparse128.Bridge.caps hc _ (sets_ind ⟨k.val-15,by omega⟩); linarith
  · have ht : k.val = 36 ∨ k.val = 37 ∨ k.val = 38 ∨ k.val = 39 ∨ k.val = 40 := by omega
    rcases ht with ht|ht|ht|ht|ht
    · simpa only [ht,ev_sub,ev_e] using sub_nonneg.mpr h6
    · simpa only [ht,ev_sub,ev_e] using sub_nonneg.mpr h8
    · simpa only [ht,ev_sub,ev_e] using sub_nonneg.mpr h9
    · simp only [ht,ev_pent,hm]; linarith
    · simp only [ht,ev_e]; apply hn

end H1Route
namespace H1Route
open H1Mix H1Mix.DProof H1Mix.QuadraticCertificate H1Mix.SidonPacking Finset
open EdgeTree128 (idx pull)
open Sparse128.Bridge (g)
local instance : DecidableRel g := Sparse128.Bridge.instDecidableG
def masks : V → ℕ := ![300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
def graph (i j : V) : Prop := (masks i).testBit j.val = true
instance (i j : V) : Decidable (graph i j) := by unfold graph; infer_instance
def code : ℕ := 28884522321305783781403916211134544122349544440678584740839938856747249956657978486016230004579460703143821891891458400060140580312007441884164947933158088684410061139857742310688305728967360205158910965453844686267763983717964216515616411265101781873873319232342465495763316959275947854175064033533264449663924296111872358172155066240247438710014004223012289879835915295310558706807797172171085481092736528146245652767386526233391752309205138123511205819592786656250148
def rows : Fin 40 → L := table 40 2 code
set_option maxHeartbeats 5000000 in
theorem edges_ok : ∀ i j, graph i j ↔ g i j := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem rows_ok : ∀ (k : Fin 40) i, rows k i = initial k.castSucc i := by decide +kernel
def Passes (tree : Tree) : Prop := tree.check graph 2 39 code = true
theorem checkOn (tree : Tree) (ok : Passes tree) :
    Erdos128H1Face.H1On (fun _ => True) := by
  intro v _ hn hm _ h6 h8 h9 hp _ hc
  apply Sparse128.Bridge.result
  have ht : ∑ i, pull v i = 1 := (idx.symm.sum_comp v).trans hm
  have hrows : ∀ k, 0 ≤ evalLinear (rows k) (pull v) := by
    intro k
    rw [funext (rows_ok k)]
    exact init_ok v hn ht h6 h8 h9 hp hc _
  obtain ⟨s,h1,h2,h3⟩ := Tree.sound graph tree 2 39 code ok (pull v) ht (fun _ => hn _) hrows
  refine ⟨s,h1,h2,?_⟩
  simpa only [AffineSelectors.energy,edges_ok] using h3
end H1Route
namespace H1Route
open EdgeTree128 Erdos128H1Face
theorem eq_energy (w : Vertex → ℝ) :
    energy w = ∑ x, ∑ y, @ite ℝ (Adj x y) (Classical.propDecidable (Adj x y))
        (w x * w y) 0 := by
  unfold energy H1Mix.AffineSelectors.energy
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : Adj x y
  · simp only [if_pos hxy]
  · simp only [if_neg hxy]
theorem checkedH1 (tree : H1Mix.DProof.Tree) (ok : Passes tree) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  intro w hn hm hp h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * energy w := by rw [eq_energy]; exact hQ
  obtain ⟨s,hs,hm',he⟩ := checkOn tree ok w trivial hn hm hp h10 h30 h43 hP hQ' hI
  refine ⟨s,hs,hm',?_⟩
  rw [eq_energy] at he
  exact he
end H1Route
namespace H1Route
open H1Mix H1Mix.DProof
abbrev State := ℕ × ℕ
def base : State := (39,code)
def a (s : State) (p : ℕ) : State := (s.1+1,insert 2 p s.2)
def b (s : State) (p : ℕ) : State := a s (negative 2 p)
def Covers (s : State) : Prop := ∃ t : Tree, Tree.check graph 2 s.1 s.2 t = true
theorem w (s : State) (t : Tree) (h : Tree.check graph 2 s.1 s.2 t = true) : Covers s := ⟨t,h⟩
theorem fork (s : State) (p : ℕ)
    (e : ∀ j, unpackL 2 (negative 2 p) j = -unpackL 2 p j)
    (l : Covers (a s p)) (r : Covers (b s p)) : Covers s := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  refine ⟨.cut p x y,?_⟩
  simp only [Tree.check,Bool.and_eq_true]
  exact ⟨⟨decide_eq_true e,hx⟩,hy⟩
theorem finish (h : Covers base) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  obtain ⟨t,ht⟩ := h
  exact checkedH1 t ht
end H1Route

/-! Direct proof for the whole H1 domain. The first 40 homogeneous rows encode unit
mass, nonnegativity, the 21 independent caps, three order relations and the pentagon.
No assumption on a threshold mask is needed. Every fork uses a row and its exact
negative. Each kernel fragment proves coverage with its own full list of ancestor
rows. A positive combination of the checked margins dominates nonnegative slack
products and squares. Thus one selector supplies the required fractional half. -/

namespace H1Route
def s1 := a base 254971075293
def s158 := b base 254971075293
def s2 := a s1 254941706093
def s145 := b s1 254941706093
def s3 := a s2 237794933595
def s108 := b s2 237794933595
def s4 := a s3 373350652763
def s85 := b s3 373350652763
def s5 := a s4 373321284333
def s16 := b s4 373321284333
def s6 := a s5 375469225837
def s15 := b s5 375469225837
def s7 := a s6 373321292635
def s12 := b s6 373321292635
def s8 := a s7 238030272237
def s9 := b s7 238030272237
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c8 : Covers s8 := w s8 (.cut 235882863323
(.cut 254971074285
(.cut 373321283437
(.cut 375468701549
(.win [0xaeb9e0a806c3e,2593038289978,0x6fbb8dc00a6438,0xaa4eb16042113c8,0x412d716042193c8,3945525750469,3961283466625,1773541337697,641008210890,0xf004a93383,5975431945677886,781478323837646,0x4ebffb1e45ace] 0x223bc8ec5bc049e4fb635c4610c54c1bf2db063f65a61bd0aeced554a64796454e40f72bafa9220c483695190997c41a2529df361b965ab4027ea57ceab44a6e77411e8a0dc04a43b092640790da76e8327feb7d528695d18519004ccb097f98148c9ae01ee0612e726ddac8fa462f366b4601b6aad0d1d27670908a3ecd80021c8b32a2fe6f044c69d2a58cdf1c2ee553e4ccb655343b9401058fcae8601441984d20011e0d03607c9c0ba219d1300112467172ca10453ba1de81418c14083a 0xfa117a6d173a957c1cc061cca8b9fa4c996cb8f9d4c61083df18be12840af86ba8f8be4d8c17388c98d8c9f1bad8d9c5d01019d493e66d2337446223b99bd5b25948c49ffc0b28328b5b6b475af360545136283fa1833d3962baa0d9c5956bd8d8d2406736d70d28f9177a6b4ec764a6f8c64d7c13198718d949f18c5cf82e3217bdf183e4d942318bde45fc2308462e7c64e7c05ce850d99b9b39b2506a0ff08461183df18361105dae8aadbb44d12f9d2386c5cda4195848ce84c1c213)
(.win [0xb4a1f56042113c8,0xeab6006837,0x410b1d6042193c8,2364818401989,2281147820087,2605986403713,292043850831262,0x20af7c58805d93387,0xf04da12876,0x47a25aa806c3e,0x9e23d6806c3e,974429092076238] 0x2a0a6b3c790a0c00824f1f23c14c1ed648e6d5536bf7787d2325223129a9bbf6917a9c430934e0e58dd417b7c99c47916d280c57f403f7459a22d2fb60c9a57d358cce1d3df50765617dfd0bbad97c6faf82a3e6148ef5b749723dc5765fd266a87b3ce82530cb0ca0c32d18181684d8a924690ff65b43c67ddd40555e4a52df01959f8c0302e5d4363d8ee12a53521e16b3465d0ca6ecfd40f81a42174e00275b8ad89c65f9000bea2046f4007b6040bcf2c85e628b40301991452d5c45b52710a120740 0x1b4991f69dd2c91e18403f42af8c3e31f6e86bc2e5b832ce64a3a09df51bd426f8c26d7464f6c87b4d8518ea462ba39d08bb3e1273e508ba4f7c01a206))
(.win [0x102b5ecc040913c8,0x16b3458a040993c8,31657778031301,0xf5acf13840993cb,0x36292950800a6438,4902565259892,0x21821c26000a958b,0xe0b782d3383,0x95b4cf513ca,925961868341,0xce5af318706c3e,0x556c5b1fb05ace,0x9565c20f00d58e] 0x883c67550ff3b0e49e6579f4631f21c9cde956789d612143afa835ae8e0b06e61ec8b224f20c970ff252587dd5a165b987f5227f3d41ffa691bcf26e9c74af477c4c63a6a69701281ce8d2e73b9adf303cb73274d401f88a3202989aa1b93520a262d8cb27b54825a47259aca2ea6aa9493e8f577b6c4323a30e69360699a7cfbb22515ec236bf4936533d5774b021a759d87229d899303503eebeb2d370d88224fdbc2281deef9634da398fac948a0e3c7b017011c619204497f19d5adce3054ff881080608b4470f3010b705604c160939 0x1a5502c296dfa8f185f60d5345376b74972f3142c985483a4f7cdcf7ce0e7a6085083a31841f27be11e129e107c6108422f7c200c4eadb37c22f8b60e844656b8be3082ef08a952a824c0f9aa516d2554c1d20e48a2d9c62ba39ce752604c1de1531aef737fb5402420a))
(.win [0x33846103f112c8,0x42c1fd400b22c8] 0x1687bb979afd57f679becc6dbd79b8bb5526ebd2acb6086140a6606c032646b29eb3a1239b505e9b404b22ce79f8a38ec722a50c964f94ac8c0a0498 0))
(.cut 237790680925
(.win [21664944901178,0xb9a0518cc33,0x405b97f6606c3e,0x38d36c8703f113c8,0x15f31fff03f193c8,1251895514058,0x45dc9f17c5ace,5664851049077454,9405074127006654,8257452691499982,5001852658439582] 0xf93aa62c9788f49860d8b86b5dfbbb15c7b67ec729e07590676891863d52c993a3363adf143e91f7bc7b06055b584c269f8653592c480c48f98216c63a693729fedf4bfb4745a1e6bb735f58880bd40f6123cbfc0e4d41903e57c26c5863e69943cf0e69271eb65a5c55a746b52df1f9ed031d87ee26a3d86e2f97a28bccaaff1d9003f7143a548b185bcc03f9f3935ba43ec2f585929b74a18b3fa269b3b4f9aa19eacda49fa067c43d8473a360b16d79398f85ba1d49ddf3aa4b47a342d615ad9ea848045720044ec03395a0415509c365bb854ab7701cbf816d3c908160940 0x502724dbbdc32e424b28010bf9bd14c62c7c2732641ba4e60b8c1cf84a5086428e8464b93a547398af64936a2e73739f27839f8fae674d277841d238436c352912da35fb481305fe7c610f75ec8d3d6277ce5062b4f83e2e8a70d264d8f845f78a6124bd951a398ebc57484a460f28d55d329a221789c1c20c)
(.win [945240460339,3574387461178,0xd3a6ef6606c3e,0x4a82b3703f193c8,918053193538254,0x7f623066d2bce,0x6e1775a24d59e,0xa4e6766d2abe,0x3be74358d2bce,730805621775054,694773456120782] 0x9b53ac21b758183b311e3e242989a31ab9d9d5ebf16e35acb43143d8353939b1652668923577373bab64adaab4076ed92ffa1f12d9e67fbd34dc298a30eb2769efd63568e880f0bbb946d2e1f610ec414d6a321e76a76ba7174ff99dffdb865c5ff77628453a04ae3be69cae0e47ecb54a31de2309800eb321e7d7828dc21c648216740a471865ed387347fefbb76c4ea493b95197dd8c31b7368ba886e177b6126c2dbf90ce6247ff62160ed0531ceba36cdb59c2c1082d80c65e161ff1a9bfa5dbed8219b31b0db8c6a09504665264292007218881307c5 0x17b3db64ba319327763b637183e309b60f8460f972463273e2f7ca0e84493518422d64e325ba14040b61f32d9845bc99cc268cd3acc9d14f622960d2c1d56c9d0756499c0f20d5d94fbb20d94dcf43fcdf2739f37c6307c6b991845ef846108421017ac9d08419583e1283c1a20b))) (by decide +kernel)
def s10 := a s9 255210141421
def s11 := b s9 255210141421
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c10 : Covers s10 := w s10 (.cut 373321292509
(.cut 254971074285
(.cut 375468701549
(.cut 252823657307
(.cut 373321291501
(.cut 373321291485
(.cut 235882272621
(.cut 252823133019
(.cut 375468766957
(.cut 254971074269
(.win [7619879201852,4250846678074,2577495542835,0xe8a5f9913cc,4425802322892,4537283864627,2048168891338,6219762291969,5502719208794910,2595587435237,6039738147429070,0xde8dc94d05ace,4434895661110,4291057756869,1398236304437,3011388936646,357896591235,6506045651080478,641269398033694] 0xe455b4a2243386d902eafa2e674c7166d28cf8470b7110247188f46c534ab05d3a627b6f7f1a086e3d498facc4916113b6e2ef60064ace14868144ad42de88e4093fdeaa3dd296e35386021887a03c6ef35e159b34aab8c896bc693583546ae413c8289d913c10712713147309ae9b66858d1e3ef5f27872930a49e0afd3c8e89fd8d7393ceaa8ced0c8014e0d7b0f30241cdf6361b020a209d20cfca6666732a9151bf65fdfe62c79e4b897c966c140833 0x2a92e1174e2d75e01958fd24f842108421183a110d8ae98d6c9ecbce354280603599ad351e585aeeb06b139cea42339ba138ac05e285f313db827636b600d45488faa8cf591330c64e6d74a3093df07b5f2b06bc610842108421183c1d0f17a61153b538498b0a7cda8ea35775e6067d81041263e0f942ad869ca0240420f841f19ba138b4073978e0cb9c1c78659604dcd6164b25072a167502220f)
(.win [2661227785276,108080491571,5362051257292,1827184888890,1516678157260,427126199171,4026609489172,1496542947940,286672618072862,2985994315827,359470123764862,2247162121267,0xc3f048efd2b1e,1376117680182,469099123142,1746942896837,0x7714a149893ce,327150015434,0x7786f14d05ace,0x96df231505ace,0x7736b5e912aee] 0xbf0f324ac3cf558ccf5360d803dda2d98d35eb7c8798cfdf0f2748ef32001cc67e773d7ba21b87fecfbbf64b7a587b7579e92e803cf2bbcf8542ee8cba4a6635964ab313aa2c1bb6e99e4319d3e5a4a9cf693acac827710bfd58e3181763ea7f844faf458b801c470b1313a6a6cf057ae27ce87e8a405e2f2aefd0b05adb4ba9f725a367851a56abf936f9d4e81204b1adb2dc71091e69375b76b82091a7c0001bb400df4702c840066f18155c1850378010a55808f8e808217c08b990814a0480c13083c 0x17a2659e9d5e622a347658997a75778b94f7da2662619e22a00f8f6d87b42a8a4b112d51faa9a3dcd506698779988a8786718f31b88ae252b0742dbb7c44a8969a3cb2fe1de1e22a9dda01c189))
(.win [0x78d11c1d5ace,0xcdb89c1c5ace,291723290630862,0xe3fc99ea8695a538,0xc80f0fe493ce,0x7dc63dc493ce,0x237cc1e3cee80190d36833,0xcf9070c4d59e,0x666f89acd59e] 0xb565ea8335cde112edf4a4663ec9467a81b0ebf556f66f0bda4896d74f43ac549873db5c518443ecb0c23939627e92c346dff2f4f4852c5b9de224353a7ec5d08e5976022de57e1f35fe0153fb52d33e52d24f4489a4a04e43018dda73bfd5624eb16d9b9dea96006f37b324bdaef1edfb82523ce0c4f587e0bce2daef284712d8ff8356e566588643687c02a9c02cc00e213034241eb803a8044608977e726b461b7c1ca0f063c 0))
(.win [693290953789,1979365550135,1782010113084,404160302131,2519496484915,2826231157708,3366210540493,1158620457669,0xbf8596a24d59e,799701417351886,946572563602126,0x39d078b685ace,0x4a00afa84856836,0xf72d4113ca,0x5d3a396892b1e,333749412506398] 0x2c7fac6927accb3ccf7fc087c5f39892f8431a63f9eb688bfcbfb012f611137b5aa0866f84a3ddf651b2b89ad7648ca17fd8357bef412b9c7e4692e235b5ea8d0d36134bb2066153a37ab6d205374ce131989695a476b54b7f6cdb2e16cec25dd20ee4f28524c4142027c6653ecabfa9e87df879ea9e727b14958c68773cd7543855baf8bbb00a5db9b16a6e3872fd9eb3100fad364976844b5d8605af50481505078d104cae40003830b75a81c4400135c01e5746060c0e13d0b96c54c082a28c5965f0c0ad0a02fc3600c1307c1 0x1a31e928513a64e28a537b498e939b4ad20e83299be317b66e7d5ec64bbaa6119424d7b2969389532fb2363133ae6bfcea1aebcddea8e6219b0e1a9527c634d25d3828510694b1e6e5b5f675cb8ad79342518cea67d816209))
(.win [1945315388101,0x31c1b24047d13c8,0xbfaabad8cc7e,2754216793036,1174144076858,910888359744926,422140643693982,383209269299,731780935342798,238611885116,0x609f84c052b1e,0x9e37cee52b1e] 0xd3cf57462a342438aefcbf56cb272e4de5efdd36bde8cf649260a43051cf6857a81bcaba28942d89867cde7128cfdd55f9e49ce640e906056953bdbbd054d1f0859eab83d448d8daeec0c6c0e35d645791d8bf1fd24eb2ecc9a43c10f038a1bbff77d7aa0d1cdc391d1ed6b06b75501a29932357cb046611275247e51535abd8aacba0fa0d2a377c1933e6c38868b88d5d385324de2f0965554720e06b70079c83700857740358c04852f0c36f634273b823693531400b971040b205b5b20a6708e4f08a1106c3 0x842ab83520f5aa4fb50100c154a3f4e529945cc08fa52b76e4aca31f890190b9ce7d22e9b67583015025efa4a308c5eb8432a23e108c2108420f8402e9ae926bdd26be50acc0d1423291b0c6263f7c40f942904bdb18564d8cc3aabe5093e307c20d7c486ac61083e1083e128401e20b))
(.win [0xaedd573046513c8,0xe1c8b5913cc,982093974579,0x9991d6ccc3a,2144551900106,5880956087356,0x9f21ec92ac5,0x969707cd464,5914115517202,8869358755404494,8289958586419,0x2bb21256805ace,0x3fc336335687e,0x531478814d59e,0x31847425d4d59e] 0x10b8034085824e90dec9de82c64a6449f8c035ae422eb2a9b9348e33b1fff628e405f19d295078f457ec35962f42b5ae24d0c8342d7b1d48dade5c641630679e849d07c8ece4a14a4fb8f6104a0a348291e2019a327ed984ce3db3452de3656989b83a352e28f5a5836003b87387774d32eef1c0ad0e2f58f3b48c288fdef615c90cd233f17be47279a3459cec8106309a12fd5883c15e4e460e029700029a62c35b21832f28e040796144b7e90e2da11009887c086f3ceac4e0d366049bf6172740185b1841c27303426631c0806f04868ce204203240656988414bd8639a3800c1508c3 0x1ffeb6719c7ad6d4745c8019ef77c99a3410a96112784e8e5cdcd8ce6f88228f7ba319b955ba34d1d7dcbacdfa6b4edac2028fa2cff9e374c9e9c3dba092d76a365373a7248bfa7637537ca307b64cea71728422f93e704c6643419d97cb276b2333d41c20a))
(.win [69741717543630,97437573769401288,52650146814670,0xf90d5894d53e,0x2f5e9d209a21ae25e097490de58c6] 0x1803a838dd0c48a0b7f3442c69c5b0bdff0e699dfa5f9f03175150f9922af3ece5e6c4fe64aa1d4b0c0e16ff66360a443148d96ed19e82120d00d57ff3c532ffd879bf9ed3119d30f37ff2d36688e7bfece19b4dffbfcb0bb05f0c5bf6cd636b29ad1952f83064839e3396034b4f4d306131d918ce0eaf949c492ee57cb6b1d14a412ecde5e04f6aeb98a4081660038e001f600290c0de3e108320078a007640852e0877a089aae8c0f063f 0))
(.win [694752780012670,13562596403,1760073689797,387440233530,1193019731004,0x4404920043513c8,742504600522,641762868407198,0x676a78985ace,0xc7692604d59e,0x83113eb77c97cb,941072608317,0x4491e52e12b9e,150358004684,0x9a4dc24087283b,0xe1edf6212b9e,900307522968270] 0x2c41a058da2cc7932b97ba265b264879ced7aafa2e5977b0700f79692ccc0ccdc89e3fb05814bf5687acdbdaa344455ca9b72c6f17a7136516744a70d3916e4c55267980b96d1c2813acacd69a4b04545fcbbafc1318d643b9c1d187a40293e8294fcfd990825c38758436f74b9d2cef9d326e917568d23130d9eda7a34bfeeeef9797368fe44651dbe05e26a064ed8b03d5c466d931e112077e85113b8b7687122f3fc0699160c206a58f06db87836d4744304cba20bc10102bfa707f900eae048120642 0x23ad28412f92eb2a2a78290741efa3e2d8d5ee0c675518ad60e69e06a05e9d5295a1aa9a0cd2d04e0f6c6337bdcfac200ee6737379b2135a0d21989ba2d5ce2e94aab8e1942127bdd07ca6d84418208))
(.cut 373321283437
(.win [0x5dcbd60f043513c8,44591307363276,47108221643461,0xe5d9ce113ca,40052562384257,0xbb4e8256876,4204743412794,19281028082748,0x92d5107f593ce,0x3d7bc28e985ace,1326928439905,7807850630141342] 0xe039d8386cee63eae81674eb39e0f5decc3d27876b4a778b3fdabdabb58a2bf4266512917c3daf00b5311c9eeb3d972efd3060ddfd85e4540b1ea7b2e346658f6a51d444be6840ed609d2f7eefb98067b74cfa5ae69048ae5c7ad761e69939f0c5a33426e4cb8f0652d4abfa970d3e27b6bbf22b9e8416b137f051f7815a4c3322aa948c95db9821f80cd2b1fa8feaafa799aaeb6ce82bb27b5deda2f9b451a94787fc3ef3be4672222525ddf26ac8d1426e84aa99aeb9c30533d674de4c9e61da8af706962a997cea08a5a614b0a7b9ca22ce873fdf50a16093d 0x7205dc9a15d4dbd3f528183e8c1d46ca918428e58e8f9583d8f8ba519c5cf0fcba54ba64b9b1f094660ded51f0b260f8352fbd815eb43a5aad66693d52785966d8aeaca3e4e8d5ebc66aa4f74a0f7c64f7c2004b329d18697473ce9d501c35ec54d829d67b7f3580f56e4625f24a0d43ef30333d6fabecc5aa365dea14403214851cc5c68cacc2420d)
(.win [1506737722316,1249121997770,0x48b404d043513c8,2148873087685,0xcb091f900d58e,282981272966542,92124776531322998,377212463223,19202626613,0x3047a98043cd438,955912080442,2072153723783,0x639d844185ace] 0x14ca1d0a09f3344f4bdb393b16d986036c24fd80cd078bf655bcc751a8a234548309f1d310a7c9bc0b02dbcc74699bb431871d47bb94e81f6fb639a51f73c3e0c7551e83c13aa8961a441b64f78164ab95fe277ba472eb947ad9758af647da38f0e40862011ba5f1a81b640005f73d8401f1314e0f9784c0494f6609ee5eccc3383522ace529ec0e7f0163d4b8b66f0c78e08940c63d3bd0dc800333a1a1ce64163261021610542bba3e3847433209cd91c3fe50aab58027eca3a77e00a12073f 0)))
(.win [0x879d67000b22c8,0x2067ab042ac0870ac9,0x6945b7040512c8] 0x2cf38c9946de2c5305d0630e4e57a92f2f38381ec031c4188a1d761ee77fdd1c6dcd2cf870b68eb1b4376965a835f0b2ccf82773434ba007d63861ffdff702e40b041c 0))
(.win [0x409dbdf03ed13c8,589876761548,1351353685058,42154380339,426011839546,237267086396,0x262f95c00ae438,0x1012ddc56200ed514,0x472cfb49086200f2aee,0xb211b0c4859d2a64,653388836264654,331769779146] 0x781bfeabb77ec5d9028e3c694d094b92235af465a50fb86958fd76c59ac3fbba8860018e624df017960bb9df0e6b290e7b65fd885c7a85d384b41a025d3f90601da5a94ef1390506f94fa79e59971ceb7163736e1cea3e8695703c6df7be1e15d796a51f6812fa696275f2dc9dfb869ae8778f1000357b95ee55998c5ad8a04064dfae5c00518efb7ea3190ae0091e8001a120ad8089090019f084fab299820317508a5eb90cfb400a1006bc 0x6746644227658a46247659edacf472b96d7330a3a9ac89d9176657dab6b6f0500e283)) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c11 : Covers s11 := w s11 (.cut 373321291485
(.cut 254971074269
(.win [0x2479521ef1913ce,20971984327555,38601735326771,52464835947571,0xabc5378ad93ce,34348199367937,4703309583381,28098591009509,0x3e0443736045b93381,76720040601213646,0x2c8410e5912b9e,0x81a368e5912b1e,0x709ac7a08cd51e,0x2fc55809305ace] 0x29357b3d25ba2c89b2ce27ac40f0cf61cdc07955c7a16fd34cea5a771327216dd2cc102295d5d98fcb55d427f9be76d388524243d8bd6b785f73b12cb93ed325f7a5422c44b8060a8100e048e83bc52bda23186463c0be8ba6b06b2f9a237357766585213d1f5b69434cd98b0c3d745c3dd531bb7a14e02210d28c5cda1c8ef6f1e6b4e6717a67d82d2f8d65b3f93c0516f819045a5057a10e22ae00cf6bea0eeb88980fd365ad61e91dcf7457aad6b458a052044890d38858fe6ee124bac03a4cfc9c3df6e9505d47f2ac8c024e1399c0e24143d571f2881e04d08180a3b 0x2c8d38bb4a65d7c6851a17f2945f7636adc38cab815bbcaa8fd84dda4d0a94c1a708b593849d0bc940fe7a9c2217dddc72db241b65b635ac1b09c52a918c84a1282e2e7d1cf7411791d8e5038e15308d6c5f1389be4c5b93f815b5c46e729b2d3d73941d1505cfae6c759f1a861884d2b0a30941b193a3073a649af05ab377bb1075a212ff45b5d5b2dd2dc02c90b5a4eed9a9766d60cacc2020f)
(.win [0x2780f1ef1913ce,169098160740,594751075203,2708495985715,0xf0b78ad93ce,609803095091,984839410964,0xff56505b05ace,5375270908406510,0xa0b78e5912b1e,0x3c9b61aeccc7e] 0x13e6820d759a1167d85681b97dedd607b8f601e366b321fe607046b4a00bee3c73bd6928e277f78f697b9f8f0c0735368645b0bb9edf83188ec2cbaff98762b743b8c1cae4975d5661d48c6555f00429a302398d62cb918312d924329a20172bcfc08241027f8240f897e247ea34616c61d4c840304481657444354402541f4021c042d2e383bf401b490463e800ad22799fb402d0a12033cac8ea631b81d817e02a52ec4de6a0b400ae670b8abc0c08bb4164fb203c6292479979f031742081770e1c0b45808b2240b2331edb846043c9e84a133440ca0816287d214c1307c6 0x5c02127be2f8c1b094a20390f8d430b1d8c8423903a4720a8fa0f8c55ad701453cd6bd2ca7410d3400365cc742eeb44cfac680642b73af483a326322da6047c2118c21083df0800c3d15a8ae8b56a2b82c20208))
(.win [6967085131699150,0x57a32a26513ce,536294509619,2997826677811,0xbbe8e8d7c5ace,0x764b37f6cd59e,0x92fe49390d4ee] 0x200e18350edc5a63bf138c7a4ed4a255b70805b90bebc00ae8a28fd5b49f886386bda470af33c7199b133168f968116c023bdd65b26db2a4296d3321ceb1598eab8e7a6dfea6dbc5742509a54606c5ff865e3ac9ad6b696ec93dad7fe229f8d76275fc5c37dc1495095ca7c0de1e66bfb1d03441f19e8b5aa0cfead04e29452f18c961e04da1de77417a24eac9765ac5ab5cfd897e0599dee365d1f44928bdc7a2cf78c8108cbfb1e27fd7c817a2fa82841b3e69323e05d0f0fb97fd531e04ae4c770c525ccece6de52a5ca640860d8ce9f008130746 0x2b893e108460f84210840b5542107be2f7ca0f93c0a1d2b29b60e736555c407eddda4a2ad462ca92c206c6127ba2f74a2f83cac1c6117be107c62f83c1e206)) (by decide +kernel)
theorem c9 : Covers s9 := fork s9 255210141421 (by decide +kernel) c10 c11
theorem c7 : Covers s7 := fork s7 238030272237 (by decide +kernel) c8 c9
def s13 := a s12 375469225709
def s14 := b s12 375469225709
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c13 : Covers s13 := w s13 (.cut 255205955309
(.cut 375234344683
(.cut 238030272237
(.win [1359824604211,0xff97844c3a,82596970085297097,0x8fdaf44086c439,587798783291,237466358730,545668815443358,447499213515,0x50d2b8f28d59e,0x5ac694d646c3e] 0x1bbfea59689dfddb93280266188f861790a9228fcdc80e89394349fb38ef08a3447d51166339dc44e42e0ab88e8e552ca1e0d4b1b6588058ca4a41655893f61105d245e1322f88d3562cdbe47baa89365690ea6a05cbd0ec5a6748a486d022233b7a1634e29fe362ebf232f0bc5d2c94be53d79fc34f0161c8242a3804b7e2d53a2c071e41d47e8e7e769c4f1ed3ebcab32fd7c6892e3e63856e98d689f0a0619c02bdfc4b28752b2e80d721ec844291055e7f773c75ab7c1cddebed7ad2c6dea5251f7f0160f4e44cd675aa4d1cbb48f008110749 0x3db39f06cdb19be107b8cb392cb41738356f9543b628e93cd87d2cfb2ca15e52735d66ca506cc3a460f93d337b6d7d2816205)
(.win [2010296667187,0x1bd8739b5752bc9,396829692877,1819220143165,0x1130210d905a093cb,371107374025,754166900027,0xd5924a1eea559c2237331d3615d312658c6,344378085528702,324845272404942,572183150908478,0x884ca0f28d59e,761302376012494] 0x2509cacb5eaa1f2e3a27317707a469840ef117e9f81adf4a745d8565b240d9d7d085faf000c2105073d935611287d6895bfdbe1cdccb190d3fd1d295587206bc5b4eb6a738df4d21a677fa86107c4401d3353e06073dc6cf44b78152b07d4399c8cbef3c77fdccb4bdfd6e645ef94f0819db90b53abc4d411b3d00440a9a3ecb60b7f8098b0c2433ac42248381a7d2298cc10f7fbc8e14e092bc5842403c34d196315dc7203241859c30ce10400b5427ad208ba92c2a09066fac0197ea0891360cb2200542800c13a080d0715cd3010034f344aa7822a40a120748 0x903c2108c22f8460e744a3d05d68ca51af7c5f00b7d2f03af4a427189e92a2f9423183a117be1001eca89748ac8c637fac1a205))
(.cut 375464508269
(.cut 373321291485
(.win [0xf6593f681ec3e,4974895483955,0x3905976816c3e,0x3f6126236852bc9,701887466553,0x68913f67ce53e,1640386057441,1709961976523,5894937778891,0x3025845a5df07be27aa32977311f2916,4121181891329,1301426809729,303466587451,576216904053710,0x6e5b499e4dace] 0x1a1a5abf89176f1e04170fb4ece2d82d24876e682e15006f7db81439f86560ee1a207746b2a6efea22960d1d14f1c165282825394a3f764a39129826186830ccf459cb729f38b7923e20ed32029b2c93238c604f39512a24f5fb55e357d515def86dea2fb23a44dd3a82a7f69d8f5e102bcb5ea72accb5ab7ffbddfbb9917848cde15f1a76b10c2f592e55b2676225ee5ca780932ac2402341bb65ae211e7e73a74ec804f3be291b67b1e98528c660fe27fbcb5d640dbc38ad719a52ee38814083d 0x225bc20f7ce0e8bdf3738021eb19b0d665191c49c058d6949b183cd6a51f40097a2ed180671a42bd1a0f6462f7c1ee9be128b80241a79bef7434cb9c23c2ed07c2118be0f8421000e6335ec6db5f5390280a8d39ef9c5f28421093820209)
(.win [1650448190515,20500055157822,3022728731339,105046395961,0x19b596236852bc9,122004219195,0x5ca8c99c0d4ee,0x64e93f681ec3e,0x3ff13f684d43e,546107673598670] 0xac8b7fa68cec4188b351c58ec109b0f410ace99a1acfcaf0b7bec425c9a3ec16cd66b94b9dd88d8c9a2ae7605bfa6295d5561c6328bbae01cd765c86d7671680fc63dfef7062a607fbae1d3ab6c44a33de05986cc62855baa99373ce7174e69a4077955296d9de2ab6b316543832e7aff51874bbad5b961619e84a6c1bc0d836dd08afc836cd18f0fb54ac03e418c80d96a17a5dcf6f6b8b397a5185996225206b0f6c10188258f9d04cb0504a244de90027d832a8029988448088c529c6975cc13a8105c9153260e2d108e3697ae813c9102babfc41e01c1b104a111548f011d108812074d 0x2843eb874ab19bd513732c5f38422f6c63084018202))
(.cut 390262086491
(.win [5178874948669,2584695852083,0x4ef650a816c3e,873288733645,0x904e6e24d05c093cb,0x3432b6236852bc9,425548651211,0x78679f684d53e,0x3db06c42cd59e,78424098157806649,0x743a5f4fcd59e] 0x13664e43645a138562ec8623bfece33b37d8d56484a14ebd617444d77fc4421e77e5dac344b08879191f1725c1d3644545a6eec137a35a4be4e8dcce56cf9591b57b61bc93e54ae6e2fa1cb86bc7e3e93ac2b77b35b8332101aadc94dab2bc7aa6961b75c42d4f5b33703a86dc59248d6c4a5a602806455ed8785800aa42f099cdd59022e10ccf114abf6f79fe2e9cd330362a0bc2268991594f27f5e30fe0391ca60b0ff78267db34b4749053997d0b6455fbcea5d664de4fccda0a76d933eba3951087c8b246991bc385004ed4088120744 0x615320bd29d9745715822f591eba9216caeaaa4605ee84def945ce941f18fbdd093e118bdd184035dabd92bbd8e7c1d768310ecb9d4d1d588a9520caed463dd353551d5620414ab23bec675e296581c208)
(.win [914402331706,0xfa97e0cc33,94043850368429001,781356995530,1515740469963,341877789642,808295412611,0x228954d4086c439,731699059414334,0xf8403d6706c3e,4813954139319358,0x98626c42cd59e] 0x28b301fc23e96eb31e774018b27afe67efbc21de1f2f06b38ab11f57756c4096b4e90a0cdc58925ae42bd2d32b69a675e102716267028bb4a16a7ebb340bfe518c1e8a775451ec72a66f5ed736d9b5525b75f022949fb576d26b3a6dedc2cddff404e1ef5ef8bc45d674a182c3f5294ec3ac0825653c5a12260d2a745733211dd801b0311103cf645cd0d6a0be9d04c5bc9b14e7bb1800721335ba6030087410215cd1a13742b85d36c309249115480afccb4c2fe0167a70132c233098445860903f500a1207c0 0x4291d60b00ea98d592b07ac22e63726cb6d96280a5055930b421292591d19c1f17c2308420f84031d0a4d51f9996b25ce1604b53651733d6557445a105d5ad5d670a42100efc6164becb7ce2b5501a208))))
(.cut 255210141421
(.cut 252823657179
(.cut 252823582429
(.win [93621904696,0x72b3f678ec3e,127700133943,202809873352,0x3731e236852bc9,0x7281ffd873f209d0e0d6c539] 0x130cb65d2c23ce7ed7b90c44952af4dc02bc8854c2552d784748a9b47b34fb9abd8daadb502cc08963f896e15ec0c5961a0026718004090be04ca45a86812801a90c2590016889cf1fbc871166d0d41f712c2fd615c922f64c1249f5e3ac07829938f181a3418e400d48408c412112a0c11c828f904aef06219084c0f05af 0)
(.win [0x11ca6196236852bc9,0x344f2d3f678ec3e,298726835426248,31981543429066,22636069440570,0x92348752ac9,0xe797ff856837,0xcba7fbc404156876,19150114482295,9974558028518462,0xcec1b5acc539,0x29f5306c42cd59e,0x3a0d23cd4086c439,0xc6ebab9114d53e,9318386630448542] 0x5e91571b928ca3a1b0d82e3ad42ca33ae9de4dba11b60026c79b4b12355b93165d286920299d07e93431649da35bcf66d2831fb4113543578d3d64ca0f29d8218fd6d881f70055cd1927a82e42b3c2808f1d9ea1beb43d0ec41e939f24b4f9d217c011ad6eeef781929249165a1789a9c9f13b3305376f4d2448f30ceea1c5b4b3bd0db8cd0e954ee97f44ee0ffc5ec68ed314cb88dace01c6e4f87de5eeb3d2412488e295def377cb50d6017b2c3bdc0c946700912ce7f14629138df0eb7ae4635685d0082b8a496d352bce93555194794d9dc50952323a897754235eb517bca3a178a15896e49cc0fd9eeed9b1382a013cc4f7be6a9067f6cf652c5feda1de553ef38c3903e0080b1a708b6caf18a190ac6 0x28c82e099491a8247e8625997e8867a948e29e369f9cc5c1c282))
(.win [293669553368126,0x6460231b5752bc9,5750638038074,1910533317688,1861521294649,846868309304,0x1d9bafec0870ac9,659882624773182,2668762043336,0xe7d4b8f28d59e,0x955afc0716c3e] 0x1ed4c2d92374af41cde555cc4cd1d747d1195fb3fa109216e80ced3b5175582b8b83ac5426a3543bf96e0af1bf7ef66950f3ff0951428604e704d38390026d3b00a08ad9a9d5d691abe9114e95d219dc2830110cb8548c002a00322f63cf644f0ceb085e862cd5601079b0627e710054d081081e5c5d264586263ff14cd20217dac0c6ea4004af90719c6704159424006460b7108133bbcc8c4440c86810d1a02261b1094d4a032db758c72007b5a000870480a8843b47163b520415d9a3c311a068b8ad0d237dc0211bfc0cc1307c1 0x87cad3334d30ead32490d765be516d9c16182))
(.win [866595687475,93648863665400777,3491758609357,0x3aa22a26113ce,1276693769277,464073835833,0xbde39f345ce539,0x5e7f39464d43e,0xeb9a1d2ac9] 0x15726a037bd363eeddeec2cf7641724f22b65aea59a723de347168da4e2ef466f70d8f994170ed034dfc7a643294b9485670bd6887628d9eafa94420084b0d4c04105ca168c8a1799c80800ac407fd08b800e1c67461026a8003b9a81d86066dec3c391840761c0f3ce228a16598bd05011a064150802022138c620b48c894f82a7f7c38f41920dd466e3d0428afb62b175200bdd000e110731 0))) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c14 : Covers s14 := w s14 (.cut 373321291485
(.cut 255210141421
(.cut 373086403419
(.win [0xc2251b5752bc9,120083780556,413221571642,728256031681,1221931570124,201850414136,4385038701518,767854953785,160914549449,171850427452] 0x6a3577114fe22779afe33b0b5d8c4bd845e0a13b3b55798f51f2ecc2bb166a59c5138e9a2053925be62e31627b0ac84cdfed2e07a0ef096aa22e7aba29dd9eb6372394edebad0e5d6519c626eed72bf176242cf7498ab451992e00efc3dfcfb53902890560933f7e5c698f97b7d711bd86efb840a2bc84152a2a58f11ca7c93f4f55200adf08642486bc0054728160194008834a00c4f12352cf002aad1c39718a1106b9 0)
(.win [3515576839228,8883046978508,2908957232179,1590230324170,0x8cdfa0b4d59e,4070618770177,1624189250433,1126501504225,2728923765451,2662103849675,0xc4de2c3f4d59e,0xa71a74574d53e] 0xaf78be569c53277231d48683421919a8f1667e1843e40c1bf6ad1fbd277c73051940d7e2af3827d25a23f0d464b7855074eddc24d24560511df89dffc09a1ef5a0021cb28a57ba3fcd38c458e28e87e1f26adac55ffd33e40b36c0b7aecdfa1d0c270f8ad1b36bdad2635244943b0c0b03c6be30f26c1293afb41572353177e0bc779617c7c63ebab560643f106ba6decf6e6ecba5ff28f038adb3f989aae3e4ee7e1823bbcc1bd89ae9e5d35a8861b9ef495908e6cad2dd906c6f355f38259c589cfd27b22668885d150ae28a0dc03b1018a1307c3 0x3db37ca106be309461088c2158c6f0a40ce94a9113717074e2f749f08d181213df0aca1175dc674053e7be139422fab92f8507108c6108c1d18c1d108b35692dae4b154cde43184defad610631d39b01c208))
(.cut 373086402395
(.win [0x6c534f8a513ce,7111793395962830,1991203671091,0x29059f9b5752bc9,1618920926259,0xa0698f28d59e,1691061634361,97254692738098489] 0x317d90f3454a777665a870134366e8e8d60b589f40c7a2179f8c8c42b7e5525a1acee779745660c9cfab228d0c8a720e438468c3e812dac94b6aac4ec138a1f68abc401b3655a73dc8f3a3281750528e068e08f175c65c7e67e924966346e7952bb581e3d98409145d32417e19de4b71207141dbd20a2c04791a2a07ade30300c01174591567006217ec6bed8845253082239818dcd3858e21828d008c1207b2 0)
(.win [0x5c4836f1513ce,553892236339,263429876787,0xd665c574d53e,0x7b9265952b1e,345063893761,0x5ef3a1614b573570a3da652584a7bd5da536,76162909394334] 0x155767548bc235e5ac883a132e8a73a6c16673feffd4ca6d53aef8035274a6ebc3c008f2d9fcb0786d3134fff09c7e2b1f89df5e916bed58a77e7870a0d9a20046e98a8cf6e3720b06da635f0590cd242d813ce58aa72cff53940383fe870f1bef599f03b082a31145613095b2b2fb4f266c134881149612cc002fa8308d4110d285435820f6120ad041db404ea184106a6335a0c42460b6543092a1717b165c1d235ae2e2c39051e118a1006be 0)))
(.cut 373086402267
(.win [73166280250782,416535703508382,38806539785454,0x3b5f90e09290a523d3acd546,0xa79b8534652bc9,2806868700286,0x6c9cf15544f4a91acbe0d7ec3e,72747766082686,0x7b7e2053f20e77a3d3a16c3c] 0x45c5c8bcee7516586b4fbde5a9751d5fb6035b0cc530e15b937c66e20e9b63931c14b0da526c572ba77718a9c3c99c27b1bc2b1a93dc834ba53a91a25008463a4014ed6014b8635877d5cf95a83b95a27fe5034d1d17fb1a03afd800ecd95750a6b3883efc83f2ec33db8fa6798f8c5d125366a4892bed2ed4c30957cd0ec5b1ec131544cfe723ec4974c3a82c00636365004c15320c435a031f9b87288334b49b1d34639866b065414a080f0640 0)
(.win [5560179715123,4219419020339,3123605222275,0x3cde1c534652bc9,0x4a0e66ea6893ce,747972644606926,0xa671d1ae4d59e,0xa977692ecd59e,6008807765627966,0xcd4ff9394d4ee,4969106873046254,0xe0292e64d59e,0x26ca2dea7c5ace] 0x35ff75afe1064799504ddf567867d6829536d390617fb350850c762290634c6de399ae245a270c4a02051c20e9b22f02df77180b9178c6a87507f44de05d07793e3fa7b1f87a1cca8383202f0775f19f249b4932c824f21b3028727056d5aff0ccdc6b5c392f2013905ccd3116f318b59995ecce41548df148098c7fcb1b66edb75357a438b65ebc329c02dac587f39cf5d033c42023fcba787012e9e3098cb8b1a1c48a275c40278eaba3c710480d896493508560c00901060d011010004c890e600119d8010348864147494b15a013a44b713353d209b718a140843 0x575d9d4d3af53396f8c80bef1363f1249b576c5c18171b41ad931ab8de35022a6c9a88b1740bb31c08cccd8c9564a9d2b24b0d4d5f08b5f17c9b293e4085d694e6da496377e8a0270ae24d5e146bea4eb4724463083e2f7c63084420209))) (by decide +kernel)
theorem c12 : Covers s12 := fork s12 375469225709 (by decide +kernel) c13 c14
theorem c6 : Covers s6 := fork s6 373321292635 (by decide +kernel) c7 c12
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c15 : Covers s15 := w s15 (.cut 254971066093
(.cut 373321283309
(.cut 373354837851
(.cut 390501086957
(.win [4105411548609,0x713e50534652bc9,0x9ebfa9478cc7e,0xaaaa553460d5c6,8873679262668,6657383388545,3198235755833,4854908021820,0xa1e139459ec3e,1473302849590,3651849441992] 0x4c6fb946e0542a949cbd385aad249b508061cb33311ebd514d064a700c61199f0f9720fabd4df2d399091c12261a3e4abefb8708e07cee92934eb881e7e7eb52106005b817d66d0f306d2099f0d182c6af0aa05a3ca2e88b54863ed38494cfdb537fb1fd3baaa74848af9846c4b8eaeb7162473d404ef52f9001993c5da29c621d0406c9e77321e0b7fd895639b5cdca0226d192c31989d41ae388a2307f2d2b03f63008df251f6086496a7e18cb4a130836 0)
(.win [83512740846840777,1622907868545,213674437321,824496450614,0x344acd39723caee0e32e99e97312258c6,697381995833,178363355590,0x3949aea653ace,0xa226ff3d093ce,0x44e619478cc7e] 0xe3a3322f981bfbbc998b2726f39ba3679923bd27edf0ab51961436d044527f9708c2e45bdc90d7a35962a839700529b53bb09b371f194d65f91224a0e864776acd46fa9a3a54e191fe6e7cbc50ceeaf57ca823fa26fc3860f19c70ebaf8b57c88f84c63434c76358449c9d74b12dabddba8d2744d22fcb7992f83b002f013682b7ea930e10800bb034b36432600c500091c0044c7204608304353f04a1106b5 0))
(.win [871386300847054,0x87be6368cc7e,462191121793,0x5aa0d4b3552bc9,474191827102846,0x9ce2766c93ce] 0x5add43459acd54b0a848c9dca48e3734760b5a6c632143b94ee30bf8608926901283c5a646df5f67768a683a929b2c24d88d01e475d013cfba97c6513c6a3aaa42840560b85e7c8d8851c14c150a4666275a2aadf4d25404809873dbbe7456908a7fbc5c3d524e3ee4ac6bd3235d5e4c12933d209c88f1b3b14cc83682555bd8d24ef7a0ccc3fc7aca418a71c80f0635 0))
(.win [0x66561c900d5ce,2417127904580,5329714743382990,0x7d8ac873533e536ebf70890de55cc,0x81858ea1133ce,0xacee13244d57e,0x66228e10893ce] 0x6121ddbd6c54a304d1da188d19907f931ce69c5285f5c1784174457cba2c3a220be1fa621d56049f8a27c5ad75e28892373c4050ed197fd98f317fd4d8aea5428123e43ea38dfa50ec471028eb3ead0385bc6944b3376703f0fbecfd9099d29eb9b161d95e59db908a0dad30718c272c0bd91abfd5f5769fb555a81c6ddcd52cf9789906dd608aba3642c6e2fc2f6049cc5af3a362d83b73fd99902e8ffa79bda52e5ca88e6596112d86b0ab8ea8802cd5bb06f964c23ac63f7da2a707b0458478127cdbf1640ad88ba8130842 0))
(.cut 254970551147
(.win [8853237871491,0x90ce2ed20893ce,0x707319c61cd59e,0x91fd1086c7c,0xfa02a8ea0893ce,0x247428e11133ce,0x8433b13258cc7e,0xfa6d16d21cd59e,0x73da6081145ace,5981023884356558,0xbcf7b481052bce] 0xf094b7b6fd362eeb54e5d6f123cfd96f441e5e0d78090d4bab2af468eabc1d7c9f0a1074578f04f0b2ea9de1bfe4faeede92a7fcb8ddfe53eb6dc2ea6a09979401c1836093ce40d4636315a8071dec9ceb171ccedba6ef07755d7b9ae0f4acd8c5adf7ee91478ea519d4ee632945aa4b5defb43545bf62523fd8382765a8a0346975a7675c05f803ea2127037e34fe050c5280a0c693f0ab4f199f84e8c30e2f4b29971ffe4e25aa5c5cf92693799736406c98fd5049308b2e2c3496da08c0284224cffddfea43c78d808a72feaaf61522801ae053616ae96bb0209f3b320f2fda0b647880cb1dd9481609c4 0x2e1dd171abe2b8be757bc05e00c6a866051561aea5a9acf7be108464f7c62f02af255c6f30506905418033b303674312b1dd995024205)
(.win [0xf786193383,0x6a72e3cdcd59e,1537782878662,584358236019406,0x10ad9f67babd1c7a85fd9f3654d5a536,268217405894,268217405926,546668577082494,85916675196,519423224886,0x9d44c81052bce,0x9d2b5f8052bce,0xdd928ea0893ce,0x41946d21cd59e] 0x9f9b523d7006befeb4ca31bc1b99c46cb9b7375b844f31189e667f31f28e676d1935f5385f9efc4481346e41502303d8435b9f99d58a281a712133a1fcbab7ce2db575899e73551016488a2be2bbbec8b3c22c19817563612c4ba5beed293970ed18b977a6a1321bd73f075bfd60251053e0cff364924639946c309172a70debcba8918782a9acf3875af82496b8d4d4b87c839defff138154a8ea02d30a80050062217d17100289ef33c90e2d8c8130838 0x1a78269a081dcd47d491aa60ee20da553f354db934d43e5f6a18db5659ef7cd8a7723f2506cb252c2edc4dd9256567197e88af561be46012285))) (by decide +kernel)
theorem c5 : Covers s5 := fork s5 375469225837 (by decide +kernel) c6 c15
def s17 := a s16 373354838875
def s80 := b s16 373354838875
def s18 := a s17 373321291485
def s79 := b s17 373321291485
def s19 := a s18 390262086491
def s56 := b s18 390262086491
def s20 := a s19 254974737259
def s39 := b s19 254974737259
def s21 := a s20 238030272365
def s38 := b s20 238030272365
def s22 := a s21 375468701549
def s37 := b s21 375468701549
def s23 := a s22 373321291627
def s36 := b s22 373321291627
def s24 := a s23 252823657307
def s35 := b s23 252823657307
def s25 := a s24 254971074285
def s34 := b s24 254971074285
def s26 := a s25 254971074269
def s33 := b s25 254971074269
def s27 := a s26 375468709613
def s32 := b s26 375468709613
def s28 := a s27 237794932587
def s31 := b s27 237794932587
def s29 := a s28 254941182829
def s30 := b s28 254941182829
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c29 : Covers s29 := w s29 (.cut 390497490653
(.cut 390531045083
(.cut 373351176027
(.cut 254971066221
(.cut 252823133019
(.cut 255205955309
(.cut 255209618157
(.cut 254970542941
(.cut 375468768107
(.win [0x53dbb076f0c8b3,0xa008d618041acb,0x2b8da933a51acb,0x9a877251b4fcd51e,9041415916561176,0x1058400cc5f5d2b1e,9525946312370709,0x49c153988448fc,0x2b59aa3848d4e1,0xbecee39516c35,0x5cd0ca3ae8951b,0x73ac28cbcc539,0x4732b5d60d4e5,0xded5b7f23a2093ce,0x12c9c7c246b093ce,0xf0b2c9a2853093ce,955189905142659,0xce41da37d370c,0xcca0c4f568cd5be] 0x58b81042f606214dcd079e8a3fb40596d887c24fd13c598179e41620e90f406e41e890df74896c69a730160147dad6b2a43f399ae55f124245329c1dfdf1bec8b0626febee54be193bd9d4cd72ac71ca0d3a1bb26a282c286a974464fa647beaf3f05acde769d48c81b58931c590997c8c34bf0204df7cf427fecaba8a2a01c0b833007e589b203ae6afaa95a862b8bdae28d621cff77e1de61d27ea2e857dc72ed188109891d5781bd3c941693d38548b656a0bc4401bfd60fc460c8a045a01ead3a6adc433cff2fd657660b75ee024e7d12b518d4062f8dc2475d4aea3692af54a8c2cc6cd56ac77476cfacb718b72a3b518e4742ad56a295625c84a18beb7bc08a1f0db6 0x1df29f1067c258602fe73ebb51200931ee6fc0120b829ea939a84669bb55938720052620bfc000d94897069d5a9123164aa09e600575158e801419441b36916da29a1987059c1f689dc452c160e0795c07bde68ee217da40782008b9f16f018c477adeb8c60e76a388920069e008f6227b82636b8ddef8160869630791ef80e00769ea9280190a8065085249791d2869b482a0080a1e81814ec273df8769ed709fd84a1a90a006f1f090406a2c77a3a792018a9a870e138c20081df377806f107de03861fd696328a5e67ca1b785cf90f12e6e7f5f67fe01812037e2117d9ff829fb7cc2c48c)
(.win [0x8d7e34fcd51e,242525250875,66009744698,151088055609,0xdedbc6b093ce] 0x21c0c929711bc3cd1685c0843ac610dacea80d67e80a3a0acd7c40451359706cf0d8a6f07ce6b6d5a20e3b7da7e64e8d768b6a2c5bca905cb4fb6a8b4cd66b13ab74a96690334c4753b6a095d3962a0ec4ac282cd0949db844009a414b69e1e28a2a26600dcb038efc0b28bd7c27021e53192d92a62b002ab41506010d98084b44156408a602b3c18953b000fcc00e0d05b5 0))
(.win [38783745018108,2110478198070,24914754542283,18663998036683,0x967dd412b01,2734091195413,0xf9078252a15,21379300008728,9261012825868,3979108734181,7976542842705182,4577254795315,4245928373301,0x6c7e6e93b4d51e,0x7768f6356c93ce,9471710222534,4536355853486334,3721105529062,4079007618145] 0x51f887fcee76cdac1e249ff7bb0e5dd2d72bab720930ba7e6d9452a45c55b4c77ea2b674cea045cfa4d2e4d31afc9e55298dab47958b806ce94e58831eeb3d598caf43af83e2f9a9675cb44bcde794b9589bf54299d8f973f9a6dcfe07076b313c16dc8b98076dfe8255994a1eeed441bdb01c78d08859b4c382c0be4ebef3d645a1969753636812acabe452bf2031dc14a65a29a319f792e0b541848734d01da86091e640c1f7409389688a32d54c6975880000f66973c62b4985064d0224a150936 0x3a8eccc317f2b436c5621102b7c5e1cd9f5b15d81c37742304d27094d6fa010afd21d1685d762b6b446ba746ca6993a70949ed2e0e639f77bacf84daa04394b0786b51bfc4c66014041b2ffc38aa21669c423a0d93d36939f173ad379107c5ed9c5f083df20b75ae17372268e4031f1b3f4a8e8bd9165a0985c2020c))
(.win [6638471458900222,42809585879219,28790112930044,32926246181579,0x3c39f43ce893ce,0x29209bb0b893ce,40168998605509,3353893512470,9367768900923,36709533295384,9392267540236,27078337764043,0xb06d3e92a15,6967264097155,26108117932230,6094436772553,2951221925093,6466032948449,0xc4921212ae5,0x558bb3726cd51e,0x2ddb3b2f085ace,0x72571c7568d51e] 0x2d65c3acd138b74354296b22aa4ec488a52812d04a8775f18837edf7ac77c444003739a7419779fa54823ccd49a5e3ea540a916fef4dbc5aecb0b8288353e2a5e159ee649d13a472090c3f27cbe056c7e91c2d31c7cee8064ccf0c94ba45849c0afb161a528d2fbd4bf5784a891c69572c83616e9f725e9b306310aac9ccbb21c6ccac1820b932b03d26180501981346a0011888e4a368c0a2af5344bbac029761080b384e346fe2052e4785112fc878509f082343985012c410c150934 0x11cdc9f18424f7b6128c0543c2353a72c3c64967ca32d6eb9356f54df2d4cdfd37557dc9f24a108482bb6683f3d0a7fde39508682e10bfd6aaba12806c513a10955ce93e1182f5c4d18a83a0ebce5173966ee135c93ea71232bccdf7caeca31c96560e950a6dde8e6360c6c610857fca41d09b2707c18dacc6f91a8a5b9b18fe477cc1e20d))
(.win [799554003098318,506742454916046,0xb20e12c011ace,0x2dd803bc0870ac9,614494799762382,0x83ae0ac545ace,5012262523589,2867092834483,1535653202172,0xb2aa9180493ce,0xba4e95024d51e,3249547848421,0x3db048635687e,724308667081,1675611677464,0xea1a2d6833,1447979461141] 0x1099c415015a1fe8010000051c1daac3fd39a84847d44d590860fef5f32824bebd423bb5c1f78b10104e2987a60bf42553728e5886870e2adda88db85081a326062878740a8309950466a3085020891e0d976523b5209f5a909033b00571c40a6c850f932a1753084580db8a97142249604f2091b2e35a0f5304341a2046abedf93422407f40ead40af0a868caa98352bc60e2002f9e8690b99c3fc4e0d3d517dc8f0847a13fa20ec0184e01898a76812f1bae08093833d5f82c834d0b3639404c1207bc 0x2f5ae96ddd58b9f06ce62d6e8b6d1606358468f2e131a31c3e787c15580ed29f06372b6d60835818204))
(.win [4459532437683,503614854369,1579935672853,3361147491277,1217656296391,2080903031869,0x4fe7e2ae0d51e,0x564e20b20d51e,0x2997b3c0a0cc8fd2aeb,0x3ac1bd19afda012951b,2957619255494,0xc79eea7a05ace,4773913930025214,0xb258755c12b1e] 0xe8eca42a82b3ddced412c7242e8e0ac8f29f919f9a48a0b4fc1088866e262ce5371133198062c5175c606e41c3f53d21a37dd91805314340a1ef2a0454ee7f034b89888ed142e4fbeba75792d7de074ffb3b19356707c2200361e333db662d04c71102de26a1ec5e5b175c71017bad183adeb66f6e870fe548c266434cc5e536d563c9861226cd4edae7b2a047cb7dafada9edadbe1d47ee4d5051cd976ea9e6803e7400b35000f26414f6010b8983850a10787382166080ec706a90b00a12073d 0xd888f9d9aaa826623855600b969d56092466690f8b16c0ef44ea5a96b8e27df7996846585f7df85e8e47dd8a5729d189f81f7a37617a28a0804758de86289d8e371f9606c1c286))
(.win [5895067551996,1852709090179,1616779514755,975926798104,2805876466456,2259840424166,69140764870,1167417223913,183725009637,3859715757955,1795690670789,4603581377045,0xfd78f56833,3597489223436,3369914651669,0xd00b2e7993ce,0x94bfaa6ec5ace,0xcf1e3059cd51e] 0xc9d3b440782bcc8e3599025b9ec8e339e98b3eb0432734155dd4452844bdaa51d3a512baa31f7bfef025e414e4553d5d0a9b5bb584887fe2a73b2ac6ff3a62f1784232e8e2099c964969f51b81b27ec955336f64d38f47da96ddf9b6f71d76f0a8c9d9f21e32ab178d8c8d3ebb5db0ba1043e7e8d8c81d21e9f1bcac75cda320d4ed848fe0d9f760671bfc8b5c8bacd2990ddf24c2a6e5b905a288e189723e8a263ddb1da0351c22e0bc5014432ac1e1ded9d46d022c19a2420b78222ea4325e46690ea48a12073e 0x813f138ead7cea3f3b2c5c04d4d6207e59e8a1d7e57d002ad1bd55f6251c8fb2ac6d94f382182081e79f91f6e1886bd4103efbd1c2f410bef4625c9e7a486092279c85c6e40f610c0f3f2b32c5340fb2f76fc8207e085e8618a081e7c1e288))
(.win [1884642101500,0xf1113028cc7e,0x17dcab4bd600e4c7c,544616310835,0xeb926d84d59e,745146230035742,0x9d2e2b30d59e,0x443042e0cd51e,88996822177086,382416020935630,0x25acdb5cca00f13cc,640085948143566,0x2526a5e30800e17cc,960407034054] 0x5725f0299d08974f450db61cb12dcdcbf594067abaaa12e5b787d71b579717b761ae61637891d300558f0dbb1e035f5e9c8f31a80b909563f4c26403099b7cce61360369dcfdeb385a7ac9a8a2fc416e4b1b51c021b905ccb9edf98ea6f7424e033070298a411d3cd77e4a2d8f3e60301eefc1a2936544e1e118b5220f757f2fc3c7931792e1b3a0390c45cf9c4a851a426f6fe0376b80248cb28cf196c89fcc9e701e96def2a49fe48818bbba926ebe3cf73b34d6d3a8a2560021d71111e1ca42c20300f1ad418dbe1021998abe2c012a62093120a110749 0x2f6cada92cbf9acf1a9343ec9016102))
(.win [230837767219,249491149032,0xb6b319845ace,883133885209294,140050535299,202178336643,215203816726,556954862873,113781266662,0x3929d1da06a52ae1,134135769141,206015653939,619614329030,450345535326462,295726665484542,596446830236622] 0xe3661f0210d9dd2b8ac9f76af34ad7199e778455ed19ffcd47acbbb0ea586cbf9bf5885ad67a58839eb7de08b450e2de5d0c2a7b0051b7f42feed2c8959565ce7930b7b62f58462b3ec485e8bf6ef0f1c3177432ad95ea01fed7a09059f8022cccfe8d7ec5a4a2963cf286d1241a29e540e98e31e5e3bd2f090627ec51358385e8213e1a5ce3c79bc2a76e0c26b895ba6838a41219087352331f75c460c319dd04bb08313ed04a0f05bc 0x1fe5aa53e17e99880e181))
(.win [7530003768906702,0xcec7f94bd93ce,3462425793768,6902700911125,6420639306773,5822210953448,0xf53bc12ae5,0x297c979744ad2aeb,4362142510131,0x285b1fb1505ace,5351224153987,0xb01d41ed05ace,337882736691,3586684957571,0x299122d119600b4aee,0x30e0652b8cc8fe] 0x221ab0f15c85cd2b5aeb4085896f750d5a57a2b670f70fc2b5647f7f4b50c1727a4ba8ca617273b575f46c40d36cc55bec6c610e4d41dbd065a3b64f4831ea474a4487de202480a775e7180ddb603bc80557179a88828629b43fcd0172acac892cd5181155add188df59ce35415436b81f31ee7ed5856d6934de8e3d1e84e0d77f5f24a6900ef47d61d00e3dfc5da78e0eb0ce07f1008b2e4cb5609a14ba739a10d50c0f6960059d5e5c8c0c1052f5004156400ba73c18ab0d80b58c4004c16a0457d2024510c4245b72a0cc1408bd 0x2af93aec6e573bc07cfd74f72dabf87bdb2b127269aeeaab5ab15d01e104)) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c30 : Covers s30 := w s30 (.cut 254971067229
(.win [8001336140420321,0x72074fd2d4c8f7,6065394616682745,8943117248284791,0x24178f4758d4e5,0x17607ed0fda04a0c8f6,0x2f8c2a586f969ce012951b,0x6d3b7142a4d415,0x2cf940c2016833,662234775759589,5679388216076821,0x5be5d7cce53383,486274557621127,0x891cef0bb53307,0x2a19a1a0a2bb12b1e,0x223535e627e5fb485d2aeb,0x717303121fcd93ce,0x269195d3c0d4c5,0x1c7c11f4995d0d51e,0x27df046214bd93ce,0xc88566f5a7505ace,0x30a03345a14d05ace,0xee62b15a8e5687e] 0x4adbeb5aa23093acaafd91f4637cb12ad30f6a110cec9d30df00287a7d0e38e54efa8fcf6147c178f8a0bddbd94d40180bf2a4ed66e5babe6fe913409ddeff7fcc07493c88cb0c58569a4b8408c06c3b6a5f11589fe474e1d42c40fcbf04a92a62ee4f867aaf24940232f10e4c31b1e133b78f8dafaa276aabcafd3afdff3e5dd7c0efc055adb2dde0c30c3fb97f2b6a7e5b55437d5c60af31bb20c782d36fc112db8d3bec75f3d1820cf86fe0fa98fb0e937d52cf52a6b2d66e737ad5e9a67a3fcc86b4132dd91b63276d467c0496cc03714f153a041b8716bb7694d0c73c6081f94c274260990779e0103a107d3c086a1acbe1818c200eb2 0x1c6587e346ee5c949019fa6ea00d16d98c6c40405a7bda27656db920e66e847162cb398a3b000b684fe606c95ea698590285b55fe4f5696f801bbf8b6fe8be674a5989556ca61dc5da2eb18069805f68696dc197cfacbdaf95dee675a989c01f495fd1f9f5499da988e1e74aa1c83d3792c01e1dacac44de3d7317059e5ec42006f21d778008f38b55c625df9f68c39e8a71a00a494762c1a14e70e147fde2905d38be118b6006c5f37b82acd47fa257bdeb905b97ce28881fe861c47000820e7f9f179e10969d68262a7e20084dfc680221b7882028ae307161d885c773e0b7ae2e8ec2362d849d38362c8461378601756458399e81383b95816017fe097ce0c7e9f37fa00802088387877682e007e207821fa7d6098060082a037c02c48f)
(.win [0xee81a4c8f7,210189994233,1150247842691,972785267591,0x20958dc6a2b485d2aeb,524224615653,160979036693,734921367803166,905346864149,304970504067,0xafbc9fcd93ce,0xfba4c92318,1856107787015,596908844869758,399934318643,0x39341c4712b1e,619081708362446] 0x20798efd490b308fb86599975d8d7ebfa043e5e751cb73e2af224fd9415cd65ead49ab9d88a5cfc563e125aae321bb4d0cdc965d4deef461a5dcff0a727eb12cae76cdc59ce51bb79a12ac0e633b842d8614d58e597b848f699cd71249bc5ef3fc50a1bac6adb5708c6c11d342cac0c2cacc43753d824c62e35753309caaafb0d6ecd972eb4769d420fe1b594336feec1ac7940b50d2c508cc0455c3120361413394349c59054102deb0729170087868241de084e90c0df680ba40b85de40628228705b800fe8244c1106c4 0x4e2f845f17463183e0fa497420e9c1f1941af78393d0833eb44e216ad018203)) (by decide +kernel)
theorem c28 : Covers s28 := fork s28 254941182829 (by decide +kernel) c29 c30
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c31 : Covers s31 := w s31 (.win [790684050200,0x4f517b2e92b1e,0x2e60802949c6755d717d810799ff4fddda536,621772068956958,0xdcecee82cd51e,2904466991845,1741188835861,0xc1ca3d3606492ac5,0xb92898bd68eb2014a2bf5d11a58c6,1430986987395,1380034384771,34460742531,865694438597,551091765271246,0x8cf9f19685ace] 0xb19d830a364f3d36828dc80e49deb95172d84606723f4e8279434431435ff4d5fb791e16a854e393ff4286e0beea38cb825799b26712df175b98f568391d3e7a36460dd713e27f0a5a9bbf66c43391e5987c5dc63e70234e30a016e40ff99f1bd3d8302be0338d65eed36153b98d474bcf93ba0dd6209b4a12f3f5f84f784cca17d8bde568e55ececcf40e7d151f1be87ea43cb9440c005d873bc311a080516b01621ca1f56195747a12d3e19b1c214a1207b9 0x21459cb5e7a18e37267497cb879a59c72cd6575679f90f889c65a6a7427b575d998f8ae08d452775a666b9fa8d666346b9e1ae68908627414285) (by decide +kernel)
theorem c27 : Covers s27 := fork s27 237794932587 (by decide +kernel) c28 c31
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c32 : Covers s32 := w s32 (.win [0x7bfa106b45ace,0x4938496b45ace,84060460264,459048015077,0x5688fac860644d461,826214910317982,0xadcdddc47200ed501,536177654971086,136821945219,97420102707,0x69e106a93ace,0x248067c47e00f2b01,0x1056fff1e06252ae1,0x4469296b55ace,0x539c506a193ce] 0x498328fa15968958c5cda9edb0f4e95596a1ff5366abfc419c6fba63373bb8562df4167418bf4022a63ed47a00c0c0e2cf5e3e516bdf4f6e5290e5450b3c863f0d66b298980d9886ca2ca02a3d6579713eba9aca9abf28170962129a78d9dbfad1c0f716fcdcd4835a5107a853a5da8330d437fb8244108af99c5382b0ed53f4cd0b0f04a837e78a260497cc03bba6579dda2c0d085c4a10b4b8c00f201dc594608201c630428982157f16d24dd2563820a1207ba 0) (by decide +kernel)
theorem c26 : Covers s26 := fork s26 375468709613 (by decide +kernel) c27 c32
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c33 : Covers s33 := w s33 (.cut 238026087149
(.win [77938870504499,0xebc4864d0e8,67389687649512,378235990647576,285493365337139,61835923739924,287882251376515,0x847041393383,0x67f464d06b45ace,97190451139733,515632231426660,0xc6933784d512,0x4e249e906a193ce,0x6907b47f55cd8ee,0x7ba4d06ab45ace] 0x39d790d5bbb820e2ed2ed9af2dcc7a0fa85306dc210644978e62dcb216852af48a5305f85399b9f6910b59fb9ce4a6ec77ce36cef6fe0fd6615a160712fd1b2c6fd99bece6d348c16d2d6174e5fe8ccd34c5483c455723c99c8294394ea9626b3eb6ccd1f49bf36107da37d6e3736fda8c2d18f2d608d63c1c2caccebf5ee5c63d41efdaea4ac2df4346878085fbb86283ffd9a30e16a20d232119688ce4d07cddbfdbdf8a3972ae01348be6910bda8f68f80bc03f28687c590ae2a043266dfa364ced371b9dea015401d0025f014822a159023aace45233f9201117b7dc28a498023d96641279373180190ee02b5f1b0072b5b04ca190b3e 0x835d1690e09c9f55ab3897159c5bc01a75b26a5660ae5a6141fd6db75e6801279ba4e4f2a6a072d34e2020e8d9c3810e09fdd61a21f1d616460de5e1dbe60ee020601fa0601fe06020a05fdfc2b2adfa0e0a0dda0e0dea01f1fa2a0c0854dee0df60e19e20df605f22221c447ae1edf5d61a35de0a221e0201e5c47599e1dedf60605fe06121201ede60c5ab65e60a09f1f60209fdfe161219ed64b95fe0205f21605ee05fdfe0df9f836ebe020201e9ea0dea0e1e19f5fa102838c)
(.win [0x82c7a3fd2a64,41347723875560,0xa95a4b0cc33,0xc05a2896b45ace,23224069181672,82961445999890,0x66b9d7673cd59e,0xe6c3f549783,72912365655528398,2997495032883,30021084877699,0xb9e21dd2318,1156205589379,0x5ef0b7cf052b1e,0x898ae3f55cd8ee,0x2ca969112193ce] 0x3023f96b000900603d79e61cbefccfbc5426544e19b99bb425954b4c247ae234efc825145d61267adbdbba4e49d9fe85924e3d7f87a32c9b6b2d682905c97eafdd90f2999a00e12aa60363d9cb21302186dbead025951b34e90b183a2a2d60ff7daf322731c3c47ba761e3cc50264b8ac53b192049f3ae6ce0c88486129c707a4b39a2c711f06288a7b80bb07a3b73fc193a00d48181dff31009939084d28080c4ace628ce6fb0b199ea228b9100490b80c189c392c9f6ecc382bd3c40546d900029ee0495317008c180a36 0xf2f8596d491f369a607d590e299a8aa72d91b59282d8d907418e06abbd47e3960899445015a6a49628ea81a8207dd23ce6e38da89ea215a0aa26c3502279c457820a6482372741fe89f7566a08268e089e964de6482481d8a379c81e8a567376289dd6658576a09ea7c5bc595e6758aa199d81c668252392281971e8238608e08acf59f89c7617db86382181fab7a7a17a58e089f8607a1702028d)) (by decide +kernel)
theorem c25 : Covers s25 := fork s25 254971074269 (by decide +kernel) c26 c33
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c34 : Covers s34 := w s34 (.win [29051449072334,0x5f58fd4c5ace,0x135f8af0469c0870ac9,401992046422766] 0x4b94da672ca9b8151a651e41e87f2ccf65572a7afdf3e57f1e56f8eed8d5771cd4f1bb5690dfbefef42cfce732bd4cc01f2caeb2250ba8d756103e5e7d4e64deddfb30f21bbcb31286de124620574f6f53a2ffa7a9d4abe25a62032d5529d267b658eed063f704eda17532cc92fc8e4d32b35388f07e09f210bf20e753054d5003fa089320a96200cc02242eecc0d05b5 0) (by decide +kernel)
theorem c24 : Covers s24 := fork s24 254971074285 (by decide +kernel) c25 c34
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c35 : Covers s35 := w s35 (.cut 254941182829
(.win [0x4faebce88c8fe,0x5a55bd110c8fe,546439313021166,1869952133653,960132835781406,0xc8c4634087283b,0xbf27bb5a2b87cd2a6b,1134557435853,278416954243,746479313246926,52150178765] 0x1d6f859d7ae7a122bee21638207b63f45e30e81164566147e5a349054b95e32bf460860be424702ce12a1e5268b477a9f0498154579cd16beff945f96e6e5a037446caeecf6797641c24c5ed364880345431b3da7ebc37dbc06d4027ccf2497a83760cf68852d561e62251da05fbd1033550ebdcbee268dd5ce3aa0b7d8a6a8516c139a312fa10f1c48f8b662334fc0edc66c50c4487d45b4285f444b59fc7da8aba49d8adb5353fcecfbb537453d1fd17a915e1fbae29be51bd47f6bc211d8fced8f4de88a7cdea913299514010113f205dc073be40e61030c81106ca 0x2eaea42716b230646ad3eeab37b99772a359b412202)
(.win [168510408951,127232166007,561332237445918,0x5d43dd6605e8c8fd,403751094521,0x6f7fbf388c97cb,0x56d0345c2b87cd2a6b,226269148039,172900537576,110190160947,91847830090702,218763413737,314794110167838,24521288293,66051079220126] 0x330b1aa2fdde214ee96df3d07792cc017bd6e6da30011d19d12bee528d010ea12b19aa1a2003a14391f81329ce40dcdf2f106071cd6674a686cc60b6e2066b2ab33b09acfdec6d6c11dac5581623de64c4cf80f55a2ac0ce0b41fa62214479e1e27bd2e93cb777cb1e7383493d1675ea8506cfe2cc3730403db7196666f0bcf31ebdebbc683b9db100fe382ccbbc7317a72d5d25364c79402ec0f28df3395ccaa44dede3d394d49c413c7f6fd7c63d79ecf81609f1000db50b0550c02300a100647 0xf9f35ac75d7dd75cb288408281)) (by decide +kernel)
theorem c23 : Covers s23 := fork s23 252823657307 (by decide +kernel) c24 c35
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c36 : Covers s36 := w s36 (.win [60961379553,137706656997,0x3201be27581e00ed51e,211425744069,310745549875,0x6bf6f3d193ce,306214422731470,63108939012814,70939339827,207116905217,0xc05cfd9193ce] 0x2c50831c32bd17060eeafc0477391049f50ba67c9b10980b972cadf3aad5aed609aad9b1d905184bb77b5650acc44346d9cf0d6fe1acb08708515dbfc00d74af4db17af2bddbe7d7df2db6301fe6c8723d8ea32ee31a78f2fd6ccd747a3160c6687e46e640930e6f5f4acd05a8028e8d13b482fe86090082c8188388121da45906166084fc02590005ec0972ea74e0086181d4365604607dc820aac358b4601b0024c004479a932422604fe2f07e2070fc90607210245410acd8209550ca1005c8 0x3aa259621e25e26ac535b1a55b259e810182) (by decide +kernel)
theorem c22 : Covers s22 := fork s22 373321291627 (by decide +kernel) c23 c36
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c37 : Covers s37 := w s37 (.cut 254971074269
(.cut 254971066205
(.win [2976378836193,204932699365,546604897477,1207829342953,994284219081,1266599891847,0xb49dca9bf9ab2ab629243d16a531229586,506870444931,0x4953f8e985ace,0xa8260027593ce,5676979160667422,0xba29f904d51e] 0x5dbe44cbb2b9359a274bd16fc337c6a0cdf9e5d85dc21cf85079dbeaa1966a55aa3351f09f42145db3dcea845e36fa1c4e0cbf26793d0e07a3a112e8988480c88bc0dbb7d0f6bedba8eb4ab8da3f8555a2ed43e42e9e1554143bb06b8868248869df15b98fc5094d298f59c321baaf81f61363c844d59b0fa75016882322bbeed85a34747aca683a7d8de0d4e106618e60d98503cea551084d60036183a150503ea095d64a1643c8e3868f0888f0c3a118f0bad00a1307bc 0x20579d7a8914921a0969f9511c6789ab987d29628a47cf57a886e7ec8929625947cc1999a659e3c6349e6a05014284)
(.win [1218196616067,0xceefaa1145f93388,36957950851,810055144327,0x2ddd70d800a9586,326972789781,110454713061,477275672808,76694476008,86402916469886,0xfc3de0042d6876,374241045013,207738136695,490612271849,104758323913,470534137076430,0x8ceceb644d51e,0x6778ec992b1e,683587036091342] 0x15a768269e820ea79677a6eded6143f42bf54ecc9294c8ced6ee4a1482a0bfc352c0e1bd44b0bc2599493f3dd2c51518c7bc7da1291fff1dffd02bb51f6b78b30dcd083675c78e6f5b06063aa783bed92372428c8876c2264fc51c6cd9ba77c2c161019708202095ca0072c2853f9bc56afdc2c91820461cb71000cf1952f007bd18c1618752a0d2520762082557ad3a6f08b8a044d86867229a5c0135fb83f7a0c5e130403430a1106bb 0x115bda56355dafcd28b52f30f4d4cef252e8668866ab5b96219d4b1a4cc4d546021e21262d1ee4f66f4310f112f130f3015e93477b7ca668911e5c50b5dca5ccc82e631aa694f21a5c1a189))
(.win [1169584630372,0xffadd912cd59e,3971206927636,2787369366403,323312997608,0x52d168be45ace,972814959323934,872008198677,0x6d8ebf6800a9586,1383733711080,0x4ec098be55ace,0xd18e2fd9193ce,899622456056046,0x8ac42f3d193ce,4725003241204462] 0x4d0c7145d744bdc68059455d5197d9acc3c926f1c3ff37a42ce1e86d66008666be6197c0f5aa8a27fbca2eec61caac005c1f06bb6f328d935c7522162c6662819eeedc4e4913831ace0df25067f101681db7990bf86bc591d3637558f5fa046216a6ffb959033d4394715e2e54f754896104ca7dcdf8eae3111074057ab091208143362cb3e150274629fb10cc0c06304d80c8463ba7fddad4844342193578419bb08707c076521078d060120585d394d1f4f70c88a806e8b30bf7041a9c39d90e06264118521f021d0ad04360ac1189b2042d41871aba604a1307c7 0x21956cf73d545d58aae830f76a6b736ea5c7593812758ce32635d1ac9d016624ca196ea5dcfab2b53ec5f18c21283e0f83c1c205)) (by decide +kernel)
theorem c21 : Covers s21 := fork s21 375468701549 (by decide +kernel) c22 c37
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c38 : Covers s38 := w s38 (.cut 373321283437
(.cut 252823133019
(.win [51376753816451,0xa55d82c1fcd59e,0x8c7ec3638093ce,3944163366117,33175037094497,5723396543634126,17618944972008,7452908377157,5584413054149,18645531511932,717400642444,6702903403288,5718274645989326,0x44dc82f3e45ace,7438732990911438] 0xcbb4813eafb2fb390b2128a727f258fe46507dd3d58adc7d2f6196546ccace242cc063c3467de8be97c1e173e546b605d1839469146228e40e8ec9e2aab775d1f290fa118a1d942dbb03c55f829acfca91a0be940cd735b606bc0803b702535357de365ce8922a1cbb4c3a5adca01819df35e2645cdec2d17fed0f27eb061368f18659016ad51672a4f9bf7a004aaaebe7c8e5313d8117e50202309eb2858fd9410e16d2c90569b16fc074cee343e3e2c204a90ac85f3618b10a170933 0x3655d63aa1bda4c8363817b7c8e9cc9e6b5e6d5be328506ba70836528bdd0117f3613a41f374a2b8c8155ee825ac949fbc05da08ff1e4f0da727c5d383ca396c8c1338c6107c61014553dd8aaeaf71a17ac011312cc9898bd2f82dda115b49d0abe2f8460d74404874a998e5ce1c805f709f5a66f74df565e469cc3ca917cbf1625d2836ae1333cd6fa3a67b361aa9c03ebab590a969e68566e35e44e526ba13836128bc22210)
(.win [249783929980,88170613811,891747641953,289342825240,839372542925,0x1f6368c041093cb,221348418947,234108540101,373069263747,0xb9fff4fcd59e,490291036760862,0xe299aa98cc7e] 0xe6c90867198aa00670a0917c9683f690a5ba1effad1b07344fd4ad24e841474feb6aa50653a1631bdb29e0eed5e59b765195a8221def511a876297f8bffd1e60de76b9140493276321ec22ae7f84b98fbb3283405c9529865ffc691cf3493024fa9bb23c4f8381eeeb67b7342e6aecb20177ad19f89eebcf60de892a0f24c2f09f80640c0ac04e8ba8734ec97fac1b72288a24e9fb9f6236e6b8d63181421e25c50360ae393f0e2b237208bb6302fa43acb0423c2b38a501a1e37c8833901860f63122883890081106c8 0x10c6cd6d663655de02c31f5d22d9f51a3102a21e1ea1dea5c18183))
(.win [997034636163,0x851f9ebe8d59e,2426003600268,1706009613544,825183753413,0x71ff9ebc0d58e,2679724649077,0xf488ec4c7c,581027920664814,1121046831896,1650073605004,0xe30920b4d59e,0xb80443f4d59e,0x6fce378bd33ce,0x4b72e1fb05ace] 0x44cd5598f6f88aee2f963ce570fd17f5b503b154889445d27b80bc9a26272ea8801cfcafed846a775d38e71e4f88e97d3d5bfa6b049ef8a6a86e243451d042fe52b0eef12cbdb18417edb01bff46a89b6aa4f459ed586b493719ec07a4628ee90dc3648a13f960a0a6f13dd6ee56e5f03b750ac0a1721ca674720c491ef2d57cab6c0e4e208907820684d860879e6844a128720cc79cc028700d9b441c33189b6c036d410e6b481b3dc5ad4883ca398036b368b486d04a5b50215da42735a4240d0152d5b1d210c0b6e08a1207c3 0x5f0320f5d64f8bdb48be395ee7bdf34ba5484a8b2926c34b7c2539a1f007ebc2ae6b34f74a3051475e2e6aa6d64292851e36cc3618e7deca66668fcf746517ba308ce2efbf945ed845cf7ca558936d6749b992832308b818209)) (by decide +kernel)
theorem c20 : Covers s20 := fork s20 238030272365 (by decide +kernel) c21 c38
def s40 := a s39 373351176923
def s55 := b s39 373351176923
def s41 := a s40 254971074269
def s54 := b s40 254971074269
def s42 := a s41 254971066221
def s53 := b s41 254971066221
def s43 := a s42 373321283437
def s52 := b s42 373321283437
def s44 := a s43 375469225709
def s51 := b s43 375469225709
def s45 := a s44 255205955309
def s50 := b s44 255205955309
def s46 := a s45 373086410587
def s49 := b s45 373086410587
def s47 := a s46 238063826669
def s48 := b s46 238063826669
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c47 : Covers s47 := w s47 (.cut 254974801755
(.cut 375233886043
(.cut 373350651739
(.cut 375468768107
(.cut 255238977373
(.cut 255210141421
(.cut 373321292635
(.cut 235911698267
(.win [75068673168332,0x7130de7493cd,53825740024577,3961076634849,0x86567e11c074893cb,0xdb4e56981acb,83063237560439,0xdd77ae1d3387,0x896fc42c6c3c,0xca89f9e885ace,0x975f58f058c6,20301583297221,66334365111349,4855979365427,0xb8efc292a95,0x3130a8d79092b1e,0x2c26d03727cd51e] 0xc328ee9d22ca5111b68db7d69cdd28c7a8f40c6a89a28b54eb378fe8030c21d123c4ec835703bc32666407874e142dd9e613a895fb72aded631a3031002ce6a75c8e6cbc44b2f58ed83620b1e4fe158a21ddb94379d7f425539fb42de4873cb9c45b5d85b354962dd0ef0cc28d969825fa33409e589ea536cd189536f34aa12afb7fcb18cc3085eb9f7c244c16e589d7fdca56653683e908034fe8226bfc473d62e8204c5ee14611ee282343b5d70733f40807d7a048d5f58628a500806b529814c190ab2 0x28025593a0f7c1f3839f2191920c32be36ff3092caa7da41cb6dd4fbd21172c236f0f4f82b1d6c423198dcb7474515a9b0a86606807964f8b2725d1b0a4167d87d2135ca2e8ba1073cd892f387771db8fc10a90b1103cc8ff3455285dac060ef62b178ea799061c20508b5b8c1fb330618ec8286473ab556649342b88be50abd5933658f183e330685268c1ab1a6dd009980686c9764ce32c3e064b82420f)
(.win [4682794740421,6989310405377,3575675933717,8758984518369,9354510887996,3323054550077,7645120436939,0xbde710858c6,6780819187003,9631845135239,6539607053261,3068516701132,3234786776010,0x326953727cd51e,507739936027,4993316607027,0x94a4b0cc877,409625946565406,2886915926549,7377780359375646] 0x5a9688c9d4f1e698269dfc0fb871ea292d6b560beea709f12e8ac98f6fb50d0046cda028542b671af9046621bd42c9ff63e974ce40cffec6fc777c81233b8040f3d07e2688461abe03eb58ca13ea32f0e10c0c7eebe478fa2ac031add617ae5b3132e13546ec300f67e6ee2e96abd0012b64b18800384357a246b83d83bee49586a20182e081875b87444044a2282822d24046ff0002a50302a5fa1cbc5ad02131e0c3cf7e4c46350342202e1cc140833 0xdf84af1175e123422e78f8ccdaebaaaf6c14c9d813ccbf64de59b7677c2c1dd8e9be30745f27421100ead4572a2db09c6117cc8aca0f845ef846108401f71b9ba1f0b19ae832c078148c0d67b66fc590a043cfb1518364edb422b8a94c2cc8398f85e0e64c264b074c6d40f9aeca0a07b7c34ae1dc22aca1d804057c6ab5e20c127fb80b96c21273a707add5a402add929ae6e851f38ad805ab2849ae9b9cd8ca12051c9424e749ef746308887f5a0d5d93195a0f83020212))
(.win [526172343354,752026440929,496106499132,370110680115,0xc8ec4134d51e,846377325512,1501661571841,11041563701,812288349133,524292769082,820779730233] 0x61224ff917891ffd1a09440b1505ed6529a7b383e65e7087080bea59e508e90362c99082b5c3a1467429ed8f54753034408ccd95d49b54e6ca21c80115f8b0cc740040ae3034b0b78078c95559b294a881a9cbfbdb93f325c43601279750111049d2b0c58566cb4c2a5461c63299bf415ac312341ba8e5c711aee10fddc35a3762b5421174029f685182313022c2b1abdd0029d090e94005e169ca9b0c47e00125c305f450c1006b9 0))
(.win [838605100618702,988432634755,7780483797701,2905466546945,6738615490758,112836322614,36039612614,262857611494,2539164607798,0xd5889224d53e,3369410573191,0xc89d9102cd51e,183516042523,4949075085431,75313235257,1748224746811,1124348205771,343645678653,0x9af76e7812b1e,0x5082e29a05ace] 0x10614822a5b7cf459c6d42aad1061222c05b7225dc522d73be518404717b0506720be317b62395ef451cf35871a9649937d65781552dc76fe838269884a358dd16f709eb663c2f3274df3a31364ecec1a6b218faa7e09b4c1f18d7f8bf3d5d988dab659516f094b21a0ca9281d1e7f3367de58b9a1c0de8e31af8c7c410000262e9616c8a67c87103520e658c36db9b14bce48f7b711d3c444fe823261158d10551e063abc831893a79f7728a120737 0x2772a5f1cb0c4121c6b425ce2b93dd57b9909ce0013e47d2bf6be2a847086e2584231841f0841ef800a298f377e19aba065a004050fb3aaf6ea5033d3b496f846118420f8460f01989489591a119437f701702a49751d6b520a74420209))
(.cut 253092091611
(.win [57333564388227,34029377500039,24648780950273,0x4145920b30d51e,0x9d06b62af0d51e,18318818826438,9456073155894,18148183513803,7339533167673,21556730579063,28870694956093,0xfeab2b12ae1,522773407030,2743158254101,6045576538825,0xd1a4400951b,327265889001,0x5013617a205ace,8031790296017694,4053958972641,3154912519483] 0xe511a416a2fc18ec535e326c396966937cf687bfaf1acb6d55113fc4b1a5467d5222b48013a5707f718266468d38adbfa2970178e6be1fecfff4f1bac516130067ca31b0ebe46846b9a004625309acddf5be2b15ffc7067d8f72a7b5d030f4ed67f3d2f3d2c1ccc52345cce78b1688ff9c5a1e99c480e1848706a08568db893dfda5056449c44dd2c2c0a5d8414b2a092ab184100424152f1800086bf05dacca023ce76007c98861f3da103be9440f9c6383f81887a37a18c160933 0x788208add1a640d3a5a40cdb2d38e98c16f85ed922b334b499ce8e5c1d07125d1a3a54a384aa108c83a3de695b0d9c2106b12129ae95b0857434a9e9e1a50ca6177b9b396988700f3ca4665e21f41fba144cfecaac4dc3bc3ae4ac21e4c85d919d1ac831b03ad76c2ad8ca6e741ae806fe3e127c2317be0f7c03728ffb0dee8ba2a85667d4f36a2b36af178b4ce095faa5ed3fc771d7b89408345f083e4e8ba328c01dc667d5a3193d525a581a1e6e5c2fb45ec841730f7c5ca28fadb27c2ca389ac29f773eb369a15abc20214)
(.win [0xffc35ad3383,6028896054017,8159902353527,5011201889563,0xd9d7a0b30d51e,1248808969531,6796880664774,2620514704075,0xa1bada9a05ace,0x3d805135a200f08fb,7456162606141,4230935553334,6834006076129,964021005001,4031234779669,5722907423623,4691009215179,0x3a3f9f8205ace,0x4a3d748fd2b1e,7239498361263390,0x7af69f0f548fe] 0x13bfbd08c72d21926e4604c5e01db1a4921bb64073f9dc4ad362fabc6f920d49dee510fc645df636940bdae41debb122130d6abc514de4a0f78519b0510089d614920df71b9a16ed63cb32e2bdd25efb2c4d9d109e6cc9aa73afa37e01239d2740514a75f6aa3ccc78bebcd64f9ed49eb1b69bc7438febe3b19cfafd4c44e9af527010509be0a609b554ad5c1b888fb09660e060bf548b09b2441c5e44864600579570051b46c83dbd8927e9902c97e78f7500d0815a0e10bea3c28a063e4810e5ec004d208a1407bb 0x16498f941d07c9f183e1114a683a318422f841cf882ac26586c2f0719f2b4413848fe0e13bb82fef161bc547d186b398c7c27907126e5696c57789af579119b2354c6147ba2f73c0cd54ba5a34a44cc9e1807d276e911a4a4d8a17140296be6e846317c1ce80f05be2c8d531a5e0c7b02020b)))
(.win [11901125946,4094207419,15930803513] 0x7c505c8fc282fe3f1e53a4e5f246513c7774c7835f538a595ee6d411217459093d4d1387c2498d6155452915383ea66bd1fd4c10e76cb317569cf52680de9348208885212cc6f6348ef59c601085cc27007c61f0955044a9912c25413620a0a03ad 0))
(.win [454628713223486,5005990507395,1685736183009,5787544869721374,2591829824461,0x94fd4a1845ace,880081705675,1570570054369,3430041569399,1472298249273,2780386323517,1221582727937,0x6b81843845ace,0x714050d352b1e,4831114457044254] 0x5a2987da26ae4872476eafbef1143ab576aca4a6f8c43e0e9c1befb10b6c9efc8c11cba1a1cf188931cfe55ac3df832b292e0b61785b0227e9a23646826014f6b559e98bc9ef19d98ca5e0c5107e501251758505cbde0be2a10020aa3c6081a6136358cd5bcbd1ca3db9bbd82e76a54464c5562e154b8b2913e92fbd0bec8021298a8b383b33a60914eb3cc1d9f4993a25496b01181ca97798740c2939d20d07a000ba5a9849a502b58c804860037740a0bf4b88df690235c947a33800a13073c 0x18994fa20861b60524a2358f749f5e199a9ee8e36af6fc08d88205294e8561b689014283))
(.win [4013405283643,4997291025718,7396238993446174,4017269019597,0x1032760184b093cb,0xdad29b365cf64a3893c7,3484171398205,9522511927597774,3789079524231] 0xfb97e01a72588894e160faa307bf32ee59f591abfbe2e86759cecf48707cd188b04817b76f059532201862c190465248c7c5c46ced4a1bca8b7b170044ab0030f699e607e07c723339bce1052bcf8012825210364404f9c01c43c3042ed81a0b003da1520a6c94d315b8a6db01819179564aa34c408b80d8e589885b4686ec87109143847d62107c0084d124998f6e5d05eeb00718321b94840a979010fd0d641f9748bc36455b900244a042018d8afb90c2c4127445eb90b68b03931b0809be70159e98230e60a3b25822a0002689c241de4d3656ab61cc130844 0))
(.win [1629940983094,0x395de5f952b1e,2486948097085,0x9cd3ca80993ce,1391717067489,520781613175,2208405992327,0x9fc591b04d51e,0x7549f101c5ace,1455515031750,1919340852099,697001388565,736185239284638,863728588106526,855688953486030] 0xca95002cd413ca61e4cede7750f134c25d58715d9da954193438c60c6c242ed541ab0ac14e739516a78ea962632e2977b9a09b593742602bbfe10f46077806dca1096ba488bf50d7f13075867b253cf1c72db0b059e2170626debdf45ed2cb478c9e9bed570ae51ea844d396320276c89a726ca812b92328787fb7819668698edf724f4590a7052db3cfe07a74abe9996658df8eca4dba010d008c416172b47072a1bfcfe22b0ba161580c92c7b4bfbaec60bd4dc3b3b14d6e9377b12bf150add22a27e08343845544410fec09262c87f83021c180b0b7d8094c108a120748 0x195520d7b9f172e1ac31d1b68d5c9ae94e909ca7d56335ae8b5c2526d4779a27951b7abdf494016204)) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c48 : Covers s48 := w s48 (.win [2047893386115,405712218881,316122868820766,1119293592801,391997895559,0x1efee7bac800e951b,864485868360990,540224365878,0x1468c9e5c35bf75a53b,746215516897,974594319638,719289895031,0x12699ebaf963d7e97402811d1acb] 0x14ffbc0beb4857acbab761c402de6aad83d99f51ce3d88ef19ce124c50663eb86675f3573ee79f19e56c4dab933a089fb4ba925e9158c1144d2b4257453fe9d660b179b4366353333062aff0a6da0dd31dd4a6892f24b50646005fdfd79dd2508f162332d6c8449c2499ea2c8e3e0461725c5f592533e604fbf88c53f94350f5a26680a81c806664108d4016980c20a402fa4023813b5686802f9018c1006b6 0) (by decide +kernel)
theorem c46 : Covers s46 := fork s46 238063826669 (by decide +kernel) c47 c48
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c49 : Covers s49 := w s49 (.win [926424079084318,988214977680702,1756235901697,731919756161,380216855603,103702385761,322460686799998,389903061965,0x6996906a193ce,795443379623198,0x3fd2106b45ace,528076609182414,84236097734,184528739019,153291118822,738291903549] 0x30ae402dbf09ec2bb716abe24db6894e3195262f887424b8b16e7d0ef1da9413c0cf1ae44c73c4e0cc5a265a2b13b4e5a10d267751ad4b0f0e58fe5d8dcdc28f41b2857f904906a67962322b8740fd18d2673b300d3f4a317f6306233b5f99b1b6182afcd8f3b1fc3516abb4a1660d7d07de9833029a7c6da4ec83b97b1aad385d819481c0f2e60bc7187cddd1124086b0080e8d5dd21104408c09c8c801e70007d70815f30783f308f83c92d8b2420b90550cc40c11073d 0) (by decide +kernel)
theorem c45 : Covers s45 := fork s45 373086410587 (by decide +kernel) c46 c49
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c50 : Covers s50 := w s50 (.cut 373082216283
(.win [0x67f62a01134e,1257791624067,1456821578465,144833824025,705760381047,995523669809870,169558222134,0x6e41f3c0870ac9,235146644201,753208472455,429511170246,832118686274878,0x78ca9068113ce,862784723408158,430830578749,36582779955,424221688015646,577969739338702] 0x155e3e742bb4454d47b073d24fda28a370e860c32b78cf35f9a78844beb907eb80c83184ca74b38e2fdac8cb762c47e778b8f0c671a2e70b1dd8eef17ad6d860bee84354b88926d372e2174702acff973335615ff908353f8faab1879ebf36b1f2a47bc479bf8968188858cbc85ec041c0c2c320901530172ead3208209c840c2b417228178122f680af8226c57f15e2f750f5c485390d808c1106b3 0x1c402fb6a03d36158964dda09b41ef85a0c7c42a7e56ba6524ae19918d4cd8f9bd6f7ea074cb6eca136b6716be0f7453349cf9be507be109c0f8ca2f9be907ca094cd5e2e3993eaf79a137461cb2107d591abe11830644213aba1372a178301620a)
(.win [0x136d2d25ba06211348,0xa3c060893cd,0xd0bc506b133ce,337410339715,8298377063169,0x11cf54f97a06211347,29840079399649,0x3a7db2b8f4d51e,1274642221175,0x18a6d4e69f600ee4b8,0xc360fa06c3d,0xdc0c4b93387,0xc4628ccd501,0x99080c4c539,490108929305,2165691962755,4064764811494,0x2e9fabfab45ace,0xa3aac6ab45ace,0x9240986ba0644d4e8,0xabcfbf3c0870ac9] 0x10b99b1ac48ae4ce07d1effe04f56425160eda6c2ac19de5515c8a149a71bdff65a090fce1622621d9610f1d9179b755f1879cc5d8f49c934f7ebe6d45a2a338f429c2496ae245e04eef7c039dd2e6c3b0bc54a09d134c2ae077e1ec4751972339a103865c7a9fab4a206bf930639480f3ce877839f5a606d2009cdc38c001dc08e371026e2720975018231ec680e37591e8ea1c008b38e0575bfd0a1a658c09414740bbac607740007f3f010ca8bc45b94180651be08c150935 0x24e4f8ba108be2f7d6eebc808ba6e7462e74650888c925b66d5b1ac28653c1e7ef08855292a545af613e128416e8c5d18b9d4298f6cd708c971a41d09abec3df3842308317284020207)) (by decide +kernel)
theorem c44 : Covers s44 := fork s44 255205955309 (by decide +kernel) c45 c50
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c51 : Covers s51 := w s51 (.cut 238029757165
(.cut 255210141421
(.win [1692082967500,740227617738,0xd3ff7ea8893ce,5738323325831,162773101628,4405107382470,225634441446,0x4969007ca30f9f5bfcd8e6,0x52f2896b45ace,0x7eeb02614d51e,519822191489,312657128193,0x93b384c252b1e,0xd9b7ea252b1e,0x4c64ba80478c876,1682395678839,1856414205209,33092379958,0x8cb32b8f4d51e] 0x23c6f565ae5e29ceb23771dc124605aa231bcafe590ec954d9676e7e101f90432c933cd4ae267e0d29a09248ffa0279e52fcd2be5176f28ebdec5223b51e08f6d135c77268db268bcb254d091e9d14ebb53b2828d94a8b932f52c0bac8611474cd82007205cd07c1ca2eab8bbff20ae42fb13f833dd68946911942f28449b410c1ccf466b6701490de9d7c68c4ad0b435d9c27defc2d9a3e5b7a88c66e323b6e6c7610f4e4c8f950c99897682982229f23b771137320ad9c9cfa04a60f408813083d 0x7d52ff2ad489510a06454f3a0f83e4f83a139c0569569ee43e4ca41d0c82175a6c3735918c057b1b40d5ba6f1a25908dde08d26755d6135b610ac036991aceb5d963c62b44e1109460e9360e84e2f08f3509c22e7ca117b56179b17675a32726156301c20a)
(.win [0x2dcf85068113ce,0xec692391383,1159493923715,21053740495751,0x2591c1a80478c876,22357768689862,0x2bfa6f46f4d51e,2408970267393,0xddf784c252b1e,2625824434913,87349896502,3161942500630,0xb854d06b45ace] 0x6bcc3ab4232249105db9f423a4771a98db7c85da37d5583f5db9d170fd3126eb2b608b78adef97ca455d7fb09269adcf8a114d0164ac88de037238106f02fd5577d6f73b84698732c7eed7fa0078157158fa775984ddd9b39e1f6e2465606e85b8dca9a1227d075e872b135fab698814cbf3a71cbd943d3a3aa34102f8ff146bdd650a4585524c2ca0760005e008371e382075a5420bf374539e219d0409215528227dc04620b805dfb378c9c308ec8f603343a2c5e1b086eb980715aaf53b029556b3018437971c10470820f5504a1508bd 0x1bc0cca2e998751a9cf356c5084210845f0841f1162e35d48da1272615835249127bdef8be2f84a2f2977c2ad839f3842108c822205))
(.win [9652541404035,3010433985225,0xf9a468d4e1,0x6572f87ecd51e,0x23b6b500d0d51e,9257461560199,1974710412598,0x9d788852b01,0xf54578d8e6,0xa62c5b858c6,2623486874853,2089128351105,5527227385113,0xef5ea81d493ce,261744044769,8154930746790862,8349785824189134] 0xb2c40acd6b89bee94e7afd66458f1271d009f5526746e1d288b621dc17bc9968d7239991f7589fd3d6f66547f345396ac308a0d89065d6f0cf412285b3567423ea7de6ac22d6b28feb410e782e972286bf16bcf23a2b3c0a72aff95696663d5814e93e2de98f051620e9076cde58e6c7433223f5f7c4b537905e697d3a105b17b809342c34628b30f078cb141237d047d662059d9c36d61808e8418765090733c406e5002dd70027916a8efdd6244179e4748f54a140836 0xd2035f174a10842107c03883a357c30662a1a9380fbc3ee78a2f4da125e88f035d37423183e0f5c86c4aaf34b9da5460c9dc3f2366f74d367560b7cc65a3e7572eb36360f64c3385aabd260c7da0c7d30e64a2e9ba0f84a0f8440efdd91a46176ba0ba405a0c96cd4288bca109a0381c6e7799f395e0ca5d5f2c28b82df28d20e9501fdddcebc18ca4a0fb301e20e)) (by decide +kernel)
theorem c43 : Covers s43 := fork s43 375469225709 (by decide +kernel) c44 c51
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c52 : Covers s52 := w s52 (.win [648252044163,808612344711,472774137057,247696742630,437678266566,283042175206,0x1685d0998200f2318,365542295671,312118331626782,0x43539f908d51e,0xa7d9ee7593ce] 0xd54958f5dfd2ffe31d56186ef95e61226dd7ef4fac8dadfd49d41ed4108df6c853af8db24158829accb07bcf4f937b50c7e912d98f0611aa7b66ae3f5729e7eebe1dcfaefbadbf68d5775b5b099e46c6de24f85d9af2702a0cbc9c7a754f188e3039390da1e4a89b223d66b1e1f07b6d3c1bf7c1c671db0cd56cec30694b5efdd1510e8d4d76f1ecd6d94deb0702fe8acb9e4782c5021f69e6ff1e97311820ae42310070692e1464000226906011866418136b800f0a06ccf30ca442810f183148c85204485162c032c800499604af7c0cc1006ca 0xdad58964aa51fcd518dd3174e707422f9be6d0fd4a3334dc62487e526eba2f945f18c5b193414204) (by decide +kernel)
theorem c42 : Covers s42 := fork s42 373321283437 (by decide +kernel) c43 c52
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c53 : Covers s53 := w s53 (.win [1725530977155,3093423534983,0xf53f852ae5,304884327702,791308687590,883484575863,1222173862421,820860998709,0x3d608c1d4d51e,797556936563406,311337843528654,0x50624c7152b1e,0x4d6e39104d51e,408320592927438] 0x3956b4a50dae2706de1ad512892bb966aec2cebd738e224734d809a12e55edb693f504add77574c60c969d3040d20277e2913f40eb5ed888d789ae25737332008633dc077b1c8d75caa84186e59991344a36dd734fb4c314e46f1be8b055a9c072c79692beca18832d3b24abba7ee7bfc51b6b58cea2b5bbf76954c9ba51712ae2a9e66b21bf1dd6e79b314b1ff7d3ccb8954c21ab0505842ec0903062a4648a1284e7c03d6f805f64821b9121df0c0cf302b22101f478c077420eb2b187f190c3aa702ef742125e428460104a120745 0x2cf1d36711c9df79e121d79907ae3194252831c044add2a61f3c3d0ca068b37c2118c21183e1170abefa2a0fab9f14c9f107ca15945d2839ee8263824ba11746118c24d7c01c207) (by decide +kernel)
theorem c41 : Covers s41 := fork s41 254971066221 (by decide +kernel) c42 c53
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c54 : Covers s54 := w s54 (.cut 255210141421
(.win [435121186745070,496216386148,0x6f8af0f666075113c8,246784529356,18514027830,310716946630,509773760191182,606822019975,38279367738,161915131156,0x6be3912cd59e,39887099109,0x28b87ebf660764d4e8,235335085116,175929895445,381191804234526] 0x784faafa8c0fb8585a3fc2f270b18213b6c577c431c85c1716a615c6f1b3cd1b269059754119ceda614d4e56bb246abbf3497e3f10c56ad0bdb26fb3ea09b2108c199fac515dced8ce4faa946a728ef44feff430f0dc62e818cd67502e702754e302b4c17df6f3b1c6cb11b66df46fbe4164b4c19cfffcc4b463291208c053fe7114693d45d78d0c3ee5ccbd28482c7e9870c4466986dc0d0306211a3f59c4c1c4417214234f6cdd9838ca70db01d81aa631bd44aa41e23c690827848100646 0x2fd2221e2221dea20293e3dd2596265643d6db5da1dae5e5818183)
(.win [0x5ef6f3c113ce,0x6a8118bc52aee,3551305476708,0x9a50923c113ce,2953019200387,3452095247239,2624362141894,0x845fcf3e45ace,607929197943502,181708576966,748804959283,377401693460,275221107941,940056586773,0x949d6ade52b1e] 0x5c8d95da8d5ae324b3bd1ac91c38b647920db1c2acaf162e6d3e8eb413c2a5724162e544e4b1af8104add079a0f91062a1c0629040bff11058610cb98068594512ccde712bf234eb646011c0a1f8b2a4d360b390f816f0b108b8cc17267448241e02951f0076c1009e7a68b1850b2d5718464bc0bad6560cc848366ccaa54902247b88d206892259916307a5028d140de7522523870bafc010f73125f961073cf853ed500e88454881f11e52a565a6d8d220844009e1f811e8b604c1207bc 0x8152e40a2b1dcdb5352cd4d7b5ed206205599e17206c12282)) (by decide +kernel)
theorem c40 : Covers s40 := fork s40 254971074269 (by decide +kernel) c41 c54
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c55 : Covers s55 := w s55 (.cut 254971074285
(.cut 254974801771
(.cut 238030272365
(.cut 375233886043
(.cut 255210141421
(.cut 255205955309
(.cut 375469225709
(.cut 254970608491
(.win [343537683056766,0x2531c1f71a00ec8b3,0x48c935611dffab90d2c8e1,162565788620,428884661197,901711681734,1668921432779,291345869078,0xf95c4d13ca,196199134083,303422022971,335502169317,283766504084894,143076148537,599753518140,407448874045,0x1684ad6800b2c3b,0x6673e7bad2b1e,0x400c91b2cd59e] 0xb4dd873a249f16005bb75b67f38793f1272ff3cf02472b7ec9870c24ec36d1eb69ea76abbe5dba5e0590c84ce7a325c69f801dd43de34a0635ebf763cb7b63ced502a19e5387bed63a053b202843c097b2a6c63a3a5b9654d19389dc79eff3d3239ab5a17502ee787b277961247c614333d1f1c4bcdb2cb87f03264547764f5883373dc5cda5f8ce38642a371c5e5252653c420340e8db8c81c2ab1ad93a1dacc739c52c62043a22747d0810063c 0x436ea521455d3183e51d1c8be128c2107c23370fec28b9c1ca7de0bad486d727d5ae946307d6055ac85614751ae83d8f1f4a61af82646c424fb070b6107420c94e096d418207)
(.win [4501007789117,0x9f35f1990c87e,0xdbbc35011a00ec8b3,1585848362262,5064055085254,377889561291,559521010634,1672420078467,2335210054971,0x4372e7bad2b1e,2910177764667,0x4b4c76eb0068d2a33,0x21a5b84f0069d2a61,2686487960266,0x4dfbee12d2b1e,0xa7b3589acd59e,0x59097ecd866513c8,2047999289877,746051151160] 0xe1e60af6adb6b73c95fee5d0a2d02c4042a35753e3afd5664c79920ae6bd06c6ee897685bd7bf29ad111833ba692d999d342f489801312d10c0fa7afa6764d9612bd84041ada7f8a89d1995c54fc8b22a9aa57545a48af1a4c7205a0731b26321ee55270ce83642b257267d7942037f91fd26c9591b95bdc8540c69bb7080dd270210f384c2d1c74b0de5a233fc0a11bc184db10685a3789189910091680430f429322b0b4a92d226da220c17c408c5340b1906602536608c1307ba 0x2046964aa701bc61a83c91309ba127a9f582615d9cb6908c5737ca10a408e9a92dd27a9b4842930cbd9f4752164b2168301d4b67c99475ac83a0c0a643ed948d43da098641a207))
(.win [4530774010546302,0x579ae2bcdc400ec8b3,1829523975228,1514515252537,2736097860299,0xce1e14d1acb,0xa2bb8b013cc,6142891725770,0x3c8c236696274027da13701,0x5197ab32e92b1e,6602666648854,346094643733,824694121782,0x4ff50a6864d59e,6498548499770,5040724318922,355241256573646,6989518756070,8861568227526,0x9721e08a53b,0x2a6493ed3863d6c36,9816644011463630,0x76ba26bc4d53e] 0x132c3f5b22f407e4ebc9cd5ef4ca089673f0b0d76b06d4319f40a99bbb2a49578aaf74089f192bc28e225a83e20c3e7cc21717fbea301ed68055f1ea2086c7d8eddba7c2a5049aa11486df2b51b6ea24cc42c426cddf732b45da614da0f5de9ca2939e3cd14e56afab813efbecbca58fbf43a0341d4d770f435fbe5a0881135bb80959b74bce81955dabe13451a3bd9be15ad6023bf1005f5407efb9059fda34ed87002b1571ca55bc44a1508b1 0xc3207c2518c24e7b6127870bba12c86b35be899ec7441f6925ee8322f94e8594309c5b07c1d084632097f8bdb37ba529c1ef79b89ca10b268e6be2e9506a7e4684e775e150841414c6e23befbc6cb7472508911d90ff91f6e4210201dbbd7735270ba2165243f2decaa67285550a31629a9e431d58a76c87de130b494550b2633bc20d6044850d19ce75ba5f58982020e))
(.win [439850129251022,0x56a8c33c0870ac9,3488923062984,5994868708300,9636464104392,762805900040910,0xdb0a7c0e538,0xc367031052b1e,0x188f729f6c065d2a61,0x117d519f6c06352ac1,0x1721bbb36d600ec8b3,0x8f8ca5fca53c08ec8e1] 0x39421d0241236565a786374d3763d0d849e33810085241c08e126f7915b64ff69e73c2687418ddba1049b2dfbc686828fcc171b9399db652e8273d914e6d4a0967c93d4696327da10967986b7558f6ee6551ae92cca69f93f376e1f041aa5c5725d06037b803b300ab6c1781d440595eb08a22f535eb28b055e50031f602631a5fe32e56bbeda2c86c63970054bb69c8f741e4300fb775c7deb482fd72c5fad913d9fcc930764f51eac5968830aa5d403173c785e5405198004e2e1081408b8 0x7e98cc4328b25780e12de8631849f27be307c1ea5ca5cd94e299ca0c84c1c203))
(.win [42699826748110,3395911964870,222383593702,249372404787,2030044517251,0x45f9ae5d113ce,1690763052345,989111776499102,0x232f4926890812590d2c8e1,0x20ccb23f8000ec8b3,799505753398,1562357900566,0x102943f8bc63d2a61,923353822083,0xb897602005ace,0x910f601d113ce,666098001062686] 0x20a177bdc628dd8954b7ece8e8953a1203a22545cd0a03bc6ad67626c4f759f03a2ef7d45bf7a45fe663d40185f5aba2b29514eb4b99347b18084ef1a6d4b62b7dd0c4b88ba6ee5d23605e2a8f511b88946467f1bc3f490ad5e64a902a9a89e55ca615a884bd5da5ab26e5593cead0e4850c49f3199ae78156a14639b022058990517f35d05874f082b1e46cced4d2f25134a01a976b1312d1dba205182fc409d946f804c81207b6 0x21ed2839ee7ba3383a3206ce83e99fcd2ce2c438c50f6363473e558319095041cf849ef8ca0e7401e012f5dacad84858ef00b362e949d293e128b88289a55926d18d851520b2bc3de570932e10640a5ef741976a67284d8adfb41f07c9ee8c6117ba401193e307c2308422f10cd2ca5953266a0967c1a20c))
(.win [860872353078,0xcc1f2fd4c5ace,0x4def8f7b433689583783,0x6ab78dde02271243c2390dbc861,500012467513,982220319331278,676368641501982,542661575781150,208204280707,185132229910,0x77044048cd59e] 0x9d9a5e31bbd5bb506b7c0f7cbfb8bc165cb261451cbb580c56ee847a54cc85e8932d9a673067ff37f5f52b143be8c0990204bda2a19b301878d2cdb589d1548c9a64d142b87117e3169dff8a1a92287d76233aac3acc1002e650d1de8486ea0651ae3881d0250be291d312165a184588217d18990b2ca47818243c78e8c1f805fe20a19559856784099778a0b404590b072e22690e861a6e04ee4c214de1422f401e860828c125776460c11073a 0x159f5d8fc3743418101))
(.win [0xda4cac53383,6458199457187966,0xb2b4ff89533ce,0x2884b04cbb8a86190d2c8e1,0xa525dbcc539,7156084614422,5682051963078,7376004911225550,5793924043973,0x1373a97991c5fd2a61,0x25f5e60fd92b1e,0x8efba0c7b600ed503,0xf1700028533ce,0xeb212827593ce,93621532306206] 0x6aaf9f19ccf442be5cc09c36ab16f8a8e4882c7fd0d8e348c3d62e134bbac9c582054cf625c066e4f8696a4fef5d160bf42d8ec0d84b7d204d50956022f36d7c5167f6e5bbdecb3c8045b346921ae86214c71ec2b15010e67781c062f9d89dca8ba2ca96e05a888d36831853b882c3d4e603498e678133e8c3bfe6c3af92cbacade5c4a9469dae014a04750383521986baf403ac1139d9cb14f630a967700a58d002270234f4dd1800ef186f1405a7b291322dac8e40eeb05bded18a1408b9 0xdd4356dbd6319ca128a5842be1254dee9b6178285a13aec0b21b8be0e9de0cfc22f6be12842108c4c0a324b5d58b951eb94c83435ee941ed84e128401e206))
(.win [0xca45d853707d205d1d50abf455a53b,48285197622,0x861a88c276d94e8b009727f6ab8846dfd8887c30ac1735ace,0xc3419e45ace,37105752262] 0x1306a8801ea3cfce52bfc6e97c6e5f961eddcb48a0892449613e2ac613ebd30197ca9115f74c20620ce816563465c55291c3f0fb1bb13b89ebe6829c7ebb1570f1c5b29f472869d3398591edb930f0b2c337c8b0256b7e51b98b12054c54c1d4396e1bd028ec66486a122047a169859e73c063b8a68e7c1329995f61b77c2254751c6371b5f2f1d6a60e053a 0))
(.win [0x10520a6042ac0870ac9,7778339936974,0x12242fb356f3b7e249929f3cfde0df12c8,0xb80940752b3e,49895689759518] 0xf270c0c2c44d7f861253ccc3e6512c00473f4f347a91a783eaea95d03ef804b499c28bba58a393bbad4596bf2b0e09316aa1f31b0e7a20540261608fdc046c0e2a408b72f49241cfe0466c08a42051c0e56408ad0fce3a0cac21db28152c40cc58616e09b70e4c0c0529 0)) (by decide +kernel)
theorem c39 : Covers s39 := fork s39 373351176923 (by decide +kernel) c40 c55
theorem c19 : Covers s19 := fork s19 254974737259 (by decide +kernel) c20 c39
def s57 := a s56 254975261547
def s78 := b s56 254975261547
def s58 := a s57 390531045083
def s77 := b s57 390531045083
def s59 := a s58 373351175899
def s76 := b s58 373351175899
def s60 := a s59 375468767083
def s75 := b s59 375468767083
def s61 := a s60 254971074285
def s74 := b s60 254971074285
def s62 := a s61 373321292635
def s73 := b s61 373321292635
def s63 := a s62 373321284461
def s72 := b s62 373321284461
def s64 := a s63 237794932587
def s71 := b s63 237794932587
def s65 := a s64 390497490653
def s70 := b s64 390497490653
def s66 := a s65 254971074269
def s69 := b s65 254971074269
def s67 := a s66 375233886043
def s68 := b s66 375233886043
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c67 : Covers s67 := w s67 (.cut 373086410587
(.cut 373321750253
(.cut 253092091611
(.cut 375200332653
(.cut 390530980573
(.cut 238026086125
(.cut 237791198045
(.win [0x1e4433f1aa7606c3e,0x63b085a784c3a,0xcfce0053aa20d51e,8784613392016440,0x687663e38cc3a,0x2d15cb89b0d415,0x24c05ce2a328d51e,0x46807703712b01,6034392548447178,5140780347902198,397447313274118,0x3b04ea85b41acb,0x6fc78a3a3458c6,0x47912eb6b1bc5ace,0x4c22fde6d13387,0x4e6e18ead13307,0x2a1f3b36252a95,38930465999923,0x5190798252a15,0x5ab4af1c52ab3,0x3c34e6d4d8951b,0xaaf14d820d435,0x2fa39709354d2b1e,0xb1a05536d2538,0x5205eb580c539] 0x24b687cb651272fd0eb5a3647eadc2a23bf6e0793344a5aa70d3d4a5d0a930692031412276f6b088e77ba53955c762180b429f856f9bd3ec9a1804fa5e8110f0e89854572b995f91f6c06ddcbd36560f7cae6042c96a20848fad1bf5a281cc420d28e607fcd6da9e7f727a69ffea3622687a4e5a7702065f4d673a8fcf7f5095dcfab75ddc36bd2c1f0fa782c44903846fa99c1054e3aa0433f1838c9e726fb037c658904c5a093c87a335d8380a45c1011946f480d0b9705e990c87ca20200c8d8dcb0b0f06b90f19028887222200ea62340e4d39c0032a58541034a8ea408c1f0e2e 0x2a404fe8d95d6abf5f58514364239ada5e6e80461f71df39a6604ea60a24fc689dd7328cbcc0022ca7ac438e7f7e1fd89578aa20faf24983c00d03a450e5c2a550a9361294811607bdf387c0216f7bcb2b3973a65ff74e2053a0c8b5d162c0650ba09dd52a18b69197ba9baca1f7d97c5a01b8668c9c16fa4d72a0f8160986dfc7f62684003b1a8fdc482de18a1dc7ba338720570dc97b01f7477d9f87d9eb832316d64174de18fdf0744153378162774a32819ea8c5c7885b88023d83406874826068860b712437d5b376e1284e06918109dc851de6fa4c6ba0a846158720d7d21f88c07c3495a018a5fa7d61c835a07b60a7fa1a8b276f6a826047c20a80df481a0183600815fe7e82c48e)
(.win [0xa4591713387,3074827274359,2971989521283,8092332640503,3787166600250,19394542514951,8816124306200,8262106572942398,7993575380251,0x9bb4250d415,0x979e1112ae1,1708700019397,5385514493238,3858133964998,0x9d45ef41acb,4545383523384,2242730829115,7386084201729,0x2390b8c1cd2b1e,0xd5c79354d2b9e,2677377962954] 0xb2a6bc916df21d319df6b594781db61273394c97b1db26178a8647866c38a29e344df6861658aa1f5c75b8c66111c6967f39493d28721f0c637186f74a7861d733fdf9da6919aac9d2b744e3bfb69c24f732d8292ccdcc92fb4927863737472db3c7d64112c113b1cddac8bb1c835a90b7de377da2767f4462f13f1342d85a17a8d8242fa2c03d5f19009e1a4cb873bc528421d90e0a69f0a154100e0cfff0251fe003739a5c3c4950c80945862fd02bca40e13a9a831fb040336691458ba08c1407b9 0x26e2cefcae757382cbc8b5a9b145aeef52e39b4c4d9468d5d58f8cff543c7345ded9b95494a10940ae645d27cdef9c5eb736c7b466d941b36d60e7c8d58a6916d592b420b8ac261d51862de9c5a212632c245f183e0f8c60e7440a73b36365f433a9274c400ce4f932706ba126541e20b))
(.win [9576292625121,1672858118891,3088250907333,6731981182209,188903664149,7195278730296,159971619719,6008116974538,0x20efd9e5855993cb,7250829138118,4997649607347,164468675816,0xa0a988d3307,0x959a5cb4d2b1e,0x6a4fdeac92b1e,0x28c14f7220d51e,8020918786349774,1597511095349,1323111077061,492340825146,1241252939895,8903121817332798] 0x36b721608120277f4bef6e55bb437bfe84f4e175021f3f601d114eb8d8660224ba8ef38317d434b87748fce8257a2a7335eaa32a49037ee6fef53672f9f92e5b20f311a1ae7d5e5adb7cd29efc875f577abcfadc123573fa7ed11d2471fe8a2cdfa3d39ffd03e25ea3002bd5bf8ca88a0b7d62787ff57c9843d877a895eecf4cf159b82699a243766b9772f458f3ff5d0e46da02192f2875d548f29e03cba16011c55c09a844852527f0e4274043f14a5cc130834 0x31ad527c326ac69084162f5ee8d58e7ce0c8560f039a4cbec32b878dcf1e8452e90ad2dd36d9ec8d2bcd22f8bdf0841f09460c73509ba2f8c1f0846512428849f07c60f84231885816349848d69e9483c8d4222e93e0f8c5f17be030f307c2108ba11839f111ac5deaa8ca0e5c60b90417b9b284df193a107b42020c))
(.win [1662894000247,621164907578,603375313906750,969192059779,3895977390983,444867619525,769136339685,4059419448266,4801974801691,0x480b80032800ed495,825340221638,0x218480894fc3bc8691c58e6,1922032027894,739242202344,636229591832,460136983061,0x696e0ac545ace,0x5a6b230452b9e,0x952c483406c3e,1338286615275,133749615337,210520552710] 0x1ffdf82d5881ff0a5d3550c701b10409202d53d329ffa0a3d1410ac71fa5de5da30b14518ee31507f6aaa53d4263e4a1450d20aa8bd241680a3576606ef076433689775f950226383476ab420102094493c4cf1219688ab3d296b105b417f100ae585d1e61068fe70c07c6091411890887822eb70246f59c0a04b0d6300513231528820fa8d0c12836a43ef84846b18305f1f12116c102d210b6fbe08891200f4620649e00bd2a000ae0a84c130736 0xdcc5936553564214838e53420f849f093e0f7bcd5aca30939f37460d9481beb9d9441f1946066500de462b9d511d5a0981c0884934636335ca0db5006a416666154a6611b9f43a3a12742316c20e94c1e208))
(.win [0xf6a5e0d501,1411017643291,0xb808f385873d2a69,691127528115,0x193c35c7d47209347,0x2d1598ff47219347] 0x2f8d3f99bc6350ae6adde381e6b183069ba6af772a813c2df53a790fa93aabc5f45474db905658334089033705a0afbca86ae13d06c32d8b996d4b3b98848a2845e5a074fe8df76f34af16dfa3b2b4b6ad75c746be73c9e3526c14db20b3d709654fb3eb4c942793b19b9f2611648e6510323803f45934e2899c7cc0cf6c164092d457821b556fd6921b8430cc211eb9102c994409dc98633604223c1a5b100085fc7889610c1106b9 0))
(.win [4077732546807,5234550950007,1840029649149,0x786ab80b52b1e,1459777752115,0x420bbed352b1e,0x5b3cd61d148fe,4438321605141,3428201370568,4436042787553,4664084822283550,3070016903398,6302659270854,5567152294484686,8047933592522,1818447917955,3023504460858,927135765448,909614028187,1328616385205,8289828602932286,1435430627893,4574446708878398,0xb6eb9ebd2b9e] 0xd6f5f11315cbe5d020a11f8c7aea4cf730cbcab807f478218d942898a72430205371efdbda3444cebb5749b2e69c8291cfa13d18231cb42589fbf69f8aa1c8ece6a6979caa9174e8771e64c27671ae4ca83bfbe5b832e7730e68dd5d7dbda68f787b54c626d0fed14ca5cd6da148a8c43a451361c15475e817f9216e07a5ab0996d1d2164604dd887925edb794ac54d401ea9cd7426610231fe9039a810f31f062fd092e7fc88433f1411f29c012fd8b1298720a64d7c1246dc00c1308b8 0x1011a4511b39589feaa403b5454acc6cbb34d19ac241e2c65e34651c9849a494358326c7bdf593255ccec8c1f17c2108c1f0882a7d5cba3cff6c1f9ba4de1a53749cf8ba5084a40e6536c5f09321381976026781919ab2f4ad1f0383e049f35b5376d24d7d02020a))
(.win [3677788099816,2393949153989,1217956726903,31729439973,7571446223893,0xfc80fa4385ace,4450108332262,675684762016462,870126031816,3350200685514,942276383691,2177593060411,3233016720443,1629528331210,4493191492359,2661442201878,1883143746435,0x47e2240b92b1e,0x60503a10cd51e,0xe8bb0c0b92b9e,0xf62eae5106c3e] 0x9862df430918e3af125c31717cd1a4aca451e83c0a154601c943f64a659f16564d9f6df0f1a0f248b9aaf7d3f2b8bba13f002bd25bfbc9ef7ac6574647b044b5ecee3582c662b5a275422cb18728d1d5eda632dae64352bbcce7e22224c7afc954a0d264f28a889d0aa8f9438ff4fa6c12bdd6f933f99985a8831ddf504a295a9fc8dc95a44390cb000a0360601261864d152892d131c5150a04c2004c4e41845f7093d940c27d7c0cc1307b4 0x19b0c2318ba6e736137c405659a18c2e2dd61be16eeb41f083e2e9420e7c41d74a4e832a98ca125c883442565c2514ba1085436fc34c93d5475a13848431ae137c2336ae12bc4286bb357d0d955e087c42c82e2abc9f2942108300e9a667a3326a4e138381e20a))
(.win [291014759656,288999658549,0x485931ec00b2b01,0xedbe4404e093cb,417659115718,225113092995,0x3d11c04d4c8f6,538899949081886,707914679479358,221336638410] 0x9043d8affb8dc9b307196b424acf62a20003c1a91a5e1d2d6ebf1a46f2b3db87a1dbd0b3c19839f2977eee1470b932d7171cc61a4ae57ea8b04a703a30d57044d7bf2cb6dd1f2edb567dafeae0567e4648a6c6d17206c2396c00486dac34929184250634b1054f3c82439af135e1cd0bfcc2eddef8ec945371412f860f25b577f32fdffa678bf71d823dc4ff4561552f02e77d40caf55ae44d28459684335b40009012ead00be8501b031a6c10c3450ac013a64f097b814a4041e7a0e2cc01cfe6103ca1146a08c0f0648 0x391b83545719f30eaa696cc79a743a4b7454c44bc3cbb465a1aa225ed6556012184)) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c68 : Covers s68 := w s68 (.win [953608216827166,3381843252481,0xf8498c959b,456327800118,0xb0b2d28f06c3e,0xbe566a7abd7b60166837,2296377062275,155595936714,0x1dc51bcdcfb64a5193c7,405596591333,496725185768,3579168240391,0xcc54cbc3da00e1acb,0x4108444712b1e] 0x65f16adabf8ebe6a1424aefe7b77e89917f9aab2dab0dda66fc0081c0aa7ee77f2fa0d47250b50b12d3fde5744c0fa3b871e51053b4d3828b211e605ec1844f1753ab1f6d8a5263f14af9a57c72fba6eae20cf5e7a3a2265314f415d55069e565e03133cdc3485df7a9f4ab065ea14051f0e24634ba56b647bd33de04057cb38fe2b018528177aa7c747a58a7b4ce4eadb4c7b9f26f421d4f7b1a1cb5bab00b0ea0c522e0c8811e3500610e112558664c408068821437148eda02470d1256d400c110741 0) (by decide +kernel)
theorem c66 : Covers s66 := fork s66 375233886043 (by decide +kernel) c67 c68
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c69 : Covers s69 := w s69 (.win [0x1c18396922a7eb3d36b03adce11f28e6,2098810137282,1786970974741,0x3a2d4eab5cc0126837,0x8d72a70400a6438,0x2d9ec7a800a2c3b,1802723472135,0xf2ca6913ca,0x5013e51987085193c7,1388492118214,850382345448,0x97c8e9314992b452e14fae1f660368d516,0x1e5a33a04b093cb,0x2c7ac1504b113c8,0x1a71df204b193cb,0xe72070c4d59e,451137393941198,745970805533758] 0xaecf20be5a0aedd94712f0827d3c7f693ac8ffeb1cbe5bf26c7c74e7db5c630a8d4b9d1f97d8b87edaf58939de48cec34a49460b8f26e9e0de9f6aa6e2abaeb3c8c6d84e7700aedbe97b4e5692c9aa1fd4d56306aad93ec2c46e2022624c41c2e82c53cb5ce081f361c6b69e7f4f127e1ae794ce78cdb13e194c2f2980d496d21216e1914850d805626ad4ef800c8ba50a2dc81020e401063a286038a07f02058028d02e0418d00415cea04b8c830b200020590f122818c12073c 0x363ca2fab1ad168eeb1042109268ca3dd7bc1908f3e0f845f18c1ef8bc18c5cdb1949d36ca2b881e8eb25ce74215852b30efdce9497583dac6c6a58a4a2f83a2e94eac6551c98c5f27be2f8be1183b7f183e307c6108421003094ea5d6bb69b069d203e49f37bdef84a0e9381c20b) (by decide +kernel)
theorem c65 : Covers s65 := fork s65 254971074269 (by decide +kernel) c66 c69
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c70 : Covers s70 := w s70 (.win [2816189450487,1764736157945,770214480954,4158269740264,4234835208811,6446225368864158,8847703749383,5132035163708110,5541589226442,0x62bbb8c849993c8,0x5dc9b7fdb6b2602bb993cb,0x750c399685ace,5708434713109,950896243587,0x15073686c49048f6,5294590950140990,2415736726296] 0x1800024c45dcae56c01a5b9210df19c00bd9b47367abed8a513b6f9ef7a22fd2ea86bdfa000c64d3999d4e584e054d161503cb6242a3be6c5c16cda6859c5bd82f9f76cb9e91b285443d2200b7f24226f2e4d51a5e9358b1595224b1a660f6e7457ba7cdd5149897e529b1f22aadce0b6e089943cf800b1deae276148d96648b5bae8b00b7b71259934db72f142ee707b2506059043628c321100a0a36a02b6ea28793c029d29a4a6690a1a162046bd68086354831b3bb222af0a1cc1307b9 0xc8bbdf28ba717356d9cc02cd8968fe3dfce28492185eb85da8c44ef42abf094a8463084a316460b8854dba708be6e7be0f84815c8d25bb2d766395a16cdcf07c9ef8c5f0939d1a1c87ba0f8c9b17ce4f7087d556ca424e849ec84a805a4e74a117c230742203319746eab51493526f04225d6516c24d6b9d7a8120c94f8c8d8941efd282020d) (by decide +kernel)
theorem c64 : Covers s64 := fork s64 390497490653 (by decide +kernel) c65 c70
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c71 : Covers s71 := w s71 (.win [0x7a8d44c252b1e,0x1ead0753ee3b9718016d51e,565653088965,0xf1cc2b27bc3b9718016d51e,0xd81a5badb97180172ae5,896338307605,0xc313ea252b9e,3829531484952,1748104221642,2284102685642,0x362d0f9c1a80815a516,3767199385847,0x11f42d4fb1571a0166837,0x4aa2896b45ace,0x8990953e6a50a3c1176b1d11a58c6] 0x7d126515eec4bb6262351c80a298ffbf802ac009781cf74eea62f94663b266fd6dd0eca9731ff8d8f0e40eca10dcce905130e0695256bf04d86a0db612f71321e218d2f3ad3328de44378a58712f27758b831c9a743db2e6e961a6f1cbf5c02d9a7c9142cccbf54988642d33803c9043a0593cf29375ccff06692739f66f0c8673bd4115f3c188fd215579971c7446c5156c10318a9d8bdd300bdf1aaa403ab3cfd636dac907603bf38e84957c7d6cc3a08f2ff11bc611fdf82cd7dd113803c9df101f2c61cdb8ac11601f3557ecc2b291097044662a709df845785f007519490e7054ca1307c7 0) (by decide +kernel)
theorem c63 : Covers s63 := fork s63 237794932587 (by decide +kernel) c64 c71
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c72 : Covers s72 := w s72 (.win [119123006696,3280164407415,4653560181635,1827157652359,4562818153633182,3108561540149,2318690210837,0x3db1d60b06c3e,799562869301,372907985978,0x4aefdc543600f2398,2379190184597,1860430801643,0xb8978e3585aee,7430393901831] 0x83c7298679eb52ea68fa1c8760036b068d084d64390f14bf0fdddfb8bfe39b18f4f0e08feec883f8f4db3f35a83a3dff49144032e3424afad2f4424297589ce41fc3a9e44f864178c22a2759af2d936fee60c346dea76ef76b6b302266ef76e9da1a8b748cc315e53265cf80c36ee3b4a4cf735ddeba04d343e90458fc52b71ba50f373db4a259799a7390ab9bccf39da203d9f41ddc843f8550c8b4142b2ac3641c08e2f4c4e7308fdc4049bd005440ed1c75b1527e421a5838a1307bb 0x1389355cfe3e49d1c2d9b94468aad1ac43b528c26de3693d8f7ba0d7c018203) (by decide +kernel)
theorem c62 : Covers s62 := fork s62 373321284461 (by decide +kernel) c63 c72
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c73 : Covers s73 := w s73 (.win [2466335214643,2276562097384,29332444106,0x7ff549e045193cb,0x5beae1e0450934b,0x1472345e52047b8c519,0x1f13e291df50593012d51e,6688802417409,0xd8765cea06c3e,0xe11aa98a06c3e,5082095096778,0x1a15f5310b87b4d4e6,0xd4082fd4c5ace,2057969355834] 0x178cc3dc4365225cc0cf1e09e69a3ef4db9cefdee3903ba9b9c7fd344a2257b0923c4b3940df3d4a4040edf09f8d652f85d0655a9e0145ef276fa1e7d8922e24bc540bb874f07b9097e7af74feab15173b63c91038c4406df6e4139ade3f6123fc53e07da7561949edb916d2505fc39a5ea167dedad2a35f3944b0fd34432e26acf8a38ec326c9edde67998860499fe09400ca05be05912de1a04577f0149e304a2190295c7902f4ca28c1207b5 0x1d1e97392a585460aa526492aae716c234836702b2deeba39736ca16ac1eb52749ef845ed84df1162c58a8e8efd3e0b9a41a205) (by decide +kernel)
theorem c61 : Covers s61 := fork s61 373321292635 (by decide +kernel) c62 c73
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c74 : Covers s74 := w s74 (.win [0x90fb6c992b1e,92030084655854,217966520900,0x8a56ce18dace,0x6afc4e995ace] 0x5876a1c9f4b1fa9306467168504383d3f829f39233941725f5eb63b1d4e5b509b714a08ccf56858caa78f47f64bd32d8129b471385e416aca0de92b66a4859c96d224bf2fbca81cf4817106c1c1ad39f9c25cbfcbb202ad5503e2494234a3c1392f743b2995e3af9c0c770c6f6809e690c6b0f84207ac24036d0085f6e3e09b7c87290d59451b6800e7004c70807c10a10126f001af0024284b908013fcf4c0e05bd 0) (by decide +kernel)
theorem c60 : Covers s60 := fork s60 254971074285 (by decide +kernel) c61 c74
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c75 : Covers s75 := w s75 (.win [0x3df9e55fffb7878012d51e,0x6cdd50e0969d7878012d51e,0x26629bfbd69d7878012d53e,0x62e55f9193ca,0x8fd011e41999076193c7,0xbd21312bbac9e63b33e3feb5a4193c8,0x413e7cc1fcd59e,374430914130894,0x2cb843faa806c3e] 0x3e2a7e697df438c44997ae524176c81fd6ff971d0dfd12c2d07cba4042d2a0e5c201bca853611e34820d3042f0eb5301caa991be3e00a031a90de0bbb39c90e3009a76e4e97ea3625a44e95fdbb4881d300992a71d37b8f7c5e6f5251bcb11a120a5b8734990f62631743420e507b0025774ab0679d0e037c8e63ee3c090673abcc76455a6bc107686adf22cf62ca80925c3802deadff00024409f16faa43a1a871e5555b826631b061097d7084bf55d8c2e6fc04174b8ae17225e70d0998b18e5ee5b80193c4c17b9b3c118b329315562d9118e97c006e89aa143397805d953086288a039637f91c218ca79c5174d394d2320b3c11955ea016cb25241cf03608b6ee9185140f0235d58a1243dfb009277780922b2240a759a015e098e1bb96bb28a190b49 0) (by decide +kernel)
theorem c59 : Covers s59 := fork s59 375468767083 (by decide +kernel) c60 c75
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c76 : Covers s76 := w s76 (.cut 254974737259
(.cut 254971074269
(.win [4129662192698,0x184c0f35843993cb,0x3d2a8caf71029baad893cb,0x265d0f8edf847752aeb,4919284884593358,4666434396957470,2078098929420,0x7d169f930d59e,0x4aad1f900d51e,0x2e4009a2befa012951b,0x4285cbefcd8ee,9728720416065790,0x7e6e78e985ace,6270743462571070] 0x901f59f933049e4994be10f278247ac8a860eb8722ca6e2e78ff348716108f16fe5c7394d7699282da095fb2513970efed0bb736ea470062135e8a2687ff2a29cdc5b65760b21d3af4ff0ae2ca71672e31ce70b1c7f21fd0bb6975f412f1bd9083e7337a427a1b0ff365ab2afb24304f72f1278929e7707f7eabaf7297b4869b3e06cb427d7273db5e0344be5a7cfad8eda122801de78de609b6cd4422d1380dfb060c6775f201a840ef74c40ff01c9a31ae607f9c33b59a211dbd3acbf1339da3acb77c69a06c0c8e4193a07b7c7d0bc20018e6064713b308a140842 0x50e364e7ca2d7c92f8c63966c28b9460f746507882570a9cff8f0a84a5108ecd3a3def6be3a89a23553e4c7be2c855ca85c5713e9f291aeea321768db8babe315d1f27426e0c6689a35b395952b41631d472e798f88e64c95c1c209)
(.win [132601628924,332045884639486,362459245077,55715631803118,0x74773b1ee79ebaad893cb,76145262660785099,16451474378,0x802b2e185ace,279959063610,0x2ae1051cce00126438,0xed5d0e985ace,115206051092,79135685793182,123792865036,270984620644] 0x13dd87d0bf9176c135bb24ddb6dfcc34ae8f89890d538d9869a76e368e65f65bbf245919b0dc3d8c486228e1278afe3197902a0fb36b66e482a2a6457d56d8fa315c84a42d102554a33fef92b1f0fc6d044286c89445b24f7672bf8e2f924c0a8126866da27ab9715323770b0496da47025c01dd327f9f71b8c8a1abaa6cc4b58ed092bff6eaf9c61571c1c28518b9e02bd7cc00e5e08db9530d84323581128928e8b3d3a0c384025992225a35f800137863460023828404a932d64cc0e05c7 0x5a7566eeab53014101))
(.win [2050068859962,0x9dfb172cee00ec8b3,0x11eff14f46af3df90d2c8e1,0xf2fd1193ca,0x169cbe8c042193cb,818243721446,2961767946438,0x9b31341b7312d2d5553701,1494367414805,286507475736,0xf5365f4fcd59e,0xedffc8be45ace,6983134352534590,0x9e60b22152b1e,0x77ae2c1fcd59e] 0x401d469d29e492ce04869e16bee97dc86743efd0307812812816e580185ed5e4611505a4e26c50ba06573b246abe79c96143d93e83b625baf65d72c04b542297390e2509a91c92b270d699d25f4759f49dd00f753acc3c184716575959444da7d306db4eadf5668f68549e73097e85a1b7748c65df3b577c1c759efdef6316aec7d07651ca02e073e88e860b198189dd8c0f3ce25b121f63c0065038e15a1e641b25a1ba8c8412e4204098053796b031c8406c74029423206aabc944a910a1407bb 0x1342584cd7a835d3a244e7b6f07c5555568a65c115a64e8b9d0b42108bc5922e70845b27c530a4410cbe2ad2e6a945f4a340fcd0d354aafa1cfa9a40f3b95093aaba36933381c3865b5d93a63596324085ab509c4f6649d074cd2bb6b08c193745f07c45c6c12f8caab936cd5cbdbf41f08422f842307c01b1d9d75b61692e526b41e20d)) (by decide +kernel)
theorem c58 : Covers s58 := fork s58 373351175899 (by decide +kernel) c59 c76
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c77 : Covers s77 := w s77 (.win [5080404741178,0xc0b4ef6606c3e,0x57a748658c8fe,1189034380339,603887580039422,0xce7d28d60c8fe,471709922117886,0x9b9bfea7c5ace,0xbb7228d7c5ace,0x43399f17c5ace] 0x9ca812e1313c42e08b92b97cdfc502f72cdd94ed7d4a7f9607a52cdf535899f952f32f95c3253694af389a4e7d8d33eaf8abdf7323a41c343b235f4e14aa02bfd566c5abc0ff2d1202fe019d1f39f9ef66583e8feaa1cf9d3d900e846383d9d7d1411e15515a29aeadd3c614777845b860a2c8442293d1220ed9583a85989f84153a1d220939f1034580855640229b3024a95d0ad34354ddc8211870422095b2575c89755010ec6e645d7004d9f185435054c9005d35cf2cce95426e7010ddc024a87e030c3a104a1307bf 0) (by decide +kernel)
theorem c57 : Covers s57 := fork s57 390531045083 (by decide +kernel) c58 c77
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c78 : Covers s78 := w s78 (.win [0x8d989ecc92b1e,237943180346,0x6425ec3506c3e,1597618048051,628788934028062,0x26ea30b97c6408e2c3b,0x93f5e5c85ace,1861916890058,0x144737288c00f1acb,0x23a69ee532f82878c539,507446713963934,0x44b8cba98575a53b] 0x1df080dd958787b4db1d184aceb1a95fd0c7b250d0c49f5549f355b497ee7995e69d8b0c62276ede68f1f94bdee2b6ef92484013e38c18bb9cebde28e3c9d2275045355145fc9f5c5337a1b0574952d716b7375bc454095895961064e28f71fa509d4f44b56fac33d5ba61427c843b8124136d111fc204b4191647769905640084a802289501103e286270261ba0879fc16a2da95208838c110732 0x850d53112f530b0eeaa5a1ddb71a1e1816182) (by decide +kernel)
theorem c56 : Covers s56 := fork s56 254975261547 (by decide +kernel) c57 c78
theorem c18 : Covers s18 := fork s18 390262086491 (by decide +kernel) c19 c56
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c79 : Covers s79 := w s79 (.cut 255210141421
(.cut 238030272237
(.cut 373321284459
(.win [162740620339,2706639235684,595219555079582,0xa64dd7203ed93cb,44722131914,3986057401290,5619216102275,4444887504148,0xac650545c6c3e,3065801886778,0x3389a6800a2c3b,0x6a2edea7c5ace,7193791877141742,8447893687790654,6728214774600942,0x34a8e50f0e2072d2a6b,8307113251855054,533237126159054] 0x23c1ccdefb263d88ea9b264c666b1a678417daf7eb257c2c75cb90df2ef4b5510817c7e110938113da899cb67b0594f0c59f5a30c0ad576ca0cb0d7cdf6709d0212b10a55da67b82ca8b0a1c8238f200e983e4bc3c8c5fd2f941f0a04f68281d0d42827eb0443dc2214231a683e3b40489a258c3b280131ee986d60105419274f0c010373440c3bc020451b38342c100c97710010102fd440e19364c843258c664605b3a2883eeca04231820c140833 0xc133c2108421083e118bc02ed044247f9a556a9b7041ee213b1df94b8cccc81fd28968eda49c88c656099cbe506ce2b83eb77ac37d918be4d755f132ad20064babb1b5db6059e8e049a528ba326c6518bdb11261c2107c22e846717c007e718694b9d0cea5235011f421f52a3432ab3bb0169ed836327ba72abdaf012d39ca85953d3a4d45096a538ba5083e138b9f00588566b945329ddd05bc0ad13932515ca557c1af00334b2c6bb0656b3493c021519bdf09b5d39c610060ac52c6ea2aa36d779c22213)
(.win [0xd2c66939cd4ee,284480293946,1841589406778,937269734121,3372642022275,361916601290,0x33be72a03ed93cb,0xeca77316cd4ee,5286892249307854,995399788188958,0xcd0505a00d51e,0x94479865c6c3e,768598697864254] 0x2e54af8729650b4e09c4c4c1d3f9e5ea1834704a7ac004a34f17f3786b11be4285f5d7e36528b931a671032abcb378a65f42bd175af2216c0a669122136c145ef489ed94817cd0649b0478e95193118a488613f62eac826805d0158af2bb02a6494655663069fd078a4b72314f8d2274e0b0195050617020dcc002e740080e073b77a405e404ba5208844e4f86935810cb0c0aacb20037888487118813b17c0092c0051ed66b319921728a2a064a3029149a92b3603136b40249aa00c1307bb 0x3c05d856eb56948f530f3cb7cdd4949ec641cf2dfd27698e1a4382be60ddd18c62d849d06be5228449acbd5338554c8257ecf8ce2f8d5ae7ae130de4df25de4e4db3234e61928460e845d1842312a5355a3bf4b71e528d1082f7c9cf8c62d8bdf2a3d42127426f7be516c81a20b))
(.cut 392409568987
(.win [5670332601290,9210456249292,0xd3ed8613383,0x38d9b6867c5ace,9484423973946,679005678652,8408513343444382,0x27eb47316cd4ee,9741567158703342,0x525836939cd4ee,0x8c48b88d0cc7e,0xf4a975a24d59e,0x35bfe446a4d59e,0xea8428d7c5ace,4790501404072654] 0x1ddbbb042f010418c34d7a490a5850c13a9771a0621ff0cb13496d0ddf617aabe84955ff0ff147cb6c38dad0f75175dacb578994bd213e059193184aee754748037d9755ab3f4e189a2c9241a7b3001591810736ba0e402e3183050086530402e4860691980498070c27720823bc580cef4b434451817691c711f4073a90013d870172ef4207685e183abe82c397680654c5a8cae960188b3817c2280014f0204e044185dd235cd5491802b011dc0390ca43e2290a3c41b5f8057941837ff00146934528a68d0d857418295e2050f831ca1608bd 0x3dcfbd1f437d3331e301a82b23bec665a6cbc982ab3a4dd396d7ff875b06b69cb130c9ac43759a892ed97ac1c30cfc3a143a1e8b6afee0d23ce9ce4bca890837e6b06deb28215742955ca4c851b08bef738cdcd84a0c5c6332b2dd8bafe6e0aee421e8f46a46a3115c650883af219c6716c22e7be1171d52f84c28d22a9d5a5b6a0af27cd4d93dd0a5220c1d64f931d17be129441c20f)
(.win [3439356089292,0x3ed34116593ce,3672690158652,0xc3a3446a4d59e,304876435068142,1964928742275,4776581623764382,6915475348706542,8389576623938254,5395127102888654] 0x2c65cd3acffb1a6a3f76f80cf838669474474cb9a5b5e91b7c934f7f22952205c12489311afb3f5ff5bef9115416c570b40726ff2de5c9d5bed0023eff3c7541973e42997df342019b7d88f9d7020afadb7ca783030b916597bd7406c122b350c166a302cabe6c8e84f408002278c0803f0c3b0c984075300d2c52450421b88848f269032542096b140396094273a34416a431272b00ad6b0238ad0001a01068c6cd170720246ba7045605aba18ab00c666869033002818e691b7425cd4005fa0a4c7e1c8010e0003d4802a7e80896e00728e8347bb0811ca714a140845 0x4eec1edac1b18ce4c93413913add63dacc35292d81c1ae7c9b293db18c6942b832527c69073a2fb07be3083e4f7ca2f8b81a205)))
(.cut 235878602605
(.win [749862052715214,9003075965827,0x241e4f61b513ce,0x58142be1e4d59e,5859966250035,9839973930159230,25949352833923,8708378484594078,0x75df63e5b593ce,0xf0f66ccc33,0xbbd96365c85ace,0xbdf46303c85ace,0x63827c6290d4ee,0x42bb23e290d4ee] 0x6ed8f6e1b2f3c81852681e0654b8ab47480da01f58229297c2b73d86dcc37f4acd3589404e9d529c85b705b22b62a0ad82e85a026638b4a2b7703142fa9d2aef1437ad589579bd0aa5be740f36b5a042ae49b771f134883bf7a384e4387888a973744e9a11aa240898f93936b002020c1b0f02f685611a48a204551985f09950a0206a420e4d0b0dfcd78a16d46d0c8cc24841cdd7140884410cd456c497302351d0190c45c610eb570c20c9bc935bfec85cc804b14b8008cc60040e43af0cc6ec42249d8009d02800dad30066e33190037b0801b9c00d3bd08aaea6e2f48b18a1709bf 0xcb8b609a54f5d4dac724aaac16ac3255865e347c235ae0b9fd38824f26cc7a24a19d2f32386148e566e263365a2f7b1537c75c64e336ae707b2128d20e5c64f81ab1ab5b0ac0f7bd5f3d325254b2c8ac3fd8624a5d77dc54f8b41e209)
(.win [1318007411587,0x9198be290d4ee,1124252595075,901402526274974,0x5be9c61e4d59e,772063165205630,0xbf265fb485ace,0xb0e46e1b513ce,780098850853838,438273208292302,0x93394a508d4ee] 0x17298c7c0224de1a778de59a0920fa5e13ba0a1f39e23515cdbd9b519725e0ce4ffa2b275fee8782e4d6f3b7240baa91f6dd36942ced57e62261a2f1ca7f1259516c7163abdfc9f16667f75413a6c3a697f9db837107216570a4abe8f73790356c8646a1e5742341c1609af2b7458cd1c9458e342696b6a78c51ab113a7fc90a9dbc4df7ea6da6fa2d50f28bf69359a588f0d47a29436339ee2cf9d54772adfa6965af0152dcde803f871b8b8e7caa6e6a1184467c2ce3d91a1153a50d9081a7991081307c0 0xc1227a73e984a54e9c8503b2557c2546b1af944331adf09522e8be117440973e4a8dd9aa5107630912420f845f28c5ce7bc2b6ddccabdf185a8b5c1929461183e107be31840005ae8e561f8bad2c34c14045ec8c5b495e299242debdee951ae9d68c63c115ca8c9c12ea3df6b2a843c2118c20f83e318400d02592a5a8d652cc7481e20d))) (by decide +kernel)
theorem c17 : Covers s17 := fork s17 373321291485 (by decide +kernel) c18 c79
def s81 := a s80 392413689579
def s82 := b s80 392413689579
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c81 : Covers s81 := w s81 (.cut 373351176923
(.cut 254971066221
(.win [0x2617e5e34cd47e,31597707708535,3189968810883,8940719035438494,0x3358c4a520d59e,368911689019,0x85600dd485ace,142273753991,0x6b01416cd533ce] 0xd1740d0cf181e53fccc54d8abae33631afde9bfc2dbb7b2593476fa4fd611ca98391138569ea05f0b295405948975206b0c00cb3eef2a23966c6f3bd8ebd6f3b5b3075be7d34520b28aea1d84d1838e31d46476ad53e6f58d8bf99936b0598bb59e44d1d058a4a00447900a63728490600c59b1055caa1c21d7f1137300740c1019b80830bc21dd650008de619c4a1684df14042009202e8f005cc0450f12bc246037512c43c8370a80c427990c10ad0868c4e2536f30036e3892853e942d284042d19814a1508ba 0x3f86d42108421183e1184002a63c31b3ef57b1c8ccc072945ac72a8c55e1acac15a931cd53b4e742729dc0359be4e651f5a2e108404ecac22f7c1ef8461293826206)
(.win [1904718197635,1845451109255,0x65e3006b4856edcd478,0xa01ecc12b9e,1826721417335,0xccf744ced496edcd475,697680362001822,579842682705310,0x996cafb8d496edcd435,0x1a1249c41dd990cf2ac5,428408515384734,240434883221,857823001467598] 0xdf303e29fce73923dbb2b97405adecbfd0162a70ef26cd5f55a62230d0d93f445454f8ee0c587761f00b921dbd1195550ddd53e413c3a86d1bdd729668560ea6c1cd38fcdafb5579dab7d3beb43dd06456a19a00337cc8477eb097e92c094d568e65779880e74b6bd263a08c256359b449c8ab9e6a578d70041ba5f1762285a2e65b635187c84530c839747f8f79b878a4697d5bfe139f34184d111ab8ccef251b1df7d8e8338086f2f6dbeea82cc6fd21d321c6012f288da441011a7c57f32454390362556108a071cf5021180081307c6 0x1699c5af8b5f58cd757f634df08b9f0742139c0bf609841d37be515be46e8f64eb374a6d4be4f04ded7f65a64c4dd076b4a4a328bdf083e2f7c018206))
(.cut 375200266093
(.win [339504233764302,0x498aef44d487e,0xa0d35a520d59e,8324604201093374,0xd7daaa160d59e,0x70c790d22a01d790cedc7e,2245881764555,0x7e2c67450c87e,9322889930918014,701378849986814,0x281eb8ecd533ce] 0xf2a699391e3db0c8199e6ee2f70bba5b387e0f9aa9f7d55f22e5a6fe14126c64712c04a77e74c596e43d0660ccc0bf639a38f1a045ec8ec6d248b7c05e5a95b0637519a83c916fa33623383ff55a0187860887dc0041aa5fc59f2011b7360468f75abce301e5c14a2f829f22551cd660d329e1c5c50c974e60c0b34124a2dc341209cc67e08fcc68f15cb5b4008322a16e078f3d13b182d6006eaffb68c3a610d4b4204ffd4a52381fc378b670e1d9d402caa8eb6c67ef7abfc00f608947c6d61052534acb5520c47b652a2a8dd245fc020897c33389b0b93314d001744e8c81207c9 0xeac5f7cbb096981e198989f45c6e6aded0925469cc1f07c60b8ca095541c203)
(.win [0x52406f450c8fe,0x7fe6ef69cc87e,469038299142398,2834981270403,103223146380,2160153151612,0xeab52a160d59e,465671046616542,0x3c9f465c533ce,952029516191134,0x3acfb2140b78e,337687429536462] 0x16ea789dddb744c68743da51f26a2be6aaa1f06860c23e17c7c9fb0ef5841e7712ad6249ed64b04b6dab19d1016d60210bde31156a242b86ad2a49fe349a2e523cde246078c7bfd06011a53f6ee7b5be69bf15745b7044313f00e97597763b9345ff3cd12bae0d0227b64c26e3c44fcfd85751e4d3bbd9ca93f7690d994674b988904af63d58625dc197f48b7a8da349ffab92860979b0ee7a9f1830cb8ec4aea65510222ffc530e9562450c7da6ad64d80238a0c54d92536b3b5b855179ff0bdab4571e38cf97314116808120743 0x9545ae6326ca52e66d42b234dd5abf3294146701a8c5bed58c9b1356ee0007496b1946b2917d6f618cdcf7be2f7c6109482637d5aba22aad498f9015eeb46d1776296dc2e2cd2b2839ee8bdf0acdefc4c2307c6108420e7441c209))) (by decide +kernel)
def s83 := a s82 253092091611
def s84 := b s82 253092091611
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c83 : Covers s83 := w s83 (.cut 373351176923
(.cut 373317098331
(.cut 235610233563
(.win [262014841731,55446429029790,43180000589598,83425282167,4607838828318,0x894ed20c6c7b218d435,234767063755,201879532423] 0xbb12aeab6a7acc079473c0274284628b5ee4103e6b303d1a9db8e210d3479a1f570f5b35861f4e7e68ab27558bc6873b4b785ea522f37cc77b67a0fe062eb821bebc77028cd68943889b54bd131bcedf2a09f0bbb1486575b6b646cb88749b4f862977ab04233e0a15220dba9e22591ab6821f54309d8062c8898ece12ba280c0e05b1 0)
(.cut 373317621469
(.win [2489657668483,2471091581831,0x84c1d3e04391383,0x6930fe042912c5,1743985367270,0x5bea29d312d2d3b8d435,684739372342,207146558779,1107477448823,489344735947,2455659682507,0xf04c25a516,0xcbbdc710b70e,0x42a90c6c00aec35] 0xb0c81d7aa4ded56ca624ca6a2e40e5df503ca456e38af86413895bdc5f8b4ed3e9b0b7a8556875a61e34ba4d6d3d2a6a79d21727f04ba967552e5bee6330e8dff0ea88a825b05ef882040281cbc23462eda7e754d0547e9a9925d7f5f3be4095899658ee9ebd0c20fa818690438c7aa3008ce1af46888f32b7974014ac3789e5c30548eb650d70f1b9b73de8f3477fe923132a8a423e8722b53def83c8c9bcdb2c1a0590688f6ffc8a7477845c2f59812a90471e19def47f21d1e70e6e2fb02812073f 0xaa2877cf169a1326a3098778a889876a0c80ca3a6e1b6d858c12877a69ba588690105a5a21a259eee01c185)
(.win [63332193196270,133345915783,201530618755,0xdd85b1c0d8ee,9679816973947779,76827904119,4694196181710,136343722699,0xf9f3ac7977303b6fbfe17bf455a536,0x6c319110b70e,100901919435,0x2a0fef312d2d3b8d435] 0x1b301ea3576bbe5805232605c7275938051b3c6b635ba8ee1311b8c4b689049ca68709b8009a2f7461978177226b73bec1a72fb190fd413f985fd39a991bcb56a60b62c8e4b5bbf5aaf3cf1ab2a98d5c0a8d0f7e8e07771e1e9726cf911b1330218c2501b1c2882619710c581e129965690dc85e7a66535e3f76125d4c82ba05630421ccf9788029c40c5010125a834c0e05b6 0)))
(.cut 254971066221
(.cut 373321292635
(.cut 373049186011
(.win [624688444291,0x1b8740061865f550d435,418309788723,244778060023,150523660407,825005775563,310859084679,114875511559,0x24492fb99d90d0d407aa1bd0b18122b506,103287924027] 0x1405cb40c7e19e766bf3278918c3e868f2050d42ce25740935dae7e11760deeb99a876d4c100d75d10e0d601ab030d9b10d9a17c03cb3e844dc34f407e0c48cd11eb08cff62c1a767ab600e391aad0214e15d3200f6c60f665151e192c6d84cc205aa278803886f2100b0182e1a0c43b80d49c391e0cbcc10062a 0)
(.cut 255210141421
(.win [3134429907063,1397347634234,2369821684615,2616103875459,1645297603530,1623696397363,382435435835,967974888763,2931068771019,0x64eff4ba2f0116f0d435,0x2c77d94044cc876,351619682949838,0x57af9048cd59e,54547545118110,0x4ed54db98b70e] 0x321aab7742fa068a1ceb1f6d22f17413a8fe27259d6c4207acc87edd5c8021d3c2581a250253f17ffa1182419b2975f7aa35369e2d522b08d315e6e78330fba5665436438f0cbfbec2443b6424ee63a2cc95f9eba5827cf821095080f4a00213903bfc504122f00438722109e5011035383598435b94342489401eeb84adcc189c604a62893f6e1066dca0fe340070240095580c29a040be021c631028b00834b54c0b02825fd52255c60196002124a48647f34978d9c777020594eaf03ed30c13073e 0x1c818525b6d5aa5ca4c085324e646af7c1d34d42a2d9390f8ae4db6b2f1ebce30b35d64c1919c46e959b5553c57ac45ed12169b09aa698562a8cf1bb27c6117464e83a3050dbe6f74e0e9ba3273cd2af7ae754523ac1d6e23b39f194631935cd7481a20a)
(.win [0xd234074193ce,1261282857859,2779688022915,1626670699205,2479896998791,2655908055159,648561085491,0x4c9e4048cd59e,0x695f3c862f0116f0d435,819678979387,3701595970251,0x77bf5d64c5ace,960186864691,773811399733,209788660787,0x586e4db98b70e,295858213279134,32334783803] 0x306a4c280f0beb54a19defa9e6eaebda37fe2ae04b5ec92be4c239e69a438c2871638ced9115d1aeb068ad7460fb98740d6d224c4c0fbbbc4f91c4daced73f90c2664d4ff6eb2840e690ef98a29112fdddb4fe3baede20ac280baf9eb4dad1cf9934d27ddd1786684ba5623a55fd8eda3a04084cc72dc82f800a9f9c693e20ff66ee7973a37b23930e621148fc8865274d3661a8f0840ff095c22586d1bf8e3c9aa7cf2ed00001646180b61c11cc20c91004a1307ba 0x2454e2f6c9163ea0c64c02594e4e841b07c22e882a26aa5b39d1ef859720f71b273e318c21093a34d3c631841d07c2118405a274dd07cdcd9c26e78dd6c9c9d78c20da41ed0a2db07ca0c9494dbd9c41c3e10841f18b9f293c1c209)))
(.win [5712086354995,5770157044611,0x73bedf670d43e,0x3b6f4ad4086c439,5563040215943,0x50b33f688e53e,7940643232459,83808855355,1396575610171,0x7fcb9110b70e,0x73b82c1fcd59e,840356592407966,0x93bb3f698cc7e] 0x27987adc291373beb5a2efb64d2d93d2a787dcf0ad4a499ae6b6e81c6727c573cc213e84513b5a7f9d67beb8eb1cf21fdcab0aa56a10281255c58a288bcb4497b0627a02bbbf686e8b9e376f91c7d7f05b24f326b4074fb0c3f2e21d7c651245735ee3b935144e23bcea42a588079ea4df2509aebe777e330e530620b66e0d15a1ec5d6ea31cf455a176e088fe44a2510d425721065b319f7dd602250e5493eb262df3561e13f9d197a4e803195f1ccb7e521c18ecf28a9318508eefc12fbca20bfbd565a50d8b8c92a2a596d2322a9de2462096220c3634213ae1048140846 0xa217ac1327b65283d91eb59ef842128421073e411c2e464c68f94614ac81c203))
(.cut 235610232539
(.win [234137138051,0x24ea61259d7964da90d732c5,56520377391854,0x86518be55ace,0xcc3c57374c6b090a3890da959b,445234361223] 0x2146006fd061e118e56da3df9623adfc28b068443a30471d52cfb237a0fc724d0fde98ed2452b26e90b8d234a5225f0d2f5b4ddb0d48d36c02be557c97db6c2e4654583a872fd72999804a0f163fe0853ba6bb3ba209db84992bcc095004948289c31e9d620f24014e864af44daa38ab11763f0433dc6890506306c99a734eaee10c0e05b1 0)
(.win [30614907073411,32420888392583,7799787599222174,0x2f6ebcc1fcd59e,0x862ccf62f3df90cf2a85,24456580614263,1246383053515,0x946f9f698cc7e,1640415733051,0x2378af33312d2d3b4d435,3728650577211,879762059867918,0x2e5739b1e45ace] 0xbb45a587b176a60841ad671ad6d2869b31a344349a29c0d6c5e253ea0b507b25f1aef1893198ed0dc4d2dc4e509515ff7090696f2e41b1f131a209ac1f425b1947223d066926e9ae292740259d7be228420d78a6bd266bf01d427254620f3f163512347a04a1b6e654111f2ab2793efe9fde5091749dbe3a4c2ad5cb860eb6498f3952d8769827d9a099545b014433389fcec17a7b5ec3c2180486fdbb7587e3ba2f7017ed5c32849bab39d5bfbacca4d6cfc7c55962843d34fd2b4c5b4aacd2341dfe134fe372673d646f5876041c5ec9dd55a4f273e920d020bf9284b35ab9591dd252c86c8479f471484c98734a170944 0x2584917be108c2507b61158064a307be0f842317c59c22d7be109b9f16c9d2dcceba10846317c21073c1472fcb50d93594d55b102dd19065caec76175cbc22206))))
(.cut 373048662875
(.win [528377787267,0xa03164b4c87e,0x6c386328ad090891ac5,389031841286398,4335311636734,10813753456,609669421771,110207280443,0xa0f0647f42b4f40087d545a536,0xae739468e5be] 0x4a7bac0ecce06dbdd7575b82bc3da8ec028d9c799a95bd036911fb974dc105441f9650a2b6f0b1dfce09a3b9cf079f975d24359cb5a8c3a3fb9daeff7456f99a8acab1233c070f8bf5435bb17251c503c8c1e45953c0efcf2c7d96ea7ee8a9de70b5d4f809800fdb2a093582ef069d8863c400f6c081e04062f2328341a1f800bfe049c91413580e11d814299548bc68957a144c6305b0c085330d12870612880d9f2809d7f8743d4421bc814c0f05c1 0)
(.win [0xd5519865cc87e,285870378502270,469669812947198,65562757372,0xdbc14688b70e,0x4401f92ecd59e,3608596716235,107585840443,2258477294907,2406639547267,3557346850572,423469042741,0x83dc6b4086c435,0x81d2c7f6cd59e,0x15127ba7bc49b90ced53e,0x570c98d7c5ace,0xb0e30865cc87e] 0x92a9af57ec7b7177d89b0135df6ac3be87b8e404703fc1d3f45b3e0aae966b999d8449de3d75fd6e8aa736c9a7708984bd04b317f64975189e28c5f4d0a5f20ad71d77609c39c651e08a55f0e7049d4fd47e8d0f7e53930d631514326d43962bb4045000ec08597fc4711440448941424061990d501692c1a002a302944912bc7466bb7c1858d802402025406d95137210ddc6809db8831cdb147136111b34632574224c1207b5 0x48c68d96ea554c9ca13869a10842107c2108c5e4aab9af842cdba5f08c70c67be10849f274210802c7d823fd25b73638a1070657735a85bf544ba8115425083dd64d1f0bc015d94a4e6aa09dc521c169908c1b77422fb49ac0dc1b88e646bb64a7c94140624d9452abd2266d00e04adcc8d9d474213903cab63db1a3a6e84251283e707c20f7be5084a0a3355b28b2ac832148c01c20f))) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c84 : Covers s84 := w s84 (.cut 373321291611
(.cut 235878144861
(.cut 373082217307
(.cut 373317621485
(.cut 237757184859
(.win [87143822211,0xf7ed451ac5,150496139462,126684865846,160805181638,0x69d713f7667182c770ecedbed3516,0xd31940291f604853f8b91acb,0xb73cbf24cc7e,57520165865726,956104756275,68421748611326,0xe971d3ca25730df14dfa54d4b3,253505938747] 0x15d6f7694294d8a4b8f47edcd65dcb31232b165397d4191d0fda4fdb5ef4372f3874791ea9c70c05414d105e0844a2962445024dd2a468bbee5942c556357c7e4d3f7b1e509511e7f2e24640289952c317d23cb109bcafc6f1242b0d88c4aa556bbe49ded3de12b26fe65b38d8c27930588a126a76e2bfaa77737fade9a5f582c42b00d97a2022602d452083094454114846a0a2cc100635 0)
(.win [0x93313e0cc33,0xc2360c53383,3552271209347,0xae6d569a536,3349254789318,3788128393931,4623080990011,0xad5bf351acb,1165203658950,3693928830101,0x9492fd897865f55cd435,1883672746693,2063345193669,0xe6e12bf0dc8fe,262340144181,0x401f86344d59e,0x61fc23f205aee,0xea1503c9148fe,0x6f584bf24cc7e] 0x2a057595fbe61bb7f889bb0f4f8999106b1cc452726e8642848c49c2cb58837511361ac4a8c77482a7d43d6f434eb4bc827e023fc9a8c6411819bcf78a9e6e8fe37bdf3308b54f4f277c77778baff0a5327bbf2c93077229770c61f328c4d9aec05f8e1dc7551eb8edaf0e04bf0ed1dc7d8a66917f2c008c9734944820019f87f527ce6de90a63f465a3940fbbfb6a166b01bc3d8988afbba308b3c29f81980c565118a140830 0x343b63a33b8dc06347ac0579d7da86e8467c80e80fc8b4e37cf2b5a0d2300d7205a5ebb4b05938984443dcfacdd3745ef93c21a34d67ba0d45e4d4480b23a8b849d4bbd6f6bd138492e8466cb3e52630b4ac1cdb4d6f7de0d8bd452a6556e9af73e926afff341f193e10745ef8c457650acbc2059feae120965458f9420c8d64f5b41a9dea6a35948cdef8d0df5360e9d5b28c2108bcc3cb6f19adfa645c89e03a11a5a5de5183e0b3381e211))
(.win [395912664897774,919164516649214,760147770165502,683430984076414,372432361278590,0x3f859b1c0d8ee,0x76ab9b1e45ace,0x6a61cc1fcd59e,721626403715,755841446787] 0xd8ae1e99396d52d7eefcde2c9ecb640d8f7f79a7305adf6e37425b77929292bc8879dd414cbc648e72e266ea73009c25d5fb8b2c98e82189a82af1e173dabe451cf63dd09e4e6d6aecddb37660a9a54332b29f206f495758e6c053add6c48a404f26c3befbd5c9799684d3665431d9359401c8fb1ce92323798d42a9a04413f6ff4929c8ce948461c5b985ceb8032854400d02836a4a1e24192b58a0a6609077da3bfd0880fd2222a687571300ae94a0a0d01ade4e24a419a736023aa478abca146f3e06598f837b4d014cd802b1e00a1207c6 0))
(.win [0xad9061ad5c8fe,21970379656243,6461084978234,0xd6f8fe1a53b,0xfd26e85b05ace,5979679486925518,0xc39b21c1acb,0x9a6e2a8d495,0x119e03a8286c7b21cd435,8502688945098,5707161482115,6120380111563,0x460f14987148fe,5943099170540670] 0x959f59964bb905bc8e0f0ca1093aa5fd00a8e797f4df0bb243f0a9171a5452c17a7cdd205533480aec6e128d68cd3733b0a6119f96528350c4d91473245cdbe98efe1e6b02fd4b03d5d3113aaad99bab88113709bf5e6ebd3685668ae266f57d7e598d3dfc3f18dc47568a8dcebd385cb5b2b16a62488b40aeadcb9990ded86bb48602f13bc5a147ea96566011f4c09a79d33af2099e45799f05bbe29fafd9fca1325a56f88d7702ece801590fea337d0e24a9fce07ea90adb8f5596df63c78855332afc6ea05d981f4e0356432e4cc6598678d874188815093f 0x15e5626bd3dd17cd2dabcabb428e4d212b28d7b3069ba6b695af9518c6ae028b7d47b1aef9550896914d698aa268f8cd4a8dc28d464b5be54d25f3b38c26422e73e32ab5f29bc1f1b5f3b6971446308ba24a3e517c5f28b6138380cca5b60cb4ea91b1758aaab1d4346ee9a1d17515ecb6b27d1d273ab16bc1e20c))
(.cut 373082217307
(.win [0x565a1f9aeccc7e,21870829685811,58792227451779,26729624163477,0x47f5b4652c6c7b21cd435,32600184068811,0xe748d11a53b,0x7cc80b187148fe,0x705aa7ed2c9d90cf2ac5,0x2d085120b4d59e,6233769670691070,0xb3430c9fb05ace,0x271b30eca113ce,3915161610853,0x47393f631113ce] 0x3942d4ee2369012c7e31ae42188985b8c108ba1e2ff175c9e09ad045b28d9fc3c00632807cc54d89793318beb111c983f72f7a5837cc230df5ea3b0fdc94d51abf641102d9a0fadbef9c52524f4cbd83deeb54dc2a0be0f028b1c0cc18915b0e0c4ec3c2247d2022dba6203d5f408591d1c507a6d0c00985104f6d0f0c74ba42955b49452012111f68267caa8ece1bf6b05a93982084691512d5c29a001901071730004c04e015e667281763690780f98f5bc0ee84c1609b2 0x1546fa59f174cd1aae7368943e8e8dd5194e2f6300ec193bf4b82db9b20d19c84466fa39d47456ca4e3940e94db18c20b7ce900c1829d64c2155ba108441cd97399f18ab346e166195ee5ee5a2b0631d3d4c7df0d849957c1ce7d68c126ef981db9afbd9f46a0ef99194a356bd93a39ec53f03a568ba534b22f9d04865943281aadb68be3606d3bf3165db3621fabb49b5d4926b25ce967b1cd448e4e2b9c5b29d1ed7b822210)
(.win [0x9873f9aeccc7e,3187146542131,6428622902421,0xb8a530af66c7b21cd435,1659726046523,3413488966347,0x118afd800c9d90cf2ac5,631892741010382,8739970429827,0x132a6c230418cc39,7667189317393102,0x29b1db187148fe,0x5edc31f9d48fe,0x89b4920b4d59e] 0xe70f5b8215704682865d4d6f7fcd61e54722bec10839340b3c9286aa63310cea49a1d304701c96e40aca92ef2b3fa8d7042a394a9ebc45ee1e1a685059e306562a5431bb861c2e286131cc51f51923d7cf201cb81c25fd2b7c814a955e7f0c12f7c8a6bdd590b75e7a7d4b6af9accdb359574489bc3ff48514ad5c8e376fd9a789ba2cc026f2541332fcb3601e863d4ca59a745d717131bb741923b3ba2e0a699ca38ac249a68df46b81c1458b1827b7c2458766010b443e318068f6b08a72231ea405509004edb01ca14083e 0x9b832f9852a4d04553e0c992758d1aa18cd52310bd78ba898d14e6de71800fb06398f571752ac0b86105709c28e83e327ade0fe91722734bb3a6c52b0337822a364033af70e805a2b631a3df27c6ee5c41b4430c430b9418dcc14082e846561e2a2875a380dec7c21284211835d088504ae54949ce8c24f63c131a8a5453a655a79cee19c926b60caba4f5c6340260871ebaa25731ff964f5242308421083df18c020210)))
(.cut 255210141421
(.win [3615177100339,2693531225146,0x3ccab866148fe,4803973356235,672506160443,2400087782275,2151048877002,790959347258782,0x41f4d46a4d59e,0xb2393dba7bc49b90ced53e,952667524617470,632985985535102,0x62609f17c5ace] 0x20870b4bbffde2d038e5cc1f64cd7f3c0bc41e932a9045ced7f6dee299c69853dda5aa92f42cc67d006a9b031e67017b3fa12dc256072dc01f6924f14325af741f4268f17cf1fd8231692bdf401fb547f2a6a60f820215349ada0a78022582d8cb96f124fdae1d8a8c0207bfa5df5a7d5e866d56c543c5ffb72b4de5a8df2d87da0471caa47b30f022fa45e0e86acb86f792bf7aee8efc45a052b64217eaaa5ab2c9e4f00fad33ddd9e8441cb37c9f7eda8c8a4f729152799459b59e7316b0fe5a989ecd2e0cde179481207c4 0xa28a196d567a13712764a00339f619d1f8e88daa548a305be8208627a185e7de821843c75f7a182381f7627e085e0108be17637177d6aea72387788a18208207e07e186082005408a57de89c8de79caa270078e2a22bdb8a665b65e7e2022979e8a07a475d9256599020289)
(.win [3851105127475,4371253367683,1400008422275,0x1220e8b4a7bc49b90ced53e,949068080443,0xa28998d7c5ace,2925711596235,804810616788382,293706198069,0x614d6f3c193ce,852914276453502] 0x11b0566dcdabc50ff34735710cdf97b573ab2ac65a35eebb33df043b8f565dbe3532b921948a3b258ba83f0da28e24ae4b328d7110a77c1cb0d28b34cb9a11de56449898dccc4a0cc98db611c9ea488c92b27283a1b8a37fac720de54a702d1ed6f329218a5ab656a9320dc4049969b43d9dd6db4f4bb57bf5ef84723af014c1075000c1e1a63e97f51516c9de7e9cc069b41879d22aeada52e15046a3bd2c0b45621a2db3c6485d429d352312610f449e2593ef462b206d09a481307be 0x8c737da6ac45c67ce72238d9163e538d1ad8beb1a3420f8c5d18bdf29381c203))) (by decide +kernel)
theorem c82 : Covers s82 := fork s82 253092091611 (by decide +kernel) c83 c84
theorem c80 : Covers s80 := fork s80 392413689579 (by decide +kernel) c81 c82
theorem c16 : Covers s16 := fork s16 373354838875 (by decide +kernel) c17 c80
theorem c4 : Covers s4 := fork s4 373321284333 (by decide +kernel) c5 c16
def s86 := a s85 373321283437
def s95 := b s85 373321283437
def s87 := a s86 390262086491
def s92 := b s86 390262086491
def s88 := a s87 373321292635
def s91 := b s87 373321292635
def s89 := a s88 254970550123
def s90 := b s88 254970550123
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c89 : Covers s89 := w s89 (.cut 375200331627
(.cut 373351175899
(.win [2527277926647,0xaa0c85347133c8,3828822886519,0x11943792dd240c898c8f6,2759172101068,4620289651591,0x2a538eb4086c438,0x8572f46a4d59e,5402254326945182,3730545350043,0x2a91983f78dd6810dc297a6648dde72e4d435,4476137450091,956335496440782,652246726290382,980447201899,0x3e850ecf55030132ac5,190212762684] 0x14ca8ea8a1687276765d48418427ef6d90da13e5b9a265642ba535be7f25e3cf28ee4069372b79f193f48bf6b467bc9dcbe911cd1abb0d3852ac6355a289e0cff83db17a4110e006247b6e38a06102a69d389ff582c2f66a4c5648158ff57aaa2e7eb5b437c9fdd855d03253600a714ddc1e27206c0571cea55821b95b06a46bb1647c91a79d4f800b0d97ad006713f0c3dbecd17745867dfd183526f1cc3518431b4f42e14e21344644a04489022c7200c47846322a0df9943119539e1771c272dc80cec107cd24d23b86bef6e6102b6ef105c2000c7c2073410a1407c4 0)
(.cut 390530521819
(.cut 392380659435
(.cut 253092091611
(.win [503444094899614,0x56fe9f930d59e,62188983707,299046553852,0x7d3b4eb7a133c8,567082567932,0x701f8ce0a7e26da72a2034e6fb81232ac5,602570041953,400692431094,0xb59b27a8cc7e,0xe24cbf24cc7e,224160402556,247614739404] 0x189da6cce15ae45788772f8176e5dbbe6068f2ed83cb9a08c0de2edfaa186bf63dddd31826fc5348f4417af5d73ddfd4ffadf9dbe19e358d6463871f6a9d08ba60c33d0416201136e1ca2c841b7ac786eeebca6104cff8e0c828a97b762c44d55e73886243c81e6f8097e3804fa4118ee0924f04c72cd261a638909c8d2a9e6911f5261d941d0a7b8898c221377081b8a819c29584e5b07334848da0b115550844d0458ab04bb1a435f4006704242c2b4a0e6020d30a0b3108c1106c0 0)
(.win [552709660428542,0xc118a7a8cc7e,490793414741118,341280995231998,0x9902c3f148fe,0xe323ca8ec7e,345135619823006,612988130715,0x2d49d14a9e73fbdb4d98012b468ef31272ac5] 0x1f372fdf58eccb00ae2fa1ad99273cfc2f6db60e4aef59e3f3c5a6ced3ca71c79011a48d0bae345b9de5e8781da38b85fcb8c0d77045d59bf724d423446eb7fd4ea4df185301a278edca650f90cd014ee6cc943752c6130ad2f0bcfefd0a4107e8e5921d8b20903d3adb2df112d5c692dab630f2864f11719a760394d649ab0f215997dd0fc827d324ddf68974c7a58821a955617d8ed1ad22a76400ddc92100b04a10063b 0))
(.win [547779971173502,1792213798012,1861707666843,0x63e06c42cd59e,91070770927711176,883296119403,560175327841,0xb2186e45ad25b529031afce3b781232ac5,0x1e3bec64005b44c76,0x7405faa78c8fe,801395999857358,552794791400862] 0x1432afa4fedb4c496719b8247ef69e589dec7f5d5b91e11896d1102c3f3dd7e2110b1cc77920c1cf378e307e242509255b1d741caea3b3df388d5373770149b1d6e27c93395de2aed8abcb770e08ef2e97674a562cfe985939f2f892ba8a8e4bee452c09bb347d5705c963b30b246ce3e7facd8b840cb10aecf0303b0aa8beca33c5c423953b4df663ce5351ef3e068733cc104b72601502e2e2e50bee6b96eb7761cb85811c0d618dbf6a673b04a0f884ef0826178c4a0c0c812073e 0xeb541ef7be2f7ca0f8c407796a0f66ff1422531030c907743ed0ee305dc1a203))
(.win [787711697409438,6086599011259806,0x4e86a0f28d59e,0x662a449315ace,3831977552491,0x2219ab69b70f874a2b512474cd05fc4e21672ac5,1684137602099,0x8ffab09305ace,0x2c8c27e800ae438,237414716364,740151431369678,722858477702270,2135645852547,0x492d298644c7e,9139160427055358,5008879316945150] 0x22972f84159e4260d24e6a0bdf9b344b709f3b746cd7cb41d6dc0a26bdc2deac1025f78339e53b231854ebf91b240533562481d913b926b266bfeb379717d84b23f55055a2c16ff580865ce8a33afd5155fb816bd1e54bd5e54494402a0f7e7a26b73e2f04642b478cebfb4fc4d9dacdb9ec9699772ec63135e5894583f70ea1e2fb8028aa616ef7a97abda57424055228248d0590a6d7a7ecba5a23b086327e4602c14d954258c8db73de850cc5d5e25b7dfa1515bd31420d2d3fc31c5904bace92483401aa6e040d52435f580413c61087f888140843 0)))
(.win [0x191aca15e24d59e,0x3d251ef6b4cc7e,34273847743436,0x25c356924086c438,9195776404540,45283474483809,0x52f76aee53462e9d00dd34190276f0cd435,0x3648e2f66d93ce,0x39b7c043c95ace,5310806439254734,0x391e7b83c85ace,0x46e29eb6d41c715eb7d24b6668beb8122d53e] 0x1fcd065c647f888fc81b6174b37000449f08c4b99b5ceb330439f1bf1f94350d802d41d26b0fade7d9d1cb485d8d95c10c43c900702d96a4fe63ac45fdf3bf5eaffb72480ad4bbc3bbf49d274e4f26332a7a93aa1622cedcca48f6e82d86c9288124ffbe4a5f05ebb480147cddd7a65e8e2e0fa8f05f613aef90b51b469097c9d79d8c4d27dded0fca6cf93fea2f4b736b04548024e0f0489409ad070d3fc3a2c0026f821c284002d6e18721dc4295fa84614f3140b0f30cb1c52b2ae245c3a4c1531c72c3f70880ff5643be0034853028c81608bc 0x155a33dd5660f09690b881ba34b31525cd9a81d35023ebf2628ad8d6699de604272cf275e96ba039a9e717d839f38462f83df1891489184e4d9320bad28e11e661283a4f83e317c1e1fa03a6b921b1862a93e805e2aba0b0e17b5666f801549f6a52f876388043e01a4f14abe86cb5aea2ea7684bece8cd345de2c8444bb0abe0e8ae9381a72882d3ad6dad78c9ca84a8a03faa716359152bbb0bf0017eaa33dc6c834be5ba424210)) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c90 : Covers s90 := w s90 (.cut 254971074269
(.cut 237761379179
(.cut 252823656155
(.cut 237761836909
(.win [0x3c786c40cd51e,2937422440567,2291044750619,72210298220655560,82789602743582,0x8a106c42cd59e,839346607125,2078476932044,3049473780459,610164488639438,2695027537174,0x2b6ddad4086c438,422614244088526,0xeab474d435,985311326983,3272130505413,443787069686,180236397281,428138063991,364397283558] 0x14802001062a96e6b11f6efeee09bacefcda13fb5451fdf34109e3f158c386d7eeb41a5bfcd589b48298d0b9091c07c0f4815ef0cb37290fcb58160dd6df90dad547b237f3b8254b132ba6ae21ac2c1e9d05367a63cafbfa1e3c72d9e5d90c3df0100342ff4d765cb56bd99c8ed25fdb572d0e0508ccb5c2344df7fcb932c7f051a0ed4a4ca424b35e8025c481c1b050cc38c9695085689861611008bb23ade490365a8afec44210840f278ac3528ca1352050fd66180ea20a12073d 0)
(.win [399263451108766,455155946779,307772598981,0x7c2e62369133c8,207171709046,60093788408558,158971276001,211453242428,0x5bdd8be55ace,52710185654990,93839182972] 0x33028d5fed676ac34ae5b579977e5b5c3a7abcd2545f8550a582fefa9e8ecbef5e019ce4b46cbfa7805bc7d66121b7b49fc2d952d9dc584d49088c197ab8c620a12d046cff10aac3c3145ee2d6a55121b6e8a580a150b9f70bbf5cdefd5e1c4daebffa2a7cfa4c1c005bf3b2491b2038b2d7175d74881a2e0c0c0dcf590df09359822080151de370ae10a48479081e820d6118b84199511ce2c8d334f51864f80010019b0055a604ec0cefe0ee00bf2005c1885405df400751880e0649 0))
(.win [0x228ddc23441a00fc8fe,4505829992702,0x832c7c4086c438,334288407612,0x76f38626c2a00fc8fe,0xc9b678b593ce,155512509723,582577614804254,346427544597,298450552198094,264579918571,435039046379,165165476577,666943695557] 0x18253bcca949a7dfb8852afd2cf4c1fae9599e67fdc331e2cfe9626e8afd0524f541f4b3fba7300d887e93ce27919c710093e5fac097ed4826158f9649186a6833d67e05768f6a4956b85851ef2a48ff11a09287a07cbe5461ddba4281686431e8df1ecae9427ac00e230387779549a7a21c9109df3f526b4ffceb9f9c1bc20eceb689b48d61bacd82c86ad72c9393de72d0977a7e373b113c1fc935196d36b2edaab48c142d0a6dba13305f9a4750084cc011c8008100644 0x32c7c7ac0c2b6ccca0e22621ea5a26201a182))
(.win [918090377123102,3337224530657,557134981829,1190292122684,0x1a3f58b4086c438,2164105221068,360631519945,500696982841,792784732476734,0xd64bc7f4cd51e] 0x27a13519963c277f0268ac71adc49cbf8ea7b1759c0e2737b1071bb3367f2f80726d82e0e0fb1fd47ad52229948bed59063f1fc576ab0e98fba1a629f1f910941bf478bc8f1fe5c564a5e28aa20b36cc672a2c6d7057032cff205ace75768efe74c31f6b8ea38a0210ff6f36a460f9dd6532cb59e3523a2d423faa64bd8b45be3feeb99a450b9ae044757091417f30089be650bf871c4c6b3cefc34a44a91f8608082194b11de27eaa7eaca61a267a9118735eee47ba149cb6aa9881106c1 0xeca54739ed7b2ef62a9b0f08c2107c1f283dd1164fcde9526d5546f3a954ca90851387d986445e91af94e30845ce83dc2b7794df154e298523221aa522c6363095586b10ac9f264175931f78c818208))
(.cut 254971074283
(.cut 235912223451
(.win [0x687e78b593ce,402419160012,679216491205,0xd022c9315ace,0x95e1bb041913c8,0x12cd103faa67ec98591d2551f7312391c6,64361649537,543009854740,379209359349150,283884701815,73879111799,299036116577342,789620533954] 0x5e828e2291bb1f8a7b8135b058838712474ba126d1862328856a7ed42bea22228da306f31921f7a75b01efa3220e5c88bae11678d154fbbe52b803134885843ed042180481ec99c0b9a73f8c8a3686ca0096964104786466078b57426e98c8bcfa6201182da60809465831002aa0d9882ebc101e060154a401f8e786b8e4741019055da7b3a0415804c7bc005a724238c7cea792eaa661709d94608a263382056d6111088277921899eaa13d506e831a96a2230886943a0d29a3d290b8dfd64be18a0f0649 0)
(.win [0x8d32c9192aee,441937373893,420065127106,328701389412,286334986540446,500200890550398,338458891540,372418352076,0x2ba3f4a5ec09e0a4e503d05e0e391c6,0x2c2affd800ae438,0xc37c5de388157aa74d586] 0x2a8d650493f61c3f8cee9992965806aa4631b0f727fe9313494741cc4e8bb91a32e6af43094076c9582cb8c9c9bbc28e0d2580bf64d7b5bcba6ddabc9ac423f1c6ed896c80a95a09136433d497222745dc09d6d7bba14b7cd2f1fb005dc1c39ff81c7fc7dc3b80ffddd02f1810eaa10017e0c5eb340acb8fcc8e4705dec76b4fad50e9ce2ecd90927b9d25e8b52692722874bbe3d086491699421e5fdd14e30c16e6dbb533423c16776aa710017fceeb761c2c05dbe366d830a460b80bfbfa827c60ee071c817c000e0c82391173c9480f064f 0))
(.win [437886981068,681345129196270,456288922684,409180886292,381656814977,0x9d35eeafdadad201a600443d8586c36,38039530084,476797312248782,345961871989454] 0x326d1b4fab8e10e6c7338170483d34456b600bc6e8f4c94818d514076ccd99553cfdd7fed51cd967b8ffd219c006efd18ef538c1d28ed6a129e6fbdafc8a0859fd5db7830f6aaebbda0765bf4a77dd9c8e9395810dd520146e4b8b65f25623094b9b25a58ff7c8511d86d9e58730d83f4824d74c89fda27025e95e54266c1d190e3799774968c869eacea4355214c67e60fac34741fa203aecedef3888906b1b698bd8c64f6625fbf17f526ee7e44c114fa437c251c01f4f28bf2ccc69ce2ba5144341728e519c80f064b 0x364c20f842108c5ef83c7946126bdd07c254bb03045f19c8fac1d386c416203))) (by decide +kernel)
theorem c88 : Covers s88 := fork s88 254970550123 (by decide +kernel) c89 c90
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c91 : Covers s91 := w s91 (.cut 254970616667
(.cut 373354838747
(.cut 373321283309
(.cut 252823133019
(.win [185727243713,0x3f91e1b5752bc9,240275477889,0xb8159b568d5c6,0x15d54e9be78250f60e41b811a13cc,0x8d6e7e1029eb209ae2f5705d6c3c,85249823659326,30027638838,414611221193,0x3193344086c438,85249823659070,0xd36dc0692a3e] 0x2a12e2ef2d4aac3817ab1a0f0cf24991e8f001a33d5a725aa0f468b51eecd5be1ac9b116b784d88004563204f834c8268ea29444b5f9c1244fe99c8ade86560f23e283966946d5f2a32680a9a022efcac77b9b819644b4204b1c4db40006bc85489a8a37218d6650ddd830d375a802b8c0f05a9 0)
(.cut 253092018029
(.cut 373052847981
(.win [0x8f87354856c3e,0xee53646c3d,745366668601,0x1de1236b7952bc9,0x1ce48364086c438,2458313610625,0xf42fe093cd,0x17fc806b788d5c6,1509682615243,190315812289,1880782613193,99230092265702457] 0x701772dce1182a96a94b83b02d8cb807e6500a9b2f463ac7ac696cdc4a95bb843c0d3b3767a5efd7f7e77ee786ffc7615b58c0931360601071eb5598918140924b236a616e70207e2c601e1611f221269e44b36ae354c5b84bfcafc7661c31ba56af1d32329197a885935f1b07c49facc6e1b2bb36fb02e2f5b7ebda74e43c03302df09172412d3e1a280dd8bd5972a604c545c9c48136a18354022ef644f08001ce4ce40bc0538aa8700986ef1ae762129fcb190f41560610a12073d 0)
(.win [462769935809,0x283336b788d5c6,172644423041,472632504183870,465438534717,317564454792254,81480987293592521,298015559832638] 0xd77cb3387b91d8eb05fbf95ff7ecfa5bdbeccd3b3e4b10de1a76406d2983f73aff386a0810894d6de79212fff493b51c8b165656937ed3a43a9b3c6aa5085f2349f22fb18a6abb48d56e691d716569ec66efd27922c1833a9b15e5958c9880e4fbbf1ad65083b5851e06336505db8f9604cb8502bee848435cfed08415feaf8e648577af659fb7057fc1df1d28fb8e248704abe550f5d022df4d1b94346e53556700a0f06bb 0))
(.win [0x9793e236852bc9,0x7144ad4086c438,877842453889,88115539004,0xcf3823678d5c6,201338678333] 0x2096407661902148d2133656983ea9c7bcc20212c0f221a84f826783912cfeca7eb85e9e66a3a193fe5ed21a572b61b95a70b810fe77f1e7a53df37709da72bbe99a9861269efb3616ca1a2f5172427028a4f03aeee89450ce9f7de250bead7a39ecb363feece9014261982c9200536ce0d32b4834090b7d04aaeb0197aae416dd223b8621ef18118f01a0da84b1f0c2aa21412400a1006b5 0)))
(.win [0x451823160d5ce,761529685379,397385454977,428682198177182,342886908745022,0x1c4080534652bc9,939028369429566,587360922684,935592396385342,0xfda03913cc] 0x2787c804abef1988a24f8e9c02536ed706391eb4bbd288dec7d868ab06f84eaadea281f255c6494ba13e79beb22753fb93ece243c3718a90545a9ab9658a980b245a44aa149826ca6235985828a42f3288202740537b16eb802c530310fe30ab4460a6a487703a65fad00962414522ca656547081e402ea810040808310234a85c14d4d0ee855dac3560e0e1853540120eeb896513cb717862c4e432eaaa0722c87ad93011fc81b250e9f1c102a9bc14a120945200663200a1207bd 0))
(.win [0xda17124086c438,168810540092,494921110913,989507425228,338726300257,0x41b72cb3552bc9,0x30aa6a4086c439,0x81526d3d93ce,0xb205dd485ace,54760786154446,681172742231358,391365441934750] 0x35d18b182de621c446998c44e48cb149400d5f77ab2dd9ce4147c48068e77545db137cdb8a715bf47bfbd96da3933e230caad3de671030ed034e74e4ea7c5c44c82c5814aa7084628d85dd19aa37bda60dc530776511c6f3e437c8d63e6d40ccae18fbf59f153b79c586a8bb7064e29add9baa35bab178066e9721e34cf734ea508d9d9ac96f363b9059ffc66c277dd19da9a5475a4bc34ec4f2f69a637ae6726a7d0f108cfff30d7200f220a7b04cb8469f88469c5034f0e5a45295f948100645 0x29628c0b8eaca63dc42964610741ef8be128c0e645d3a45ef8217aab1a426309be8e7422f83c6342b19458f4cab29c416205))
(.win [0x41dd8018a00ee538,0x1739aea711018a00ee539,0xabe77832452bc9,0x1e05b8018a00ee438,0x17b0e093c055113c8,0x55716018a00ec539,863868081537,71347022433,0xf6fc810d2afe,0x1e815d12d8b800ad5c6] 0xad035cb757e0c67bd1e9c30b4fef3d3670a7a00b402f4ab169dc7ff66bfc12fa8d83978f009e3c2d0b01a07c0bdb8b18a5672ae64c478c6e087ebe405e4aa1ce9d4c5eb8f3d54743ec86edd34b7e4b4dd778323bde0b97035459023522199b46f74285026fc91c00d4e6210dc99e2f185aa256d862a2375c4a58839ce284e519f09dcf8d1c580115638f1d8215164170b84238be2c529d816fb6899c7807a56105279c31860117f920aee79643842dee103989890d7ee0cc6b8e595e017b5841a9c6a4c120742 0)) (by decide +kernel)
theorem c87 : Covers s87 := fork s87 373321292635 (by decide +kernel) c88 c91
def s93 := a s92 254971066093
def s94 := b s92 254971066093
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c93 : Covers s93 := w s93 (.cut 373086403419
(.cut 252823657179
(.cut 252823648987
(.win [0x53610534652bc9,435263989815,475949229112,226807851721,388210414977,0xcf41468cd53e,66848085382,276693084278,571527992264,0xb0e5f3460e539,558394020807,558445937977,78424297493630] 0x1e52a7d3d64bd17f3e132f1cbaff17e3c9b3e6b1e2a2d840aff15a9f169a3194354856fc9cb6de4a881242c1925e03b767581ea2aaa970b983260aa0fb9620d4ac750d058432b9bbe03ce9c7a3d5be82cc3f7e34286f004273f8290925de06a59dc007e0be6b2bc51380ef5cf1a44b4c74520053ec1592610a8609a7e48b36002fd61c4a3aacc10062f 0)
(.win [0xc61c39468ec3e,5165028724993086,0x3b07254686c3e,6982310586423,9432046331959,0x731392ecd59e,5948668327548222,423441777977,0xd730c64d581,4367373112264,3591426380744,7173623851721,0x262f98dc0870ac9,0x2bf30e534652bc9] 0xa169ce6c9a41caf9158e70e33d93a72f22232eed2af155780fede05a5082cd7b0b03617053907d4d8b58002015b678f6238d017c1cd7a3f2004e80bca827d17cc476517f60582cb4116abc16d61a6ca27100344c8561d618b26df1717b07210400cabc141698fa481c1ac0f06ce212d1d5a5845d9103c1ee8a87c53a2040409683a117d402639a5814f13470782800c68ad84db6628bbaa9013b4b35914816df6741f90841c5841a332ae0e53eac27ddf44069738ba1531270b688ca810ef96011a1a28a1408bc 0x6574644ce1b3da53c68de262225e225e2022182))
(.win [0xc1c22c596c3e,940412527672,0xf2ee61e4d59e,635753514297,1337068672385,0x733f74b3552bc9,971832628168,527548623457,898480376978126,0xdde1e24086c439,0xae99674586c3e] 0x6e33583d3bd1a8a37045c2e72084378ae93369202b40eb2019b7fcead2d09f469d2d8c58238b35bf79d7ccf8d34e04d5959f58e03a61b1e11f14ab7fbecbb2d614343cd84491037aa9856f4e46b02035d2c62a1623f9c035a2832a54384711024948a5366e0083062acd488221c0044d9c1e506cb0db7104e1841f8eacc3e68e40c81936ab075ec08ca030af7e400b2740cc110731 0x1419a6a2acde299e016181))
(.win [678481122323518,981940694445118,0x8b3e294086c438,0xbf6130dcd59e,774479074689,7062679424674761,0x9f79a94086c439,0x83778325133c8,205354542395,0xd2f93240e53e] 0xd2d4c5fc618eb55216ee5fbdd76e638f35adc7046b712724b5e42e769f204d2e86d2ff78da3f1c0a3c2dd5d5772866492baa32d33e4225bb18531b6813a7bc31c5571ff59b833c871079373ecbb22a050cce175fe02b01658fc3115318f56ea39097a3acffc1ba8d862127616c47317ac10383b4184f1e03d5204200b35d7d002c483405018703001423023240462cd2c4de8146d3045afd084b91058a53917420a0c0192830eeb0023c66c89334462d0044e300534510a1106c1 0x5306da0cc51910dc758c839b479eba5a29263cc20f8c1d193dd183c6a168b68a93a94bb951f0742b19458b5de6d33859e9759b09268d91ec3138c7273b34ca3010207)) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c94 : Covers s94 := w s94 (.cut 375468767083
(.cut 254971074285
(.cut 253092091611
(.cut 252823657179
(.cut 375200331627
(.cut 373049186011
(.win [0x408a06b7a133c8,0x36056b8150778d6c8c0b6f9311f2ac5,422674510727,0xcfc93670d59e,352094049333,169669085431,0xb3f6ce754aee,113428482278,0x7d2f4a9d1c10b6e52ca7311ae438] 0x6b449aea49e1162c466c727f1b66ca190990e749f12ee19fa9097234c33e30d444ede333ac3056d9a92b7cf9e462d879caa2ec59970867a1a846c37b6bbdb81f9451a99beb83d3cb1624c2fb391c550c1c3607429983d8c890457f6b25d40c6faeb114d0fd992f039c64348570f2fbaf9200dc66b70e6623f496d7183768310aa1cff4217795dc1cc47340a0f05b4 0)
(.cut 375200331499
(.cut 373321292507
(.win [5257496177349,0x5bc45c81332390cf2388,0x227055bb9c133c8,4448652178312,6155184203894,387269077601,467962661484430,4704251242615,4065104783479,907320014102,5091142718517,832691283990414,0xde4e080f8d59e,899620586616,0xafeb300d8d53e,0x4bcd589c0ec3e,0xeadf35edcc85c890d32876,0xd7a3e338d59e] 0x3be73ae14d107b207c6eb7b9389f0658f787f3f70aaa719063a7c25f50e8f8ece728519aa9bb5e562eab1576c531a01b1c22c3026692905eca20dc4b8f6cd908dab6e1f12086f0bd010ad91b1997a0cb3994896075e67e722c56a254cf30837606cb1f6c0394f941cea153f33ee0f3582ad540da6246ddbbe5b6941311a2471a292607596c87abe15d92328edb24df532e57510295a7f05bba5ddfec20af0c3f9608484e0541cd04221ac18cea82083f00812898b3550957b144c0b6507e59a3235bc35a2fb8f1924c14c1207c0 0x1b83eb15ccd2c2976c1c14201)
(.win [0xf30ed89c0ec3e,8275599873075,9167145872069,4980546631420990,6688070527094,0xb996953f92afe,0x9595d0c34b78e,1166095209857,0xb590de338d59e,6594872251803,0x3863093b9c133c8] 0x2d36ba0e29b502070ed90e6a8037e4d5e9f8c99bf5ecc6c6cb92d7da02006c411cac08e49def7e1a93d9880884c6e71ba7b9c9f990756e42687291dbb795b7ae7f3268fa09c809eacfde693c9b88b6013bf0b9f30928a06db1445206579321a2bef6f36c302f7bf1f863eea09791fbff0a11393758dba450084aedb8a0fe998372c3999b6049da0dfcb7fd11a027042d6c40da521c5403523271c55a880061af1ab75f4f27600f95b5845b0a2b25846888aa504a1207b8 0x161e761960d372bd816181))
(.win [2032034211959,961829743301,827151181942,278473238647,96908546346660808,0x5191c570cd59e,874777754294990,421879895317198,633046873366,0xe8db252a61,701873574965,0x566b9dbb4d59e,215933818267,0x3010b75045993c8,472222236986430,0x7972af4086c438,671438656568] 0x1d18af85ded047de57658a65b30e202f98057477b417b35033646b6197abee4be9bc64c521f0e2c55d5b0a8e5322981895af1e7e72fafa6a69e73c94a18add6a2fea593fdf6051b2fba28990696e4f2d5d80c674a845e75aa678b91651f636aaaeeacc3a63f356782f9e425c1bdee0b1d9fd569e3b3e8d36afc11a7e7c912a5d4513fb5a40131f8dfe84a8e89fa69ffa5974a5030fad6fdc0c65aecf30106602b8d14087bc91a1080fe4e114c612a2a08189005dd23c05910a1206be 0x35355b46d369125990403fcf2e5f031b59cb91c0b2c96ed49cd661c8a5002fdd91841f763dd2831b93c2118460f746518bc287d2525ba7073e9464893dca117bdf083dd194a2fac2117c61083e1183c2d841d08be30945cb6c81e209)))
(.win [6858874316855,3578375006263,2364818664133,0x8e0576dc00a6438,2509448243319,3069567620481,4007957719158,0x14fc7996042993c8,0x9004fd84978e,0x34f61e2369133c8,422487158216094,4798912189493,0xcce42c1fcd59e,0xe33c98be55ace,3029764745825,0x8e53f76886c3e,0xd7a86c42cd59e,0xee037910cd53e] 0x2e7e9cc908a61d43666c9c4c612af4789372c019a8e61721f169ab18ea2032e7ad492558c50a9db6d484477063ca655c124f644c515592f5811f050f8571d5d48fbe9b18111ba4e170073ae83fd713e05fbe067e1c10c00aaa423a72bc06f2aca58eaf35165cf3e0a22f4a188968df539011bc72d1e9eb5bb55fcd8108dc68ecf5d10b08079a6848046abc6d92b4ff114d5bf3655fffaa9197fa9c7f8901255d7feb369345d40011d8a08152b6fc617422bea583551c585446c726ca60570db48e6da0108cac8a0990b0ca1407bf 0x2c9d907c60e9420e7c6300829c62f7322d7ca7085c1af716b64b75e5232a140496c14fbc68d5ce4ca3c290b0751cf4ca8f7525201f5419a7d96f7b1f4c2c094900d96dfba27ac50e0ea4c1f08c610841ce84022208))
(.win [0xc49a412800a6438,1663681513594,82858149379753016,2355226552929,1666491427435,645124926149,0x5246bce9600eb506,2790129718325,91184891656508360,0x192705236459948f6,0x8faed0f28d59e,0x49dd149315ace,922542935430558,5666009314257982] 0x83c046b4d7f6fe6f251760387f22681f5d65f404cade4016c50e4f78a7766de2db5a91696d96d425349e50e04869843fc043eb499d6cd3a25fcb5103b78689314bdc62482cd6cfb0493d2926eaae833e3195e05eeda7b75d7f2e8d63f93b8906f65c204a6034975ce57f45edc4221692e191ac8f4ca6bf2cbfaa4c7a039f1af0ca94fe46b0b9efb420f749a6610f90eebfb38a9df3ec378d58d09ee414d0668fe91228ce4834104c3d3d32d80b84c40cd0558000f440525608427840b03604a1307bd 0x102c1f95d2e71bff9ab8236c842b33dd537574d214c5b19c9ef6ce2b8510c6e5d1cf74a4e845d1048d912c24d69c98986831578d8c783ecc8dd123383ded8beeda3a09544599273ae9839f274675094f3ea521d3a4556731dfb08bdef9b9f18c1f12c5b5f45c66c8ba5373bde4e7c9b19360f8c9ef09dbec9ad326556276d01a20d))
(.win [301629217294590,0xd21a254686c3e,951028273957950,0xcaf82e65948fe,0x68d27f6686c3e,0x40b318b4086c438,0x64219e8b148fe,70963457072,0x5f5d25a24d59e,2618845615157,1722419587681,1237398661829,2624116304491,509546438941390,125542619840,0x22d058f03f993c8] 0x3a3c6044dbfcc09904efc15827168f9ebafb75d43401c3cc8658a6ade45ab29b67d3ccfdf1c10b5f4510c6a19dee0d4d1d04b9fc4d19bbb542a76d7569710da41db40972f25d1e7e71e7aa738cdc6ff5e1c1cfda5f5e004d03c3a84aa5b1c74c18a60234fa91b6ebd5a1805dd34167068c5eb71db683ecfed3edf76ffc8ee0d27295556345ea2a21e6b345dd6dc13d9e3afa34b97b9ebcadbc0b538ce698dc725209a107f1a8439c019da153592b0881a1c98d08719a650f49d29fb60081307bc 0x23e75e70fe5d8c1a101))
(.win [82868234693326,0x158f640400c0870ac9,799248317356736] 0xae8a21976818f00efa15dd5ad7ec9e5cce0929c320eb1106124866ac41ff0819eab9250201ed0fbd4830dab233b724620b05953055614aedc9a12234117e08d6083b803581266c0c0c049e 0))
(.win [0x2af6cde2496c3e,0x98362217c00a6438,0x37879217c00ae438,0x60bacc81155ace,0x3898e8e803c993c8,0xc622881145ace,0xcdbc00c9581,0x130741bcebc086f53e,17979345545825,36542161409409,0x4662ae3cdcd59e,0x1d378e803d113c8,0x4e5f3481052bce,0x2e329362486c3e,0x785311e2486c3e] 0xc3641adf99b4044d6df15218f19a41eb02c72881ab46fa7fc4b369690176f0fb5f34c36a5d20a93c5026b656990bff41b2044c50008a483292b819d1f6fe9788c8e04531a8375b5384c06d5579a3fc59f820c1520f80e7c21cf3b9cf0e78694fb35a3b0f9938f59a5eb1f691c5a2454f69c49a888db19e76485123afe8260a25c974578862b3001837a0afba1a2275f58dce0a486ca32ec5531b1ef2a364afb4a8e1e3f911a0f88f2b0a74b595fd2660e5659033edcfa2eb8407177c2c8b48109106160c4de1ef82536a40a67d26b8c816093c 0x8528598421d5aba0a75c5dcb4d2ad1ef6cacdb3e9713992a49d2a34d6932e0ac6b43568d62efa7b026e3d8c332ac75b07764967428fc5a0c64749b2c7cb2d49d32927c4ee7535d33df17c5749b9b38c41e208)) (by decide +kernel)
theorem c92 : Covers s92 := fork s92 254971066093 (by decide +kernel) c93 c94
theorem c86 : Covers s86 := fork s86 390262086491 (by decide +kernel) c87 c92
def s96 := a s95 375200339803
def s107 := b s95 375200339803
def s97 := a s96 375468767085
def s106 := b s96 375468767085
def s98 := a s97 373321291611
def s105 := b s97 373321291611
def s99 := a s98 252823657179
def s104 := b s98 252823657179
def s100 := a s99 254971074285
def s103 := b s99 254971074285
def s101 := a s100 254971074269
def s102 := b s100 254971074269
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c101 : Covers s101 := w s101 (.cut 375200331627
(.cut 373351176923
(.cut 235610232539
(.win [0xd5ff1b046113c8,473966392199,0x9aa858b0ec3e,501539714331,0x5d3a94444938d1e3a5c15d4824b11b5d33616b2ac5,134821237816,59709633947,149910230299] 0x55dec9a32d89754afa6a678cc0d17901a2098ad4e7815f7b30bd04356baea40e9f549add5b733fd3f0b9b97927530aa9c0086a34caf4ece9a6c513fec2cacd284c509a137cde13cb7551c7d8a9d94bb200232c87a63b6d93402215ad694b543fb8127fc10fee0cd0b161b86078646084e100628 0)
(.cut 237761378011
(.win [0x3425a3b9c133c8,103407211704,65400260727,0x1a6b995d5cba2a6ab3e4c0b9e904f6e21672ac5,420428436533,341044441991,0x630ee3294aee,0x4f21ba9c6e3fbf0037d4690de48f6] 0xe6f006381c6026f6772b7a24def0e9470bb134edbb8e07ffe7459d36ec617adb7b1d914006fde7ea94985864545423133af5a5b24e67698437f1a8773ff1b11b0500435a7a9a5a04c20595e5bf4fd9c24f01a6d3a9ae170a626a96b4944b5e369a8e4379c07d38320a2246dc031c5a0dc10214051cc0e052d 0)
(.cut 252790101725
(.win [0x140c738c3ad133c8,32875300836405,0xed339713387,6070413071643,3022128206869,0x8fa927a426352e1f08c0d0e02c981232ac5,1294314034360,0x26f4a696914aee,8102721972342,6244664428774,2320331753591,24986409547030,0xaaaaf314086c438,0xfea720d438,0xe56e0263cd59e,4426216844011,0xa4062bad8cc7e] 0x6f391b1a6f74a48c015b5efeb9b1c2d3baaea1e184e07ecf923f89cd14d6f4e3d33e3758d522a6a81ac92275c75834703c06fce8437606103a3ac9c95f9c457e88d17841c1fd473432c71d421a7d47ab6ef71a4b712a6a477c742b6bf8f3e8f3e2ac6f4f9cde98c9a2d8c6f7fa22b6494c7bb9346b1a946eb6cebc32179e35e8e271bff49a8f18f92acb160862ef5d0b955aa4a6d7b4d60e18bf93feccfa656234a26e476f94105a6cc95dc6392c464fa462188b22302718e66e45bafba52a588c71b7db91948dd11530a284272e1c026e20deefe443a5e7971eb00b89108a1508c1 0)
(.cut 254937519835
(.win [730887172999,225241257144,0x2b1e770cce027be0d4b5,3095788566414,8940343564174,0x83c2c0bbe133c8,197836182934,60068776055,32606557574,312690149247726,283266102676206] 0x4b6be509bcc38358ada6b311e705c99482c0a86d4e4891d7c81ec7578ff846d1a6c0e480b70ba90a128d3ca27eafa57af7366f01a3ae8ba279128c8496985dafdd88e3cbdd33ca789b9224c80733b2f17e73e7ea807703ae833d76a55c74535ede34e5769823b8db39ec819339776f749cbd2f7bc1620e10d12c511fa8fae089ed0093fa6c1033a607ed050eb04fd109afa238f0e03f5ce86a553d9b2c040df0ca120638 0)
(.win [0x189eae8bbe133c8,4466469057415,0x1ba787f7e6016c3df37e2df726058b53b72e158d4b8,1640597083189,622194641015,2500879264453,766649596693566,0x5e7bca4086c438,0x6c9bc876d4aee,1621948983414,274400348907,2434355991835,692367174718878,0x3d647cb58d51e,574749522056478] 0x1e786f1b5cccee02421fe4134bca66a683f7d2072c4563c5e104e865dc152d270cd67a622494d0fbccad9ab7d8d3efba3bb4759eb804ca25217a9df8f1eeb0179c3cbeadcf2b75f3a47a4e06ee60f95f4bd31f4cea9d6d67fa626a14f2ddc54ce6b98a2d5555755d9ae5eb4533f7179638978524ed099d17fd6d194571ab3dcb89b72edd80b5c72503aed4d15830690bca50d600da46de8a823ca1d4092a991eace36ca6e7d622b67895192be8e67f85b36e1441f9628c2dfbbb5e7a8fb5b190e5189e449c3e6c58bd6a3bf9028a120743 0x3aaa939d0a45b17dd714625b17be128be109ba0094b52ea3eb07cde964c32f72dd27d20f93d6e90164c63e967deaa34a29080dce84a709c9ab8c5b60c42108461183df083c1c207)))))
(.cut 375200332523
(.win [1614722684088,58148928410677,23548841727387,0x38431cfc22b21ec29890d6c478,0x2325f5af38b133c8,0x80028626ff4fa185d1a713388,24132541295339,0x549459c52d5f745ef5ab074143dedcd2ec1672ac5,0x2abb7d58992b4e,56341887227270,0x57eea1ce8cc8fe,0xb9f211d114c8fe,0x2c4b61d140cc7e,26506946766966,6297283283062,59341438227862,0x383665db8cd51e,0xb5f6478951b,0xea9454c958b,6996159615781950] 0xe1a2193979781ed829ad2d0a33bfd1b8fcf32edf99a8ae6d434079caf840ffa1d7ad38c1b942043dd609ae45a678320275cce45dbf962e5d73c17f192ecfed954d41325ad826afa017b13bd9c402dc1d069f5cb8e2578654dfabed132b12379eb1bab124aa99b68673e40ee4366dfa54e47258fe6976a02bc5416983af98918cd923655577500626bc7dbff64606ad1a38e91a937f0de16400e77e80abcb3d4c5e5722a13edcc19bdb7583fd0fb6a8caddb5430ddae55d4457bd3644467191208659bc41b0980833203270ec5d894a1709b9 0)
(.win [0x79710d114c8fe,893547959602302,0x38e3c228cc87e,0x4b5bfdb8cd51e,1391315162395,1798011671605,2057854331627,396399100598158,622402022117,555162626166,2102276167046,437385443212] 0x10b5c0ae5d5e6f63fb7307678d1443aedb0db44f400380635684da846c7c2623fb50426c811f9dce23d30ad5514178a9e8f6527aaeed42c1f71494aa65adcb28b550ced1ca38db6b0f18ddc051b3de38e0e4f990fc1e8cb5e11f1c9bb8b01d30c0b5a527cfea8e058ee456b8b22760932a1b0decfe6b5ac54821309de8592ea257c60a9b47d49adec6c9e7cf5e7bb0e8710dab0db86348f5064a56004d886090d68d0b0a0418086b41e4c4403c7c9b850c7f605df4040c4a10c12073e 0)))
(.win [0x7f8379104d51e,0x43127e2369133c8,0x9557cc1d4d51e,996653716501,1586570237323,0x526cafd8c978e,2520681337909,308239350674846,3676167825526,0x5831fb1e45ace,0x6220c6c7320f2ad560d4b8,0x83c3cfd8c978e] 0x23feab3b3a5fdaf95d888aec753ac59f2081372c01226824b17b5654c7c53d836503a908342932773b7903edff86444847fd993f5330734f78358caf26214b5a0461003ce7111c164d7a58c64be60045c2701b399f3e6175799efe22ddf17f4de90daa906b005d8380a4d0d875ea219026bc5b4aca576e03316b97edfebb7cc2e02a15e4817875ede396ef33f7cb0b355e9fbcd258a15267dea47ddf1d37b08888d720e7ea1a4759cbd6c03b67f5f072dd1a71534d5c79936e7ab9ee4b05983ac59523580078661e091c20a66d29400183d37caa60f3023f18128f7414585e01147e91ca130749 0x14251f57b9907d0cf36423e41ed8c66e84a0b7462efbdf18c61183dd08381e203)) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c102 : Covers s102 := w s102 (.cut 254941182701
(.win [1108758849654,649487226251,979805197445,1229151873730,755703780742,0x1a8e1e2369133c8,252455758533,1681417884725,814126282922702,370980659710206,0xb707ace0c8fe,331673121639550,631828302829454] 0x61bce0a0100879585a90d05f762b68b40c04816e8e253a81d789948333865759b11de4bf3821fecb6bfdfb5030529052e25d89d1c6d6ac4edd67c4f41680300e165e214b33353c621accf4d9c58196fa39976a4e8e23c349008009394ab42c570bdca5c7d77676becad337145cbf5ac20de239355d19ca21b0b27fe7a747f943db98eaac766b0adef72d6f34a410ca7fc3c5bf595ac105fe544546d2c3b3244da4287740925131413082b3ec4db731dd4b2848110ca1106bf 0)
(.cut 373049186011
(.win [0x3ab5beb7a133c8,0x20cb51a72a6453aaa90fdb07010747b61672ac5,266565661575,0x49f327acc086f53e,143160035575,0x84995fba6b633e7285f282ccbfc217f79d12b6aee,56297575700,296101664018] 0x222f7e5f9194e2113e337e8447b9c9b9f7d2788a4b2498f8fa7912eae65decaf8a17580b4934fd44eadb6c6ed45d8609e446f4e07d44bc4e53697f11544313e0327436e6df68c51b5c108407d3ef09aa06c854fb69cf73c999fb9efb14068d9a4f7aca68d835c09fe2d4c6811ed0c02280c5a0c25ea117e2250b72008503c5837041021f0339c08400031a9c1d0a2079c60c0e0539 0)
(.cut 390229056219
(.cut 254941705963
(.cut 253058537181
(.win [0x10033d8c3ad133c8,5215430968661406,2099838003909,0xcdbe854d514,0xac8e696b55ace,0x959b16ca7c2072476e8621b72d73c209090adc00b68e6,432228152167550,2006150113398] 0x45f6f58d1fec990c0cc2de6dc87b306f85d1adb0044df284e153f1955f4a8873ef694aae8f6ed76640f11832d04d449bd3576bbb635bd25dd22227d6535d054783644e75987de55cb41a02c9f19baaa96ee5e402fb5010b4c8e6be6baaa8b93fede6aedf96112108b9e1d7fb832d34565139ef0ffd73da1a97f88b9ff638281d473d4012566e2986850e40b2a9ce2deeed8879a77d9c35e5ebbec0f8d1484022fb43ecac6279d2494b0d40316905e40b9880fcac1102e618809d20571b0bafbac860da3120950e68c1408bc 0)
(.win [0xb95d8c3ad133c8,24899037893,18194122986910,291166038722,168030410123,274842085494,0x4183fb4cda00b4aee,0x72ed3883ab9cba4e85936b1311e58c6,187876824340,636471006261,0xbfa3f578cc7e,0x7ee1111c978e] 0xdbf2aed617295d5a02ad6fab101492e8f4f6364624cc9d445d2635f5d90b7b13853be06c36517266c60eb85af2146cec456ba44ae97b70ac816ca1d72aea5dcb535b2369e1302e26bcb97e02ead04d5d92964166ae3864fd95eb6520e83579986bdd097bb6daea3b5c0c6e8464148306ca0853169c0280950648353e0dd42206b20822b200aa59c4f30952882ac08288235dc428f4200348e955808ba20148e50fc6718bc586634749380057239a7601f301887b08be8106b628554116b60075000c100648 0x1e8da93a5e99010101))
(.win [0x6c03afbb9c133c8,0xbfe7880f8d59e,1766888647362,2561575839862,2491706823733,1268922242322,813569404619902,0xa8ea468805ace] 0x35a8c871141c7a449a29bf9af99da7d79aee44c830aded70af5ccc26405dd78fd01315c27d3c9caccd4dda7f8aa314505f608ecc5d9c721059f0474a9e56fb68a746137e57fd59282653f77dde55d60c1e9bd83b053203d9a9dc0e1422969bade0b4bfe1f541af8f4cb442879e759ce08d38ab2d6ace27fd403574e73875700b7a6bbc9883622a5910ae5ceca5fec334d0458abece7f328c479605b8dafe9f6d716cf53ace6b2812c86a4b1cd9203be210dd269084142f6787097f98df6cc10c3219a4a0c566d831e62c9a3282c60ece37e07012da8a729620a1207c6 0xfb2c34444bbd42cc0856b299a4cef6a681a182))
(.win [0x3df6b0f38b133c8,0xf6b2c12ac2,740038093412,0x79714dbb4d59e,475933131721854,605670905227,486534862100,3224488994934,44479321478,3120444265525,0x59d7d2733041122154b163d3d24e6abbe998d0d438,0x54d62914c5ace,0x473e90754978e] 0x352f78747be0d30753d867bf2ddd26bd9934f8ef13dbf9a26440de18204aec6741150cbe59eeab7fe2fc2d5e9223c0cc1107a817be6326769c70be833e004687c9c0cf0adadcb51012fe324ec5578430d924233106cdff95cd70ed9e85fcdb91ebbe567e13384d03f8d1214907b891026ec4ddddcf7ebb82de35955466e040b60c001e04958a282c74189e772c72ee14ba7aa00ff86064062041d2c1d6660c4dbb118e340626f9d0220208442519c99892822074241c59584037e2b878004792c1b16000c3190d088051b6048a4a40c1307c3 0xe8fe118c5d143db4d449da12b18d293db6fb145a327b9ce9b9d4ab9f38638bdcf7c9cf94df097aac60f7be2f7ca4f84418205)))) (by decide +kernel)
theorem c100 : Covers s100 := fork s100 254971074269 (by decide +kernel) c101 c102
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c103 : Covers s103 := w s103 (.win [114034027076,30174401551054] 0x2a31ce7fedd4ec9633c622e3119748bb74382c53a0b74714c568765b04030049ceca4737195a3e50ab2a97873436f9d8f46a2ea176d6da97ec9dde3c205cca97369bd936350b5c175103471f94021fc29a886b139213070944cc6ada60b04aa 0) (by decide +kernel)
theorem c99 : Covers s99 := fork s99 254971074285 (by decide +kernel) c100 c103
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c104 : Covers s104 := w s104 (.cut 373321292507
(.cut 254971074269
(.cut 253092091613
(.cut 390530520795
(.cut 375200332635
(.win [0x4426151b6ee2916f8d478,0xf5639e8d4b5,0xf2ec6244cfc,17849074627862,21872882829542,0x3efbfa0c4f4e4918ac978b,0x8285b0fe97740b990d3287b,18320011637640,36648995337100,0x443e381e7602190cf2388,0xda340cd2a85,0xfe38a70951b,0x9581919ea64431bf57369e56f03c8bc2d2a35,9355073497723,36465875145877,0x27b2e0ce9d687e,0x53b4a0d125687e,0x3aef1bd64c5ace] 0xe7d1c257cd0e69e1f5f7c8d2a34dbb4009c57a7422e3f782b2ac6ec28f20fdecf516f239d7a3cd3b6ca1ccd618e7772d7b8164ea027f2a7223895195355d0583a9134ae342ff1d938c33b715d5845bf29a79380e85506fe95071fb35a69dadd7856e647b09dbd44c40052a8c8d3674b1dab250de9f0919eb5df7955eec7c8c201c6153a7139f4b4375347af5197f3a823b22c5e53c46d93a5ff93c5412fdd461a98d1d903d18d36fdd07bc256141bb67bcc0029a6a221c0939ce08c300c122892220baa284afe24191a9fc8a9578830ac84cba4d1e28a16093c 0x13157d7b227585dd9e5418a41a281)
(.win [0x1c55de3eee2916f8d478,0x646bceb8cc7e,214121895093,0xacfbe3c627d06d3c9cb12cf89d1d2243dd0d4b8,895259334502526,0x437972be0f4e4918ac978b,1116072391564,68799997241,0x5e8174b482d76a9a53dbbc8884e470a7ddd2a35,602443142197,557473261213086,316366504945790,596441901691] 0x96be9cbad6fcf6869c78bf023548b51d0605071f389ecd491368fc9d29cc3b6b32e7f46f4a05bf11deffacf42ff1435fa7413ffb8b15b70974b32bfbd4af317fff13d007066085d7bb6753c9a7dc5b4f2b73512bbe4c2ed7131d5b81749ac666ab10d622dff3daba5d17248a9cd43d73ff00c87a82024fca57e1d06781b4d23e69a994bc114675b6812a7ad709eed634524ef0c400b03dde2580c768c454209875cdc5853a57bc5605b145c8c9861d5b1a4624292860af7244384a190f29e10c8100644 0x406717c21083e108423101dde97bdf85aacf41a83543db2949f2939ee7c41c203))
(.cut 390229055195
(.win [0x19bceb0cee2916f8d478,113417704632,0x208095ac4e00eb516,58295921275,0x163d858b4e00e951b,527560160136,0x224c5422ee638cdc53335588624a7d1272ac5,0x69c5e91ceb41caaa2e94e8519b524e21672a85,0xc64bd12568fe,0x537e2dd1f5792c39e946f05c67b07c43dd0d4b5,484778731773] 0x47c9c738713267ac52a39145a80629f822620700a9424ae1b69518460e75eeb7adb695a02d5a12410d09df16c65bd35a20a8d52bc7989d25860d25f3d74744ec65bcf0dd5b09095442d3591e03be26bf347a630219cec0940870d6acf58c89156243509828da14336b18590fc93c31ba2b835bc9424c6344e4084d6087f8404c106c76a00cd821e30002aec54530c0dbfe09cb0002cde34c8a00311205b2ed83c702cc10063c 0)
(.win [0x32f9e95f4ee2916f8d478,0x267936ceb0cc3e,6036528587623678,0xcd585ed2ac5,0xc5bc92d2ae5,0xa64cc88d415,913077490837,23135777248309,0xda45f4f38b133c8,0x494afa35ccf4e4918ac978b,0x166452f25655b90ce958b,6662898898104,1191154363003,0x609cc0d64c5ace,7984891150019470,0x4ebc5fdb8cd51e,0x64d9d0d125687e,882322497940366,0x5e39e0ce9d687e,7611901119876350,9658319762115838,0x4a25d9f460b71e,0x7771f0460b71e] 0x2ee55b1d468e2382f77922cd5587bf6e7bf56da142b7e96d56fda45b5063709ea73c26d4982b8fc5ad6fb36fb01ef1d67c0561858e62a9fbd1c1267b5ce01f77ae4e93d68a1fba3264598c279bf6d534b584c7c7075e21c00ff50d194241d5b2c7787e271eb4b7ba17d158d8ad94f33fb049d1e9b69e089a6b127323bb6c3a2e60a1c6dd43967d7763802f4813517c748578ac933e08c5d8955c490aab78b1b27fc3465cd63058e86b26da589086dbcf155bdad29ef4430ed80e180430a150836 0x20c35ceca32e69bf1a73020d7f436212cc72c556c000beb03657284e916351793b31a5cfc64027d54978d26b835afa52509c4ed8aaf274cb9666414d0d99bb563d2145a535bc48bbd111e1eef6ac26d7c6bca3d38445d759615dd81e32f1841567cda974ce6d6b066b1eebce2eac96e5461935705712bfc2d775baf08c0d485e087ccbc8215f2d707792b76b81e20e)))
(.win [0x83e2daa7148fe,0x4cef229d1202d3b8d478,143404356792,0x1afd062369133c8,0x295a590f313cc2d55c978b,0x63d9dc8f906e89e5b9de0aa7096f28eef6c16b2ac5,0xbff2b3a6777ffabceb42b2f16e11f97ce,0x2a418e211d31bc3c763333d50e3ab81272a85,0x54aa7733d5790ce958b,0x2d533543909690ce951b,0xffd7bd2a7b,624693090535678,721175238462718,835412694223102,172984161365,220040582293,925769978901] 0x4bf6bf6f07583337510600e9953dba5432c43fe9f8a7f8525d81b49a3d8f7c7d38e1394a8e89890908192718ee6548873cf7f4b6564877e4e3e352fb5b995b6a6df97ee4dbd08070d699d78353eb57418e7ad284a3d25358d7ab59d42b61885869edd5a392fef2b69b7ceda01ace2d51563aea366652d79f140bfc6935665d0d64851b8314b0f10a21e462a62787bd87124d8bb16af22d88ab634b451484f4519ca4416bea11588f1c1f122a1594ecb04f82364ef39389191856ec8e0c580156e9795ec984a120742 0))
(.win [0xf659186d687e,0xccc157812aee,137732631140,0x2c82e99533f46390d3287b,0x3f1dbce9dfbb218d478,0x210fa6a4457df0201a8aeea37350b96f67812ed485,0x2ecb1c6be9b90cf2388,7876988283307064,0xacc77e452b8e,0x9e7e1888cc7e] 0x3813fc9675e17995f950af3c169c365c4271f7ac98bd0545ec00e7b205952999e09a9c5c48ed775c728f4abce2b5db0ea59b885bd6b3bf4cceff41fca1c359b3a37765756cb1dd8abc63bfa82b93ff62941e5896f01fce2b681582d29aefe61749dab878bf623cd1122792946722b02ce86301cd219f44487f81092c0528d000928078f8a62c08053a41ab212442f3d5ac4bb9f4b10f400db412b184239c2013400dcc01f7c20ae0291343025c6a14c0f0640 0x866fbad732d59f313acd390211476f67ab400c202))
(.win [0x443402b20d47e,966001218611,2280889308341,0x363f50b4086c438,0x7f55437aec277a7006536f1019c0f8ff46216ad485,0x242fc8aff25390ce958b,0x700c98d7c5ace,0xfdf5067d5ace,912910437935230,125960770725,0xac1b988b5687e,0x516457f6cd59e] 0xa8272b2e278d0a44d90fe6c17becef168d32dc589f98d4426d9c6c85481475ef070d9f0d5aa1d3973b62c7d2096a5415a7789192c157f328941c7aa98d5f6013cc7c0290b06bd0f92b9f544523610ec12953b5827a6a1d23b7aae64c8863a6c30bea11c307f6401661a50de0ad8a8d1c479422c41323455c37ce0abf3381bb448c508589ba8172da64994c87dbd4877a4fae492150c2249edc6307487033233094ca0440fa2028bc4906ad08cbb4e0e23611520209156163ad21004a0c04c6302f8a93469818eb1c21983087b6407864183a9240acb0120d3d404a1407c6 0x260ca0fac1737c9cb7545e5eca5aa1274e5484dedb9b38c60d6c9ef84af7c28c8319085db08d0563a11945ce9458e5d0143df7c5eaf699ef61c16206)) (by decide +kernel)
theorem c98 : Covers s98 := fork s98 252823657179 (by decide +kernel) c99 c104
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c105 : Covers s105 := w s105 (.cut 373321292507
(.win [2941877539956,0x3465d4241002db0101a70cbf4d475,9735512513369486,0x1cc9d4b7f4856edcd478,0xc1421d8958b,0x143c39beb6fff501cbeb5f311b2a85,0x34f187cb36133c8,0xe809caa4086c438,0x10ebf4ae000ae438,0x6704efb485ace,0x78baf7460cc3e,0x9fad1de24d59e,8838097865824974] 0xa2a63aeb863e9582915d6d8d4de79442ce9d5c534bedb6a89e9fc7c00b30d1342320ab9bc489bcb96cbf1a19560724633a88acbed0e7bcb2ed2d5758268cf3e2eb22c1238c00bc5e70a7c73b0b0b4dd3294a43a4593e7712992fd0fe3304fe99d5b33fa55d77cb0ecc99097c645dd9754cb64d774bfb05bf97e6ebbe75ec9dcdcb03153c682b7192bbdeca157c08f9260066501016752260e705030854c0283810c04e0ee082a5c336f73300315278510e834089409824317778c150837 0x2f1267661af1745e94341ebb937d3af19846cbd808c2de99dcd5bb53fcc630a4a2e841cf7ce508c4514d15265e27c0bbf9b81513a36b32739998f6c0bc1cdef8d5ef6ce8f7342ccc1898594dd3e31bd489fce0d8b9d47d589850618bd336cf0672ff26380a3bd7274aa97375173c459c1b17468b7baf173c0c9baa8725cf67f265475d2c1cf8460e8c2508c41e141ed8cdb27560f7c0420ca0f7462c64af493847265eba3e0f7c6c68d007dc13a9d7413b330a2c03fc176952c6536d09303f2b592736ec9a68e8c25313dd17be6e8b64f8401e215)
(.win [0x1c156ba4086c438,0xed777cb36133c8,861133116811,0x640bb83c85ace,0x7ef0c634cd47e,372845542954398,0xb9fce1e4d59e,66518111013950,0x6050d2510d58e] 0x2a794c01e733e5746798325577e93c6b6e7356516a338c31971321130c14e25a37c530c7d8445b3a309c172e9cfefb2a99b04525916915dcb92b6e9e0f1c9cd87d904a5c6713a45fc89b058e0acf87610acb81526c24ad7d25bc843ea739f12a372ac72b16ce0284d0727902897b06fedc064ac7713b5cc1636b526f48c80eff6fa93048275342cafd83212a6ee863b4015c6ff742867a70c838008e01808de4028d38278f807a36e364718191e0154e430cf90838228b3e388057d000f204a25403c455048df820b5c43a92400a130746 0x4c210a769e8c46ad9468920e9423283db2941abf4e741f28b61094a1006f9caae64da98c62aab5fb9d2746ab6be9393804610842117be118c203ccb655d2b3aa66c9ae785841ae84210945f288af3d4c3ea2ab333673818209)) (by decide +kernel)
theorem c97 : Covers s97 := fork s97 373321291611 (by decide +kernel) c98 c105
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c106 : Covers s106 := w s106 (.win [0x5f85746e54eb15b74254ba1e94c9122d58e,0x49dcdd8ddf6ebc304254ba1e94c9122d58e] 0x5e4e4471e444f1bc8100ef523284702482a14a84c0f88ab0761248a8f262be41b0e0546f5a2d3e4788a2e671436ee1d987611e61b3a081edacc01f21857c26874c224c2267f2d63863eda55541a43af10a495393c103302b04c520538514b0452056710d52097ed1340ca0b0430 0) (by decide +kernel)
theorem c96 : Covers s96 := fork s96 375468767085 (by decide +kernel) c97 c106
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c107 : Covers s107 := w s107 (.cut 238030272237
(.win [0x51b0b24400a958b,862979745934398,0xcf1c904086c438,0x29aa407b14133c8,0x594f9fb83b52a7b,0xd95157e605ace,446473634405070,0xd706050346c3e,8557942371046798,0x808dbb18d59e] 0x13a8de8ebd2a1970ffc8788db3b0582309ce892f8ddb322c68d9324e983982d4056fce4640897cc9ef3e31f4f9db94b0eaf439f940f8c4f4a03ef4ae9117cf09bba8323c37581738b5fb525c404dcea6992c09911827b5610fd4c820253f0549a5dc7562991143d275c786fcb0710afea9ba5be877a10f165dd50b9d3c5d40c1735445d4057fe5f4c0245aeab4ad1c8205946e84b4e1647cfaf022cab94ff6e985f93036c918904f01e973126600bdd82139e6a8140839 0xeb88cd7083e52ab20f784b4154ad932735f0b403a61264a68dee01815fe590842107c6307c1f03108369092e525c26f8c9c422e7bdd4a497183418206)
(.win [4968091059017102,177198142412,0x46a232da193ce,1535783758908,0x67c4bb18d59e,0xe2bffd4d59e,0x4fce57e605ace] 0xc262fb8aeb21debe1af20faa8ca5ee506f9d53d8277378db46d4a8673f961f0efcbf86854388e4d6c3b01f46d08f048f78f33bd229026451d038cf1422311e5f6d3467d0d3eec9543fe78cc9759d04db49bc7a1f7f980c731c34768b07846a6a48b14a7f057664225dd8361a045f524fe0eff01dd2d5c7e652de2f67200daf1866a846262179464d751a9ff9b3a6224c4686c7791a9cd7dacb108cd470f9c866e3355bfdffd280a9318de71ff349d0181c8108d60400811073f 0x1d411c71ff0c4c18101)) (by decide +kernel)
theorem c95 : Covers s95 := fork s95 375200339803 (by decide +kernel) c96 c107
theorem c85 : Covers s85 := fork s85 373321283437 (by decide +kernel) c86 c95
theorem c3 : Covers s3 := fork s3 373350652763 (by decide +kernel) c4 c85
def s109 := a s108 373354838875
def s134 := b s108 373354838875
def s110 := a s109 252823583581
def s111 := b s109 252823583581
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c110 : Covers s110 := w s110 (.cut 375233887067
(.cut 254971066093
(.cut 254970616667
(.cut 254974802779
(.cut 373321283309
(.cut 252823648987
(.cut 390233175789
(.win [49400555889982,96648865085,0x36dd6236852bc9,20813252449598,285091087673,131952825292,41278528205,8662511863256518] 0xaacd5739e505922b2235ae8b1ab874b74bf1acdbdbda06ceef13bfedfb0bd078199f229bcc7fc026cd138ab370a203173444eadb481810ba31ff0750b2b424405fab172626f206731d259c417902971bed1025983a1ef9709f6bf7093b2d8477c88869c6e5485d04058dc786bf0109a0364963186c11b8aa0d801ad4648c0f05af 0)
(.win [0x79873f695e53e,0x33f356236852bc9,289344111929,0xf4f4e45acd,2413182899649,0xb7ee823678d5c6,897634346300] 0x405031388b519435993ba3b9c12f626d669d0f5cc089543c6ea111a4a6cffb165b273cb319bae5fb26b223c80f68a89379169201b197b53881902def634e580d70b36f778ea4baf3fc509700346e49beb580ba7d79eed3d83cdf3ee7897c214aa0a463b1eed9d721fd8400fd34a1c9cbcd41d27cc9faafe286c4deba3290c6d3a6a69360d06844d574f01dc1c3680035a0302dd28218371544c280bac63c7c5f82de7aa092aebacf7303c57b647d0068683301008a12073c 0))
(.win [1745716815165,1351614539068,8873529623865,1427901536973,905559462342,0x4ab051b568d5c6,0x2122601c6d6e95aca2a612db518b852bc1,3679245589196,0xfea5512a61,90178273465758,0x546dc40692b3e,710743152745166,346242640827342,0x6ba266f1cd3ce] 0x8b5bc34d59017047982dd78e39acbe335a559f3057253b42da15d600a52853e60a00fa230802a3a8c81ac01879e6fe7b2f42d375b8cb25214b7b1cbbc904e2afb3956507a4624ffaf1c8cd083b8a72be2f6ac2e4cbb5f85653c779af44246498c2ea6edfee5f5c34f587198f23d7bf6ddd92ae2657f595418176392e6f713f5cb4c2fe8e427628dec74c43ea99ec23cfc8884b26e603caef7e690c9e2b778007ebac2d19219524b34ee5533038ea509c15e4c84e3d213eddf407a444a364801a52555900b6a001244f24a1307c2 0xd8a3597495d1ba06e5eb72798ea1a31981ebe77194993ff9771e635d079b4d2d384ce87dd8789a863a686a7607572b34697123527f2c44d83ad565742bd3905cb012207))
(.win [524848936309710,1258475791677,2759145866553,0x82122534652bc9,941125032652,0xdd3e06715ace,438990119687582,361680024689358] 0xb60531691392dd5a7a11b2369f827be5f30873ed6725dd9a8135a04701719533c5c68f8033d791b0ad187971504c2497c0a3c4ed266ab7ddf2c1fd00af6247bbc88f7f85058e8608566c7d4a094adbb2ce6841dac1824265826a8825e510afa682057ed708fe3208b2303d6a18bc002088b86179c489b620876b209440c08acb588f74010b118a3796c8e544201c3450829921ce504241c01b6229c13ebe34c1207b5 0x295e6687ec851b24a9a6574a862ae25f275772f9248106485f7e45a09129a6c94506979b28a1be25a07986c10284))
(.win [265765037373,0xcc3cbb65a53e,630719300921,0x9ff9ac4d2d3e,0x1cd353847e7224327cbc682e6978152bc1,468356487885,0x5e362520d59e,0x1b23c5cbd00012d581,0x165065f6df8e00f33ce] 0x11d8b4d8456641b8e9af451e00d021a8a4d34d64587760b0978b025265faf665bf60c1f0f84ce9e8c8de361577dd906c58c03848ebea300be1c8482a39f34b7d7d2c1cecea0cb9c368033d9e516e397a61eb4123a6de816dfbe39194497ad31f9d0a30a508a298d2be146e184b1c020ad9312c7914bae09ce0236190d7d834e448736c4510f4268c67545a1cd8628ec21c2212a0b80cc8108d28849400631c4400814259417da098e020a1006bd 0))
(.win [339067037672766,438615713085,610957794846014,90027428810140617,2693776065849,0xd5782d40872837,0x9fd0f83240d3c7] 0x3585b8f7bdce5f6e1d676fdec45a80e46bea3da6b20b14bf8a20889fbccc7c21f8c8baae2c8484d2712532b8082bbf0f1c080d233d5d6e8b2f062d0ea2bad0d00b7796bf06849a72645ddcca186c8a69d3ca424f78d4ef09ce6cf7669495e7662bb75f338797f0c28f8ecd3e0e58088a5a4845a506065e101d302853aaa43d6a0802b840aa263d344b059d6a83cf2050e6421ceab801a8e006a3f443b290a8f105a3fe3d846de0aee503f5f872fdc105b63c76ba5028984476821e5f9474ec1853d60b14a04342d8681551c28c120746 0))
(.cut 254941189997
(.cut 254970608475
(.win [4399638797005,4609937286461,3157263459644,0x31a570db34d2d36,959371619644,8186376306109390,7967477298681246,0x3a45292c086d0c6,4222068740812,0x6e655fd30d3ce,6482636300408222,0xf87f0c3bd5ace] 0x83e1fab0123deb6724cdeee9651a80f64b21ef44a6980977a836598e3502bf8abe56cfb0ef8cb3be8a62de045d51d96b8d12ccdf9567823b2e3614913e468a582fba48206fb34513af355d8668e8002ecca0496005853b34308d722e18b2f03738908503800ce259a1975a1ce32a523e0820ffe0020459751760106c22e72c970c7867b8c8b6833841210a7002769404dd0a30b8c0e4e2fe225a2193c5ea6123ac8c0c01ada36afa2d20b023a4092142e796229511c478bc0b5234b4c4e1443a8e14a14083c 0x7b541ec7d1719560d7402783b1372e0c661cf349c243e6e83e108c23093834199ee8c5d7b616b53898d456b951d2a2d73a3fd7d4a0e7c5ef8c2308bc0bb19e8cda34aad72ba41e207)
(.win [4608678470973,3431609686733,0xd26461e4d59e,5802332745160094,0xd80c043b92bce,0x88b70c3bd5ace,0xfec95e24d59e,0x6d70a2c4d2d3e,0xd5a9d51da53e] 0x2d9767f1405d5ec26e9db7617369c189171192637a072de40edf45d0b948e8ff0c98fb089cfff7c1bc5db6508f6e2513c1038c586c4fd24035a16e3234ab80ea2e0787e195df68e3a06712076c3a216c8a5a672cf2d73cacb9a99d278a4da5ad12e0185fe9cb267b10aa61c2b1c0146e1c8b0dbe0037dc870e78005818035c018251983358a40669d113a58a4c6c070f003c082cbc4b334a64d9dd981ee5275dc606064a01069e8163be10239a832d772fc79990b248a0871b9832179a0430e0876c7a1143630313e2882095090f5bc6da1d861cdee14c120746 0xa1df2c7b5e86cbf1ba48c3055d95a32a196aab1cec1b374a4e926359342915c1e514423a8a60e15f465a34de79caf36ac1bf3592bc4c390a4da11b0bdd18468e89a14b3e0bb093e2e845d07ba72345ca29a4d919ca6f92837f942595a06acef1ca2eed96b6ce669b73873170718c9ad9bdb0846125e6bd738464f8a5f38c81a20d))
(.win [0x4464f57c17c00b1bce,4635118572743630,6390157695693,6189711140157,0x92f7ab0617c00b1bce,380111263475006,6671841672091038,8910014899366862,0x3ed99f01cd59e] 0x3a17ba5c7938d7670052c5fed844866e68125240c830a3efde0ae43d97aedd18af4811089668b3cee972f2d7f4b5e471d7891350e560fc01f2e518bc0416c862032df119566828c6edbe8ce150ca039760ef55c6869998445010efae6eca1e004d68102a08f4b7a04f09043e44a6053aa83008224500848c2d942cd254303e2e55857ba4582a2c818df46c3950601207f70578b60808a3c0ef21c416ff53058328089076d0999e0604b1b435152101256e7012fc211752a314688aa037b6a44e4980168d005f2d08db7a201cd6a9c579c6143c74e247578a24c2d900cc1407c3 0x3bd592aaa9e082745a75c9193266949e651e9af8d661e2e96ee6265dca579d2762a41f28b1c5da8dd6a8c1badbdc099c7216705d9867c9b7cdce07158a581f94f6e7c9d0277f56207aa7de8685a65818287)))
(.cut 254970608475
(.cut 373321283309
(.win [1243041809722,959171298618,344294251212,9764952778,86386052457377078,0x2b59d6803d0c539,0x4f01423c00b2ac9,1593474864577,0x83a1a9c086d0c6,59216517836,382949675724,80958510278,332537323115470] 0x70f3294f4939661a70efb54912a1bbe201c4e985c396a638ca3311cd34f41928e1e42e4c8ab7583502a72d445e3c3a2f8cec93fe75e5504e1cdb8be8ba612841ca43022728313fc74a5c202a6eb8e468e0c1ee4c0663c2c9fc820e7011aea30bbc8027a850f1b104b4f63da858e095741d60b840cd6186f90a00c8292cb2808a063497b804c3ec91a4121f205099b80081ae1bf10c4ea030c120734 0x917d0967bddbdd5dd8228810281)
(.win [368756379407822,201780659514,98337468194014521,526638996038974,6414180404351174,348862091154126,233162691276,30224767692,0x65163cdcd59e,282673207367070] 0x4a02def4b3580ef55d4e3b5bd8e5106296c2f51ee023fe246487b65e61172f178899377abe0344f6c4f6e136b981ebc5762704f2567e1e57b7977517e9a07f98b2c581f33924cb3e7e217a48d59161b710d4eb9cc0becc4cb60b1031766cd2806d80aa6c21fe9e93a793286c796d5440d41c89cd2c3a704b5e1c4b77f4861357035526dea9c8896737c656593303e1c6508d33e2e60547502af498c80f05ba 0))
(.win [439013956298,501256352748958,0x837d94fc4086d7ce,0x2639b98400b2ac9,452805979854238,0x9fc1b9138a53e,0x7ecd39b80a53e,795181284119966,507794674756926,0xd4559c83acd2c1] 0x65915d41c6a71dc2ddb97de4181b9a470b4ac25a8711e252a0f6d324da459f38174467dd9988143d6b4f0781e7c257181389393c85ff5cf1add34a694ae31b79525fc29d68611334041dd3555cfe87174edfbf47b6dcbc0ddfea20f644ec8f68c1081247944b2868158022dfdc582b93805ed925e8b2ce2300607f00e302828d9c089cec149a52a123305bc3e60d7950040c084afeb000d8c51969c05889926308192578c260009abb1c233101ab1e04436b8518b78190dce0520c4120e8ce17f5000c54f0141045a70217cfc0cc110746 0xb40c9ef7c64f8be317b81e74cacef6b5e78bf53d5bc22f7c21083e108c0136744e9494e866c34c458d571a3eae7b633840bd70a41af8b1ec93eb009ac2507c20e83a3094073b09bdada39b58c99104c31f094a149266bb281a209))) (by decide +kernel)
def s112 := a s111 373321291501
def s133 := b s111 373321291501
def s113 := a s112 238030272365
def s130 := b s112 238030272365
def s114 := a s113 373321292507
def s115 := b s113 373321292507
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c114 : Covers s114 := w s114 (.cut 373321283437
(.cut 237794941787
(.cut 390262086491
(.cut 254971074269
(.win [2608603409121,0x5f1f0a7d2a7e,2605770943073,0xe2bab32f967800f2b1e,1787744770757,0x3938915fd013df90d2c478,425439030323,0x143086f0c8812d2d5793388,1209305240451,0x993ee757c27800f2b1e,0x74048c1f5a53e,817146216424766,821134415233,4803365826516254,0x4f439ad08cc7e] 0x4ed4b80d7a05b533e922ea550b2679f7b0d27f03897c2018b01f0afcd395367ad3ee6a128bbb4add4ccdedc689bb867e8cc8d5b951a156fe7abe26c7232641e39b758bcde1983436c001c6811b678316470c053d581e52600fd0006690008f1b2605d298ddf801793df50d29ff25fe00842bd128c7ca831cd001679c4d6a10108eec034411083a7618703401bcf826a320400ba0828a72285a162930510425f988dd610304b90f30cd4bb61325e5414a000b4900244028719e301c30f0a744090de620e1292c04c1307bf 0xe57dc17d568962128c00be44196ab69ba056484878f93df083e1084a10082aea362ac5d6ab93d61ce5589b4dad9d1918356018bdd28bdf18be10783d8dbadf14d632d56c71416b07add15ba31aca2556d1eaa41d16de4a6483aa8be8d74e0d7ddef9000afb9d2b8a5958ea100055f54ad915b691bc21091422f7be0f846118401c20d)
(.win [2488047866755,75999622277758,8426661685860,4380699732577,4051851045939,4244575115973,7275807561089,541851702548,0x4f46dad08cc7e,4529888081323326,333001657783246,0x2a95fe94c8812d2d5793388,0x6c6a522112b8e,0xa6ea388912b8e] 0x2ad34a3dac0c4142df200f4fd3773337db40f84bd67b829c01f91ead707b684520dc622dead3b90ce7150d2a68a40209f08b4fa0d7ec9132ea7c35f06ee1c15e1dfa1617b49f7c51dc13831d18a57dfeb9732c913be75adf214de023d3b9c27175288a8fd2350346a80d3ccd55f1d3c8080a1ca312257041cf54da4f8c30d44def27632acb81fd5b242681dd39299c296ec487fa6b1fb7441a266de35e47ab0a83499327bce979655ee7966cca1ff5302939c6a624016aa02de02242a088ac0b38a14083c 0xa5264e4d6c63284a2b9017fd689429eb8469abb82b7a0d8ca72835f07422039b689e3472533747e900dcc199952717885f3b82af552db3175ac4cf95029156da45d5ac5ce5b2a07f4dafd2faa96eec1c90606859c7b9a36c5a27582b62615abdf49c5c96bc0a81f13e2ab8c6499d8c0426c841df6d135c216b0539951d062673ac1ec9014c3e30842308420f7c474edd074a3084a0d7c610524f83e30842307c2100b1e7ca4e9324ec4ccc9299242307c1f17ce2d7c020212))
(.win [0x901645ed2b8e,0xa089ba1709b90cf2388,0xeaa6312a61,0x932058bc00a6438,901602190389,738094973035838,937111377281,0x38009d680df2c7b3d13388,0x48f26ebe8d59e,0x45aafd78d2b8e,0x4e241406d2a7e,0x66a4618646c3e] 0x55b397050df6a4e79cc8b6ab86328c08fd49fa845bff0e5657f9688ab3b667c9cbdeba2f14c246be853689806f95fc5596c286f5e4d588bb227a4c369eb9345e37f7f0e87fef33c9f4e302bcda7513f891eb1b5dc9c7947109816f8307273c9c81c15b60f6c29a7b2cab13666707c11a0d192d3dda9fe8c477e7d13b5ed3927b33c826edba43058dccbae37ff8cd2c8acafebbe204f9c7afdeed2c5072ad66064358fdfd9b25e321f5d1051ac7e03134c3bcdad47fcdc61b921114b0bc32a9ef9f0a0363203d288e5139789982f7d64886a8288f042e7e94499f04812074a 0x122ddd45ae0e83e3494848b06422f5d2b0649eef32c1f0841f18c1f08400b6cbae32a98cddbbea34ec2108420f7c2308c01a205))
(.win [606834000472974,0xc8ef765d2a7e,0x4fde43b88e55c0136c3e,0xd8557475a53e] 0x10b65d1a56b599f418ba5c8d4d0f5b0e2cb70ff84b680b5c25bfba5c699ce66d2e07b7540744e8d7e40efeb219b4da073f1b51e5e4e2314bc4c50454970b7f9eb958642535711056f186258d933991703340e1ca29456acbb8b92c3495d08115dc923042c5f43011182204c47431bd441718244104fe030ad70a5ee08c7693a8bc22e41979a04dfc8009803b10841e0174820d08621905a4fa05d843a51c24c0d05bf 0))
(.win [0x372674e861d790cf2388,0xd4991343d068c0172a85,0xc560d2500d58e,1869341840517,0xf4d23c683d52a7b,0x2257771506c18870d475,0x22ba5d83cc20013853a,0x116dc33eaa406fc5aca,0x217188a55bf8701338c,0x4c7168a7609fd990d2c478,0x176ca9c4f3c0124c7a,0xb8f13889b386ed938a,0x47ce280b4ef3c8759387,156170267189,0x222abd2e02006fc5acc,2664989534837,0x45e44d38b2c98870d435,0x5fee95e24d59e,0xadcf76b4cc7e,0xee116cc52b9e] 0x94006b78ed49f13cf7c822e95417af9954fd01b9fb3f700409025efd3458bd29c7be0c4b25aa4e416b0f7ddf6825fed066ddf6ff6506c35c9f883cb3fdbf2ea19bb839028de4bdc4f25bc3ff1b467228b7705364002e0821c3247616c980044b2a241f241805de0134cab83114e242b7b83c842a40c3627e0ced1c08133e188fb209ab3a38014870211f62424c6494d2b403a4a5bd7feca8b4a290975601ebc0a002b8a8bc6a0244ae60020868145b0600d5fe218af80013800041cef80416103c3e414a1b228c14083d 0x16455d29b2676195bfe41f7aa79f98e7561d6d701872725ad2ce3b6fee2b385ae945b3845ce8c621f5326fb5dd49352e6c83887ddcc73a74742ef6836adab5ad939b39562b09514f5568ca52c6ab5a07cda115ada52d7f7c441c209)) (by decide +kernel)
def s116 := a s115 373321292509
def s127 := b s115 373321292509
def s117 := a s116 390262086491
def s126 := b s116 390262086491
def s118 := a s117 375233887067
def s125 := b s117 375233887067
def s119 := a s118 373321283437
def s124 := b s118 373321283437
def s120 := a s119 373350652763
def s123 := b s119 373350652763
def s121 := a s120 254971074285
def s122 := b s120 254971074285
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c121 : Covers s121 := w s121 (.cut 235911691101
(.cut 238029757165
(.cut 235643263851
(.win [0xbd226585acd,9784816870717,809543745250622,0x3baad68ae5a53e,0xae243d0cc33,2149917496195,0xb6bd6c52b81,0x2c28696a24d59e,2920127190401,2793748900449,0xdd5cc0b4d93ce,6228785279898574,0xdcb1f0794cc7e,724073526147] 0x13073bef23b5742705f278aabae6c37a4d3289e52d17c5ec61148b190ad67251ae922fd9ca7e938c9199a25274dde0eacabad4cac1a2fe9f9887a5d851d03def02f3498aec3c715e76c80758372db7398176adecae18c964200b6d7b391ffcd9e27db8307b4b8d7b50738377e282a37915efb204cd6f4ad7b8684a67206779598a27d3d8e7537358ade8dff264116f0eac2f50d71ab501008dfb671a2131b69bce1309aa3c18af3254cd9ed79c77deecee4841d4a5d140e56c26c7db681d9a1092954d4deef22e9d61e2b022036a6b24010e0862a11852db10a1408c2 0x1f069a6b1e49ab137d3074a51d1a1ef2a5646648ffb49d274a6c9c2125b45ffc2468516ea5eed7a8033a3431bf278548f5fc5d286926a1d88ae12b62f04ba2e841d19ce2f738973ca2e849ae94df15b83bb1db49ca777a4cd8d8415adf28c6547b16f84f8c642307ba4f7be309481e20b)
(.win [0xfcd1640a53d,0x24c313175da53e,7192311614514494,24919451446145,0xe2509dcc539,0xd2ed430cc33,0x300dfc0b4d93ce,5206756587809598,0xbe007f05acd,4066344463411,1112807363969,9326332815969,0x273445ea24d59e,5480146588769] 0x2474791ea05789f97d69daee74f5522c7fd5868d5350f22eeff96027f34d973b4d91428db4965d3a8f6da931ec2f881bce366676c6485b66a8f6fbe9723e6646b2c2121d7d809865ef7fc534034d215193a4785187aaa1d788ed3190f08f381be71a95125b5c5988cb54f9b146465562272b1daec0d448e66deac5e94d9507671af15b68c73a738c19cb0049f79428182018284822321b0c8aa58d92dcac110dcf265f84306462a02a6173414b7016ba6594a3b18abd66089d748322fac03fe78c79db762543c6221b82262329a44c184474f80ca1408bf 0x4ef571d35379397144f08c6d07c6318460e6c61006d6fb2926486b646d691a8ac66e95151755af4c0271b17799125531a42e92b03284610839ef74611058033237bb26f9298d78c3bd554a524d531d0bbc20208))
(.cut 392648571629
(.win [0x9caa688a53d,9546102233805,0xfc1825cc539,9942233152066510,9829134945331,8028333091425,18294883298177,0x424b016a12b9e,1615105414241,0x4a1936a24d59e,0xb49eb0ae5a53e] 0x390526013871677841a73548e1a4478b5da2985973d2b6306911c44a02ea1623cd3cc47e702bcac3ee73063eed30b37084774aa53adc46948209d40951269f5f88e9aaa53d0568de3b264dc65634a13fe5d042d4007807aaf99a416683a7ec9b04c9cbd1109bdcf8002259a0d9caa786d98d1915710964d3dc966da36c25a92b34455f04a8e1cc2f172337a21a658e452228a0df80bff3451f70685059601b624403138859530973e931b2988ace3320d11c2107b6862457cb91e320eb64531deda00062a612c59c378010698e831116f54a130842 0x21cb09469146e5ce8cd4cd3cdac95d8b96b2a3b8692ae18d0c2cfaecf7d02e766c16f9058f9623a0a6e8e835f2335f2ac2c701cd9a63eea72e5693c48e79e7696253b4526783808ad217660282e712841db28c24f9adcc9ca348d3a6d7c1b28cdef748e6572e339ca918b58e7d0bd2636367aaf1a55461b062fd419863dff645e9b4bd958ce6e735917c01c20e)
(.cut 235643778779
(.win [0xdb60ff533ce,0xb6461ad533ce,409304876345,74678669751246,0xec940244d59e,305578943805,0x7506100193ce,292961987169,190906968777,0x6163f99869e0b3e07c0976d3e,210157251457] 0x2718c2a4469d971ea0c1ce6eb04c7d5069eba56ffa1e806f8856579b3df8a6273a1ae4a419ccfdc8c89698bb75cdeef79cb29ed2773736b8782aa8b2202c295f032faf87e685c51e16ceac8454bd00bff5271a25461225f250cf134276476981ffc2793569743f90f7f7fe188c87b05bc44cb1f083bf2d0010e00413b022c6043730488140aaa3041c2408deca0f0635 0)
(.win [0xe7d756ca53d,0x5df5c1ae193ce,23462782196429,9928413074817,0xa971ab8c539,0xdae7c912ac9,0xe2aed14cc33,33558288214913,3763933096545,5977400513189278,0x2a333e52f5a53e,0x2a887c100193ce,6009282473285022,520955367892286] 0x18561ca44c6759e860cae3e842b0b784bc0f22a9cbfd56a70d358b3b20b3c387e037e93a69edecb4e2dda380fddf2fc7c8233cea73cdca12ce0c911324753145d14888499169c319163c906d6172674784cf87ba1cd0d8c59f6629394a35e468e8a854410e0227a65ae2cafd473a05c6775ab6411cd676d0f8272f9f00e3bd9a45377dea8ae4611671668e7305a042d7e046cb099597d28652049e5fd5c4cfe8d4d3dece1408a49daad30b7487f880ebea9969f89de15fe7356b15104b9e1833cd02f527807c908b883d2d40810a1508bd 0x1df2e565ae17631b2ad5039ca8d72dd294aaf940782320ebc23474e0994440b2f8783836b624a84661cb9d29c213845cd8b86341af355d746b5f36ce8d6be538aa745354ebdc2b462d23c66a8abf7a1c7ee6169d2e8d83e30a410eac9368528b8c23262d1e2457484e6d8c2316b43025a4e4bdca736578d429f5d53c1fe8d438c6ac658b5b5b47313316d8e4a7b21da4e64d91f387201e20f))))
(.cut 373351176923
(.cut 373321292635
(.cut 373321284459
(.win [0x94aed992b81,3042423942019,0x6a87ee1252b9e,0xa50f7e8c877,3211711031908,7832800143969,2758952932737,0xb648490d514,2425215833362,0xd2cac8c5acd,3236856374589,0x457cca80193ce,453337232263,4855816023091,8146708935555,0xb54f852f5a53e,0xd3371bfd5ace] 0x8c3466784ed590954c325503650e463a3869e07d1de5b446ca36982e5d038f4e41bc0b79774485c0dc98a1eb10b39f40a221220a9cdae656a6224911a9c13c44a58d7b9b554d8ed827aa6b33e52b582d7d8361a5ff922c973902cb176a08dd423505f90509af87300e8be53c8962230129136062848a738625a0570dc1064896c8c76afa6b9c7596df9ac347a8113dfbe3ca07a4017d6800b45659702c909cbc0644b09c140070091b6240932d200a48380f64502dc060dd52888018aa80d88303318508dfd24c569b18b9682032c008344c08c140841 0x2dbb66f84934a4dcc83032046305ca0d9c3517a83b3c8ede4d70adec16344f54e69aa6305b876fb8204ea4d5b3273cbf2ab531ad648ac11286a297b874eb654a16395c9249ff5f4bdf374a2f8ba717ba8453df1945f18c1ee7c04b03e2bac1749d5ec7341e20a)
(.win [5190859697025,0x4508e5f8d2b9e,550306392805,1832671849185,293200800489,1829144439393,2414512231445,5239896766207262,4191049795703,272098446387,2690107876669,538266594355,3719870307021,670272926599,3853851374467,1933539071361,893555512021966,54617805263822,0x5a19152f5a53e] 0x5ca0186674bcbe43fc1bf3da2eee4aa4ddc11cbb1d25e45e5373cb2237346e40da0866f9126d385f46fa68c614b1c3bdc29cfb6057c20546c78c13558f7ce7041dfd08197be0e875904c2cc3fa1f68e5216d9126535fb0abc0937a3d7d9584a871658e7c4f57857ed5335630fdc8e9b525826d7ed81c2975c407840829202010320711a42889c5c177401a2ee1c8469c1c50c81985a0182509d9d811c769051459e06efb0670bc111463b4a35e20d9c386462cb3c50380490e142408a1307bb 0x234cc62e845d084e6e7bc0683eee33e0e74a7a5c4120d9f1958cbb7f052a00ef51f08d12ca6aa84ac103c55a936ab7a9b184c52de12ba4a8993b5382c257c6526aaca525babd420f3ec66cd109cdbab1c13bc9b15cac8937f45bfbafc2107c22f842517c0bb242118422f835d38c05913df09c9d19456e7bc1e20c))
(.cut 373053315821
(.cut 373321283309
(.win [0x23025c5bdcd2bc9,8705999424563,4641405610881,2655816281139,4531679123811230,686776178049,8492162820705,7802232554809,3495461168445,8160343906161614,1715733869443,771176863737150,0x45a79ce08cc7e,0xc88d99608d59e] 0xc679b796ec8b857bdddcd8fda3b50f16410ce30af306b1ba2a967c8d548dc53a168b13c01e13e6c901f32f637a199167e1e6fae86a8565ba7f73734fd40620e4c0ef329c0c869afc52289ff6d8adcd364a8cdbaaec3ecc503069e69721a1c3d3fba07d6ccab56d8669d863e216bef0fc508c75a155a66801e410ff20e8404f7cb9c1abb68d0cb04febe669c60b210ca0ac041152d6824e86a79582835801687228804f4d062aa0b1b6ce82926138efbc317ec73def09562386cd84310fd534a1207bc 0x16f62c90bde86af35f4f404a2f6c20e7be519c4b53630ac6118c66b8b016203)
(.win [0x23ac54dbdcd2bc9,3858675846195,0xc305214b593ce,1151977942067,518503347075,1166763414913,0x80a3ecc34d59e,2411045111097,1122900682045,2374697823105,0x45fe99b05a53e,1474858920545,0x894f44692b9e] 0x80d023e3fe1e6f0710032e8db2bc58760c149ba285fbb15ac36f83547673e1cded83611cda939e790676c5b9eaa1e830191e48b1a9f1c0b8455c92ff4de20869fe643ea528466ca6a0b059f94313eaf4e42517f89518d3921515b78d6087f7e6ea2f23f807fbd6a0168aeb7475e531ba7dc9ee1de2c81cee42c1540aef4b121d5ea86f49eb3831c040b6a62559295eb9c12546cddc84ce285795c4547193ef0019c8705d450328fc688fa5047a9e0aa38e112e033c485eee6a6c208a21c38c1cf0234305d748075e087ab8a716ab066749e1e9880b7b72c3604a062918a1207c8 0x2002e35651ef9574a53c45aec63bea8742f6bdf9ac26e8c5ae8ca0f93f14be2d7c211845f2748ec66913b6266aa7896016205))
(.win [1434379930675,554290432119,420068250721,0xb114193cbd2bc9,2340712688513,190816742451,46655712078750,80618845951390,601941923201,861145965885,590639876117454,788501415225,0x4ee391b2cd59e,652418868155342] 0x39490eaf0b0ef9bc5bddb9dcfe80562b656a116e3214de7c6640fdc393f0a9b8814a1db59d21fed18f40e1b77581159411551d99fd8ce68a842c180c5a739182d69c97094c84d6f3294c934acc8b32e976e486c9b8262245dcc6ab0613833fbe7d9369fee68029cbb934fe0401fc96d48faf8eae4c984ec710e608add84df4bd8c0edf4f36d145fcb29936656ade9da46216ca11c0a28fa980600c00fc076043586a608d40c124642251086c61034a0f007e069850c0025600eee2024a127820033f92e5c1092847752001a5d12328805bd720a1006cb 0x78ac564d23aa5a278e6974861ad6fa56e26de9818103)))
(.win [0x9aae93d2a61,4926307870013,6463428832129,0x50377ea1d2b9e,0x4625bcefd2b9e,8924689619661,7889748741641630,3368986686339,3750786815361,3382317706291,0x91f7cf15a53e,0x6e48ff2a0c87e,0x23db4ff540c87e,0xf4453471cd59e,0x74329111993ce,0xe4a37c2d5a53e,0x4253830fd2b9e] 0x1fa90f79ea44621675d0139d924358edf0d07ae8632ff94bb7f1fd3436303cffe4997992d3f732c49c4f430d11ca98321688634381393082b2aa66da01712dafbbb696099146fe5b27d6a9c57846a2a15d9635c5f79636be94125e1a794d78c20c45a65c61d01b7b78958df8f662780d2c0bbf17205c8454c6b53a906ddb17472ec7d2fdb9f929182c8ecc622dd4c45c9c4c0490c7f401a70a36fd3d3fba1b53374d978ddc9258d7055be39232174e86b8caecf8504ac795c5b0b4247ebc51f82f387f258c81307bc 0x27c3dab9bdf69b8359c41d0b8dfa476c80616aac0ffe4e6a2b12558309d409f77e12a5054e338e3887ec6128c1f182997a384bd46118c1f182db59ba6f4c2108421083df18c13c7498e8d62da3e9362c7a9c5cf84e0e9427273443f59956b34a6a612a4475abe6b83dd07b59abac39baa8e9495aa49aa5511033e4f741ef84a7083c1e20d))) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c122 : Covers s122 := w s122 (.win [0xd59a62907fad0162acd,0x45b34f0469c0870ac9,0x6c24cf04641acd] 0x51307ea7023a7d25bc4858f48139aca82e65dc8ea8735d8cca39f47fc137388b42f4264379dc9514db2464be259fde52829b6964952449dbfe4c8f9368982d9257f7d460e15e16480ecc0b041f 0) (by decide +kernel)
theorem c120 : Covers s120 := fork s120 254971074285 (by decide +kernel) c121 c122
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c123 : Covers s123 := w s123 (.cut 235643714413
(.win [954015444028,677581202749,663623111628,683612887421902,0xe0d1e6205dad1e80152d67051434ca931272afe,1489443018113,855961288627614,536760363905,0x552ea16c4922320c82ad6bea90e34ac9,0xe69858a0d47e,0x199a026762f50547212986f51f64a539,0x866c2588cec3e,0x3e12258b5e53e,849156349438590,56838811577470] 0x199765cb01de141fb4a5f5acb5cc3b1b98a737685e9d01d8fc66395b9306c154e03f8df5672a74f71071da13ab435921625e64389fc957dbcf7672964c0f4d3f534850b5edb884dcf75a3e31835c8acc6b53000bdbaedfea5c6c48ab65a8471fb0856df2dbcde3c22d1a967deb841b1a444f090666fc0c21d063274802027cd1106b49a94904cb50e114b951e41408500104fb28823f10d16026581ae09fd388f139a7b00b057102c0070002c4e4a08915e2186ab482a3badf1908405aa924a120740 0)
(.win [1431347713409,0x40ecd58a0d47e,0xaae69048cd59e,1596152162913,2097575652412,41449477217,1108709516605,457206160077,355606402251470,813447844812,741622754177,0xc806112d5ace,885894327880830,489203730295422] 0x5381acefd7c0a42d19849270c1e1903af0a1278f1436618a729bc90433f677a6513e5291161b6dace5657e1b1f05e5851ead378faa76e7678adf73c4f8483ee317ad1d6fb7b8e78955eed5101b08eeca0b617ac960f31bbc15e2861b2a3ceb73e245df5b0ea6d73ee4bd2dbad10ff5a3c46658bbe65075a65d297846c04c49db2fcc6ab4243162a6d543c1579874789241bf9a27c29e1268413271128cd8921738115fbc12209073555911d0e01b0948d5fd4bafe328cb86494e0188108a110740 0x6cb4e8f5bdcf94a2f74017cf574e557b2b7326252f193dd38416fac68d4068460f8c20e84a327defca31841f08361393f5ca508c20f841d09460161464db07c2515c1947ad7da2bbae4d949cd78702dd19bddadc42c0b8b05f08461094a0d7b6080548bd6c73a6e6de713829460e73df17be718855be8e7c0f5c18ffc281820d)) (by decide +kernel)
theorem c119 : Covers s119 := fork s119 373350652763 (by decide +kernel) c120 c123
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c124 : Covers s124 := w s124 (.win [0xf96a518d485,9992198305141886,0x1c2154764f000ec479,8453677460353,4918159385917,0x872719a53e407745acc,8647845632717,0xc10bfffce9c0779338c,465053258627,0x2dc43859e9c0765938a,333172120038302,0x46d18c81805c12b89,4760715471413,0x70d9ad08cc7e,1375281376307,5357356481041822] 0x1645a50717687e4b21ac15640f9f7751044ab446686a2f444069b88beb572a1c23120ca55baedf8a2e588231c739e5984df75c4506131affb20b4fa6240a95ee23566cc0ecbe43566f489561a86a4b80603f6e2002ed5cf66a5c38ebc353dabfb15b13343c6e2cf65ca0c69960060c5f2ab2fd86926eeb139627090c709440604861c75c824a5c989ae9d0112d70145ed4a0345600c358c82ae220c7709f3043b3c4563bb04e9fa840b3d0c39f2a00882a90c77b6006577c5231b8a03958f0282aa060ff1200abf1210c1508bb 0x6055d26b236d50d68925f1b65ddd9a9a9cc85324f1d2635d227422261d9a9de6de25441222662a61a15a8288928deaeee1de9d2629e1e226662222020187) (by decide +kernel)
theorem c118 : Covers s118 := fork s118 373321283437 (by decide +kernel) c119 c124
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c125 : Covers s125 := w s125 (.cut 392648570605
(.cut 373321291627
(.cut 252823133019
(.cut 235882797805
(.cut 375468701549
(.win [2500896320572,0xee0c5110893ce,2684983743363,329781664326974,4084111861811,1912403186785,1580252343169,0x438b359f6fb609dd2a61,1933632678501,0x1a0fdaf71b591a016d581,0xabdd3471cd59e,2354801105610,1904004339587,5307523132663102,0xa990ff2d8cc7e,0x9ee23f4259b609a09781,0x7db784c1d2b9e,0x8069fab4a53e,0xf836f3ab4a53e] 0x61c34577eb1cc6bfe39fb0d26f6ce26f91b14542be425067f148b9ac19d1a1f49c7ff0f8d653463dbf10d00529bac1808dc3b08e04ad1c347252171e30d2ef43f41526ffda649cf0ad2f88b5123f4b072bef5880e92054dd5561702c3aaace0521e06e7646beb3c4b125955db41638d18041e6f16a50e20b01a0425f2c0c8c0c612ba7438070d3098851d14578a10b7b2e384dd897f480d02e54a2a500387ee0448a6d08abf4e38f5c83daf03135f020df9c03815062c11c902ef5210b2e97129210e0dd50c4fb7024c13083e 0x1fa2cf63dcf5cb543aaa10ed15ba738424e4c1d4006ca7a873b28f786569825426f46320673b53ab8c232327bdef746717b600d0f475d6bb460c4b6b7fdf98c22f7c6107be11880a7d6497bdaf7293fc3820208)
(.win [407813231564,521465325687,471937094531,0xa1c958fe06386c3c,664451230593,620001002810,95715416778,588703935077,755273132201086,0x235a70804616876,849183573333406,0x571933ab4a53e,678025297957838,0x465e9111993ce,679859604739486] 0x180d4c4988905d92dc54b512be38aa9dbfe18f76ec694b07450cdaadb5e5de2e42b3f501c8e0e7bb9e9937056d5810222acdd53f197463bbff1e8e96ea93b458cb0af1b96ef475a692b548d9d5b82761694da555d3a923bb1ddba0f1fb9d8a3d86b2ae988eead641da8713b58a4b6583b9d0ddaca5c91f015041f444fa3a8b6fb032e8921ceecdabbff98984ab31551da8178c95bc12b50a05d8a0e8362d2e0efc48468e84497f45b6d013801071c20754138cae8d43528e8a794868d2ca1006c3 0x13b0a5e92b3cf14acd425b82e107b635a31eca65cc23073a2e8463084418203))
(.win [5630410497500478,19060405359713,9676097154108,0x4522a425cda53e,0xa3f4d0a493ce,0xb4f6df52b81,0xb8bf6512a65,9581848863231102,9095545969356,0x421d2e0c2493ce,0x2d4cf8a5d4d59e,5468010924251086,0x421bc86cda53e,0x1484b6b4449bee9a0c539] 0x45d6b6e9e03349be86b6010b95e710c59a4be87acc664ecb605d26210d059cc9eb1f41123e78699f1a6095308fa6f63e41964b672381260f5144a2191ee70aaa22ea8a8d536d9c6ee857081a53ea6b0c42c077b7bde7dcb0136787477ecd1779d76b0adc375acd19284a692425b87eec07beb8c11ae00b50b584252cbab3b8f119c320a8191b75cf33032a10ac7fcd8d675414b9896aae9633c0d12cc69ebafe90fc0ffe0e131d84f7324ce300ab0de6e6436dd66a07ce1a6757d0503f2aafc4414f30f002d7fd3c31b7ddd8a5d204f6e71c35f8124a1508be 0x30c9ea5e73192527d556411b9f5a559274dcd33c9c44251f7afd5bbe2b4515cb945956be34bb98e02eaedac532956b131eaf74d5d482e31a522955048c87f03b21c97c9f0909f689bd42a2289873efdda693739f06b9b19d626504eb052a2dad2a96501c20a))
(.win [800799312145470,995265375293,321692855739710,1273597822266,507735340799102,263128929377,717161573249,373064804965,688083997645,826288743699870,0x8c9eac74d59e] 0x35f87aec15bf46c843920f4c91c824db58a5140786d02d086ae18892393328c24e159658a07351750478b170db4ed625ae7addf0f5e6741884325ddb0f67ede4c5a93b40d3c4268e75d2836e9399b42d06f2d89807943c95d0cf7bd2d60e1e30ba092a0c1cac36443ad87f2465234c0374c7f3990aec04c4a493a1c820198140627c0c451142d90c0c8ea7a38209b97100968a0866c39b222054c144880427f4104e0014203502e64b00514515dba4d2167422da8d1824007ac405a1c0007cda180ccda36618414047aa88031402a4000e960074a380c7f868d77604c1106cc 0xe526a9da956a99e54ada6666766add888aa1de21e2965a814183))
(.win [0x3c5059c6fe4e49286c3c,362348332346,0x2064cd33e02e32a016ec3e,0x94751020281dbb9016d53e,0x28f88f28c85ea01713cc,347675634561,26679500133854,0x5af460092871a940c539,0xa1bbcdfdd3ce,31067264097,0x13314e224086d7ce] 0x370a407bf1287cf1d7bfbf334315895403b89d914745b1826f52d6605029ad7e04dadaefe18cc9c81d1903e0ef3bbd809506c09624303fe044df14490bc0a20b83271351c95917e40c2ae08331dc3740091c2bfaf9a288b03cdf18e4bc42e69c003ce8d1e7bd82501800ecc4e21336b23f5cd852e5e0928300ebc8416e000808002891442ff04c9a00106c630390a41d26524504c5d02491c108f809118005e6a44d9e04ae4265898124e830c0f06be 0))
(.cut 235912223451
(.win [175339312003,372739462241,2114945624961,0xfa0ac1c877,979667830903,2637901159114,3621433717639,1154783931443,9719628423275838,5037756160775118,284687747569054,730995109211038,6527199876535710] 0x2734caf26d032aac0e2978cfe8379c205ef1fe686039eb71926f98ebd80d92dd5fc080ca94d419e4fc39f753c20da469b63d1d2e5c4346e070116c60038280dc3ee0c577cb091b1e4d1c8032661003125046978033efe4211e70c003e0472bd383142414cb307ea175960a3222036d070039db14d5821e7d41093b88099512d25d333af43a0423d91403561426d400b31b7cd64c342ecc10d1af0091d4e04d3850998294a1150503cb5c110c3c40d9882110868542e2021fe08058e39e115c86036c826d65806115a01bd390e875704266518299985c039128c130844 0x9ffec7452d9caf43bea311be11836147c1308d03716ba708c64f72d958df58f7c6108460f73e51255a4f8c22f7c6136c9c2113111aca7673cce66470e9a573a9a76acd704000ffbbcc88ba57a360f03a9737be3044d7f8cdaa1942158b632731b29c41c20a)
(.win [0x6ecd5e31ca53e,0x7caa5a413ea1c016a435,139909253171,836620331905,0x16bd187c847f494d2a65,0x530d705d32a189255ac5,355011761027,204736575363,0xe53e0fd12b9e,0x618bb6344d59e,0x39630026d93ce,0x717c83ef9c87e] 0x11c9f809ad2894937890d82508344bce9d7da06d5d57deb7934cdfc0479ffbd5923517c166f69c88c13c86239f16ec6a5e6430c4ddd7162071d7e5b441ed3fa923983d9864d4fcfd4f83a6995dbf953dd7990cb27a838c4ef4514f9cafd727d3250f0e0f206c8c76669709371d692eaf154f7879722c7f496bc8de701c1736fa27022805f1244de1ad9723f10c7ed912ad7332ef88e805fb3017ba68b15938702846098985a1107139fa0c707e0c02e2061b6065e9e961eb8003300107200a10344be2e00c45a0449b81c8b800a75880479a11dd468fb789925008c1006cb 0xdb63f38a938a534dcfdbbe0f8cdf2639b58b805a6cf4a1b18e63b0bd22caab6b9ce7c2f3bb027e4cd72e7a556717c416205))) (by decide +kernel)
theorem c117 : Covers s117 := fork s117 375233887067 (by decide +kernel) c118 c125
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c126 : Covers s126 := w s126 (.cut 390262610651
(.cut 373321283437
(.cut 373052847981
(.cut 235643778779
(.win [139491595649,97686224495934,0x77d4432372e9fd4dff9e2ddd0c539,0x12950e072ff0538873390dae438,0x2ddb13abd8d33d909c11c0913c8] 0x25b8418f2c251c7b0df582811834e3d28b0b21ac8bb7f976b5eb989c054e23459db289ec4f1269b46bc3157f60d844c65d5e32f5b5f6c751d0d89eb706f6dd00428223d41d3a3657faf6a731807cacf39c8577240d4c214e7e8533789cf07eebe96a67307cb427b10f21f8b34137948945df560a4480040bc6025103423f03848a8352e3059c11090421c903fd4411360c1dc106a30321560698628c0f05bb 0)
(.win [0x3300f098986c3e,5069693806647,8251804579374398,0x2627d632b5a53e,0xd21be78d581,7859826404225,8018766959559,6597011123530814,9599544797793,0x996a29e912a7e,875016348068926,0xff46c570cd59e] 0x6548fe9f72ee929646b4d57acaf09550888078a6fcc1e8824fd23143b2c40b539af0116943b5c4c26157fd5a20961dced064989893a064ca56a33c51feb629ecf4c86d868a00c5b054dabcb88735d21f966057a59277c2a99b50ccfed513140aeea9aff8109ce06880d691e5b7b442961e46b391df4ad4d7719c953d57b7561b9da7f2b98baf1fdfb81472e42ff909ca536c973af67ea4d8d8aecc4a156052dcd86a4eeee3585f86b55da2fe8a0823b85c3839ab507d917989d8a89b1d66d334e23fce0d411ffa1430cb1709db1d2eed8a5feccaa2bb3b716a1a9e5127b8ef3be9dd2681b9b655bd10b835d6c6b901bc46292072022900bfd08a14084c 0x2231a96bdedada869b1c749ee6be1074a725c9cf02ad4c574842548ae8f75c7fbe4f8424f7c23084420204))
(.win [0xb3726287886c3e,0x7276e65f886c3e,20404717300609,19335740183937,262285087841,0x781ca6763da53e,0x4c6913a790d47e,24397193226849,4229722641351,0x9f413a604d59e,3484523795335,0x9fc9c3864c5d0d586] 0x54960b8c20d35b9e1b3e938698018931e00bcf1b37eba4a01aa63e5ee7d13201e07f2beecf9104d2151655fc7d658cafe219292d7a4a6f4ff2cdb939d382469fe1aaa2ff3cb6f6c98471719489bf2d29b4402067834060f6f0fa45c720f1c15fd0746cade6ac671a892765cc172585db801634897cb38212f293bab505ba6c3b7857d8b23231f199181a1ff6eaf9ed53e3e1ebe88505d5d67cc18370f01e0609f22c929f410465d63fac8d2d22042647a1e9ddc2098f22aec2df079ebc396a46b0b3c11164f6391ee9601e68383a15c8b0a3287205f620a16093e 0x87e66d74d317ddef941ed0b12945ce8b5ef7ce726d668ca2f7c5cf7c25288a60559362eab7df266d87f59b47d5f36be1383de221f45496d55e8e7464c16cdbbaab64daba699296bf945d0841d2941d07c020208))
(.win [0x663b3f698cc7e,0x8c5574a4f000ec479,5775350558676366,0x60989634f000ec478,5405353956633662,0x15135a6a789baa017a137,0xa378c70d2b9e,787300005762462,0x430f49e1805c12b89,701831916417,0x8c54821805d93388] 0x5fb852b32a8d8fc397e58ccbe5b623ff10b98dcb8b84a9cb02442ead4982dff71935aaf08e5c3399e8ea29451a1c6aaaa9e05fc832fcc96ee4dbc9ca200f4f0f4a7b1a7b774b1d72fb733ff0f0da1a2e1c9b442a2c54969c0662654b0bad32ad07e355aecab5e4c83dca6f8129d088d2cc8fb37b16a28e9e29584a9f57b23f5c041718019350517b38273d82c3bd0482a3b60b76f042ac910136440cd21460b211a6cfa0ce484100fdc434f60a644698499879bb84029198209c804932a10033c4074a5850906a7212c600c1307c1 0))
(.cut 235912222429
(.win [0x4bcf9aa786c3e,476121164848,6920501238015294,0x98394f7960c2a016d581,0x16272bc044f11091d2a61,1205106453377,0x53879aa98cc7e,1606335386721,0x45345f4fcd59e,0xc711e1d0371e] 0x7804413c14b1e4375e7bd21ea3f457d500ffa5709f0889c92a1cbd50443bed7c3e1a4199fe6b5594ae912964a175965ee175a591901c09366f1d7951d38f5351f0e3457ec33968be45f06cbdd44b4db08d238502293c1c2a9e7099d0400400ba847360e6177d8fe64d264e203df5746b04f0ee7e70bfe2f4d8102514757026013030bfe0230f2e418e67335b82b609cfe50db6626a9c7b8c00cb802525f61e0b460aff8435130c3f468a16c1980bcb945be954602b49e0c27ac18123172e0b6b2c1c25d8917b128086b4244c807608f5ca28a44ed82ac088a22640c150844 0x2f4c56ea4e2fa52064c8178aa0e84d5a9b9d27380d05564fc322831d5ab0189aa8c8c99692a15bb0215226bad631ac606542529c5cf8c6118c22e7c03743a5283aa975a6964c1e207)
(.win [0xf8130a75687e,656630345133118,40216679270654,681413917043774,0x158299ba42b03b83b2bd309e6438,0xb56df4fcd59e,0x42fb9f680d47e,467915582337,0x6c9bbb81cf11091d2a61,37734425904,0x4b72841c69f0c2a0172a7e] 0x4cc628de02a0037235c56139666481c4936edab3232d6bb3984345ae921039ea6b35a3551429826f996c9200d48fbadf1d8d0ba9f042b99784fa5c69fb9772a4595c3685a417fb38bade4474c95457992444322b3de175b215954b49fdb1d39022de977780201a508180f11e360e1160d24953061e3a192268e17d009c7a0420c228624002dfa112b1ba0b1ea1de5394718a50836a657f200efd8a08cc11eca042d1a3052a8615fe380a9a2611429d360068e208257b0112cc00c12073f 0))) (by decide +kernel)
theorem c116 : Covers s116 := fork s116 390262086491 (by decide +kernel) c117 c126
def s128 := a s127 237794941787
def s129 := b s127 237794941787
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c128 : Covers s128 := w s128 (.cut 373350652763
(.cut 390262086491
(.cut 254970616667
(.cut 373082217307
(.cut 392380135277
(.cut 254974802779
(.win [0x2f8f57981cd46e,5748070880131,3310120913971,0xba7bd1fe8065d2a69,330657192645,0xb0864345acc,0xc1d01b652063d2b99,2142500369283,914540307509,5088058597034110,0x58bda7545c87e,7874235319297342,0x252d16b91cd59e,0xb9dd6855cd46e,0xf47d7983cd59e,9886984760267726] 0xd6523755648866887ad666a544c548ecfd3542ed19093665403bb859572b603454964ed290ba026d78d94de7cf04d5b8c85b1a6e11c37e7fe10745c98179fc2f1b968d579f9b052ced698fe46a45ffa91c77293b8914716963b3a6ae4781115b36b1f2d6a7661a07e80d6ddd8080474d454bd634a001c826772072884d00d73d7dbd903e40b6e355013a83612c0608d36a2bc38858600402b3ece604eeb50f374ff6ea1ceec1e27c66caac9400a685cbfc44c4ed10f30e66404cb42802288803b6960cdc68681baa20e8fa1803d9801a33c215c2a809cc3fcc84374907397e6c78e343cc1408c4 0x886ba6e7d18f9d18e5c449c546ba84a106b590885b2fb267d15a57ab9a1a192127468b946527bd660b5e4f7b9885bed7d381c205)
(.win [0x2a0969068913ce,4514945504131,0x41d00a683a8081d2a61,0x107db1fe8065d2a69,0xf0ae6c80460dac2,0x263739a0a5fa012d067,0xb8d03cf6d800ec599,0x9d76aa89c807fd2399,0x2c6e45f0c5fa0132137,1859848579858,3183403150226,687263523893,2762351391619,125164901442,4122103306949,5332439310378302,9711808925193630,9929253391288446,367061683251,6102112263787630,8434180155036782,0x8230e06e1253e,0x9dc0dfaa1253e] 0xa8af0a3cbce6cfddb1d0def2c45b982d285812db194d4e05feb4c147d8056d1d114306e69762fc9c977b802782b2ffc6a429f1e41a61e712ac7fa1f14d266db00b164f7aa65e65ba1eca2e5c412d0ea71cfc51ea677bc2f95be0c76cd33acb07ec83c34fe8029eb7b5907e16771017ad7866a9b9dbf80d2c587b95859ff454c43a78a03fca721fef64571bceecf3191815b3d7699d5b33950ce07b5397950b56a4a01145625fda3800341fd1904081b3622af61afbe1041a9f1012f0bc0618445960e7d4a4768a1408ba 0x1031882b47a3dd841e3a021e6c3382da8825e3f882089a12d5d5a9b96774205ae50749cf7ca4f742208019839f0a190c4def4089bb41cf8492a6aeb5981f3aa2e7e23ab5e060c020207))
(.win [18965074613123,0xf8a78785ac5,0xee26c2d3387,6442589997175,2718729825331,0x1c15c8936bc63d2a69,0x442ee04ad061d2b99,4800738243463,0xb300ad4d442,0xc44a591d7800ec469,299224726557806,0x34a54ce318d46e,0x14961fb5b2200ec599,0x4172d96338d59e,0x4c4ca181d513ce,0x53be9efdcda53e] 0xb2eed1ebe6a63844b5a43b3a5578bb9894156c424f62f4d901f221888bd0faf3e26a4a413379c3fc2deb0beaa2fb882cb135db024ae1d6e9d4e952627acaf5da11aa89cfbf2d72ac5f244d2d5d0cd87daa1cc42f60334616a0b3d19d0cb5ad927ee04bbe69fa564c13a8be53e07cf16026428c0d310969acf56616ec898cd645a3e88532c3e6678a8321da4e57204bcea3626dca5778c5b2e2fdcda0cb5134404f3243c0fa20f8d86e8bd17b18012421d7069c45d74a223d9560806401cdc0b1841e030dff7e6c4e118425ee7821f860e0074421348500a15093e 0x217f371a65d75586ab22662063a81aaa17a771e4b0ae55c179db7a262f4e38e5a224d5040b61e82395e82090f793c44fadd6dd8e95a19619216970fc766689c85e9a2a2159c88a7e5e8277a08e081e8a081c122a99c7a766581e79b7a58f3f5e082182082081f86181f2e4389b6e57a18a281f820740f8d16eb9a59e38d95dd81e3a337a28d98e675d6e09e0882028c))
(.cut 237791205101
(.win [58563602467898,18443635051571,23095144115251,0x95ac959cd442,48930470302668,5027335738283422,78381268518622622,0x6384d5b96a200ec599,72799368852355,0x623c4636c9c63d2a69,53601215994565,1391012418506,881888695171,0xbe53cc25cda53e,0xc3faf6fdcda53e,0x678647e35ccc7e] 0x2d17e34c46f100a5d8603e0404f837d1f9e10bbbc04f0c5d82e63e4f5054dfd3f5dfbcd257cc747306ff2a330ee50e6188159119b83074563e7fb5dbb988950db32e6537519a175ae6cab77532e8317ce36480a05a8fcc81c1ffc00abc0d73e23975b7127176848369898637e452940de215d75669bbad93ab386acda40f9eb17b776065da73b1f9d5acfddd89b8d842d464f319484694cb5bdda3cd127a6ce09ac87138c2a59d590b8ad199aa8368a529af0f89e9e0592b6901a0b78cec834b13cd1c73228703c2b9001a07a44bec08a7da9900530d708106822063a1196240600208dfcb809b80e8a0bc2d4104d7a0786ba68001223a48a274c08c170a43 0x321d492e8d60cabe746a44b78d3aae919523769a4aac0f7b31335e75629ce058451fc5bfd9323f2776d92b9b564aaf8b2136bd7391b34c666b4f474324dd9f49456da25acade920e4cfd10e6160ab9218c9d5749b943f4b7a6366d420209)
(.win [0x458b82f88d46e,3730379691074,0xfbecb8cc33,0x461a20998ec3e,6373821498,0x7e0c86338d59e,2248994001868,807559712580926,0x3ee1106cda53e,0xf6b3a85ac5,349029340106,58799764355,0x40a1dcc56c63d2a6c,0x5ef69e9bc63d2a69,0xea8bb658d3ce,321980776424766,0x5631f8814d59e] 0x270d2f4f85c5b1f1e313bed976affc7c259bc7c699de82d10e2af9945e92275cc531c205b796d33833490c40664b7073812bce33735451f8d5c4bf52a370efece5e2d863cb74eafb7606203991dc0357e4442bc967508275d80abf1ed0573232669caf61d386f4c733ecde8cb1a4dde6413629aaa7cf260c426d0d967f6dfe0766f47f9524b49a610ea2b10f336aa7be35a27881b7eebbacf317a8d91a0f20e4f896928a33da86475af93a970a7ea5e2dd8d0df604239e123539c3062c807810078a202f6fcc0360005b0111e0c81912dd0d6e006fe724a120746 0x603e4a3cb4e7c1117dc8acba326f8c5f08bdefd84bdcf84a12945cf73c427784d8e631b095a362c4be4f7ba2f746709bc1a205)))
(.win [0x20ac2a27d37d443c0132bc9,522817662013,752729484339,0x7d30a7a8ec7e,0x1017ba24c121e4d4bc0130bc9,1332843942861,925906359395646,0x1bb392f54e09f2d7252a69,0x707317f84552a61,0x5f536240872837,0x24faf6a0485f0c539,689534290417054,0x511a537c00ad581,1193213479987,210683057096] 0x1cf826aece81e452bc31b1bd94bb4f44d58170d09a48f8e353d2ba2fac5b245f2a6823f49d9f64d9b7b25888e977bb36e3cd5fa195e2f96022ee608a9e06094d4dcddd9e4d065937fb008238049e39c30c30f4952c3f6192d8f493007eca02ef5914609f0be002177f404beb7495dba7049096d175000f8880308420eb9066096205341c140785c494f297b7cd8ac8960b8ad4c3d02a74990e9a648040da4004986156420c2260954f7e593178e16e263494630317c440d1b64870ebae14c12073f 0))
(.win [0x6ed9fe0a706c3e,0xed733044c3a,0x9a11644cc33,3313351894069,0x5881b8934cd46e,0xec2c0f8d442,0xeebaba113ca,0x16bd869dd805dd2a69,8992367860421,6392325419907,0x3eed8ca27600f2ac9,0x598acc96acd59e,0x411410adf5a53e] 0xc9e4b62bb979ab7b49962d89168baf87d22e89651fc22e44e7aafca671fac1bce4f20bd6013dfd4eb50d150d7f7f7538388d7926e265cdcba0c89edc6136ba1771389349e0a92a4f5d9cda52d9fe373bb226b92907c94b472e0a79327648e36636eb8195dc0a60d46555e32f3ca3395d24e8a5d2e6cbee40ae342423fc3efaf1e6e71b9e7241ba35d9fef407d620152d0ffec4ad22aa2461e9975a1c92d76b75cf89658470acbe82196c63921be0005d92117240967620e4054e28e6d4c1c07abc2022ff7490bfcd742c06a8128167c8a35ab00a1ea4a241810415a94412eed0caf1492342cf10099f830da59404c150945 0xf389caf51d8245c575ba5e825a6c0c381))
(.cut 235643714413
(.cut 254971066093
(.win [0xe1f032784ec3e,0x6021327a8ec7e,0x3cd4b27a8cc7e,0x7874b27a5e53e,0xb3666b3da53e,0x21444c9b049bbcd2101fa512,0xb10cb37fe00ec599,6423271285511582,0x21fe836b77d2bc9,802885282505,0x3d15b2e7d800e53c8] 0xbdafe4b76f7c5378e4d196adb5037ef1fd2f3ac568ab0877b92de98bd9442a01765360bb7ed126d6fb125595ed122bbd28c85e0c18c37b5b879fa714bbfc368438f17cdae484a398a31473f8f20a60db4c7cab50d555a738ebb043e48c8060838775cbdc57d52a2bc86fd2ea95e8d90a8eb16240ea5228e1987494c17e9f343f770fd8baf787c1be557a6cc9c5d86d2237ff7860adf4e5b4ca611c8599efd413fb445d4803140b5664ae513fcc61b0d186e6fd756a2990bfaeff54375c7a59e30834788b007a7073da00d1fc2c4ffe85fc7743d65bc8a368a0cb11a7fc9840d32cb8275c3dd846299ac73a65218c8182481307cc 0)
(.win [0xad38a7a8cc7e,0x736f6c8000ae438,388955050992958,0x158f9e7951975c012d3ce,329976404677,958255361742238,0xf2ba7cfa359a142f7bc4cba90df2afe] 0x7df1cc513f4289f84effa17571f33193bd5a780f8b875f6bf2fbf8a91a0919d5440d2bc9e4a1ef9680babdbe9540fd49235ec4017e59bb8665f215a9c5eb9d9c1ec2af2bb38d1668cee6a15e60eb0f17ccfe1b5700efb27126a6bbc75b53a2db22f3e6260cb7df97ee09e9fa116cf9cafdbe7df5d66abc3effe0fd86025a9a5fab70960bb094187bdd76467215473a452d92ab19d8d6bf0d63f882feb5af841ccb2dbe5f77874ef23d98d671819ca98fe428e1a4de53d60e3d20436310d38df77642c580279f0c8110746 0))
(.win [0x49cb3f680d47e,929803581314462,0x432a963acd59e,0x6b7c8c1fcd59e,1131387868226,0x4aab62367533c8,310232684457086,0x1a34571d805dd2a69,0x65b79f674ec3e,434645163681086] 0x54ae422b59a94d0383e7ba1c43b0fcd1c010e8f95f190349e7864a89f58fe3fa42da9ffa3d9496cc92b2bcdb2d86c91bb10e8ef19373a4ff050fe222dba7665fa9cc86116216889018ceb64ab5009f67ae8861399df3099fbfca6274c9619ace77127a25595e3e80a28b8f391ec161f4d00bddc3eb1a786650cbf44f38e61ba3c4a31e9fee6d73f7f37042cfc788cbea266b565dd9adca730203b04ea050861c647e040c41ab0c77b08d3c805a7a14273c94b746044ae6cc09c3065f7061d01448c0748120741 0x3795fcad79765e62a6e785e157dca228e58a29108cdc2768718623518aad9ac6c10283))) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c129 : Covers s129 := w s129 (.cut 373354838747
(.cut 373351175899
(.win [0x4d319c1ff05d0c539,0x488b465771cdbb583908bc3a611123a6bcfdd94dd2a69,0x2e28e95e9a76971f6f064aca7b75fd2a67,813302164278398,346185581688,44112358290,0x15a4e8d3884acad55d2b99,0x8e53f695e53e,0xe134c42cd59e,0x3dc9dd695a53e] 0x8dce7e94159ad284557570c54490a4425e2be11878b356af6f7bdfa02e3cf7a24a1f5ffd06b3210a1070fc0e91228a6bd44a1b607ed2567d0ad07a7e508f7c7c9b6d2708f034ac10f195d5b883aed4b070d057b470fcfa6d8b31411269991674ddbef1d98fa3151dea3bf649f9276f808de35c595e45bfa487f25e225067561dc47febeccfd86e343034febe0963477c58a92b97161c4f2c33a09fb515499f30ae3e24071c09b4ea3102e37ce828d2a642a9395bc27238663c21c9dd752aa0f7a2591307414f3bdeb1d44fd709bf36ecd494b35e6a7e1061006cd 0x23b4a138422f82e8e83c31cdb26416b84a51bd407ff124c5ed8c4d614816203)
(.win [0xabadf695e53e,401381714351230,243949421689,56979932280,0x25aa020d7be455c754358985bcc,0x3c8435ecfe7600ed53e] 0x125cc6bebbafd18a5bb6edde66cf1768a282e05af2ea2f738da12e15b7b6faf3a4da02a16febaff3c61fe54644b08d2f65ea40fae2b0f56ebe002a28c8d6a570f288c6d4004e9c0f3e5fa48e81706476ab4ab882f99196151870353aeeacad5cdae0383916f6b95b53ef1a87a4c3a626db9cb10e1d83eb6292bcbe193702722baa195dd83979afcf4a1dcf96eda4fa147e448c1bf227e299112388d4dcea47b48f54855eaa9d81f54b34bef541418a49e7f59a272d5cb09cc060f0644 0))
(.win [731430233101422,0xcbafb1bee05b0c539,646515338130,0x692529921c5bd2a69,0x7613f5a69a53e,0x1a8c9493c40873bce,0x6471acd69a53e,0x1a48588c588bbc88c7890d7e53e,0x44ab79569a53e,0xf6e0c4588cc7e,0x3eb350f28d59e,682474103952798] 0x6b3166cdf5b711764734a6c47d36a343f98fffd3c2a2ca6295f276f256055c699fad8af3705075c9925e9322fd1f5b7ec58b552da0fded7fece8d79ee2bde013295a7b2d49d6f7ef741c6742c39a6b1383dd6fecf24a46f9365c00ccc4f9d1bfe944b280176ef4e9a51d25ba519a6f33a3e5538e772fe70c0fa270b30c9bb1ff7d2a3ae1edd96909b6a9d5721d4c32182c1a0490fabe8f693a54d233aac0ab6d22b21c0e0c87efa57c06a26700e21813634a56c4e2e974822762902e9696110cb9c6d9df99021860eb59e30eafa34846dbac4bce3cde9ba70b595e485dc00f475789ea38c81307c9 0xcae558ca428b841f18bc18f576d2e695c7db3f204b69df7c50b88a717b8a0d682a735ba72a352f10c41e96364b6fd9286945cf7ba10842136c5f2217ba0f946128c1d07401a207)) (by decide +kernel)
theorem c127 : Covers s127 := fork s127 237794941787 (by decide +kernel) c128 c129
theorem c115 : Covers s115 := fork s115 373321292509 (by decide +kernel) c116 c127
theorem c113 : Covers s113 := fork s113 373321292507 (by decide +kernel) c114 c115
def s131 := a s130 373321283437
def s132 := b s130 373321283437
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c131 : Covers s131 := w s131 (.cut 373082217307
(.cut 373321291611
(.win [0xefb0ff3c513ce,1739353822083,1753771750275,7736767246292382,3001629619084,3612399184481,0x6104d1d65a53e,546572675653,3755215235685,0xf126c7f65a53e,278083161212,0x76fb6f3c513ce,625924455320702,0x4546d46a4d59e,0xa496988d0cc7e] 0x206dfe81046a6c3e6a6a712f115160aefa11bed6a4fa0c3f1badf56d90ff77f170dde004c7c52bab8263000c9aac1a54a8c3f09d81cb277255947413da77bbc514deef5be187194760eb9f67a6d8a0d56fdf5a6b82badb492ab60eb8e9848b7d21c226a2b5551d7ed960126e85f755671844b78a1544a9611f07f169c4708b6bcaac3d58cb4ebe59a09a52be6c2a806433e7cb79876712aee037cc21eb62e8c8a37a643d5ca77c0872e4010908e41360f812a88142741c48d989817675481ba3d58d3a7170d0728215b3b14a1407c0 0x911d47a5718cdea9be41b0c14a3efcd792dfd2087cb4a3044a267c23ab07a92646d2ca2069528e0e0214ad94ad2353097a202a930ada35b460f5312d055ac97caad6b1f3a9672e835d29426f7ce0e88c1f26ba4d9c6b06ae26bcc62e73e307c2118c41c20a)
(.cut 252827319131
(.win [1781225280897,491163544627,0xe7ce1aeccc7e,412070497331,39629433441,0xd36dc0712a7e,0x20f1b3e11e4f222284eb40c6c7b057540c539,0xf3ca85e011fbc2a18acf91b0bff381272ac9,88852735292,324883203806622,0x44c49f8a913ce,0xc6da06f1913ce] 0x1104bca14338e29e22be4a027d8660d4aff9771a1db761b11c9b8d547cf767440f96d0ff1bc3d7d8c35b2356b0484ed12f47ed1aa51521f6f1d1c1e3b50f518bd8601467a661bdb9e81c0b8690d1ed678d212ac140692830bf5b3f735a05d4103d503fdc31e0948533bbc7d7992355e3151ac7464a0910b8513b3831201c0f4904928f3140098cbf80751623d5f21d83841aff004de019ddc2ab2d587b188d3708714f30ed3c6892e208c8aa2a10d18674d14a11073d 0)
(.cut 235643778779
(.win [0x4f94fb4f12a3b40c4284a962a7863dd92b9f812ed53e,9942808204238,0x8afac42cd59e,0x1dcf9bc4965ec82851fe0da13cd] 0xc10f2c3b3f88fd0065f009ae564ae482447b94de06ce73cad66f7d7172ea3a091f10b70d5985796faf6ae233b854766849820f2e7c36ba3d61860a27560021e15044301a861761002802e210058a088304c0f222eb08608b0da686dfcf36e697f800ba28dab87a619768212a502b4c70d289c34921c200e7ac6526096800dd614224c11be215d58617823435bcb11ec454e92472c18d30d4c21804860c9c1cc0e0540 0)
(.win [535176745393102,0x961cf3cd13ce,448258690099,0xf453f0d581,228519111731,73842331854142,151803210337,0x729f0a892b3e,0x4cb7cfd8d13ce,0x6a492d8d13ce,0xacd0a295a53e] 0x233013e3d295a46dcabe4fb4b15bce01540723a629596759ff32e669bf1da4b9e1a95d1848e78661061c79f9aa4308ee83547eed8b7a43ac3f8a9cfbeaa1eb02bec4c87e6922d2246702081e190ea001f828282af58be28c8f008a801a0c703da6145e62092e0854a903de834dae2642344fce1028430084ec005d305473125435b5106a00fc4105741020ccacb720177682c38981d31381ae061c814243e88240620025db0464a40c3b2403b121458762476b2a4d1e42c261604fb8a14260e9c558f05ae105181125070a8138c10064a 0x601a4f9d991b4d9172c92ae2f94dd09c5d07bb79420f7423084a0f841e5ca51941cf836118b816204))))
(.cut 254971066093
(.cut 254970616667
(.cut 252823133019
(.cut 255209617133
(.cut 252823656155
(.win [2646763689345,0x8999858b8cc7e,1379114992953,0x3d350cf38992bc9,709976762213694,4276178129868,1267423865916,0x3e93df8b5a53e,356385908854,0x6bd2edbb4d59e] 0x90ee29684579ef6438c85ea54f014c6d19cc7313968ec629a55725d8060176f6270aea6b7e4855a82d9b70e2287607aacf3c779836f70271aca167342f4791683207902cc7f11ee0037e13ec953e356a8cdb7c80394000b10cfee13d9106c42ef0ef8cb475854203c573275ebf58e5fd7ef0a22581ce1bd9e04825873f6d792786ee75208800be0feb498e75efbd631c4ecc247739f89602a7069ccf7dca1baac4a3abcc86c12c0574f5f21cc8f21a020884a06755c05f71c47ab2051e1e578ed7d067f844fb3299af4216cf0914bda1675004e10a1cd0b8783b12211e835ce858a1207ca 0)
(.win [594940358347902,1108455199692,366231034580094,810646295937,530530790460,0xe7732f38992bc9,550492489017,4685732828286,58244127368510,308645790590270] 0x2279978d299452887058737a367d72c29722b4e0d8d1a8ca6634127b9b933c60853bf7e4bc0099e9495f4c5a9da79254c7433f5c9a5b01a5dd2b52812261c678d42104b12e0996e7203ad95a37bda688c61c88092405483288705c11fe7b8b45c4a108211789f1b0b0123bc8d6a51b0829c0a200428ade21584ecddc803b1485217ab258628521f35fa90ca322a3038c110b489137069f49c19d181041a20c67482cc1006b9 0))
(.win [2944312071553,0x2aac79eb7892bc9,3069187724236,778425081058718,508175893817,696710425660,2398196442430,0x6e2cb57a5a53e,971810028710974,0x84a6ba7a8cc7e,24386342278558,52171631023230] 0x42e0f1c85c1e6c89e7cb4d7838a9d268b4158f60d1e0b620adc33617c422d7a6b4f46cfa9d0fa82dec586cd882eb53730c3a34c09d7c3f7a6aedd9e6d6b44e282014e30ffffc92921e18f9bc1c52c7557de19364e302c00e4f46e216f0d0ec7279db51f794fbad46cd65f419585509d51d73d7de8c479a008db532a9156fb820274142f34a906ace2c5ab588fe69defcfa39545ce488f1027c461007e7b76262217779db18c0fdcbdc120061a35274b15c410565c24566a8b2da8ca1107bf 0))
(.win [0x374b246236792bc9,0x3f6c6df67cec3e,45041245541761,0x487b4df698cc7e,0x49b12bf4fcd59e,0x283a28c1fcd59e,0x559185aa98cc7e,0x4e356ed4086c439,0x29da5cb695a53e,0x412957d695a53e,9250329095229,0xb4a530a716c7e,23587299824587,2264109706300,2342135862220,5520482157881] 0x34ca3288aa8b49d617e1ef9aeeb183e421bc91ac81a228f42aba3bf1d5538fb6e375c1ac7ab8256e333e895e7c4129314b89f9b73f805199eb2b0cca32bc6e168a18afe578b4700900adbd206f6c7a222c867f62e54ed69c67b411a57bf936622f7f013192f9d5a011ddd7c5e240e7a77c90d86cd6896ef3b71274189a9d9e97e6330af0655447eb99d4bb9d5b302e3b160055614284459b0c3a7d40c4c19b9538ede049d0c724b125c044e21364416cf1438a088c45dc909654684172a1cfdcb100373e0947e40480a7705b25204c9fc51434f41fc0add00ca53404f670e0c46e8675aeeb204ccda8f4ebf5c5ba6ca451a4264a11425c6dd0e148b33e2d376210a1508ca 0))
(.win [0xc5dfd9b5692bc9,302764049721,364368942465,0xd7e1ebe8d59e,709085232950334,0x37c4e9ab073d99f2e2d6940ffee0e72876] 0x73109d24e5f42d714f5c606f9d0815683f8b7a60d315fb9f79de0091d20608580b0f75464453956821de193c6bee094d7b475412b37ff86b57a3cdaffbe95341ec597ee7d0ffd413e8d06f0b179445b9f77813939c5fa215078808c109fbd2a5faa976e006cded9f374a2f5acf244beb2f0048f9f86d58f0086b7bd9c9a430d8c250a4506db33d50987d195b089210bd017ebd68d30676f410b628c256070e343d67241a911998208e24c267472831051a9774a6508100643 0))
(.cut 373321292507
(.win [0x9378157812b8e,0x55965732b09b90cf2388,1177118102913,0x3d1d2c0712a7e,0x427a83f48d59e,1770155217804,1228911168636,0x2a9e2bdbb8e8c7b3acd478,0xf9d1db78fae9d90d2c478,2873342110305,0x83661aeccc7e,0xa3e579585a53e,542272893588430,0x7098fa0b4d59e,0xfc89bf31938e] 0x28da493a6de90c02ba5fd1434d41d066c4049dff8f306103459f0e15790516d4d80d8e0d3b948cc0ebe8cd1efbf40de23b62710a99f68a662b11b5e577458bf0300d376f539e36e2dbe6b2ac387496a41932f0414a76b5212dc760558da9d166b623e0a5d2938beabe006ab3c152ce8bac181edd04c9a55d158cd64a870334b8e2f9919c3b4482dc8b08977826707b4d23946b1245b954172d7c4b3df5026e01b4aba16bc96dcd918ef537c6601adb676c4ab06c3e397ab8612a491905f02c3ed0814eac10ae8228a2bf04a120743 0x999988adbd765da245a26191f829922b148525939a7c15a8824a2770f62d9e073fd88d4aa779cb1a52b8193aa5bd21a1f62356555f902ab62689f46ba686647d6cc6e37628e69ad6506519810287)
(.cut 373321292509
(.win [9743733435267,1141228514177,0xbf3e4f0d581,0x4138673e041d13c8,7383277425761,9216415574625,0xe1328c1f5a53e,9095938380748,5367590571132,20365745638526,9200338407367998,5344724630686846,0x26443cc1fcd59e,0xfdf3d63acd59e] 0xd157e89fe230c7fc1af964693747730a4bcc24cb533d6a61e4cab138d1c9fabb394c0cfdbd758989ca541de72ad1d0860b062f036bfb418aa73d69fd640737f17bda03072f3b2024b85b8d374992e8c983e43a72a41cbad7395ee7e8051784184274485f07cb99a56d8f30d085af0bcdf49e38dc9fe6e4c0ec391d5400203f591584e4430876ea88537a8131fdf4dbb121e918d395c3af23591911a491f30a527e323745fbd86c4b225ae4bfb7fc96712d20f727548cc9cfa38708e1659514cec9040b52f3eb6a14083c 0x2c1c14e75eeb999bf91c0a01a13df54a657ef418150b5707d5f6bd12d5b44b8366ca2d785fda285cb77e16ca9aaacbdb08401713e3294a0782abab240d9e10de70936c1ff99446465e9855a6c5b4b422ff63e118c2307426f7c43805dd172d95859e98582a641f05d73058a5f8bc39ec2cd6426c7a636ab896ad5cf92e0dabdd18bd045cdef8b60e9bdf18c0c2246316b6317c20f8cc95255f274e0d632b5a3d44d49ae8bdf1bc57173835c666e5396cb9cdfbac1e212)
(.win [0x42d9d3f674d47e,0x33e9e69340d46e,9369713431937,0x416a5d912cd59e,0xa16a8c1fcd59e,6076154565667,0x612f4fb1f05c0d583,0xd050beab7a00e546c,5154802570188,0x87719cfe041d13c8,18116548783164,0x20381a634f600f2ac5,1370946349955] 0x16411990c531e13a04363a93f9d4995baea81b76d8030cf026c3cb96dd3da30847721af6dbcfbb5b26f818f1e247ac724ee82ed762fd43b6aa75990b22ffbefbaac9dc24f0773e38de90b3dffc0d6cff8cc822bdae95a9fd63a282f432a7989bb8c1d39219e4f1db13fbf416cca6cc01f0b34dbfb7b634170dfc70e02d84514162e5200ca152952bf0cd43840694d46bcb6a4270e68b60412ab43c6059bee806b6c23a486c62070616fe43f98c214bc4fc9e156127b5a2c288e0122f016f2a7365fa3128237f04999ef9e03c723f16ae7532eaa82087ae1558675652aefc52f9f104f9e644406847865449b88c0525a18e5f390ba1088027a481b3570af85642a1898c815094e 0))))) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c132 : Covers s132 := w s132 (.cut 373321292507
(.win [0xa11ca7680d59e,0xe0676031d126d990d32388,962117610296718,0xa4762a144d58e,5644606057077,3249056060300,1336915342220,0x246306721fe06fc5acc,0x4b42f22f34856edcd478,899820670002494,5322743348276110,904976958543262,0x636227669938e] 0x1dd3867ce7443adce8ef28a7d1dd6f7162c1e43edb0ab7f12b90c997f46e27f226d7a62af63bd8bc8d4f689b8d93d80a657ee08f99497caaf60cb66a90d408f6511baef57d31aaeca73d53c6b8eb2027ebdb29329b1b8c8c521641af8811aeb66b9a37de136202309fc19e8b8885ead7362a77b2e4091a25d88bee76fbb2c5aca1f8fd07301cd82bd939c56fdab7c1fc3ee4d8d4f66b798b2b12b92b24f23710e706c337fdb18489b3b52df6400c216cba2e8676251e79fe07d302accd7b92730622086510c2e4a5485b2149a1167dc626bff02bc84522c588140844 0xd560ca46337c56d8566078a250a3b0f33ab164c3078e1cc7b22d5bff680660b942528d68d5c5ae5a85b1846319cdcd8b9f8cd4a0f8b6108c1af9c86d24c97084a1293a6f80252b9c60fb996dba6974f6dd1842126bdf27464076be9394eb6c19250e01c20a)
(.win [0xec6ccfa24d58e,774198056069,0xcc5aa160d59e,0x336998dafe00ec479,0x1cb119917c5793388,752824955788,0x75a815365a53e,0x337fb3dbdc55d2b89,0xa1040e2ed306e92a7c,1759877337996,0xbca0c5609e06fc5acc,1126717270581,0xa96ec634cd47e,0x291d143da40873bce,0x3f7e9de24d59e] 0x57e98f7974112c5f7ccb6181672802b6e19116245a8811ec4112d09994264c85614cc80ba197e47cddf06ed81ed26206045eeb9a06e2954fa7a4cec509bdb6b346f57747e36edc4e1a9d14e264ffc269eba9c4f4dcb4af9d6882028b5476518be22f7e2d5ebc7d1b2e45ed9824ae76d7c38146f53a8c737d116ea4bbe411ca90454537cb62d9d81699e9fe3ac0a33d3cd16510d9e687d7c34dac0d4a6c1b54bf6f08b261fdd24b4fd127641b54d5b9a7664b608081307bb 0x1203a52b5533aad546b34550842317c22f7c60f084d57363cce7be93cb194927c5f06be108c66f9774e12842318360d7c41a205)) (by decide +kernel)
theorem c130 : Covers s130 := fork s130 373321283437 (by decide +kernel) c131 c132
theorem c112 : Covers s112 := fork s112 238030272365 (by decide +kernel) c113 c130
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c133 : Covers s133 := w s133 (.win [0x406493dc03a45acc,6692559678920094,0x581f2a8c03bfc086d0c6,0x801a1d403a452cc,8249612221600974,0x9eb77d028d4fe,0x2f2e8cfbc740873bce,6914048564188398,0x87c89b194d59e,0x9b4a9cf70d4ee,0x30a5e12a740873bce,0x26dd6c8614d59e,0xc11d6f035a53e] 0x293e5b980bdbe11104365a2feb0a13d07a0ef386e140023e334c3a2c03cb49a0a679dae27c131a730ed88c4d1b1c80509a55b0174382e1dc79eb926fe88b7ccbd4d86b8109ba5cc29d7480436352d6cd7febf2ad1bedbb0777ed5f24735dc74851a1cea20a73dc1a258af585d71c2855be106496916b68015003fe4c1b36106337c1c831ec060ae119ca419e1060859e828b8568044cee43ccef8082002644b1421030e6c3d452000c6896805c4171c283600480981ca4baa0c8f540096e0091c2e082af5a0c879f00556863077d010d1c2c04479c634cdf3855e13482cc140842 0x97fd5ef73aee73ab67442676a4e9cced6b9f39bc1dfcad36b5ea57f89a28dde3af4948ef7dde67d47e8c1cf842918d28d4bc11ac9ec949f08568f5b00f8424839ff18c71b7400e02df084254a3dcd4d4185fece8c5ca532398d41b53d31b58f189cd39c416b6a5a8c6273cacfabed014e338420d6c6509401e20c) (by decide +kernel)
theorem c111 : Covers s111 := fork s111 373321291501 (by decide +kernel) c112 c133
theorem c109 : Covers s109 := fork s109 252823583581 (by decide +kernel) c110 c111
def s135 := a s134 373350652763
def s142 := b s134 373350652763
def s136 := a s135 238059632493
def s141 := b s135 238059632493
def s137 := a s136 254975260523
def s140 := b s136 254975260523
def s138 := a s137 255209618285
def s139 := b s137 255209618285
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c138 : Covers s138 := w s138 (.cut 254974736235
(.cut 253092092635
(.cut 373321291627
(.cut 373351175899
(.win [1670293538935,272196252551,1244911973251,708919216361,0xf344a93307,434108683413,0x4acbff698cc7e,0xcd48b695a53e,881433622455614,0x7f7e9912cd59e] 0x2243d8a6374011b6b818d61dbdeb613fa3d9eed848f4b80e59029eaf259ff8dcd88b441a8c2339140a5233382bd73654f29f9ab8abf6855edd8a62204e6a5ff08af42fa16f4ecc2d535e4dcdb488430d407bfea383a27be8da0e01db7671cbe6a4a4ada2342a479e4a42fb1833aaf39976e83178948fa70b5381695ca77a23342693d4397275e15a6bb52fcb17ca447388fdbe5fed65999d0911247e3c6d9c184b826c2cf2fb8eca6f8953652dab2184aeb70bb72e77aa63851f4966467197d0e225e4510d070ead8cc90081106c6 0x638e7c5aeaadd38ce310f5655718ca317b24e8a00426f841ae84e5183433a2b62eeb6bf52658e08888ba995ff0379e89fc87ba1084a10841f088b8de958b94f83a327b018207)
(.win [7331070659635,0x8ce7face0c8fe,95284417685,2462694585219,731461954885022,0x4159ff698cc7e,0x48420934cd86e,99066321885294,0x550d6fd88b78e,0xcf079ad08cc7e,0x2763a8c1fcd59e,0x51305c4e0c8fe,0x76f85c270c8fe,426356904899534,0x5aa39ace1c8fe,4828379527619902,4621121776624958] 0x1441ac0d5eb215271b834cf03ad4305300e4f86f517dccb2a707c64ffe5550730a659fa77326a21cb2aac0eeba444d39003f55f773dd24625dfb8396753edcae4e4dc445101c204cf45439e8db25ad1f83c1c1976807c9e0e24d0100c90020ec51a033073a5089a7c580bdc7241614c6491f2005bc187026118d545831fb0c262bf5110245950784007aec7fa5bac8a5dc005a8abccad2348404724c71d2c0961458f16a6e021915624573815f341c441bfb82339b13e451061aef07c3e13818189085b3241cc13073d 0x1019538b68cd362c5be82906c6d5efa45cb7ca7100fb4266d9e571d55669027831b274a8d8566e5c409d22cab21a4c19493aa02db26be4b929505674a018ed2cd1a492dfbd6b989b9ba517d1ac7cad46a412cdf65be8b546d19392116cdcb23535a91a3d6bb7d87c24f8420f74651782bfb994a3ad592a0c75c2020c))
(.win [0x3a41a4c597eb89690c096d53e,0x60733f48d59e,339340090199166,297283769910590] 0x2370e88a22636c2d96f7d791bb07560263087185a7750fdc20353587b75238ba18621e740d10475b5746ba1ba27ef128c012119a66bb915458849748a6e07aa519c34b9e82b3717fb0987979165af67d286c2a484d51daa7adb815befa45b88e5e9502911f06423f03ba9c0f8c41ad8f8bd78c69b0c16f85aff8135ac59967648045d0c3aa00098000260e44a826122017400e27402cc0f0639 0))
(.win [18329319558195,0x92542e8b1487e,0x8bc7b1d65a53e,5534200642250046,859681377802350,9607547626247582,0xa63f988b1487e,0xb5ac446a4d59e,7472077157255294,6300517453322350,0xea05988b4d8ee,0x3b06fea7533ce,0xf46ff3d533ce] 0x355b30409478f61b78aa8e82ca3db21902bb1e07b22fa1921f4f48efbb493c8abcc3a20882ccbc7d5e4e28d26e700250ae1f7a385ac80f20ddd0a5891a45ce50773f0e0ce9adeac1265a0a81727b1723b849bea9f2489167dbb2c428b50b6ebabc060e02858b456944b98809f62a7aef79b1cb6f18ca42d5176fe29b0e6921a7ea358ab021ce4ef82083c65480a0eeda2a54e0a847730884fce111571f82552609896dc2adeb5109276025cb6c04754ac285514876b8224257cd0443e502cda862c3d91a256e30c080630610b413888a824f9800a140840 0x1b063305507fa1a4e4d803791ac27123a338666100cebab27b60f92616baf151b08c2108420f8462f03303d327ba4f6ce12a380fe495cacfce606839f9040039d1942738360f84c04bf5d39545ce8b841b102404a728bd297da1572c300155be0eab1ce84e3139b8c2108420f8461083c2220b))
(.cut 237794941787
(.cut 373321284459
(.cut 373082217307
(.cut 392380135277
(.win [5847026027571,1655373632387,1833767875459,0xf68e392a64,3475965007124,818274907510174,0x817f290400b2596,3195981060199,72413930549,606792915653,101730821015,917786436661,3653860922053,0x74633763da53e,0xf277b633da53e,0xd31df4e792aee,0xed818f4f9c87e,0x491dc3670d59e] 0x37e7ab0cfe9c52040699e1fc45fdc20623c42d7ba1c3bdaa1f1558be80c4a19aabcf7a157d35160b98f12b14bb5ef06dca1c1530855c72226e22e6fc385364eb2fb3305d41c1b912958f59610a96ebfa136bdc8535f9092163ca2e61c74cff58053bc4f48a9dcb3684f3cfb514224995c13da7ca54bd3099bbc0fa3088bd1d19323cbadef1e6652af9d275c6d12656e424257bfac0b6fb5e1154889bd994f14e266526f50b1ea998a74f55495255a03407f41b3a784f15a22557b056e9000f5300a1207bd 0x5ec51491f2c63671d3cbb4f7c66a8623249a5711abdf0932168c9698d56a94636508b237a319105f4ed05a9f563171a68375963e0d919b8735b72842637a2abf829e77ecdb8e8556f9420b8562f9b339f185e327420f6bc3d70bba6e64e93ba8da252cd2dcbe727d0e695099718520a9c5895c6f70db2be8ad0b2a31d4a9c1a20d)
(.win [0xf11ba53383,511066313603,1136973910725,1306612779127,159362108467,443595999351,742587421972,0xf4ce8224c65f554d512,1394673464199,131158530757,116595682357,0x3996b633da53e,790920026760510,346832407418270,516956691141] 0x1a6f128b4f8af665b4984c0981bae637512720466a1d25b3dd9bafca4d6996a3835db38119e2c7c72a3254482c63d890856d31097f27f31a965b9c4957fe2f5400919ed72bba18395eb90241df53ada34654955c4b2fd823342e92fe53190a2b0dc430dce68c8022ba4093b740505c082df000468d1dd69801a042928936824c03682825558291d9500b402d13b1848180033a5110104a0214eb1424c981a94737e6204429622431832aec018cd00cbb9e12d0d880034504ca80c2593123339a09c7cb8e00004c1106c5 0x8cb66a98799587b70ae9ade25e21e2a1a99c7a88878878a8703fd6dea4ea91b2181c184))
(.cut 373351175899
(.win [3269479418938,6218150627447,3739474015107,478638584711,5333071222036,0x604df7930d59e,0x9952bd490a6190cf2ac2,2382871999239,4899978679242,0x8d8fef18424c8f9,0x8211e2780ec3e,0xe0f8e6b3da53e,0xa1eeb633da53e,452222872036670] 0x1ddee66cd77132204ac8ab892cc509b655eed263c2a03da809a963bc0f8ba78c51706026544d774c93e1460a34bc9140c5853d60c6dfd82e8002f4ecc8550e5562a4e08e35efc3582680d2667a39e84dd473766945a80603a1e025740a58d06b613ae007a27943ea1663762779960b1f268e06150b60bda062cea7df5fcd04ada372c26588d7ff5a5f124bf5605231d72f87d543ea4cfdc0123ef0a20200c24174742a788389a89af46a86c633800dce645191e82010308481c13cd9a013e8e84248e60e16e600c1307be 0xb24c9b2842ef73dcc8540e6adeb8c7eb3c8f2a68136da3731ac85b3fb9d152945f2842308ba0e844110b6d7749999051393e0483e0f8c5d18c60e83812fbd37842d183a2a8411a9c9ce8c5f0849ee8bc1e208)
(.win [306751918623870,0xfe8008cc33,950241645844,0xf11ed5a435,546606232451,633494377418,0x140c9ecbaa6190cf2ac2,112039895959,862079528523166,0x534283ef8c8fe,383035735853310,0x5a9fba780ec3e,0x4791de33da53e] 0x22203c54e4e20a510e26fa9345d0ae42770cfbed3f51913e07d47d1a22168f69d8911a8d320ac244ba6a8095b2ca66ac403380d5bcba9ec1910e03893fcf5da8726fd852b50e067d6a94567ec00ae8120976408e0713ddcd9836c1c574a02a925c0cb3cf1984c09b98030940016c80cdc602a8a04d6454487e0217e7970878748dd759c5275320f4f8b1f6861d78421f80fa2f7f19002202c69c35e74ee080411f1013338e0b2d009c938a443890a7c009c7f063e7c0521f8816e5418140d033850fac00ecd10d6c10bed44cc110646 0x353670211148cc4efe43c7271b154de9849d91090d13273bef838e887432b06b98c82992a6a8e9ba3e2e8c5d0849f083c31af9c9ef6ca4e8c9eeaa23e517bdd18be327bdd3118461093e0e8423001e37ec94894c1e92c101a209)))
(.cut 373321292651
(.cut 235643263837
(.cut 392380135277
(.win [6094233848883,2128208253973,7616858239875,0xd34d647800b2596,3420178405479,0x4ed9992044cd866,639305855685,0x95918f4086c435,197503798325,776293937632542,0xf33101a435,5093767410468990,0x27b1190485a53e,0x3a4313e85a53e,0xb6d1c56e4d51e] 0xa6c87c739b10fd67fca8e5ef6a601a72145eaa5d880ff708907e3a53345e87c514ca6b51ceaf91269f02ac4e4b669a44d92cc06e4f3480ce238d863ecc83d8c0440773faf76e7746a5808a6c921fd43e11fd9e685b012a74ff8ac3c593984234bd2646d50a732169677782248fbf8dd01e6c9a10ebe73d76b92e318e62e4fdab78cafa51c5f02a77e09e12abb6cd1796aea764cf94a24a20173d9cb39b93370ce33c0f188a8042c248579164379ca1c0c030c120639 0x2b1c2126ce26746577b0a32c21174a2b7c2338381bdb1f155e137d20d541210ca0b9bdcf75630744becba7073dd0842118c410bc1b78e30272ddd807b09c2118462e83e12838360612c7aa46c52ef6c839431f83a2d089a52c5c0cf4876fbaf66362b7440eb86392ddf84424f658089091ddef1f20870b4c2c33670349f16ba549c26aabe30742107c2118c0781ba6d4be128c2518c8208ce71712d150d78fe07cf3e147be4fa265293c0a66032c2f2f5394c8ea552c9b093e507c1ef8481e213)
(.win [142183838599,9157912638339,4011636831111,1360995339315,1677459507319,3716910532727,2281090634773,1218588728005,1455639812199,0x6fb9e0464d51e,0xc4f2156e4d51e,2311894180917,438812635314062,8461467901076798] 0x21e9d41cdef5d778d270f1ed6540b36fd77b6f481a34918fa051ed4abd372727e949374ada038fcad26a0b0b91512fbad6a7c51b0ae0ccc722ba5af0145ec903e581c50b1cacc38e9e230c15d319730f57dc823ee5847bd37a5ea3f559d8f51f7b769f33d2acf2935be5d1d893e4faaf81e43071c62b45658177c94639b60c0be7088c1a1c84f97dbfd89fb8480098e365cb595617b613366392711004e30955fae10175101d80c791458285065084b78090589dead84a931d24045eb819e27943586865978204a2b804c1307bf 0x30841b4846529a650934f9f1841f07c2109c1f03d0d12e73a918c20d85cb68eb99147d24d8d2ebc38be31941b0841b28341a205))
(.cut 373351176923
(.win [1120970001459,1734025988215,640580400007,1201913541507,212649976727,1172693373973,383792261861,295262541927,0x462be0485a53e,547995926242622,0x430390464d51e] 0x38e03ee5753c956041cc340acf39b9f6586bcf62abbd773d34b7b12fb4834d9040e639687cbe263d0fc295af26569607e60786659e11956469e3f47d797107b20f1cfa618c237f35e076678b2c8aaba511742ba1636ebeec9914e8aea6ec59577c05b0674ede5df109f2e10db4a4a6dc77795988acca54ce8af163b0d4d6c956db4ef9d770dd0127e660bbf7b365b78534b3efe01f86f81b09b8cdd31960ad238dac330bf2dfb4708613a5cc63a8d9a204b10022f00e690059be1473744470f22445f505aca08df49ba21089c00a1106c7 0xf9e74a307c1ef8ba3088a445f2aa9d18ce4b4d9b61ee7c6118c5ee7ca5138d846726ca4f841ed130cb0da7bdefae24f3a3dc6528c97293e8b6490e1b27462d949ef9c1c1f9569b08456b7ca1f73f783a139c1ce9c20d704e308f847f083da97781820a)
(.win [21613763939454,30378346608,0xfc30d110c8fe,40037761000766,310480348697886,455192117302686,399793784726846] 0x37e7e2d5ea4d16c12b601b75faff673d997c83cb8ad848a8e6313d33763b3703e4f8de602112a568279fa8dfc98dfc11052b35f094c2d8387edbb59dc081bce40bfee2223580e342e79e8c858ad708839183c78d3a80812fee881aca306e8a63798ac5912cb20c40e046b9d445ebc3b4283d258228a2ca4c0850fd0880c28e6c105d470a6c0354c21cc581b5810ba80510ce065501c450005d4082900cee6085fd04e931826e488a480c22440c0f0641 0)))
(.win [0x137bcdfd30fad408ed53e,0x9e750320f58f1ca4c8ea66aa4e123253c,0xb70df690c53e] 0xc94a07053325e72b21e96a25f9a2cee8145154704c4d8cd8ec14aa71b5e601788aa9e77651b31096e987270dc9aa0e93f6bf35faf4a5523fa23f28741ba6c814c85039beab08ecbdfed39384310350e5aad06801ccb887862020218090418d9d4d527349b3e4c3390e36a17310037e0033f06660615ed8b61c14c0d04b2 0)))
(.win [402791808161182,296249795479,146933887875,729433966175550,598866960895102] 0x11fcd275452a1b5bc2e8001dc0605228ca5d33fafbfaf1a4fae8f9fd94f4ad25e2112bab31007190d8c87d7cbf3c692e4f0d1ba206e3dfa24622f236be3abe5d06db56e89f6257b2a2f9b218129516dba1995f7e6a55ec35cb9d193f89ce61580bf61ec41e49dc539cc66a1f9dc122689197e9abbb48e3baa6598fe4417cebb85ab49f75bce7bd45e245556cc2b813faee4dd0ce6212fcf86816a9f825e8dbfd66b1cfec76764a69249468c27c704880da9d151ba810ea80f0642 0))) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c139 : Covers s139 := w s139 (.cut 373082217307
(.cut 392380136301
(.cut 375468767083
(.cut 237757643629
(.win [4128462418819,606849274755,2074332679219,1451972675703,1654538187655,2349387257243,54328868587774,487710337643,2814168341189,1935181662461,769881346757,0x6ae25f4fcd59e,0x6c1b9acf4dc6e,0x57b2323cd13ce,7274269104252222] 0x7a960a3b13a789f9e27217c59635ee3dc58ff1d3b3ef0186658ed0b805628e95b85efd06b01f7d3f9558766386b6187a0b4633ff9599ebb776a365d0ecf86a72be7bc789e1c898a0f388913540978d7531634ddb9cdd053ad2b25e2fa7ae04bbed899de7182f3557db20bed614c63f29062fc58c3ce920f5336cc5ba6195f23042875bf801ed40a4eca042971d2da9616563cd5c63b1b13488817d3b58be2ae036ad30b0041601ca20131122487f8838466f1714eb0c0f9428c1307b9 0xcd514a4d86fb642153816cbdf2d3ab491e12ab89c254306959ed63a54801783a465f1528ef428910b5cfbce1573973949e0c422786b1d39b084cfc2dcba9ff43a10ad8eeb82493d21f26c2186395225aaef7d94f7be138c1c59939b0ac5d2941ce8414226c24e9b6108c62f683ef18d64dc31878ea8c38ce0c7c1d29cda97c65423ba4f84dd2939f18381c20e)
(.win [2422999692163,1610562999171,647989113735,8561674493,1881528125559,0xfb96e4959b,110852107315,960194397185342,782586686059,722626854313070,0x584a8c1f5a53e,0x57b05f4fcd59e,470602821195166,452763331662798] 0x49b9ac73cfb883c7034bb397483fa27b08965631da74e7d345226ec89eb7d340763997d8ff19c4031aaec279820c0761adf8247c42c18cb569fd3205ca730a05bcffdbbafe1dba6b9f8384f6032d29250bf0b1f38f1fe84d6d0bf2fe3624c72f0be6e84cdc58537d853f0b678fa6159a22c1c1787016000c8f07453240b07ad43c18a88184c93021272dd4f3545a081c3f970d152038101084c1c4062110c09b4a0020298cd608502b283c379d850a4f01cc12063a 0x765b273b2f7475339e22f03e1084a1084a2e74036b3ca86c4e6e5beb070955473e2c4c6b3735ce07adf27466d842319bda19a4195a322f92651bbc31183e317c2107c21180185e732e19b1755bdb90a21ef92e177c1ad83e8262bdf17c6108425083c1c0659cfbba3273a50760aef8c2118421084210062575b1a2f9c90eb41e08635d63c9d081a39cb02cbbc1d24cdce6be35a0ae8e8c5719498f64671160a4e669cca526e4ba442d39b3a3692925929c41c212))
(.win [369006958925214,0xe4d420ada53e,0x1e94466a7b048d2d90457cc31ae1229581,859169952643,141984871299,0xa8474580e53e,314331192955854,0xc1c420a8e53e] 0x2465307d55b72d91d94a055d77eae29dce1b0eeca1c509d63a389b60eaeefc5a36642c64370f9db2564dff6ba0d4334a1bdf1b629fd92e8da0253ba53c1567266598db855a8f5f397651480761e606e4495f5dfac18391d06e444de08ed5dd7e8a2e3d0906db446a99ae1c7b45460632ecd736a06bc8efb557ffe004f15cdcd601a412d8952aeba131e2e9e08cd5984b7504537805b69863e84915045c8c842f3155ff192ef00a1006bb 0))
(.cut 235610233563
(.win [863367934851,268699505539,0x351c36c3f3f9c98f0e9ac0844c9ce1235aee,0x436ca4cdeb9fd851b8a6e90dbcaee,0xb4a29fd6781f81843e5934e90df6aee,81711093577118,0x27caa17059eef1b8a6e90da3516,496618489975,279794010231,991392772999,281502556935582,58744952935,0x686aa0ada53e,1332496360501,130968001221] 0x10ba69fe48e33c49be982496c23686360db85fc4e14cf514cb5f66a670367ec6ae363a0c0a59809c1a95eaef715fe33448539beda494b3b08b01d03615a9fd1cc1cb91f3876736c390716982459e7900dbb5626de18a48fedc89c5fe26bf91b743cf96d3bcf2095a9a0971508e2c795ac21f96114527c0e648212142126a1868a60c61844ccdea546a6654c1006b0 0)
(.win [4136183346051,3049255678855,1849196614531,2379664921285,1651649136759,3026232068343,293377467445,500523408069,0x432b14d85a53e,0xfdbe7a0b4d59e,0x6b5186be8d59e,4821281726637374,880671644989214,60471442463854] 0x3a3b57e6c55a7fea07513d70877256e059518e81072bcc674a3bbc0eabcfea03ffbe0d99e12f53db0fd5a3bea7f7c588fb9b9d7043dab2433fb55602eb40719f172bff50824b3ca3a6b08dcbbe039676abe293966f82daeac64fba655ed5efb177d72033744710d972f76ca1a33e94c89b8081eaba6e36f575ccb09201aa648206209e2389f07d8b130bfe8a4c1360b2ac22198b0a002a60429299609a0a41de067b08002d9e89074208510309223e0181a0814a240c003a40a1f064b1ba5d648c08c12073e 0x5b0c1928beb0731b39c05921090e59707946478829f633247b6159b2364ffbd1d462dd094a4c78bb61cfa29339a65499927f4c7e4f58c62f53344e11badb48bdb6745540f78498c931ccff58a7a10c60e84290841d06d418209)))
(.cut 235610232539
(.win [285870207875,0x71839485c086f53e,37075342914974,0x74ea9da8f4c9b90ced53e,18154011817374,0x6fbe7f6cd59e,89339250935,2831738999,90441855879,119485352055,0x4a6fdf7ec8086611055a0d73f1aa8fed6544997c8c90da3516] 0x239bb127cd518fc484a3692b6d807a7713e44cdab62783be49b6c0fbb3895c5479c85bbf724c68de0da41fcd8d6ff1f1a226f673e0eb15b7dcdea96a2b8879cd6bf54f4d86a97f34ff158fe06561c7ec38683b12c6768aff27c42041a053eebd3a50276c57f28417d55e4dc8325840317dfc26e1f1db61acd72f17b4361fa1c92072048c4223a10e4c9bc52a9f6207af1447c0c80e05ba 0)
(.win [572812217402,2459043967875,854644044679,393427078195,829817164746,3018798450807,48593753187646,0x54cc37f6cd59e,0x6d05c7f65a53e,287803952655422,0x55df692ecd59e,806317197677982] 0x4be72b31419fb9c3abdf072a358c8efb7e4987787c737654351f4d4f17c428958ebd40cd5eb33e93c7208abe6c629c4b3a34c4dafbdedcfb4f4f77b92edc5ff57c29ea99aaf2c34c6e989ef92961d00288841c173028486fa15e3e55b0f38181e40866b09590a605d42071ff06921a08743f48567f8f109ca4c318840c3a39a048e397a205e7aa10e3198f550e0920615809827cd2518a88c1e3a09cb88a1407a2c80f0270d40832cc81324a28470e1b1796a931be050c46003cf021d1300c32f5df09f5a34c120741 0x25e9ff8c75c624957321752157dde994a565b9c0510df287db18bdf0a1906a8c5f0741ef8c23289227074a2d9462c4c2710d3a159cdab949d08b220ffa3740d22e729bea3c1b272aaaa56524ba1061432b9bdf57bdf184a2fa5220f84a2e8c6107c1e14cbe0eac9ef7d24d7bc1c20b))) (by decide +kernel)
theorem c137 : Covers s137 := fork s137 255209618285 (by decide +kernel) c138 c139
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c140 : Covers s140 := w s140 (.win [3662127903619,3804653734963,1130357928833,0x354c754e001390cf2381,0x4e105ffd4d59e,0xedda204086c435,575676140597,950323260240846,0xa0bd5c5933ce,0x9c8c8140e53e,0xcaa1b1b8da53e,5297559841908030] 0xf3a34ac33023f365a880c3d9a3a5625ab4d0ed87ec868370ddc0f554d77fb2db94cc3c4ad29b06ab9f0eca93adbfb61e3f96c8b9074d8d9958214a5aaf3556f1e3fe1074d48399fcce7fc3cc13454363584600a0639accb77b94113e11412000140044e0eac8732000386815d1080005608c87ad9a77a0019282025a2c4c1750103c7c0089a221fb3e196000102188a6d5478013e82014887990fa6e8a206594ef031401801398638c814094a7a182b3210d65e0823b6097e1609587030234ea3d07ae0034e8424c14083e 0x1f0ba504be0f9ba4f7d4323a1b2f5ddec4cdb5a85b4d7d74e8568e52dce9aca4f7c6138362d7c2407b1e814e9dac55895d0bf083e0f7c631745f2890eed8ba50856138c56e3da1d08ae8f742b37b1a23ad28e8398a655979b01c209) (by decide +kernel)
theorem c136 : Covers s136 := fork s136 254975260523 (by decide +kernel) c137 c140
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c141 : Covers s141 := w s141 (.cut 373321292635
(.cut 375468767083
(.cut 254974736237
(.cut 373351176923
(.win [4533913727875,1583351935879,7019115366519,4562852812187,0xa1f3c7f6cd59e,511235664491,0x807a96cacc9b90cf2ac5,0x64ec57f65a53e,0xb1457475a53e] 0xc12b9769e5e9f8d3a11c78746305fd1ca4d0cb37254f5a2b45c1fe882b41d902b28661ff4341c1951cd4a36eac3ec8ffb0f6ca676a1ea241fac682d3fda71862b164a6a75341251293bfb549d57ebe7a7c89c98e7095e8158841cb3355f325d7b098d2d5492d7670329e5a3b2202e4b534ca3263eb851cc7826db31e03828c8f5b06b7c50dad6ac838cb6cf26617116542c3f13a691526fa9bc3460bf3cb4cfb38eab7e06da6feb0d959ff16a2554bf76139e2a881307b9 0x113a9d9df9e09ec3e57e048c5b54c49bcfbee3d2ece3217a38237627955a2bdac99178fc6d39050b2912b353897976f75885b79e7a3c684f7744f32ed8bc30db6acbaef8ea79ccdf4e69a05988e3158a2ebc32dd2cb22ccad4a789d982267281a49bae77c16289)
(.win [0xba5d98658c87e,0x9253988b0c87e,0x44b0988d0cc7e,1761738830723,5636332492187,485561231567470,6255609750846,779933264491,0x63cb4bfacc9b90cf2ac5,292850515105182,0x65e7e7f65a53e,598544838347902] 0x2ef715548495eb3047ccc8e3612def0bb609eb2dec92b630ee91510dffff19058e6529e0817135e2da182c4603101564f9b22ab9e89f19af7aa443fafea4feaa5dac06bf1f91a7765570787e415f6de2edbb352078ba8cafacd45ad01f1a9b120df3df4eb0bb82cdce8a1e87a7ea144578e69f5156f974d02a1bb40fd91c7c84c4f7fe43334532842c12a326e6af52b248587b8508f15a2b83f4d66914b244fcb884a1699e4bc591225bec29bcc27048430c67b91197fd247b00228383d2941a0a052ad6d88bd013481307c1 0x560d76a0bb1dc75caf39869ef9c1d26c1af8ca209326b30d20c0d7f19c8061c4d4d94a8f447f553d2d17c1ee9c20e6c6310b99927a572b3a928b225c93e936b9cd8b6959b17f47be2d74def7ba3288616a5b5d19b93a9a9d40e9a8e8dcd76c9297d2c12ac66d332cf53e549501c20b))
(.win [4589745943427,2609526420359,989634794907,0x450638f81fd990cf2ac5,3843343566967,0x1ec3985f71496ee4d435,0x731349800ae435,0x60fc15e24d59e,0x441515e1da53e,694312927339838] 0xe74578cbd2a015991594f20ad856f4b8fde15e99389d6947061a6ecb026ea4622094da137b4bfd34f47d58f08678ce5ac2d1b029e4aeeae5dad26687ea81abd62db9246062105b250ca4af184d8c33575466f1b8a4dd35c99fe6e79ba641118c6cdfc43098f544faf81146e96b04b8121ad23874733e82e2717161cd10152a0f7409a82020722c0b0adfd91156198b499e5821dc424d3d841b2e18b160259d0b012e460c8f300481000097189dd1e240a2d6050d147053dc80804200037e8010c0a481470ff0a78a2465e28a810a115658d710806cfe096534092800204fcf03071878b0b2e025539620c14074b 0xce24325d2565fe2591c92c923941e102))
(.win [1532977820547,0x6d12ed200959e,1656264379443,0x26ed417c00ae435,0x2eb98e803d11ac5,0x690fce99a5790cf2ac5,0xadf163cdcd59e,0x7477e3cd5a53e,444300712007070,0x72cab6498cc7e,0x555963255a53e,775881178821582] 0x53c9bfc4057cf013c6da5e82b6d18b14e14b6589e5038f594a8349ec156a9f3fa873cb3a4900b1c8008e7e81c009a8f73ef2575fc5c8893ccf0f6c11f1b55fd4bcac2513303e68e7030e9b4b100d7178a0af767c56dc1f6646de66962d4eb7a8254d73799947029a93b1f1dc357511fa3485e7b259a5b9b1fab5f8d429bf7f8d4b84e027e8ecd1c2f0a82e24fa9e96c754ba1495b1358fb8c589c22d54f66ffabb26c72e2e6bd65a2391b53fdf68ed0be0e91572989438df348dc10064eeeda549fd6c233f1201116e3655aed2a47624e56d09263201a8f484f0080f1820ca0180812074b 0x1d836325ba718b6156cb84a41e96d12c9cdd285b704ba4cb4a566315446e52531556ad91b475863a6e7c59183293bb014205))
(.win [685768859765886,421691182131,805035334775758,0x97f8692933ce,0xe291b8da53e,598251056715166,0x4e88e1683c0ec408ed53e,915825549034549] 0xb98306cd760d2f60ac4158f489eed2ba51306dde9b0f711adbe3417139e793beb23140f4d2fbdf54da2b79e8e713835ee7662b0b5d2fdc5c2e9161e6f6a28955d9d65ed96ba0f32a419c7b1855c6ab7e3e4b04616eb37e91cb530ea70806a50080890509b53409cde301152e18980d30f01291080a8c1c7458611b903668c20f6483944c468a58408d9ac0b908003f50487b0c3fa460843c0885d108e5084a01000c1006b9 0)) (by decide +kernel)
theorem c135 : Covers s135 := fork s135 238059632493 (by decide +kernel) c136 c141
def s143 := a s142 373321291483
def s144 := b s142 373321291483
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c143 : Covers s143 := w s143 (.cut 252823657181
(.cut 252823657179
(.cut 254941181805
(.win [0xdfa60a9107c5f1d6240c734cd816876,1161887049852,804589458581,0x12f70023c0a57715863a2161311e9586,0x117305d6f4856ee8d478,1718361338760,0x1c59b8ebdfd990cf2ac5,0x716f505ffd990cf2a85,0x79f35e1da53e,0x3a7cdb56c7ffd990ced53e,0x39f642160d59e,0x1474adc171496ee8d435,640845431490814] 0x5f6c85fd7ae60ced02edfdf74060e95143312a33c37df1ad71a4cab1cc61ce3703f59beebb6629c014a57bbcf5e606dbdb1281ea150b13c36c5eab76dd72583750ceca6101ab9edc1fdd1a5081ae4f9e1089fca228fe33b1f55bfdfe76e27624e46d0c6efe3bbe1d4571760387603909222d459e3315b3de8e9d79e157bbefca606d7c7715919327245a8a70fa892cf81734307ffe79edc0ae7de5c900e0cf2480b605e7c660e5247bef7cd7c16a05b4fb4066d3de2b4373ab22201959f252cc549219138243d5c4a722c37175748120746 0)
(.cut 235610233563
(.win [0xd90bc5346d33c8,739731992532382,9476835693982,848037229447,0x176d3633cc9b90cf2ac5,782681665025342,0x1e32fcf4c76eed2ed955296877,0x97e4dca1cb848b842ef87d6b96876,462894188663,0x6c6bf2ea33ed84388b70250f71213671634afe] 0x27bd9b630975fda59ec51d25dde61849b0d9112aa383283ae825a94105c85ae1550e5f79692df7221c830456852dca1e50b2dc3f80872812c0b407870c4e5f8e1ca106563dfb7c5ebcb8f03099292e267133240817ba815f383a0041ad6b249ed549ea9797d8b66ac1594cff954e799c1d565eb7b6f4a55d4e1924162ee86ec2af9d1ac937d8635c4058501c21a606fa486568c13e2ac0c1106b4 0)
(.cut 252823656155
(.win [0x1a4c349b57d33c8,2221478589319,427098428565,0xb5ef16cb2ad4f092b8db6e96876,0x1bc9428bbdfbb228d478,0x33464df152c7b228d435,891319193490846,0x214ea91b6d1e9d90ced53e,0x1cc9406e5e9d90cf2ac5,36170613167902,598677301343550] 0x296de6990819b8e61973f196b89059d722b1ed4796b1a958ec8ad5c6a27c4e530ecc54fbf4a12ae11fa32a3b4509fd76b050d00633715801b853210a2f32356984a2759750793431a009df871c7b9d98ecdfc4c9694b5b467109259003af4fabd23b20b22004c48bd350e82a04af3c0179a7707412dacb05ac2577e9c1528f24f46fff6492f37a7c017615b8a0cfdbc43a685c1db302a3db312ca48a244e8b50ac00bfc4c0e72802b47bb3361f8cd70a2c42083298463600b4c12073e 0)
(.win [98326033676973000,1408675178612,1977381106567,0x144f79366f85fcd5e742534172016876,0x1bd4154bd59b90cf2388,0x4653dd3492c7b228d435,0x75f4d9f1dfbb228d478,0x87c658ada53e,593420261840286,0x4836f05e04fda9ea5678d5d811e9586,300276831381,0x788a9ac968fe,0x30bdb0fb6d1e9d90ced53e] 0x27f56f75d9409cc8bb0516da24e3e66b70be7de1d43ca982e85aa4249f42af6b3c6ab8c363880879ef32a7441ec8f1e830c089dd43fda86106a7289461057a91d5b8d4f47915e5c09a38b98c42985002ae92025704b7d0e09b804869ca16408863e8413e304ccada0d900acd91821ce201490020be42856cf8a8186707190454961139f4108b6f025738a26e344415e83a42c08424a3c8f5190669d94d29de80890840cecd0067f020c110739 0))))
(.cut 375200332523
(.cut 375200332635
(.win [0x6580d6d4d0bfc9088d478,0xd0da146a4d59e,57940456806273,24472690152597,0xa3411bf3458b53b,0x1a77c01bfecc49078953b,0x6e2ff5acdcc9b90cf2ac5,32988307207048,0x17b69f65346d33c8,0x17931dfe49a06be8848dbb593480c60cfb167287b,0x2c8021527ecc49088d435,0x10b62f558089990cf2388,0x43341d8678cc7e,406533834853502,0x4d95898661687e,0x9ccec988b9687e,7781897523506078] 0x2db105fc548f62cdfb2019e9e5387ed5eab3dff2f3374dd52d103bd31bd151b8f761610d7aad72977b21473705f31434098f446ef4b20800d7c3fbc9355baba0443e5f70a0678492948c1cf2569222d5a199f1ad2f2d0102aa4af37e556c417d602cf8202956e5e5f3189f129e9509d3437d4744fa7ad0a813b22359f5841a570f10e70c3681e78121325a57c83d272203b154a8f3647ba6a0a650340bf34d8badd5176b590267230ffe16b59f14369e07afd3f7d178cced662608c9a8db522861258b1148a2aea10e8c4202a568063161b8aa81a1089b6ed1760101c648f9094ae72407a9dbc7a4ba100d7e010a180a41 0)
(.win [0x3f86b8661687e,889073371237502,0xf07c4084bbcdf760562b39719d6b6163287b,0x9e14af0bfc9088d478,1202009446273,291216872597,0x1e8f3553ecc49088d435,0x7dcc65346d33c8,0x4386d35912b8e,0x45c5646a4d59e,318505268498] 0x79a697199ac951e975d455e4dbe89329aac447927d8f6e5456dfea3978f4085b900d7c5ad12faa9f232dc3adcd8f6fb6d0c9e4b476f249083ef0699eeabbdacdcf9deee9da5d4592a38bf7545fbfbc04dfdaa5826660bf450cea10e927f6a010d5293d6d875998f1d018b8182c2b8ca3a88ce36199d17085d896c00032f894fa8e858f50d2080045d7086bbe2c2a24340b721bb10076d9087480c4cb404b1b1dd8521a10113f101160217de2873b181dcb83c8c0ca1106bf 0x53dbb6e25357414101))
(.win [0x801a1eccd2b9e,0x443617a51496ee8d435,3222619330433,4581035922581,0x63d45d16b4856ee8d478,0x393744b35d33c8,0xdb652a160d59e,0x26cabe7451687e,0xaf8d0de1da53e,0x4bb9be145ed790cf2388] 0x341328e2a247db6015693400a75ff3fa4e7dc0b110a9e05e20cc2d619fd91663fa5f3a0130b09baacb1f1bdd5f4390826140b027bb339b8af78a30e7599f8712a8b2f2388fa81f075133c82c10fc74555916d6ad3eca0867f08292401639800eba48f5c2884f18bd4be614409e46174230eee46002cd2127cecc141740d06f612effbc174dc54c694008fa82125b01c7d5ce1e65ece208b1056acb25718022514865b621e364e08d4061d66d05453e79a4228a56494815e481a598412ec105a30458c08bae30bc80ac8640208f91ca130841 0x10cb6a98da6a3b14792666a88834210b4d4eacf0b2ac758616e9cf820a618996e6b1b064c10b54d373aa451a2b3a18e61786aaa0b2d618666681a285)))
(.cut 390262609627
(.cut 375468766939
(.win [0x2330288294856ee8d478,906373404557,0xc787f8e5ba80507c8cfea4928abd0cea6027458c01ae959b,0x2d531091d1496ee8d4b5,2160179046525,0x8215e63eef6873ac6cae8e10eee74926138cf089978a6452a6b,0x43e8906d9ed790cf2388,0x6eaf9a57fd990cf2a85,0x5447876b4cc7e,0x4f66aeccd2b9e] 0x5e92851c6d25f9eebfded140ff03e381bce190bb64caba30d3e848925f4839883517fa454e766fa758cf12f03245e8f33154de5e163987cc75325dd536a61a1b0fdf4f59796b7584f056a7685b1e82a7b666ef470d1ba210c028bb49f5c8962f4b9762df9dee8b3a38a1fdff314a8fff646a203a10716340ad2c3d511804780683fac614594b42072a81066a7dc0d02059e41ebe2a0de6fad205030a7f00033e5c70760611038a80705e0002e01c03762272d8a2179f0646f8a05afb6210a100a3008c19cf4042d0ce5cc140741 0x191c2b8d63d2b2c8921da679796a8787702e92a4aaba2fe4a5421821e2221e2661e022184)
(.win [288756936567038,381356431468670,308960424192126,39626112067710,753438039526526,295491408022654,1772463876221,0x444b26ccd2b9e,0x168f7c4dd4856ee8d478,782285903287710,0x4c5385029562c7706c979b,0x5855609eda8450c4dc455602364113e2166959b,0x196528d7d1496ee8d4b5] 0x190d99b5bb804dae1c131633d17dca77d499277e3285d23614189ac63f8a7fbbf5c383d323c52ba250d9f4047288591f457f836138314707c7bf26e0980f7dc69c4073c585882dac65160cb2bcf996a9bb3b4057ebb3f42b7d33c784de3126475921ef2a3d8dbdd3fcdb1fab9edb4751375990902d0d96e03530ea93c8b49a24b352d6d075e0aa273742b771179301ca14cd18ce368380fb49f52fe54f5101108104841a59532cc44dd805c370062d78c81307ba 0))
(.win [523760025561214,729918493517950,485826875673726,396766471572606,0x743244d8bc00ad8fe,339042109516030,0x310276a5efea9cdf7b1f14989cea1362166959b,197074146453,528545722477470,0x7b8f799e0d64d48d4b5] 0x297c2d83411e313bc2c1306b36f28a944c0c52f8407fdddfa18e23f6755e911b298bbc6a5f523be3276e6a12b0ff3d4027ed92c1fcc393ed159033cf032d574d60b06cd9ce0a4105a43eddfa1223516d06a05f3f638b0bb0b65611cc2d59f422629f9480b017c3834faa18369f7ae9695184492237ae90f9c9dbc307e93a7b2f8a41cdaac9dff1b826e20bac47a0b9753846e01c4d219a8912664a1576a1e17c1c070a865802a868c475108893e113188253330591500811073f 0))) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c144 : Covers s144 := w s144 (.cut 373321292507
(.cut 375468768107
(.cut 373321284459
(.cut 252823657179
(.cut 373082741467
(.win [6873020969864,0x9c692e93387,0x7ea3770041513c8,0xb33e3c35f59b90cf2388,6149043700856,0xa72b798c877,0x6826420ada53e,0xfc65877800ae435,0x16afa25c652c7b21cd512,8377311745300,376614479991,0x11f9c766e1e9d90cf2ac2,0x52aa2352800ae438,1112813415012,0x27050feebde9d90cf2ac5,0xd97aebf48d59e,3916603905140,0x711ee6bc4978e,9528608161044366] 0x1a2e9a300739c5d2d39f0ddcf319e45fca2e8a48ec77d5491adba7b40c1b42c6d0b6ff461ac00b0fcc42fb140d97eaefe47028beb8a948cf4ae5c01ef79354edbde3e4e4431a3e0e879fcff481fc70152590dd0312c9f14a31e5db63ef2526b03010ad9ec426a3c1a6e1cbe13781a1f926b90ec7c16fa502398d008df71a93591517005f2006f07622225a0c50c1cf04a44e7aa9f0995aba2fecbcb4cf86276ecb610b63b985a134c9d2018f9c03090c20584941814572f12e1ad0f8378894304799e24c1508b9 0x97965d8b0a229e75d161a8418281)
(.win [1350036711548,221156787320,79022182906016712,320463464572,617515028370846,493097667057054,0xf08a6621dfbb224d478,0x62d0e64800ae438,0x2b35ba9d52c7b21cd512,0xcddc37e12c7b224d475,0x28204ed71e9d90cf2ac5,551191893268,0xb57d91efe9d90cf2ac2,0xb9ccebc4978e,708828394198926] 0xbca29a1ffffdb4c5b61965c093e2818b163a40b8feaff30c078b51736d00d071f891f66bdebfd8f1b5ef83176539661ac63e348ae55756b1950f5f764fc59f13eb81bfac2d8f4cddb87260fb0cf408a7108a240e115ee2fbae1a34ac541f0d59a65b296b3d54eeaacf095f0b0b85d71f78bc9442d0a350c14e5a255ca63a361b65a86b64c9a82458464e0d13a062551117170a9cb21392a24ac07a9b0935e22215d99deecefd250403fce2c2e10a5f48c17fc65381410fc0182e9e8c9710e50844f681102ba8d5c0809e7030a440e0208a120746 0x603c444cd334c3b48419868aa877888b601d8e95bb5ba826951fe61e2662661dde01e184))
(.win [0x2224bbb4086c438,440430570084,0x2735b0fecc9b90cf2ac2,445881046292,0x1d652f61ecc49084d435,538811618420,947286287111582,0xc746358d2b8e,0x928647659687e] 0x2f18965d721194974d935d216953ddfb68cf5c0994cb3fdfb40e5ed8044f2fc9ac0b1ce86808269b324d6afb138f75ef35a93142597def0c8360c5da436303402b7c70b1040d794012ae8f14a40d834e6020e50274ea848ed1189f1605a11002c9885cb820dce00a86081f4da51ab8914462158fe38a12802820108d00830f042b1f82182ec891fa03c995047f6ae3aa303ae1259096e8039100ce89589e503c956d2621150d7884a2163c749572069ea821ec280845b804c1106bf 0xb2514da6c939016101))
(.cut 254941182829
(.win [2165519991928,0x27107fb4086c438,656776418420,2208590255125,0x2ab43ce6cc9b90cf2ac5,2179807392648,3363334296859,579943137897198,0xff8198658c8fe,629565347386782,916251805590846,0x608757f6cd59e] 0x2d20db682b3ca20139f9d079a89bf7dce47a8fac6d2d48240e30df858c2c720a54c23992c407eeb6a0c2fa7f291e38d121d30e2924401ff3780a79e30cf2f0a07b64276941345141f5011933bb1786b9932e1c1b448be4bdac5d4872944bef0cd21e7f00ce5ccd501968a9d4bc24624c9529dd1b4d5a5a9135ce5f4d576a8a9a9a67d18341f4c04a9c60f1e9bc4ab959a9b2ee1ddfef3fd4971f51e3f6ca711a7da5d42f639403ea889281a1e94f4a7dd5fbea033bd237a1fc0c4e274411e0ad2271455e176b12cdd4883b45f2318903d16579c48438c02f2d1c14364221f24a05c1b800ae60c2edba023fce34c1307cd 0xbdbee38aad328adb4c2d508a3da4a089d8a3ada86d7c12282)
(.win [0x4a44f46a4d59e,0xde8a05346d33c8,3583535256859,889980269447,1778727072648,409155191928,2609853286519,713542559651102,700003461861,0x3c92a7475a53e,68367206647,0x79f637803e8c8f6,0x25e861d8cc9b90cf2a85,0x484fd8d0d2b9e,0x30b6099f089990cf2388,0x36075b43ecc49084d435,99995614351639608] 0xe85a0e333ce480e664e6422c2f170d2ed74ab7e18a357c19427a7894e0c9671a3b2607c60464e0ed4b3abbd7914c533b2864d3c6bc2e28d1dd8e13ae9a7f612e56ef00748191b1f87a0cf6c8746a27304f5db4913aecdce936c1a067a0ac36ae0c67f6b2b16d49e0b1e945690cb318dbea8c83fc0fbbddba94e57fefb07fcc6ba59627910c1d3a0b44f0c2a4528922151beea8a79952b84c76c219d95bc1aec7313201dc73473d107f5daca6630d8664568c137a4d243e46530110937a1e9bd4f742e694a6d61b9f888a833d1578cda8a626644a88120748 0)))
(.win [0xcf63cc0d51e,45384852362526,68677547697470] 0x45baf734e63536e32adf67ba4d84bbdb58c1a6559a1792945c33d8ba77249cf948b659e91c69b7dab5b64e822130e94f6762569071e999705d454938d0abc870b24b7802440a3c4c50610252823a86e103208f618026684b7600a0d0527 0))
(.cut 373351176923
(.cut 235610232539
(.win [0xc1cbd4b35d33c8,0x923dc624f59e,0x6115dd8c922fd990ced53e,303925330761118,399071327111,0x442554be3503102c90d6d495,65638287607,158790699127,234319571063,0x15609d10f2d7635999f737448f6,349603414993982,0xd33400c44ee3e9003bec9c82c7b387c3bce426ec97e0e12368e6] 0x1d694fdcecd0806b56e99843db8d900e49635cf9d3b0210c2f85e1dd98a2f4b56ccadf32eb155a4e50e534df0351f95a4ec8b282efad837c6f7ac35f696e380e15a316f645b56db31038ad74c2cf9932ece6ee4fbe0b3e28e67992c418cc78ee47a8d2eee04e9ed79247fdffec51fab103f0d0420863467d41978e073baa017f11228621cc0f0630 0)
(.win [0x200eefa4086c438,4027130890359,0x2979eecb35d33c8,0x66d8e6354d47e,0x8193a24086c435,0xbd130daa922fd990ced53e,5256942765528478,0x3afd95365a53e,0x93cd635cec3e,0x40ba0de1da53e] 0x2cb11e816e3a3880cf3b164694b7a73e661123541c006f8db5139dc4320c42ccef0a0cd2195ca8531f9f0c73c2ea289d572d2765bc9ac7edacd9c05fec0c45a3c3e61aef8e470e6257d27eae83bde08f98ec5b76d3cc11b21d0a978a227a7841914dc9b36f52623be98900a50b71706103701c2d71309fd6ee66d93a4271686bd7d6aa91b83723c20e313d97f4bfb54638ca1e9644aae5cc5cf8c973df06448d49fad7a187ee09425e7588917ad64f47d0c5e58fa297652ef8354f33d382d316d6d4e7632c24eb6b98b9487878288130743 0x21f07db951dac3833e80ba1e716234e7496c754168c94ded835b0b56a995a422e8bdd08560c748a11663eec83a0f4ca7561ab5d28c2707c1ce7c6042f83dce935b384e300aecd93a25cd6b17fd3d3b517c62f83def7ce5066cc5b194a118bdae840b930a3a527ce6f82d730803a2d6be0e74a73ab41a20c))
(.win [292656462743678,747775356618878,548627080860798,930935182513566,0xa8f63cd5a53e,72680094795482165,87482270084416568,0x490e63cdcd59e,0x3fc7b6240c87e] 0xe81921bf4b65f14bc4fd1ca6b535da2486e9c2caeb91a69823b4e531868e3305ac59aa57b5eb9d931c51e35ce754d4c4e58d01ba07b9e82ba13d8ccbab9e2fd3a2b1a819e030ed0c63b199cf26d056ff9912d8054e14def58dd08d426d411847958773e1c5fc6a9e69390c17ecd63d3a9c5ab41fca61da5125ce8f7be656ae279d67b043abfb3df3123996de9c0750d4ddebc9e0437dc0b572761bada127ec0830ea290f4705fa9b0acd2adb5a58dad775b57cdc087702301e9f042290b0721f62a4d5de4aa08259c714a1d8cc4f031a700810064c 0x986e2a61b74e95dcc3a6e21d59deeb563a226221e222625c18183))) (by decide +kernel)
theorem c142 : Covers s142 := fork s142 373321291483 (by decide +kernel) c143 c144
theorem c134 : Covers s134 := fork s134 373350652763 (by decide +kernel) c135 c142
theorem c108 : Covers s108 := fork s108 373354838875 (by decide +kernel) c109 c134
theorem c2 : Covers s2 := fork s2 237794933595 (by decide +kernel) c3 c108
def s146 := a s145 255210141421
def s155 := b s145 255210141421
def s147 := a s146 373321292507
def s148 := b s146 373321292507
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c147 : Covers s147 := w s147 (.cut 238030272237
(.win [0x16c637df800b2388,0x4ee90ce838d13c8,0x1e120f4838593c8,1459885773706,0x9ff2d60388d478,48744943900062,0x3b8922c1c6c3e,404572181386,0x3ba3118852b8e] 0x28851f69e0437dd28932b124fced148bffac79dfd2e51ac764d11a89de1a07c81b642b672daa05bff0fe75ba871d4e174c8e67d49adaaa4e19f93a688a883429e0df3fccf93d611b864fe9a7196380a7918cee5c7d069d2c5690418f864ef60a6b0f009525d9ea85282837e9599bec776cec783b9ff6d75f06151b08a778cdf134e1f18a69e3579f39a550860e05fd2260476b0a84d43897704099c4296b00084b04c25304057351ac3eb7d41c76088427341d2f64c8fb9405b870612a4e7410f08505aa8c130741 0x9c6949a92aba73a7ba21d6e0c5ef571f273e3615b7124e77cae5c0f198413a2fb5a32b20d2448359f0852908d14992a30cee8be316c6327423207997c8c65d8cbddcc98e249d56b5cd6d28e94c18208)
(.win [936271895931790,303785595710350,0x8c8668f800b2388,0x32ed6a4838d13c8,580741305292,820752487306,439894231061454] 0x26847b1719fb3267f4967d8dadcc09deb77beebdccc8858e9b1b8425bf2858d67ce140cb283b1354f5cdc1ca757c30e2ca135547bacafe5e22a06a9ff3bb60d65fc7904c823944cb3e10593145892addc94e6d5b195f667e13a00abd737693f8b1456a378c0a83ce721dc71c6302840a0ad8e72125e3bc044a26013774402790064dc99bde383313022d7854c0b14a5d20d280e6a08d06b1f15ec0171480070428a72be186a2028f02371808c12073a 0x1fd4860aea89da964a681624856ebefbb33f53a6c0ecb5e2569a659e95969d4780e283)) (by decide +kernel)
def s149 := a s148 254970608475
def s152 := b s148 254970608475
def s150 := a s149 373321292509
def s151 := b s149 373321292509
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c150 : Covers s150 := w s150 (.cut 252823133019
(.cut 373321283309
(.cut 254971066093
(.cut 373086411611
(.win [149423985608,93166316481,72326108609,154771467137,170474083276] 0x5cd3f634367351d55e689061b62964201be63f628726632b888741ac4ef3e8e1ab44c6a9b4b988d613ec4601695223ff17d1f690c615b3673125db8458ca8a5bf1e41d120bb7bdca3ac41e22edeb43670531ce0e0f5b4738117e724b7ac1cbcb08475cb380aed21fa37ca0f0527 0)
(.cut 253062134509
(.win [1716971639756,988931216833,480120721862,85635539187608521,0xe1c0c56cd47e,0x2443e4b57d2d36,506004580662,357338236025,388427185990206,360226016314,74089406709285946] 0xaf8108889d4215ad5b4f2ea791af5873036e17322ae7b5dd925572609abfdafefa78fc0e706e1c05a66a27d57740a4159c1433837a6f1bd5eac236a48077fd779f1c785a573fa6e4dc9e795b9e45743e7b73b57b649a3f3f9968eb6045a71a425c2387bd295f034862bf0220dc0d6820b099b913e1181084af5269c273168cc1106aa 0)
(.cut 390262086363
(.win [1366939456961,0x436a023680d5c6,1845949371340,0x1ae29e2367d2bc9,0xb4f496368d2d36,378154530952318,245342192761,546052820026,433542430780478,0xb7896d4086c43a] 0xaff1c6cc010f33e3c099a2e141e0ef806ecd5dd317a6f9791f5dfd28a215136e26ac1ef44055ac0606af0af42111555a5bc70aa151414f51dbcc1ee956adabef393f883cc34ad972f3373a6fc9c5f1b4883f740a155af49451af4e314f6576ff481c6a44794da14b1b21decb444420245f30d5dab594b88006ca007500a7b82592453a11e5038ea0185a76a30dd205a7531a8ca94c110732 0)
(.win [0xb34de236791bca,740163064780,18764671521742,0x2d06779aa5088cbad718cc79,89561549882,0xc48e2367d2bc9,290898127753,0x60396368d2d36,689290925505,473669118849,374512905276,270886333494] 0x2ff1b123e4a29a9036d57881223dc492d7a5e4f9e6e8f69b2fa1fca6dd676a69e7da391e6050c16e83dbcc67a640c0e1f66c5d097b9cfcef60bdf2190e9bbf2f6d185cf98d591febd4b565ceccb2a3b14b5eaa364d2e06d094d565b6aa77766c6600321114aa04130245652edb2e299d8109eeebc481add362af5b665877e4069aec487f3849e62c134082e4824b4430b1080d05064590e1423d01537208c100637 0))))
(.win [0x2a698b203ed13c8,168734299084,738926078851,1205998195660,71373605606350,122286320521,358789228854,582910028673] 0x30929ec0dc244e5f237fbdd794a25f3bb2ff863b0a3164d06ea6847b198a57f60790181974d404f18f9c667aaf535cbfe269a9d10ba195d4b68cc7c5daa04dd2c66a6ea4573ef37e7ae668d894cdddb33b0e8dd75bdf710697bab804a1519b29ab30c08183050f6620fd908a61001d2c0043c54e404401ddc005fe00a4b10bfe121312c74c1206ac 0))
(.win [3315875517388,4365718197194,7070213739468,0x56196d20493ce,1181536562057,3404081474433,5005885625441,0x783b58cc92b9e,0x17d27a8324d2d36,0x2e5aca9c086d0c6,5125138073834622,0xa6e90ea0493ce] 0xade50228f2202d1281212ca685b4fb50170c48eef22f79ec0415a0f37a8947358b043a37f5f67adf9bfbf6d5c0673f60c8ddf7b5610e60d16a04d9bdf5eaa898bacf335d42def3ab880c603268a04c3b50288af48b7fa50027dca043a7848a037946ee5a1e80829054f401a2e1a3a321475812b57705b294de893d421c25de65c363a039866086e2530b07544426c444bed894642c701f59f4439d2c1b2f2080aea60a0cbc08c87022466e017abe58b098604666807886a3831e1600e0cc600ca77c09fcad012d1e5022ff1a1cc1307c0 0x112c9ca37a45a962e507829edd2964ad2c21dfaa34201d084230845ee842007e3063e945c60c4de0e69c583e118be107be30813a84e50841ee7421184420206))
(.cut 373321283309
(.cut 255205947117
(.cut 373321291485
(.win [479725169409,409024670779,0x40e33b0408cc79,0x26d2c5345d1bca,0x1eff2cb04134086c439,0x8a843174d2ce,215169700810,158728770758] 0x26efa24921612be11569f394fe92364956da4f2e4b66496280f05d32844054ab07c1afdfa897ffc9ac0c13fcaeb74811a45de2de8583b15c09524d2abb1955df22510507b28973b70f147d8c6a20f9506deec4a6e366590dc90ffe103ce9816b9210f48f298ec8402ebe00ce9403e66777ebcf3d634e231c7246c0f05ad 0)
(.win [8953826574915014,135189810234,2780875897,216428233849,201851458754,0x14a025304134086c439,0x740865345d1bca,557136030779,0x4f317346d2d36,332975385362,66951654164,60346936374,26905661221438] 0x2a3dd34f98ceb8044dbbb5d97c70aa7b5af8ed6d39b41ae446bf844df18e780bb8fa7d875b4ef1e50105c00aacb243be42f3363d02502150616ae249f0f26d93e8dddd21c3de7c56d6e8e014c7a9aa307453e104885382d05fdc8135827987c2e2b82f1f383940b550146b781f80024e62835ae54c3803e89e08e541068fa960d0c38c0013ea04c1005b1 0))
(.cut 254970608347
(.win [3453853707137,1372535204745,858758108609,0xfc73d53460d5c6,3871895000008,2042287410234,2227072713849,2738174110779,0x6d922f40872836] 0x187fb942d4d980bdf137c417609391b3107fd363282cc9ca7e075748b1bfc90c8ff47837b014075044a57df82b84d6f9035001b2f398cab89f25d8e6c02e9c719adf749a017572f2bef746298bcab1fc8ae9551cb9ceda698c62be7fbf6c4ba33f7ad53618c0dd27ba803a6f119e548b0a04e729103d3da05b8778aeb094b045d92041af924e1f20815d4a1bbf36892bb5216cac5bbf5a83a54411fb093c4dd4cb2c8260ca130735 0)
(.cut 373053372269
(.win [2357846414280,2378381470593,746171995082,226586053690,0x842839b570d5c6,6275482840280374,1344690269243,0xa47ca840872836,231985943499,628477288043646,509098672319550,241531409606] 0x1ac58b02e6ffb56a9df48ce329166bef174d262fe4b7b7ace8272a1a88b48f117ea2139398a49ff83fedd60166eb3814fb9fa858a5c91f966becd5a8ba4c380d2a38bd405ae1fbf2f2b22204446be6dae26655a112690c612a01d750c0104483874053d66c048506250903a817d660f2600dfb0a5bd0805e42ad0885db462e201fd0902faa671fc09595b86e1c195769e27a4b0eb70930a57ec404e820efe1077a8408d24845e9096cc800581821958705a2087106e15cb820c7430c120740 0x56fb92ab0ad58f558759e662e25ed5dc16182)
(.win [267548153281,0xb1e0b9b570d5c6,1800104121288,2003371371393,506112298105,259340446601,212975817674,323459448099966,525230459962,1594242444347,0xae78fe4d2b3e,47889831110] 0x16a47ba974dc9f008f775f7a698862fddedfd82f3ae85da4582173f168ed3f61146a0327f805a21e564d6dbe4c9376f88552972f41cc200a81cede158bdf4cca547a5b1f8e08c4e481f27cd4f8830b705700751869077e46fb16bea0f56f1ecbb58d57cd032480ff1d23de25cf91c40a792b5d579ce1235a497c1395e99d17301a0be4a07a8b1c0664c35c1e0ae222410f64b05f2d244d200108237844418013b486678809d4c9ab34c415323019d10a130739 0))))
(.win [8151463433162,9098402802561,8441373469577,0x7aac93250d47e,0xd5c0608d461,7001409360843,2272197946683,2155127295034,5164053113915,0x2d994a9c086d0c6,1284136800971,7176723692317758,0x4677da419338e,8075576976659150,556669789330126] 0x1fb759dcc11e21c2aa0a800775fad025911f9dcb9ef817b7e14aaf2b6e9f2d8ec3854310de7b983a524017a1cebf736c87ecb725374580c430478f02be682a542f9ee4ff16fc31484dcb3191bdab4bf80c59628324ffe4c3e713e6c14c005a7f8d62fa604981245b0b3944db8ef9284a7d5b237222e743d2db4978c0e3d20a0848a1ee19030dafa530bdb7ed093bd0f06230713740981cd959407e5a1095d9f0a3fa070f2c1022d07250dbd60496382dd406c0b8402759e431c1ee8110f46010f5110a1507b9 0x26670a42954bd7064e30002aced73c50fd3f61b683d773e1083a1284a2e8440cb95d1b199a51aaa737826b0e5ba1094e6e7ce2e068eb4b659d54be3893984cf8cdcf93e4e842517bc1a0f735b2a4e125ae8f70836709463083def73df1c802e11841f0842317c200649ba1273a70846ab7c42420b))) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c151 : Covers s151 := w s151 (.cut 252823657307
(.cut 255205955309
(.cut 252823133019
(.win [0x4a98aa160d59e,0x760bd771cd46e,0x58c46250cd4ee,293612394960286,225238897760,38601545104,348873364426,6471572001740,0xc287e6364ec3e,0x660f3db35d2d36,2364236704649] 0x45d0442c59ba2a5dce1afc7987c02602e07a9e402fe3b8affac20592c068777729c7364971e7c2b4f75972d07ea7aeee10118beb0e1405c459d91df52f32e288e76d511072f592044a7e0442285c5f1ca9e29ef29a7472a1d6d14456d1440123c997e304e79002bae23c4575498fb710199fcd273a1d2ff70411db67b0e5c0049ce0c1388ac673ae9294c6006a2124220582c5ba781893ac8344bf801255bdafed72443eb80406e1c4a3a7024ca47cc130837 0)
(.cut 373317097197
(.win [410360272066,363290533352558,67797569819886,292502180810,0x8ee95a24d59e,81860272385086,0x3fd937346d2d36,323933490234,555876651979,6764440473,225444965138,359348644745,192861490298,0x92539470d47e] 0x622188a3a545cae2ae55032267a16bb3507517c2d1c59d08bce1001d59e8f04f8e9dd6e84033bbd62d37d146f0965f4fbd91866d19c1bc032fc83652004bbc04ad071b12180320874258293c1c562c5cb3e10267e34e0201d553100c1142088b3e81d8fe8ad0080c8016202887a0030a580a4294dec14af940cd9f2a428460390015589836ac0d1e200531e044eb56c260007c4a1b3d09f16207c9a540520831ad85d640c896891d850de60143c50a4105446e41cc100643 0)
(.win [0x5eaa9470d47e,509427582030958,0x675c02b30d46e,325165565033,354808760685982,439302820810,258239442235,0x93c2f674ec3e,726270251979,423573924745,74789983175,688202280397886,21733364257486] 0x2c7bf3795ed3c3e435acd487302261943c33880b7c6ccc0cc1ab0da1939363fbd4f00ee9bd434390881e40c63123a529e1ad8b8e0d41858fc9ea6bc1cf94d89c888f17fc72432c5aec8b70662bb84d31dfe85a219913533c2e956df7dadaa6604f1d17c52a05d8b758e9ead2c5be9166032d57a969eb7c4e34efcf8414b0d1d50b6f7799b1ab0f543f1fa21506195e13896ab126427267c969823348a982060c160000e00a110738 0x24f6f35958d45fd4da40e201)))
(.win [833493472200,233288569802,25503247946862,15251068000,263437468793,0x276fe51a55bd9502d2a8930c42135b26fc92b99,325450376992158,324326709849150,70187541560,66563663160,0xdd793250d47e] 0x2b52ce02642843ffba4c24bae883ecdb2d1dfb496571749b8d75b17d4a7a747702281b81fc4ad547baf8526642aef00e3e6ea2cf03dfbe9940c09fab6c5c59c5ae8b558e4621225e46099d637973feb58ed0132dc5394924c80eb8c943ab9cc9b08c6eee22e4031424fa12d2158d01b913e4191787c4854e43dc5063d4418084190870c2e085240859e000b65401a211898fc15e79b1e07458902874c1106b8 0))
(.win [0xc72514d4d4ee,250260802682,284870399284334,209700832377,172688223129,0x8dc5bb04d4ee,69613202313,254917809098,0x36cc4eb13d2d36,322015630283,0x5c040144ec3e,203934714938] 0xb58db983c4ecdccc04a349b5b6d276e3dd73d869025bb58590b0128ecb5cf3e4694b6320cf435444104e95b9b781ceb5131e88218c01c507eda5e50dc1a36f65324a9cb6a22533ab42b9ca52e3ecdd38f4100c0e060fe114b0204804043c81210107785865f21c52a65dc206031c4084b3899a046080b2d09bd7f08148d4800029e8155dca5bec433416040403478400ff906a9e0826320461ce1c2eca1c225884259034b6d04c31e034c1005be 0)) (by decide +kernel)
theorem c149 : Covers s149 := fork s149 373321292509 (by decide +kernel) c150 c151
def s153 := a s152 373321291485
def s154 := b s152 373321291485
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c153 : Covers s153 := w s153 (.cut 390262086491
(.cut 390262536925
(.cut 373321284317
(.cut 252823590637
(.cut 375233886939
(.cut 375200791261
(.win [0xeface12b81,0x5f8a6fab2794bb0c426214933c75f12b89,1219475346378,1321411613644,1663098235649,217152277562,1692759020833,932033513182526,885600958623038,312108176609,130508466881,0x7a899f694ec3e] 0x723ee20ad8c86d11edb3a7765c137fe6ade8b8ec9571f8819d99197e57e5a66f3825b660492e2542fac2f8835b78ca34be0171b2106b72e1e44200b8c053f63b564985187646aa0e004bb222bbc98511a98894bd845fea4a2593c7178b42a1621925c1c19c923483dc088de0b49c3341369b96fb5213b2002c172646fb0d2d81ebb6d679d10776a43ca41fbe65a0a668db1e361604811aa5119386108512cd3c8045589211b68cc1106b8 0)
(.win [612601244545,0xfe9c051615e232fda1490cc74512b89,1372584219594,1132860871628,1738234997505,513444965436,2198868907297,946348976057662,653307315541310,0x66edff694ec3e,38702127065918] 0xf0ebaf55fa667b86e6d200fc617667b163d190adbcbfbebd36312faee0d43b988f67c415b198a78f4cf5ea1d094713306a1f23471a8c8f804b4840dc482c071007e9a01e3b10461a6081d1b14585802fb1a55c45194a9840bce197eb8e0e6620fdba995bda00765963b72505f1a61abeb0c36a8e02888832e09d17c6985f2104d16d9d5b9b4114678b1e3e07ca40cf482248e40758040b374742aa41d0c8f70c120735 0xa07e6e52d735c37294812201))
(.win [598895301578,717401166796,420146916225,46660241691598,60679175394254,162412702465,0x73936be8d59e,646408361249,0x54d044568d53e,0x6f829407d2d3e] 0x17ac6ee08d9751e2b629d455b4b6ff7902df649a727be5df8e8109f6d711d3f9f332c208fdd945d4c5c277344a6b10395a9529bce87d841ecb2c8273527dd2c1aab25728af2489c2e729ce6690e0bef20af44e2cc677a371838abd8e5b5bccd4d4b9d07c7f749f82fddc4b63164c2cdc100f4dd8367ea607b51da6215f9ef83d17fc4db10966da3369543f266e4f24847a4ee3b13403b9aab76cc4a1c107fe85d622f885d04833801c92c3892240bc4005f8587dc244570204bb20059820a1106c2 0))
(.win [69574667137,86718884745,84097700810,0x6497cf5d2d3e,233388708812,232103947009,54178704075582,150890403169,64383669473,57399929810238,91867015883550,0xc4219474ec3e] 0x930156a53c5b2ddbe22491b49ca1fe0de51cef874cf120661603ad723ddd4e9a2149a312a64e20beb4b2a05fe6905680c8eba402a6d81b8bbf5df67c1c71f96ebe8d47ce9c050db43801dedb1baa710d9f78dd41d69819579d15ee5d2a081bce72fc96c841c6e26ad0dc291464c9914a4536efe3eef7dafd9a5b3692948b9ce7c7d7b714137a37caf521db578949953582e160808a604c834573874dc01c500b40c08e61b4e103e1462ee05181ca0f0545 0x18c38e4d1bd4d6f9d43ea45f79f8208628207e17a08016282))
(.win [619415677825,0x92585552b01,0x70638aad12b1e,0x83a2aa160d59e,6413846385610,5919003448268,2925643222074,419186398309,5175828431295854,0xfa84b2c5d2d3e,0xbb10c2140d56e,0xdb35d6364ec3e,0x3ebada500d56e,0xa90b855112b1e] 0x4f33f4dc323d0c9b1c7a0e6009cb8891ccf6ec5327245bf1777ef5037761763ceef0d3ba6b06cd93e7589d67f86c8f01592e534b83f64bcfbe17e5ee16d9179f2162a9643093f1c63c560d6650ca42c2581f81f7a8a55ca9cf84e82f511724179ba29ab7dd73bbf718150e7b13f2b64e1d6bbcad634181808c0f4bdc9e3ab82bcd519e4fbeb535a20034a21dc04bdba12799a9afb15a4129cfed1d8ae313efc9a28e454d57cd7cf0d18f828447aff325a86ddee229d8113bd28b230209d1c9e9c204b4d90a4fcd66172af6cc1c9678156fe62e080b5049059e48f29805e242739808ce3904813084a 0))
(.win [0xe57791513ca,0xf8d63112b81,0xc7b9915138a,20619896099788,0xa99d1112389,0x8e1613254ec3e,30478078913281,0x41031d8cc92b1e,20703344880700,9857051186401,3436746167393,8193691927673,8106724503137598,4829780549931982,0x91bc6d20593ce] 0x1a385b0978b51592be17cb64712447aa9055510d2f1c36ea7aebf2c0204f3854266fd7a079301515e2b59cba9e2ba994301a0ac20cbede60f4b20a608e341288ebe4eb6e04d347abce5194dd654e942064b3273df663d14a3337a07f29e374621edd9c0b0e5d6f58c255865346abe8a32ac97e35f795b3cc4f23aee800471e53963352a7e7273907d28003bd9c54d773840436e7ea228b8be41073b4ab0ea92046fec301cc11ee31a7ba6c001066395b5415c2159a665bd49600f2a9360b7dad7cd64f401025f608b727824a1609ba 0x76565b00b22dcbb5f8ad9cacf742129be2e7c1cf1279ea714394f6d2b18e0020d57ce2e9ae8a75d8d3befb230941ef9416e74625d0e7c2119422f8be0f790dbe0f842308be107c022207))
(.cut 252823582445
(.win [0x84f93254ec3e,33817269431358,2719558724734,0xbc18ec4a1c71709e0d66438,7386459184,0x1cd67e4e9b000a0e2e149e0de6837,37497154497,0x489f7832412bc9,84608625537,93419766601022] 0x5ada9ef72e3a755207aa57d48844e569fd9bc429e0ba8ef447dd62416b8c9d918d9dd2cce049414ebd7016bec3b7f40885b6e8111c90a6bb9a0f52ee13075ab8dfe805c06c39a40ad2ad40020e47031fc6a17801e9e251a8329c947a6645b6f00cca1b9de5f408f803043fb357885c05420d984236783828cace8411000f0ef9104213a8a6790c38b0294882168a0c4c0725a0842d09cc0e05bb 0)
(.win [0x262711b2446c3e,5173742218113,1851953320906,5259607249866,2269907325834,0xe9635a419338e,4473175463137,1810833654905,395104015457,0x3edb58cc92b1e,0xa12cb112b01,0xe9f313254ec3e] 0x88bda4227f09b938610b28f212f040dda1757a235f389ac14a70c116acd61b014ab3a80de08f9109a404e2ea855db2cfac98c734d7d178701637cdd16cf93e2c720e9d45a2b9123babd63e6d45869434df128c8657864a87e8fa69188fdde3f23a251c29abcd93a0b5be9baf69b2599c7c1f69ddbabc3a0b525ea0f7721df4e6988fc2e3d485a4863eefcb304bf5cb16cd6ca1cfc707bda38114f17d8a34bf6302bda9f16032afd320fe4d886ba1e1018e048c0596899a1a51ff0382141421c59ef9381224601d32805f258a14083f 0x219aedc14bcbcecd4d234d2050db8ea7a47a399c5097210c833cf03755a8bcf4f1b2e1bb97de86082282179f79f8009ebef353c11410b4ecefbc001649dd71f7a16e79a67a1fd8d0c4fbf03f03f14513f002a37275ea8df8d791b8dd842904f03cfbaf40fbf25efba8179e7a089f7e189e7a185f0336e3b04b1452cab32e40c099896095875e95b9aa761881e28c))) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c154 : Covers s154 := w s154 (.cut 390262086491
(.cut 373321292635
(.win [2068053300172,0xaf2f46803d513c8,2359146130307,0xff21112b89,1309580530570,372178996282,0x6836d0bc00ae438,0x668522f800ad4c2,0x31271d003c92b12,375251026105758,0x6819f008d4ee,90697684019,546668576560254] 0x3ef9a76271eac0f18f734464e9da0b04b196f494fab38c50e1c559f6a4942fd471b656270ca76c93e3e59eb68eff6cdb9a8ae15c1657c230d5d6d4e4e0d830a5806a83fe1039c85d3ec0c2f6a301758a0d403e0602b330296e1000b4021a21c51401c08c400439943af078205260c20bc01498c30a690a051d288e34434e994021ae96411aac1aa8d4c5a2dc15a2804267388ee21809c120bb9920b3663a9fb2207a002012180116ac022118a6412840030aae24bc0079a618dcd05089051740aa140ae4090840107d251f159be024f5228c1307c5 0x3eba7a66fa688689195ee65dda1e6262687ea997778798889121de2a1ee1e2dda01b5db854654db7ca0f6aea199d9aea2a41c186)
(.cut 375233886939
(.cut 238059697883
(.win [0x7d0cc6534612bc9,508770980810,1457732004745,4214045348812,0xfcba7c6c3c,4604718793849,0x2ab9b4b4086c439,0x6da28766d2d3e,0xcf4fe3203f92b12,0xa62ff6a800ad4c2,8350209188097086,0x3c9ab5a10d4ee,1157577380746,0x462b25a24d59e] 0x3e111356aa1445d3f6ac0081bea14b51d78cf24ce073eadb5abcd52fff54e822af38203df6934f458977857d1bb47c442aa8708cdce106e0ef541669ae98efe0cf061d059a5dce2d662637fdf04cbc23581d8965ab281f0935c6d87c2f8fd825ceeed999d39a43ce6d667135a08da8061de6b12948af5bb98c34ec9c280643a17d182c5b00d64c608bb9fb6439580e0beb084a2928873681c2801bc36a284712d8a84111b4f1258b6009a80591fc68052b46224897e103fb890c839d98e112650e110b0cbf7e61025c4222a1212eb8866a020df95501264c1a49f3ca130846 0x8215787bbeb752437fc12201)
(.win [0xa26b6534612bc9,331823524745,91962020810,407714468812,123367113849,0x67c05a24d59e,149633700746,8507656986084409,0x17223aa03f92b12,0x20a4a518640730e92af0af2ce59915b2a501dec25cf1afec3e,0x3213d7a800ad4c2,816943925095486] 0x749004d1eca6f6e53b132ae9a2d78c2b74b05961810a1c26f91b2370d8ab195590549c2c8dd458acb9574f61c3d2d81dbd7cc00a370d50de15af5392d8483d27b366aa2380cb8750639cff7df8e09d8fd711efcda99c602f46d37ec36d680735e5ab545f0a0b8f8081faaa287b480a87c3907fd5e0ffeb57021e27f4426f2a3d2a9d3b0c08e2ffa7dba39fa11cf71d5210dda47bd8d096109eac71122e17d5c7cc05bceef2a14c4383a58bd9590bb83ecc944531a0c0127e31c5a46320092b0081006c7 0))
(.win [0xf2fc1113cc,883208004621438,322247724160414,319920608202,288697708522814,464657607740,0x5308b83c00ad4c2,0xed2c74b3512bc9,966951512969,0x3751d7e83e12b12,0x7220d6364ec3e,0x5af461e4d59e] 0x1984fd86121db9b7559db815b34cb6e3bb8bac0df517d2c858bb862cfefababd66ffda5d40a88ef77eceddeff6fccce3e17fcd1271220323379eca6164ff002010a6a94e402aaa7885edeea414e2060c50d534001fd034eb21b8aa9afaf925e69b2f56d4463d4229d18393be77536f38142e7506c621c26767b730a9dd8affa57c4b946423053588bc62a1d6d49618433ac2f86e56ad22744b273f7d41ae6452a7a8906f5d2d3437693d84411f233f715460398ce0f04f4067d339643d2a3d325d480a448372d0437d008110745 0x1d38b2d1d25bbec5372632e726b2b064e9085c52ecdc183a10967727175fc394c4b59695e3260d8e7d2508c9cb8bdde539f0946118bdb07bc14206)))
(.cut 238029822811
(.win [0x643a11b2446c3e,8936636126154,0xb1d710513ca,0xa8d29112b89,0x3ce531d003c92b12,0x3b87e22f800ad4c2,4584403600225166,0x2be8313250d47e,0x5a6a9b2446c3e] 0x236ed3d67d2ead1c9bfea86768628f40788b787df8033ab7681debcdb3703c96fbf4c659f0abf1beb37b900f896e14310d749fe8f8991d091635d452d26935b1d9a911a7864f03148e9c7abfc607d7fe4f119de50fa907e38c7a9c03b0aaa997dde69cf91c3dc3245d2f994350f76c19717ef1149ea032917be872a59f76dd3d726a06a3354b76c04a4a0d48b454672a3013c3127f600300110175afc3e51440194c6146c9609111d13a9e2309bd41387bd6c032f180f185adef5b624b3690329d3478400efc8145812906caa000ed7984740a246a1aabc425f0044611baca150941 0x9aebea23a2214a7eea4ade3074daf745f38b61514e9829b6b19d434c3c603fabec2dc8bbd77f535b3d8ddf5745ae9460f8188e873f2c4e59409f180c41d14da968d126a34c6933573645af8be93844a637aacf73a8ea2837d1fff17b631ac63431a36a09d0e8d5ecc3e0934a62a9c22abcbe4925d57341c20c)
(.win [571375375117374,0xd9f9e2446c3e,525614525321,334756156362,300933256138,0x3ac01d003c92b12,0xc8e22f800ad4c2,91907212409,443073965380734,850133786094654,0xe1aefc1cd59e] 0x56435338c8fb7f8a0c43dfe49f7827bf1d8cda4a3587eeecfd9549389b7161a245452928646d202210ad211002d52f75cf50c7590633bb423f0149f44ea599a6f6f31c7f1a4835fdea11927747a09151511d1ddaa4c00851956cf29b02bc818d9cded9a242bcb93d617cee7abac545278033ae611f808e94d49f2a618b493431806b385ae209ac205631c20171013c12a84e086342122e148e61048b855bd002438353ce703c3004904a360094ea192698706888b041024f0280f0625fa0ca91828e2b8932c9129282a0408a10064a 0))) (by decide +kernel)
theorem c152 : Covers s152 := fork s152 373321291485 (by decide +kernel) c153 c154
theorem c148 : Covers s148 := fork s148 254970608475 (by decide +kernel) c149 c152
theorem c146 : Covers s146 := fork s146 373321292507 (by decide +kernel) c147 c148
def s156 := a s155 254971067117
def s157 := b s155 254971067117
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c156 : Covers s156 := w s156 (.cut 237794941787
(.cut 254971066093
(.cut 373321292509
(.cut 373086403419
(.cut 375469225709
(.win [11381582785,22812824525,11381582721] 0x8dda4c67ece81d9a2f62dfe9383db992408d214a611938048318bbb68b88411ece1cfa42779293ac68bf47682c5c402ded1f17e80798579f9b717ce257bac4c9388c7cfb8342911c0263ff4c0b0322 0)
(.cut 373321284317
(.win [87819365313,0x1c9fcccb0c53ec96afe0da13cd,32847768449,0x6659a24f6d53ec96afe0da13cc] 0x186df9b8e6a1fe2f56c5535af24cde2932ef7b5d847ca635e203d3ceec03615b65c7af9a352eb626e4ba50ff0d8dca07ff2133556868bec8c951b5ee31a31ee013436dc13fa9011c3bf20c0e049d 0)
(.win [0x18662c534692bc9,1622751128513,0xa6a42b20d56e,44064559387966,533653620593614,408240573944782,335800188065182,0x38e5af3dd13ce,0x5e925a00d5ee] 0x25754d0699ffadeab96a268a63895638e27168501d445e3214986db4019b925517d03851580c6f4d7000b34fa520c02dee1a77b5b24665c72fb73feb8d4e8903d81683626405619e65d9d065b49cbe179e31242ac2ffa4cd5bc018ff0a015ad044834e85bd16f1fc12c6480a03660002f492639350009e3974f9a23d42a108f8401983843ac013080a261004d914a1750a013b56c94421480842a868840091f6700060402a8ca360a04b8a420c1207b9 0)))
(.win [513750735328206,429534865593294,212727301065,115989883841,69005288329,0x6e793248d47e,299587697431614,48319753269,47111791669,335838522241,42322108951486] 0x4740be320eee29612aeb00d249ecc64723d62740941afa0d2c28ff29ebaf18cb8b410c6e126a632fa3c019f24d84f6024be5f1159f10ed2e00cc8f960552305ae0030d264a8721292f850f9d43db639f1b22d4500034e00112fbb213591657914e80048f8c1c9531aecbe9bfeb85123c0530871a80087608c1006ab 0))
(.cut 392644376301
(.win [0x86793248d47e,282788369357,0xfc9c904d4ee,91370866136174,99204017049,4833209405,35032196157] 0x1f140dede36e9401eedbbb9c18d2206f9104943d811bbc77f796f0bb62b4e094ace7b187c770a9048980a21d2bdf2af41520974200376cd27526ebbd0e5268748213608be8a1d478599821839dda63dba0decd412a190079f10f20d1680354883c3a094c09f8811462558d03cb20c991890dfa642770b056e96a0214b2043e021a0c2d5482042205b966b658cf68929c38c0e053b 0)
(.cut 373086402267
(.win [760263759965129] 0x623ae3ea209e6f5f7834aff6ea2a07fa0a978612632005552f1c077550e5856bbc3d039f0b183accafc3c4e8eba73e40143a5f5bcd1bcb1140c0e3bde854409c16ca0a039f 0)
(.win [5230086463230926,2294975630281,1625311224713,1141824351289,0xc65be6358d43e,2157790178201,0x8a6b4a520d59e,6475865503896526,810756129913,1338199821433,0x62e652508d46e] 0x29bfce07f54ec81f0cb6c57a8cb170768407e278e664a030f3a01970675d07e34a1a5f8f08ec69a9b244e3a8ebfe269493b0d0f66021439bffa7cbf1743c4f1cbeb003dc1efa43e0509044df239737ca7f9c585e3b989b41117a5aa658e4992b0fe0166f04f52f9893eaf14c7b4fb150d4fda17d33ab24f6c44ec4c2b2a333b7ca22fe37dea8efd51223b248c7814a6a2e180f3c2801600006b040b15081b34785342e0610b0132f21a195fe5c0f1e11b5d0050b2ccb04a712dfc1155fc209f6d02af4d202fcef382fbce021ba80184101a9c02a68c60554580038313830a012042024d841edfa1ca14084a 0x1bb9997858de7238248a673dd9a68de7de71f7a09d98814282))))
(.cut 373321292509
(.win [0x399b15b452bce,94529467528078,0x4dca0e9212b9e,0xb2514dcd4fe,0x55dc9693113ce,714451778874270,4593306012029902] 0x243267747b0c3dc1c9f536c6a58e1bbfd0f44de1ea3a8e05d89e80e4daec907e5a80243c605f4dd526adfa4b5495959a5ff245386910a0691cfef1f6ec349309e0eb177cf4ae8387e1623661f5fa404ccbcfa3e05f400e3452b962dc5f8825a0789c8d30d8000a80803773970926da6e682de8a1273f52b32fe9befafb0712337b1cd38ba9a194c398921fc731588f82fe5190f006a5cc119de44c622880260a1fe412be50860da5f0c6820cc3d1010531692b74181420094cc28c5408a130740 0xb2ea62d9e195f5a73996889a98a67987005aa61da21aa9e5c1c183)
(.win [25602630537,304717310857,235129613203,0x8f260ef0d46e,297646474345,231631801465,0x75cd56d8d59e,81193937817,318746253136846,341402272732110,0x3aafe5c6113ce] 0xf3b5f3deabc8c7450968269cadb6d6b414a5686eeeb022a743506ce965292d13b5b77e592d4221462dff22b7fa34d1c7ddbbe3331e8ad923cd61d143ee792be03e6c5f98d6e745c894210d2cb8b33a60af5c5cfc5b4d8c0b580219d8e55925ae8ede66d9bb57a17c8dec65653899025bf1e1c57d7e20735680c00a76032de8613a73ee5b92f42f5b3f15ffa8c0242d536856e02eb39773f74241093279a47dc1fe8502fc78073c1659a8ab30ff30e4a27274594ac5cac8c63cefd16b5cc8b357597c022c8053b2519eb04810064c 0x121a2565da626e1bae64d1df1ea6695ace5276ef55e16410183)))
(.cut 254971066093
(.cut 390501096173
(.cut 373321283309
(.win [0x6cf7832492bc9,1142856356813,160810216329,430209815937,406810213296958,311132569523262,110001187901] 0x78c0b6d1125fec7b1a69ff11fc655efa9e0acdca91f76d01565e389944a6ceb6ea600defa70b80dc052c06c9c3aa0dd70da9dd54e92bf206704027977d1630954b800f76900c449c77788e207d29641b740888698f13c74c10061f 0)
(.win [0x750f7832492bc9,2535633720269,8997889430990,837267565449,0xc54de24dad3e,0x3a8f93248d53e,345553298493,411741068252574,596455836931198] 0x7f135e6fd625bdb225e19c7aac737c2acb1ebbe447f3260090747ea5c1bf01261877c0852af0f81754ee1c1004053aaa0ea58a6f7f696bf3cdc7c73147ce1c9d31cf913ebedb08dcdc883c1949734b2ebf214c5d25b38496c05734cb2e09ebc5b34f76f52add77f9309b8305981001c818529847d3c29c5b2155991e54ce00b7d214cd0c14e6cb86940495255a1a3e40a8906094218977021488a89fbe05a57042ec610c100738 0))
(.cut 373321283309
(.win [5637712355339209,190984229837,36315653181,87149303169,97845061942,19232729410110] 0x42cbeb19cbfa5cae8729e5593f919a3190d33183a159a0536df544b03771540b323f86f3128aaef104b1ff7afc5cf4014c6af299e063b6c210fae84709b0b5b29bb1b8d4451bfb4946300b3b64820cd675c49f4ea0cf026a4d39430d0209970309648413301076b9414109612419a096722feaa419074c0e04b0 0)
(.win [297284670413,0x291f7832492bc9,0xe4e13248d53e,46943725999518,120872823869] 0x3b52e5d6fe98103cce4e29f86be97294edda9a6a6fbc9537e0f705f1d9b494f642b021bf74bde6fab6fbaff4e28157c167bc9c1ff7cc92284c6499388b57346ecaa3fd4c8909ac4353c4198ab2b38f757b3d7d6ec1f6c37ae9f62091d0a3f961ea8599b4385551accbff91a3fa2179cd76c68b2f67fda70023beb706b1456ceb3c97e43e859b13fd16e2548ae94619844e0045708c80e05b9 0)))
(.win [0xe554fc3da53e,0xcce54e2dad3e,0x502d2ceccd59e,470056355288478,346987774950286,0x979be12812bce,990713277501,0x8de43e04d13ce,5437628988855246,0x81de9fad13ce,523794310813086] 0x218b38a780e981fef2fe5304d28a3a70f7ac6bb1562c50bb67279aaa32d9334a101e6f7e95d6f78144ec098fd08d6d78451fb330f69c83a9ebab9a7645394db3f6b82ac35950fef58e901b17202f9385585086251dda41fa4ceb55a5e0363ad6a78bfb1b2ad5333956743a573b6e729f59890648691d36075101f9eafe19f706502de66665338a3f9bb40fcf85bb7577e1ddddb74920319ca7590945e9995794296d7261d9a22e99c8cd9cd76c3a509e592743441de2fee575ca52ff058c4cc6129f736511860ecfe98a28742d29d4cfc4107f008899a0481307c8 0x26ad1ac7420f83a10ac44bd619e21d1409ff9b0b09950b65efca98fb2fba35d094e109b9f093839523992e365b9b8348e899abaddf5bad3564416206))) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c157 : Covers s157 := w s157 (.cut 373321292509
(.win [0x4b94066d85a03a167e7a4144e11f2389,3929314241125,7323382186060702,0x26e62fdb6913ce,0x2390a3b3f52b9e,0x39b2765b6913ce,0xd667652f913ce] 0x1360ad5b459bf423ab0edbf20d4d6b2c5527648d51f6a52d2f75251d43d761c4d13951ba4fc3e9c492e824d82fe3558f1a9b4303a5fd755a208ebbb9938c6b0ffb3c6d1a32555063da7dbd1d218c209c3499cdfc191473ea424f5ddf93af0f8554757c60bf8356f46e282423ee7e7194dccecd62c431a94eb93f597533e64d551c34f8b59a6a607fc9c6cbebe2fc7d1048b575417157f9514a50e9d9b10cf3ca6c77beca129932cf96055e854e0eeb2a3e8df06781e9fe92b44abca6518d829aeb14dbc23f31323a55513d36e6c585015f91ddccd8b404d9b5049ef23ee021a8933f15c880d7197cc1a2c7e0464348679c81708c7 0x4a5327335d529cacda405696b1c6bcd1598665a917ef7bdb28b6515c5920fd072927ee6fd0bac8c5911e515e9eed2d938a7e38939cf849d083e328ca0f08422f845f2739d20cadf081a4d94a926c294d13e104c9d194e4e84d65873e0f946127b62d7848256a8db823710d5740a94263aff0c7d0bbecc3a7420f5c23184daf4d01c20d)
(.win [704292418565006,945304366552014,718830379913,326007597977,230408924051,402323965007262,300480015235,0x97165b6913ce,734958901056622,827733190956142,0x472195b6913ce] 0x9b6ba58c2d18ad707964524f7e9766778ecb867c338e6329d4abc51508196301a56cd0366ce0e7eada7a8aa53841b5bc93d72cba2c3cdce2530b0bc390fd3c88ec59a4fd3727443fba46df6dd236ea14758144ad1f72c5fcbc288d9f9eda12fb32c472ef0e5d92924bba2864c320fd37447c2c2b0bb4b7927a53ae67186bdfb7807e568907732cfdf993668ee03de17f2cde219b02347796a2ef681f96434d11984165feb13939ae8160b8959ef33d7a4319b8ebbd2520d3468f8143e7006d668327a135968b91888960832cd848120747 0x60c211741f8832d191a54c7c9f49428f5c16e714a92a39ef73e135bbc1082db18ca3283e703899b09df15badad4b412205)) (by decide +kernel)
theorem c155 : Covers s155 := fork s155 254971067117 (by decide +kernel) c156 c157
theorem c145 : Covers s145 := fork s145 255210141421 (by decide +kernel) c146 c155
theorem c1 : Covers s1 := fork s1 254941706093 (by decide +kernel) c2 c145
def s159 := a s158 254971066219
def s196 := b s158 254971066219
def s160 := a s159 235912223453
def s193 := b s159 235912223453
def s161 := a s160 255210141421
def s186 := b s160 255210141421
def s162 := a s161 373086411611
def s185 := b s161 373086411611
def s163 := a s162 235882789741
def s178 := b s162 235882789741
def s164 := a s163 255205955309
def s177 := b s163 255205955309
def s165 := a s164 253092092635
def s176 := b s164 253092092635
def s166 := a s165 375468701549
def s167 := b s165 375468701549
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c166 : Covers s166 := w s166 (.cut 390262086491
(.cut 390497425133
(.cut 252823657307
(.cut 253058471661
(.cut 252823133019
(.cut 392380135277
(.win [1801666545761,2577205119100,1619594144828,847227153468,958159971381,0x3aba86204555ac2,1214884385667,0xdccae01d493ce,92275301061,1368753480757,448500242097470,0xa99f20b000aa512,0xbb44aad800b2ac2,938295255198318,0x853d967f12a6e,938086714102894,0xd0f8cafa4d46e,335234114819022] 0x513d8e4897a9193be7494336369a2ffa6132fe7e837d9db2c6feda4b8743fed092300cca48a29ea14e6b2b27a090f42f918a804827487359e6bfa7c457283dde1d3d30cb1efa4e047798c6d02ff09772d49b2f218b3021d89b52ba1c6996ee8a9f9601126b111a532cce1aac00feab1cb62759011dc2e5700e6ca800958062dea2c2793cb6f5eba8852f4cdffb1ff34745f523073b18ce1577ab249468d46f1cbf5f14ab2821bf97ce3e2f87244b398ad3fa756309a40a90a0420606af5048c8081207bd 0x1799389d837e5740dab0651932ac7517ae11832c6eae742145b6109464466e965cfac53a825d5ffbbc20d651af73e7388a727f43a8e775e5774818206)
(.win [1865419680828,3603645099068,1481327547267,0xece6973044dc879,0x5d12333612a6e,0x1f082e58800b2a42,0x7a8139800b2ac2,0x668a1f89600e3586,0x40956b1000aa512,3164072879157,0x86411e604555ac2,1302372883141,0xfbf1e01d493ce,522293996721102,0xcaf4bd55cd46e,0xbd5e0f1ca687bcc879,0xfd3be0c20378e,287846319301950] 0xa18c58bc96594b43c8202a91e7aaf541f77b3f554f2830dd6cde92b97ccb3075d1b340ae54ddf12b079aa1b017cfee195e94aeedf199915e078cfc6a210ad04f368eefda1ed6826a62a03129ddaf9574cfe73b36f556f1b5cc5a38c397347f6254bd0310f59dd37e8e79f476f8577b8584d4a7a0f2d9bb326bb7091eca99e0773cca3607c3bddfdf4d234960406e3c86a4b181162e4216f58305ec051fe0901305425a70d4203f89434c766b0032c486f0910dc4c00c130838 0x1ea42ad1e79b7a086889b82486167e595e76859abda4a4b6158e79ed7669dd45794cac615a38da820a4e65f7d259ab75d765c107656aa80ca86f69a69351d8a3b688414286))
(.win [0x92a79e8896c3e,1500061688888,3851391364156,0x94de9e88ca53e,614617883701,0x22dea5c7c00b2a42,2692401940602,0xbf5c2540d46e,0x5ae0a2265388012d442,2282791441352,3216701952967,1640599164810,469406881667,0x30862e9043d5ac2] 0x1288c3abfeda055666f09580da4bf23278d5e9f28bb56f8dbb194f375a1a924be1029fa4417a03c8fa6b1626ae52bde8367229758520ef65157e12b2d69202b7571b65f83666cd2cbde860f0ca198ff8f836defd40666f0a562c03a31e8568044715630b2c53224f7fa29a85d619f8d41089cab38308f09bfe801f09758502725aeb0eb07a3aad776f343195cbd7374e6136c498c4f78995ab14bcbba14c8e87024ea21c33818162921081fc7042a000475a210c1f00c3a0d242f0d0086ca70a96c005d1d2044f96054a6a00c130840 0x3f448c60f7c1ee8425281cb518ba516ca4b8464e0b5f58b1d0b7aa91cca4ba93e118424f7ca107c01c204))
(.win [75361215544,6522949889084,3571582833608,0xf9fda513cc,2721819728581,2092908979515,2244434533067,0x123cd2e3800b2ac2,0x1a4dc88c800b2a42,1368274061434,2941171832714,2755497334659,0x150c92728c5e14876,0x4f84abd0454d592,2977850481357,0xbafbe7524d46e,412176325858414,5023113080525934,0x7341653d92a6e,824040470455614,374005626147790] 0xf9ae88838cfea437840f7054f03ae6e980c355839ea0748d077ddc01f3951ed855d0da3336ebdf4897154e75a7b71a5b27c0c19a6f39ad7120b535d55aa031fbbaeba558d38c67d246863c0982e7c70449255979de0002324d8e218b88c7c161a81d5ae8f1a2267fcfc92717788ee2a7f7c9e6e4a217f53ce8d1dd45628f7ed1a0a7f9f60cb7776df9dc331f627b4c17d19a8a7075bb02a87aa049a349e834cc8511f0202968a12d520e095cc04c130735 0x8a964f841d174a0f8c2012ac67a5b5914ba16a487c965a6bbaa4cb55ad8f546f945f2741f293df00582475f2b7c9ddf43e47faca0b9498f946117b828ca5e0e63ae964eb6355b6e8d5cf9b60c7ca5013fd755e52fca6b0356a3582a177c2f4825ef8b46cb5d22e8a650846517095b9c5d26930d095b53054a444ca5f7c31142b40d01d14ad32f9d5865481c20e))
(.win [61795831180350,70862840622142,324866174012,148856400957,97663439415934,0x9c22cff6400f0bc9] 0x2e382d3ddfc8aa7612aa488e905cf629699286dc08242ace157a5cd977c7ba4f72c309b9ef52c20ef2bc3ae752810a8efca99bf033fdb5966d303949b4d8658c5a7d51e8d30010afeb51c9eabcc63f447d4bf585c0db2e8a4697a1cb7108a5870263de0f4edf0e90cc1e3018618b202195802c60001e982858388de9f4a22faebe005a63122f0d3c2009be303bc220e00370081b6f17a8605e183399084a200438c0b4d8232c040e2189b0135a007ca00e34d8c0f05c5 0))
(.win [977915941832,1562798003148,923368233669,5442420349643,0xce52b1f905ace,3860745972796,0x170a9b4f800b2ac2,0xe141df54d46e,661435795578,0xf42e18978a,84917842883171602,0x5668e060424d592,178748171579,0xeaefbfc12a6e,5485434599429230,0x4bc01406d687e,0x7eef078a593ce] 0x12983b552130e19292b033c2fcbc6e9f57ff531aa4b04fe28623d92c309ff7a447078003a3cc247b94a43662bc40e3d2258cddee671b2568d93eb740bbd3bce7b0e81f06bcb814acfc51ecfe44c33c25514b774ce6b9da8d6297e0f74f7c8f0d8c2d7b7cd00e5fa64ba11ecc733255123666c280b7f3010302253440d4f5dae41b900422b5df3e11880420f2eb0879f05554e4010c182aeec72b357047a25c119a9224438800329298ac862475883047c7586408236123af530453a69f44e4a0208e010c6b083ca68308201144a524312f3804a1307c3 0x3bedd13752659a1dd32fde165255ff71da575e1a5659f6e9c18183))
(.cut 237794933595
(.win [5220168918072,790931512011,4931202651080,0xc29742f800b2ac2,0x314892cc800b2a42,840183419848,5918342257355,3949278041994,1363727435898,0x39029df54d46e,0x9bf43c0424d592,4779212383218750,792616893967422,0x4d3cfc0696c3e,5369783115895918,0xde10144bcd46e,480815675890382] 0x6a82b8a3d2195dddc499c65ef46e4c578b439132f7286169dc98d8398e3f5256d6c24d2336a8be951e4cc24c888545c3fbb78b4b3226b7fdc4c0b1f45e28f050b0f7246e6afa7da92265c042f927cf64f80499a7fc915673152675f6884872e4b9776958df03cc2148c195b8e5b751037183ac9949e6d26edb4a11ba86cf14117ba294831d3ddb46c8b2abbe854a13d15a5615b4b5483b92efd31ef6f233e5691d5fa456bda2a7ad16f2ade534c59b15081407b8 0xb3db4bbbe335e2418e40beb50f7e9b64c26e7cc02d5e618e16dbeb754105024e29851cf9d2b2628290b1ceac5f1ba9ca6bc93a3d6f755d373e52834189c356545529adf482cbe845b77b253531f0ac83453dd17c62f9b5f074402539ecd29bbc21e1a16a2d41ef845f27c64f84020e5e7a52a4f3e2b39bc242bdf08c9b5b19d16bc1e20d)
(.win [0xa181300686c3e,3072383804472,49200817205,0x787c406d687e,94147790970,0x470390416387512b12,0x535062af12a6e,298619408296558,0x6c505a1800b2a42,609722635208,0x15645dfeb3d4012d442,0x11f45addfa6072c5ac2,0xbb114ecd46e,908287055754] 0x7bd9f375df2bf8620747750d5c30b93c66d88fc23722b359f77ac902b862b9eb668cc5da80cff691a1aa031bcbb295a60d11f9790d686b468507b44e82eb05dc55bc0221805776ffb1700ab341a86ce7c7825ff73360ba7aa5375e24f5d752b6fe88782051585f3086d31c11f2d24956091b3ba4789809a5a7454dcb1f274807a7b844c7b54d88f5fa8f0e2939dbe9eee9a7a5c85b8eb03e1d7475288890a0c2ce94e490a22a021931c477d3462bb82c5483f001516010a77820f4943b4b1c3d2205fc7810ea008120743 0x5e675a5c7db8585e0aa582d666b25556a77ab962722719587e288eae93df9218010283))) (by decide +kernel)
def s168 := a s167 390262086491
def s175 := b s167 390262086491
def s169 := a s168 390497425133
def s174 := b s168 390497425133
def s170 := a s169 254974802779
def s173 := b s169 254974802779
def s171 := a s170 373086410587
def s172 := b s170 373086410587
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c171 : Covers s171 := w s171 (.cut 373321750253
(.cut 237794941787
(.cut 237794933611
(.cut 373052847979
(.cut 238026086125
(.win [555996210232,99195317308,171326378956,0x53d109f55a726ee275f66ced2e838d6876,621222369989,0x38c39b3cbcf512,340851438998,340699428230,0x970ccbe0d46e,297731913995390,0x3802ed9c00b2ac2,0x59c5b28536408daa7daf7bf7cc2212ac167a512,481524279398,149977586370,483593086005,0xc2c61cf0ec3e,556885910590414,42519734834286,0x9ed31afc379e] 0x3c84f5f43e0d873db324aab6fc39bc34a6e24ef77f515f59a93796757b3567ca6d685d76e4e4aa5a05078d1e9128b99bcf989c716e891fb4ba6ed2705ce2b47ac848bdb9d0d2444653d1de4d2212b974ba0083eede92f5437322ab070e5bde21d1b79da1f92d41ee3972ea1907a4150651f4156f3b17b1fc66853690f410a8c04cbf0438f948db044170151af25920d4d37e0e331426fa0e6c7b9a6fc9887b04863047df0c9ddc448b04352c74a1006be 0x15ccfd65fb81a081)
(.cut 235613894379
(.win [109939856328,544331588664,414567961548,0xca2a4e08d47e,7397227418734,0x2364541ad5c1b92b92,0x91fb2e37a72dcab7f3df13eb6b000b2ac2] 0xc5c60622c645f0a8ba250edf801cd0ae61be9f8fb484f930cccdabb68e99f8d687a0dacb037e7113d92fa3e3664ed9251e5126f9f1b954f27f5b6cecfa46ea82f168207b66a2ed0027c8fda6aa86e7cf07feae6f1852c6ddbeb0d9b65acc00bc6caf3cb847379c1c203c65715fca73af06f4e1f7b53900aa9e5a06cc1e79e38376df47d4def753d29ca85d5b0062dcef3e4be774c87e8e42250401a54e09d90cfe085ee10508839ae646b4638d68a0f05c1 0)
(.win [4137662878668,4588604036040,4767489254456,789481908442062,3132216122053,5237948115062,6979352847413,93756726595736642,408876599398,0x6e555d7392a6e,0x264abe99800b2ac2,0x63b3b28800b2a42,4024292157542,1671807199334,2579104830870,0x872b0db04e4d592,0x8ef2d1fc8978e,816109901206,4983599095665774,481470663636894] 0xe405e99e59569478117b75affb8370750a4665677e8c3eb8646efca53bfd19c048c60742365eeed6a406ec1693238e6be03432fc0897d52cb6ed77da02171fa58984147a4a8b8fc9b7e528798d0284c0c77b34e5ac7700adae29b1b6af83d940cf57c9ca5bb6d87eac4c2e3b40c029cbf17f34348ca192b60bbb71a725a91af25945444cf236f3c0c229fc1c010a182042c24c3306134123820bfa5c022410a48b60036e482190d4c019c600ffe10c140834 0xaf642109b9f05bdafbbc4c93a1a5beac73a1395c0940dcd2fe4fad313210025fef12ce52a51520ec2b6ae99341d271e18acc0c0568b89a56c9ab461802f3f535359273612a24157bef2639b17ba129aed1042307c2108421083d4b339b39420f7b971a38380ced9339f13aed7cbe509c2317c2107be318c00d21acb3e51874d4f72c1e20d)))
(.cut 390501087085
(.cut 253062657773
(.win [85553081017397,30431108207564,0x28152b15e5a53e,0x4e924794b593ce,8563888295875534,18707193293884,31883999908808,1276143803077,46856804051046,0xfacc057792a6e,0xc3de5101800b2a42,0xe8c6d416800b2ac2,0x5f17f94d04e4d592,0x120f3f11d000ad442,45944035382662,0xb4180609596,8404653364630,25105373685884,0xea5451fc8978e,5411481606860,0x75784c15ccd46e] 0xe8fbf8e6d39500b2e696472e31c66dddb7cc94df17b45eee0fcd47b8f350b4cd8b3514692e5475223f65f1ce43c9238ef6ab244f08069638a961225003caf80c880cffc6f28cb0fde49dcdbb2fd7a4d7b4cb342f1d258f6b775011b54f4442f903aff58914043df3c079b58e51f23a14f2bf06d56d4c113742504d0c04209c8e24418ba8d4bf4fb04f2cd81b057f8791a374614b5e41c18f200767562974c2002a05ce0425231870072e00c16092f 0x2a6296c7e6bc90bcb6f307d6c02cc532ae3a712a80f995a54edcb215fc11d4f9546b0645b26c6518bd3a1509c1d1745d08c62f11a2b9ea7de705b1338bcf3eb4819727af31a554a4aca5dcf93d91841afab63a1f27c2307c2107c22f2d96422e8be117c20f8c13d73759a338b6969bd4f3ed241cf9364d9361293ca89b4a556b73a918c63132344dcb93a31b562d4c0205c98aec7a3eb0fc1ad0a96b7178c59756aa84e1e77708c610845f18bdf114063ad14c9ee93a556bcb0aaf94e0d745ce8c6ae078f3f35532760ae93cd0036d844b340c95063fc805e72e727be90726558b022216)
(.win [3241565033420,0xc276a5d13c8,0x9cdb468e435,0xaf1a6946c3c,5498640836383854,4995185993852,53770004780158,0x911e77ff4d46e,821519557685,4364000351638,901887071638,150213306470,3639209416090,0x5354f906800b2ac2,0x383aa994800b2a42,0xab173889586,7632563231436,0xecbc24d2c8,823221836485,0x8438857792a6e,0x25af1e95ccd46e,4831767874279310] 0x2d4e3ee028fba1af2a01867e5997d6798f345b1dbd887e2286dc5865c5706847e2fb8aadbc370f6ff9f7b7943758f8f1abd21eaf77ff06606300441475b6e4041f2323f34f3af80e1e0fbadf523f4f8738f90d0b1da930829db8cececc3909245a91d8fd027955769746f49519d6315a7c16ecb166a7e09d04896c342e3882ec4c6382c0fd1414ce48039e029071180d407a2c939d06026185154b4b058efa445a3500cc1408b0 0x3aa2dd55ae6cd2d846b20f67ce7373a30641f09540a3787072b651b77ae71049dc2ed6312f84236a2c2dfd063e8eb41eb34272056126715c66fa31f37341520cbfdb2464af4bed29546be32841f1741f08c1020af84630941f093df200a55ff2726152cf4aaf00df708c210841f08c2110153b58fee9984e6014e40b5ce81a914ce5074a09051bb3547417733a339c417a158a9f244e7a7314f35d741f08464e9c2106c0090487fdccc3dc4bd6b13ae2421083a0e9ba3283804df3836314c29563d901ad4bdad946508bdef84022214))
(.cut 235610232539
(.win [1438573728712,631841023029,0x5a1e8a904e4d512,228197455258,0xb9dce77ca10438b67211544e2b9ba3a9fc75bf90dab506,0x1ed0abecd48baee0d07bc784a9ea0e046d6545bf115eaade443e4669252490de3387,0xbf0503056e5a7bbd254f40235ba98128103add8548b5b38154b83f9c4e4a1afc877,0x108acbf1308a32414703b6a61bff2875825eacdd7f6830ce4e862aa753b616ae877,0xc8524e08d47e,58047218150126,0xbb130a5acebf5d06b68c7b1d11f68e6,0xa7265ed92aee,0xba6ae8a031c80d5bb687bcd60baa04d8e6] 0xd43c25666e810a9164cf81cf679ba2b023b603d027db7ba50d162f93edc461e4c489bba98de919285186a852a322b209172c14a1fedfcdbc0af01dd2c72dac649959c990bbb16fcb74150fb1a864cff87295fe26b05fb7ad82175f8d0eb9348db0393fe5873e47d7c1056a341a25017ae085ba0d9b6583dae2548bd08b82035661d48608489aa44da204260a0c67fa7cc100633 0)
(.win [53302591296460,0xf3455e0d13c8,0xae1bc74e00ec3e,58469483340856,321885747571772,0x9471b650e435,0x8a06ea312866,0xaec82b995800b2ac2,0x6ee8c588d59a,0x902fb7905ac5,22353264794306,74014980594380,0x2b521350c04e4d592,358731459630470,0x8a03c21f000ad442,0x2d4bf7b744d46e,95805413476062318,0x3014e9ecd1cd46e,0x1dffbea9fc8978e] 0x9aa9f3e965a92d999a55a5f9ed3644241dc2888a2c919eae5da53cb46d4bd081a3b20bf8a08c5e1debd43999904537b7bc1d2af72c646f078f32be2f8124956d63529a7eeef1535becb4b1386e48a92ee4719c5b5e29b18ab1da74acaeb49dcde48ffebe5913a10e45cee0e923d054f82d02a861041990d15e84ce481dcf5222c4c95f84c28834553ccd149066c457226977c114a0812f3085932936b871c59f4e37477e800671762b83d75c6112c74fbc8ee08c180a2e 0x73ee1ce5d5eca4a4d6be005d2b26ddd45688c0cedb043298a6508d19463a8e8816cf5ad13a46992abefa806b81a5b55968bce195e047b14bd61736554e5be545deee7568d8ba6d7b9f19104a1c20b9c9759cd2b6b40eb7ece541e7c39e18de215b7cfc2e1164d5aa29f697c9d7ca4f8424d7463279fad845736c2e9a2dd584c2e50e17a31cf7c1d3945f3133127c2107c5f07423202e0f7e9ab5ae8f5b2d6607087ade6b49f57cd8d73424ad5ae8ae136dccabccc3a4fb0835f164d714c2d0102e084eec8c22b6ca91a666b1c62e6c9cf9465273ea0072317ba2f7c6318bde103b6f52f28b2b4cd4dae02bd542b0e9e9ed3be7379faa9d24b741ccaca7273828218))))
(.win [0x3c4ed24049cd512,0x1a24524049cd592,0xafdac6e4065cd593,439259817013,360220534076] 0x428d7aee4531457394ccf914a45a2716a7e5c087b3e74e129631ff2ee634a3d57cd936e8f9130f5280e52f1f6cfcc92188997467bb3f68ff06b3f1f20395a09ce8be831137464bd4ca8f8b55e28c06408ec77f4464232f429b2bbd35ef85e1bcffc47a760d85b653511ac65a332ce2703a813aa2128144bc489634d722904a9bb8458d205b7e3877c05a101853468214fc20cc801e480133c16e6908619204501078d588b0d98050d84534863a78642f82582ac5cf0836f0064e5a0cc0f0645 0))
(.win [6461480035381,6842171069384,0xa1153e8992d3e,921541083977070,0x7b28067f12a6e,0x5555f88ecd46e,0x16e37d9800b2a42,0x8a49bd55cd46e,3356062192588,0x6fdfa380484d512,4089039104118,1518179788902,0x11b42567000ad442,0xea03b09b4e53e] 0x26969e7127e0e57a4e1f16bb0ee53d70a0e35a004fe83fcd170cffe41fa93c9b3d8790a8b6fc419c26bd4c01a3a556986a33c25d91c0203490933c930c224892885195e4fed9e5ac3475dad73e50a01e246bf6db1ebf32ea5e8c8163f4dee09212c97b0e84b21d06895a8ec81c67d54f1c5e4ac2ad24ed8fcb2d812b2c3fa962eafbfa0ab8ecf25310773dfc1a80a18aac9411683c4dc816ebc10969800f738c0768803cb6810531c308977010b19965f1216122490e4a7e02dd85440c13083a 0xadbea5ca5774f12322e8c3031d5d38c31a6a1814202))
(.win [17797295444936,8341463295029,0xcf864e913cc,0x2e3b1cfb90d46e,0x35292075046cd592,0x2d280c57e0d46e,0xa369c2540d46e,0xacb33f895a53e,0x4c40321fc00b2ac2,0xc7da5e52866,5215187462262,0x9e3fd106c3c,7080040487628,0x2c14ac0220d2ce,2716804916540,0x73dd40754978e,431273317766,4520633420583886,809033327672] 0xad99f0389e90552930232f646b3472e9020326d6065c4193d399684564eecdfb1a58903c6fdd908f4799f1fa719c15d3dbc6acba501323f234399f652e495a40781727c2d22ea285da870d64867de3e1d403bd74e6ff94fa7bfc20eb2c07365f961d30852448c9232bd737b331ebfd4cfe9b65d694d9586207dea65fa23382e09687375859ee07fad51860cb3f2cd54013b012c3b3f748d5c920d75a5a382fc10c82928a7db0470b78436c3c70f2b4598cb434b8c7d40a15520b8e0800a160936 0x5e71b96c6638e2515425a6619c5d6bee2ce40b4164f4b65798258d49696daa6a699c4840f3ebc8acad5ac2143ec412a2710829622ae981d4a6233a2e534c96c70c0e2a9bc0b18d29ad9d2a2071d8e3541a287)) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c172 : Covers s172 := w s172 (.win [6346196718536,4092788544460,288529501230030,4559807474748,4514070979637,0x885bfdfd93ce,0x69a48150454d592,0x5d8267524d46e,769352456022638,0xd78ee1e800b2a42,0x8634185800b2ac2,1449495963766,7235708432733294,4532508054,960331027846,1592130065814,679873881101422] 0x112549d93ea262c581b91e4049a5ba28d57c22f9609ce78065802a5fc88594accf80087abdf8dc2d432bf72223057a6bc419c530637153f9b21cb3e70b9d9eb2a6e1dd9915b00a2389ae6d7b19cd747448ede742762ee921a185e986d87782be88611a0500e89e3f80e55290e0ed244b139f0449233edba264c6eaba4cdec5a667829a0555b12d02ab4f2d124f83cf87e004ad7c5195ecc7904915edb40c669c156ef806ae881e0f105334618e6ac29cd01dc62609b29420118095044025b5478456d07781f00277f30a14083f 0xfb6d6a674a496c7ca2d1d9ca2f752503668a8d843b85334c47e59625875162dd28ca729c1ad5ccd3129ca0d84a0d9c9eb88ec6317c9d194aaf5c86c10a55cd63e745be2f08635f28c2b47c9ec7373c6e846109c9f17b9ee07636f0536ec742337d01a20a) (by decide +kernel)
theorem c170 : Covers s170 := fork s170 373086410587 (by decide +kernel) c171 c172
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c173 : Covers s173 := w s173 (.cut 235610232539
(.win [1570149569480,0x14229bda75ebaf113c7,2084074742837,0xb5b2974b431cca498cd85f3e02de094ec52a9390dab506,0x6c35517c07c3ec70d73fa45c877,0x70dcd7ad97b323208d2396c166dc876,0x86c57b9800b2ac2] 0x1d10a31a022217929a8a5807e6fd68c6bccbdd31c9ecd106c45be9903a3542da170726d173298591d018970cd793a00ca627ff0e1fdf0cd94f9941434fc918775bced65aa86d255550ccde62d3a23c8ba62c6ecea53b9c8a45295208c2f0c24c22281340562ae4397541fab696b58b0b5c2921238cd480279da07a7f6404a4ca548c21e4919e491c9101015730754fc108ea82c8d30059ec83484c4c90f058c1106b6 0)
(.win [29127779619784,1135556760524,69738198787128,25811147088949,18220777544389,0x9ea41af292a6e,5539253282934,5699780307046,19565486090342,0x515aefdd0454d512,0x2980cf4e0454d592,44542681716102,0x10c11c795800b2ac2,0x5c65d78270978e,0x4ff14926d4d46e] 0x288d3cec7fef95d86ce6a39ad53652447be70c302b1305820ebf589e09c8c979312976de575d279cd550406055349ddeda669e9832e413d76495f769c4b2701245b281cc4c0341f6bf46dd9ba1c72948375ef339cf9067e98e222926ffbdf679a6f40a76ae42900720b6056e03b520c4d6ef2aec4c1ca2a7ec1accb1131c5370b44eda180f5037597de5126bb2bc8a5a072c020ddc4012a1aa821ccbb05008e106540360000cb6189c4241d3dc29181ed5e004a20c33aace5a0121a081c2f408c1609b5 0x16ef66a3b0d7263cd9b9846426905d9f363a538b40c668fcb16f64c81e6101822a69f10842ec845c61eff57a4da0fe8e3c4c809a056f70b1d043639c580f76eb41b485d6d3bace553355dd8e8aded7d2d30f348ea8892ae68c29289341d5d39266a939d2a4818c5a14d6b36d5b0a39a4f34e32e7393a8e84dee85b77b5f18c5f17c23079578bd94839cf82d34b343b089853ac5fae0e7bca22db3ff1073516754feb228a8c635532ae81974838834631a2db47c12c9c048fa0bb2df16316eb6a21276ba06737d914db64b08318d70782e4c8be52d03912dabace7293dcf63c20216)) (by decide +kernel)
theorem c169 : Covers s169 := fork s169 254974802779 (by decide +kernel) c170 c173
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c174 : Covers s174 := w s174 (.cut 373321283309
(.cut 235613894379
(.win [860296123336,178450623548,851487286328,206238718667,279846676598,0x306df6b780d5c6,0x158497fee37b8692918b52b06cdeb1dd2055cb15a5f4c1e0db2ac2,680513295766] 0x7a29e06bf56c1bb330db611f072ff0188c71ac63084c5020ab90a92374348d84b22f2a20ea0fcdce4e987d05d9086b7128be04a190f64481bb1bad3530aa9e04c32661eb1792511f886406a5275824808db607a880efb523af17fabd764cecb0e5384cc1de79fc7cefd79f88b90cccaec055dfc76e21647c530b995d68cd60df50298e19f13a6fba0f8c7a746bbf49c89e933f918243a49091c319f8121609146b111618616100e2cc01ca10063e 0)
(.win [2003130717128,284459866821,2116391605196,931013094460,0x7c8d66b780d5c6,332289942825582,0x176fa2e0454d592,290432799938,904282073206,0xc1b174c800b2ac2,552440751157,546548262203,82810940500590,0x42173a6d4d46e] 0x7bff938550e3338aea536bf8d99e99451e47ae0d4983d536300e9b53496229152ea6d79f538c0f396db85ead147fd8208137f1081324d967a826ad2013e0ebd181b00e7967ed552f51c6fcca316953769564fb8ae5c0888da662caa17aae20df8f402ae733db94b7e784a5457cfa0920300f234d46f0f34709c4689a616d0e3f16c4642b39a4cc155b73cd38cfa243f7bb96ed1794c8f489972d4accd4645070bdebeb1f9e1defbde60759f32df423d13dc1feb8a3ec778b94d98d5073d66e87e8120743 0x6bec793ab5a691e4f214cf0e6ba9319a491f6c718b9f083a327be1178b8e9f57a696746d272818204))
(.cut 375465039595
(.win [20247247918024,31547492953148,0xa118f101acb,0x8de27379800b2ac2,0x4753ef7b0454d592,4695320342877294,0x1bc807e53da128eb290d69586,0xff9693b9ab38ebcb47c07d8d311e9387,0x834940026d93ce,6229741065622,6428475577747,0x756d92c3f85ace,0x2a4678adf85ace,0x7890e126d4d46e,0x472cfa2f292a6e,0x2397cba7a8d47e] 0x8e717eea42054e2c83ec96fecae4dc857819f15eb54b1a4acbedd07ce41e6d7e097bab2ceef78d4ea9a1542c97deba994d7d5ed1d55af3f947d7b72d0f00676760cf82b69c18d545182df98471fd906643d63e699fc0571e47fddfc9d27abf1eb6d3128f5425c4891270eddd2d8af7d8ea6eebcbcc1669798f6b845c348d19dc0dd0c0ca65b2241a2990b0cdca3346110555c41401ac100f2d902c008c0833360140b3a520eaad20d46cc28cc60354eaa7001fe1e45a87831f720181e86401bfac45085cbc18df2120550440ec1565e305d30e2c16e33420484b24c6366345b52509745475912b0006340606d60305a6581ca160945 0x2b2119cddf93e0a4e4922768f29324824dea01f1f621ee19e5d219fa2aa1605c9f631f22dde122211c605f6dd1e9e5b2120a1a061e0a31fdee2818384)
(.win [745423573960,4259206468556,8431407733451,0x929adc3f85ace,0xcea9a826d93ce,0x7132627a8d47e,0x210c4324800b2ac2,0x1a51f5eb0454d592,1761713678454,2789592034364,829258503558,66439914811,684931470742,4835543268775022] 0x43750a5bc5879b9b2936789f3c9a2845125877a54fe52cd42483c3a1fa40055a233397e31fa01930e918f71930d44238fd9b9b27a04c40ccb1447dc7a8306fc58efa1c7eef2805697ab48b260090e7a2a8c9da3846a1e23b3ad12fe35661077ba0b68254c8f209385355ffcfea5758f7a1504633acce669c8c52c3d9bc0785a4d7a14c1bc748f4816aa261c35efbfb6b9f5bb5a194122cfdc186911e1d00b93a3f1b8ea51b987715764e3f402cb68cff5610a140837 0x4f77c4ec356944c6b466ec458c95173a35907b818202))) (by decide +kernel)
theorem c168 : Covers s168 := fork s168 390497425133 (by decide +kernel) c169 c174
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c175 : Covers s175 := w s175 (.cut 235647458139
(.cut 390233175787
(.win [2350560143479,2108220564533,585800427638,480647079991,0xf15b6d6866,2559094363080,52536382407,337433867208,195721466823,0x7f8d53dc00b2ac2,0x9028b56043cd512,453740647814,0x8495ff698d47e] 0x143b3e3836d6c8e9fba0269663ab0367a4c92832ac0c173a5f8b3135426b6b333121b0fd8b21dbaeefaa36d53cc304906a74403dc3a87b0de905ea815c244c0de20d599270728879317ccc1790ecabe9212f3783e23dabe7cf7cc44871b9d205992dc271f0ad8c400f62ed588a29372b9b60e36c2ec792e27cecdce601547e244c6c506df96da510187ef4a79ec86ac972fd7d6a18114fb8987d444c4fa835cd209757bbf42d04366ac81207b7 0)
(.cut 237757650667
(.cut 235610167021
(.win [0x771698986c3e,981790417976,19774206978686,0x86fc4f388d3ac5,0x142917dc2390cf2a42,0x16305831dc2390cf2ac2,337025472968590] 0xa76098a9ff20c7344f012dbe85fbf59ded2f0557ff5e064a9b060595c61954dd625d9ba0b6afec2b81e2db3c26905993e6f75b2acbb9e37098f93c31a6aeb1c1a39baa6e197d4d34d4f4ebb4f53a469a518aa8f035630ce5b2a2d8eb6aa72840cf1d842b749a511276fb88a5700f6e405377293ad0e4bebbbb51802276a4bf903091c2607d2833c53452e2555401138903f792a580ab81291019c2c13a2c652010f7eccca10063c 0)
(.win [0xc193fa4e438,8810274175347774,5856888112297886,0x494ffc15428b9bc45ee41f4490df378e,377815511381902,0x73735db98b78e,0x15eac3093dc2390cf2a42,0xb5d670e1dc2390cf2ac2,4826582848456,8696206531269,0x12c7f71f2df01171cd512,2398925153333,7673042167190654,0x278033d08d46e334a2d92d1cd8131229586,0xd365157e0d46e,1467757632197,0x2145b2d1dee7af34b39f082b280ba6d6866,0x5cde5f1452a6e] 0x8691650cb2694d16840637329f235055456d4f4253e70f0a73f0f7f0de7aac545401c9458b49ec32bdff0314cf46fe1fd36eb9f0fde7044a14ec3b6ee0dfc071f97b8dd34db43e53a0f44a1a7d3ffff1c582e9349247acf4b7065f33471cd98971b359dd33627620367e35aa6c439eafe935a66491fbfe03314d34654891acd860f07ff70154a8a2eb31f4b5208cd989f513f502cff2d426b37f80b9c2793aaa05baa5b51c6b9e0d99c03bf684a677332a244a8d5a3e50da9d3c7835c66813cdf4ba10a74e36ed6209b76c70881408bd 0x2cf38eda76ec24081))
(.win [68163689014328,48318718699575,88734878458936,0x9ba20796877,79458155436741,32562172728264,55801773134792,0x1fb90399e800b2ac2,0x184b97bd30454d592,0x9a2329f92cd46e,0x13aae901b0454d512,0x5e8cad789586,23095607896166,0x9b403512876,0x21b4e08c3800b2a42,25544526959559,33520805516167,0x6e4c627a0ec3e,0x92a6e126d4d46e] 0x15c366328d1b9bc97953a8410f755c11c2e4c3992c51090fd778931d2255ce589c1100c9c8236b0248dad7fe00eefa255ba6060b4fe945906b84c1cd405702a88829185a4ddc1b7d300ccf23e8dbb7942a2f5979ccb2c8fb208bbc3c53b374827fd8bffd286f1b78b89761208c6a28247c95043ea8c553c8344bd05838ff47b91b633ddd76aa31826db86ac044ad0075ab0606fd5081ed8420c1709a9 0x40da3ceebae52b34cc7440988d5a8d629c97690cb40691373e96ea38ef64739050b176f61aae4d4b2f4685700553183e2ea30d29401001e758424883b4854b2030093b4c393a356b496903b84b35d50dc3f3d3d2600456e3fa4a10d5b876fe81444613a07122d258c3220720ecd45b55e1ad93de70a223849f09420cacdb0a34b7ec9ee8462d8ca517c00a2fd9aa26ef7aed36bdf692c708c1f1841f1842100eadf91a3155cf87d22e880a65c42e9bdb6d320f52c28211)))
(.win [0xb2a3300686c3e,2645554127928,389850967141438,1356963308597,0x85a274588d47e,2092035281864,0x59b1c44bcd46e,0x77cea5e0424d592,0x3dfe79b0424d512,0x41ced31800b2a42,742106146918,966355010770030] 0x3fa81a12cccb327ce5f4a5bea75362956e54b054f55d960fe73860b6a1b7dd899d96b7abd2f9c2ed7889dee9651a9d828290ddc6889ce1d6221d3c54bde09dafd8a54991c5711a0133de2a7b024eaf8b2d81a0d12a833b414a75e11b93010b4f8c42be8b4ac3140ba49ee474f0199c904260110ddf4a885ab0b30df0095a819d98452118802519b498717b0387e01c7362877ae708ec3a0042658526a8604c2bd03139183c34d4a08ae81eaa21498a8770e0b2e107e20811d1fa0cc1207bc 0)) (by decide +kernel)
theorem c167 : Covers s167 := fork s167 390262086491 (by decide +kernel) c168 c175
theorem c165 : Covers s165 := fork s165 375468701549 (by decide +kernel) c166 c167
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c176 : Covers s176 := w s176 (.win [45369425774718,319002829880,183611279457,176437926597,72503583797,33899484104,0xda01c318d46e,96017153924999746] 0x1b93f7417df08b81a7f8735dde036b4e9c16a5da53a02baf5e0c2bfff3e42dd28aca94fe434245b34b4e9dbbeee4faf782f82e4d10d4f618aba154f4cfaa947e170febc72bb3bb40c049006ac0642c00f45cba8703768f744486e8631808c082649e3a1cf0347ca40ca282418e87f78f04ee2e74462d9506901087b111b872611a20332a1016181bbc28900039882a53c2b524dd58a07600309c35871630c00258095f4280c0409f90ec006139082cc41efc875b6103aa47890f0517c60a2c4204c0f054a 0x6f77391b924b414101) (by decide +kernel)
theorem c164 : Covers s164 := fork s164 253092092635 (by decide +kernel) c165 c176
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c177 : Covers s177 := w s177 (.cut 254971074285
(.cut 375469225709
(.cut 252823656155
(.cut 390233175789
(.cut 373086402267
(.win [0x6c4cd4f1f451370fe0d72ac2,99319638135,83862283320,48283346999,7918571988772153,180237702088,0x924fd88978e,0xfab9108978e,0xd8fdac70759fd7511b78ed7479a0b054e0dad506,46838617031,0x20fb6dfcbe7451370fe0d6d57e] 0xde546d70a2801a5151e69ebc34c217387bbdb099ba9e095d87b3b2a182ca55c0cf59e208a00eb28b955da971026b6c91b653fc3c7818886b17569ceae2de7cabe55dde9a25d7f0001f699a0cfda555521cdcf700df4d152288f3db024239470daaae386fcab965746879b953f44bb89f746a6c6d74be0dd04ff8614ea141c04485928308961e0e7ae4c0f0534 0)
(.win [266823871170,73912095688,391497704504,116386769609,8649650752391881,173038725239,80889866295,411237668114,341714965447,105208424550] 0x25993fa1bf37bfcbb411abdd21cca90252c2bc0ecd1cbbfb6e39ca3de59666f81b44d37abddd90a320dc5105ce2fa97ae123bd5cca443329034fdd1c19c6dbe8b91369fcb6b45f394f28b024fe42ef8404f3299fc56e10978f439d3e9c6e10e46e59d3786afb9a293cb4dd1570e008f3b300f1690170509d13c13722aacbfff75b047da16972f9014da2b6620410030c315da58205abe50d05b60e1e2c61b4c05308abd0b2a565608ab8856b2c80f0542 0x6a4e9e95cb4a814101))
(.win [1801574486984,2816093786824,4020376513218,2132892527305,3451644863544,136396723590,3874222543815,1914679907730,3095620801810,0xf810c570d53e,2379663370359] 0x4f9c6016842af8a5f38c5b77e72245c7660090c3907a472a6579f157cd10830b6068c2362089387f6d3784f7756cebbcd67641e6b3542627806b895bf39ac9c7d400de0be0e2db83702064e525cf09f4204a40dfb3ed9d5b8bb505b37818092c5cf7d2a0a09ec606430ca02a40e2504667ee819a1d301d8be442ca9bafa71187986b142da3002fe682b5a18b11c6564a20677e920bf5937849c5b0631acc2057c4c0170a809b8820ca1207b6 0x39d26147c58a8ced49bc53e14ddcdeb77ec7634b76ad50be8a6f5968d816203))
(.win [0xa349bdc0870ac9,2004171166408,2571765355464,794454451256,2043467322770,6404414450370,0x638e893b0d46e,895837942934590,876940088110142,773886877690942,0x667488c8ec7e,0x4c692545d6c3e,730844131306094] 0x175205c1e46163564a7181fb3256b798251fa4391bd2d30603ad361a8934528a533c87b24cadca4920b22acad12d66f880ddaf8589de250e3a2f31387f2107604f86d42d1ddb3bbcfbadfbb700827ef123f57aea1cb8856e1b55bd05708c27bdde3a0bc47635bb4d8c3e7c0c6929cf3ddcea82e9ec8ab9a5c84d5191319a7f0dc7ad87dea324ba60981884f921a88fdd71afd249171e7a629e0547e559821c03ad811e04f078e2518516ad60b91339889f594122446ff0230b632f47029175194268881207c0 0x624ce2d94230841cf840125b931bba8c74a8d9384a7c1f07c5ef8c9d084016f35d0946348a54e83066939d08c6338ad8f834089e2d38327660630a3c388b5cf8ca729316d6c80e6cdc9a4992955ae7b413335b2a3e4f7d2ec730082574c9b6346aead8b26ca42308421083e308400532dd1bd1d1a19ad7b924a3e108c6108b9ef8401e20d))
(.cut 252794223341
(.win [0x44688ea6493ce,5908858475464,0x20e315f3464e539,24958758032332,0x924139478d47e,2225760201788,25913170930370,1622907890242] 0xb1fa0d6b6d14a3ded30fd2b94b7ab549d9babaf3dc4ff70bd12dcaf77be99e783faf7e63695208c3469e31d947c72fb7a04a48f2b7895c07b9028edb160f5d337e53e99589fe7f47ce90da6cc78676403adc138978a80ab720d699309b83a660ebe6e1683944536e42b0c33a9d880238bd7f3223e22e89159fcc7ba46e882fffbf2fa839c03737615eef1e32e77e63da71a3b2ecedbfd2859cd58673eaa5518dce8159c8412d4d26288134223af07726f07d9ec4ce736998359f585444083a4ba86fff46c657ce6ea220e40c108ef62d620b332c9ee87106c6e710b8436a7da9a081508c3 0)
(.win [0x249f4ddc0870ac9,296464050066382,370337488132814,1486384272332,65012011968,3259997170370] 0x1fbd553687af4aede3a73903a5e86804074e014d065549e62e91ccc5d9ed143c0602e579323b230ac08d9cb2305e0c598c5c9b4ea29179a777661562ec0b38c20439f21231db011a2451eec1947d5421d10314090ca74c20af40c26148915c7818af3665904b225fb6013412fe87c38053502c9ab32129a838ded80558be166b91450c4dc2ab9ce1cc1106ad 0)))
(.win [0x3a9abc0870ac9,871001122867914] 0x3987fbdafd17bfde095a35061f90d680291fcdeaa4d208cd008259a66518514caf2737b705364a16c0c2e28fcbbae50b0ba40a0398 0)) (by decide +kernel)
theorem c163 : Covers s163 := fork s163 255205955309 (by decide +kernel) c164 c177
def s179 := a s178 252823657179
def s184 := b s178 252823657179
def s180 := a s179 255205955309
def s183 := b s179 255205955309
def s181 := a s180 390262086491
def s182 := b s180 390262086491
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c181 : Covers s181 := w s181 (.cut 373354837723
(.cut 373321283309
(.cut 373350652763
(.cut 252823133019
(.cut 373350643547
(.win [325631489678286,358002267080,2200036774858,24801760706,2152924501186,2375880354706,0x1eb63f32400b2ac2,0x19db4df3894d5c6,2079483849788,177428835382,931339232312,0xf21744e435,5100187161548] 0x176c144316715fd2e93263832a7f0c66b74b297a1047cdd3b6886f13f2a6f814f740742b5da0d3f0e4105128340e45e06cf6583b697619b72ab425fea81efd8201fe2cc4a37bf6d10cd17a56e28c59f8fa595b85c5eb6f5ed79eb8c50b7611310e202e56e346d163822b5b41813d2127163f36a68d235cbcd6a3465406e5e1656020e7de0b3da80e7a306b94e308b1800c0da414cc0c6694894c1307b1 0)
(.win [1548814986121,660540042130,1256752485322,0x634c56a400b2ac2,1183650464889,1319658417212,648506827832,71670241203150,2935372649420,0x61f8ff3894d5c6,821318964418,0x52e7383046cd592,95088940633499702,0x69dfe30448c5b9,0x4002262400b2a42] 0x117cb3775b1f2c10b44392df4689cb547e5ab477595712af4fa79a67b235ecb2cab57e3391d872cf836e9e19400fdbc4b3544749ac0cf7118d06f082322cda6ad50ea0b6499a4a45e69c2a038a2420c8208326890d1056ca482cb960c20f8c61e821be09a98a01177da8769d829420d06ce00b21e0a20d60d31923899303ebc1e912138b45458e481b084bfb26e14d60b482cd66a8e3ca6380caa86b828e94fb224c110736 0))
(.win [2172355685257,1886866953282,437457857298,224160437442,0x19021e15400b2a42,2260663079882,5891976253,393468734524,826200385591,0xbd8b5fa0ec3e,2219648803896,883636660343,0x2352c4eb784d5c6,477274084301,0xfd188093c7,447137577790526] 0x6c94674fccf37bb1f7424b7ff3bbc5bb022b3f4642f2c59e79118ddd189832660e5e9b20a2e47568d8fd0b156aed48e613d44ad72844b91c86c345e1202d875f68290edddd3e3761545ab8290f3fbf0f4c229e0019da943383b82a3b7ad186f8953023e0faa355df32031bd850bb680ab5b28455482167f7b0ed19686aadad17795632f0c0ba0121f4f1b90843aafa5305e00d60980c6a4708861cd8a4840600a120735 0))
(.win [1666041037945,700604274114,0x17d9b82b7555808b7426bf2bcd592,0xfb2fdb0c00b2ac2,1779239037833,850823769148,143296095285,1393794278456,42215192958862,0x2200c023674d5c6,1782017737848,79550088089777096,842127468662] 0xce1ad30d0aba78185b3bcd59530810b660f13d7cfc1e827b1a83dd4068e95d7ab43b2f16a36b9af4b6f75a92b8f598e7f104edecaea66576d68cf76dbfff4311b581f96ee051a0db26f4823e7014167852843b581024c70278b93087430204fe4743e824b6313b100e548655c461a69c1f565060a85b99024d30395bab074531a060de040bbcc2bae650820c438855a6f0d7c25252c80078e5260734e3c3739438624e8d465b81a0ece804239e8584e018c1306b9 0))
(.win [800478778755,906774526875086,0x983e8f24d46e,99550811539,789807678569,1216558732232,0x72833cfc00b2a42,0x28a21b7c00b2ac2] 0x4824d84572e305a5467b75c567cdd44e5ba8423b1b09e4ccd8983e81c6b5d6fdfdc338b0b6d292364bb10e101c8d0a0ca162ba84b639bcaca21aa2e7716cde87f598558d5b1f5622b0857513a9f3fb2607b9aa1ba1807ef0984c6a84924daa5b9ed27f4d4f3e371b972d781c4bdc2473e55991651d07b150990de1476fdec08d660c68e9c7b67153f41020a1070d203ce84333c227e330934458c08103e38c46888341fc1625411eaa18848807af0010ec107830026e8045fc030fe2030a104b8b8e531c4252212290857d51471c10169c010ea3166cc8601b2ca11074c 0))
(.cut 254941706091
(.cut 252823590637
(.cut 235643787995
(.win [0xc5f60cd13c8,742355697200190,0xf47de0d592,1497761919879,7646529250357,2693644997906,5160679533628,0x19d152aeca41f7490d32866,7511231244994,966163286135,0x74a00b658b78e,4817453356422,1780694422934,7895162020222078,2443251299207,3871849629815,0x54e80f00f0643f724d596] 0x2b5736b3e066e861f7b731647a3ab8ddbeed9063150e04a49ef5f261f85cfa32bd156441650965e92d8a04b8e0395bedeb6d527670c6b3bd1662f94ab30ba8c259924f3442c117208be219d4a026225cd0021e140eb4a69c31cc268d8f18651298027ff69601b769667e2a04f18179454fd1aaf454453ac5849113e5905236b27dca8ba14966c877296cc6c592194e293898ee2320c04410b0111f52c2dfd64895a48e47db085957d11698a5ca8fa43d0c841085524a130838 0)
(.cut 235613894379
(.win [241811657672,0x868fc4cc7c5afa1a9adc053388,0xf90797fb595afa1a9adc292b89,415870314620,64270685586,197274948882,0x116315c2629b29ec29de0dac479,0x2acc9f3888d5c6] 0x63273dd04305a2e2efb2041e9d691a49dd36b65e731e483018e3fe519dfc42c3443df0bf53fa8c99c2759d14373c78668ff636519c8f25f9d5c5743c5c80f2c3f70e77972b5cd95846f1497aaab2dc6fb874572096d2c311bc0000be8212bc60071c281103612986c01c2921a9c255d101d3e0e34b00a578c1ed024c0e05b0 0)
(.win [1822502228940,0xf27e2d2866,2620434245756,3080948624066,1625199793554,542934095254,539734889746,682167645079,2629778576774,3859008787400,1134559552565,5490829399479406,702207164206206,631688686652,767671178646,0x618225894cc7e,360924770260094,479439234323566] 0x40b07688c963adafa16262392a4dd6d57d857a2bcc78289fdd1bd930b2c2152743dc6bbeeda3ba2b566ca1307ba3dcc4b45d7549a513833f7ddf257a6e68ef17875a24a81a9259a3b4d2eab1531db62952d4f7d15106c62f618b23baba06a99a17fd9771c31db759c0d0388fccead58933441fb22be00c0c77a6832b2ea1f4c3e06be38d67fb5f176c0fb02c45f0e5ca38fe526699f69793152b47f2401ada8863934a750810a1207b6 0x55f22b746125d23293de0eab2d06b171b9af972c13174f4bbe14c6d62aa89a308c9f193def8c1f14b62108be317c21183e25a442b482614535b0bc420d741336be4dad5f270900a94a768e1b16997305494f7de27a5cce9c8e81dba348b65262d72acb9c283e308c5d07c250704ed18c9707ba4f8c9f485823173dcf842308c60058328d646ea741f47501c20e)))
(.win [3687565038536,681985512396,0x59712ee04211acb,1127352707174,0x12a85af0c00b2ac2,0x827ae8e043cd592,0xf9924cd596,0x26e91a9800a3596,691964515718,1992051944508,1261976171415,1159959242870,974467792163966,367121084000878,650904672965,0xf9945f5c8d46e,0x893ebc508d46e] 0xb499c80609f61b33f9d23adedd95d108081f63602c2f8d4142282ffa42f58f0418825e1fac0ad4920f530947fc273b8f2dcdcd813c36459d7cd2412c4cac22548a19ce502f3080fd75771456369c79b51da3e40da066e325f3a780233f52d198cd1ee598c5ca588ebdbc62cfc58ee02d8f1bea541689c842a3eddb667dbb7260f274c5de2fbdf0db292b3ccf2c0355e606cfca2e09d21614c315bec91c15a108e88c44f08e235647f20433c10839799891419ef192a24e40d3a8caabfc2d950b17ba8b6ad011a5d1881207c3 0xe1a651c596a9c9bada619a2aaa66215601c182))
(.win [3151610844104,2337391055820,1779834078313,0x808938f24d46e,659910006205502,1444317523004,0x892324c8424d592,1260302444646,0x29c07a68424d512,335732107382,995483790233,973931096182,766493889926,721094821582734] 0x130d7c0d1960a03ace64a69d3c94a8c87da2b8d838129613e3b95074490f86089035880c7a35752a290963bd3635ae651a35c1596b7c4d690d0e1fce08b6480010738ebe001a9d104e52ab0073582a18012f8d8c47cbf097e49f73220428619b50e25fa0071d140ab022c667e95093fe0db6094015e01a7e8e0b4fea5a3e0c107b254f41180b6ef824447139afcbc509c1158e6c2c2382051282a0c41168f2a2e11ae28e77321004f860062100de281ab3e243b8781504000c12073e 0x18ad1f53aa66a1e1fc2436f564d739b084e108c8770ce2e7bdd084a108444272dcea3233839d09cc9eac6107c2107c9ee84c03545b33b105ba19fc601e34a0e839b284a109bb379c60f83df0846108bc1be3e707c66b73e327501e209))) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c182 : Covers s182 := w s182 (.cut 235882329837
(.win [0x39757f65c6c3e,935881173047,297743209538,1261044044744,0x2574059400b2a42,239863933714,203240543175,246546797512,0x3216e29400b2ac2,0x1ed9b58ac969de90d32876,0x1f5b085040cd592,0x541e81a01161d490d29586,287101477941,0x78c827d2061975f6af24be0dec469,0x4fa419478d47e] 0x22e8f66b8c190e8600eac705ca583fdf5ea1b96880fb8d5b80b78b5e6a873c8ed101fc575cb379d1a358bccf92f966beb2b3765d149792050aad02e0696715daea46493a535d49f4233a65ac920828eaad5f470a2a095540188788a6758ab800c92f1349e38743f119f0229ea940661484d052925b1010b30774603d2013d4fa454322440848c04320283489fdb14b7d03c5ebf1448c1351d618073297ff207421030515d0f372c48662c2ba104404f0ca1106be 0x83565b1c71cb608498a88eb64e81c102)
(.cut 235610232539
(.win [28798194632,624723565253,0x3bd34e97d0408ed0e7,0x55a1f2d7d0408ed077,0xff570f24d4ee,0xd5c7b7e1d5aad85afa537a63d73aac05c9c90d6b506,0x1dab52e88e636c831a081263d73aac05c9490d63387,523839267896] 0x229c7cb5f94a18d9402f7191b4b1b1c6d4bd37009df29653be7e6607f10399926c8246785d83aa720aeec1f2ed5ae80552efc5f6f9b7492a06522572dd7ee29951628233c51e160cfe86446da8d34da2c6e480e7f2bb9f06dd38a12856b0d7bf0ad1b48f1b0eb2c5ddc74f465fb13fa169a92e2d4d0e23754f4bc76d8ac3cfa96b0e857bfe6b76b0b414200c8d1feda04a16c8d6720fb941d42f3a3164096c0add94ac2a19494115862abc4d16705a28b752c067908464a3603c87219081006c6 0)
(.win [0xbff946913c8,1220648473544,5089283040312,874867665431614,745983978555,1482420229063,0x250127e4c00b2ac2,0x1088c705c00b2a42,0x4a8013b6c238a9090d32866,0x29a4fae98424d592,0x2d5411e598bc37690d29586,5839355679623,3206077277237,8955300036531326,0x5ddd944bcd46e,6459742736405614,4568359397431,512603365370942] 0x3df3c2e2c494b0faafb9854c72766be3eb18bd9a01ac2df0cf8a442f4de3e3a228b0f92ae75bd82483bcd67ea2b14801554705d73b565704babcccd6f6be45b33565ecab5cf663728c1cc964fa2c30c7dc96683f76c7b1d69e3c6f7e1789b0a8829508f636b3e0361cfde2e2d1d3cf065195044442c5ce462a83df7f79da6056b289546c77cf92a03d5493d617a20f4cfee56c3ed24e7c6315ce2360aea2444434dea75f0e7cd3dc3c8d8e47719e0f7e10b7453edbeac4b8ea04b685370c20a14083b 0x8d5ac63083e107c2118c11f40d9c2127cdb09420f0479ae326bd32ba5b38c0039f9506ea271f54bead120c416d8c26b9c2b38383024d5ae7674ab7598f0049e5592739d18c1cf8b8088cc95d91947a17bcee1ad1be117c21093a107c022209))) (by decide +kernel)
theorem c180 : Covers s180 := fork s180 390262086491 (by decide +kernel) c181 c182
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c183 : Covers s183 := w s183 (.cut 254941705965
(.cut 252823133019
(.cut 253091559259
(.cut 390233176813
(.win [323422852040,0xa71762367d33c8,0x14b127adb172e628b9bb7311b2ac9,2309448799180,0xcf730a9d2a7e,0x2bf420d1f6ad808b7426bf2bcd592,0x4ed8c772fc72e628b9bb7311b2ac2,0x3cf9c18ac72e628b9bb7311b2a42,777187059830,628249125944,0x90980d4086c438,619359896130686] 0xabc9cbb3d11a8603b9949188506606a6bce385bdd6a89f55c9b3ab3549068f33d132e102b940112b820456abf946ef7e563d2cfc3d50731102df67e914917c5353263dd4774eb8e6cd53ce8f87dc92c11b0950771f001fcf3bbc6494af6dda6722ab90152a61a461732f1b65209ed4a74fe09018e5b56dda423bf7ee779aecbfe02db4c110bd37a2982f98f9d7b5082142d52ba31378520ed981ada25c9050532c010e32e84c120736 0)
(.win [192996774856,0xe354742b2ad808b7426bf2bcd592,0x650e4c17972e628b9bb7311b2ac9,0x1691e6ef4072e628b9bb7311b2ac2,228464356412,0xc53f67ccc7e,0x6753f67dcc7e,29496441621630,545861407692] 0x3316136d73dfbac7e4872b31c86c969e4ac784fe3cca4608adbda34a67fcc15a8661bf5e8c8fed90d3d291aa973744dca20637fac47115e0f93f845e11982cb45a202c11c0b901bb9030ad996c07025755d1db624503c4874f91eb19bcec0ca0e0e57a44f97ba54505d9b915ee6ede68c81da9deaa51a7b7c0a731851b3a04121a202947e44ff9902079518c77ec0acc0132608c911c81c06b924317408a0e05bc 0))
(.win [676410430412,0x2588d1b56d33c8,0x55e4c8bb1108d46f48b1ce5521cd592,0x1b16ac6a20573f525e9c1abff3d1232ac9,41178720374,0x39af75c8c04888fe5e9c1abff3d1232ac2,159818262646,80644238396,0xe820c580ec3e,97008804920] 0x49f21166156f0a69f63d154c1fc961828b2ac4875d06966db8ad1a6e22fcefde10d933bc58c0cb76de875c271aaee49b864a33ee5be1a5be54a250237590e8f5f43006c33bdada311a84aa54c482321f572787042fffc8bd1c886f7afcaeb629a000d41399630907b609d066a7b8e730a40284ce30682491ce50e941a36458d0c01ddc03bd876fd6220d21c00823e52151d4180f8a20175c88308a1006b8 0))
(.win [921437038711,0x11f16ad3030d52f9bb42f311b2ac9,0x39d41640be7952f9bb42f311b2ac2,760350315464,529611937158,0x10cacaa3f1e4698d2626f2e4cd592,0xbfef9457f84698d2626f2e4cd512,768160601031,0x4af41822c3914b52f9bb42f311ad53e,900622509112,0x468fc5345d33c8,54372481428542,0x476afb4086c438] 0x2fa6a1c297ec663d4fcf355e90b0971eb6c7aeacc2a9fa4af0680ced4c1897c627df0f9d667ed62236e455ce344e66b66907caf5d2b730d2f0c369d3c91457797b9bd450f8759b78a7cf9eabc36d1088d5bc6c51b436862402f953f462a99493931ca6622c40583c2159321a6c842fc82e524b9ec2864e222b0a66e0c65c073f6a1904a789f3485166913e6d0a110730 0))
(.cut 254970616667
(.cut 254971066093
(.cut 252823133019
(.win [61153022920,48284898250,7731637831150537,360091489228,142067706434,231381215938,68078589330,8725259576,22712997138,99455429692] 0x9047d2de49fa47fd4128eff14e3a5524d2f2a4bf400520ed1f096b99957af1efdcb0c235867437403d6e93f568d5dc71559774fc85619d31088fadd9303f4c10f779e986b3bc64db265431229cebb5967fa2fca1a922b4b3a115920491f8f223199ea6cf6965a565d6f65de268dea6702db491673d15d4965476d7a6390b551f89257cf083dd70c0f05b4 0)
(.win [98410560797092809,1259088188360,2408929635010,358389092772926,1843196388408,0xfd2d4cd592,795454788998,829394293707,0xde04fd94978e,684738308151] 0x93543af9db4170022b275bcddd0a1bbd39093835cc79276cb169ac8c39bb8b26458c83a01fe2b6bc47e369532799db410bb62c9aa9318d8d2f5fdf32cdeb751188e3acf5a951c32ea7f871b53718daa791a31294028071ab921371447e3a108d2ed339a7431d5d7156780fd3e3773ba1bf041f1b7a98f08975f8986013c3b6165841b8a2c3c43487e3fbd310a0244c11072f 0))
(.win [529107594115,1468838253512,1388274586570,501759905420398,328885916707,174818682998,804835633254,908545967598190,0x6470cc2d92a6e,0xafe9f8b0978e,470562138577614] 0x9730a94c54f4a2f1c6224e563f6dac4b53095fb7802dced2b21887de871f56d919782f2d9977070f182d2b65e957d5f7129154520748af5535ae717e1c52da613824953c1b0c1df96b638404bd461ea0f0555063ee86501053383221b4f7da81e0db05fa308146af856315b34750ed57c645f0c4684966538bfa974ff2032879b1513c6f4c26bc817b11df7bca8e10ae609cd7c023a796834d38e11ab05237b239f862c20e202681861937a0a70320a12073b 0))
(.win [0x7a71ff3460e539,0x3d0db004092b92,772171949112,150969591926,528248017866,777389675464,207174817158,0xeede848732000ad5c6,0x7ae706852aee,449530825091694,47515227728494,0x41ebc000ad4c2,0x24d639804092a92,137626478711] 0x68696606a82dbca307c42a18275e6b1869b5938c102053131775ec30fc7a4711679fc5b899fd454f4f13c23377695c9015d981d2e4f371a22bcd8286a8c1331946a9db93ab9c04b3105ec71d2a901e7d13ef922c28cb4ee8862d12f8e06cc15daac53794100071c3a3eaa2eb1ab3a392f4f0b1a3ed84f89cee9737a5a36b74f0ba1f69f47333d7ebdde63eb54f9e33c93e1ccfd35fd0016c206ce2150db10282118ed0821854c2262045e318d9d17416330a1106be 0))) (by decide +kernel)
theorem c179 : Covers s179 := fork s179 255205955309 (by decide +kernel) c180 c183
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c184 : Covers s184 := w s184 (.cut 254971139803
(.cut 373321291501
(.cut 373317098221
(.cut 373350652635
(.cut 373350644443
(.win [8147569808328,0x52836f3dd1bce,767046527890,6605220140226,0x98193f690ec3e,884766484603,0x6d7330a9d2a7e,5886215531401,4667203701818,0x74f730a7d2b3e] 0x31322b6f1897c7a9942a767433e1c69cda3705be0a5823806259bf64b34b866a135051de711c43440659faaf83160f8e376baadc088754b97bd82171417cda5fed7ac379e0a900e57a97b170a00506603414002201134b78fbc380a68d0107ba8722265324db0021b53ab1d180e183d9409b6941dd554e61986ce9db0d55ab030003148d5cb208921ecf208e9618ead5237a01c2bff7c582ec4d47b0105433858a325832beb9207f50010ac8c1e91a0a4a0f206e4bc44c130839 0)
(.win [1776619408505,8510494544840,5281056869434,2726462018626,262299259850,3402503891858,4923857884354,1484442904699,3246776199270,0x7e4a5222d2a6e,2374635170697,945619020697,4603219350410,0x396f20a90ec3e] 0x3b2fc760b0dd0da0cc61cb103a249383451549ef4994afcda897f297eb1a6956327dab973e98fdb1f99122cc9c56f2ae4ff8d17fe3ba3b0ed3b1a419561622fe9cd62cefa78ad28f65497b6f788d9d2c45ff497d4a92c6afb8fd379bd07000e9214c4067678adebc36d55806ff4b60e97e366a69e803852e4ccb2ca9ac57448fff15c15b795476de09bd98b2b5698238c98105491ad17f00d74a181bdd54c1a604266c644a6cfc095bf4c512db11e3f9c0073db0c2eaa00cc130839 0x277cd335349a66d658858b4f842118be2d8460d2549efa4616a41d04ba034bda4e6b19265e2fb401c204))
(.win [0x2d749ac4bcd46e,55485371831362,0x92f22fd2b12,7413034723451,17695184327624,0xb420de52866,0xa427030080ec3e,2610153182614,2053932897474,6135246526347,6596553693801070,5126286583883902,7178420524207230,5464646885927038] 0x1b6375bf8611225ae639d7e785f2e2087cfd2ca215154ece8fdacbafcc76b10f8c02ec3d7308cb725064ac38cba79f1e96b9011be868dab1688f4386e7419639e587f6c43bd91ecd4d37633651d95b2f01928bc50eaee383e0e859af81f0d70af6e33fd4a0ace39297fbf81731e594298c7dd1850d5e6f8cdefcc27259fe87f55bd58562f2115ab52604c103cd3d982049ec38f09ea4fc6ec0485c8608771610e44a4a1b73c1a15e4581106107624f861332c811038c02880aa00ca160936 0x1d26a138a6ac6bd2f9dc498cf2e8acd583a11b34eee4dea81d8bfee2b5c027ed713355a884e194c4e7ab7535d516652ab6d448f51b0a8e529e6219dc0fe4dd0a1e3295a06954749de7152d49a5e557b0b2f35ec941b0b5e0b4c84a721b191b509b610958278660c98512ad20ddadf53ca0f8b5d08c60f93c5a44d6fb525753e069c8779b69092df38a614b374f4c5f06c64a842178364a841af7b20eace0f8b8714529333a4a74a178cca74c69192d9573e0cac41e212))
(.win [0x82f178e4d442,44737705071810,78889162797034094,81823085963387,0x7b68702913c8,33175687173899,8107935978502046,0x69ae7f992866,0x1999440f670ec3e,0x377cba05a20d46e,0x65b8d88bd687e] 0xfaff80ead48e99e35827730a2e3d55170425e4c01dfa35fca62be7f1c42903e49b7c4c802709605fdfdcc22bf86d4d63fdaa950655eac7f256b3461b29d9ba69455e05e81d316f670a977cb7ed1993f0526bf4556c1be00bc5bbf86d282c33850136c5d60b83bfa0bc3ca591c7c85467a34020ba4713e06f4c8419b105987ce60d9cb369e89f953948b6725fd47f8d0979bd9ded20980a350b1d8482f93cd5af6a9463816b29d70094dc3f80d7c9ec6603475bb8313736dc86c85611881f2fac1277f0236853bae000139dbedcd66c114092a9256d0fbe6ac83757586180a3b 0x24efceb473a1462613aa81332b97b7b3ecc4820ff83062e109d1d77360c7b01db327ca0e8c1f083e31c45a3e3274a0e6b6158cc1978e735f18ba938399a0e1649c5875c5cc61c0c4674ccf3eb8271a285e01241e997695ab57360b3c57f7168c6e6a55ae826f25866d58c9c26ea560c5b82fbd79212a5a1bf863cc91e549aaa3a8abbe147242220d))
(.win [403272281937006,0x82dd772cd46e,0x8dc943c11bce] 0x2b9a7b4821e6fdf3542d55193e6956869067b6e9e0acb08bfb0a89ed5c2173b2dd9cdf523363dd4cce0b847075fe7b9ea6f29192b1886b9fb4fd585ef07fea30fd000d0040dc1ce4f0056e03abfa3d00852008958103409c87ab0885a7f3a37802bb08446082bc1365943a2441a0306612684101020801840432c404ec306e913ac22a0ef640c6c2623c009bc00388c1ae014048c8f21281764118f5c00c1005bb 0))
(.win [609567029684350,0x3d719c318d46e,0x282624018a00ec469,1894157194184,0xc1a4093c05592b99,0xa7313250ec3e,0x45ca9e250ec3e,0xa5b1c92d4086d7ce,919423139261038,0x4bb19f018d46e,48798497297646] 0x411637a02f033517eab39b0ca1402ddc21dd373bd0b177aa684df47fd3c87ed63f066469e67d376a75b883ea7d28464f9b0fe84aba55ea072a42db0199be0382678cb5fa8dcaa431d808f5485f3a145095847fe093cf087ab46ce250071bf444a811dbd30751304ac19b52c874f90429666c2b4a04027b849ae0dbf49947fc87d3006af04c4980027703432615429284c61570d96fb44ae9a24cf5ac44d611d39e4975310287334b0810422b704414c0cd0a014ca1025b80d0bb1860e282e108c8da71c70b00c4e260ca1106c6 0xd76211f54316cd508a059d1ac61053dd09b9f704899094a736cd6e8ae9619be108462f8be107c46ef84e906c20e6adf488362f83e507be0f7de26035a955c5cba3df36c9c0343e8e9d26fa19f05c41c208)) (by decide +kernel)
theorem c178 : Covers s178 := fork s178 252823657179 (by decide +kernel) c179 c184
theorem c162 : Covers s162 := fork s162 235882789741 (by decide +kernel) c163 c178
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c185 : Covers s185 := w s185 (.cut 252823133019
(.cut 254970542829
(.cut 373354838747
(.cut 373321291501
(.win [1325712852089,0x39aeee1d1e72bbcaad065876d896c3c,0x1150022467d130870c8b151b811e13cc,155014190274,0xefe32c6d2a7e,0x2c3b03bca6e800b2bc9,125909150601,0xe52b2c4d2b3e] 0x2e93591f58924437e0076f2820ed7e1839c254abb11f701838ca6a93389c68773b2e65b7cdfab5067b3be13e15d193ee0b9cbacf98e09d25c5177211ac33d0877ee82da947be6a9996440a9944f801a5d5302c310f910a2851742a1ac18c05d5ab3bcc2f496a582ae18b6032efa9cdcfe77d5b8a33e6e1602ab570097e2bbeaa1106ac 0)
(.win [0xf7aced1c00ad2ce] 0x54b5fb383f8f0d8c84e070204 0))
(.win [606446818252,239277272124,434827628696702,388648139547710,0xfb16e799f5e24d1647e0dad442,0x2df6c1433a441347e0d6c469,0xc73a19bc34dce85af451d92b92,0xfc07935d9873af450592b99] 0x1161cd91774ecb58852f0070742a67407a7135472247c21672ac08d8d4908bf428efe524f47a935eb425561bc019f0a8f09248afc4b52a3d8258e123e931f069f8963595b856fff60114ceed9e7c140b188d3cfcd0019efe9e2dbd11248448e184a04b10030a61e58d33cc88588fe4d7f21554a0f920aa5c014e50311021c159621fd94a4fe9bbd527a20426a002fbf29871c12aa802e0c0ca100636 0))
(.win [9146169385604222,24830808167372,0x2138b5fb13d1bca,0xa6bb1404086c43a,0xd666917912a6e,0x28c0622c3134800b2bc9,7050904759356,7053221129276,5207197640594382,8465891893498990,0x61e5c6808cd46e,0xe2e292d992a6e] 0x47954e46446a7a0c8589253c592d897811636b7301e178fd3d88c05d55811b218b3b8f3a2b4830271f1fb1fee05ae64e05f04352926516a2ddb72e577838b76c3cf975f1135ea0fd5e856f720de23b1864b4d519cee5ef54d06c189d71a7992082b66874704a608cd9fa6f9833eee5f3ed551f4995d93f5f0cf3d41c44b6a41d7a0f4298e38ba3c9f175a859f73514a90aea190adbeac855c31875d8427590e19698235f068d0dcc8b97276ac6171790ea373d34e1bf2817244c3fbc077466c948150938 0x1a43ad7be307be6f841d1fbaac2307be1083a128bc5d2718be548c171835d40c2ecab2849e85a21a8c41c9727d1aefd10f846ed66f3be108c21183e11834232d19c1ce93db284a5009d63df69534e6221264822208))
(.cut 254970608475
(.cut 373317089005
(.win [0xcf93258d47e,0x95778324d1bca,55616810043,0x4a874d494340f1290d6cc3a,0x447a832452d36,0xa696fb79385a6f6504d13ca,0x380cd12dafc00b2bc9,66588824770,15729202123] 0xaf4abb0137ccf3c205b2d987a5c92c0c8b8ff90714a9acc4aeb569e08c222711bf879918796321f67e131957ed643c6b69db55a34179b772e509044e1f1dd73cd4d1b77f80167a1f6f6c2ada6811631be57c6cffe998c6206a82f546c00c2f51012b180185ed029ef0a23050946ad2e0b170616bc3241609ac669104c2342392af98c1204158c64c0d04b9 0)
(.win [299175369036910,0xec190498d46e,0xb06778324d1bca,1142780406843,0x2468cd12dafc00b2bc9,0x180ff2fc00b2b42,74919220171,0x2569a9c086d0c6,0x176b1e803e94086c439,0x5f493258d47e,427923850450158,0xfe19f018d46e] 0x25fea2a6b30054fc6ac30c655ce02be2d7d3b1c4b7dcee68088160a708f9f7d1c369061b9049abea0b647667671e6f5a851bb0d483bbfdce475c308718afcef7eea868357ebfee2e0fb0d592fc09a6e3e8734b78ca14179f61fe5b201ae4fd349780883a35cc36419b2ac12c849e22631bee960662d2244919521c9e9a8b20438864a343b391a02e0c0c040f03518041489868851bd410074406b831214d3cd8210d0d032a62c85eb043b1120ad001701135cd8e02c2c1d1205bc3433eac10a0020cc110645 0xa0c83653746ad5bd8f98bc5f396d2e0c68ee17c2ef631cf76a52b3810203))
(.win [604689137460286,5088747054351418,73315100972142,0x2ddd4763134800b2bc9,0x20ace7783c12b92,535254414224446,0x33fe173400ad442,545070025600062,362605167864894,0xda3c8148d47e,0x9375d47cd46e] 0x1ee1a8e863e092cc0b9dd92f75315c25df37160c6514b84b9431a316699624cfdffc5f834f7af05098231637b8066dbc04a6aac9b934bc8682fc285d48081814bd2a6b3406837ffe0b91a8a00010a13f95a15da67bf81cbefddb7062935d20e8b609a68852809ed8402321802dd41516c80651a087e28163c80b29004a2e85027801e8d804c74285e8140ec4687c82070c2421430c811242220635b219a4282be00536c29de6081d58205ca820f26484fda030ba230316c8f550608533b81619008c120742 0x496f52a8e1f1dda203799788788988880532aa59a296366d81539b888a3567d9b04b6ab88f1cf3aafc1c185))) (by decide +kernel)
theorem c161 : Covers s161 := fork s161 373086411611 (by decide +kernel) c162 c185
def s187 := a s186 255205955309
def s192 := b s186 255205955309
def s188 := a s187 373350652635
def s189 := b s187 373350652635
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c188 : Covers s188 := w s188 (.cut 238026086253
(.cut 254971067117
(.cut 237795457755
(.win [363978343545,152395656073,1247692008002,245573151797,0xbb66350d4be,115838866578,0xf1666368d47e,332406268809,0x6a5cbeef513ce,692605986083790,0xfd6eaf513ce] 0x1363700207b2e10643266937f5e6705ea2487ae872e8103693e44596e7377ff7387b4740318f6e8bada56b0963019c6a97fa821de09d6a715796fe2b8932d843159da933496f37a2adbd5ae619d6d3ebd74cbb0fb604ce0cc43a8c88511c156847b04d4144aa912180003fc86e2e6093a400524a8d2a8a2cd8c57d0021888d3885c213a8b1096f482a740416cc96082080e923e1bf60d08e080671970d33088452224c1105b8 0)
(.win [231701031833,1927427179641,730217112629,629511875637,1580019296834,6590246925177806,384657920698990] 0x8e2c7725781a292ccad946c963ff8079e9fd7eed412541035862611c225d442f90634124117ff673bd5b377293d83ef888da505f3e141b38a492d0b88e6b49a8f8989512396a075e6d387352775bfe691b95726a6ec772a825c237174263eb340df30a2a723e3cde065ca899fa169cfefdba81154318027146d0722bdaa84da2a9a9f8f794111d9178b422eaf36ec9ae7269ac151cd609b128f1caee292ae3e6fb3fcdcb4e06e4589eb799a3c43a9e1024308d2640ca11073e 0xffa618ee5e175768d8279452da9b52079381f86872f50be385d55e91592e6e85810283))
(.win [6310822713299918,2291600790213,1119780154243,3433073025929,10873285523,513459414069,0x52119c918d4ee,106377047093,0x7071c649d2a6e,554505413529,742827555869806,573932356713,579828047471934] 0x1279b3726c1189893d3c807951c1d87df9caf4afb0c4c136d5d25a1bf4eb18e823d96ca6cf3a1101491431f8e93175705fb8257f4e96447377669fbb4a2ad7cca9095ce8d29c55a07afe6208093a800608e1b05969ecb7803d78c042ae22147dc0981944a8838000025b30071c49e28610c13a19039c083e16381c881035160836fe4832a46140f2e2845e9e042cd6c2dfb8cb80e20902bbc104de600795860452c781cb29499ce5a906dd7014c140836 0x378628972f0e21f434df26f8ca6f845f07bdef0f44ef3635926ba34a1a81f18c5ef7c1f08462e05d9a4f55db9bc586a30143bb32297c93aa079744851ceab62e6ba15745f66f839d28be4e7ce0e336d5aecaf525c5ac93c502cbd22f661fc6859b99bbe31841f2849ed7c97fce7c6318462f7be0f18941ee84210842117c81a20d))
(.win [0x5131cdc5d13ce,0xabf90e05d13ce,2205147802505,0x419a40148d47e,307900170709630,0x1b4dc06d000b2a42,95017788732,0x37a60c803c4d592,6045208968762318,855997992057] 0x1c6ced5157f08aba6ae7e17a5a7078451e04c4a039c03c26ba79c9bde4962c3c20b3fcfbfd5589b5c03802d0ec45b57e86740a44119a9fb3d20f54b961ee1540b71b23e416059fba761868150707f965de85671ae2f1bc69df241ff65361c7b29ae06176630067a522b260a84a91cf2947402946586d0818b5eda0118860a452679652903bc70b6639430a8cd42883ed048f81099048700002ea8bf08e046ca0f081cc5660d4405ae98799cc0a3361041df4a4cc688604095091219922007610c1307bd 0)) (by decide +kernel)
def s190 := a s189 392380135277
def s191 := b s189 392380135277
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c190 : Covers s190 := w s190 (.cut 390497425133
(.cut 238030280429
(.cut 238059632477
(.cut 252823133019
(.win [579749878469,1680233009861,2952461404257,0xd09ec30424d512,0xd4cec79000b2a42,0x4ba34aaf12a6e,0x26acf904151ac2,0x51dce7504151a42,1301159098241,0xc07a15899a53e,1464585458373,0xa04e114ecd46e,0x51509df54d46e,376536097845,878394020739] 0x10122513a4151a17e70050871c73f9396538aeefc8bf0c00705c7d49ec9dd0b8d43583003341bcf9d5aeb0e04d3dd7f0c4236d07c0cd589509e59dc2a986fc4eb8eba4c8342063870df90dd916d71d617800608ae0260d0a9010c6c1f3c1832170c4288484e137d445804bbb088aa95f0a74e9645e9808fb3706374301bdf1802222188d5f380cfc1029a04037d0c3fcc92892c08059d54bdea005e34318fa801f0d404163803ad2a2528e1081c8a0bab030b6200226455383c8261a8720d3d3c20a3430e82e800c1207c0 0x371a5a24c93db9831d819dab591745eeac1cfa421420f84630936128351b2ac8cd579319085e06fd342b359cb4d82d6b65a64a33736f09413385114a4e7bdd37ca0c8d418207)
(.win [759567805501,53318839347,1408783468641,807296330813,0x960c9ef2d13ce,0xc2ab15899a53e,1209765794501,379236699187,4626908858886766,0x8f5b242000b2a42,985410978501742,883848977093,496539329589,1733443467137,0x56ff1f8bd13ce,0xef98114ecd46e,0xf79114d9c87e] 0x11f5bfa2bdb6d21d6f44f4d76ca7aacf439ce993dd9f6cb3c0c29c3d577987a21f0b57f0d7b47a380b7567b0acbc0a066443fe8e42bc4f0361eb3a6632fabe807d781afe8440d2ab4374b9ac804f496b20ddac22bcdcccc17f7bfdf57bd69a187b3c4b03cba6eba2515ee4f9993e0038368cc8921a343d28fd389968797fd393d2599c4c0aa5006bf46e27086769c7a50b17ed151f86ddad47c52f3367584b8830566194ce01855eb3342bb20937b90eeac826bd81ef5e88e8f08012d01f680b7f7612b3f085c6a822198431e4600dc7e14a120745 0x7dea0c922296ae19bb6a1df58bdcf93a3074e262cc85a3174a2b84a463dbc04fe9ddf69c14950684dcf8418f91a1a82818205))
(.win [0x262c03ff3d913ce,0x16bbaf78b040cd512,0x7ab254d3040cd592,0x373ee4766c00b2a42,0xc8e5f0f0c00ae512,0x6aaadac8e435,0x1cc3e6693b0d46e,0x5e86f4dc3781,0xc78cb57303fd1ac2,0x713d99911383,89045557184615534,0xfcad2e8bdc8fe,0x1db8baf64bdc87e,0x1b470c2e8d52a6e,76830670193543294,0x1ff7559e8bdc87e,0x27ed00cf5ce53e] 0x1074bd43cbad6ef4a552175c3140e9e09a68120e1fd86c165cd9feca4888ab29b2bec436087479afcc9d6b9d1f9b29bd3cc21e9a0d4b379658b34786e535ee762ed90eed712a2a29ef2f7599a6733a82d974f7114f9e6e4f9b70046cb2b2a6f7a7735d36cdccaf424e32ab022d52d040e1fe530250bdb58720e8169a758db52f01fc21386270ccda4fec071000e72c821b552b74898d31e60aa91cc9be67d6268471b76cbafabfa3b82877bb85e71e00d4b4a79782bb266469dac01e97b1b96873f6699a6c48316c1350c213f3c2f98a01227bcf0425d30c16fd6b08117b400662b088180a3c 0x161007384e9307cf2d6490d178bd928b24ebbd7090c11cfe65c86cd810df71109752c9534bb424c5ae66f9954849e58bfdf1109cd9559ad51a39d79d209608bde7edd3a0adda8b9ab1832858893a66f73050673427b2758c5f272e139b0558aabdb0748fa5c30d32ecd747ba0f92aec859c914dfdad7caed94a9072d624d7b3d25403a3ea079682420d))
(.win [0x5085beef513ce,2137598268101,73172093356158,66795654195,0x60626e503f4d512,54409820742974,0xc0154614e53e,847183944396,983239025717,0x41f8bb4b4d46e,0x6532434a1c87e,369349567517646,0x41987a6b92a6e,0x4259362a4d46e] 0x4994f688835ac46d1fe68c0b736d4e098feb264bbfbfc2f82210dcd48e2e0bec6958e19648f8dd15a38d282425ce499ed498d7c08d0765593b9bc39e93ed7b1aab4e4f314f037fdcc2b52c28ccc2ae79ee5f95344a4e4a166241d53ce45e43f9f985bfa82569379af69c35d8d91df381b77f6a9edc3f71b25256347c9c0a05512e9027cab209546e7e7331f8bad0f348bc0391604b9ac77aa4592e9dd0649cf62b03ec4be8be42fbfbaef3f24384fb7d30072f22686d13f8b9881207bf 0xf14abddb05461083a1328eb56b95db3be60a33e74af7ca3183e2f845ef1004a32825d072e14b3c2e928398f825b484656031a195b51e68b6168c01a206))
(.win [0x2807075a60d12c5,0xbdc23e26091383,0x3d474cb813198d46e,6829449476381381,0x798c67091e803dcd512,0x6e59dca481a53b,0x88259ede3c3abb1861a4c1ece25b01726e41a536,78732289836391115,0xf44a3b880c1acb,0x9479c50b10ec33,0x7f5677f34649d2a6e,0x6dc74607843781,0x5861c92fb6485c87e,0x612ac1c193198d46e,0x3b1a6bc936485c87e] 0xb2f0dcf283801249f8b8835f257c51384b05cdcc831523c7173ee4c43859b7e81c9b10d3a930493db787c7d86546f0f2923fd11a5fffe4d6413bc11d67fcf615a6074108f69d82afcd00bfccb2158eaa52690796fd8a9e858696b0cdaa536c85bbe7d3d5f6b7de0da27b563ca11ef7b8d0e4e706a6633c99c83fce654cbe34abc2351993b130ed73854dbe361ca518f46246f6ec8b9668b5b1a3331ff88b50b4d4d11d6ab03de7dd5824d560a998c4aecf4e16c79aed521f3adea28628332e7d2b46110ddc37f9e4dd48f8bacf25b4d0fa9097c5167ef404e7d510404492f39eca1480042f437c08de087b940018214470005369604877f6851a80fab7c808c0400f0fb685824353182557dc970139e5f1fd88a47073500093c7e69704a220fb9 0x4f08ce9484760f6163a5725a95e0090dfb7f402d1fa0a985d743eef4b5528a65880291659a90123fb91e458d5e163dda805c349200be6fa4a8044e36f56bdd5968e1a95b95c63f801f8a7e5f003cd27f5fd8e1499962c5e58bba20065958c4c05336508acebe706b661aa8511d5801e48c1fd00cbc8689e858e2cb45828e6c2a1e005550991c9acc91bf8a64e7fde887e1f725db801f08a2290580fe8e2027c6036c61582e02726008d64374c52d125c48de2d78a4c7061a78216801f4799f8d3ce27832007edf6805fd7d2077ee00842017d03048b)) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c191 : Covers s191 := w s191 (.cut 235912222429
(.cut 375498585837
(.cut 375233887067
(.win [6220835525507,8664017867461,3086852090931,4896851303115,0xc1f5ecb040cd512,3228434474299,2161483040887,0x5fd9a5803f5c876,0x16085fd6c00b2a42,0xf92795a000a3586,7083210584967,0xed88693b0d46e,4774862863258734,589956705333,0x8108468cb78e,0xaf88be8d52a6e] 0x19ee407ba5beb8362238d4089101610b29a4d9eea94e8030882dd85789746025acdee59c41fde9f642d1f8a21e9220bf483a3d7cd8a3472571d1bd2da08e6e67d38c446f73430396555ba1b6867119472d4ccfbcbf0359b2fbfe4c798c1014e8e018dd016af074c8c3d13e1f2d5e34d1e6b2ce4403c471979c31495761e2ce422c8068a17d3a614a720a1918090ff4a09a2492020c3834b145c2253f79673eb7190d23a4b5da2d38f800a321810f7739e771230c1307b7 0x13e31aead85594e0e7841af2e30d32568e6017ddb9b3a109be3284e0b84806399d0b56d082212a3fca6c1ef846109423073c372fd6879a6d7c9b98a80f6c6300ea8963e5b55c4ea3631849b1919b79a48a4e94da9b0d92e1493c094eaacb1c924fe0baa010d4e4f935917560e934304a672f9a997b905a601e20c)
(.win [0xa3011b11383,2911266476741,3196952570931,1414346650503,2460327200887,949093985333,3060663903285,0x3f6d2d3040cd592,6089122855834734,0x178d51c303e95ac2,0x970628400b2a42,1856136895173,0x112c70c4c00aa512,9868490584967,6675078868970094,0xcc2e5003f5c876,438845872579902,672418262733934,0x38fa0cf48a53e] 0x28affdcaa854d420d8f9eedfa63bec280962b67fb9d472ad76865d5af8802ef4375dcf6419ee438ebe3643225cddbbe76cdb2a2f4b964e87ae89eb5152768e9f51383ee475859fe7f030c30c7a1ec4944e68ad90b2dc47d28a0a48a8b53390e5010d1440ccf030c3ed288f0971752fcbe4f5714ce8e4ef2161a2c15e36c1a077488d0f079c625c88995c020cadcabc06ec1066cb22cf2b4487fa63144d03869f1a5d59bfb858b2a04506c484f4c80a8f248260c20685ce255bb20843208342b4cf844f630326d00cc14083d 0x1ec8f8c64d8c9ee8be512ca3952bd1b49ba8d71bd870742517c62f8be0dde7ae917498f9ca2c8c51f467f197b328176610321ce8d5c0ef5ae37d216c17699cfa2e2f3e609316d5c97c26d83d3682c9d0dc653133a2d6dde91976a8f4a5907624e8d01a20a))
(.cut 237761837931
(.cut 373317621469
(.cut 390497425133
(.win [37079298947,0x12898b42554d0c74e40f0683811d0fed1ac5,255401202563,17177102455,63933330311,0x4fa186042d1ac2,55454255223,0x1f85abb490b296460c09fd99e13dd162e435,0xdf4c66800ab516,0x6c581b3eb2f7eaa2d1148221a64afa2167a512,0x4087a6043cd512,0x767557c00b2ac2,0x975e7b4af9a694d23546b03c26906972310a6002eb4d8e6,0x9ed424042148e6,116387230599] 0x8cd0acfad27ebb26c59f32d13cf84225018d948d78ae2d3c46b8923db267841f5251826d3a9733c78ee3a7cb203d690d4881d2d58e3996c907e6d0ff50b9cbf33cb1f0dafa230ce5422b862a0d0019901cccb1e1929c2de68dcf7c7931b436630a58f987e424f146ac60412820cee2c6dc06b80317f0dca1961954389443c41a8a28e092a285ac21470b051d9f0b108d4c0d0539 0x209a68d27eacb3459646e58eb30c95f53ee2a416103)
(.win [0x1bd10eaffd30d0c74e40f0683811d0fed1ac5,700333169355,0xea13993383,2163509638023,0x5f805b1c05ace,343242295415,0x8c8a826043cd512,0x8b288e9f66077cd516,0xf327acf8cc7e,0x809079b376d5c370a577ed52bcf5f0ec33,0x6f91fa4042148e6,634673850821230] 0x1f9406a4acaf84de8b38fe20f5754a73c276c69a8982db94ebb5ee6170d6cbf06d54e3ea4aedbcf037bd218f51debfdba3ced5abe64077c275797933d5097caeefde2ea1b103235d151e18911bbd81509106b23f1cb005e817294fa28a22aa69cf0df5b76d5ba5b2def77e1ccae2a24880a330e1863d0f9c07fcbe85e026ff189af021d9f7c767811f627640f97b466998f50370bc66a0ead9f8998dd227259e149481c204d44013d4b4384433704811073b 0))
(.win [3258003559299,968396708549,3469373149893,0x186ab594409c8e6,3386135070839,0x9220bc904151ac2,0x17023b5e000ab516,553813599285,86062782378526838,1294126598377,0x20d87ec1df000b4aee,2274714989447] 0x135659393fcd036ca4bb0aef28cfcfe12d70e4424e20baf4f4d19feb82648ae0af13dcc1bb745cda38b2f7642a3f554f05d851ba4e4ecc6341648ce6fc89e996ecfad667f6a433e16199d9947fc5a315be5c1b4babcf4b3cacc3050e3a381cb317c1d5f50d4514c4b058ea432a10a5e9a00c47d91f1ab1805acd01965ca1a5150411244521a682e4fb305a90d8e1766e0463e28356d724470881ac0f4872ba00463b7cd3c690c2ed582ace480180680cc1207b8 0x7dd95d6e39aacc1c101))
(.win [9897405125507,3565317067461,5573261210503,216427469509,3034422560887,0xd545c5b040cd512,0xb665b83040cd592,2324039263285,0x29fc199303fd1ac2,6890534744967,581220539578254,0x7b13ece8c378e,0xb57543ec00b2a42,0xcb5a9e8d52a6e,2316174945333,0xe2fc664d0d46e,0x47249cf50371e] 0x533bec353673404c43b4a9c2b2e063b7f66011d530d86ede62d617af20ef00b236a39914c33751ba61947ffa3e4d25fec5bc52d7b5c4668f2afdbf001365b063952985717df80fdd1bc4f2329fb4fc0445b684c5570c8bab746ac6ace6404544760ff36ce0789e603ea07affca3b07122fa281ba78969ca47644ff34335a0c18eea3de6054d9abcf849d0419643d41e29477959c9744015d6d5eec7d0864aeddba71969465befb474b4ad12d9539ccb2120da7ae72361edaedf714fd1643d188ef002fbe230600d8c81407be 0x188b9b9f07c9b17ca508213ac63a748be92a357045fe52839d093a756c640ea78618ba86d5537440235aa2156aeb85fdb520f9127b6926d21c885b50a27273c21a7ca5a7ae9bee36517cdb27c9ce7c4766d45b34b22ab1e319295d583a4d745b35c6110bc687951d2bc31c0c2ab05ce317bdd17564c8c81c20c)))
(.win [1595816088261,1560784999299,550880266359,1143988340855,0x41dc90481c8ee,306095417272942,0x191df2fc00b2ac2,0xa7ebf2fc00b2a42,579860071765102,0x3c2190498d46e,100286411655] 0x18ee4193ccd593d571a8bcf51da2fcaf4f8361b0a119124cab662d92b0947941477fe0967ed0dafb66bc89dbf23c6b1940099aa507b811583fbec55727d9ea8d53035d674be05a6ac6e0f2b77661fc050096886dc8631e860238099117a18823be0f840347c46221d5a4ccd00c055cb83df309497e009b7a0d3b42804b16ad08182050d189b1d4e08089ae568a313890e1712014b6880d2a48deeb46284005b31a01f220b5c9642ac42c3f51830b6bc045b4105092c404c12073c 0x151664539c35e1ccc53e29e61a65a29e01a182)) (by decide +kernel)
theorem c189 : Covers s189 := fork s189 392380135277 (by decide +kernel) c190 c191
theorem c187 : Covers s187 := fork s187 373350652635 (by decide +kernel) c188 c189
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c192 : Covers s192 := w s192 (.cut 254971066093
(.cut 237790747483
(.cut 375469225709
(.win [426510390221,0x7177832492bc9,68854803517,32791669442,253848267330,1259128121,0x5f79f008d43e] 0x374a821b2102fc1689cb97e9bf439a435235bb49ebf90a4a19350d8df2a492a5abdaf2115b2e0090b1ffb0b3f12774638445a9bbd23522d8d4ba3a9910d6739aa2d0c0ad64051bfd6756d1191233aa225edc7127a0da7376e3be26a079eaaf76b2985bcfa0ec0f0526 0)
(.win [550137545921486,838656419992526,0x81b77832492bc9,0x79fec90093ce,954464807490,142591448338,95479973177] 0x252dbca8acba9364e06ffa9965cbd39a7469a0f452af6f16ca95e18b388f035bafb100b8e743b8a757720263b87e7fd362a6b67314c6a37457791ed51e0d399e2370fe199de052836ae31770d2c2233bf728ea8970d13130aca31d980f30301f990f7aa8b3d20511c0f1e0a444f82dcf2c29d101b1b1026fcb976b2e93446582440258a4c07a0109e0c09421780028714591185c641b8e8372b4d568801227020f09860b510253b00262904a11063e 0))
(.win [442488067021,76948654576766,358017215170] 0x6a1af3ef1e5f6a347d4e9df154a5e252678ffb1607984a65501d0e0f5a3ace4498b295cbd360f78b6c611f7539f9304abb240d154a062189c6aea009dd689accf32f81977b23d355707e08e654e7b628f88702da907d35bc600b36529d64c0f0524 0))
(.win [0xbfffd7a913ce,335817581597646,0x5b801e04913ce,156425595779,0xe30d79c0870ac9,0x920c63152a6e,362885913324142,527262998145774,38299576928] 0x7859569bd411363e0be55af8274b2da04f9e4b089db3cb1e1af0c8b923dec358b1b6a6e481b80ce8498e5fbadf5dc97d6a96c8b5f9eba70b08a36721f1d47dc05ed9234d7c16b2737d3417e284f14e6c66da5ae9187527c9a4e0000a6583f9bcd888a5804a72d2289e460a44f19b3280645c654fc008f3119b88822940022cd36b730c608cf605964a998e331d018f223041007000457de44df25f0ca110736 0)) (by decide +kernel)
theorem c186 : Covers s186 := fork s186 255205955309 (by decide +kernel) c187 c192
theorem c160 : Covers s160 := fork s160 255210141421 (by decide +kernel) c161 c186
def s194 := a s193 373350652635
def s195 := b s193 373350652635
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c194 : Covers s194 := w s194 (.cut 254970616539
(.cut 390501611245
(.cut 252823124699
(.win [38294334345,0xe2c0148d47e,55715349625,4732013693,0x44ef82d409e948d14a8838c39318a863892b92,121606247372,0xfa8984d2a7e] 0x1b986244b341c7829b0c3960a27f504ca44026cc477653731dddef28b2c9bb184913b9fa1f8b19e0a011ffd576a3d6c8d4263939e72fb2f9d267b61d801d6a74ae5b84ef9f3d1227e51f41022f1597d04f88c815514413b8152d2ce002db169d0209d50f365cc0d04aa 0)
(.cut 254971066093
(.cut 373350651611
(.win [0x3f41b14b3512bc9,364003535810,0xed73952b42,579236316281,340086041282,0x6c655eef0d78e,1143109375366,6182198365309,2482411984018,3385161492598] 0x87df4dfac13dde41ce9d16f70cd3d3e6926820fe6c4733b150cc3542b3f28277da08dc6625fdc8a9ce8deca22419e48176423bcdde1e5377460799f0a58fc371970d1f85c9d77be5852a0a5918c8b90666e4390911621bcbd07c7e66a3f78db0e90642649f30f6800bd99fc2208b7150c5fdae58f152483f0f87cc140825 0)
(.win [0xffa36cb3512bc9,596884401090,550103731316,828456094845,0xd44e6368d47e,279638230137,107180508265,300961813894,0x18d8fc8458da311102f76c14d596,384923272795022,0xa31dfd40d3ce,507884923071102,50430815356] 0x8d52935825a12693732a48cb8c6b446cda8f04c4f0cdb7413f408175e2b7370ab28133606f706173f49ffad419f1b593bd82aaf347c952f7d7ae9c892b1a5ff8b3b39cd9048b9a77cd1069194dd59daa5c9b57f954d1b9a4bbb77eb37b051bdd2717caebe77af8322ce0d1533edf21c4dbf4fe42d2c4666acdff8bc76a6fea02af4c4661c67ae9797f786d92bb247715f7d9452382d71171caa2a40615b0c328db6438a4d2ba8ec728798b8ce72ca59a8b4edcfacbd5956d80e4112b7416452cb2597853c934fbcac1101081206c6 0))
(.win [0x555cc81012bce,2527053032323,619684899731,166850511993,0xc14310498d46e,912161555561,0xa0a4de25d2a7e,784436753650638,619544814405886,919676683868046,2719243881597,1778218771337] 0x51b1b054621795c329a3aedd049f96b50a768bda0a7dc2f1e50d6ff1656ea4288d2ce3a1235025401393b653e9cce3685f6c7e56b60a3ba95c706116a9e67036748b29ccb4168e4198565a326c04e9dc747614d012678de557d75d594460804687f1388eb62d4b8e175d13c945f1e1a757bcb9183a218b835a1e33bb8b7d058b0a8c7a11a0afb44bbb685332f281691337560981f101349378dba7bef53b78bcbb805a3e20505cf6133e4118ed8325ab7f2ff80ea09245562450aa4a4b3ec1641ac1b6652883cc5631581108130842 0)))
(.cut 254971066093
(.win [2395158137981,780595416185,0x2c35bbfb1352bc9,1462894144450,0xea0f2cc479,461261857412046,300012328326,97962169281150,698367399314] 0xc6684dd9a9c22bc4940c552312f56d38fc76ea7768d696449214c58e6d6a1b0fba19253ec8f47b04661c14260fe7e86ceaa8b2f6eb1481534cb691f88b78013e8f592a17c81d42d09d9f2bcc8fb72be8eb412940c8cde4cd4837cff29ffabcf1af80c914e5032f8a8efe6e9e8439bbca7c78e285fead6044efd333c7737344ec5cac18745f5adf4c8f81a4f947ff6e338ea8d8e1fc3039fb25c3e466aca769809a050565e004c0f365cc1307b6 0)
(.win [253734734973,512027315321,372288810724302,486425308035,454095063165,409987263379,0xccc2ad812bce,377095217334526,347569702009,184197109126,56800368022,483097913446,372479241802990] 0x18ba47ed2b6b2aa7e84416db0e87b6bbe9b308e7f737b3d7c86ec7a665afc1f95134c63b5162f4c1d4b5c590c139096ceb30d5a5189ffba7897bb7c9f0bdebd9b9316cf3f69be34a4a6ba89a8800fb2bd75923c762f91a8d29536b15f1684362f12590b5109d3920ae1397cfbae680b52c23b8ac0bf1ee86b53ffd0ea011e35d0c409dc29e86d0cdbce71c871dd7da109ce8219a18d4d5aab33923c0d707b6bf1b39ee5025ba4ce74cc69c811073b 0)))
(.cut 373082216285
(.cut 373052857067
(.win [0x73fd02279c87e,275739626621,0x6d782279c8fe,28298809297150,558230743954,1511512654969,609882108144366,991006116883054,0x78f4f22812a6e,480675569128558,0xed4ff8338d,104357741673,102040654914] 0x1612741d1a065c33500f2bc05029b10d7bb922bc92d75915a3e5103c91958c61565d1e37521acc36c99bc471552b5e9291556e71c9cfe2073bae9a5b4bfaeb0e4f3fd1ddac386aca19436dd0c8125d856a818249e8ce10a6bfbfc33be331514c55be006d75e9c01f24f0f47625563260d14e27d31bba516c04da3c630a51abe8df9fd017380ab06e86abc2891fc9a1c7861389bda81d04596b148110735 0)
(.win [0xbc81d94e4d4ee,0x54af838892a6e,8093061141834350,0xde8a2812aee,2493625713769,0x31aae79900a7740556967d5789a7a5323864f8cc79,3241792029817,0x53089984d2a7e] 0x5b96876fad28a302dd4f5458f700fa892a7f9c058567510dabf550df9b49ebecc6f53e5609733e4a0167b7326f9eefe51a00a5685a5cf7d64ec548459b32f12603e0b81d7089d8b9c21e18802f5dc24fb140342d80322804e9f000db6d32399a2ac2e23912f800088922030189e10509127d06d30702bb6c827ca40c2c871b987b80606e0010008517ed46e2a82590674201ed0230ad008d5c80a154a0e52da41a297001b2d085664e8a49981724ec1cc1207ba 0))
(.win [782219396217,203091922045,1437870900329,600066530552430,29544532064,500385461133,0xa91f8610d46e,677513839061742,593750476532350,459403887454830,23153367110782,228584399753,909656362698878] 0x194a60d37c914aa12476199b28c58b46e3abbb6b668e842b40cb7c6f90a009b221f93a53b3725458a8f951379992b989eacaaf077d12fb458fd84f84b4bc488a9fd67950f41a669920ca62072992b5aad41fc118238de853301e6231143f7ffa86595e9422752429a8ba5e95dc91c416fdc26ab2ef1b91cbf6c88c6f71ebdb0c2aa93067df198cca43a3f0c941bf0f994052af07a7ada5da28de76a10cff70107deaa41d66441b4204cef0a0100611063c 0x618e546274d85d5a49eb800e281))) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c195 : Covers s195 := w s195 (.cut 254970616539
(.cut 252823657179
(.cut 373354838747
(.cut 252823590637
(.win [640345008252,3510431433848,3010386510969,1671992257218,0x4d4f0ea08978e,0xf3dc9cd586,1204387878278,1314311640972,2500501514953,2227653651010,0x483fde25d2a7e] 0x9ebc7045a8450f647ffdd88e23e010117c3a05e38cbf908a9be278e325fb0da64660738b1e2583f2b07a96f1587398589d39af5f960cc8aea1631ffb6ea81fd147436c87dc2a29b814efabcf701b84946ea1f71c00383fd1907bde0dbf1cafee0836fc73ee3860577f8f0b797a1266f489f5e585eebe64c1407a5 0)
(.win [350459577465,774453380201,0x38f4df81d2a6e,675350365304,0x63e1c90cd3ce,0x9d8ea0cd3ce,217609496694,418299381323662,482152884342,550856371081] 0xa706107abebd09850d0f68998ac509d9c238922b9e4ace84845947749b817c11b2dbf67b12abb094121c197f58af7cfdaab131b5d8ad9b22951a3854be701564853e51beb99301605b32d2d74e957023fb1c2c68412c0d8995cdb9163c3f66f3da47bcad8dbe202765ee5938c60ad3891113f74bab23d85d02c87f3b4acd78ab9e328f0c812c108fb1088110732 0))
(.cut 254941705965
(.win [736436644533374,6440966776956,1810857805948,2213158922358,0x382a778324133c8,0x110bcaeb8dd47cb0b9a514a7811f2ac2,0x191991c97b986d4a094a7311b2a42,0x639f6fc0897ce,0x2a9e708e5928fbc37beb269dcd592,586524660373390,6648854264468590,0x72f993198d46e,6170773632373886] 0x701b66330089f6cbdbe93704cbe992002fa4ecda54c39aeff76dbf9ef6797786760e1fcf8c453d9a5f917eed016cf0baee0f805a19c94df4d7a18d20b456c6186574996d4ab47828b4efd1c3ab005c3efee7fbadd892286f806fbd3e6f5bb8b622823ddd3c486243dcdb1758aeddd3449875d8ba8dae406630fd8d5e472c11c6e43c688d1128a8de0193f9e550360ccd6ecf19fe6bd292750752a1dcd391b20428018d5f025b4714fd1b590ec01dc5580196c0f32e790808b3c58a30ea2467335ba83aa7fb081307bf 0)
(.win [335664655682686,73431132784894,1128411244662,848164628582,951998564476,99229460598,512227054998,375801866364,727192777603,403299595266798,0xffb5f81d2a6e,0x5781da40133ce,762583808291790,0x890190498d46e,523775490168782,0xa73013198d46e,762893197416334,0x4ddb10495c87e] 0x7bc6dd917379428f231feb14796403f5be8f1b8ea20319eece0912e55a3605cb362ff75890b27a129b7c01d0b60a3350d2a4984544809c162346d030af26f5eb9f85a343f1b22b15aa96e8e638230a03b95a6d3f8ebe8bba8c87000615aff6028705d8f2cdfb4fef63a7dbacb204873522f216658bf6f80e7178f7d5f974450881de1f333e8001805545c4936db1c3251024c951fae01e0fadbff28f1073ca0dc1b90144d81a4a58e188f821bc2680428d9481207bc 0x4aaba4a725be498460f74a2d6dd2fcc5f0760d052597a4f517bdee73414203)))
(.win [0xc40a45dc87e,93309970534,87642417275,48145769747566,0x95fc5af0d46e,0x6c4ba458cc7e,38682137799278,49801225685118,8706978597118] 0x3247d63f6b7c18c7b3604291178db9415cfbaaf5378fd038009f996648cf7695a36352a56bbd6b2aba3177ae5477aca9e65423b8f91a964d1fdb3c8ff71123cd006fb14b97c7900fcd04a566e8894765cb54f614576ea11bf87a901c124f4121fb5a8bba694ff4c175c8eebdecbd49648a1289ebc12a7a5433785ab4c3d984fa7061ce179b4db4161ce7d63db9d38576317a4a1061c21b183945fb33e93045064121c80d0446 0x29225e5de5e2229d2e6e6a5e28e15a410182))
(.cut 252823657179
(.cut 238063376091
(.win [0xa3e68a279c87e,0x9b2dd5479c87e,5146976528486,0x3c2f9d6c497ce,0x3a2ac008cd46e,0xae4738892a6e,0x442c40148d47e,554903103590,0x81c4f3e692aee,0x6ab40148d57e] 0x10bbad327d54d6aded0b563b784c5cac243c7f77d2d5a585c8088ee7507269cc598d5956e4cf1df15398fafeb7e57de9aa453ac60077b9b340a14f1209d8de2932ab5a473fc5d82b695f8e68e4f00f9187bf971ebf4be34d1c9bafddba12074b818cb2f5c29a0614809b702fc97fd7f6f270f923d07fb4480433a9c575d74455bad8900c8c6ba55507aaf0c9c03fb5a947cb9585e2fb64a71fe5284dbca874dc5f62549cf84fd3046e76606115c972795aa1662a4306721281307bb 0xbba520766136722c14181)
(.win [2236490795132,70060890245230,0x45d31d6c497ce,6702374922342,467770131688046,0xd19d55479c87e,0x88a773e692aee,0x14ce73e7840873bce,939309369185406,0x549ac008cd46e,43038711010414] 0x1358e520e025b397fc0c9832a51de367bb8ae22230441f855d879ebcde7a421d019b5a99547163b25b0825c15f975dc971a2ef390d697d26bdbc739dedfec99b51a71ea766080a7bcb13ef33469bffeb6d266dca6b5dc1998052e10b815dbd8a61605595ff5dbbd1e7bbea5dc8903016865fc14725226892014617283430ef3f8ef8361d92a3dc89aba756aa365eea4647421af9b828d65860600df2d606caea4d4b1563e6d95a37f92471bdbe698df96b2852b669642930cbeb5b7a5121c5a02da12e100c78100b6008130742 0x1bb5168c2f472354950db17c5d26ba516c2127d87b083e2f7c60f84230043a32d5213a556c599c0d740cbe3db56b9d3c041c205))
(.win [76694428896382,0x94b9a45dc87e,468570804900974,0xd569a45dc8ee,718212490446974,0x60733e0652a6e,342240102001390,702492627227758,0xc9d2a45dc86e,35817032854126] 0x1d64bd8c00039052ad70d86c7748b7b61e90ca6f28513d7e6a129113efb2fb22e48e550421ec631be0e8d57458d979f9245689f14476d1581f959c711f8a03ff3abb2779d05fddbbc2c7f55611a69a33ba66b2e6ce18b9ccf0eb6e9c3c076d02b7c6ca5a21450d0020000c6206683062de047214c87910570d8143bc058667004288e0a1f708cf70c0ef3009a1031ace4d8a4402fcc41c3240c56f312c4d0c120c2b39138592f2e0cd6e202e0f06749102290caf6340e3d8714588387db45cc110644 0x20ac6107422b9be107485eca749ca528b2095b814d6a1438ce86217bd016203))) (by decide +kernel)
theorem c193 : Covers s193 := fork s193 373350652635 (by decide +kernel) c194 c195
theorem c159 : Covers s159 := fork s159 235912223453 (by decide +kernel) c160 c193
def s197 := a s196 255210141421
def s236 := b s196 255210141421
def s198 := a s197 235878136685
def s213 := b s197 235878136685
def s199 := a s198 390262086491
def s212 := b s198 390262086491
def s200 := a s199 390497425133
def s211 := b s199 390497425133
def s201 := a s200 254941706093
def s210 := b s200 254941706093
def s202 := a s201 235614361451
def s203 := b s201 235614361451
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c202 : Covers s202 := w s202 (.cut 252823656157
(.cut 392380135277
(.cut 375200332651
(.win [0x3e4ba94cdc87e,4535792200764,0xa02cf8b993ce,0xd806ba92866,3562076705740,0x1dd729651f3445d1072170bbc1a7ed754513c8,0xc1ccac9392aee,0x2a891f9579a53e,829580846115742,0x33a32c9acdc87e,8429501101754494] 0x872e07cbc373c10e7228e4042cc7d66644443b0e60a1b621f555391ca788a06ea4f31111b700421f189b22bb57e69d9b63d175f69035db2efceb815e69d0a7ed291249bbc4e7354093a0e51a7578089b086ba4ce4e48672c044d3be861b280a2de6420025c38a467c0cf25ce6cb31d80269016e2e02052c8f10620a831122bd68b41dcc0112a60125da245b2091a00aea0220378328f0ae016da0880f9a8c5a4519416c83c02641015dd0310738198d23874d46f04c3ee8025e9c302cb5290e8d445a9d0c51b7662ee680829c2087be2161463813170cc27500b83126c20894d2a0cc1408c4 0x7d7c1da6b6aab3ef153454cc20d949b6bd5ed336a8ec20f8c5f294a0f6bd1ab4130a52af8420d8bc1e204)
(.win [354770512956,7072276621414,0x78c462af12a6e,0xa991de5b12b9e,6440562058695630,6251196410602814,7498791681076126,28904606314,0x3fbc388b000aa519,0x2a67a1f8b993ce,0xb90383f3993ce,0x791dd63001084e41bc54ae9,0x75c7649392aee,6794533395866942,6559706148358270,9598316321818750,0x69ece2af12aee,575455298168126] 0x2740ab6cb6be9d9107644d9cd82ba22c9440c7cb56955ab48a31c99bb589094c25c65e19acf427d76150e7963705abf1c46d6f3882996487d5443d7de435e329702691e0608f46618620638c74420c8611c6c20e728e59caa2f1a812b53008a5472bc58f980c5f1b5410170067c8ba11d04755580db773c52fa15d4c0861e6e1c5f2e300bb48253c4010e9f409b4c0874a8c9043d6ab0228f9f0609b74e3861425475405027b308264828673d716a142c25c26c2015d6106c13414c1408b8 0x4669cd0786182b85b7719be6c8b5f4a3d90b5920bed93393a869be0e9503626329495a397c206411351b64eeba9e1873072032a12f599765d15ba2a0bca518b6924b1ebbe8875939ce838d20c39c6e09d163a0d72ef184ded740b4eb45f58b1c775242a3cb50429484be55c541c20b))
(.cut 237757717211
(.win [0x30680d271f12b30de498f3ffe09a63c16ac16ae438,298859916348,0x358140c62f45c65e327137f37d83bf1089105d13c8,24708715468,492313850759,0x6039ef2993ce,37922961204542,0x21d5a50e0309d21fdad27db67573b4d512,0xf9ac49392aee,0x2d5d650d861b23cd596,246932162679] 0x10fb63272d48c36c9db98535b3f8e55817bb10a61222b6e9b79eab28d3109091456bea44b85e8dbe058133198fef3c020d8aff38bb059d86e0e8a832a661b46fbfdcc91cb650750d0a75a7af8811ce5cecf3f0561ef0b126bb0154996ec50fe7deaecfc5f003ca9c86a16a4841e38265f034d8f5168790f8609500442f8332b82903a441c0876630a0e0633 0)
(.win [7474454795212,5507982936183,0x6cd35c579e53e,8610074053944638,0xb41ae483387,538631566103502,4718576871526,6187252803686,0x4b87b7a8401c876,0x60db9f8b993ce,0xa5048c584ec3e,4674193941177662,0xef9ab78b993ce,0x83252c9392aee,0x510776cc52b9e,0xabf90fe652b9e] 0x14e71f9cbbc71f4c3f2879fea789aa1c1efc88db376ef4d1be2312b3fb66a3b5e925734f7a492eee3019207cb164c548b11f93c576555097fded2f6d21242e133874b488a27ffc7406ab04fa9e903955290d83e492b974d32296d6a5fce010114fe5db71faea00f7c2a0a5fce11328a249c47658f9f7eb306e5da77d982030556550d9e43c5930221267e8f8cbde249d02ea6587808dd91a0ecec403a432b3dc99212c954215b09feec4849d5a8ded93bbbfaab6fad594faa6f9edf3b2f4a04600b05d218a1408bc 0x38de3610849d09ca4e6bc1341785b58eb2e8e53fe12fae73b46a3a32935d303c56c24e92d5abe2464077645728c6ad73a729acbfa97193e1283df08c1f5b2907461193671941af07613612f80716df1466b5a8be2f841d18c64f7c001fdb07c6308d5e672ea6b470a55ad9458d64a7508f67e4d181e70a354fb88144a90632704b632b582020d)))
(.cut 392380136299
(.win [1124782599228,0x13c73e8898da3ff46d00ba05811ee438,0xeeadad13cc,4629063823338094,0xc49ec7469a53e,0xb8b419fe291e7c2b913263731f57768e0a3c451ab2a95,0x4c989abe12b9e,0xe1546f3d593ce,0xa6586ea7593ce,0x6409988b1c8ee,0xa1a288bccc7e,4716573779675374] 0x169ec98ca0a59066797088d3b8062c94346e6ef8f15ee7843ebaeae34f39036fd59c03683e5dd105fe6a3bccae627bded206d0abc462dd0508592cae3d2c58ba15a4438da530b0024ff920b332aa8f178559e1072d4f8bed3130a038b68019152818653dfc11cc0407000c78fe3d7d00c499d4ef5a3b1107f9ef60406dbf09cff7499d7719a901302f71a29eb0981731c63b603adc5009863000882d8d6997002ade65d3680122c80c589144213d405f0e01048ea01509f0420e3a44f87e90777f81467700716800c1307bf 0x6c2348ad716c9ec946234f25e1cea5a8c9c17abea9bdf18b6318be317250c6ef739926ba5483c18204)
(.win [1629409799228,0x40bcb53df9115b5becb43f55c736209d166e438,0xae3b88bccc7e,871989668844494,0x59751325df1f04e87668bd81d124bd5cbf513c8,297666417612,0x2d08bafbce00f9383,0x1d7a2f6a8857948e6,0x55f97c469a53e,0x6020deb41967f46208eb8a603a53a19d12b2a95,0x5e440abe12b9e,0x92cf9e8d52a6e,409747220084510,0x8cc9dd303e9c8e9] 0x16c54d9bbf609a9bfcd7c00cf431febefaa0c9766f7143c3b5cc3d8c50830a8cf0cfd8ef76fabf2c67853b0706876eac1c0a2b45fda99eaab16ad9dccec98c2290f58754a2a4006634f679d2aa7103591786ced59d767470d4521d1501080403df9840714dbd366001cde62ed8dda8e82516c39436b8338a75500ddf91b30af47bb0fb403a66b83a9b5eafcd063429ff4841a6c69e05e81a763935d72cb2806b4e30d8758dff64f628daa9600328508bf74a314100a1207bd 0))) (by decide +kernel)
def s204 := a s203 254971074285
def s209 := b s203 254971074285
def s205 := a s204 252823133019
def s208 := b s204 252823133019
def s206 := a s205 235647458139
def s207 := b s205 235647458139
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c206 : Covers s206 := w s206 (.cut 254971074411
(.cut 252823656157
(.cut 254970607467
(.cut 252823131995
(.cut 254971066221
(.cut 254941181805
(.cut 254971132763
(.cut 252823657179
(.cut 252823124827
(.win [0xbfb02a513c8,398535957189,0xc0bb78413cc,2089523139681,5003851388005,5627049749058,6149869742786,9446972249490,4948623832696958,4585151343489,4803969541173,0x5c9ff7f09e53e,979804935574] 0x19be6c5ec287a21316869e6af19a9fe87e297ad700af74f0c84bd07a0c6baa516d921dfe73f4732ffe66810169a074ee00e78ec38230f8f57d61dd528c2228ba42b6371b88fea0de07a4b847cc8b10813a49db751a356ac556f8c4231c77f17752a18de8cf7d42dc41c316fa1a4c092a24ca088a7eb1f5d950753ba89a48205bb9eb9961b0e562f7d35c83cd1dfced621db6e0e0499e4902007e194f215f28c05d0919834863671084ac3208a1501528114530cb5733504071620f51203a5208139b41ca13083b 0x27a641f08c27183632838a0a42ef8c14e4ceaca4419a4073afd92675495e01e203)
(.win [949668352968,698702681490,374063551762,904682875458,115390076005,493220604006,863125973889,1179967034316,653496017973,62416016481,0x3c64145acc87e,351407893418958,283243633550654,130519931589] 0x1e5cc09d885d9c81832ef998b94bce4ec41994f2ecf45fb2050d0ea536015712bdf1b85fdd38df8975cc0ef241e9d9448e40ad0ddefbb376259887e1470e5e2b41ef4439762624367c9f75d5cfde31fce4a3b1280a940988aa922f153ac5a9606faa08b9609f2fbde661143844536ac10c142e89181345167e017500d6f0d16719e3ace08dd38a44a20c7cf766a51ddbc814be6394a0a54505b8d107904157087be0f053882c608a0f063b 0x7090ac5eb7c9cb8d28f76e1893a8679af2552e7349cd9298ed497064014203))
(.win [4577714072636,542536133692,5603143719621,429200037138,2606480545170,8470600428098,5904552242049,310448264598,9360460662215630,2808967648357,1783167767649,0x875421fc493ce,2199340240998,9899730685502782,892974999958,960532932710,1394337999923,0xa1b669590c87e,5431586024638590] 0x74bc92227f620d5cf074608d6483ed8e1d2835c2877cebb6fb40017f3c89e82889a0a114c1688d327edf5a056009ca605d9af23179bce6c58c9294dd80ea1eca5cebe4f152908287ba33bcb1c562e2638e728d78a1b6e7cb84ba7a3c5537db5311812e147ec3a80a4279d637db520e292ae9a6c4440779d9866c6c2975fb7c68bad6df76ed0b14a19a036c2de7374f2e44cf4c299e6ab9de83ffd5b5162815b327f3d2c609e490976207f68c118a1b45a5bb0177ce91ede242424e0ccaaa49319140249c0095108a1307be 0x497346308c6af4431548dccc3362cfbb6d8316f0599cf939f145533d453a8639f273e2ba2e5782cc8056a2a52a298c69699266dac1ad6c1b08ca720d69316b19683cf3be9b7533a576525053a109c41c208))
(.win [0x758421974c87e,2095648203829,8007586784309,4554101889733,0xb475cd52a42,7399228910465,4067259880854,4778334710844,7256803551253454,1774412944486,714516486853,5070600185877454,0xe5aae7bc12b9e,0x6704e5fa92b9e,9919282359355518,5851830824838462] 0x42fad41be230ad0d44431c90e4281a4fdbe0c73f67958918b29dc8533424b04057eea597bc00f4e9523c1192c52891d6d15fae083bfe784f9d28e6224f225f1753fb173a8a3dfb73ca3cb7d33763ab643f56c12492b3c6ce70cdb3af61498ebffa11859bc9b66dc3948569b0212e56a007615048dedc4050a2fff7b0665c784e677da5de0f5a3a39515bcc4d433cff54afd6d1cb728c721ef608a5935a034d41730ed65f093307d9818e9a01691339f9ffd48130836 0x5ebe14f784e1cf70a170df742105ca0fa3a5473405fa0f9e7f5b3cef63580535584aa9929b339e3a033937e6789a859b5d6b05f8a752541534c9cfa50152a2ebaa743350fb5a20cd9f4b3119361152674107773db2aba14ac189701f6c32f551320e5c7a75c4bdd073e0e8ca518b9e1416bbd5af6414e85290037f835e9359d65c713781f6bce5fa2db5b98ecd2e999f27bdee83a3084a208fae91a340ca3d8a1d407717c93199a31cc54e982c05191e86b693a0e94820212))
(.cut 390262536941
(.win [2308906488776,2201350837196,848708887605,18095072312,788834380860,1547288521282,0x8548c5292b9e,795709068690,314274269303,0x7463c187fc1d21c67a478abdcac3acd596,374092125285,0xff88c92b81,411325208061246,5779303061] 0x8cdf68ad9273d04c4e53591128befa87aa4a26ae9b6cc72ebe3e63e0f85c3dba5aec53226631c5196df5d9edff20fec899a2d5a648c473c861fb97a7641282eb81e1e9906d69a449ac9939d5a04ff9ec9369eb0840f70083e434b391fdb01ddff2b9c07a3940a7054616e544fb96e234bb0bc88fc2a8cd6285f72bb65e8493fe24b157456ba5138dd35e15885065d820ba4cf1941ee14a85661195f88142c509ad9e1148808bc340c5710a112c80a4b414c014508d32019f8a13ce085b610b14b101895284c93e8a5a2a30c110745 0x8475a8287a7b663dcb177810281)
(.win [0xc7dbd4d13c8,5439724022844,0xbfa571c13cc,2824058283061,8342843238978,8041248663654,0xb5063a92b81,1644260567446,4055035598226,4106091549797,8236534936455,3115037542519,9277440905553214,6561262892782542,0xf30715fa92b9e] 0x36ee0d749fbcd2eed9caa659e6f17530a152f0ee32a8cde703bc05f2fb806bc79a163943a9f32282aa4e8693aed346414359d32ac71ab38847bd90bc8bb5ca3c074e47cffc43448a1e3048bd45f23bc6143475aaf6de3b23a26bd6fd46c4a0352f3a983db07f89f93d98fd3fff6cc553ae3f5cfab287ecb88a20bae2a53f3db7015781adcb3d6564093762bb3d8db77ec3fccf4bb7520c3877a244cdd61c394c105d8780433cac3463c20146d9909c01a49140a20831362048d124446b2e0cc140839 0xd0d4cdce72693abe0e78032d68e8c994450859fc20df559b189646b88463513f18be117c1d27ba120c5463214a4eca526919071d32728c5b28552a55c20206)))
(.win [65769124744,343409680264078,172639464133,130331519682,35883291307070,123404588438,251821868152,426281609794,0x77b2bac4cc7e,126895891509,0x8961112d93ce,289588456756174] 0x105dc424450932cba778e52007be1df486a15f2a8ad5ad0419b6d40723643bbca8a013e6e9db7b89531a3efa837d0ca66692db66322737c44ed761847c316bf4d4acd2b55ee25201fdf179c6b458ba441f34e0c3120e024334756777d3b84920a89078116b3f17096053083cfa227db6f1ffccf968070080fa42608ed85e090ff2a3a60c563a1b7e800e0005a2091d185101a0d6543075b00641848008c0e05bc 0x34389788677a889727a15b316aa4d9a414182))
(.win [2353928694844,1232418182088,25722676280,609418291906,125697075778,0xf570612186285ac2,0x6a325314bd92c33bdf362e38968815d082da4e4631af2866,173131539509,368035288165,96920982930,0x1eafa1927400e91c6,488098615339934,109692707893,420271571445054,567648852415438] 0x9bb1f71ca93296a1dd6be8437dc4f8061a6b504eb313dca98999f957673ed1dc8a363f1ca64422aee497ca6621b4c7c1eae4b812f3f72be9bf628918080dcb1ec47f945262d7ecb7966423dfa089f883cf9d695c5c57910776c819a5921d4040d511f9aeaf18794fac0906345083164ffbb7b52c6f1fef72bc6276fa0192e646b38c8a3132e89f716abcade9c1a5a093204def3c94c043a2943c9c02407477f88390d1d68328e85304ff01b82a007d210dde12c4250d3610bc641002de31d08272a52d29c2805408a1006c8 0x1419dd75ba549cb505b811915ba739bdfa89dea03be28f4392a7534fbc009528bd4b45198fcf61af4465073e2e7c2118441a205))
(.win [280032515020,0xedd50da435,1313572219964,0x546be075093ce,1490972650178,539819824530,0x38a45acc5200e92c5,420087944260510,655553549935934,0x3ce3e0479a53e] 0x4f75136ae7ab88d4c9625b2bb88d3e3c91b7ca4ed89a2814f16fb5c64477d85b9d4e402b29d9fc4156d1f41cf221edb24eed622764d5d97f735c27737cb7fd4d8dda340381a6c685e360b32b9062416417618e718bc9e3365865c9a3429aa0a6679dbb4b41c5d943a3c024e0111394c3ae0450d0b0b90664746af23808974f72b0990213260441378508972786c80857701e2343d11968d0adce1028928a16e8e6bb420ea8e146fad12f308008ef818700a243991cd02ac1f684060b40cc1106c1 0x3ff72b92c72c8de0894da6ae4881a102))
(.win [2228511665212,556112239432654,508424694466,0x72c10fed2b9e,720193246309,748201728709,1353768839746,0xa86b2e309f9f0012d8ee,0xd3aef15b73530012d8ee,390420633855294,341730464712,0x5e8c8026c93ce,459657396693614,0x4eb538fed2b9e,324978666673102,492386846297214] 0x9ef0f1408cac8131fff5445804251db58253cf642d1bdca67526e2558e3f5104f2ec5639c4420338ce266c1335f69449e73deb4e512c28c0db2813681167d046acd71a3a302774b18ff701928f08db0c07907172818e2c810280403081071e15a512486104cc4e0a102864e080147dcb7acb051e58e89132ac32016010344a2447aa0b0dcd121cec095bd0a05e4336087f5ec52d429a0eb2412900033a180b026034dc5f1fec581d154892bd0003c421d360071ec513b10085500088b40ed8c006b80838ac104b8201193e28c130745 0x1553142124fb11fa6788b5ba716b5cf842338bc053c2099cd735d2b0a2e3cd420f841f07c6308bc09955c99cd518a973b4c018462f739527caf094017fea4ea522d4ca287dc1e207))
(.win [2444100965320,606741281236286,945617902277,963845263303998,955758767164,680677151692,0x45a35c7a01b600f2b3e,1796494666434,0xff8ced2a42,0xec9922292b9e,357964213725806,0x1aba5c78fe8600f2a3e] 0x2fc87b902db242635ad43413f3c9b9cf0f49d4bd5c90a8247c0655523d6e469e950924372b9961c2b042b38609cfb39226d08890b5024528804c400559ad2574296920c379380c3f16b765223888de4c8fc648e5b859fd3ec828a5451fb8d6244eb2c6dc34778bec95b2505516772f731ff55d7a2396f4a0b6ec0cd9fa40b4030df66a01aad08e9503a3822e33614f30f0d04318a9396b0b8fe986041166523114efc423936230ee18a3c849bec210e6f2c00082a43cf096fe0ca13073e 0)) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c207 : Covers s207 := w s207 (.cut 252827319003
(.win [0x5919f0160365ecad5541bcc,46460091765708,6914245749820,533597987329342,0xdd525ed2ac2,0x6ca082dcb0c51b39155f8c33d0d9d3b3312b2866,17777942145602,9970556697389982,5402037907147902,0x2a48b122292b9e,0x3cdf13f689e53e,0x512d39e8e65079c3ab089ad9ae0ded4fe,812312965977038,0x412ae99c8d3ce] 0x27028a53af047b7f803dbdc3f16d9ccf3e8c8bc7056c31ae84742c55b5e474f77766884cc811adce7c1c2824270d2dd625ed08f7e60b6f8afd87ffbd64d8c869b8f54e16c13597ff8253dac21a741cd3fdcf868a7d2ddbedffae4ac88e7c6f876638e08184658e9355e9b8f34beb191ac1aa4b6015488bbf1d99cfd1cff14b33508d93167dd888763d3752a240634682c15a26ac9efa63bdc641f58aa0228f4bde55b0b3329f27b5efd002bfa6ac61d331648395e08e5d21434be5a765adca83f5418740b1428bce68019e7830421e800e52c61465a1100e15c49b6e9945b16e28c160940 0xee60a138246655308148a522779596bb27c167d98de8a438fa695197a372186296d7e061882e8d89e39d17579c779b6e0a626e48a459e6a46bb6e38dc79f85f8208619018286)
(.win [2077139495996,2422999421900,3342931858380,368872033723710,594306476610,1341421071042,0x12c8ba97967dedea9ce7a0697d315f2866,0x1602dab82d48a75db0392adadc0e58d466,881878422930,568997108305022,0x45b62c1e9a53e,976477836602430,0xe5cac7292b9e,0xa93eb22292b9e] 0xadcb3c23d29dbbb2be6915d4a2c4b10050c82e70b7ec4766fe1822813d77019c8330ddbf8f9d0c7b3926711440514fb3923abb4c8ece0c20bc9de23a0c0c1eea6972877cd6cdbb6cc011eb1bb7e617db8da9a9d1fdce601155822f2ae9dfa4089b5df03cda9ce189a86f903cef835a2fb03779b02f3f9362cc08585dd0b290e1ec769077be28733436bf4dadad5dff4e060735687df18f2c81fa5937de14ac2e739cacc8a723bc04fb39dfb13243e1f99cfaf46424d34ef20000088812073e 0x9bfddad8424e7bdef94c5bf7428f7de0d4c6b47c5fb2845ce73e6f94dee4cda6f842107c25273e20dac9cb9cccfbd53342405a79b139ea346ba477b77d173e3193a2e7ca0e07559385eee92a3074d479f42308424e6bdf08ce6588c62f7c20f7ca327824d682eb55c4ce7ba960706312318186b4d746004cca92631e673dd65e41c20d)) (by decide +kernel)
theorem c205 : Covers s205 := fork s205 235647458139 (by decide +kernel) c206 c207
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c208 : Covers s208 := w s208 (.win [0xc4d5a9474ec3e,2946499898429,2148403057612,2120876069837,1902090988226,351283448195822,644930483833982,0x4d15b1269a53e,749742380624494,0x6b5ed76596c3e,0x6bf1b8d252a6e,0xb5e474e92b9e,0xdd3b48d212b9e] 0x197acfe61d09f3af42495f3961410137808ab18a2b16546943c2954b1ecb8c3f9d7c4e3bd5f8cb540ab1dd23b55fd327d88a612a15d513aea059e6485a143ac9926df5337ed7be19e795eb5445a37742655e062ab99f51e64290761ad7ceca2b69e7b99f724a98cfee1e022f0142c0603205e809e2b31282de92988719a5256e1e402621c86cf5f4307279b3ad172b0ce4ccba52012e632d451fdcc1d4cd008a8d49cf57c45b562d0e692fc37fa8233be7d59fbabbca80258faa21702da621a62c5bcd41b68a628570038cd84bac208dc2e00af3d8a5cdd00a130846 0x765b62f841b37bd738c007abace75ac16bcce6e4106a8ebff6526d1c672c3ac566684d0dae6915ae19d426f7c20e7be1194411ad2556367094aaf8ac29e519084a1083ab1934002b91a8afebbbe684441e208) (by decide +kernel)
theorem c204 : Covers s204 := fork s204 252823133019 (by decide +kernel) c205 c208
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c209 : Covers s209 := w s209 (.win [0xc958f0400c0870ac9,9605724487293645,50879318272718] 0x57b21254ecfb30ccc7827befc18940c6fa47b594e1bd8451b8480547b195fd22bc7c8fb43692ab343ec1489a32da2068fafb3c69744220f5f0589d65ca98a46240a041f 0) (by decide +kernel)
theorem c203 : Covers s203 := fork s203 254971074285 (by decide +kernel) c204 c209
theorem c201 : Covers s201 := fork s201 235614361451 (by decide +kernel) c202 c203
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c210 : Covers s210 := w s210 (.cut 373321283309
(.cut 390262602459
(.cut 254971066093
(.cut 252823133019
(.win [508759184330,0x1adf871b5692bc9,4673309774796,0x893cb9b570d5c6,863419067452,1137518365754,1411429483641,0xf8f2e52b89,1307791906194,0x5be5d7a92a6e,0x7f5ddc0712a3e,656194480962] 0x262a61276b6513d30adcf4892f479284c4cfb3a52aaf2b2e488188b0832720b33409250615728032682c00ebe99e9efbd42e152b08b73a60d8ca96a8f8a94190a5c7c150e7a06cae6d4d8bfe50d2917fc3f8216d049bab8787c06071c1cfc0ab229103c4f6db0f83052442a4a1065e5f19076d907568ab6f7c357209c43948c14a810450996ab4c0f16938c7e9c65660f67ad302f5dc7ef1d1206934e9597b892f95b4e8859d2fd183480c4927b10da6aa120739 0)
(.win [0x28630f9b5692bc9,1324341578810,44857720155454,504586880121,0x1672c51b570d5c6,58667357586,544386038442558,547100633922,677905994701,0xd2edda79a53e,836424705877310,667028914760766,120031071353,0x6b20940656c3e] 0x42bb3addc03654d27fc33df7c531159b41f5c12506db1f7c4eadefbefa64a3688fe9df288d29851d934898a6282f1d5ce166e83e95f9c0659728c7905c4eaf1e3ec10a552f6cc533d17477b854a2c25f6f64e86155e886da822f9755ceb018739368ae4b53d1a6fe7a832da683bba14f48bbefa6fbd337b92bb691f488901969070730551e4d418a0caea007d17194c9b99aca5e0b413764192fe4326f50d2cbaf770187e3946e89b29e8b4d50db7f8afdd24781e0095a5084b4c17954112044103287326800a110746 0))
(.win [0x41e86cb9040513c8,502567115238350,0xbd4dd35812bce,5685632827468750,4400167588810,853411697612,373739539514,0x4a24a553460d5c6,0x60ceb5703f4cc79,0x91e8cfe8e4fbac9573440eac5a3f0a14bfcd596,0xf63a7c469a53e,5604672696036254,363253779578,0xf144f76612a7e] 0x595d90e49fc6f6abb01fcf89e482f13862fc087cd36b72f717b898d22d2e7fd66045abff4d90cb22e956153d1fc5a8bff777e2279756a8e01f6c93ea476574c8a18bc841ed7afc86982f36d3c7a77366308ab70fee2efa230e14e0194c5d7f0e405732dd909f35d0a06ff5492622a27124a8d4405a2680d8aa4901fa08843b10543880d943fcd20cf7852086bc18582c40f33a0020ca435aaa4a1b81ba4cea4411d370785d66003c3440563e138150e01688e8037462029f782c6db020c21c2a24221000d2092e9c102104261a0c80526653512302dfc8045bede0cc140843 0))
(.cut 254970608347
(.win [1495059578,479804068810,0x2181dff03f4cc79,170526577612,0xcd8635a12b9e,70963219514,347847474097054,0x53fed53460d5c6,0x19a5d5fb4b73709210d1c6,439196134716] 0x3cd528687d4b97a9b7995bff390634c58f2bfa3a41bc4a736eb957d9ebeb5c18dcaf01bb35cd420ac4e1638aca69aef8bd26424c7f19ad0c1b65ff0489b45e5f7f0e04bc7c103023426f844d08c09b9f1f13a856050009d93c5e3005e3ec91341cc5239052d06820d94c520f0c1213a1d0a08627d9a7c00013a080de800a0b2126c020c20058b2c3a9e3508c005d4dba7e0310c8500ab006b80007442dec30fe020acc02c40808a101026a80eb00665807a98c4f3001d7902ef714566002f8280a4406e90c603084e860cc0f064c 0)
(.win [1708052499514,1102396068810,2713323377612,696329346590014,0x66e31af03f4cc79,0x6def753460d5c6,87535072412379190,327307022930894,0xf7848d252a6e,0x3df4475b52a6e,0xaaf435a12b9e,0x906048d212b9e,73291309378622] 0x1774e51c7bf6f87daeb4aea5be92864abc163ad02243fd33464306c6bde3e0a9c3131425903d75f02139d9b12a4ada9a7e6cca01290d2e5e69ef9d6388e82407268dd8329ff59a95c210107bd08776cbe2cc33c591e30414160b05b00037859305916acf4447c58185da5159ac7441e9017640b86c3c55132141f9e1338ec11f6d78580080a61c08dd20aac8745232437f68514618686a3a0460592a13d1010048786ba181c6448e0b63a609229de244444050302208dc58ee28552234824676292132c090aa214c1106c3 0x103d47c9ce9422ea560e15a3e0f7becf52994bd816c6ac65254d8ca624a0473f2e841114d246bdd7b758c1ce73e1094e5003e7dc7948cf9710b4cc424ea42104dd908b6b2d7c3e50841b37422f94432319ddefbb9f5985f30445e1363210846b39bc1a20a)))
(.win [0x66840a43e806d513c8,207845921740,0x1bd857c0b800ad3ce,0x7b9df8192b9e,0xb65ae803c4cc79,95430694275,160784763962,0xa9a4a81caf3a0172866,0x12c5941b5fc012e438,0xea9da4192b9e] 0x1a7ceb5bba94ff385b583123ea7cc03287210c21a038880eb6fb06080aaaf277a4bfdf970dd3880426c141fa52e7af660624e0e6dbcb39b7feacde9239f38ebd194dcb90d4e4faaaa0c8de5ddd7634f5ebd18b706ba55130fa2c6379773b957cf9084792937134f822e63cedab2c50a311ff84969d7aafcd16e1ea1be2ad2d0cc828622aa512c734ec182e0936e38853811404c34e9801d683e970380a09ba405ee0b123040765108a483bd2163320c43a0ca994bce267acf239f0b8bc4e8e00d460c80f064a 0xf9a881861c599a696b17408281)) (by decide +kernel)
theorem c200 : Covers s200 := fork s200 254941706093 (by decide +kernel) c201 c210
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c211 : Covers s211 := w s211 (.cut 373350652635
(.cut 254971066093
(.cut 254970608347
(.cut 392644376301
(.win [0x43346534612bc9,182270628810,177131539578,152096787577,530920844169,696176659514,222875665529,0x7775150857d2c36,0x6e3c37345d2d36,195533810498,0x13f0f95a4d501200ed5c6,515217824715,0x133b2e04729200f2a3e] 0xed5f3512dd7817aabb011f3927d599a2e7c0c9b55eddca8d34a37754688ddcacc18275170c1916b2f591eae219b8521c2cf07cb2fd62042990dc1f3c429902214cfa2820200885281d4852718c7fd8306d726a0c98f9fc08f9fd4aab0004ed3443b0005f4e2561470a4e50e6e286a534eaa48047f112a4c289e3e9cc1006ac 0)
(.win [0xac7d8534612bc9,6634148810,926812017612,941176204169,977981459578,808898579514,461583756161,475976199228,631471657212878,0x4f411ea705ace,0x1c8e588c4d501200ed5c6,0x5d25b659200ed4c6,625266705529,942644210498,0x1724f3230857d2c36] 0x4b891e10cce8cff7b4e6916413598393dceaa8d0586d94908ba1390cd3487799ebf3f77b3d9f5852d5f98b72d21899aff7b2daf4588f222b990f5b00b8d34abd719d4dc777cdf5dd7430640e48149e0cd20accf26cfe9f3087341d633529f203b388cb9bfe6486e8ee87cccb461cb8c941d335a29a39c81689b8a6512f1823abac12be3c432500f44000e5c6ad8ce87e0e1895d3215200c6a50de454db5c983819b699f0c0ced30b2c109d2b1ca11073c 0))
(.win [0x6f2504b3512bc9,1209876900924,307428061473854,1824076665802,1204790825932,1662921526393,1980296932225,0x1a61d29bd6bfa400ed5c6,55415460961,954208404601,0x3f92283bc5ace,0x32dcbb4a23a400f2a3e,0x9a1766ccb97d70d72e04b53d93c3a61221a536,2127604034370,0xb96b465bc5ace] 0x840c229288154237701ab2f4a29bfa809a0092346c42a2308683755305d1b0239eb621510cd047b6191af3b6c54e27c611b535cc4a5946396efd79e3750c8a2ed549b91f97c0522367c9e580293596490e5d660578581e8db1f23d2eb2c0fb74e657528732efa2edb1a3ef401f8465dab38e58fbe8cb1dff757ca2e49c1ade583b6410ef5061af79fc1b2b33ac750a6fb132b20425a1cc7652f007104910b20fb7085794011adb75bf5c01bc318443f82a1ec00e33a0ca1207bd 0x52519d6e4934ac1c101))
(.win [0x12fa546803d513c8,738140165068,409949965226958,30565151615950,412040850492,0x298fae803c4cc79,406000553082,0x420b5f8192b9e,0x984de269c0872f3e] 0x2acb8879fc3f0cc176dd3e687cfed47f65f3e0c3b54c8b3dc1be72552e708a02de42317e7216b2e9562abcf9d2b5ded6f9b431e27aa31a891f3d41bbb3c611452bf66bb051d0f6b7a27e34a4a732104b2a203da69d8a7a66c8b103dd51d68b27a3aa5222ca3884802d355063a7eb2c777611ca86bfcf2b65e1dfb80e1a6ef167f24f8979315c90e640311d6ab7d69f1150a026115e69680582df1d83257fec1b9b26cf41699157dbf919ae6cb379646a7c25e273bd0978c27f750dbaf6443be06c824b39c43c2cc6130742 0))
(.cut 392409570011
(.cut 254971067117
(.cut 252823124699
(.win [913221354543822,0x8be48f3d05bce,0x293a0110dedd92e85c09a52c8,915083926752382,559481987869422,966236908098,0x488549d29fd3963f8663df72fb86c7c,798412074044,0x58eb68d212b9e,165386988354,0xe96cd26a6f18f1b1897ace0ded1c6,998797268370] 0x6f1276a0922dc1f533bb2d194ad7c19433964763bb857145336d3f3c3fb378f0386bc20b38a2e8c04d0534ef430e16a105e761cea67b55a6ffde10de56265f78c31b5ce4cb3df61340336f757ebd55acda5305bb0beab8b3689930c39ad74f332b319f30c0f4602c9abbe092add8b681df90bf46514155647fe4ac458e4542e22bd48f3bc2b82d856c1b7a1f5a411f6712772457ec4d999244442e680bc1b03de802bc916ffcc4bda0425a9bd524007f4f871bc8811073e 0)
(.win [5779097457612,2754007559228,2603326188354,2119670508098,0xe8a45c3f9eeb5127b058797311f2866,913600468370,827133842002894,9877247598025422,0xd870b8d212b9e,986772669487822,7395008460409982,0x3d5e48d212b9e] 0x47b75790dcfa5b8cf906b4ba47358afce689a963ecd90a0cb0b3df180e9f95eee2b2378fcbf153e54d127dd55a2907d16c9ae3f9b032b08e9e15f16fc827c861f6944886283bad969984ce25ef66fb9fb3743e4ea61c9b27d99ee4c1a038fbe8e693603c8e34bc1f07418f38d89b43cebe3d793c6bb41b69b0f0ca7f5712fe61c4220de27ce36be15521140ea22e42282d720ed45f9f704669d41e25d357badf5ebc964141ab43cd2c14214be222efd14b35d9df39940ae97847c3075638c81307bf 0x277906be337be71abd8ec2fc5f08ba318ca0d7c4d74b7cef29b54e8b9f2104c6959a1b47bf50a3138d29424b939f1935f45576a943bdcf8ae7494025919294b4d3f23b4f40ff462c63573d454e54d17d783e50949b65ae1217652cf654d1949b3a98288facd73a1ccd5cef501a3e926ca694b992ad03f4f9c5d292d6e6ca730b8158eff1f24b94e82c1a20e))
(.win [0x6eda83403ed13c8,890086953932,556551662652,0xb4d0365bc5ace,605114764962718,0x54bc942a12aee,0x73be46354cc7e,433279566162542,0xcc41ed4193ce,0x41678ecdd2b9e] 0x391d0d0111bf690db140dd3dc626671b0b7a400f152c6cf75ad0f56872eeb70d5d84d0efb8171e1a35588a4096d14629fbb1a722f423f95a40b95a334c163228b080575c04e78bc436ab517f631423e250350222ac0afe56d4444141740af21f5e3d59388a58368718a38f62b007196905099962ae51c96b862c3673d87be09b536788bd887c784d72e26b584c4f8a872b7980e3448e7a24b04002327c3fe22f7229dea13a056266c775ff7862947ac2fe70d0b18020351c4db48c8120741 0x6a4188c694f96a0c3b0f020f8c230836507ca546b06b6328c232835f10248420e841cd941f588964106c6933be1b0328d420e6ca6e8ca4f835c16b21be6afbeafa29757017c9ef642556be4e7091420ed12918e20166018209))
(.win [1148896177212,0x5a9c0e1085ace,0x742881085ace,42291714752,383410188659614,0xaa2ec90d93ce,53455030397854,655381425394638,592656113412846] 0x10c7646bbffc59e39f6d5eca298526fb71f394563bb7b69675e0edfd6ae2fda64ec6f9f0ee9869832a52066025d321da99d09fd9df2e9572c22d84f8697b60d39326a36f9cdf1b54df6d1506fb3e5176eb3982ba909bbdf9273a244642786e0954f59df60bc805f7e2807d62f930a6b9ec46e4cbe25144ad7758a76974d0e6c687c9775d5076f58c94b48c7cd044856c50a721046f7a5004d849989eee807889b410fb9051e0e41a1801de00b4862e4041ea18fb68e8b29c113cf8600c1081106c4 0x15e97813419a970fe9bbd30742327c610841f017b7c9b18c2527c1ef682941888c59fcae0d4ac18204))) (by decide +kernel)
theorem c199 : Covers s199 := fork s199 390497425133 (by decide +kernel) c200 c211
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c212 : Covers s212 := w s212 (.cut 254970608475
(.cut 254971066093
(.cut 373350644443
(.win [78643252282,763506535483,0xa8cf7832452bc9,555662250954,0x7bbab104c8e00f2b3e,0xab84c4c8e00ed4c6,277855913081,0x9e35cb5405492936,0x3a47a832492d36] 0x7fa5f9a7db32c7cf39386278f3d02d63845def526eb583b87ed45462fc738f13153fb0c454ce1a63acd39df30749d84253b82d114d05321df4fed021b695a64bb4e26f3d8c4a244da40313c3be2df406f324c4a36b03adf8d895fc5d587bdc4892db7fcdd03b9681a4c02b3841983245cc1a010fd188dd8014fc1321dc0234850442c64c1006af 0)
(.win [563470488890430,345432178584638,555737492539,537568793697,0xc18f7832452bc9,0x6be5a408f83558d466,171681590145,477195244491,182453048267,0x5c07a832492d36] 0xb724af6bce048d38f1fe244a41a76a823acbc36a88ab60ed256dd5fa19fc8af40af20c3f18ffb144f52eb367d6f8581c782ebb31be7c2513ad9ffee1d1cabb1f4727922b0090651e34eb2c7776387c470fb895a77fd7449677aee9378f6a81d9ac81a480d3c27a1be6f9f86922a9287cab11f8a0a8282944245c70d05cce153a9cbce483df82870a494afe8eff50084770ef3d312e5ae114d0ccbad3c3445dcd037a70cd896135c401200a3d244f5ea688c4612e38251d10ca100642 0xa5c23cba7ed4949bb29e8d6a1eb275c12182))
(.win [0x6d3a26e21800b1bce,0x59b504f03b513c8,331776043805758,312397939895358,800332721211,0xe0f98b03b593c8,0xbfe8ad992aee,0xa207dd2e0e28dffc2b8e798e1764d5c8dd16b2866,470259412027,0x18f7f07cd0c8b80125ace,796813834922910,753209947007902,0xbce92aec54cb80125ace,397931632470638] 0xff631a51d7ff79b820de0e5bb2fc16b55e8361685ec0e725e3e91fa3f3caf84aa306582a18c90a2da7201f445b1956c30de7e2458f7ac4fe5a3d54b084f51c166495279050109a4f17828374d7c6cf8fea10ebf53781b9149b2d518e7171538937740d6b975f954ef6476c4f15c6cb6deb681919ab7a69b4b1810effcac5dd3b90259da875e4c083486d99be5127f5ef69abfbbf3326ea8ff3a37844aafcdc1ceb499fbcc00c71390c09825fd20f4c756430009f66b166245b634d3441091c2939e8c8110645 0x63c5eb94933751528d80411b3defa19158c2f594bc5d17bdf184a3093c1a203))
(.cut 235647458139
(.cut 390228990699
(.win [33817269431358,186101556280,920591328312,0xd77081041bce,276648727496,298392032200,0x93fc811d2aee,0x4c1d82b8ec79e3b2630ba2d811f2866,0x1f1762fb8c28e4582e7ff326b5cd592,297752404519998] 0xff337ba625215ed602914c6e2c244e695af2ebb481e123f49a31a1093b1a59cd5356bdfa6a4b66fab7463fc3be61a868ac2e04c043270d3e70774153add31a8784a18b1273ae8bd52ea8486c6b61f2244d38d579d146cd4d944c8d9f9c08672e1737263b5bb3953bfa50eac9f52dfc74ea0ba2ce4ee1411fb8086d0c6acbc94c8001f88521d805c383169d88d5e29407799ea613e2200ac18dcf20b2c0135721923294933109e30a1006be 0)
(.win [560619381816,2126034867144,1328781530056,0xadab13254ec3e,0x6bc4c811d2aee,5406925240691774,6337111272483902,0x1a2945b5fc00b5a6e,0x53a85a4192b9e,0x5ba347b1d2a6e] 0x153c84b1558bede2688bb6a00ddb33e101ca5955c576590bd6884cb9df89e41c5f02b8c8deeeb52ce172eba097599e0a396cba64ba91bbb895860c3c52efb98809ffabd2680b89b3b4549537aa8dbb000c8664eb8992c2bf9f00f4e413fa920424846f0d08b1d0001278a04b9fcb60b0802c8be84ead80d1c4c123588094d080e0a11692503dcd8007ad3025124456ff212c2ecc06bd72b2c2c800a6f01d5c8f124d0005f140107caa017d618c1ba110234642d90901bb39c19ca7060da9b3e04c100110f53410e1e8c75a8308ee6318279fc68f4cae02acc83e6510a150846 0x6321ae965d7a47105a9b63014efc72bae647b71531cec83c07e17de8a76de75f8e37f759bf044fbd0bf0c10c1040095968579a3a569297196a00bc6d4703f1b31bd244f412c3f681f82181e8a182081f781e287))
(.win [5903201311943742,0x6140fa13c6c3e,0x93ece583c6c3e,970012327750974,0x69248135e43e,5510627109186462,0x9083bad992a6e,0x4b2683a35e43e] 0x20df10f9ba4837d00d3b61e62e227a6240476c5b82cf15f42dbcad68c1cc718e76158e0e1ce34d36e658580a2d01f7bfd3fedaf8548f4ff171d197c5549aac87a7981798a6e5d30f5d295f4f47ec4d55e6b1eba362974f3af35dd97ccf40105e06c05890d7965fd7c747fc7e232a2dee3033fe0c276f6bce0d48ca21be9dc161511194a0148847bd3fe142fd0630d77024c244ea260a74fb5c5288922c941b23822796c0b3ce41f0274a8c934e6698a62980534326c940d9ba128a000929213136e0ca1207bf 0x1439c22f94a2e741f17c4111ad70846507a6b18a06c4dbba52aa9b06c9f41a262ea35b183e6fabe41a9c65173a4d742aeab81c205))) (by decide +kernel)
theorem c198 : Covers s198 := fork s198 390262086491 (by decide +kernel) c199 c212
def s214 := a s213 252823133019
def s225 := b s213 252823133019
def s215 := a s214 254971074285
def s224 := b s214 254971074285
def s216 := a s215 375468701549
def s217 := b s215 375468701549
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c216 : Covers s216 := w s216 (.cut 254941181805
(.cut 252827252573
(.win [367780506306,6180990429762,5204777310431854,1289106281874,2931860493586,51049823848574,0xd61e5f69cc87e,683692026940,479661222963,598800790318142,0x5c62bb251c87e,5741803898704846,0xeb510ef44000b5aee] 0x94ed4b8885b76ec05376af4fb4ecd1b27d7feaa1681ed4530044794d2744e8f8fd9f86e12238a48d5fcb9a4e8054709a8e18828de296651704723b7c1d872b2529320d7588230916a90fa17371daf2b43eb8d7539c45c292e7e28525355e54251c338ab6e5ec5b0f7b86e08b6b8ab65e6fbc939df4918a967e027309e437d1c9e15dce088a311d01f16b8a46dd58f68034a96a416ce5e8fc458b4234b0b30680404b0484d68a2396d0d64ef104161881307b8 0x480c1b4836ee6ba0e9cc47e46b3535af63e17abc6dc41ee7c22dbc21252fe3f42108420f942117381f441f4fbdf28c2095bc1643986be9f57d6088bc14545d0a39f2fbe0e12c9bd4210a41917520a7dc6e6c230841f18be1183c1e209)
(.win [405417809298,1363376395538,29056078723,982295241593806,192651291699,635857103932,391698000578,965304316144542,1289233443394,0xe245df69cc87e,288465918675070,0xa75f792083a8c5e3ad5e846c7d87de1da21675aee,0x51490aba92a6e] 0x46c7746cae06853f3bf1bfeaec212b63a81532e377aa48fde4ab99fd5b61c0a41c5c648a856d5ef21124b5d2adaa4ef0ee7bf20fbd6eb976ed35f43920a70add45084613ff18aa67085455fa08618b67612911ddb98f6047912893b7f8ab2f247eec5c23d477e4b1e1e9c500d8047b5f715a156964d50b297956cb9e4b8ef0a89d0ccb08af6826c07b15b488a12c5a154b95f94a637ad41c5cce78a2731a098e3c275f7bd110c18007f9b50c35a68272225c842918c8110640 0x8e58aeab4d65e40f3f0068ba5d636a421b38d5d5d69f083e308be108460038d5a2ab34b4f782e7a005e61aaca4988cc152d004ce307730d45d610aea1fa22f841f17c1f08c60058736c23183a127add700476c23085a574c1ab815d8c210842308be107c02020a))
(.cut 390266272603
(.cut 235882796893
(.win [0xcbf506852aee,3674185214530,1718590974658,7815714808605294,3621651256195,216376071570,3537740551442,0xf8f42f9a200ecc3a,0xcda8a4198580c87a,0x1568f9b4d3f0710c879,975360519228,259707464764,0x2e261efe5600f178a,0x10d38df9ca5c0132789,64468287871694,306701810330686,0xed26fea7493ce,0x3b0603165dace,0x6b2828d212b9e,0x7217235a12b9e] 0x19a7d983adfe92dc1da68c9dbc08ce47318da43fe74886baf7b5281196dbc3dc992c32c4fcd58bd603b3c7e6381bfc08d2524777bf6462d0b483ccb32fd28e554527de9452e926ff6d515e7513e225a77a08e29ca483aca43f45f169aaedeadd9037c9988fb9e99bd66a3d8908ea92bb26b1953ba630435035db946e0586690223792d1a5d38ecbaa8937c51ee7022db7802654aad1cc770153656ea311e9c913202181ebb13510ffed80840d2dc60a7a9de3dcc5684c25d801f4882ee288814083d 0x28f425073eed732538c0e3719ae527bd338be72bc652116b6718ae15933def2841ef8c20e84a2f33eb9cf8c634ab5af63eb9526be52ac98f5b6710ed462ba50d28dcee549b8d39b5ce7bd738ce738cdc62f7be10746318c40c09a1e94652740adee2aa4a4d7bdef74a309c41a20b)
(.cut 373351175899
(.cut 254970541933
(.win [873560353665,942756385889,1352763255362,0x34e58360305d513ca,990458277603950,480785011660,0x9b2a29e4bf273510dca88c1f8d466,679313501244,993928244275,0x25439b7ad05c0c87a,1358298928530,1865853178828,580021162883,514617034873,0x6392b22292b9e] 0x29a0b1f0af32ee67267acba5cc38113787033b23a8789e7ed916e95e5f183c64cc4608e5d160023e93c3b1b80034f1cdc78e5169f166dd2c52a24aae4901d3983ab4682f104d79883884012cc31fd638a63d8d131ec08b729ac2de02e437e0140ec4844ca2d2e40cf5ab218a355b2a74846450a86ac41b1d008bca20b4272614b3011d8c7065009c3d35066c80a08a8120ec00459f06bee24143c49854c38a7982a34551b101188849104d3622c5ae90d183f4092c9444c1106bf 0xe605326b9f19e0dc14181)
(.win [0x1709c4db466077513c8,0x22df900305d513ca,391471502284,848071043650,0x55db109cd2a6e,0x101714c93760754c8f9,0x1b9f335ad05c0c87a,337573106962,781277031475,819582522770,1793551766476,139124315011,681574484748910,0x9e5f122292b9e] 0x4e0749b0f5bac08e4c0e5c5593146480c9844b047c6ee881566f2e5ab781358113b985aeee9cdf8d5b1585b60fdf50662351cee8bcc523ce6f76d02d819d5e2591675f09910123a54bf56777c87e8d5d7dd5425ae130d99349bfb4b4a1bb694afa1ab477fa5cbc62b2cb9ccb500a42841f6697313df92fafa859b17b14543aba6a1388011a4afd7a558c1e2e5b15f25b88e941a1deb57e12e3f7dab66cca6dc54a442f15bb649db4d1acb067199081106bc 0x15c4da83bfb4533e4c516f055a10f36e71f4c10202))
(.win [384556648564,0x251f333b85b513ca,82089159362,318004603458,63745782485966,0x7e8835a893ce,285170209740,131021237299,155595101586,443955059960734] 0x8dec93e489b24d7ad2413fcfe31d00086deb79b0b71494b045002713c4d6e2a49a4a9e2b3294cdc744c956916599d070703a0f039b9bd57216743043be157c00bcd179b4dfe23a62ec77973e2cd47685e45d7d46739261c73e9255c16472b3c4edaa2f9df9c087549460f9d44bca697ab472802b2ba4ff53bf8c27f88efb190a0a4657e371b265caa722feedb232bb37faec6aacf40d7decdea8e860b2ddd62e791e812d6a80932bd8184f1a84005c90afe0856d8c80e0549 0xbad96372c75c0ae27cbaf52299d0dd92cb247018103)))
(.win [0xb8273b1e90306e8c879,0x5935bccdd057513ca,23712410669955,21768902617666,0xe1f0028d592,2720379491602,0x152eeb8dbb800ecc3a,8829487049788,5061852359740,0x1cd7968e14e72628d71ed9ac5,0x133e245403d51ac2,0xc94b83e03d59ac2,0x45b7396993bade590d292c5,8295922283132814,0x51fbe3eee5378e,0x95884e364ec3e,0x65c9d06cdd2b9e,0x47b6c7a6b92a6e,9026617534392942] 0xe241b8597422099ac4832a73ea9f07ffc45f34fb96efda5b2af11eb8131f6f1abdf13827757c86a8d59f1c31170bac03ddc54ddcac86067d9412e40e51b18288d3988e24f9f9531187c967467702f90593fbc2d046f24a927188848708522f8b28db8dfe805fdad5bd927a33d180516c7eefb7e724477371290a57bab92d00039f119ed9bccf9c03abc2e74897b96948845768adaea336590694435bd096712795b2e5ea26ecee57723042d67e8ffd6c550a51e8f36107b2c5193998578605909d019a2b2081609b8 0x3aaeebb24f6ca13335b504371c66dae7b47313c940692d9b27bdf3cb1d034006eb5d2af78a8ec7e4c58221167a67353e756bd910330f339318c8e0efd44e09775acc6b5ca3c298be845ef949ef7bdcd846529838dd6acdce8a0d5bcad29d6f1d28420f8be317c220dc8ca2e7bdef6ca319c42420b))) (by decide +kernel)
def s218 := a s217 254971066221
def s223 := b s217 254971066221
def s219 := a s218 375200790381
def s220 := b s218 375200790381
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c219 : Covers s219 := w s219 (.cut 255205955309
(.cut 373086411611
(.cut 252823656155
(.cut 235878669019
(.win [2054509630408,2419912152012,0x121b5fc45400f3387,655419054789,4323921638279,0x20319a84a7a7e5be94d07361684fd3128a800ae877,916313400376,0x48d6b27a4ec3e,924955239477,2607058594498,3599537591570,156444207682,833897457766] 0x6163f925975264d2b662b6ab2e2c9d5c6d4039b8edb236968d102efcecab8234270fe79f59f4c59449d8d5be9a8e18c80bab51923995080ad096baec55d95e5e64144c25811b75030c25830c25840c3383927230618e20810f421646e8382034c354b451060b611b2b48072ec79367809a68829049512b8719b2149e00f4f9d1da9011344001da9110aed043326052cce9b16db2e2b4548299e043fb39e2459020d468808eb61b17cb80636180acffbc10b02440e1207ba 0)
(.cut 390233175789
(.win [385493554578,853313639698,1579645217474,351999699522,526285367414,298490603622,47453623702,1498390816887,0xfc666ce435,1372971668424,195947205580,968003163084,567253701910,0xf601b0d461,573621199928] 0x162e0a52053c9f39ae3e41fd408dd5eee4cf0ec3b56850d0ca7c12bbb917abc247e72b16fd61dee6379acbc2a647759d740e024081d37a9107623faaf208fb977eabb76cf4ba07f194de0b1004ea46131919731825f946a2fdbeb09d449f913bc58473396ff99ae1cd66e17df0f6239074479bccdba283f80035f7389df005e2b8834caafd831e676802bb21a2b81d828196f27d2c59f5ff473cc6163286f1d952b0e1e77dd133765bb5405258011c6f624c1f84028524c5c1f2439b12ca42a4c2930249a7324a1106c4 0)
(.win [7159569781704,0xf7181d13cc,3340850244290,6334287260226,6493144667410,4461477832806,2198534691525,3398718810231,6077247706209,1580863886742,4314454877237,0x17ffd1d0800ab506,5542044275591,2067225940867,4066985143356,383794861462,0x7c2f758b4ec3e] 0x37f3663a75095ee80ca9412643ee419d5e9b0f980b6655ff1174856fb04e1ccb7958b57b28996c0cfb0e2712ae05f3e24c729c13f7ff1960cdf635fe843074d1abc093b790ef4500cfbad9a5703a0f4f1f5ea9d83fd5b8fcbafed0e0045184cc792ae8d1efc2aaffd096b778bbcc74abc40ee7c42e579c19afd1fe784cb8d6aeead0877da1af5ad4b0909e72f7b313c13f89fe7ccd58d60e63d421051ba5eff524ecd34b33c97b47f2815ca90370610a140837 0x12f5b98f8424eab61273cbd82a924d5d17ce8e64d6b6465073a2e8c2327bc032e6ed7d2d50d9ea9b8195462e5d9529da8e4bc51a3d9383a4fd2654528b64ba318c211735f29bc332b9f3846536c20d7cdddab9f2846327420e848144414bfaed0a3608936cf541f0845f1842108402ca4d2c93a0ab5e0c6483c63e716b98c8ca357c00f31e5846a1431e18c481e20e)))
(.win [62984483574728,0x7223e7f92ac2,91369439045734,0xe7b2d756876,5944393427063,92540303627666,60795618911285,0xab8f64c9596,97195892724833,0x5d9eacac9387,34741676709254,93070594698300,24860591746108,65930573681539,0x51731d9114b78e,0x79f582ec04254876,71385622321861,0x72ccdff694ec3e,0x6a91296d0d2a6e] 0x1e365d3f77668d3e2c2f8c4a35ac0bf162f9723dd86d624d2950e15ec6106b169de5b338ac9f633c1bf8fb4c2265df25686dd8eeb36b0f54e0b0a9d4746a7ffc7e36aee9406dabd9ac5f11a1eca5a3a2b76852866e43e8633802f6b14c9480e1945a088dc90c72f23434d64326bd577e607dd7127e8ea68c9a981f9639737f3cec97064a20dbb3f3526577265c8ec852205a923046fada7ae995e66326da15c7a4759d4185382d2c4f5d7be0acb1586b3ba8dbcd76f20ec7915edfdeee0c5c595a311b6b6944f621c15fad18054022e3912f5206f339818a170a3a 0x494278df343b849caa1c0b54c22d72ca3cc6ff8a802fd497494a16d226f42c52c1bdd35da4f6b0d59c74893c1f174a307bdb18c01b7055aabc4f3b357689b5932c1f17c1ee9423274022f6bd689bb30f8d7180cb5264190ad1f5841898484bca45edb3dee9db495bc301f670aa45303656ec3c2620b))
(.win [859787046212926,0x47958c568e53e,407484345428590] 0x125443382d4e1be78953291d5658b5eba25ef2aefae98fc0b698058ca3fe6e4a0f814e563fddd283cb025e6f6f4bf8cfafc424622bbc3ff8c640367926a98e203bd189eb0573e6070a3c252a6c62566acf5d372d9e4b239869d0620154502b1e1ca0008e760093858187f8d7461d5873f28cd2290a7697832512c1988de6dad22850d8121234ad3a1d83b41a60cc110632 0))
(.win [459832193002222,3575881214658,2044725105608,258448894530,360555271570,1630562773111,0x9a3f8ea7493ce,961003023274958,851481198664398,0xd71706611ace,0x1f47d2dc0870ac9,0xcf3af3cc978e,258292897174,2604507911442,1438043399224,0x3b7cdea03f54876] 0x1a079a977845aa358075fcb3c92836f93dd2046f626cb33425258a9b00eda604ae9759ca23545f80d8eea1e7e357438ff48f61bf3e8559aa710ec7a60f4728a43bb1058c9c8f41a9b43463111958c8c5e4fbb66172b5cfe8da98b8dc20807fd8f6f56438c2ad52988a57126196049b46170fdbd166f495c4fb8d392f89d42940a9b5868a49eb028d15f1f284cbb84996fb60832609250dc83d853c107e5e10620d4aefe01fb88f16021080c4b94bc010db3dc5239cc81207bc 0)) (by decide +kernel)
def s221 := a s220 392410019565
def s222 := b s220 392410019565
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c221 : Covers s221 := w s221 (.cut 235647449819
(.win [0x1ab656169a3604467956cd592,2118053079746,526643917826974,0x45343e22f43ae4e2de0d613cc,3497823638472,0x237b77b6856f32647955d6c3c,908474804342,0x5389dc08d2a7e,0x7be10c578d53e] 0xd03c7b2e2d287b94b1062f9acad349688264c283afc470d2f98490692523f196dc51eb5d13be4234271525ba02fe276331ab2bd591a60baec80e2a816dc78b150b399e648c14931e04d5e6dfaa24fe4ded75859b4254d61bcbbe3195b7ef207fe6c2ebb4fb8d08110723 0)
(.cut 254941706093
(.cut 373321283309
(.cut 373086403291
(.win [0x2bba9b38387a6aee2da7cd592,2074984131266,0xc821df388cd5c6,1646545414857,353061831256990,1313262605256,0x2d0970f2b95f61962da6d6c3c,0x2ad93775bedaf7293e0d6c478,260211532856,0x2a3911a4fb1af50d3e0d613cc] 0x49f7e20f19595e7d73be382d688c6018490f787be1cb933996d56640a856d08748ad3786007a74c38d565ffdfe8b8e7df9f874d45da737d9d221a1ec513c2e4448e4e7c969c1547a7adad86822f954e33384ba942180309b9d7660ee0bb2fd233af760b6532bab79035552d0f3a24218f173060c461d911dbec84bd68112f5a14c12072a 0)
(.cut 235613894379
(.win [0x3e815e22a1c4f282d700a55311ec478,0x30f45ce2a0e9960317774357b1513c8,0x26d712b39536ee38da962db1b012b89,0x4ed56767d9ffc3862468031b0d6c3c,84433251201,63612367743614,168115136630,0xf4ea1c40a08bad08331172ac2,0x1f1b0aab8b0858eb6d7d8a3db1cd592,86266728731966,35154613522,1820366230,0x13b60ada85a29a82d700a55311ec479,0x7682001ed4909082d700a41311e13cc] 0x97af4c4a7d4de61ca0d981bf4c89802284b11cc9caa214cb6333aa26e57612b4ad6b5b8bbac848127c1d1909388835545d01625048d1b082c93a09ea6a5edb183122b30eb0301858441c22586bb20e4c20422202421d02843c2f266e0a164024e0e0524 0)
(.cut 235915885275
(.win [3410300294546,0x955fea12b81,2213283939449,0x1efd54c3aacd5c6,1716953623234,6410610485961,7259295634706,0x2f567be4f4510d810c879cd6c3c,0xb3485198747794b126f811613cc,9284729488504,0x25f9bcda92093cd3404ec0bf144ccf81272866,3065170700866,0xce5a2bac8d53e,630106885794718,2311789570102] 0x913f56884647e42c4a9d50daf94747314db12bd4a46d6400fdfbadbec7f536db8c9970eace413e033ca41be80b9e9afafcd3ec5c9c3f47a2d598636b1ce0d9fcc6c6382ca6f8cdd6ca338acaa1a6c2626872159745a67230fbd4b1eb98098b3f21b70e501b83395b194aa502c02b04442aad6ddf398d11f0c3f8c70c4d8eb5769b9c364d7fa917e503f532e338455f2ffc77eb44c9a575aae70e1dbdb7b5527a2f203d2d5cf8f6c50061c7a5ab51777337cf7c880d8c26e3993f7d7865529d5f81df10d80df432b16a6f9125001f623b599b7933e453f6f00ea10a4fd1481307c5 0)
(.win [1855033781121,740201665484,1706943108370,836207494876286,440875406433,1777787808322,3171924841420,565684037750,442665626684,0xed72652866,194335510982] 0x104aca30b3da89cdd79507d4667a84a840f23467c3db6232d3367bc96977e0844de54941518261938a14c64969c3d0ee2266328053ebbd2e134f622d858be92a722ae79b42fffcbcb1e15ce8003af6656556beda2ee00c3c224d5c70e158745d4f3adff85fb2bff609526c71180a424fa138e1d5e79e2f858fe8e0edfc6124f01a42b9be93cbb3d60e9f981f451b451b5ef029ac6c628838988126722f03e76d8a5f43f73d9066c3c0ff19cb226200a7265e708d1d1042d982595c2059801b218a28d41ca1006c5 0xc83648dab187de858b9e6c0379e24a1592a61ae07ac780ac81f7e191f8df9dc69b880b789ba9c92681e7a089c8b60682182186181d820821803ce7de8258e391b8606e17c1c286))))
(.win [1483231778194,107678848406,466995696737,280015459602,0x1656f9e7085e92ac5,0x259ff1c0685f8d465,710160493441,804442957942,922288526496718,1471477191628,25261315020,0x10ccfa903958012e438,0x7348f2ef67079d13c8,945824540774] 0x16918a17ee524a3258c177c7bdd6ecd60a9b509c3b198eb17a0eac5b7ecef3c88c111d6effe391cd98e0628f3721f5b715c359f293c0e1688f634c26cf74b3c4d6cb6fa4ac1a4fa18202e3c2cbae8d8d11f612749a831551c78b413e555960040efa8d6f9e91650a5c2530a871774bd2cc9deff18d335dd45bee38ed3499af12251609596b39397c856fd2512ba0c62e108d201aee6944199c1618207e14414724a1106b9 0x47a0779ea17f21102cc10201))
(.cut 390262078299
(.win [6130984621002,29398843337601,22922993675145,0xcac85f8d592,0x364bc4b8a064c2e3b45813dbfeb5e8347616613cc,0xf24cf1cc479,0x53645ecb12aee,30219179469378,0x4929f327a4ec3e,8106769371703934] 0x439f84de7bd8687a7fbba76818bf4ddbac5b1d9e00bc525e1a8a0747a2cb5b40032e4b887770214c9c503859263e0d7eb63ec1d43a2609c5d98e3db7e121922a9abcaffe25dddb121c374900df5d23c041899d0052cb3756260f043ffcd3040ca7c28a65d7bb1f0f28bf73ec33c79873a688918b4ffc24f23c6c042ff4688521752da11100eba950a9229ec423f8a10c78417b302498fca3ad129734239f9227b6a0d32a2e6b6f79338299526356cac39e3a6071fab34dcc6ba080feb372e608160937 0)
(.win [1193214290817,22120049545,483084276682,603635854420894,0x1a268bdf115d0417ab813dbfeb5e8347616613cc,0x9b1217bd5ddb4aa9583917775225b8e545d6c3c,112207096892,162334845046,0xf1c614c479,505342383378] 0x9d2bbf32b311e4d41238cff9af186e3e536074c12822fc8818d5e8984afb90eeec539de0cd1342544aa8de3e3010f173473fc4677579dee5a89ff843ddb74e7cbe76526a46fb5735b8aead98c15a2c2cea20d31a3b19f1968003d2bff1320cee8a1e7dc2e36e89ba4f8202159188ae4fe76cf39f3f48ceb52745c6be062d502eb4af0113872eea51c69315c008a646b40900220aa69dc22351a104dcf04232e2a33f38d153cc0085995880c98f842d401061308a12073e 0)))) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c222 : Covers s222 := w s222 (.cut 392380659437
(.cut 252793698027
(.win [69632578962,0x284b7034753e67f2e4196e0dec479,190269712502,66769966486,1473260419,41168677573,9961447412020168] 0x49671e9c6381cbeace303dac5be7a75ab631be1b1a06bae1085beac2ebd3a04a3c729c14d87cd14f874c5d6664f5b8f3479d14b50bf55081c5fd098b26122d01883e57b596a022248b7db48774e205832c2f3255ffffedd88c341d38d5ffdebbb893d63bebc4966a6cabf2103019d004ea382f8830ad4242038516a054ab71917f024c0e0533 0)
(.cut 235613894379
(.win [0x1780983e0fe5413e0504bac261311ac478,0x2b5ac65500a819a8dcd406567433c8,4641010636,0x14cb89c713358e76b31172ac5,7588615116,20619815030] 0x8aa01771d7219eac12b07268f6972c8d30aa9c618dd4f3b2da689225fa5da5103dc10f53246bf017ee9d8b3de6476f2d209176624ebbff1d3039f94058076d3f9d92a8d85eacc868d7c8e8fd3a1f5fbde456411ae7688babdcfcd9953283e2de5f5e0e1758910af92082540a6b820cc9611c06c212a41e2e3c0f17cf11bbac9813e1880a03bd 0)
(.win [309469959570,359486772321,209296872854,511120845509,296157500467,679123932434,231302572931,227024638924,555552680642,997259744204,707243108470,106371311718,154806031766,221188811836,0x50f6e075600f338c,0x20d3029c00ae438,129935157826,0x243634ddb08600ecc7e,77627280365454] 0xe768ce88095cc25f1fb9e637dbddf72a8a0f20285a429890e046b863c0f74059228f9ab9cce79a209efbe360f9bf5c99a52e81b6f92b2fcec76428e5ecd4fa187c1a034c3526b34a1328224cf74f5b59dfa85ff15be152cf2eb7ef8d887fb925cb89ab80ef20c1397bebb1b8728ae4644c3d53154ca6e199a132de1812864d8742c05a98e22b400daf41d55b5d3ea553f73d3cd7b9e2d2a5a5171782e273cd62a436a814d88b800c35b428eafdfcc2be1081106bf 0xd21de5ae9a51b61253a21d999ea26a64f65a525de731ccdcd2ea266e18f612349862615d9aa629ed7a6a56e5a9e99a2018186)))
(.cut 373351175899
(.win [1203635557322,0xf945d12b81,0xec5fecd512,306356999574,747281110418,456792549478,2281340218050,1871632214594,1661626537057,0x4981c36c00ae438,188798037052,856414786950,892018714726,310634927157,656454730200846,338415596677742,0x86e82f701370e,5062525156365262] 0x1bc4a7f715d21abaca6f981ddf7bcd7192c7751c049dd93b49d30e4bae3564e72f1683bf0dec339813b32406849fcd6887324143e8bd0fee4906f32a2ca2e40460343a3ca44b63c37300e07d1928f3592796cf3ee76b536d44716dec691c5a9c25c998a714b37651f0270bb299e2692a10f7ea44b9736b355f513f1cfc9e0d311c299eb8fa69b612a5525ece6bad0abc49326eb8941a0ee2ae6445020605ab12a4a8eaa80c83a5618c6f94c08049df08996403b69195ca0014a80003cc0091c00a1307bf 0xdc8a891b7eb9cf51c8ad9435d86189de92a91f29b81d19e9285e4817897b9e4e2b43c18819b204dbb2549d69e2e29627a07de6e37e38a270641c5e672485ca5782a6e0ebb7e181f7e189f7e08208818287)
(.win [1132915397580,4627483595724,0x234acb7e043513c8,6277575529569,1939408753610,0xd21396cd592,9984715598645502,8578551493216510,5245452757701,7688323935105,0xc1d27756866,0xb5227f92a42,7056068520038,509246778050,6877306737938,0x29c550fd94978e,0x48a65ace0c8fe,0x29df36fd9c93ce] 0x8d500fd369183a511db4e34e61da129988257c55c72b3f077612226a880a617f5f366b498c1ca77c97226dbaac19f942e120c0d84a4d7d24db5c6bc7a1ce933fe9b045b95e4352de0f05cc46c1eaeecb01abb1d1b69052529b03dded431104cbcafa7f81054f165b6d7530fb8e0edae791c276ef661c3d0c28da8fc1cdb8076b908384b005243b646e2e00098aa843b7199d1d11bc8e3085e65866956bc5c75d90b08fbc2e5c2746dcd00115f008c5219287a60d575d202c18414123e00bdd0a88880e34a78068449d500a1508bc 0x15aa069c69a614b1bb6b8ea5a381b9f28635dc8f171c5cb720ba26de4df52ba5aa664008258d67e8799625aec3d0061830b266d64dd926a9c1b77dfaae59d6a8a24592a23661a938a159f52c8579eb4b8422a9891f79761a9eaac18288))) (by decide +kernel)
theorem c220 : Covers s220 := fork s220 392410019565 (by decide +kernel) c221 c222
theorem c218 : Covers s218 := fork s218 375200790381 (by decide +kernel) c219 c220
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c223 : Covers s223 := w s223 (.cut 235912223451
(.cut 375200331627
(.cut 254941706091
(.cut 373052847851
(.win [100737037191,0x101f6726f231067c5f31172ac5,0xa1b0be814515d6b571513c8,102128511094,72438289814,78135743762,24386666294398,54760672906366,4722603382078,0x14d12ebc8ef6efaae0d6e438,0x59c4c97f231067c5f31172ac2] 0x3976168ac4532b59c81e02e8c676420282786fed4164529edd03221056f81aba97df368514876c22604cddc222308758262b975d2e0fcb4c6171efdea20a035801820501062b8700e76a3813883be2859da4ea082506715d60f48833c0903862ce00c7881a381502b0b15ea8cc0e052c 0)
(.cut 235610232539
(.win [605429511048,2892543636359,755063882625998,0x29ae327acc086f53e,0x13fba289ef2aedcda589f190dae53e,0x5e24f62cc4277f83017caa03d050f7da21812b6a6e,0x47146cea12aee] 0xf6a1141c402792d53733df7157b84ed0c7015ed938ac2757992e93c77adc78d023d6836ef1ab8b191f2d3c42ff105f5ca7249eb10a36182f0bc32d23ae9d05715dcddf67b8c4a2a7ef3345cee7d9cc650877086d0b935541c5f91c4d5d3c29ebe214ad833ef670059dabf59b563df2a79dc7a4b9da83f6fe19f87b3db827e450532fc0429c6cf1b99274e2ea7ca3f9a2c2f8aa7a1ff6967c024b8c3b61764f1ade0550877b5e6120738 0)
(.win [447847936904,2661325812615,0x7c40ad39b5f90cf2388,3718771452613,0x9958ba8844d13c8,1854272451463,938877745402830,1623027968118,688097667174,790938347622,1433018091639,2957567142594,2006186797634,3051656091030,1779249501458,2026665464949,0x6e00327a4ec3e,1771913089996] 0x80a8fe3945a52b3433b8be134fe98fe8eb19e138b727317d817c706e273fb50857e3f90701475e0d03f33b34879d0f28e3c9d27b75db39068db18845e18c8eef84080407cabdffcda4a6ab4ccdcef731a87a247ca517addc9cdbad257a7c5e5684d5227aa19a3a5e6238f04eea8cb52fb0b1d26259db3e622087b071f30c5fc4f377f33388a917930f89205e993b6c55a8a8a5155335bfacf98634755edfa4abc2582f8f2fd8fe102a94759afbce6f629af83e52d3813c80aaec608ba5005cac10a1307be 0x13b4a516360a552cebc37010841f083df18c23006e1918acdca945cfa381a203)))
(.win [0x4f099578d2b8e,295384106243022,0x3a52fa7841d13c8,952514100933534,475875810817934,725636617164,353327699346,171932439958,1327122688706,664136673398,525123753366,75270531190,567145155324990] 0xa45d12e11d93fbec1a2feb496928e048315a49d66d98beae4ac184be7633a7d695c142306b7062687ccdd0537d08de01e955433a1b1f2a8ebe1eb04c30bc5040224aa9534da5f2e9df054e1ccd79272fd4042c574f7b9878d82555a105b790c2898c325a5108b0c070fe25f6c84dd55004d3b12cf10c6b801caf070baea78a4439c8d8453442358650c045074bba6dac06320060c630019408470c62dd6023f3d8b7a881db44764b00049af0ca12073b 0))
(.win [456263537612,2553336113797,92357795684619208,1983172913861,0x18a24a160859c9596,2883691271570,1506254071910,396074231926,575642888310,4616592894658,0x8419c21400ae438,3456449680774,0xf172ff3d493ce,976931456871486,0x99a7ff3c4378e] 0x1636e52ba23bc990da9344188164d6463875670e5df2a2662ee5ac1dca1abf39813ef6dda9d40f1a88b7db09956f068ec9e0656cb9e6b4df8597b364e9f2b1826e39e887ecc8ec1e27f9e983a62d2df4f50d423a0967a96ac04ced2f29cca76edd8ce9726b334989033975116dbbfa068f1c3040e8a4cea08ef860b768025ee00dff04028e4258cb5c32e162a2d500168c1c7a10205e44a04d96858cb08941b00db8621b594a1d26a035cf5826892285242605d80ab4018a13083b 0x1019b9577786a88aa745c3bd4b45c9bc49a1e09eedb36069241a183))
(.cut 390228531931
(.win [853332273797,1681707313861,80009764708619208,406456177612,1523163911570,1334340053116,870423516277,135085200790,1386822800774,3071254014658,1284507505548,17146631442,397969863855230,640196124383182,501049080474686,0xb191468c978e,894468084788350] 0x4fe7585454c42ee98f034f86bf3adc27fe5d01acb64b8cb32cbab63ae46ebef924e024f21a8781ff948907693a0e412d960da38460563712d28a28224ac1c30cc846eb0f871825c33907745f125818ea2caf24c7d58b4bd408a4416c1e3080462d8e02ab53df8e86e31fc0f1258cd6b2336d85459802d583a3d83546818c3ea24c9d2dcaf70e78b2505507a70c4b6455038a1500018c0080d6ca44594e850c14064c120734 0)
(.cut 252793699051
(.win [667104667766,1359663672005,1749728941458,2775129352316,1264206555781,1478384227276,2119257593222,135113250198,2067597175490] 0x81e07e81820e516c31423e60ada26c1ea55b267e842d08eceeb19bc8154379c524c9d8933143c6c91450631fbb76eb919a158ca8d5948fc99117bb2e47aafb99ee73d79dbeb3826024a4bf96126196e1fac3620655a6b10627b69b40e9706dc956f36da06d4908508414471e2e5202a40c67f3143b020cee923f8c183e95c4c54722690e180813e052028667b2481077c1c2812034148da84c140731 0)
(.cut 373052847851
(.win [0x27c20b7231067c5f31172ac5,1500866684] 0xc9364bbb0460a7a99680ff585af8e93265fa2e60f3ecdfaed06806020e 0)
(.win [0x92bdf192a85,0xb08d3f5687c,0xbfbc5992ac5,4919414573180,6880168842188,0x540b5bb60420d478,29567326169794,9966420022674,1721196402054,0xd84e6cc9586,18649648469900,5824035624905790,0xec0b6d9e105bc3788,0x737a790c00ae438,8231320889446,285253920870,2863867679797,0xd9650fd9d93ce,2142273066258,0x8beadf67dcc7e,4621921233474] 0x1e39ae80ed22b77c33bacc88b51146aa79aaab61e8dc5ae4cce2a4c1fe06a85befc71a06a372f0531e5a732acb86f4f9564875bd171e388f490a703d5db7a41fc25ab68fa6432c458ba4dfa6fa2c37e28864615ddc049d9d61ca2c6f73e5f9ffeeced7cc40630a014624139238e409adc0c0d61868222b8331e99a21c85b0209523e1cc8341c0ea63e1482766b705670a13d2050162c0408684c946a912f192c81c33eee00fde7880128dc0783c4150229b091b338059c5220c160935 0x5f56e066169687665ba5c835cf07e08608608217e081f80062786379f7d88a585daa14424283))))) (by decide +kernel)
theorem c217 : Covers s217 := fork s217 254971066221 (by decide +kernel) c218 c223
theorem c215 : Covers s215 := fork s215 375468701549 (by decide +kernel) c216 c217
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c224 : Covers s224 := w s224 (.win [6689075483058888,0x5e8e97e3400b1ace,0xa699303c1c0870ac9] 0x1b24243fc2989320e34f949f713d8bc8eed28e5acc2a345495290d428b0df3214a6ae1a6ca05d8d7379bdf2fd29ea16420c42084200420c4204224ace0a039b 0) (by decide +kernel)
theorem c214 : Covers s214 := fork s214 254971074285 (by decide +kernel) c215 c224
def s226 := a s225 375502322523
def s235 := b s225 375502322523
def s227 := a s226 373086411611
def s234 := b s226 373086411611
def s228 := a s227 254941706093
def s233 := b s227 254941706093
def s229 := a s228 252823657307
def s232 := b s228 252823657307
def s230 := a s229 252823657179
def s231 := b s229 252823657179
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c230 : Covers s230 := w s230 (.cut 254971074285
(.cut 254975260523
(.cut 373354846939
(.cut 255205955307
(.cut 254941706091
(.cut 252823656155
(.cut 235613894379
(.win [2531630344311,0x776ffdbc00b2ad5,1114153235336,1149982266642,0x4383cdbbacf512,195922285846] 0x4b84fcb16187e6270efa25e331d5134329c550507977aaaf6aeae33e142ba44b091c54746e3d85f3dafb5917b00b8d4e4ccb00e8dc9b50e225e968c9fb42f39ae5639f5fe68c347d7954f4f207cfb40b93dd7bf6a8321ef74d056e4992bdc85a0d6af8dce37f18c4699d41b6575e0972fab04aa74a36c4b9519d75cc5f91edc28586f2f6a44fc8c8b5ef2b4f3040ae3ad690203321f9f10cb9df14790e314e3d001188110737 0)
(.cut 235610232539
(.win [247073420168,0xa2811c0d1bce,340612404498,0x15df588ba5d9bd9f6cd596,23184664783470,0x49eef826a87eccb710a81a4b96876,0x5f7114e52a6e,240382716610,419764384647,340854105144,25210726978,113181247607] 0x157f41dbab31a927f44082434c6adfa9d8bcf51e381e0729b8cd630108167f7a294892e068fdefef7c4e873ad5ffd3126140e2fa1cab3c7957b314cff2c3b74dd6ac0315ab14fb74e1559f2c3470c05cc9e49c5b79807a77c0c229590b13d6e4df301b2c6b0da002be39688d7762529a2004e24117b41182067ef20907cb8a7081e5864c0e05b2 0)
(.cut 235613902555
(.win [0x962c821f9b64b1181196edb82185d16876,771424838560366,1186839210690,2528124954743,3710508151688,699275990422,2370987676946,78631728165,0x3e7e1444914bef4d478] 0x14774d4d3fbab2d1c9cb78c873ce50df9d1fa28420f4d8abb8b2b4c3431b7a06c0e0b18748f76aa6b0104e62590f256ca18bae889f9ee5129ae9855eb3df53002d3913a326dfe04b275bb24878fbf7390721935c772eeda2ed5959371e2d4405832c30291f497690af245ee29051df0df3bad8c147b16a6d1b0db02630ab9316b8e3543e597048143e08811072f 0)
(.win [0x7e95c93400b2a95,9647754914498,6229319313527,5338449654664,732001526837,1263184434578,2854655939990,4562868557074,0xf9147893c7,1348930425960,0x2fff2cc84e0d465,3197979649080,511296181654,2537097827718,3544615818184,0x541256dfd6c3e] 0x13f703b663f00c5325336105b3d9c9e3d1d01460ff4d09c41bfce3537b7ce5443c5845183feb43565c8485ecdb00732a4db31d1283e56a2dc72efd6400fc691212d5a9f5478246103deed1c0f175487f8a919be2f41282c8497784929851620e08113e0c8143d37982864a87e558c8885cbcc937839b5add5150a80f5477bf41439db0cfa11e4db76f9c295c03c27576ccd190bda682d26b4b144b929bdfc8812aeb83f679db6f242e6a9b676fc1bfb2d045e6952c8435b01a5d9818a1307bc 0x13e12943f19754310804126d221e45947ddcd81400da5ac92654f06137a40ed630f6ae696babab242a6682a8bee3dc7d363411741e993d91ca8d68a1295c58f9ca0e6d58e8bc55ac1cf9460f74daf8bc5ccb9f49b2917316d9dc4d34eb1641d24d65185bba5c230842107c610844081460f8c62e6cdef9401e20c))))
(.win [0x73f03a9c00b2a95,1213837159106,2866225162818,2716606212198,1708614314103,1182423913416,2390709318536,949068555320,1746370370245,1215190324498,695633499538,1341820556694,1652509168744,2145963042871,1328666153863,0x66187bacd6c3e,324355751988350] 0x5313b232e774c74c5d3c3b2a5385e6a18fadbb7ef1b6cd80e370f9698082c42a8cb447ba147efe2fc5f41a89833d95b2470aed085802b71e3c7225454bbb9e65e1fcdf9fd417cefcb4a7eb6d7c43a36f8358775a82622c178c24f8bbb8fe46bd2aa7dd261571fb896aaa0ffb94711ad831c93e0f96e9ea32e5e4fe61789c1a7f91fad115bb73d64e883e6b1a719da4c38105663344b5245088a322e2102f80867ed7ea699030ac1918e98185710ba7d50025264188fd002cd8051410374380a5f800a120740 0x47add552d8b2ab8d9ba2b59ed939d08c630939e0b7d6ed7b9f47b9d47c85228b5f093e30925d09838278ddcdb4fe25b4d8e2564f74630746527ba20e52d4eb5a327c1498c41c207))
(.win [0x9b8021752b9e,4376070267800,615416411016,8843609314248,5357815540290,2375786771329,2152193909813,4287170177079,3976148866322,380808762311,866230036599,1262580979094,2329938531207,321921245064094,3649724819558,0x92070a9bd6c3e] 0x1e9ae92819b6bcb6cce9a016fe2769396c9617b785a66818032d8241de87ee65cea7f90f1712268242f5b8be2ff9466efec114b6a09cf99b1b18cc9155e4f84be62df9af11bd1db83441777e097e69ed790b67529405f074a33a4e7264167d2c87f5e95d8163a7e554eb14c9221295dbb9fedde7963007ba183ab0ebb9a2858a7d022022caa02fa8cbebb184616f39c2ded61013dcc379a1d81e22853124bd01cfa69d1d6d72954043943854bce0305be88c1b48c812083a 0x31ecc34b8fd2fc28e50c2b7b956a781f763c5659f5e982368370cebbec5cd5b146a8aa961969c697a287b18412284))
(.cut 390233175789
(.cut 373052847853
(.cut 373354837851
(.cut 238029813611
(.win [1995147667575,0x12d2a7548ef57ad9da731172ac2,0x6c143002f4c103f786d2e59207b720896876,0x8baed2a01157ad9da731172a42,4293196059592,3400820680759,0x60d0d1cd4d53e,0x50f54be17fbaab6fc23e3cd592,2139591333138,0x989c06bbcb657f5e9feaa847ea43acd516,889184359367,2448085297270,910226437000,0xc22c3ac0bb57ad9da731172ac9] 0x23f4d4a4a14e8dddd76b4d16a6287e4f4c6212f614e4c718be71763b04933cd9fcccd1556f5723b619f79cb93839e0dca1c2f68666b2fade26c29c05970602ba4e7dcf0250b9bc58cc10e0847e5c33ce6f23374e8d28ef595c3131768c0aef57ae088f913de28015d20a93668b14dcd491f18305e478a74306310a4fa68bb054374031de09aa5591622991594b3841fcb3c65a2489f024d7e7b0c03ae705dac25322c08fa3a08c1207b5 0)
(.win [0x6f6e28c62557ad9da731172ac2,852207932360,0x466ec65413baab6fc23e3cd592,20740291504878,0x8012c6c5ac7e,688242649143,356023207777598,127199921465] 0x15ee2902d271e22a01c7e0a9478aa599fb60bc7daed5b9a052a30506d321283b33cb8e7bb7abe8526b9c359249268110c1e70f5b508d74dad6c19a79eeb964e557519ca18ce4c5ca7559404bd13c316d3d768d02e6ef396dd30e123b4611c60468103082422544cebd4190008b1e72a2bfa206f001ad86315886a380cc320852e2c1af002e720c6de3d3b880c0f0633 0))
(.win [1984835184759,1131097188470,392866453859294,99100464072,2299727786888,2722472977464,0x119ccfe42f27e907d9b31172ac2,0x1ebe6919372ce1ee1ddada871f9cd596,2729049117970,1804155261895,480393898102] 0x1ae598274cf2f84d2c0d1413e8896eb61cf48bed8d3fe58de078536f5121cea53788e4947b7487e863ed3204bfd11ec322695684d3ff77225f3bd6a552876ae62383b2a3405ef1afdd4dec938322694055a24e9a7b00821035b1b20ac5ab39210de2a7db1268d46a061888ca5d35aab7725612559ce5a0cecbe36e622a061244711632059e843eb8c6c0b78220caa8532f1a8fcc70807e0cd0f13e20e629164810582b0205a030d4da4d2ba821a204988fcc2c0a49640c83106d5026d59101c900a05411bfc004955f6a498505729400c110745 0))
(.win [0xfeac552ac2,366732606254046,0x6d86bab4d53e,454114764919,212539615350,601915970834,978487907271,0x6d6232d4ec3e,154819433416,326038396431422,52802240736318,210633545110,483535934866,866860196920,493485123512942] 0xdc0a891bc3a70e963ab89209f6b94eef1fd6b49affc51014b60d90adf0a7990d7207492ad5241705d25e1a896132fc1eae66c29fd0313a1b62378b5a146f30f6f0656fe63f3f70b734b5a942fe104488569adab6de93803ed0f3149151cea21ff4d191fe44fa08f8a189e131ea3f2805d925194b554a663233f8eeee6f4dd204a790e1205af359a323a2942040780022b82850d03fdf249268579a8c2eb313e600cf8868c8a9916916ae578745033e8f0538a01df9e344eca2060aa40618a90ca0f0646 0x33ac4ac3acc44d54d1d8a877a568b9a8311150f12cf153306e121f1e6a8ed9d816184))
(.win [1145476033218,550736833090,1822514811848,458216322968174,1210501113958,314398024600,0x92fe89c4ec3e,801205479479,434845870199,1143604303122,257075238294,512444371911,800221827001406,364920214407] 0x1c3ee7ebac99ae18cff6cc76fde6f391c189d4275cee386bfbae63f11b4d8f2c3195406ac701f592c849fb4c1259bd7ef9ece932abe5b3810f8b3573a887a8cb0859385d3f2ef10b5cf502526a156cdab1b48dc1b8c3ef43752a648cbe5ee2e1c120cd8db88899b4531c5b55d455ca3bc4b70ce2a805f5c950ab2c88f2c43d6413f82982f89bef1454201126cc643e47fcf728f43f97e7c24a63939034155c48ad77b9da0eebc7af0583a5b604308cd1283d4ee538881006c0 0x262bdee942128bdee7c0eb074650745f27420f8129f083e518c1d083a2f0529ba64d328cd547c9c02b67066c98f5ddb3ad48ea9c9af8be0f93e318c2d107be507c232739f02d72107c6108422f7c202a846117c22e74a109401c209)))
(.win [385912722706,5949674898,0x645c48012a6e,0xbf8ece891bce,0x3d088d7efc38db4a65fa74d596,13744024160,0xca4bf0cccfe,0xea4340e438] 0x20674694a4b5010c89a12a5855a8090a6b7c22ff0743df03917481270196336177a58e41fa4c0edb4b21fbef3ade304e576685dbaee99d673d7f13065ce1cc219cb6532be025885535293b98733ab5545da48038f79620424fb3418c64d1866e3be165497edb0bf1e8f1aff29acc8866155e559ef43309035f39d113448f793064d0b92266657e266b979365117c8fc41465c1393e149c822ed9e7e853fac611063a 0))
(.win [58243097897886,224131355592,288088206018,116250456961,92058171010110,0xba1f0a8d6c3e] 0xe15eb0dd8153ae055d9e3c156cc528688c960797d50c8beae230cee3757c93d1d81e94dce1d3b5ee74fca4beb22135929fc52fcb48a9ddc5714bc3fee8b5824ae75c9779ab471dac97db99f65c04d05575eb89b66869d121a41ccd53d53014f5be682577782e55129ba8efb77079817ef9392a1e1b50f26a52d7bf54605b870c51405a7548e014908d9420690476a12291888b2570540e9ee5de8080f063d 0))
(.win [36096373238478,715158234532554,0x10ed851d2800b1ace] 0x829a7e9aa0b57068e361b042dcc96b6c6f98ef855e1851eda1db6880deabf78504f0e593b70ba12565c42bc176a1d1adcf5c568dc3cf21f23544f7684060c049a 0)) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c231 : Covers s231 := w s231 (.cut 375233887067
(.cut 373351175899
(.cut 392409561947
(.win [25342790912119,5425818976201454,0x7419fa2f292a6e,0xa841fe96837,36078986269640,0xac5ef5893c7,4826665585011774,0xf13b83ecad2b9e,0x28aa45079d6c3e,8550875328502478,0xec41dbecb12a6e,2914551935751] 0x130a6c9322a037bdf605378e8614f58bcfb096bdc22608f315ebe8e084d5c8022cfd3ff43d2d2d35b22dcf62edaee9b8f85448bd2271a1a83bfec14e3a816bce346aa7694546fec357f7f3c10e4980240560d28e12ff82e0a5cbc700eaf862a3e275859a4f5b8ae22a45a574814daf1fa05a065f184062011d25c3cace9f9ab76679f6e96c490bdbcad600484a2a70646f4777b59e51835f193da52cbc79a6f94e8ba9d540215959aa3f5c81d2a94abfcded0ed710276a6a8037d892ee6beeb812ef307da5c24ea8c2a91da83d5c303ba9a2081609bc 0x137ba5a9981ad397ad4826f0b61652a8f8aef58c847486b6529c632745cc58caa6d945aca464c7c5d50a912f274a2a7b6928d200bc7360bacdb59c20c7b2a5177c1f18be31841f07811e069d66ba32e8840f21bcfa1083a137b5b294e7327ac2107c2307be318c42420a)
(.win [3606926944311,230024602680,0xa1a0a879d6c3e,2439002002376,62772263606990,3874768630663,1403536093959,652668190387262,0x4d7a8d49d6c3e,0x3bf8b8fed2b9e,5665972072295326,0x39c6e248012a6e,718829046007,0x94614ce795ace] 0x1a9784eb46dea9f803bf7e6f6b8fc334e35ca35cdf5f293a57d6cb8477eebc8cb02b7070c62dbbe7d6aada5a9e3fefa0a3ea16c7f821b31659672b78431e4b43f2b5135975067c6e3f84acf27e48e62ffc9e5ce8be6d7062a5f096c4b81813085a22b338c52a42a5a3cf5a3f7c3fd6a04f3f9f59ae3ba8f6e5c496d9e9022a76a0ab8c4d1d878f0e4e4d6485408f0ab60b2c8e818089b0802def706f9c59b432f5cc3b9228ed9413d8882d4461817788d569c618b102c25029bd815e8510813083d 0x3b663226d3d90852f05839a4272639ee8c5737cc162e0d4c626bdeea82d2069f96366ca1b31d412ffaa493df17c5d284a0f801a6a1b03664c7bf3a8a0319a114caaf8560b7bd60f92c9498eb3ac9641b40516b2d6f7c4fa6cb4f38ff33a30745d1842128bc024212922963b1d0a3f4120c974e11ac26c835ae009c3a30e6cadd4a181ac14dbe10842108c1f07c02020e))
(.win [0x7b243856d2a6e,0x45f9eba38d367e6c0cd0c23e046a8e1272866,504648633773118,796979946552,443923916855,0xa4b0c7292b9e,0x616d722292b9e,450904232903,0x1703ee9027e3dbe534cee931cb49b779cd596,0xbee38bc55ace,735132886330430,509897122826494,0x4b65faa70c8fe] 0x93e35efc8e7584d5c76652f81bcdc298d61bab7e0f7cbe8bf3f87cb6270ba20d75e52699aeb4c960b9bd6516ad0ec237bb25e6fa97e60eaa4552d295fe22ce6f9616e23aee707c99917efd37658ac0fabcb6d8503332ad9bf1d5eba69bfbba3bb6926a96ddbc1d4ab2ecc04a3c8ba6e991fd2dc94ec02007b76edac468209ddbb855ed2d00c919cee99630a7379641e150347a662aad4de06a0bcb9dad834532513d781fefc1551d2c5fb9d8204c30e36007838886640821199a5282fe444e0b3850622485130dde100a1106c7 0x19424f6d68f8424e63e02331745ec9cf2c8b0d309a9b1b89412fd390b9042532d7992eb45726689a2337c1ae7ca0e8be7ca4e749ef9426f83db036c6468a641f174ef171063a1184630939ef74018208))
(.win [6076554635315,5396215457847,0x269b7e42d92a6e,0xe304588da53e,0x4cca081000aa512,2142331511861,0xb0394f60424d512,2116475720647,8944470934760350,3784407835704,0xf338a49783,0x74c961acd687e] 0x47382325ddeb950a486103c8ddd49397636d36cbdd45cc0c4b97f2fa5906a0ec376f2399e99451ee16d6e7305937125d29fe2f009c5bed2d60950d1372a9c694ff7191e42c58c382fb32c3ffd2703a7735ab8fdf1f4690d54a4f83088beba4d58bc6a71608c889df0f61664db26414f53681db0efcd68876a9d63bf5fb1d761730d3163cfcf6643a5d5381bef33fbaa23a06b080c232a8c37d6b5c70ed6c229fe0ae81d3962348704708d044b73286cc330ec1345da00004979883d79110fd225fcb000bae010a586161528c81408bf 0x8b6a2d739ca851936debf4518421083e108421108fbca2e7be116c2729bc1d28f6c5ce7c61284a110ab0c1f07be108461184022205)) (by decide +kernel)
theorem c229 : Covers s229 := fork s229 252823657179 (by decide +kernel) c230 c231
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c232 : Covers s232 := w s232 (.win [78343488744174,463793869892510,0x58301c29d2b9e,0xad63cc2530e24fcb7fdc9841269ce1272866,66308352608,0xa17e664087283b,679813387208,490712418544702,857612469718142] 0x1a2d8f072673a67abc6869a8ff585cfcdfb5f50e17973cf3a9f75be457ae6a9a79d71e5e8f8900f4475504a6790696a362494e0aa6d2a69d6d7ba8758c1218d8ca2864c9d1a7e5c9f007bf94ad612aa06f7ad4fca3b8ea295a919d68fce2b7e5ecf4d5b82a2ab856c67fe897eca2fbc5c825b53f047eaeef334b778928039d589505ef2e6877be3b41c508838c1b08a460a568b2258a5fbb44a46f5f117e1e4bec7324476b3dc127598a16845661b867fe64338021ee093c8a48d841c81945b50dd7aaf8180b2ec824168c81006c9 0xe4d858e7bbeabd4a31dc25d29d270aadad54012202) (by decide +kernel)
theorem c228 : Covers s228 := fork s228 252823657307 (by decide +kernel) c229 c232
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c233 : Covers s233 := w s233 (.cut 254971066221
(.cut 252823648091
(.win [756943109041118,119485574017,559045884849054,0x41782abe12b9e,83730967440,3966319268808,592499774410,4794212367542894,1270218844215,389346376346686,888852505656] 0x82d1df1f8610a8835d71d2fdaf26cce2ce561c1819dee3ad99fab8016777fc6c3f1fc797e54b29a58cec7bc0b8181762d3f4e0086d521204b32d685dd3b993fd814c9bcaedd71b36a8d5515b006044e931c8bbbc804d082ed25b32139a95efd43de07103cf286b0453a7d54e05e4a27b66e3768e7ab97f556396df6eb6c38968ba192980d667f81cc68cee6f539235470141a89bcd03c21158cc316a5b2854a4fbef24a7b62191bc9411d72ec3df552d9542b349ad710a4e48097374da4120165480c2b9409563010a1307c1 0)
(.cut 392644376301
(.win [4698095037313,2659216835705,1351614778490,2831041221729,3577023632328,2299235210186,590685463608,0x66e5830468d53f58ea9da9261193b4d596,817752117701694,0x95e0dc08d2a7e,0xdff95c584ec3e,801651323906974,0x4e3f2d7a92a6e] 0x358ded71a06dcfb87455b4cdf18c921345e0d651b3a39bbdcc0f13eee72aef3d40b2767b433410d8b1fd8d14ea20f75c8dfbc912822806f6c25fd57f91eefaa2f0323f42bfb12f01a3ad7c48851b71de77b29ef8bf3dbbba62ec6bc759f69822b510b8ec8c1df4209ae5de1a0b0f8f47e57dd1b5de8a10db7c6e12e2307baaee58a488445ac099d21392a1df6b1b061ff03ebff400335d082914287530489c60313f1a013bd05019a2806ade09119d882e0b60421e4a4cbc6418456338365483431ea0906b00813cc20ad2401454650ca2a004f6c50485c624204c11803e38c140846 0)
(.win [1347550260097,0xed31e92b89,3712027268040,0xef19b113ca,0x7979dc584ec3e,1464667280266,833419004986,72489421946,1877833733217,0x39390fe652b9e,553038251895422,0x39834657d6c3e,0x4c09657a92a6e,0xff5563fc12a6e] 0x1cad19430ec128ebee3bbcdbe93ddd1bfde3044cae78e9106f15993ce6dfe7ff68855a84fe36f05d997ce30dfb75c68f9b1fc46b6536b4e1fccb2c980bfc8438afb72e0363f4383d2ec8654ff79421d544b009e4901a88092afef9057d71a3df353577e39f3e8a1eb72e05cc595722df5c1243b89924e9c053c6df6bbd35e1378335aa9298b0c8cd3ca86286200324630de80a8a1300c1a3099302559798f37938f72750209bc1410a0626601925e1001e4c0069b488f200188671b8f0c00f42c0539001c28b06008c00336099ef18a130844 0x644cf2aafea4aa01de05e55426d58aa6f945e6d6bb5d07462e8c2118c41c28333313e6315b25413bd192735b26d2b3abc36538c20f8c5ef9c9cfcf5ca0f7bdf07ca309bc1a207)))
(.win [463900533402510,0x56d78bb800b2388,974376211400,337502345161790,9493638192,925256717194,0x6e767aba92a6e] 0x15b96d1b2498b729e8bd12d5a4aff8389ccaa1cb2c79dddb8b17b8c6ba6c51831a13d2f6570e08fcb047582d3390dd6a72d255c9b2130fecd81a581c906e8fc47dd2cbab8bc52d7e12291b68b1dcf4ed0f22ca612f67cbdc4b540843bc92d7b6cad0500689501f8701049f4166920bd14820c5901e1501dbb90a4e102c74201720c93b8027d630264e0d3b6e9a91d91073d04170b003a2c21ba64bcc110735 0x4fa1f5d75dc7d7ae97b1800e281)) (by decide +kernel)
theorem c227 : Covers s227 := fork s227 254941706093 (by decide +kernel) c228 c233
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c234 : Covers s234 := w s234 (.win [0xa5c1ee871d000ad47e,0x5c16d89f800b2b81,7356669857442718,9685163140262814,0x296e530203c0d461,0x204c5922311d000b2bc9,0xbf7e28b03c4d592,0x1dc7a604086c43a,0x3a2de50144ec3e,0x3fc6f8d800b2a42,0x3316cd0a55b06c840872836,0x195ee7a70bba6a80132a3e,0xd32070871d000ad43e,0xd9408983d6c3e,0x5aecdd844ec3e] 0xa1655f398ff300fed198fe1313965f6fa8a0ef99062333cb10e2e8b10d5ef44d83d26b2464321b801ebf428fe4ef6a946f08c4b03df75c282aebca834396cabd56b81564199d1b77d4ea69c6957b4990971af47483b33e09c221b2b53538b42c709260bd080da6e1026608810540c08bfd4860c39a0827c300539f000048ac40aec0019c3a8026e8ec838b96017a588305548f4d6078238643e50763d4038f231825c35a1979d99e0e1e1a0d8a469e1bf58b881c66156de51685241140c02200f85d02022fe115d2c0209f4e01c2983820ca1a21c4378042e6c60c07d00b0edaec1cc160942 0x85c456b9c938ad1e691a0ad45cea4971751747441e202) (by decide +kernel)
theorem c226 : Covers s226 := fork s226 373086411611 (by decide +kernel) c227 c234
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c235 : Covers s235 := w s235 (.cut 252823657179
(.cut 254941705965
(.win [56849950839,282839050358,0x4e3f78324133c8,0x7594707d946d2d365090dae438,26602149270,0x72f0ea04978e,87149602918,0x118e5ba7d946d2d365090dae435,0x623f0d9e0d64d5cd512,1384737474,0x4ac40d79a5790cf2ac2] 0xd93fe68787a53595a92a95fff01c9bc64cd87650b148c0b383ac0ec45d0b8754e7f8d76628e37dbcde36fb9484197e97076aa51bb81834ad67262f6f6e33f670870543af93f7ba356b99c36be718aa88d73bb21b767e441997219e3fdf6c8523943d58b5a91029f534c10dea81b5b89f7875d6ba9bcbcc09fad1d6e5701848d8e76787c82abc59915a21a3084466dab47f150a100636 0)
(.win [0x7d4da40133ce,259712685002,132951402615,85079851592766,0x804c2a192b9e,178954528886,24235042871,83089134251070,0x16c925fc00aa512,101495641494,72503563143,85941643366,0x4b770d9e0d64d5cd512] 0x5e5251bbe574ff0cc2fad3d89fca61e1376a8be16d6f8c3bd796a688b97e7711fb42e0039248b525f37dbf61b42a3c797547e8055438c0f6847d6924ecaf4d99d1d15d5a84b7b85b6bed3958669aad09934227818a87f151a3d03ea088522a2e78b7000d04d929cf6fc279cbda1f17d62a16c88c7e5d019f8f78525d7d25e6b2d2f328d7787fbe0b8442d0a843b26a0b66dbb71e7033b51b408eb5a888374e28846719c2200c32f0480e0543 0))
(.win [0x5bb7d269687e,0xbec2fd6d008c9c424a90db6833,0x92448144ec3e,0x3491d00d4b7c9c424a90db6837,0xb6f060e1225dab270f85e026d998162a512,0x35a9d398feb2bbcd592] 0x9174051cc8ac404a9ff4254d003b3b6557b761d5cf205f57d01b2d2c833ca9e12cb1809f5b0b3980685e6689422ebf0053012ded687248565ef75f6c69e238236c744869e55d73405eda111839647126197aca10fa3a039c55ca952d20eebc1f092a6300b0a8224207d3176a3605010ac6803b18036c319f001a0018f04227c50a20861ce64fcc576a39c4325d7004370246030b1e04a0e05bb 0)) (by decide +kernel)
theorem c225 : Covers s225 := fork s225 375502322523 (by decide +kernel) c226 c235
theorem c213 : Covers s213 := fork s213 252823133019 (by decide +kernel) c214 c225
theorem c197 : Covers s197 := fork s197 235878136685 (by decide +kernel) c198 c213
def s237 := a s236 254941714267
def s240 := b s236 254941714267
def s238 := a s237 254971074285
def s239 := b s237 254971074285
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c238 : Covers s238 := w s238 (.cut 235912223453
(.cut 392380135277
(.cut 254971074411
(.cut 375233887067
(.cut 252823133019
(.cut 375465039597
(.cut 255205955309
(.win [9185252722785,19462140799554,23296731060939,0xd8e16fda513ce,0xbb8748cd512,1865714799301,3050838486069,0xa9e8fd43781,0xa59eca112c5,2486629395509,2423079905941,0xd9cf664fef2f56746397b72911ac5,0x4c2b0ac7292b9e,543844545710334,0x29291facf5c87e,8451907186627534] 0x6447f740fe1224730e841418156c590d80f299947c9f1f630a5429a73d88537862595e8d0c593efa437ba2cd8326be9a8d264df78c0d9ca18a07c3d384872932cc76f35af24221dae04b22f8db5fbbd73d65d398f4620e797258376e350cc660d3c45257ead2554dec1c1095d8edcdc418cc09d626d9c591bf1ef3464bca4921ed7d4d0ffefacc1930de43756ef839e093873508f12279c46f98821661e1c834aa36c5518d8dbeacfd5551f00a89db72328156b91fc7cba30dcd273ba1cb08d506d8c3db5fb7c7d006b03b2a15083c 0x34de138fc53935d0466c3b65a84906b3a28862510d208396eb26acd418c988f6d5f0a265164a0d9553dbe30845d183e107c6415a337413194d2e85e5125db8be0e8462e7c25180c809b31655546b617aa98f1a6f7bdf2939d094e007c4dc317034c3386bf004b59cfe95664d2c2d17451e463573a717b21283c2020c)
(.win [0xf4b7856d2a6e,358973516482,74020891202,90510191319758,0xdc16fda513ce,0x31d7afc0870ac9,302739156702158] 0x29c03dbbb39b77e0f5e142cc420acab774e85772a9790db304f14fe3f6b41bd07966d2842eb33c88c890fa2e344232c9cc943f61a8fc490c77b47c704ca72a4451bcebf3b22fb7ad4fba1bd07115b7b44291c6ea67950b89c561e51e3862fc86225da905f0050f3f20e418f4703455830296c072d604de696e914db700a4e03b4c20721c159e8c0912da51940a110634 0))
(.win [247093865154,2923984136770,0x516be2af12a6e,0x4c0be1ad9c87e,0x274fd7d6c841b2c56179fde0df12c5,1792029545746,220997669989,747427608449,4847814565255886,668308195425,0x5cc7b78c113ce,0x6326f7e652b9e,468486001339294] 0x482dcab393d00e6cc43b4b92e29b073c152b2b9f50dd2a1c60596e4e27d1f0e7159b4ca57bc5e6b5acf90d12724420cd8cb1e4acee8ccac9417939c96bcb9aaaa82b543ca89400484c750badd88dd7701cd98a8dbf91f8a00bac1ad3769b0603f96c8a92563ac098ba79d160a280d9c39bcd8c9a68dc6afac2df20bcf1acf5d45ff5625f51042e2ac064c9d43c891c7b7afea568cdb3c9f081985dc2184db21221477d67686856c32a939b35c70b0221c4b558f8f410ddf4680945297507b409481307be 0x2d048943538eab540bdd2869d779f4f56d975c82799b12952ee0b334c2bb305b03c2a39e27606627e07e08a3805e4f5503d0b713af41342dc1bdf79f9227df82481b7e12c53d13f146ec4f4104313a5a489f8de7e281e7e08a0801a288))
(.win [846016362170494,1145806596674,532232128609,716965702717,446957415485,0x4115c06655ace,0x12b3e8b200ba941c4e78ad8f311f12c5,494351755925,249142458241,0x3d2b6f3dd13ce,672532845842,7918900325,0x699b435a12b9e,0x54b6be8d52a6e] 0x739015925749528144c8f68f3ff0af49815532c49d80aba683d8f660bc6b6ca63b1edab8ada2dd5d5e37a93031990edb82eb488c1fb1a2a643c75345a54efbb347909de543fff7f3c9c2f535b1684649ae4e19badd1d964430dae154c071e0d9b11b0f27f2f6fd77616a1f604fde808b333b9bd08bddac91cc3dfc81fd1e3386aa8e43a3efd89d3970f151d807d2ba7fad5e413a87a10abd0ac9b7b32d034b00fe31667cc5ff5c1d0fe4f17750e2bc6b8d73e893d07299e67468d8049c306123e0307d4305f10081307c1 0x50bbd4850ea4bc33f883a139f34ce50735f583814516f8ca546ca10739e138d0936af7b614832529195841ef8bdf18c22f78024a1accf2c175e05bcc20206))
(.cut 390266207069
(.win [692193645970,1569169156674,0x377e1f7b03ed5ac2,4717414765842,0xcef57f4ca53e,0x3163daa8c00aa512,2751281088609,8312770073285,6675084452375454,0xc1caff3dd93ce,638426298241,2261202315925,6350364240365694,0x129e4dbf223c4e0aca2664c65aa3298b27016448a8861ea97ce,0x3b2529e8d52a6e] 0x3fcb13a25984183a9a607c7f2d115bdfd0da833cc857922c783eace4345f0c2701ce9fc2a02ba01f703dd6ef47917188503bae09e5daa7d63194d5545cd14d888a378a79ca74d3136c463406b90c9831f747b2cc39d30717aa870399ef9adb0c954f4f42277a9342f09849777f7fe9ed227418cf8f50be517716570b9942c312e8ff51f6d9f9474e6ab1cbdcdda4ed4252ee7a4c5bf0977eab84e7f5d1f61ae59fe51e5945f09155ef3b1ea424b2ab930d8c82fff08a941e793af091d077a30dc9866ef517009dae7f1a8464f2353b00045c4b081408c1 0x1bb12996b04c99f8093a228ac1f29b65083e0e9480edb85066ea4633839f046ab464f7b9b16ca108cc2cb768bd4c9bde786acea648be30841ef8460f7c422206)
(.win [552133224941694,0x44fbf64bdc87e,386742208609,991009978241,0x1f4528c6bb3eae7fe3a99311b1383,149555565970,0xe3afda8d7b0a3568d4b9e6716df9d162a512,0x4d3570bd249f7cf3189e044ef595ca4d5ac2,850894596674,238788356802,73454900325,0x2759c95dda1f07cc3f243b0fc5625d12712c5,813200129206894,665566211812254,81474955925] 0x45a27c63a61aa98b40afb6a5cac789c2d5ed7ad73e9e51adb1f130b53e641c551d00039b4b21810d353e65d42a19dd3ae69c7e36f9ceb759a691a6cf8b9a66abb25aedc4afff873d93776aaf9c72bd4f2648c7472f4146e502159681856727c15218f6da5623f6519c4c2443bd96d126913886b451fff36efcfb3b44973b1992875f849edce3aa108acdfd7f8615929d0391000b417da2324a2b403eec2811b450770e1cb44072a04d653bc10206c9682bb170811d7e40b228615bc0c81106c2 0x1739ed64a908cab06adc18bca8e8ad734e20a86a5a6842108420f8c1f08835f773650ad9ad84230078ad989d0e7b950fcd20db32f2841cbb3e0e6bc1c206)))
(.win [0x1eb6b78e96e64f5740d32b9e,131844614850,0xdcd5e19d2a6e] 0xede21a2455a20c9cd39ebfee4849493d9f2f5fad350f3f476fe3694e69a1c31a0be09d2571f59ac045eec73b2b8270ae34afb21ee9b65a96c22e4b1ec0fed02c1649a949d71591d063d64569b3a75ee4e86a9946cf0116e2e06dcf8028149b8cb69b54b2e103f932719b99e6a49ce698bca9d93c35ef7020d4824360c77c0121013fd8647b04534b8c0d05b6 0))
(.cut 254941706093
(.cut 390497425133
(.cut 237761379179
(.cut 373052849003
(.win [0xc269d41c877,8588520928135,0xf0372551383,0x9309796ce5b60ba3ac78efc21520ff29d12b12c5,0xa9abd50b564f512,1558760713267,0xf54d29acd4aee,0x76fc28ec0870ac2,0xc4e09f0c7b19d738c381d0add41d9494eac5ac2,35817758233550,0x5238b6f3113ce] 0x1535a9763fbd13e239c9e385879f198c5143165b10eefda398b33deb14c91642565b96036cf27ccc053ac858b110831a649b628fc7085bd4f5685458dc641ad4506d07f28ed72fe54c57d63ba91f927002f2668d1d1641425578d8c1cd1ba4d3c397b2a725aedcb9d54d74d4959318782fc3b8501c30fa8ed19c1134789ca81c21598ee17a4c48be36f82bdcdac82cb40471e5e80ce8a4ce041cc5cee9ac8c1c86ccc98d9ea08368f3ea53dc357fa478986fc896d6d35aae150acdadd1012676b9534db2ec51594873ec9dac6052293e2bb0c31a5c3ccc697dbd7daac1d2117afd173c68d70696e50efee206ee81508c7 0x2807e97d862e76841da9f9c14281)
(.win [0xfada9d3387,0x404c4f8c113ce,386027238279,823739926647,0x1e9f64ae3d37d69ef4e6fccaa8427312712c5,9707562459842678,0x7d50d895a53e,403944368350526,0x227ecc7fb5f67b9fd8d1961fd264aea2167a512,698200929563,0x8ec3da3d4973a81cb88ce191fc5ac5,0x39b14dd1d73e89f28381d0add41d9494eac5ac2,86180440642,0x139e07d0d600f2866,0x84d4aaf12a6e,0x2c75c4405bfbed012ed1dd835bc000f1ac5,455549176883,0x18cf0b403fd0ae9] 0x18198ca254fdd9fa8a0266444b194ba41f191f4d5723f69cb6ce154ee5f7283692ffe0c356b44b4ff1743176ae2067a9c1b0a7f0b0d24cde8a05a9f0f88540a0aa14582bc269fd2dafc442a5c40a10a65cc516e00703643e677b51b7c1929230ff7eb4b9877920fb180087c3687d2cdeb762b3c16c1907fc18b031824fd14b149c3f7959421e5dcd7060fb3c7d8f3e8498314d8a408202aec7dd78613e94ea65fb891c4e349c19045d6445714a8d2a52fe224b01bbf1052071808490918b82c62348081006c5 0))
(.win [4882511246215,1650275660679,0xb8f21000a3586,4510371615619,0x72ebd9403f5c876,2342390125842,0x2ece277ac169908bda873817311f12c5,0x468b7cf4da53e,0x62db103612b9e,6511762737539694,7918644275,0xcc8637f4da53e] 0x3aeb5fe1c8c9eed68028e668083d3c11ea7c2a8487d2d49fdb284e30e5f18caf6726ccb7019d2f36032efb20b44f9a5234d9279883b0cf230822a1e23d794b2f5b8eeb87a247dbdc7f6ce8cadd19c6f18dfff4f2686608e8e434f74f18d51d21439af9671e8505fe620f31a1fbf461b1ff06e5772553f662e80f831ab90f56af61c8f93e4221efa9c1ab4ee514b0cbe218e9c81b334ff6eb9d1dc3d93af6542304f9fd689e77302f96663baf83bf90f5f9c085a220a019d7f336d225b8eeb0aca3b906fe332cdbcdf6b2e427d179f7e6ac1e2ab6db2883b596b2697010d302a0486a7b005711e30ade988150849 0xff1e6d56aa9bb92f4583f83e977bdce84e8f64012d6a2f61d8d8bdd8a402394173abab092e329267a3c1ef84230841d17c1526c20d8423183df18401e206))
(.win [371138421658574,3114463990659,2797139735431,0x4273a50e40b88cc1040b6ad497312312c5,0x68a265d305ace,1369642906503,0x71d8aaf4985723b7d69b7d8cd94ec35,312213564467,0xf42e3803ddc876,0xefc121c877,71779483438206,0x7c74d41f82d012d435,1506907051282,0x402786cdd2b9e,504090223782510,0x881f73db12a6e,1376091974210,34463955364590,0xcebe283b05ace] 0xc9529f851bedfd33cfa5fe4a116312a501a531d0dd7fdf4a0df1bafeff199c985a3f18dd206bbf7b7ecf93a0b5b9abab42630daf04a318a0b03efe6d228f0d20f54edf906753c943de9363131341aaf1538190f4c61e8e7e3f5e9e25e6d1b0b1ea5a2558748692258b41b4ed08603ed348a60104b12e2a35c0795e7a8f5cdb8adff1f72815c132740b9bf5200a70f811b8f5565877c62a5f9242af3a731869d4ecf34c12320b244d8cbe7eb21018a9d08089381c9b5b0518508ce51b2098081207bf 0))
(.win [0x25d7c08b88acd15ed848807c9181232389,0x3a458ea1513ce,372071474998174,482517732046734,0x58b8afce0312952244547e0df12c5,409896665033454,0x951c2a192b9e] 0x3b61c993ff4b7c49397bf4f428e6a4f9cd819bdc9da4c8c3af4d89e5d2cd653bae97df6bd88a31a675d1c48a368295bc7268545049718ed66d4852c949f7e6fa28ccefd01daaa4952689ae9189e10a04cc28d087fb1e308ffe2fe3d5f8daf9f59b1dbe160898645db50264208a716c7092ad56e369b0aaa542e1126a9cb8906cfcb23875c763361b61e95a8edae949a94fa91ec4bc9bc05043dae74823c888a41a557ec02540446120739 0)))
(.win [506517847878254,367330142914,121044806210,0x89344051c87e,0xccc9a451c87e,95575375726718,236326278546,0x128c956b6c4f8bdfc6ff0a3741cb4ae716712c5,0x17659e28c39bdb847d2c4cfd8d465,0xc6f712912b9e] 0x5e8629a7799d493cfb2deebf6434fc1bc71906984d4ddba8b1cdb7c0489ce92cbe57d057b877aa1f36dc54a734012ee8a4cd551f8853ad3278f86f98763ab49ffafc66a81721688e72def4b62edf11426fc3a1051162523504589898b91a30c4e85778aad06de8c082bd9148d421079c8ef310ac106b2cf61a161291327c0d4db3ea19aa774619401bb0d43f71d2ef3b11d538d6a0e6081a6b96c76b26925b46ff05d75468819c0305041c17d0e54e38f703c2ce4e86187bf0a30192b129081005ca 0x16b234846b35ae0ead4e4f9c0cf5c1ef85e53f9b6317ba33bb6116427a9b55f6551758299468ba349464fab2105bc12205)) (by decide +kernel)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c239 : Covers s239 := w s239 (.win [0x22ee99051000b1ace,0x62bcd103acc0870ac9,0x23e60497a5e067ff70902ba71ae3676dd1271a83,3920395840414,0x2908d8c0870aca] 0x4f00486544bb457d445b363e0092a9a030954b74f225fc2f1e9a086f5191b007d6d85409b53dfed3cec978bba68a66fd211c9a50c1c870612d00d923bc389761644c112e8322182443100a2a0c0c059e 0) (by decide +kernel)
theorem c237 : Covers s237 := fork s237 254971074285 (by decide +kernel) c238 c239
set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem c240 : Covers s240 := w s240 (.cut 254970616667
(.cut 390501619437
(.cut 254941706093
(.cut 255205955309
(.cut 253058471661
(.cut 392380135277
(.win [0x5afac0dd1383,60866088735429,0xa631ef64b1c87e,37453904530483,0x5054c288d56a6e,0x1de875218c00aa512,0x28c1632b03ed5ac2,1942541364277,0xb7f7f2e8d52a6e,0x27300f117d93ce,0xbe4c441d692b9e,0x83f13435a12b9e] 0x406f35fcbd218894b6695dc02b9f423badcaaedc0b614242bbd7a406ad4faf581f4957cb25ea86b1fa2afdc4c32efd556a308c6551ddf0a0e0dadf59d2b59b26ebc04fe907c4ca225382239f7f264909b907bbe45d8c93c3fa0d81e8080c613ec05f363d242ed91f24e56c49364ee94dd22690cf8650659d5b9655be3cee53d1fb3c31fc3c983215c0b1af0e44a255d76d486a739d4cde6d1e96a777a456cb90d8c7bbecb4a7e53f9ee1750197ccddb4665be791d35b6d7b8aaa2f421b620bff888e8572700a1709b5 0x149135eb75db1b46306a8291d552bd46af859e764816dbd52bfba5b8da066462fd4363174e118be107bc9847366e9c1328ea0a5bc137865634cd68dea5a3040675a2a82fc905628986814e1ad74fe2cdb62211b81adab2f363d7363f51a441e05aa108ea1483deb7404556c26b7a93387dc75602620b)
(.win [682796359947214,1274204197763,127140705159,87872564277,352839152739646,346108840055,314989506276254,311655323216494,0x2fecb50c00aa512,0x299aa59800a3586,373555999623,0x24f9f39400b2a42] 0x1a90e8fc60891752cfc5e34141f468191fda9151ba8b4916858ee46070befa2abab3d42c0e86e42f5cb08df611e853605d2f8fed3e6d2610b52d50e0e9551885ca361c1fe3b42d4b4617cd2b137dd7c846fbd9ca6cb0874e29e1caa2f6f14fc0e26416ad17775cbfb66b60618780292135bd336e32ab60d864941c1e01d87a5283ea541badf6928b09f467239231e730be28b449c274371cdd784297f44cd734046f0b3c0472aac94820b561e317ea8116a57f842b6c491a802d8604a0f0645 0x6f55b529a9349d12f95d34a307bdf17c62f8c018202))
(.win [2440997704389,3028864799619,714859789495022,2479866845899,1623924984883,0x73eb739400b2a42,640762815803,270698343475,765387140149,722861604023198,0xc4aef6a0cc7e,0x58773e5c913ce,0xe7887d5212b9e,931731527510638] 0x1832cb9303e4e38746d3bca6c133a5c7d2696f63c47937d67ebca5ace79fa0aa0aace3e0a3099764283cb2997f2c573b051311b6c63ec999734e2104ebff9b3fd70978c3004159bc8466fc0093600030f046e5a1059d870b01e0b7729201e3eb0135400da68009190487b860895e20d2458f1b0d41efa9658a620600cd0009fab2a027c2990f400147a438eec40eeb414ed4533ff540ec020a131e11d0ad20b852e011d283bda00f3040003d0802cb0023ac0007a190a0050108a160e50e418c1307be 0x56526bf8d631de88633172a2e6c28d75a719a9251fae0da4d8f84dcc944108fa85513d6afd150e843ec9dacdb510579f5f0b2594ac550c295276ac56341d09421084a2d8be0349420e6c60f84231885d117caf0b44ee32a3a11ed728360f9395196a23e956506b5f0742128481c20b))
(.win [358975532772078,396805504051822,71643981747150,929262900417486,40405111744,22097504864,0x75902bc0870ac9,998485274471326] 0x34879ea44cd85e0574afa1b034cc7bb16c54be2a0e5bf56bcb59e7f3a1fd2497ee2dbaf35bd38f21f75db04732efd0f73e1de3cb065f429de648df26445ce91d60c03c6a15b80f94c583a72c6e10fd9096b728898b1da410c6238cedf1d0e3c67080327300da84fbcbe834f9f5e6512b66a4db4e3e7aa80998b8847fb8c595b74ef4c2d5ffc04924724b5c12c962e0ca1106b1 0))
(.cut 373086403291
(.win [0x93b4df8192b9e,6639179741604766,0x8b00f06e255721847e0d613cd,0x81c5f00251c00c2ed45a890df2996] 0x4616e7561f4d9a65230c1ff98cbcc8ddbd3f6ad4de32403db9a4cb4bf91569ab19058b3272c96a333f29c728ae4cef3d54d6d446a92fb95ae4dee2c963d6230da81ee7a54298cc808f178832a76ec796e018faff1f74f7ea08eb57b50f397f8d6d94cfdd3a988bb5895d9f6cc45ff645cb76eccf598c78a809f5e40b45eb803ee3f34a140828 0)
(.cut 392644900589
(.cut 252823123675
(.win [1364643288013,0x6db98d252aee,0x104814b8edb8c9fba477e816cb90e32b3e,0x35c073ef8be1058ea477e816cb90e32b3e,0x10aa7fd726e0e0d873c2be0dad53e,378824387644,0x27c28c350e80092c29f6896d8d461,0x6557eeac73798d466,0x69d176fcd95c092c29f6896c4c479,0x1e0aeea972448d38123d54cd592] 0x1fb2fe2fa6edc2345c727eea0f6ad0ca3eceb46158ba475822a8987ca3a948ade2477e66aab9b25834a25ead5c6d7ffb881e4b9110803f75d425f953477391f6704c4664d85b9bb1e89aba03aae689f20c8e2cd8ea84a1b1132495429efcc5fa1dcb41fb00641a8d4fb304d1ad78990bd541b7c002fc025da46b659cde52f5402962494b114a0e0632 0)
(.cut 373351167707
(.win [969927887492046,0x7793378c113ce,5457634137037,0xb357f6cc52b9e,0x58c95e5b12b9e,18532346768,901864758258302,0xee7588ec3d,0x4a3eba87f704f224cef1980a52c36,691576755530350,0x75cddd7a92a6e] 0x6963fc9ea0fd2e5e51879d16c46d919a6db298c82b43b94c6836e0b74e21d0ed182a66f40df7af686fc343d94da5703e6eb6828527747265c39e28ef6409bb58b504417ebcf8b1c3c43fee6adbf7ce5c8e2b5becb9cc5846aeb4dc90e82754afadd065ca837f842e0f9afd86f1a8247f6d3e0d90fb594e832cb3431acff490663a1cdcb851c8f104c990867368b39205b87183d3acc20d3cf11dce5599d9b4baf29be8fe19e6a82610a68b850d2980168a03666d499ba40ffbd0c062883ac918a1207bf 0)
(.win [0x5381de5b12b9e,493705292861,0x3ebd0ef8e7d40adb9540d05a78e1232866,0x41f8342d92a6e,6710287130497998,0x62f246cc52b9e] 0x585c80463b7748947cb47f5c5ed020899ce8c16d085881aed2e2ce151475d5888c31e458eb28dd8c988f3730754f44431f30d9e7f90bb3e02f1c2a4a22d079c89e8950d540e09f4a13e1987226cd05cdaf7466f1fc702d8a7028032ce790c928209b8582dfa8a0ece02b712c8ad311306455337fb1a207e0ebbfa30158000c831a84701ce3efaa22a9b05367828e105082ba1c2ec6bb127320daf00047f000484024186001b05bd80cc518ac00fb80c1865c6c5df0457a0a09df32c9f32c3a7fe689b0284df3030d40014c1206c4 0x5e9e09986227199ec5f0540e281)))
(.win [911793353987022,618631617123278,0xbebd6ee9338e,71502261728142,0xa98de51d04fcac56384f318e11f2389,0xd89feafd2b9e,0xf2c0bdb12a6e,10959006304] 0x7efead26c2d35d6213ae4209083164f6884e6c60b5189227229bd0dd2dbf255fe8728ccfd088eaa8edb6ac1da1b2c27611f4efd69d390a1c4dd66c5ad69948cad5949607124c526d81f8623a9c75b768751900443435491d161712b8e1e7118415dc9d6d4ea21999c87486235e482c304bb32071b403b7e018952c18dd383906f00974d281ac14f4b841fc802591839efe081c354689c321ca004728400c600c1006b8 0))))
(.cut 392380659437
(.win [8427972072397,0x31e4be951c71c0b0d0a20de4ec0a90d466,5733283888966254,0x2038aaf2c7e36285e6187e651ae0e72866,0xfb0c28ec3d,0x8c0a03b752b9e,0xadb62db552b9e,835975346989806,2429803670587] 0x270e9d9fde0de15465c028dc7d4e8595117a939baa66ad6d305a1e165e27d0ee5d6a327309b5ac21fed4a070527ce58c02abcdaef7cf2d6c216c22428cd600f0edd17ef8fd9c4da031976fb8cc867096157afd8da9abe8596f2f759684c3e8d311707f4b1cedccdbf7ace3aaf1c7bc895acb28ed426a572726cd07dd461c11b2affacd8861bdc5aedc0280cbff536b27f5ffc2126b3e4f638536f5047f3086c9de8c28bbc8a0b4fe0610f249bd1802013101062c1e2eb742cc1307ba 0)
(.cut 373351168731
(.win [390158605423566,348720911946702,14559810496,0x7e68e9ca2d4f2e383660fe44790e72866,287541536041582,9833654885362998,25417483889566,0xf09c2a192b9e] 0x1efa6fa4af1072c640b90453babadb92cbb8d74fc63fdb333de1567ab8180c642188d33d285fa9f8894b8375ec188f724698336b3b1f81983ea39af031ae354493ea445e3acfdc5323ea8f1f23d697c8fccc646528618454dce4af97eb7da7ad2c7d35e480695da736deaed69979cb18fc0efe9760687b355d218034e429a111304c5c0a950f6266b060f0a5c81063503f6000ec00ea309ff8c80f063a 0)
(.win [0x248958e11513ce,0x552c0ea1513ce,4729120476173262,5298124085603230,0x8007a832492d36,0x3551380f8c8e2e50914fc91811adc7e,0x57d90859348e2e50914fc91811adc7e,4826688022665934,0x1f0f0ecb348e2e50914fc91811adc7e,0x6441391ca2d4f2e383660fe44790e72866,0xbd7fbc9085ace] 0x163b9602eb54de7dc314dc3c89aa0de0b6ad616be4897c291a4b07b428c692809719c0353c2372c83d3904d00de42674dac7a18fad4b37fa72f36706194711e88e38315d85cb1e9a37704679ed722dd9ea88c2e73779b5ef4764cc36c486c26ac94ffeb22c6cf00233e049b8e42fccea383111d7c6668fe591522ab54c71d9495fb35aa4d6ce9162262276647c7e7323c9e225560161da689f3a6a7f0015efc1096ed0267a83c4fe1b1a9bc7310862a24dad058d70484a082890138a808e01ab6bd756bf146af9a1a56a215b4021e9db14dfd3208691c16412090ec20a130846 0xdc1b9ef94a327be108c16cb27ad716ca51846710a5d5ee7be515a6183e81a203))))
(.cut 375229700827
(.win [7073693701319582,0xc2addb413cd,63771612097438,3665460784189,0x4a1734e2d6c3e,0x610034e3d2a7e,411889026018030,0xc4191f5f52a6e,939396909312622,0x119c7157ab152236695d33e82f2e0e72866,672475842423534,0x5364d87aa35a7c5dd7ea770f48d2bcd596] 0x88f9955b53ffc10541d14b8416890af189a521ac073d9b5d5e7e7ed46153b7f1744cc3c9cb8bf2cae44809faffac83dc7cece9124a278e20a05c45e81c36558c0bb47d6c841ebaa5b578fc30da2ae2e0b6b7f57bb105c2b48c22f0176cd150c5cea49b4bc16906ea6374fdf2a5a7d3cbac9391043ab5a544a42f286d58f1688c18608548c0839cc4718fdfa7aa7b2d83cc463914411b4206dfb9a4d81c10c6b9b0db7d982d3d30c365730d5906080ce40c14939b6fb20a1408b8 0)
(.win [4710675709236174,6705246376909,2850056629309,0x42b4e1b40872837,0xa0aecfbb52aee,0xdb3e94cc92b9e,0x23b9ed051c086f53e,0xe1d05f5f52a6e,5121619121220206] 0x132242c1e5111bdbc3424adadcc27dbb920d2c2e7e4caa7c02d134dd29ab7318b9057a6f674a59d82b6b0114d42695908e86c7a34c51ad468427b619f843f72a2fc1501c7072334c5ffe288119e3a8ac17052cd821f29f93fe69d5c0bb1fc5d9d61e0dce3ccd24648b9194169ac467a6f6112448a26d2bf7e6c763f6c6f1f1eb1fd013fc1f5fc2a5d9cae4723909533add2b807ff53dc2b3f7a15078b1950f529ac17e341d579225f7697bc3a3cdb08e517d0df62b4f4ea8744780879c0086c60c813083e 0x320ce38596618d89a54ea6814281))) (by decide +kernel)
theorem c236 : Covers s236 := fork s236 254941714267 (by decide +kernel) c237 c240
theorem c196 : Covers s196 := fork s196 255210141421 (by decide +kernel) c197 c236
theorem c158 : Covers s158 := fork s158 254971066219 (by decide +kernel) c159 c196
theorem c0 : Covers base := fork base 254971075293 (by decide +kernel) c1 c158
end H1Route
theorem OMA.solution :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  exact H1Route.finish H1Route.c0
