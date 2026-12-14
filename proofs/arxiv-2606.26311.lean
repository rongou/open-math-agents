import OMAStatements.S_arxiv_2606_26311
import Mathlib

-- Proof of the Section 5 construction of arXiv:2606.26311 (Solymosi). Pell solutions
-- a(a + 1) = 3b(b + 1) give N with line points x = N/d - d at integral distance N/d + d from
-- q = (0, 2 sqrt N). Using only odd x (odd divisors d = 3^i, and the gap-2 pair -1, 1 and the
-- gap-4 pair 2b - 1, 2b + 3) makes every line distance even, so 1 and 3 never occur.
-- Divisibility of a by 3^n follows from periodicity of the Pell map modulo 3^n.


open OMA.S_arxiv_2606_26311

/-- The Pell-type sequence (a, b) with a(a+1) = 3b(b+1): R = 2a+1, U = 2b+1 run through
R + U√3 = (1 + √3)(2 + √3)^j. -/
def q1 : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | j + 1 => (2 * (q1 j).1 + 3 * (q1 j).2 + 2, (q1 j).1 + 2 * (q1 j).2 + 1)

theorem q2 (j : ℕ) : (q1 j).1 * ((q1 j).1 + 1) = 3 * ((q1 j).2 * ((q1 j).2 + 1)) := by
  induction j with
  | zero => simp [q1]
  | succ j ih => simp only [q1]; nlinarith [ih]

theorem q3 (j : ℕ) : 2 ≤ (q1 (j + 1)).1 := by
  simp only [q1]; omega

/-- The affine map (a, b) ↦ (2a + 3b + 2, a + 2b + 1) as a permutation of (ZMod M)². -/
def q4 (M : ℕ) : Equiv.Perm (ZMod M × ZMod M) where
  toFun p := (2 * p.1 + 3 * p.2 + 2, p.1 + 2 * p.2 + 1)
  invFun p := (2 * p.1 - 3 * p.2 - 1, 2 * p.2 - p.1)
  left_inv p := by ext <;> simp <;> ring
  right_inv p := by ext <;> simp <;> ring

theorem q5 (M j : ℕ) :
    (((q1 j).1 : ZMod M), ((q1 j).2 : ZMod M)) = (q4 M ^ j) (0, 0) := by
  induction j with
  | zero => simp [q1]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    simp [q1, q4]

theorem q6 (K : ℕ) : ∃ j, 2 ≤ (q1 j).1 ∧ 3 ^ K ∣ (q1 j).1 := by
  have : NeZero (3 ^ K) := ⟨by positivity⟩
  set n := orderOf (q4 (3 ^ K))
  have hn : 0 < n := orderOf_pos _
  have h := q5 (3 ^ K) n
  rw [pow_orderOf_eq_one] at h
  have h1 : ((q1 n).1 : ZMod (3 ^ K)) = 0 := by
    have := congrArg Prod.fst h; simpa using this
  refine ⟨n, ?_, (ZMod.natCast_eq_zero_iff _ _).1 h1⟩
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hm]; exact q3 m

theorem q7 (x y : ℤ) : eDist ((x : ℝ), 0) ((y : ℝ), 0) = |(x : ℝ) - y| := by
  unfold eDist; simp [Real.sqrt_sq_eq_abs]

theorem q8 (N : ℕ) : (2 * Real.sqrt N) ^ 2 = 4 * (N : ℝ) := by
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring

theorem q9 (N : ℕ) (x s : ℤ) (hs : 0 ≤ s) (h : x ^ 2 + 4 * (N : ℤ) = s ^ 2) :
    eDist (0, 2 * Real.sqrt N) ((x : ℝ), 0) = s ∧ eDist ((x : ℝ), 0) (0, 2 * Real.sqrt N) = s := by
  have hr : (x : ℝ) ^ 2 + 4 * (N : ℝ) = (s : ℝ) ^ 2 := by exact_mod_cast h
  have z17 : (0 : ℝ) ≤ s := by exact_mod_cast hs
  unfold eDist
  constructor
  · simp only [zero_sub, sub_zero, neg_sq]
    rw [q8, hr, Real.sqrt_sq z17]
  · simp only [sub_zero, zero_sub, neg_sq]
    rw [q8, hr, Real.sqrt_sq z17]

theorem q10 (x y : ℤ) (hx : Odd x) (hy : Odd y) (z7 : x ≠ y) :
    |x - y| = 2 ∨ 4 ≤ |x - y| := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rcases abs_cases (2 * u + 1 - (2 * v + 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem q11 (N : ℕ) (hN : 6 ≤ N) (L : Finset ℤ) (y : ℤ)
    (hodd : ∀ x ∈ L, Odd x) (hsq : ∀ x ∈ L, ∃ s : ℤ, 0 ≤ s ∧ x ^ 2 + 4 * (N : ℤ) = s ^ 2)
    (hm1 : (-1 : ℤ) ∈ L) (h1 : (1 : ℤ) ∈ L) (hy : y ∈ L) (hy4 : y + 4 ∈ L) :
    ∃ P : Finset (ℝ × ℝ), L.card + 1 ≤ P.card ∧ IsIntegralPointSet P ∧
      ¬ Collinear ℝ (P : Set (ℝ × ℝ)) ∧
      (∃ q ∈ P, ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * q.1 + b * q.2 ≠ c ∧
        ∀ p ∈ P, p ≠ q → a * p.1 + b * p.2 = c) ∧
      (∃ p ∈ P, ∃ p' ∈ P, eDist p p' = 2) ∧ (∃ p ∈ P, ∃ p' ∈ P, eDist p p' = 4) ∧
      ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → eDist p p' = 2 ∨ 4 ≤ eDist p p' := by
  set q : ℝ × ℝ := (0, 2 * Real.sqrt N) with hq
  set f : ℤ → ℝ × ℝ := fun x => ((x : ℝ), 0) with hf
  have z29 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))
  have z16 : q.2 ≠ 0 := by simp [hq]; omega
  have z9 : Function.Injective f := by
    intro x y h; simpa [hf] using congrArg Prod.fst h
  have z11 : q ∉ L.image f := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro x _ h; exact z16 (by rw [← h])
  set P := insert q (L.image f) with hP
  have z0 : ∀ p, p ∈ P ↔ p = q ∨ ∃ x ∈ L, f x = p := by
    intro p; simp [hP]
  -- distance from q to line points
  have z5 : ∀ x ∈ L, ∃ s : ℤ, 5 ≤ s ∧ eDist q (f x) = s ∧ eDist (f x) q = s := by
    intro x hx
    obtain ⟨s, hs, h⟩ := hsq x hx
    refine ⟨s, ?_, (q9 N x s hs h).1, (q9 N x s hs h).2⟩
    have : (24 : ℤ) ≤ s ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith
  have z3 : ∀ x y : ℤ, eDist (f x) (f y) = ((|x - y| : ℤ) : ℝ) := by
    intro x y; rw [hf, q7]; push_cast; rfl
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP, Finset.card_insert_of_notMem z11, Finset.card_image_of_injective _ z9]
  · intro p hp p' z8
    rcases (z0 p).1 hp with rfl | ⟨x, hx, rfl⟩ <;>
      rcases (z0 p').1 z8 with rfl | ⟨x', z6, rfl⟩
    · exact ⟨0, by simp [eDist]⟩
    · obtain ⟨s, _, h, _⟩ := z5 x' z6; exact ⟨s, h⟩
    · obtain ⟨s, _, _, h⟩ := z5 x hx; exact ⟨s, h⟩
    · exact ⟨|x - x'|, z3 x x'⟩
  · intro z18
    have z20 : ({f (-1), f 1, q} : Set (ℝ × ℝ)) ⊆ (P : Set (ℝ × ℝ)) := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rw [Finset.mem_coe, z0]
      rcases hp with rfl | rfl | rfl
      · exact Or.inr ⟨-1, hm1, rfl⟩
      · exact Or.inr ⟨1, h1, rfl⟩
      · exact Or.inl rfl
    have h3 := z18.subset z20
    rw [collinear_iff_of_mem (p₀ := f (-1)) (by simp)] at h3
    obtain ⟨v, hv⟩ := h3
    obtain ⟨r1, hr1⟩ := hv (f 1) (by simp)
    obtain ⟨r2, hr2⟩ := hv q (by simp)
    have e1 := congrArg Prod.fst hr1
    have e2 := congrArg Prod.snd hr1
    have e3 := congrArg Prod.snd hr2
    simp [hf, hq, vadd_eq_add] at e1 e2 e3
    have z12 : r1 ≠ 0 := by rintro rfl; norm_num at e1
    have z30 : v.2 = 0 := by
      rcases e2 with h | h <;> first | exact h | exact absurd h z12
    rw [z30, mul_zero] at e3
    exact z29.ne' (by linarith)
  · refine ⟨q, Finset.mem_insert_self _ _, 0, 1, 0, Or.inr one_ne_zero, ?_, ?_⟩
    · simpa using z16
    · intro p hp z28
      rcases (z0 p).1 hp with h | ⟨x, _, rfl⟩
      · exact absurd h z28
      · simp [hf]
  · refine ⟨f (-1), (z0 _).2 (Or.inr ⟨_, hm1, rfl⟩), f 1, (z0 _).2 (Or.inr ⟨_, h1, rfl⟩), ?_⟩
    rw [z3]; norm_num
  · refine ⟨f y, (z0 _).2 (Or.inr ⟨_, hy, rfl⟩), f (y + 4), (z0 _).2 (Or.inr ⟨_, hy4, rfl⟩), ?_⟩
    rw [z3]; norm_num
  · intro p hp p' z8 z7
    rcases (z0 p).1 hp with rfl | ⟨x, hx, rfl⟩ <;>
      rcases (z0 p').1 z8 with rfl | ⟨x', z6, rfl⟩
    · exact absurd rfl z7
    · obtain ⟨s, hs, h, _⟩ := z5 x' z6
      right; rw [h]; exact_mod_cast (by omega : (4 : ℤ) ≤ s)
    · obtain ⟨s, hs, _, h⟩ := z5 x hx
      right; rw [h]; exact_mod_cast (by omega : (4 : ℤ) ≤ s)
    · have z31 : x ≠ x' := fun h => z7 (by rw [h])
      rw [z3]
      rcases q10 x x' (hodd x hx) (hodd x' z6) z31 with h | h
      · left; rw [h]; norm_num
      · right; exact_mod_cast h

theorem q12 (N d e : ℕ) (hN : Even N) (hd : Odd d) (hde : d * e = N) :
    Odd ((e : ℤ) - d) ∧ ∃ s : ℤ, 0 ≤ s ∧ ((e : ℤ) - d) ^ 2 + 4 * (N : ℤ) = s ^ 2 := by
  have he : Even e := by
    rcases Nat.even_or_odd e with h | h
    · exact h
    · exact absurd (hde ▸ hN) (Nat.not_even_iff_odd.2 (hd.mul h))
  refine ⟨?_, (e : ℤ) + d, by positivity, ?_⟩
  · have z26 : Even (e : ℤ) := by exact_mod_cast he
    have z25 : Odd (d : ℤ) := by exact_mod_cast hd
    exact z26.sub_odd z25
  · rw [← hde]; push_cast; ring

theorem q13 (N i j : ℕ) (hN : 0 < N) (hi : 3 ^ i ∣ N) (hj : 3 ^ j ∣ N) (hij : i < j) :
    ((N / 3 ^ j : ℕ) : ℤ) - 3 ^ j < ((N / 3 ^ i : ℕ) : ℤ) - 3 ^ i := by
  have h3 : (3 : ℕ) ^ i < 3 ^ j := Nat.pow_lt_pow_right (by norm_num) hij
  have ei := Nat.div_mul_cancel hi
  have ej := Nat.div_mul_cancel hj
  have z19 : 0 < N / 3 ^ i := Nat.div_pos (Nat.le_of_dvd hN hi) (by positivity)
  have z27 : N / 3 ^ j < N / 3 ^ i := by
    by_contra hc
    push Not at hc
    have : N / 3 ^ i * 3 ^ i < N / 3 ^ j * 3 ^ j :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h3 z19) (Nat.mul_le_mul_right _ hc)
    omega
  have z21 : ((3 : ℕ) ^ i : ℤ) < ((3 : ℕ) ^ j : ℤ) := by exact_mod_cast h3
  have z33 : ((N / 3 ^ j : ℕ) : ℤ) < ((N / 3 ^ i : ℕ) : ℤ) := by exact_mod_cast z27
  push_cast at z21
  linarith

theorem q14 : ∀ n : ℕ, ∃ P : Finset (ℝ × ℝ), n ≤ P.card ∧ IsIntegralPointSet P ∧
    ¬ Collinear ℝ (P : Set (ℝ × ℝ)) ∧
    (∃ q ∈ P, ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * q.1 + b * q.2 ≠ c ∧
      ∀ p ∈ P, p ≠ q → a * p.1 + b * p.2 = c) ∧
    (∃ p ∈ P, ∃ p' ∈ P, eDist p p' = 2) ∧ (∃ p ∈ P, ∃ p' ∈ P, eDist p p' = 4) ∧
    ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → eDist p p' = 2 ∨ 4 ≤ eDist p p' := by
  intro n
  obtain ⟨j, ha, hd⟩ := q6 n
  have z24 := q2 j
  set a := (q1 j).1
  set b := (q1 j).2
  set N := a * (a + 1) with hNdef
  have z22 : 6 ≤ N := by nlinarith
  have z2 : 0 < N := by omega
  have z23 : Even N := Nat.even_mul_succ_self a
  have z13 : (N : ℤ) = a * (a + 1) := by push_cast [hNdef]; ring
  have z14 : (N : ℤ) = 3 * (b * (b + 1)) := by rw [z24]; push_cast; ring
  have z1 : ∀ i ∈ Finset.range (n + 1), 3 ^ i ∣ N := fun i hi =>
    dvd_mul_of_dvd_left ((pow_dvd_pow 3 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).trans hd) _
  set g : ℕ → ℤ := fun i => ((N / 3 ^ i : ℕ) : ℤ) - 3 ^ i with hg
  set L : Finset ℤ := (Finset.range (n + 1)).image g ∪ {-1, 1, 2 * (b : ℤ) - 1, 2 * (b : ℤ) - 1 + 4}
    with hL
  have z10 : Set.InjOn g (Finset.range (n + 1)) := by
    intro i hi k hk z15
    rcases lt_trichotomy i k with h | h | h
    · exact absurd z15 (q13 N i k z2 (z1 i hi) (z1 k hk) h).ne'
    · exact h
    · exact absurd z15 (q13 N k i z2 (z1 k hk) (z1 i hi) h).ne
  have z32 : n + 1 ≤ L.card := by
    calc n + 1 = ((Finset.range (n + 1)).image g).card := by
          rw [Finset.card_image_of_injOn z10, Finset.card_range]
      _ ≤ L.card := Finset.card_le_card Finset.subset_union_left
  have z4 : ∀ x ∈ L, Odd x ∧ ∃ s : ℤ, 0 ≤ s ∧ x ^ 2 + 4 * (N : ℤ) = s ^ 2 := by
    intro x hx
    rw [hL, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩ | hx
    · have h := q12 N (3 ^ i) (N / 3 ^ i) z23 (Odd.pow (by decide)) (Nat.mul_div_cancel' (z1 i hi))
      simpa [hg] using h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨by decide, 2 * a + 1, by positivity, by rw [z13]; ring⟩
      · exact ⟨by decide, 2 * a + 1, by positivity, by rw [z13]; ring⟩
      · exact ⟨⟨(b : ℤ) - 1, by ring⟩, 4 * b + 1, by positivity, by rw [z14]; ring⟩
      · exact ⟨⟨(b : ℤ) + 1, by ring⟩, 4 * b + 3, by positivity, by rw [z14]; ring⟩
  obtain ⟨P, hPc, rest⟩ := q11 N z22 L (2 * (b : ℤ) - 1) (fun x hx => (z4 x hx).1)
    (fun x hx => (z4 x hx).2) (by simp [hL]) (by simp [hL]) (by simp [hL]) (by simp [hL])
  exact ⟨P, by omega, rest⟩


theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26311.main := q14
