import OMAStatements.S_arxiv_2404_18237

-- Problem: Torus Queen Independence
-- Upstream: formal-conjectures statements/arxiv-2404.18237.lean:0 (declaration OMA.S_arxiv_2404_18237.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)

/-!
The argument follows the necessity proof in Z. Halberstam, M. Lee and C. Schildkraut,
Modular n-queens in higher dimensions, arXiv:2611.14754 (Section 3). Write `S` for a set of
`n ^ (d - 1)` conflict-free queens and `p < 2 ^ d` for a prime dividing `n`.

* Every line `x + j v` with `v ∈ {-1, 0, 1}^d` nonzero meets `S` exactly once, so the Fourier
  coefficient of `S` at `ξ ≠ 0` vanishes whenever `ξ` is orthogonal to some such `v`.
* Pick `p + 1` distinct `0/1` vectors `y_i` and let `g` count the representations of a point as
  a sum of `n - p` of them. Its Fourier coefficient at `ξ` is the complete homogeneous sum of
  degree `n - p` of the values `λ_i = ψ(⟨ξ, y_i⟩)`, which vanishes when the `λ_i` are distinct
  `n`-th roots of unity.
* Summing the product of the two transforms over all `ξ` gives
  `n ^ d * N = n ^ (d - 1) * choose n p` for a natural number `N`, so `n ∣ choose n p`,
  which is impossible when `p ∣ n` (Lucas).
-/

namespace OMAQueens

open Finset OMA.S_arxiv_2404_18237

/-! ## Complete homogeneous sums -/

/-- `hh l m` is the complete homogeneous symmetric polynomial of degree `m` evaluated at the
entries of `l`. -/
def hh : List ℂ → ℕ → ℂ
  | [] => fun m => if m = 0 then 1 else 0
  | a :: l => fun m => Nat.rec (motive := fun _ => ℂ) 1 (fun k z7 => a * z7 + hh l (k + 1)) m

theorem q1 (m : ℕ) : hh [] m = if m = 0 then 1 else 0 := rfl

theorem q2 (a : ℂ) (l : List ℂ) : hh (a :: l) 0 = 1 := rfl

theorem q3 (a : ℂ) (l : List ℂ) (m : ℕ) :
    hh (a :: l) (m + 1) = a * hh (a :: l) m + hh l (m + 1) := rfl

theorem q4 (a : ℂ) : ∀ m : ℕ, hh [a] m = a ^ m
  | 0 => by rw [q2, pow_zero]
  | m + 1 => by rw [q3, q4 a m, q1, if_neg (by omega), pow_succ]; ring

theorem q5 (l : List ℂ) (a b : ℂ) : ∀ m : ℕ,
    (a - b) * hh (a :: b :: l) m = hh (a :: l) (m + 1) - hh (b :: l) (m + 1)
  | 0 => by
      rw [q2, q3, q3, q2, q2]; ring
  | m + 1 => by
      have ih := q5 l a b m
      rw [q3 a (b :: l) m, q3 a l (m + 1), q3 b l (m + 1)]
      linear_combination a * ih

theorem q6 (N : ℕ) : ∀ (Z : List ℂ) (a b : ℂ) (m : ℕ), (a :: b :: Z).Nodup →
    (∀ z ∈ a :: b :: Z, z ^ N = 1) → m + Z.length + 1 = N → hh (a :: b :: Z) m = 0
  | [], a, b, m, z1, hz, hm => by
      have hab : a ≠ b := by simpa using z1
      have h1 := q5 [] a b m
      rw [q4, q4] at h1
      have hN : m + 1 = N := by simpa using hm
      rw [hN, hz a (by simp), hz b (by simp), sub_self] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd (sub_eq_zero.mp h) hab
      · exact h
  | c :: Z, a, b, m, z1, hz, hm => by
      have hab : a ≠ b := by
        intro h; subst h; simp at z1
      have h1 := q5 (c :: Z) a b m
      have z8 : (m + 1) + Z.length + 1 = N := by simp at hm; omega
      have z18 : (a :: c :: Z).Nodup := z1.sublist (by simp)
      have z19 : (b :: c :: Z).Nodup := z1.of_cons
      have h2 := q6 N Z a c (m + 1) z18 (fun z z11 => hz z (by simp at z11 ⊢; tauto)) z8
      have h3 := q6 N Z b c (m + 1) z19 (fun z z11 => hz z (by simp at z11 ⊢; tauto)) z8
      rw [h2, h3, sub_self] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd (sub_eq_zero.mp h) hab
      · exact h

theorem q7 (N : ℕ) (L : List ℂ) (hL : 2 ≤ L.length) (z1 : L.Nodup)
    (hz : ∀ z ∈ L, z ^ N = 1) (m : ℕ) (hm : m + L.length = N + 1) : hh L m = 0 := by
  rcases L with _ | ⟨a, _ | ⟨b, Z⟩⟩
  · simp at hL
  · simp at hL
  · exact q6 N Z a b m z1 hz (by simp at hm; omega)

/-! ## Characters of `(ZMod n)^d` -/

variable {n d : ℕ}

/-- The standard bilinear pairing on `(ZMod n)^d`. -/
def q8 (ξ x : Fin d → ZMod n) : ZMod n := ∑ i, ξ i * x i

/-- The character `x ↦ exp(2πi ⟨ξ, x⟩ / n)`. -/
noncomputable def ee [NeZero n] (ξ x : Fin d → ZMod n) : ℂ := ZMod.stdAddChar (q8 ξ x)

theorem q9 [NeZero n] {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod n) :
    (ZMod.stdAddChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ) := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem q10 [NeZero n] (ξ x y : Fin d → ZMod n) : ee ξ (x + y) = ee ξ x * ee ξ y := by
  unfold ee q8
  rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_add]

theorem q11 [NeZero n] (x : Fin d → ZMod n) : ee 0 x = 1 := by
  simp [ee, q8]

theorem q12 [NeZero n] (ξ : Fin d → ZMod n) : ee ξ 0 = 1 := by
  simp [ee, q8]

theorem q13 [NeZero n] (ξ x : Fin d → ZMod n) : ee ξ x = ee x ξ := by
  simp only [ee, q8, mul_comm]

theorem q14 (ξ a b : Fin d → ZMod n) : q8 ξ (a - b) = q8 ξ a - q8 ξ b := by
  simp [q8, mul_sub, Finset.sum_sub_distrib]

theorem q15 [NeZero n] (x : Fin d → ZMod n) :
    ∑ ξ, ee ξ x = if x = 0 then (n : ℂ) ^ d else 0 := by
  have h1 : ∀ ξ : Fin d → ZMod n, ee ξ x = ∏ i, (ZMod.stdAddChar (ξ i * x i) : ℂ) :=
    fun ξ => q9 _ _
  simp_rw [h1]
  rw [show (∑ ξ : Fin d → ZMod n, ∏ i, (ZMod.stdAddChar (ξ i * x i) : ℂ)) =
      ∏ i, ∑ t : ZMod n, (ZMod.stdAddChar (t * x i) : ℂ) from
      (Fintype.prod_sum (fun i (t : ZMod n) => (ZMod.stdAddChar (t * x i) : ℂ))).symm]
  have h2 : ∀ i, ∑ t : ZMod n, (ZMod.stdAddChar (t * x i) : ℂ) =
      if x i = 0 then (n : ℂ) else 0 := by
    intro i
    rw [AddChar.sum_mulShift (x i) (ZMod.isPrimitive_stdAddChar n)]
    split_ifs <;> simp [ZMod.card]
  simp_rw [h2]
  split_ifs with hx
  · subst hx; simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem q16 [NeZero n] (ξ : Fin d → ZMod n) (hξ : ξ ≠ 0) : ∑ x, ee ξ x = 0 := by
  simp_rw [q13 ξ]
  rw [q15, if_neg hξ]

theorem q17 [NeZero n] (ξ v x : Fin d → ZMod n) (j : ZMod n) (h : q8 ξ v = 0) :
    ee ξ (x + j • v) = ee ξ x := by
  rw [q10]
  have : q8 ξ (j • v) = j * q8 ξ v := by
    simp only [q8, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [show ee ξ (j • v) = 1 by rw [ee, this, h, mul_zero, AddChar.map_zero_eq_one], mul_one]

/-! ## Lines meet a maximal configuration exactly once -/

theorem q18 [NeZero n] (S : Finset (Fin d → ZMod n)) (hS : ConflictFree n d S)
    (z0 : S.card = n ^ (d - 1)) (hd : 1 ≤ d) (v : Fin d → ZMod n)
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (k : Fin d) (hk : v k = 1 ∨ v k = -1)
    (x : Fin d → ZMod n) : (univ.filter (fun j : ZMod n => x + j • v ∈ S)).card = 1 := by
  have z29 : ∀ j₁ j₂ : ZMod n, j₁ • v = j₂ • v → j₁ = j₂ := by
    intro j₁ j₂ h
    have := congrFun h k
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rcases hk with hk | hk <;> rw [hk] at this <;> simpa using this
  have z30 : ∀ x : Fin d → ZMod n, (univ.filter (fun j : ZMod n => x + j • v ∈ S)).card ≤ 1 := by
    intro x
    rw [Finset.card_le_one]
    intro j₁ h₁ j₂ h₂
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    by_contra hne
    apply hS _ h₁ _ h₂
    · intro z25; exact hne (z29 _ _ (add_left_cancel z25))
    · exact ⟨j₂ - j₁, v, hv, by rw [sub_smul]; abel⟩
  have z9 : ∀ j : ZMod n,
      ∑ x : Fin d → ZMod n, (if x + j • v ∈ S then 1 else 0) = S.card := by
    intro j
    rw [Fintype.sum_equiv (Equiv.addRight (j • v)) (fun x => if x + j • v ∈ S then 1 else 0)
      (fun y => if y ∈ S then 1 else 0) (fun x => rfl)]
    simp
  have z22 : ∑ x : Fin d → ZMod n, (univ.filter (fun j : ZMod n => x + j • v ∈ S)).card =
      ∑ x : Fin d → ZMod n, 1 := by
    simp only [card_filter]
    rw [Finset.sum_comm]
    simp_rw [z9]
    rw [sum_const, sum_const, card_univ, card_univ, ZMod.card, z0, smul_eq_mul, smul_eq_mul,
      mul_one, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_succ']
    congr 1
    omega
  exact (Finset.sum_eq_sum_iff_of_le (fun x _ => z30 x)).mp z22 x (mem_univ x)

theorem q19 [NeZero n] (S : Finset (Fin d → ZMod n)) (hS : ConflictFree n d S)
    (z0 : S.card = n ^ (d - 1)) (hd : 1 ≤ d) (ξ : Fin d → ZMod n) (hξ : ξ ≠ 0)
    (v : Fin d → ZMod n) (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (k : Fin d)
    (hk : v k = 1 ∨ v k = -1) (horth : q8 ξ v = 0) : ∑ x ∈ S, ee ξ x = 0 := by
  have hF : ∑ x ∈ S, ee ξ x = ∑ x, if x ∈ S then ee ξ x else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  have h1 : ∀ j : ZMod n, ∑ x, (if x + j • v ∈ S then ee ξ x else 0) = ∑ x ∈ S, ee ξ x := by
    intro j
    rw [hF]
    exact Fintype.sum_equiv (Equiv.addRight (j • v)) _ _
      (fun x => by simp only [Equiv.coe_addRight, q17 ξ v x j horth])
  have h2 : ∑ j : ZMod n, ∑ x, (if x + j • v ∈ S then ee ξ x else 0) =
      ∑ x, ee ξ x * ((univ.filter (fun j : ZMod n => x + j • v ∈ S)).card : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [q18 S hS z0 hd v hv k hk, h1] at h2
  simp only [Nat.cast_one, mul_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h2
  rw [q16 ξ hξ] at h2
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact (mul_eq_zero.mp h2).resolve_left hn

/-! ## The auxiliary counting function -/

/-- `gg l m z` counts the ways of writing `z` as a sum of `m` entries of `l`, with repetition
and without order. -/
def gg : List (Fin d → ZMod n) → ℕ → (Fin d → ZMod n) → ℕ
  | [] => fun m z => if m = 0 ∧ z = 0 then 1 else 0
  | a :: l => fun m => Nat.rec (motive := fun _ => (Fin d → ZMod n) → ℕ)
      (fun z => if z = 0 then 1 else 0) (fun k z7 z => z7 (z - a) + gg l (k + 1) z) m

theorem q20 (m : ℕ) (z : Fin d → ZMod n) :
    gg [] m z = if m = 0 ∧ z = 0 then 1 else 0 := rfl

theorem q21 (a : Fin d → ZMod n) (l : List (Fin d → ZMod n)) (z : Fin d → ZMod n) :
    gg (a :: l) 0 z = if z = 0 then 1 else 0 := rfl

theorem q22 (a : Fin d → ZMod n) (l : List (Fin d → ZMod n)) (m : ℕ)
    (z : Fin d → ZMod n) : gg (a :: l) (m + 1) z = gg (a :: l) m (z - a) + gg l (m + 1) z := rfl

theorem q23 [NeZero n] (ξ : Fin d → ZMod n) (l : List (Fin d → ZMod n)) :
    ∀ m, ∑ z, (gg l m z : ℂ) * ee ξ z = hh (l.map (ee ξ)) m := by
  induction l with
  | nil =>
      intro m
      cases m with
      | zero => simp [q20, q1, q12]
      | succ m => simp [q20, q1]
  | cons a l z12 =>
      intro m
      induction m with
      | zero => simp [q21, q2, q12]
      | succ m z5 =>
          rw [List.map_cons] at z5 ⊢
          rw [q3, ← z5, ← z12 (m + 1)]
          simp only [q22, Nat.cast_add, add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.subRight a) _ _ (fun z => ?_)
          have : ee ξ z = ee ξ (z - a) * ee ξ a := by rw [← q10, sub_add_cancel]
          simp only [Equiv.subRight_apply]
          rw [this]
          ring

theorem q24 [NeZero n] (l : List (Fin d → ZMod n)) :
    ∀ m, ∑ z, gg l m z = (m + l.length - 1).choose m := by
  induction l with
  | nil =>
      intro m
      cases m with
      | zero => simp [q20]
      | succ m => simp [q20]
  | cons a l z12 =>
      intro m
      induction m with
      | zero => simp [q21]
      | succ m z5 =>
          simp only [q22, Finset.sum_add_distrib]
          rw [Fintype.sum_equiv (Equiv.subRight a) (fun z => gg (a :: l) m (z - a))
            (fun z => gg (a :: l) m z) (fun z => rfl), z5, z12 (m + 1)]
          simp only [List.length_cons]
          rw [show m + (l.length + 1) - 1 = m + l.length by omega,
            show m + 1 + l.length - 1 = m + l.length by omega,
            show m + 1 + (l.length + 1) - 1 = m + l.length + 1 by omega,
            Nat.choose_succ_succ]

/-! ## The arithmetic contradiction -/

theorem q25 {n p : ℕ} (hp : p.Prime) (z4 : p ∣ n) (hn : 0 < n) :
    ¬ n ∣ n.choose p := by
  rintro ⟨c, hc⟩
  obtain ⟨q, rfl⟩ := z4
  have z27 := hp.two_le
  have hq : 0 < q := Nat.pos_of_mul_pos_left hn
  have e3 : p * q - 1 = p - 1 + p * (q - 1) := by
    have : p * q = p * (q - 1) + p := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have z6 := Nat.add_one_mul_choose_eq (p * q - 1) (p - 1)
  rw [show p * q - 1 + 1 = p * q by omega, show p - 1 + 1 = p by omega, hc] at z6
  have z15 : (p * q - 1).choose (p - 1) = c * p := by
    apply Nat.eq_of_mul_eq_mul_left hn
    rw [z6]; ring
  have := Fact.mk hp
  have L := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * q - 1) (k := p - 1)
    (p := p)
  have m1 : (p - 1 + p * (q - 1)) % p = p - 1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have m2 : (p - 1 + p * (q - 1)) / p = q - 1 := by
    rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have m3 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  have m4 : (p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
  rw [z15, e3, m1, m2, m3, m4, Nat.choose_self, Nat.choose_zero_right, mul_one] at L
  unfold Nat.ModEq at L
  rw [Nat.mul_mod_left, Nat.mod_eq_of_lt (by omega : 1 < p)] at L
  exact absurd L (by norm_num)

/-! ## The theorem -/

theorem queens : ∀ n d : ℕ, 0 < n → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p < 2 ^ d) →
    ¬ ∃ S : Finset (Fin d → ZMod n), S.card = n ^ (d - 1) ∧ ConflictFree n d S := by
  rintro n d hn ⟨p, hp, z4, z28⟩ ⟨S, z0, hS⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  have z27 := hp.two_le
  have z20 : p ≤ n := Nat.le_of_dvd hn z4
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at z28; omega
    · exact h
  haveI : Fact (1 < n) := ⟨by omega⟩
  -- the `2 ^ d` vectors with entries `0` and `1`
  set B : Finset (Fin d → ZMod n) :=
    univ.image (fun f : Fin d → Bool => fun i => if f i then (1 : ZMod n) else 0) with hBdef
  have hB : B.card = 2 ^ d := by
    rw [hBdef, Finset.card_image_of_injective]
    · simp
    · intro f g z26
      funext i
      have := congrFun z26 i
      cases hf : f i <;> cases hg : g i <;> simp_all
  obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq (show p + 1 ≤ B.card by omega)
  set ys := T.toList with hys
  have z2 : ys.length = p + 1 := by simp [ys, hTcard]
  have z10 : ys.Nodup := T.nodup_toList
  have z3 : ∀ y ∈ ys, ∀ i, y i = 0 ∨ y i = 1 := by
    intro y hy i
    have z14 : y ∈ B := hTB (Finset.mem_toList.mp hy)
    rw [hBdef, Finset.mem_image] at z14
    obtain ⟨f, -, rfl⟩ := z14
    cases f i <;> simp
  set m := n - p with hm
  set g := gg ys m with hg
  have z6 : ∀ ξ : Fin d → ZMod n, ξ ≠ 0 →
      (∑ x ∈ S, ee ξ x) * (∑ z, (g z : ℂ) * ee ξ z) = 0 := by
    intro ξ hξ
    by_cases h : ∃ a ∈ ys, ∃ b ∈ ys, a ≠ b ∧ q8 ξ a = q8 ξ b
    · obtain ⟨a, ha, b, hb, hab, hdot⟩ := h
      apply mul_eq_zero_of_left
      obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := Function.ne_iff.mp hab
      refine q19 S hS z0 hd ξ hξ (a - b) ?_ k ?_ ?_
      · intro i
        rcases z3 a ha i with h1 | h1 <;> rcases z3 b hb i with h2 | h2 <;>
          simp [h1, h2]
      · rcases z3 a ha k with h1 | h1 <;> rcases z3 b hb k with h2 | h2 <;>
          simp_all
      · rw [q14, hdot, sub_self]
    · apply mul_eq_zero_of_right
      rw [hg, q23]
      push Not at h
      have z1 : (ys.map (ee ξ)).Nodup := by
        refine z10.map_on (fun a ha b hb hab => ?_)
        by_contra hne
        exact h a ha b hb hne (ZMod.injective_stdAddChar hab)
      have z13 : ∀ z ∈ ys.map (ee ξ), z ^ n = 1 := by
        intro z hz
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
        simp only [ee]
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
          AddChar.map_zero_eq_one]
      exact q7 n _ (by simp [z2]; omega) z1 z13 m (by simp [z2]; omega)
  have z23 : ∑ ξ : Fin d → ZMod n, (∑ x ∈ S, ee ξ x) * (∑ z, (g z : ℂ) * ee ξ z) =
      (n : ℂ) ^ d * ∑ x ∈ S, (g (-x) : ℂ) := by
    calc _ = ∑ ξ : Fin d → ZMod n, ∑ x ∈ S, ∑ z, (g z : ℂ) * ee ξ (x + z) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [q10]; ring
      _ = ∑ x ∈ S, ∑ z, (g z : ℂ) * ∑ ξ : Fin d → ZMod n, ee ξ (x + z) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ x ∈ S, (g (-x) : ℂ) * (n : ℂ) ^ d := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp_rw [q15]
            rw [Finset.sum_eq_single (-x)]
            · simp
            · intro z _ hz
              rw [if_neg, mul_zero]
              intro h
              apply hz
              linear_combination h
            · simp
      _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
  have z24 : ∑ ξ : Fin d → ZMod n, (∑ x ∈ S, ee ξ x) * (∑ z, (g z : ℂ) * ee ξ z) =
      (S.card : ℂ) * (n.choose p : ℂ) := by
    rw [Finset.sum_eq_single 0 (fun ξ _ hξ => z6 ξ hξ) (by simp)]
    simp only [q11, mul_one, sum_const, nsmul_eq_mul]
    congr 1
    have := q24 ys m
    rw [z2, show m + (p + 1) - 1 = n by omega, hm, Nat.choose_symm z20] at this
    rw [hg]
    exact_mod_cast this
  have z17 : n ^ d * ∑ x ∈ S, g (-x) = n ^ (d - 1) * n.choose p := by
    have h := z23.symm.trans z24
    rw [z0] at h
    exact_mod_cast h
  have z16 : n * ∑ x ∈ S, g (-x) = n.choose p := by
    have z21 : 0 < n ^ (d - 1) := pow_pos hn _
    apply Nat.eq_of_mul_eq_mul_left z21
    rw [← z17, ← mul_assoc, ← pow_succ]
    congr 2
    omega
  exact q25 hp z4 hn ⟨_, z16.symm⟩

end OMAQueens

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_18237.main := OMAQueens.queens
