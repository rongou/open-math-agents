import OMAReductions.R_oeis_a299924_R1
import Mathlib

namespace A299924H2

private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def allUpTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k + 1 => f (k + 1) && allUpTo f k

private theorem allUpTo_spec {f : ℕ → Bool} {k i : ℕ}
    (h : allUpTo f k = true) (hi : i ≤ k) : f i = true := by
  induction k with
  | zero =>
      have he : i = 0 := by omega
      subst i
      exact h
  | succ k ih =>
      have hf : f (k + 1) = true := by
        cases he : f (k + 1) <;> simp [allUpTo, he] at h ⊢
      have hr : allUpTo f k = true := by
        simpa [allUpTo, hf] using h
      by_cases he : i = k + 1
      · simpa only [he] using hf
      · exact ih hr (by omega)

private theorem mulSelf_lt {a b : ℕ} (h : a < b) : a * a < b * b := by
  have hab : a + 1 ≤ b := by omega
  have hh := Nat.mul_le_mul hab hab
  nlinarith only [hh, Nat.zero_le a]

private theorem mulSelf_inj {a b : ℕ} (h : a * a = b * b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have hh := mulSelf_lt hab
    omega
  · exact hab
  · have hh := mulSelf_lt hab
    omega

-- Binary search on the inclusive interval [lo, hi], with explicit fuel.
private def squareHit (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => r == lo * lo
  | k + 1, lo, hi =>
      let m := (lo + hi) / 2
      if r ≤ m * m then squareHit r k lo m
      else squareHit r k (m + 1) hi

private theorem squareHit_complete {k lo hi w : ℕ}
    (hlo : lo ≤ w) (hhi : w ≤ hi) (hwidth : hi - lo < 2 ^ k) :
    squareHit (w * w) k lo hi = true := by
  induction k generalizing lo hi with
  | zero =>
      have he : lo = w := by
        norm_num at hwidth
        omega
      subst lo
      simp [squareHit]
  | succ k ih =>
      let m := (lo + hi) / 2
      rw [pow_succ] at hwidth
      change
        (if w * w ≤ m * m then squareHit (w * w) k lo m
         else squareHit (w * w) k (m + 1) hi) = true
      by_cases h : w * w ≤ m * m
      · rw [if_pos h]
        have hw : w ≤ m := by
          by_contra! h'
          have hh := mulSelf_lt h'
          omega
        refine ih hlo hw ?_
        dsimp [m]
        omega
      · rw [if_neg h]
        have hw : m + 1 ≤ w := by
          by_contra! h'
          have hw' : w ≤ m := by omega
          exact h (Nat.mul_le_mul hw' hw')
        refine ih hw hhi ?_
        dsimp [m]
        omega

private theorem weighted_bound {n x y z w : ℕ}
    (h : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2) :
    (x + 2 * y + 3 * z) ^ 2 ≤ 14 * (n * n) := by
  have hz : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 + (w : ℤ) ^ 2 =
      (n : ℤ) ^ 2 := by
    exact_mod_cast h
  have hb : ((x : ℤ) + 2 * (y : ℤ) + 3 * (z : ℤ)) ^ 2 ≤
      14 * ((n : ℤ) * (n : ℤ)) := by
    nlinarith only [hz, sq_nonneg (2 * (x : ℤ) - (y : ℤ)),
      sq_nonneg (3 * (x : ℤ) - (z : ℤ)),
      sq_nonneg (3 * (y : ℤ) - 2 * (z : ℤ)), sq_nonneg (w : ℤ)]
  exact_mod_cast hb

private def checkYZ (n : ℕ) (t : Quad) (p z y : ℕ) : Bool :=
  let x := p - (2 * y + 3 * z)
  let s := x * x + y * y + z * z
  if s ≤ n * n then
    let r := n * n - s
    if x = t.1 ∧ y = t.2.1 ∧ z = t.2.2.1 ∧ r = t.2.2.2 * t.2.2.2 then
      true
    else
      !(squareHit r 7 0 n)
  else
    true

private def checkPower (n : ℕ) (t : Quad) (p : ℕ) : Bool :=
  if p * p ≤ 14 * (n * n) then
    allUpTo
      (fun z => allUpTo (fun y => checkYZ n t p z y)
        (min n ((p - 3 * z) / 2)))
      (min n (p / 3))
  else
    true

private def check (n : ℕ) (t : Quad) : Bool :=
  allUpTo (fun j => checkPower n t (4 ^ j)) 4

private theorem exponent_bound {n x y z j : ℕ}
    (hn : n ≤ 68) (hx : x ≤ n) (hy : y ≤ n) (hz : z ≤ n)
    (hp : x + 2 * y + 3 * z = 4 ^ j) : j ≤ 4 := by
  by_contra! hj
  let k := j - 5
  have hk : j = 5 + k := by
    dsimp [k]
    omega
  have hpos : 0 < (4 : ℕ) ^ k := by positivity
  have hlarge : 1024 ≤ (4 : ℕ) ^ j := calc
    1024 = (4 : ℕ) ^ 5 * 1 := by decide
    _ ≤ (4 : ℕ) ^ 5 * 4 ^ k := Nat.mul_le_mul_left _ (by omega)
    _ = (4 : ℕ) ^ j := by rw [hk, pow_add]
  omega

private theorem check_sound {n : ℕ} {t : Quad} {x y z w j : ℕ}
    (hn : n ≤ 68) (hy : y ≤ n) (hz : z ≤ n) (hw : w ≤ n)
    (hj : j ≤ 4)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2)
    (hp : x + 2 * y + 3 * z = 4 ^ j)
    (hc : check n t = true) : (x, y, z, w) = t := by
  let p : ℕ := 4 ^ j
  change x + 2 * y + 3 * z = p at hp
  have hbound := weighted_bound hs
  rw [hp, pow_two] at hbound
  unfold check at hc
  have hpCheck : checkPower n t p = true :=
    allUpTo_spec (f := fun j => checkPower n t (4 ^ j)) hc hj
  simp only [checkPower, if_pos hbound] at hpCheck
  have hzRange : z ≤ min n (p / 3) := le_min hz (by omega)
  have hyRange : y ≤ min n ((p - 3 * z) / 2) := le_min hy (by omega)
  have hzCheck := allUpTo_spec hpCheck hzRange
  have hyCheck := allUpTo_spec hzCheck hyRange
  have hxVal : p - (2 * y + 3 * z) = x := by omega
  have hs' : x * x + y * y + z * z + w * w = n * n := by
    simpa only [pow_two] using hs
  have hle : x * x + y * y + z * z ≤ n * n := by omega
  have hrem : n * n - (x * x + y * y + z * z) = w * w := by omega
  have hwidth : n - 0 < 2 ^ (7 : ℕ) := by norm_num <;> omega
  have hhit : squareHit (w * w) 7 0 n = true :=
    squareHit_complete (Nat.zero_le w) hw hwidth
  by_cases ht :
      x = t.1 ∧ y = t.2.1 ∧ z = t.2.2.1 ∧ w * w = t.2.2.2 * t.2.2.2
  · rcases ht with ⟨hxt, hyt, hzt, hwt⟩
    exact Prod.ext hxt (Prod.ext hyt (Prod.ext hzt (mulSelf_inj hwt)))
  · simp [checkYZ, hxVal, hle, hrem, ht, hhit] at hyCheck

private theorem certify (n : ℕ) (t : Quad) (j₀ : ℕ)
    (hn : n ≤ 68)
    (ht : t.1 ≤ n ∧ t.2.1 ≤ n ∧ t.2.2.1 ≤ n ∧ t.2.2.2 ≤ n)
    (hs₀ : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = n ^ 2)
    (hp₀ : t.1 + 2 * t.2.1 + 3 * t.2.2.1 = 4 ^ j₀)
    (hc : check n t = true) : OMA.S_oeis_a299924.a n = 1 := by
  classical
  unfold OMA.S_oeis_a299924.a
  apply Finset.card_eq_one.mpr
  refine ⟨t, ?_⟩
  ext u
  rw [Finset.mem_singleton]
  constructor
  · rcases u with ⟨x, y, z, w⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    rintro ⟨⟨hx, hy, hz, hw⟩, hs, ⟨j, hp⟩⟩
    have hx' : x ≤ n := Nat.lt_succ_iff.mp hx
    have hy' : y ≤ n := Nat.lt_succ_iff.mp hy
    have hz' : z ≤ n := Nat.lt_succ_iff.mp hz
    have hw' : w ≤ n := Nat.lt_succ_iff.mp hw
    exact check_sound hn hy' hz' hw' (exponent_bound hn hx' hy' hz' hp) hs hp hc
  · intro hu
    subst u
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    rcases ht with ⟨hx, hy, hz, hw⟩
    exact ⟨⟨Nat.lt_succ_of_le hx, Nat.lt_succ_of_le hy,
      Nat.lt_succ_of_le hz, Nat.lt_succ_of_le hw⟩, hs₀, ⟨j₀, hp₀⟩⟩

end A299924H2

theorem OMA.solution : OMA.R_oeis_a299924_R1.H2 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact A299924H2.certify 1 (1, 0, 0, 0) 0
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact A299924H2.certify 2 (0, 2, 0, 0) 1
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact A299924H2.certify 3 (2, 1, 0, 2) 1
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact A299924H2.certify 4 (4, 0, 0, 0) 1
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact A299924H2.certify 7 (2, 4, 2, 5) 2
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact A299924H2.certify 11 (2, 1, 4, 10) 2
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact A299924H2.certify 13 (8, 1, 2, 10) 2
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact A299924H2.certify 14 (4, 6, 0, 12) 2
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact A299924H2.certify 17 (0, 8, 0, 15) 2
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact A299924H2.certify 44 (8, 4, 16, 40) 3
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact A299924H2.certify 49 (22, 3, 12, 42) 3
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact A299924H2.certify 61 (6, 20, 6, 57) 3
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact A299924H2.certify 68 (0, 32, 0, 60) 3
      (by decide) (by decide) (by decide) (by decide) (by decide)
