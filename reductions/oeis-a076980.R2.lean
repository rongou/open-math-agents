-- Credit: @MBimrose
import OMAStatements.S_oeis_a076980

-- Builds on reductions/oeis-a076980.R1.lean (lefttosolve main).
/-!
# A076980 (Leyland numbers), R2: the sharpened common-core / shifted-edge root reduction

`R1` splits the A076980 conjectures into four hypotheses `H1`-`H4`.  `R2` replaces the two
prime-order hypotheses by the arithmetic statements that the searches actually certify:

* `H3` - the **common prime core** (`GapCore` in `drafts/oeis-a076980@t2/h34_gapcore.lean`):
  any two distinct Leyland values other than the exceptional pair `(54, 57)` have a prime
  strictly between them.  This is the indexed form of Sun's conjecture (ii), and it is
  equivalent to `R1.H3` (`h3_of_core` one way, `t2`'s `h3core_of_h3` the other).
* `H4` - the **shifted edge condition** (`EdgeNoInside`): nothing lies strictly inside
  `[p + 2, q - 1]` between consecutive primes `p < q` when `q + 1` is Leyland.  This is
  `R1.H4` with the sub-case `u = q` removed, and that sub-case is implied by `H3`
  (`gapcore_no_adjacent`).

`H4` is not derivable from `H3` alone: the obstruction class (star) consists of consecutive
primes `p < q` with `q + 1` Leyland and a Leyland value in `[p + 2, q - 1]`, which `H3`
permits.  So `H3`/`H4` is the sharp decomposition of the arithmetic half of `R1`.

`H1` and `H2` are `R1`'s `H1` and `H2` restated verbatim: a root reduction file may only
import the problem's statement module, and a hypothesis `Hk` may not mention another
hypothesis, so the arithmetic half of `R1` is carried here as its own proof steps.
-/

namespace OMA.R_oeis_a076980_R2

open OMA.S_oeis_a076980

/- `R1.H1`: small bases, coprime exponents, the `10 ^ k + k ^ 10` term already in range. -/
def H1 : Prop :=
  ∀ k x y : ℕ, 100 ≤ k → (x = 3 ∨ x = 7 ∨ x = 9) → x ≤ y →
    Nat.Coprime y k → 10 ^ k ≤ x ^ y + y ^ x → 10 ^ k + k ^ 10 ≤ x ^ y + y ^ x

def H2 : Prop :=
  ∀ k x y : ℕ, 11 ≤ k → 10 ≤ x → x ≤ y →
    max (x ^ y) (y ^ x) < 10 ^ k → 10 ^ k ≤ x ^ y + y ^ x →
    10 ^ k + k ^ 10 ≤ x ^ y + y ^ x


/-- `H3`: the common prime core, verbatim from `t2`'s `GapCore`. -/
def H3 : Prop :=
  ∀ u v : ℕ, IsLeyland u → IsLeyland v → u < v → ¬ (u = 54 ∧ v = 57) →
    ∃ z : ℕ, u < z ∧ z < v ∧ Nat.Prime z

/-- `H4`: the shifted edge, verbatim from `t2`'s `EdgeNoInside`. -/
def H4 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → (∀ z, p < z → z < q → ¬ Nat.Prime z) →
    ∀ v : ℕ, IsLeyland v → v = q + 1 →
      ¬ ∃ u : ℕ, IsLeyland u ∧ p + 2 ≤ u ∧ u < q

/-! ### The `R1` proof steps, carried verbatim -/

lemma tenth_power_le_ten_pow {n : ℕ} (hn : 10 ≤ n) : n^10 ≤ 10^n := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h := Nat.pow_le_pow_left (show 10*(n+1) ≤ 11*n by omega) 10
    rw [mul_pow, mul_pow] at h
    norm_num at h
    rw [pow_succ 10 n]
    omega

lemma leyland_digit_candidate {d : ℕ} (hd : 11 < d) :
    IsLeyland (10 ^ (d - 1) + (d - 1) ^ 10) ∧
      10 ^ (d - 1) ≤ 10 ^ (d - 1) + (d - 1) ^ 10 ∧
      10 ^ (d - 1) + (d - 1) ^ 10 < 10 ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [Nat.succ_sub_one]
  have hk : 11 ≤ k := by omega
  refine ⟨Or.inr ⟨10, k, by decide, by omega, rfl⟩, Nat.le_add_right _ _, ?_⟩
  rw [pow_succ 10 k]
  have := tenth_power_le_ten_pow (n := k) (by omega)
  have hpos : 0 < 10 ^ k := pow_pos (by decide) _
  omega

lemma leyland_min_le_candidate {d : ℕ} (hd : 11 < d) :
    sInf {m : ℕ | IsLeyland m ∧ 10 ^ (d - 1) ≤ m ∧ m < 10 ^ d} ≤
      10 ^ (d - 1) + (d - 1) ^ 10 :=
  Nat.sInf_le (leyland_digit_candidate hd)

lemma leyland_large_base_lower_ten {k x y : ℕ} (hx : 10 ≤ x) (hxy : x ≤ y)
    (hp : 10^k ≤ max (x^y) (y^x)) : 10^k + k^10 ≤ x^y + y^x := by
  have hy := hx.trans hxy
  have upper {a b : ℕ} (ha : 10 ≤ a) : (a^b)^10 ≤ 10^(a*b) := calc
    _ = (a^10)^b := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (10^a)^b := Nat.pow_le_pow_left (tenth_power_le_ten_pow ha) _
    _ = _ := (pow_mul ..).symm
  have lower {a b : ℕ} (ha : 10 ≤ a) (hb : 10 ≤ b) : (a*b)^10 ≤ 10^10*a^b := by
    have hb' : b^10 ≤ 10^10 * a^(b-10) := calc
      _ ≤ 10^b := tenth_power_le_ten_pow hb
      _ = 10^10 * 10^(b-10) := by rw [← pow_add, Nat.add_sub_of_le hb]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
    calc
      _ = a^10*b^10 := mul_pow _ _ _
      _ ≤ a^10*(10^10*a^(b-10)) := Nat.mul_le_mul_left _ hb'
      _ = 10^10*(a^10*a^(b-10)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hb]
  have hm : 10^(k*10) ≤ 10^(x*y) := by
    rw [pow_mul]
    rcases le_max_iff.mp hp with h | h
    · exact (Nat.pow_le_pow_left h 10).trans (upper hx)
    · exact (Nat.pow_le_pow_left h 10).trans (by simpa [Nat.mul_comm] using upper (b:=x) hy)
  have hk := Nat.pow_le_pow_left ((Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp hm) 10
  rw [mul_pow, Nat.mul_comm (k^10)] at hk
  have h0 : 0 < 10^10 := by decide
  have h1 := Nat.le_of_mul_le_mul_left (hk.trans (lower hx hy)) h0
  have h2 := Nat.le_of_mul_le_mul_left (hk.trans (by simpa [Nat.mul_comm] using lower hy hx)) h0
  omega

lemma leyland_binary_growth {k : ℕ} (hk : 64 ≤ k) : k ^ 10 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hp := Nat.pow_le_pow_left (show 15 * (n+1) ≤ 16 * n by omega) 10
    rw [mul_pow, mul_pow] at hp
    norm_num at hp
    rw [pow_succ 2 n]
    omega

lemma leyland_small_base_dominant {k x y : ℕ} (hk : 64 ≤ k)
    (hx : 2 ≤ x) (h10 : x ≤ 10) (h : 10 ^ k ≤ max (x ^ y) (y ^ x)) :
    k ≤ y ∧ 10 ^ k ≤ x ^ y := by
  have hy : 64 ≤ y := by
    by_contra! hy
    have A : x ^ y < 10 ^ k :=
      (Nat.pow_le_pow_left h10 y).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have B : y ^ x ≤ 64 ^ 10 :=
      (Nat.pow_le_pow_left (by omega : y ≤ 64) x).trans
        (Nat.pow_le_pow_right (by decide : 0 < 64) h10)
    have C : 64 ^ 10 < 10 ^ k :=
      (by decide : (64:ℕ) ^ 10 < 10 ^ 64).trans_le (Nat.pow_le_pow_right (by decide) hk)
    omega
  have hxy : y ^ x ≤ x ^ y :=
    (Nat.pow_le_pow_right (by omega : 0 < y) h10).trans
      ((leyland_binary_growth hy).trans (Nat.pow_le_pow_left hx _))
  rw [max_eq_left hxy] at h
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < (10:ℕ))).mp
    (h.trans (Nat.pow_le_pow_left h10 y)), h⟩

lemma leyland_common_power_gap {k x y g : ℕ} (hk : 64 ≤ k)
    (hky : k ≤ y) (hg : 2 ≤ g) (hgx : g ∣ x) (hg10 : g ∣ 10)
    (hs : 10 ^ k < x ^ y) : 10 ^ k + k ^ 10 ≤ x ^ y + y ^ x := by
  have hsub : g ^ k ∣ x ^ y - 10 ^ k :=
    Nat.dvd_sub (pow_dvd_pow_of_dvd_of_le hgx hky) (pow_dvd_pow_of_dvd hg10 k)
  have hsize := Nat.le_of_dvd (by omega : 0 < x ^ y - 10 ^ k) hsub
  have hh : k ^ 10 ≤ g ^ k := (leyland_binary_growth hk).trans (Nat.pow_le_pow_left hg k)
  omega

lemma leyland_small_shared_lower {k x y : ℕ} (hk : 64 ≤ k)
    (hx : x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 8)
    (h : 10 ^ k ≤ max (x ^ y) (y ^ x)) : 10 ^ k + k ^ 10 ≤ x ^ y + y ^ x := by
  obtain ⟨hky, hp⟩ := leyland_small_base_dominant hk (by omega : 2 ≤ x) (by omega : x ≤ 10) h
  have gap (g r : ℕ) (hg : 2 ≤ g) (hgx : g ∣ x) (hg10 : g ∣ 10)
      (hr : r.Prime) (hrx : ¬ r ∣ x) (hr10 : r ∣ 10) :
      10 ^ k + k ^ 10 ≤ x ^ y + y ^ x := by
    apply leyland_common_power_gap hk hky hg hgx hg10
    apply lt_of_le_of_ne hp
    intro heq
    have hdiv : r ∣ 10 ^ k := dvd_pow hr10 (by omega)
    rw [heq] at hdiv
    exact hrx (hr.dvd_of_dvd_pow hdiv)
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact gap 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact gap 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact gap 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact gap 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact gap 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma leyland_scaled_binary_growth {k : ℕ} (hk : 100 ≤ k) : (4*k) ^ 10 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hp := Nat.pow_le_pow_left (show 15 * (4 * (n+1)) ≤ 16 * (4*n) by omega) 10
    rw [mul_pow (15:ℕ), mul_pow (16:ℕ)] at hp
    norm_num only [Nat.reducePow] at hp
    rw [pow_succ 2 n]
    omega

lemma leyland_shared_large_lower {k x y : ℕ} (hk : 100 ≤ k)
    (hx : x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 8)
    (hs : 10 ^ k ≤ x ^ y + y ^ x) : 10 ^ k + k ^ 10 ≤ x ^ y + y ^ x := by
  apply leyland_small_shared_lower (by omega) hx
  by_contra! h
  have hlead : x^y < 10^k := lt_of_le_of_lt (le_max_left _ _) h
  have hx2 : 2 ≤ x := by omega
  have hx10 : x ≤ 10 := by omega
  have hy64 : 64 ≤ y := by
    by_contra! hy
    have ha : x ^ y ≤ 10 ^ 64 :=
      (Nat.pow_le_pow_left hx10 y).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hb : y ^ x ≤ 64 ^ 10 :=
      (Nat.pow_le_pow_left (by omega : y ≤ 64) x).trans (Nat.pow_le_pow_right (by decide) hx10)
    have hm : 10 ^ 64 + 64 ^ 10 < 10 ^ k :=
      (by decide : 10 ^ 64 + (64:ℕ) ^ 10 < 10^100).trans_le (Nat.pow_le_pow_right (by decide) hk)
    omega
  have hxy : y ^ x ≤ x ^ y :=
    (Nat.pow_le_pow_right (by omega : 0 < y) hx10).trans
      ((leyland_binary_growth hy64).trans (Nat.pow_le_pow_left hx2 _))
  have hky : k ≤ y := by
    by_contra! hh
    have hn : 10^(y+1) ≤ 10^k := Nat.pow_le_pow_right (by decide) hh
    rw [pow_succ] at hn
    have hbase := Nat.pow_le_pow_left hx10 y
    have hp : 0 < 10 ^ y := by positivity
    omega
  have h4 : y < 4*k := by
    have hl : (2:ℕ)^y < 2^(4*k) := calc
      2^y ≤ x^y := Nat.pow_le_pow_left hx2 y
      _ < 10^k := hlead
      _ ≤ 16^k := Nat.pow_le_pow_left (by decide) k
      _ = 2^(4*k) := (pow_mul 2 4 k).symm
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hl
  have hsmall : y^x < 2^k := calc
    y^x ≤ y^10 := Nat.pow_le_pow_right (by omega) hx10
    _ ≤ (4*k)^10 := Nat.pow_le_pow_left h4.le 10
    _ < 2^k := leyland_scaled_binary_growth hk
  obtain ⟨g, hg, hgx, hg10⟩ : ∃ g : ℕ, 2 ≤ g ∧ g ∣ x ∧ g ∣ 10 := by
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ⟨2, by decide, by decide, by decide⟩ | exact ⟨5, by decide, by decide, by decide⟩
  have hdv : g^k ∣ 10^k-x^y :=
    Nat.dvd_sub (pow_dvd_pow_of_dvd hg10 k) (pow_dvd_pow_of_dvd_of_le hgx hky)
  have hsize := Nat.le_of_dvd (by omega : 0 < 10^k-x^y) hdv
  have hcompare := Nat.pow_le_pow_left hg k
  omega

lemma leyland_small_full_sum_finite {x k y : ℕ}
    (hx : x ∈ ([2,3,4,5,6,7,8,9] : List ℕ)) (hk : 11 ≤ k) (hk' : k < 100)
    (h : 10^k ≤ x^y+y^x) : 10^k + k^10 ≤ x^y+y^x := by
  have cert : ∀ i : Fin 89, ∀ a ∈ ([2,3,4,5,6,7,8,9] : List ℕ),
      let n := i.val+11
      let m := Nat.log a (10^n-1)
      a^m+m^a < 10^n ∧
        10^n+n^10 ≤ a^(m+1)+(m+1)^a := by decide +kernel
  let m := Nat.log x (10^k-1)
  have hxi : 0 < x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  have hf := cert ⟨k-11, by omega⟩ x hx
  dsimp only at hf
  rw [show k-11+11 = k by omega] at hf
  change x^m+m^x < 10^k ∧ 10^k+k^10 ≤ x^(m+1)+(m+1)^x at hf
  have hmy : m+1 ≤ y := by
    by_contra hsmall
    have hym : y ≤ m := by omega
    have hsum := Nat.add_le_add (Nat.pow_le_pow_right hxi hym) (Nat.pow_le_pow_left hym x)
    exact (not_lt_of_ge (h.trans hsum)) hf.1
  exact hf.2.trans <| Nat.add_le_add (Nat.pow_le_pow_right hxi hmy)
    (Nat.pow_le_pow_left hmy x)

lemma leyland_common_exponent_gap {x y k : ℕ} (hk : 0 < k) (hc : ¬ y.Coprime k)
    (hne : 10^k ≠ x^y) : x^y + 2^k ≤ 10^k ∨ 10^k + 2^k ≤ x^y := by
  have hpos := Nat.gcd_pos_of_pos_right y hk
  change ¬ y.gcd k = 1 at hc
  obtain ⟨s, hs⟩ := Nat.gcd_dvd_left y k
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_right y k
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hj1 : 1 ≤ j := by omega
  rw [hj] at hs ht
  let A := 10^t
  let B := x^s
  have hA : 10^k = A^(j+1) := by rw [ht, Nat.mul_comm, pow_mul]
  have hB : x^y = B^(j+1) := by rw [hs, Nat.mul_comm, pow_mul]
  have hbase : 2^(j+1) ≤ 10^j := calc
    2^(j+1) ≤ 2^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4^j := by rw [pow_mul]; norm_num
    _ ≤ 10^j := Nat.pow_le_pow_left (by decide) j
  have hgap : 2^k ≤ A^j := calc
    2^k = (2^(j+1))^t := by rw [ht, pow_mul]
    _ ≤ (10^j)^t := Nat.pow_le_pow_left hbase t
    _ = A^j := by dsimp [A]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hA, hB] at hne ⊢
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hlt : A < B := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) hab
    right
    calc
      A^(j+1) + 2^k ≤ A^j * (A+1) := by rw [pow_succ, Nat.mul_add, mul_one]; omega
      _ ≤ B^j * B := Nat.mul_le_mul (Nat.pow_le_pow_left hlt.le _) hlt
      _ = B^(j+1) := (pow_succ _ _).symm
  · have hlt : B < A := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) hba
    left
    calc
      B^(j+1) + 2^k ≤ A^j * B + A^j :=
        Nat.add_le_add (by simpa only [pow_succ] using Nat.mul_le_mul_right B (Nat.pow_le_pow_left hlt.le j)) hgap
      _ = A^j * (B+1) := (Nat.mul_succ _ _).symm
      _ ≤ A^(j+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hlt


lemma leyland_small_odd_exponent_lower {x y k : ℕ} (hk : 100 ≤ k)
    (hx : x = 3 ∨ x = 7 ∨ x = 9) (hc : ¬y.Coprime k)
    (hs : 10^k ≤ x^y + y^x) : 10^k + k^10 ≤ x^y + y^x := by
  have hx2 : 2 ≤ x := by omega
  have hx10 : x ≤ 10 := by omega
  have hy : 0 < y := by
    by_contra! hz
    have hy0 : y = 0 := by omega
    rw [hy0, pow_zero, zero_pow (by omega : x ≠ 0)] at hs
    have ht : 10 ≤ 10^k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ k by omega)
    omega
  have hne : 10^k ≠ x^y := by
    intro he
    have hdiv : 2 ∣ 10^k := dvd_pow (by decide) (by omega)
    rw [he] at hdiv
    have hxdiv := Nat.prime_two.dvd_of_dvd_pow hdiv
    omega
  rcases leyland_common_exponent_gap (by omega : 0 < k) hc hne with hlo | hhi
  · have hlead : x^y < 10^k := by
      have hp : 0 < 2^k := by positivity
      omega
    have hy4 : y < 4*k := by
      have hl : (2:ℕ)^y < 2^(4*k) := calc
        2^y ≤ x^y := Nat.pow_le_pow_left hx2 y
        _ < 10^k := hlead
        _ ≤ 16^k := Nat.pow_le_pow_left (by decide) k
        _ = 2^(4*k) := (pow_mul 2 4 k).symm
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hl
    have hsmall : y^x < 2^k :=
      ((Nat.pow_le_pow_right hy hx10).trans (Nat.pow_le_pow_left hy4.le 10)).trans_lt
        (leyland_scaled_binary_growth hk)
    omega
  · have hp := leyland_binary_growth (by omega : 64 ≤ k)
    omega


theorem leyland_small {m : ℕ} (hm : m ≤ 57) :
    IsLeyland m ↔ m = 3 ∨ m = 8 ∨ m = 17 ∨ m = 32 ∨ m = 54 ∨ m = 57 := by
  constructor
  · rintro (h | ⟨x,y,hx,hy,he⟩)
    · exact Or.inl h
    have bound (u v : ℕ) (h : 1 < v) (huv : v ^ u ≤ 57) : u ≤ 5 := by
      by_contra! hu
      have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ u by omega)
      have h2 := Nat.pow_le_pow_left (show 2 ≤ v by omega) u
      norm_num at h1
      omega
    have bx := bound x y hy (by omega)
    have by' := bound y x hx (by omega)
    interval_cases x <;> interval_cases y <;> norm_num at he <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨2, 2, by decide, by decide, rfl⟩
    · exact Or.inr ⟨2, 3, by decide, by decide, rfl⟩
    · exact Or.inr ⟨2, 4, by decide, by decide, rfl⟩
    · exact Or.inr ⟨3, 3, by decide, by decide, rfl⟩
    · exact Or.inr ⟨2, 5, by decide, by decide, rfl⟩

theorem leyland_fifth_sixth : a 5 = 54 ∧ a 6 = 57 := by
  classical
  have filter_eq (d : ℕ) (hd : d ≤ 57) : (Finset.range d).filter IsLeyland =
      (Finset.range d).filter (fun m ↦ m=3 ∨ m=8 ∨ m=17 ∨ m=32 ∨ m=54 ∨ m=57) := by
    apply Finset.filter_congr
    intro m hm
    exact leyland_small ((Finset.mem_range.mp hm).le.trans hd)
  have h54 : Nat.count IsLeyland 54 = 4 := by
    rw [Nat.count_eq_card_filter_range, filter_eq 54 (by decide)]
    decide
  have h57 : Nat.count IsLeyland 57 = 5 := by
    rw [Nat.count_eq_card_filter_range, filter_eq 57 (by decide)]
    decide
  constructor
  · change Nat.nth IsLeyland 4 = 54
    rw [← h54]
    exact Nat.nth_count ((leyland_small (by decide : 54 ≤ 57)).mpr (by decide))
  · change Nat.nth IsLeyland 5 = 57
    rw [← h57]
    exact Nat.nth_count ((leyland_small (by decide : 57 ≤ 57)).mpr (by decide))

lemma prime_gap_at (u : ℕ) (hu : 2 ≤ u) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ u ∧ u < q ∧
      ∀ z : ℕ, p < z → z < q → ¬ z.Prime := by
  have hex : ∃ q : ℕ, u < q ∧ q.Prime := Nat.exists_infinite_primes (u + 1)
  refine ⟨Nat.findGreatest Nat.Prime u, Nat.find hex,
    Nat.findGreatest_spec hu Nat.prime_two, (Nat.find_spec hex).2,
    Nat.findGreatest_le _, (Nat.find_spec hex).1, ?_⟩
  intro z hpz hzq hz
  by_cases hzu : z ≤ u
  · exact (Nat.findGreatest_is_greatest hpz hzu) hz
  · exact (Nat.find_min hex hzq) ⟨by omega, hz⟩

lemma leyland_infinite : (Set.ofPred IsLeyland).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  refine ⟨2 ^ (b+2) + (b+2) ^ 2, Or.inr ⟨2, b+2, by decide, by omega, rfl⟩, ?_⟩
  have h := Nat.lt_two_pow_self (n := b+2)
  omega

lemma consecutive_info {n : ℕ} (hn : 0 < n) :
    IsLeyland (a n) ∧ IsLeyland (a (n+1)) ∧ a n < a (n+1) ∧ 3 ≤ a n := by
  have hu := Nat.nth_mem_of_infinite leyland_infinite (n-1)
  have hv := Nat.nth_mem_of_infinite leyland_infinite (n+1-1)
  refine ⟨hu, hv, Nat.nth_strictMono leyland_infinite (by omega), ?_⟩
  by_contra! hsmall
  have h := (leyland_small (m := a n) (by omega)).mp hu
  omega

/-! ### The `t2` core and shifted edge (`drafts/oeis-a076980@t2/h34_gapcore.lean`) -/

lemma leyland_two_le {m : ℕ} (hm : IsLeyland m) : 2 ≤ m := by
  rcases hm with rfl | ⟨x, y, hx, hy, rfl⟩
  · norm_num
  · have h1 : 2 ^ 2 ≤ x ^ y :=
      (Nat.pow_le_pow_left (show 2 ≤ x by omega) 2).trans
        (Nat.pow_le_pow_right (show 0 < x by omega) hy)
    have h2 : 0 < y ^ x := pow_pos (by omega) x
    omega

/-- The core forbids two *adjacent* Leyland values: no integer lies strictly between `m` and
`m + 1`. -/
theorem gapcore_no_adjacent (hcore : H3) {m : ℕ}
    (hm : IsLeyland m) (hm1 : IsLeyland (m + 1)) : False := by
  have hne : ¬ (m = 54 ∧ m + 1 = 57) := by
    rintro ⟨h, h'⟩
    omega
  obtain ⟨z, h1, h2, -⟩ := hcore m (m + 1) hm hm1 (by omega) hne
  omega

/-- **`R1.H3` from the core.** -/
theorem h3_of_core (hcore : H3) :
    ∀ p q : ℕ, p.Prime → q.Prime → p < q → (∀ z, p < z → z < q → ¬ Nat.Prime z) →
      ∀ u v : ℕ, IsLeyland u → IsLeyland v → p ≤ u → u < v → v ≤ q → u = 54 ∧ v = 57 := by
  intro p q _hp _hq _hpq hfree u v hu hv hpu huv hvq
  by_contra hne
  obtain ⟨z, huz, hzv, hzp⟩ := hcore u v hu hv huv hne
  exact (hfree z (by omega) (by omega)) hzp

/-- **`R1.H4` from the core plus the sharpened edge.**  If `v ≤ q` the core gives a prime
inside `(p, q)` (the pair `(54, 57)` is killed by `53`); if `v = q + 1` then either `u < q`,
which is exactly what `H4` forbids, or `u = q`, where `q` and `q + 1` would both be Leyland. -/
theorem h4_of_core (hcore : H3) (hedge : H4) :
    ∀ p q : ℕ, p.Prime → q.Prime → p < q → (∀ z, p < z → z < q → ¬ Nat.Prime z) →
      ∀ u v : ℕ, IsLeyland u → IsLeyland v → p + 2 ≤ u → u < v → v ≤ q + 1 → False := by
  intro p q hp hq hpq hfree u v hu hv hpu huv hvq
  by_cases hv' : v ≤ q
  · by_cases hex : u = 54 ∧ v = 57
    · exact (hfree 53 (by omega) (by omega)) (by norm_num)
    · obtain ⟨z, huz, hzv, hzp⟩ := hcore u v hu hv huv hex
      exact (hfree z (by omega) (by omega)) hzp
  · have hvq1 : v = q + 1 := by omega
    by_cases huq : u < q
    · exact hedge p q hp hq hpq hfree v hv hvq1 ⟨u, hu, hpu, huq⟩
    · have huq' : u = q := by omega
      subst huq'
      rw [hvq1] at hv
      exact gapcore_no_adjacent hcore hu hv


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a076980.main := by
  intro hsmall hcross h3 h4
  have hgap := h3_of_core h3
  have hshift := h4_of_core h3 h4
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    let k := d - 1
    have hk : 11 ≤ k := by dsimp [k]; omega
    refine le_antisymm (leyland_min_le_candidate hd) ?_
    refine le_csInf (s := {m : ℕ | IsLeyland m ∧ 10 ^ (d-1) ≤ m ∧ m < 10 ^ d})
      ⟨_, leyland_digit_candidate hd⟩ ?_
    rintro m ⟨hley, hlo, _⟩
    change 10 ^ k ≤ m at hlo
    change 10 ^ k + k ^ 10 ≤ m
    have hsorted (x y : ℕ) (hx : 1 < x) (hxy : x ≤ y) (hl : 10 ^ k ≤ x ^ y + y ^ x) :
        10 ^ k + k ^ 10 ≤ x ^ y + y ^ x := by
      by_cases hbig : 10 ≤ x
      · by_cases hp : 10 ^ k ≤ max (x ^ y) (y ^ x)
        · exact leyland_large_base_lower_ten hbig hxy hp
        · exact hcross k x y hk hbig hxy (by omega) hl
      by_cases hcut : k < 100
      · apply leyland_small_full_sum_finite (y := y) _ hk hcut hl
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      by_cases hshared : x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 8
      · exact leyland_shared_large_lower (by omega) hshared hl
      have hodd : x = 3 ∨ x = 7 ∨ x = 9 := by omega
      by_cases hcop : y.Coprime k
      · exact hsmall k x y (by omega) hodd hxy hcop hl
      · exact leyland_small_odd_exponent_lower (by omega) hodd hcop hl
    rcases hley with rfl | ⟨x, y, hx, hy, rfl⟩
    · have ht : 10 ^ 1 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at ht
      omega
    · rcases le_total x y with h | h
      · exact hsorted x y hx h hlo
      · simpa only [Nat.add_comm (y ^ x) (x ^ y)] using
          (hsorted y x hy h (by simpa only [Nat.add_comm (y ^ x) (x ^ y)] using hlo))
  · intro n hn
    obtain ⟨hu, hv, hlt, hmin⟩ := consecutive_info hn
    by_cases h3 : a n = 3
    · exact ⟨2, by decide, by omega, by omega⟩
    obtain ⟨p, q, hp, hq, hpu, huq, hfree⟩ := prime_gap_at (a n - 2) (by omega)
    refine ⟨q, hq, by omega, ?_⟩
    by_contra! hbad
    exact hshift p q hp hq (by omega) hfree _ _ hu hv (by omega) hlt (by omega)
  · intro n hn hn5
    obtain ⟨hu, hv, hlt, hmin⟩ := consecutive_info hn
    obtain ⟨p, q, hp, hq, hpu, huq, hfree⟩ := prime_gap_at (a n) (by omega)
    refine ⟨q, hq, huq, ?_⟩
    by_contra! hbad
    have he := (hgap p q hp hq (by omega) hfree _ _ hu hv hpu hlt hbad).1
    have heq : a n = a 5 := he.trans leyland_fifth_sixth.1.symm
    have hind := (Nat.nth_strictMono leyland_infinite).injective heq
    omega
end OMA.R_oeis_a076980_R2
