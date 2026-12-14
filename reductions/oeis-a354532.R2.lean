import OMAStatements.S_oeis_a354532

/-!
Von Känel and Matschke computed all primitive positive S-unit triples with S the
primes through 47. Their 839638 triples have c at most 3178648864589290499 < 2^62.
Consequently H1 below follows by taking the coprime summands 2^n and b, where b
is one of 21, 29, 45. See arXiv:1605.06079 and the authors' S-unit tables.
The finite implications after this height bound are checked in Lean in this file.
The elementary even-exponent argument is adapted from reduction PR 145076.
The odd multiples of three are settled unconditionally by residues modulo
9, 2048 and 257. All remaining candidate exponents are coprime to 7590.
-/

namespace OMA.R_oeis_a354532_R2

open OMA.S_oeis_a354532

/-- A special case of the published complete 47-smooth S-unit height bound. -/
def H1 : Prop :=
  ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → Smooth 47 (2^n+b) → n < 62

/-- The arithmetic core for exponents coprime to 2, 3, 5, 11, and 23. -/
def H2 : Prop :=
  ∀ k : ℕ, k.Coprime 7590 → k ≠ 1 → A354532 k → k.Prime

lemma pow81 (i : ℕ) : (3 ^ 4) ^ i % 80 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    norm_num

/-- If `3^j ≡ 1 (mod 16)` then `4 ∣ j`, hence `3^j ≡ 1 (mod 5)`. -/
lemma three_pow (j : ℕ) (h : 3 ^ j % 16 = 1) : 3 ^ j % 5 = 1 := by
  obtain ⟨i, r, hr, rfl⟩ : ∃ i r : ℕ, r < 4 ∧ j = 4 * i + r :=
    ⟨j / 4, j % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 4).symm⟩
  have h81 := pow81 i
  rw [pow_add, pow_mul] at h ⊢
  generalize (3 ^ 4) ^ i = A at *
  interval_cases r <;> simp only [pow_zero, pow_one, mul_one, Nat.reducePow] at h ⊢ <;> omega

/-- `2^n + 1 = 3^j` has no solution with `n ≥ 4`. -/
lemma no_pow3 (n j : ℕ) (hn : 4 ≤ n) (h : 2 ^ n + 1 = 3 ^ j) : False := by
  have e : 2 ^ n = 2 ^ 4 * 2 ^ (n - 4) := by
    rw [← pow_add]
    congr 1
    omega
  have h16 : 3 ^ j % 16 = 1 := by
    rw [← h, e]
    omega
  have h5 := three_pow j h16
  rw [← h] at h5
  have hd : 5 ∣ 2 ^ n := by omega
  have h52 : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_five hd
  omega

/-- An odd `3`-smooth number is a power of `3`. -/
lemma pow3_of_smooth (N : ℕ) (hodd : N % 2 = 1) (hs : ∀ q : ℕ, q.Prime → q ∣ N → q ≤ 3) :
    ∃ j : ℕ, N = 3 ^ j := by
  refine ⟨N.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro d hd hdvd
  have h3 := hs d hd hdvd
  have h2 := hd.two_le
  have hne : d ≠ 2 := by
    rintro rfl
    omega
  omega

private theorem reduce_exp {a d M : ℕ} (period : a^d ≡ 1 [MOD M]) (n : ℕ) :
    a^n ≡ a^(n%d) [MOD M] := by
  calc a^n = a^(n%d) * (a^d)^(n/d) := by
         rw [← pow_mul, ← pow_add,Nat.mod_add_div]
       _ ≡ a^(n%d) * 1^(n/d) [MOD M] := (period.pow _).mul_left _
       _ = _ := by simp

private theorem clash (n b : ℕ) (hn : 11 ≤ n) : 2^n+5 ≠ 3*7^b := by
  intro eq
  have two : 2048 ∣ 2^n := (Nat.pow_dvd_pow 2 hn : 2^11 ∣ 2^n)
  have h2048 : (3*7^b)%2048 = 5 := by
    rw [← eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd two]
  have period2048 := (reduce_exp (a:=7) (d:=256) (M:=2048) (by decide) b).mul_left 3
  have period257 := (reduce_exp (a:=7) (d:=256) (M:=257) (by decide) b).mul_left 3
  have pattern : ∀ i : Fin 256, (3*7^i.val)%2048 = 5 → (3*7^i.val)%257 = 256 := by
    decide +kernel
  have h257 : (3*7^b)%257 = 256 :=
    Eq.trans period257 (pattern ⟨b%256,Nat.mod_lt _ (by decide)⟩ (Eq.trans (Eq.symm period2048) h2048))
  have h2 := (reduce_exp (a:=2) (d:=16) (M:=257) (by decide) n).add_right 5
  have no : ∀ i : Fin 16, (2^i.val+5)%257 ≠ 256 := by decide
  apply no ⟨n%16,Nat.mod_lt _ (by decide)⟩
  exact Eq.trans (Eq.symm h2) (eq ▸ h257)

private theorem three_class : ∀ k : ℕ, Odd k → 3 ∣ k → Smooth 7 (2^(k+1)+5) → k=3 ∨ k=9 := by
  intro k hk h3 smooth
  obtain ⟨r, hr⟩ := hk
  obtain ⟨s, hs⟩ := h3
  have h6 : (k+1)%6=4 := by omega
  by_cases small : k ≤ 9
  · omega
  let n := k+1
  let N := 2^n+5
  have hn : 11 ≤ n := by dsimp [n]; omega
  have pow9 := reduce_exp (a:=2) (d:=6) (M:=9) (by decide) n
  have h9 : N%9=3 := by
    change (2^n+5)%9=3
    rw [Nat.add_mod, show 2^n%9=2^(n%6)%9 from pow9, show n%6=4 from h6]
    decide
  have three : 3 ∣ N := by omega
  have mpos : N/3 ≠ 0 := by omega
  have eqN : 3*(N/3) = N := Nat.mul_div_cancel' three
  have onePrime : ∀ {q : ℕ}, q.Prime → q ∣ N/3 → q = 7 := by
    intro q hq hqM
    have hqN := hqM.trans (show N/3 ∣ N from ⟨3, by omega⟩)
    have bound := smooth q hq hqN
    change q ∣ 2^n+5 at hqN
    have binary : 2 ∣ 2^n := dvd_pow_self 2 (by omega)
    have noTwo : q ≠ 2 := by rintro rfl; omega
    have noThree : q ≠ 3 := by rintro rfl; omega
    have noFive : q ≠ 5 := by
      rintro rfl
      have d := Nat.prime_five.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_refl 5)).mpr hqN)
      norm_num at d
    interval_cases q <;> first | rfl | contradiction
  have power := Nat.eq_prime_pow_of_unique_prime_dvd mpos onePrime
  exfalso
  apply clash n _ hn
  calc 2^n+5 = 3*(N/3) := eqN.symm
       _ = _ := by rw [power]

private theorem shifted {k d p b : ℕ} (hk : A354532 k) (hd : d ∣ k)
    (hp : p.Prime) (hp' : p ∣ 2^d-1) (hb : p=b+2) : Smooth p (2^(k+1)+b) := by
  have hm := hp'.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)
  have h := hk.2.2 p hp (Dvd.dvd.mul_left hm 2)
  have pos : 1 ≤ 2^k := Nat.one_le_two_pow
  have eq : 2 * (2^k-1) + p = 2^(k+1)+b := by rw [pow_succ]; omega
  simpa only [eq] using h

private theorem height {k p b : ℕ} (hs : H1) (h : Smooth p (2^(k+1)+b))
    (hb : b=21 ∨ b=29 ∨ b=45) (hp : p ≤ 47) : k < 61 :=
  by have bound := hs (k+1) b hb (fun q hq hqd => (h q hq hqd).trans hp); omega

private theorem exclude_factor {p N r : ℕ} (hs : Smooth p N) (hr : r ≠ 1)
    (hd : r ∣ N) (hc : ∀ i : Fin (p+1), i.val.Prime → ¬ i.val ∣ r) : False := by
  have hp := Nat.minFac_prime hr
  have hdiv := Nat.minFac_dvd r
  have bound := hs r.minFac hp (hdiv.trans hd)
  exact hc ⟨r.minFac,by omega⟩ hp hdiv

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354532.main := by
  intro hs hcore k hk h1 h9
  have hpos := hk.1
  by_cases d2 : 2 ∣ k
  · have h := shifted hk d2 (p:=3) (b:=1) (by decide) (by decide) (by decide)
    have he : 2 ∣ 2^(k+1) := dvd_pow_self 2 (by omega)
    obtain ⟨j,hj⟩ := pow3_of_smooth (2^(k+1)+1) (by omega) h
    by_cases h4 : 4 ≤ k+1
    · exact (no_pow3 _ _ h4 hj).elim
    · have eq : k=2 := by omega
      exact eq ▸ Nat.prime_two
  have oddk : Odd k := by exact ⟨k/2, by omega⟩
  by_cases d3 : 3 ∣ k
  · have h := shifted hk d3 (p:=7) (b:=5) (by decide) (by decide) (by decide)
    rcases three_class k oddk d3 h with h | h
    · exact h ▸ Nat.prime_three
    · exact (h9 h).elim
  by_cases d5 : 5 ∣ k
  · have h := shifted hk d5 (p:=31) (b:=29) (by decide) (by decide) (by decide)
    have bound := height hs h (by decide) (by decide)
    have cases : k=5 ∨ k=15 ∨ k=25 ∨ k=35 ∨ k=45 ∨ k=55 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · exact (exclude_factor (r:=47) h (by decide) (by decide) (by decide +kernel)).elim
    · exact (exclude_factor (r:=163) h (by decide) (by decide) (by decide +kernel)).elim
    · exact (exclude_factor (r:=147783821) h (by decide) (by decide) (by decide +kernel)).elim
    · exact (exclude_factor (r:=149) h (by decide) (by decide) (by decide +kernel)).elim
    · exact (exclude_factor (r:=3499) h (by decide) (by decide) (by decide +kernel)).elim
  by_cases d11 : 11 ∣ k
  · have h := shifted hk d11 (p:=23) (b:=21) (by decide) (by decide) (by decide)
    have bound := height hs h (by decide) (by decide)
    have cases : k=11 ∨ k=33 ∨ k=55 := by omega
    rcases cases with rfl | rfl | rfl
    · exact (exclude_factor (r:=179) h (by decide) (by decide) (by decide +kernel)).elim
    · exact (exclude_factor (r:=4523) h (by decide) (by decide) (by decide +kernel)).elim
    · exact (exclude_factor (r:=7507) h (by decide) (by decide) (by decide +kernel)).elim
  by_cases d23 : 23 ∣ k
  · have h := shifted hk d23 (p:=47) (b:=45) (by decide) (by decide) (by decide)
    have bound := height hs h (by decide) (by decide)
    have cases : k=23 := by omega
    rcases cases with rfl
    exact (exclude_factor (r:=269) h (by decide) (by decide) (by decide +kernel)).elim

  refine hcore k ?_ h1 hk
  rw [show 7590=2*3*5*11*23 by decide]
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨⟨(Nat.prime_two.coprime_iff_not_dvd.mpr d2).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr d3).symm⟩,
    (Nat.prime_five.coprime_iff_not_dvd.mpr d5).symm⟩,
    ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr d11).symm⟩,
    ((by decide : Nat.Prime 23).coprime_iff_not_dvd.mpr d23).symm⟩

end OMA.R_oeis_a354532_R2
