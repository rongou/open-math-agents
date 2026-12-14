import OMAStatements.S_oeis_a256387

namespace OMA.R_oeis_a256387_R1

open OMA.S_oeis_a256387

/-- One of the prescribed semiprime factors is three. -/
def H1 : Prop := ∀ r s u v : ℕ, r.Prime → s.Prime → r = (r * u).minFac →
  s = (s * v).minFac → Odd (r * u) → s * v = r * u + 2 → (r = 3 ∨ s = 3) →
  (∀ l : ℕ, l.Prime → ∃ a : ZMod l,
    (1 + r * s * a) * (s * a - u) * (r * a + v) ≠ 0) →
  ∃ k : ℕ, u < k ∧ (1 + r * s * k).Prime ∧ (s * k - u).Prime ∧ (r * k + v).Prime

/-- Both prescribed factors exceed three, and the gap parameter is a multiple of three. -/
def H2 : Prop := ∀ r s u v : ℕ, r.Prime → s.Prime → r = (r * u).minFac →
  s = (s * v).minFac → Odd (r * u) → s * v = r * u + 2 → (3 < r ∧ 3 < s ∧ 3 ∣ r * u + 1) →
  (∀ l : ℕ, l.Prime → ∃ a : ZMod l,
    (1 + r * s * a) * (s * a - u) * (r * a + v) ≠ 0) →
  ∃ k : ℕ, u < k ∧ (1 + r * s * k).Prime ∧ (s * k - u).Prime ∧ (r * k + v).Prime

lemma semiprime_mul {r s : ℕ} (hr : r.Prime) (hs : s.Prime) : IsSemiprime (r * s) := by
  unfold IsSemiprime
  simpa [Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hs] using
    (Nat.perm_primeFactorsList_mul hr.ne_zero hs.ne_zero).length_eq

/-- At large primes distinct from both fixed factors, choose the middle form
outside the three forbidden residues and invert its slope. -/
lemma large_local {l : ℕ} (prime : l.Prime) (large : 3 < l) (r s u v : ZMod l)
    (eq : s * v = r * u + 2) : ∃ a : ZMod l, (1 + r * s * a) * (s * a - u) * (r * a + v) ≠ 0 := by
  classical
  let : Fact l.Prime := ⟨prime⟩
  have two : (2 : ZMod l) ≠ 0 := by
    have h : (2 : ℕ) % l = 2 := Nat.mod_eq_of_lt (by omega)
    intro zero
    have := congrArg ZMod.val zero
    simpa [ZMod.val_ofNat,h] using this
  by_cases hr : r = 0
  · subst r
    simp only [zero_mul,zero_add] at eq
    have hs : s ≠ 0 := by intro h; simp [h] at eq; exact two eq.symm
    have hv : v ≠ 0 := by intro h; simp [h] at eq; exact two eq.symm
    by_cases hu : u = 0
    · exact ⟨1, by simp [hu,hs,hv]⟩
    · exact ⟨0, by simp [hu,hv]⟩
  by_cases hs : s = 0
  · subst s
    simp only [zero_mul] at eq
    have hu : u ≠ 0 := by intro h; simp [h] at eq; exact two eq.symm
    by_cases hv : v = 0
    · exact ⟨1, by simp [hv,hr,hu]⟩
    · exact ⟨0, by simp [hu,hv]⟩
  let n := r * u + 1
  let bad : Finset (ZMod l) := {0,n,-n}
  have card : bad.card ≤ 3 := Finset.card_le_three
  obtain ⟨b,hb⟩ : ∃ b : ZMod l, b ∉ bad := by
    by_contra! h
    have all : bad = Finset.univ := Finset.eq_univ_of_forall h
    simp [all,ZMod.card] at card
    omega
  have good : b ≠ 0 ∧ b ≠ n ∧ b≠-n := by simpa [bad] using hb
  let a := (b - 1)/(r * s)
  have val : 1 + r * s * a = b := by dsimp [a]; field_simp; ring
  refine ⟨a,mul_ne_zero (mul_ne_zero (val ▸ good.1) ?_) ?_⟩
  · intro h
    apply good.2.1
    dsimp [n]
    linear_combination r * h - val
  · intro h
    apply good.2.2
    dsimp [n]
    linear_combination s * h - val - eq

lemma admissible {r s u v : ℕ} (hr : r.Prime) (hs : s.Prime)
    (r3 : 3 ≤ r) (s3 : 3 ≤ s) (mr : r = (r * u).minFac) (ms : s = (s * v).minFac)
    (odd : Odd (r * u)) (sum : s * v = r * u + 2) (l : ℕ) (hl : l.Prime) :
    ∃ a : ZMod l, (1 + r * s * a) * (s * a - u) * (r * a + v) ≠ 0 := by
  have eq : (s : ZMod l) * v = r * u + 2 := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod l)) sum
  by_cases small : l ≤ 3
  · have two := hl.two_le
    interval_cases l
    · have ru : ((r * u : ℕ) : ZMod 2) = 1 := by
        apply (ZMod.natCast_eq_natCast_iff (r * u) 1 2).mpr
        exact Nat.odd_iff.mp odd
      push_cast at ru
      have hu : (u : ZMod 2) ≠ 0 := by intro h; simp [h] at ru
      have hv : (v : ZMod 2) ≠ 0 := by
        intro h
        rw [h, mul_zero, ru] at eq
        exact (by decide : (0 : ZMod 2) ≠ 1 + 2) eq
      exact ⟨0, by simp [hu,hv]⟩
    · have get3 {a b : ℕ} (lb : 3 ≤ a) (least : a = (a * b).minFac)
          (z : (b : ZMod 3) = 0) : (a : ZMod 3) = 0 := by
        have d := (ZMod.natCast_eq_zero_iff _ _).mp z
        have up := Nat.minFac_le_of_dvd (n:=a * b) (by decide : 2 ≤ 3) (dvd_mul_of_dvd_right d a)
        have self : a = 3 := by omega
        subst a
        decide
      have tab : ∀ R S U V : ZMod 3, S * V = R * U + 2 → (U = 0 → R = 0) → (V = 0 → S = 0) →
          ∃ a : ZMod 3, (1 + R * S * a) * (S * a - U) * (R * a + V) ≠ 0 := by decide
      exact tab _ _ _ _ eq (get3 r3 mr) (get3 s3 ms)
  · exact large_local hl (by omega) _ _ _ _ eq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256387.main := by
  intro three larger n hn none
  by_contra even
  have he := Nat.not_odd_iff.mp even
  by_cases n2 : n = 2
  · subst n
    apply none 23 (by decide)
    exact ⟨semiprime_mul (r := 3) (s := 7) (by decide) (by decide),
      semiprime_mul (r := 5) (s := 5) (by decide) (by decide)⟩
  let r := (n - 1).minFac
  let s := (n + 1).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hs : s.Prime := Nat.minFac_prime (by omega)
  obtain ⟨u,hu⟩ := Nat.minFac_dvd (n - 1)
  obtain ⟨v,hv⟩ := Nat.minFac_dvd (n + 1)
  change n - 1 = r * u at hu
  change n + 1 = s * v at hv
  have nval : n = r * u + 1 := by omega
  have sum : s * v = r * u + 2 := by omega
  have odd : Odd (r * u) := Nat.odd_iff.mpr (by omega)
  have mr : r = (r * u).minFac := hu ▸ rfl
  have ms : s = (s * v).minFac := hv ▸ rfl
  have r3 : 3 ≤ r := by
    have := hr.two_le
    by_contra! h
    rw [show r = 2 by omega] at nval
    omega
  have s3 : 3 ≤ s := by
    have := hs.two_le
    by_contra! h
    rw [show s = 2 by omega] at hv
    omega
  have localTest := admissible hr hs r3 s3 mr ms odd sum
  have witnesses : ∃ k : ℕ, u < k ∧ (1 + r * s * k).Prime ∧ (s * k - u).Prime ∧ (r * k + v).Prime := by
    by_cases hit : r = 3 ∨ s = 3
    · exact three r s u v hr hs mr ms odd sum hit localTest
    · have avoid {a b : ℕ} (least : a = b.minFac) (big : 3 < a) : ¬3 ∣ b := by
        intro h
        have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) h
        omega
      have left := avoid (show r = (n - 1).minFac from rfl) (by omega)
      have right := avoid (show s = (n + 1).minFac from rfl) (by omega)
      have multiple : 3 ∣ n := by
        have rem := Nat.mod_lt n (by decide : 0 < 3)
        have decomp := Nat.mod_add_div n 3
        interval_cases h : n % 3
        · exact ⟨n / 3, by omega⟩
        · exact False.elim (left ⟨n / 3, by omega⟩)
        · exact False.elim (right ⟨n / 3 + 1, by omega⟩)
      exact larger r s u v hr hs mr ms odd sum ⟨by omega, by omega, nval ▸ multiple⟩ localTest
  obtain ⟨k,hk,mid,low,high⟩ := witnesses
  have le : u ≤ s * k := by have := Nat.le_mul_of_pos_left k hs.pos; omega
  have loweq : 1 + r * s * k - n = r * (s * k - u) := by
    rw [Nat.mul_sub]
    have rel : r * s * k = r * (s * k) := by ring
    omega
  have higheq : 1 + r * s * k + n = s * (r * k + v) := by rw [nval,Nat.mul_add,sum]; ring
  apply none _ mid
  rw [loweq,higheq]
  exact ⟨semiprime_mul hr low,semiprime_mul hs high⟩

end OMA.R_oeis_a256387_R1
