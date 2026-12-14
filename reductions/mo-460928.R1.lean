import OMAStatements.S_mo_460928

-- Reduction mo-460928.R1 of On fifth powers forming a Sidon set
-- Source: https://mathoverflow.net/questions/460928

-- Preserved upstream attribution:
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Erdős–Lander–Parkin–Selfridge Conjecture that positive fifth powers `{n ^ 5 | 1 ≤ n}` form a Sidon
set (`a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 → {a, b} = {c, d}`), step R1: strict monotonicity and symmetry-
breaking canonical ordering `1 ≤ a < c ≤ d < b`, primitive `4`-tuple reduction (`gcd(a, b, c, d) = 1`),
strict `5`-th-power convexity sum inequality `a + b < c + d`, universal modulo-`30` Euler–Fermat
congruence `(a + b) % 30 = (c + d) % 30` forcing `a + b + 30 ≤ c + d` and `a + 32 ≤ b` (`33 ≤ b`),
and parity decomposition on `a + b`.

What this file proves unconditionally:
1. Fifth-Power Monotonicity & Canonical Ordering `1 ≤ a < c ≤ d < b`:
   - `pow_five_strictMono` & `pow_five_injective`: `n ↦ n ^ 5` is strictly increasing on `ℕ`.
   - `ordered_counterexample_of_not_sidon`: any non-trivial solution to `a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5`
     with `1 ≤ a, b, c, d` normalizes by sorting `(min, max)` and strict monotonicity to
     `1 ≤ a' < c' ≤ d' < b'` with `a' ^ 5 + b' ^ 5 = c' ^ 5 + d' ^ 5`.
2. Primitive `4`-Tuple Reduction (`gcd = 1`):
   - `primitive_fifth_power_tuple`: dividing `(a, b, c, d)` by `g = gcd(gcd(a, b), gcd(c, d)) ≥ 1`
     cancels `g ^ 5` and enforces `Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d') = 1` while preserving
     `1 ≤ a' < c' ≤ d' < b'`.
3. Strict Convexity Sum Inequality (`a + b < c + d`):
   - `sum_lt_of_fifth_power_eq`: if `c + d ≤ a + b`, setting `t = c - a ≥ 1`, `u = a ≥ 1`, and
     `v = b - t > u` gives `d ≤ v` and factors `(u ^ 5 + (v + t) ^ 5) - ((u + t) ^ 5 + v ^ 5)` into
     a manifestly positive polynomial over `ℤ`, contradicting `a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5`.
4. Universal Mod-`30` Congruence & Algebraic Lower Bound `a + 32 ≤ b` (`33 ≤ b`):
   - `zmod30_pow_five`, `fin30_pow_five`, `mod30_pow_five`, and `mod30_gap_and_b_bound`: since
     `n ^ 5 ≡ n (mod 30)` for every `n : ℕ` (`2, 3, 5` are distinct primes with `(p - 1) ∣ 4`),
     any ordered solution satisfies `(a + b) % 30 = (c + d) % 30`, hence `30 ∣ (c + d - (a + b))`,
     `a + b + 30 ≤ c + d`, and `a + 32 ≤ b` (`33 ≤ b`, since `c + d ≤ 2 * b - 2`).
5. Parity Split on `a + b` (shared by `c + d`):
   - `H1`: `Even (a + b)` primitive ordered `4`-tuples with `a + 32 ≤ b` and `a + b + 30 ≤ c + d`.
   - `H2`: `Odd (a + b)` primitive ordered `4`-tuples with `a + 32 ≤ b` and `a + b + 30 ≤ c + d`.
-/

namespace OMA.R_mo_460928_R1

open Classical OMA.S_mo_460928

/-- `n ↦ n ^ 5` is strictly increasing on `ℕ`. -/
private lemma pow_five_strictMono : StrictMono (fun n : ℕ => n ^ 5) :=
  fun _ _ hxy => Nat.pow_lt_pow_left hxy (by decide : 5 ≠ 0)

/-- `n ↦ n ^ 5` is injective on `ℕ`. -/
private lemma pow_five_injective : Function.Injective (fun n : ℕ => n ^ 5) :=
  pow_five_strictMono.injective

/-- Symmetry-breaking normalization: any non-trivial positive fifth-power collision yields an
ordered `4`-tuple `1 ≤ a' < c' ≤ d' < b'` with `a' ^ 5 + b' ^ 5 = c' ^ 5 + d' ^ 5`. -/
private lemma ordered_counterexample_of_not_sidon {a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5)
    (hne : ¬ ((a ^ 5 = c ^ 5 ∧ b ^ 5 = d ^ 5) ∨ (a ^ 5 = d ^ 5 ∧ b ^ 5 = c ^ 5))) :
    ∃ a' b' c' d' : ℕ,
      1 ≤ a' ∧ a' < c' ∧ c' ≤ d' ∧ d' < b' ∧ a' ^ 5 + b' ^ 5 = c' ^ 5 + d' ^ 5 := by
  let u₁ : ℕ := min a b
  let u₂ : ℕ := max a b
  let v₁ : ℕ := min c d
  let v₂ : ℕ := max c d
  have hu₁_ge1 : 1 ≤ u₁ := le_min ha hb
  have hv₁_ge1 : 1 ≤ v₁ := le_min hc hd
  have hu_le : u₁ ≤ u₂ := min_le_max
  have hv_le : v₁ ≤ v₂ := min_le_max
  have hu_sum : u₁ ^ 5 + u₂ ^ 5 = a ^ 5 + b ^ 5 := by
    dsimp only [u₁, u₂]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
    · rw [min_eq_right hba, max_eq_left hba, add_comm]
  have hv_sum : v₁ ^ 5 + v₂ ^ 5 = c ^ 5 + d ^ 5 := by
    dsimp only [v₁, v₂]
    rcases le_total c d with hcd | hdc
    · rw [min_eq_left hcd, max_eq_right hcd]
    · rw [min_eq_right hdc, max_eq_left hdc, add_comm]
  have huv_eq : u₁ ^ 5 + u₂ ^ 5 = v₁ ^ 5 + v₂ ^ 5 := by
    rw [hu_sum, heq, hv_sum]
  have huv_not_same : ¬ (u₁ = v₁ ∧ u₂ = v₂) := by
    rintro ⟨h1, h2⟩
    apply hne
    dsimp only [u₁, u₂, v₁, v₂] at h1 h2
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · rw [min_eq_left hab, min_eq_left hcd] at h1
      rw [max_eq_right hab, max_eq_right hcd] at h2
      exact Or.inl ⟨congrArg (· ^ 5) h1, congrArg (· ^ 5) h2⟩
    · rw [min_eq_left hab, min_eq_right hdc] at h1
      rw [max_eq_right hab, max_eq_left hdc] at h2
      exact Or.inr ⟨congrArg (· ^ 5) h1, congrArg (· ^ 5) h2⟩
    · rw [min_eq_right hba, min_eq_left hcd] at h1
      rw [max_eq_left hba, max_eq_right hcd] at h2
      exact Or.inr ⟨congrArg (· ^ 5) h2, congrArg (· ^ 5) h1⟩
    · rw [min_eq_right hba, min_eq_right hdc] at h1
      rw [max_eq_left hba, max_eq_left hdc] at h2
      exact Or.inl ⟨congrArg (· ^ 5) h2, congrArg (· ^ 5) h1⟩
  rcases lt_trichotomy u₁ v₁ with hlt | heq1 | hgt
  · have hv₂_lt_u₂ : v₂ < u₂ := by
      by_contra hnot
      have hu₂_le_v₂ : u₂ ≤ v₂ := le_of_not_gt hnot
      have hlt5 : u₁ ^ 5 < v₁ ^ 5 := pow_five_strictMono hlt
      have hle5 : u₂ ^ 5 ≤ v₂ ^ 5 := Nat.pow_le_pow_left hu₂_le_v₂ 5
      linarith
    exact ⟨u₁, u₂, v₁, v₂, hu₁_ge1, hlt, hv_le, hv₂_lt_u₂, huv_eq⟩
  · exfalso
    apply huv_not_same
    refine ⟨heq1, pow_five_injective ?_⟩
    rw [heq1] at huv_eq
    exact add_left_cancel huv_eq
  · have hu₂_lt_v₂ : u₂ < v₂ := by
      by_contra hnot
      have hv₂_le_u₂ : v₂ ≤ u₂ := le_of_not_gt hnot
      have hlt5 : v₁ ^ 5 < u₁ ^ 5 := pow_five_strictMono hgt
      have hle5 : v₂ ^ 5 ≤ u₂ ^ 5 := Nat.pow_le_pow_left hv₂_le_u₂ 5
      linarith
    exact ⟨v₁, v₂, u₁, u₂, hv₁_ge1, hgt, hu_le, hu₂_lt_v₂, huv_eq.symm⟩

/-- Primitive `4`-tuple reduction: dividing by `g = gcd(gcd(a, b), gcd(c, d))` preserves ordering
and `a' ^ 5 + b' ^ 5 = c' ^ 5 + d' ^ 5` while enforcing `gcd = 1`. -/
private lemma primitive_fifth_power_tuple {a b c d : ℕ}
    (ha : 1 ≤ a) (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    ∃ a' b' c' d' : ℕ,
      1 ≤ a' ∧ a' < c' ∧ c' ≤ d' ∧ d' < b' ∧
      Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d') = 1 ∧
      a' ^ 5 + b' ^ 5 = c' ^ 5 + d' ^ 5 := by
  let g : ℕ := Nat.gcd (Nat.gcd a b) (Nat.gcd c d)
  have hg_dvd_ab : g ∣ Nat.gcd a b := Nat.gcd_dvd_left _ _
  have hg_dvd_cd : g ∣ Nat.gcd c d := Nat.gcd_dvd_right _ _
  have hda : g ∣ a := dvd_trans hg_dvd_ab (Nat.gcd_dvd_left a b)
  have hdb_dvd : g ∣ b := dvd_trans hg_dvd_ab (Nat.gcd_dvd_right a b)
  have hdc : g ∣ c := dvd_trans hg_dvd_cd (Nat.gcd_dvd_left c d)
  have hdd : g ∣ d := dvd_trans hg_dvd_cd (Nat.gcd_dvd_right c d)
  have hg_pos : 0 < g := by
    have hg_ne0 : g ≠ 0 := by
      intro hg0
      rw [hg0] at hda
      have ha0 : a = 0 := zero_dvd_iff.mp hda
      omega
    omega
  let a' : ℕ := a / g
  let b' : ℕ := b / g
  let c' : ℕ := c / g
  let d' : ℕ := d / g
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' hda).symm
  have hb_eq : b = g * b' := (Nat.mul_div_cancel' hdb_dvd).symm
  have hc_eq : c = g * c' := (Nat.mul_div_cancel' hdc).symm
  have hd_eq : d = g * d' := (Nat.mul_div_cancel' hdd).symm
  have ha'_ge1 : 1 ≤ a' := by
    by_contra h0
    have ha'0 : a' = 0 := Nat.eq_zero_of_not_pos h0
    rw [ha'0, mul_zero] at ha_eq
    omega
  have ha'_lt_c' : a' < c' := by nlinarith
  have hc'_le_d' : c' ≤ d' := by nlinarith
  have hd'_lt_b' : d' < b' := by nlinarith
  have heq' : a' ^ 5 + b' ^ 5 = c' ^ 5 + d' ^ 5 := by
    have hmul : g ^ 5 * (a' ^ 5 + b' ^ 5) = g ^ 5 * (c' ^ 5 + d' ^ 5) := by
      calc
        g ^ 5 * (a' ^ 5 + b' ^ 5) = (g * a') ^ 5 + (g * b') ^ 5 := by ring
        _ = a ^ 5 + b ^ 5 := by rw [← ha_eq, ← hb_eq]
        _ = c ^ 5 + d ^ 5 := heq
        _ = (g * c') ^ 5 + (g * d') ^ 5 := by rw [← hc_eq, ← hd_eq]
        _ = g ^ 5 * (c' ^ 5 + d' ^ 5) := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 5) hmul
  have hgcd1 : Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d') = 1 := by
    let k : ℕ := Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d')
    have hka : k ∣ a' := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left a' b')
    have hkb : k ∣ b' := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right a' b')
    have hkc : k ∣ c' := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left c' d')
    have hkd : k ∣ d' := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right c' d')
    have hgk_a : g * k ∣ a := ha_eq ▸ Nat.mul_dvd_mul_left g hka
    have hgk_b : g * k ∣ b := hb_eq ▸ Nat.mul_dvd_mul_left g hkb
    have hgk_c : g * k ∣ c := hc_eq ▸ Nat.mul_dvd_mul_left g hkc
    have hgk_d : g * k ∣ d := hd_eq ▸ Nat.mul_dvd_mul_left g hkd
    have hgk_g : g * k ∣ g :=
      Nat.dvd_gcd (Nat.dvd_gcd hgk_a hgk_b) (Nat.dvd_gcd hgk_c hgk_d)
    have hgk_le : g * k ≤ g := Nat.le_of_dvd hg_pos hgk_g
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      rw [hk0] at hka
      have ha'0 : a' = 0 := zero_dvd_iff.mp hka
      omega
    have hk_pos : 1 ≤ k := by omega
    nlinarith
  exact ⟨a', b', c', d', ha'_ge1, ha'_lt_c', hc'_le_d', hd'_lt_b', hgcd1, heq'⟩

/-- Strict `5`-th-power convexity inequality: `1 ≤ a < c ≤ d < b` and `a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5`
force `a + b < c + d`. -/
private lemma sum_lt_of_fifth_power_eq {a b c d : ℕ}
    (ha : 1 ≤ a) (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    a + b < c + d := by
  by_contra hnot
  have hsum_le : c + d ≤ a + b := by omega
  let A : ℤ := (a : ℤ)
  let B : ℤ := (b : ℤ)
  let C : ℤ := (c : ℤ)
  let D : ℤ := (d : ℤ)
  have hA1 : 1 ≤ A := by dsimp only [A]; exact_mod_cast ha
  have hAC : A < C := by dsimp only [A, C]; exact_mod_cast hac
  have hCD : C ≤ D := by dsimp only [C, D]; exact_mod_cast hcd
  have hDB : D < B := by dsimp only [D, B]; exact_mod_cast hdb
  have hCD_AB : C + D ≤ A + B := by dsimp only [A, B, C, D]; exact_mod_cast hsum_le
  have hpowZ : A ^ 5 + B ^ 5 = C ^ 5 + D ^ 5 := by
    dsimp only [A, B, C, D]
    exact_mod_cast heq
  let t : ℤ := C - A
  let u : ℤ := A
  let v : ℤ := B - t
  have ht1 : 1 ≤ t := by dsimp only [t]; linarith
  have hu1 : 1 ≤ u := hA1
  have hDv : D ≤ v := by dsimp only [v, t]; linarith
  have huv1 : 1 ≤ v - u := by dsimp only [u, v, t]; linarith
  have hv1 : 1 ≤ v := by linarith
  have hD_nn : 0 ≤ D := by linarith
  have hD5_le : D ^ 5 ≤ v ^ 5 := pow_le_pow_left₀ hD_nn hDv 5
  have hC_ut : C = u + t := by dsimp only [u, t]; ring
  have hB_vt : B = v + t := by dsimp only [v]; ring
  have hid :
      (u ^ 5 + (v + t) ^ 5) - ((u + t) ^ 5 + v ^ 5) =
        5 * t * (v - u) *
          ((v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) +
            2 * t * (v ^ 2 + v * u + u ^ 2) +
            2 * t ^ 2 * (v + u) + t ^ 3) := by
    ring
  have hdiff_pos : 0 < (u ^ 5 + (v + t) ^ 5) - ((u + t) ^ 5 + v ^ 5) := by
    rw [hid]
    positivity
  rw [← hC_ut, ← hB_vt] at hdiff_pos
  linarith

/-- Universal Euler–Fermat identity `x ^ 5 = x` in `ZMod 30`. -/
private lemma zmod30_pow_five : ∀ x : ZMod 30, x ^ 5 = x := by decide

/-- Residue evaluation `(r ^ 5) % 30 = r` for all `r : Fin 30`. -/
private lemma fin30_pow_five : ∀ r : Fin 30, (r.1 ^ 5) % 30 = r.1 := by decide

/-- Universal congruence `(n ^ 5) % 30 = n % 30` for every `n : ℕ`. -/
private lemma mod30_pow_five (n : ℕ) : (n ^ 5) % 30 = n % 30 := by
  rw [Nat.pow_mod]
  exact fin30_pow_five ⟨n % 30, Nat.mod_lt n (by decide)⟩

/-- Combining `a + b < c + d` with `(a + b) % 30 = (c + d) % 30` forces `30 ∣ (c + d - (a + b))`,
`a + b + 30 ≤ c + d`, `a + 32 ≤ b`, and `33 ≤ b`. -/
private lemma mod30_gap_and_b_bound {a b c d : ℕ}
    (ha : 1 ≤ a) (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    30 ∣ (c + d - (a + b)) ∧ a + b + 30 ≤ c + d ∧ a + 32 ≤ b ∧ 33 ≤ b := by
  have hlt : a + b < c + d := sum_lt_of_fifth_power_eq ha hac hcd hdb heq
  have hmod : (a + b) % 30 = (c + d) % 30 := by
    calc
      (a + b) % 30 = (a % 30 + b % 30) % 30 := Nat.add_mod a b 30
      _ = ((a ^ 5) % 30 + (b ^ 5) % 30) % 30 := by rw [mod30_pow_five, mod30_pow_five]
      _ = (a ^ 5 + b ^ 5) % 30 := (Nat.add_mod (a ^ 5) (b ^ 5) 30).symm
      _ = (c ^ 5 + d ^ 5) % 30 := by rw [heq]
      _ = ((c ^ 5) % 30 + (d ^ 5) % 30) % 30 := Nat.add_mod (c ^ 5) (d ^ 5) 30
      _ = (c % 30 + d % 30) % 30 := by rw [mod30_pow_five, mod30_pow_five]
      _ = (c + d) % 30 := (Nat.add_mod c d 30).symm
  have hdvd : 30 ∣ (c + d - (a + b)) := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  exact ⟨hdvd, by omega, by omega, by omega⟩

/-- Even-sum primitive ordered `5`-th-power tuples (`Even (a + b)`). -/
def H1 : Prop :=
  ∀ a b c d : ℕ, 1 ≤ a → a < c → c ≤ d → d < b → a + 32 ≤ b →
    a + b + 30 ≤ c + d → 30 ∣ (c + d - (a + b)) →
    Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
    Even (a + b) → a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

/-- Odd-sum primitive ordered `5`-th-power tuples (`Odd (a + b)`). -/
def H2 : Prop :=
  ∀ a b c d : ℕ, 1 ≤ a → a < c → c ≤ d → d < b → a + 32 ≤ b →
    a + b + 30 ≤ c + d → 30 ∣ (c + d - (a + b)) →
    Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
    Odd (a + b) → a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

theorem main : H1 → H2 → type_of% @OMA.S_mo_460928.main := by
  intro h1 h2 m₁ hm₁ m₂ hm₂ m₃ hm₃ m₄ hm₄ hsum
  rcases hm₁ with ⟨a₀, ha₀, rfl⟩
  rcases hm₂ with ⟨b₀, hb₀, rfl⟩
  rcases hm₃ with ⟨c₀, hc₀, rfl⟩
  rcases hm₄ with ⟨d₀, hd₀, rfl⟩
  by_contra hnot
  obtain ⟨a₁, b₁, c₁, d₁, ha₁, hac₁, hcd₁, hdb₁, heq₁⟩ :=
    ordered_counterexample_of_not_sidon ha₀ hb₀ hc₀ hd₀ hsum hnot
  obtain ⟨a, b, c, d, ha, hac, hcd, hdb, hgcd, heq⟩ :=
    primitive_fifth_power_tuple ha₁ hac₁ hcd₁ hdb₁ heq₁
  rcases mod30_gap_and_b_bound ha hac hcd hdb heq with ⟨hdvd30, hgap30, hb32, _⟩
  rcases Nat.even_or_odd (a + b) with heven | hodd
  · exact h1 a b c d ha hac hcd hdb hb32 hgap30 hdvd30 hgcd heven heq
  · exact h2 a b c d ha hac hcd hdb hb32 hgap30 hdvd30 hgcd hodd heq

end OMA.R_mo_460928_R1
