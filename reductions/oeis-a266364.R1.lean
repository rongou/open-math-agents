import OMAStatements.S_oeis_a266364

/-!
Polynomial families of integral points on the signed square, cube and fourth-power surface.
Only positive twelfth-power-free magnitudes outside the proved progressions remain.
-/
namespace OMA.R_oeis_a266364_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) →
    n % 69984 ≠ 0 → n % 64 ≠ 0 → n % 22 ≠ 1 → n % 22 ≠ 19 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop := ∀ n : ℕ, 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) →
    n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

lemma signed_witness (m x y z : ℤ) (hx : x ≠ 0) (hy : 0 < y) (hz : z ≠ 0)
    (eq : m + x^2 = y^3 + z^4) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  refine ⟨x.natAbs, y.toNat, z.natAbs, by omega, by omega, by omega, ?_⟩
  rw [Int.natCast_natAbs, sq_abs, Int.toNat_of_nonneg (by omega), Int.natCast_natAbs,
    show |z| ^ 4 = z^4 by rw [show 4=2*2 by decide, pow_mul, sq_abs, ←pow_mul]]
  exact eq

/-- All signed multiples of 69984 admit a single cubic parametrization. -/
lemma signed_progression (u : ℤ) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (69984*u) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  by_cases hu : u=0
  · subst u; exact ⟨3,2,1, by decide, by decide, by decide, by decide⟩
  let t := -u-3
  apply signed_witness _ (t^3+81*t+486) (t^2+27) (3*t+9)
  · by_cases ht : -4 ≤ t
    · have hc : (-4:ℤ)^3 ≤ t^3 := (show Odd 3 by decide).pow_le_pow.mpr ht
      norm_num at hc
      omega
    · have hc : t^3 ≤ (-5:ℤ)^3 := (show Odd 3 by decide).pow_le_pow.mpr (by omega)
      norm_num at hc
      omega
  · positivity
  · dsimp [t]; omega
  · dsimp [t]; ring

private lemma positive64 (k : ℕ) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (64*(k:ℤ)) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  let t : ℤ := (k:ℤ)+1
  apply signed_witness _ (t^2+4*t-8) (2*t) t
  · by_cases hk : k=0
    · subst k; decide
    · have ht : 2 ≤ t := by dsimp [t]; omega
      nlinarith [sq_nonneg (t-2)]
  · dsimp [t]; positivity
  · dsimp [t]; positivity
  · dsimp [t]; ring

private lemma positive1 (k : ℕ) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (22*(k:ℤ)+1) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  let t : ℤ := (k:ℤ)+37
  apply signed_witness _ (t^2+4*t+34) (2*t+7) t
  · dsimp [t]; positivity
  · dsimp [t]; positivity
  · dsimp [t]; positivity
  · dsimp [t]; ring

private lemma positive19 (k : ℕ) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (22*(k:ℤ)+19) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  let t : ℤ := (k:ℤ)+1
  apply signed_witness _ (t^2+4*t-2) (2*t+1) t
  · have ht : 1 ≤ t := by dsimp [t]; omega
    nlinarith [sq_nonneg t]
  · dsimp [t]; positivity
  · dsimp [t]; positivity
  · dsimp [t]; ring

private lemma negative8 (k : ℕ) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (-(8*((k:ℤ)+2))) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  let t : ℤ := (k:ℤ)+1
  apply signed_witness _ (t^2+4*t+4) (2*t+2) t
  · dsimp [t]; positivity
  · dsimp [t]; positivity
  · dsimp [t]; positivity
  · dsimp [t]; ring

private lemma negative26 (k : ℕ) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (-(26*(k:ℤ)+99)) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  let t : ℤ := (k:ℤ)+1
  apply signed_witness _ (t^2+4*t+10) (2*t+3) t
  · dsimp [t]; positivity
  · dsimp [t]; positivity
  · dsimp [t]; positivity
  · dsimp [t]; ring


/-- Every signed multiple of 64 has an integral representation. -/
lemma multiple_64 (m : ℤ) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    64*m + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  cases m with
  | ofNat n => exact positive64 n
  | negSucc n =>
    rw [show 64*Int.negSucc n = -(8*((((8*n+6):ℕ):ℤ)+2)) by omega]
    exact negative8 (8*n+6)

/-- For integral right-hand sides the denominators of one positive rational
solution always divide 64, 16, and 8, respectively. -/
lemma bounded_denominators (m : ℤ) : ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧
    (m:ℚ) + ((x:ℚ)/64)^2 = ((y:ℚ)/16)^3 + ((z:ℚ)/8)^4 := by
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := multiple_64 (64*m)
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  have e : (64:ℚ)*(64*(m:ℚ))+(x:ℚ)^2 = (y:ℚ)^3+(z:ℚ)^4 := by exact_mod_cast h
  linear_combination (1/4096:ℚ)*e

/-- The analogous positive rational representation exists for every rational input. -/
lemma rational_points (m : ℚ) : ∃ x y z : ℚ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^4 := by
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := bounded_denominators (m.num * (m.den:ℤ)^11)
  have d : 0 < (m.den:ℚ) := by exact_mod_cast m.den_pos
  refine ⟨(x:ℚ)/64/(m.den:ℚ)^6, (y:ℚ)/16/(m.den:ℚ)^4,
    (z:ℚ)/8/(m.den:ℚ)^3, by positivity, by positivity, by positivity, ?_⟩
  push_cast at eq
  conv_lhs => lhs; rw [← Rat.num_div_den m]
  field_simp [ne_of_gt d] at eq ⊢
  linear_combination eq

private lemma scale (m : ℤ) (d : ℕ) (hd : 0 < d)
    (h : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ((d:ℤ)^12 * m) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := h
  refine ⟨d^6*x, d^4*y, d^3*z, by positivity, by positivity, by positivity, ?_⟩
  push_cast
  linear_combination (d:ℤ)^12 * eq


private lemma remove_powers (P : ℕ → Prop)
    (liftP : ∀ d k : ℕ, 0 < d → P k → P (d^12*k))
    (base : ∀ n : ℕ, 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → P n) :
    ∀ n : ℕ, 0 < n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases free : ∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n
    · exact base n hn free
    push Not at free
    obtain ⟨d,hd,k,hk⟩ := free
    have hk0 : 0 < k := by
      by_contra! h
      have eq0 : k = 0 := by omega
      rw [eq0, mul_zero] at hk
      omega
    have hd2 : 2 ≤ d^12 := hd.trans (Nat.le_self_pow (by decide) d)
    have hlt : k < n := by rw [hk]; nlinarith
    rw [hk]
    exact liftP d k (by omega) (ih k hlt hk0)

private lemma positive (h : H1) : ∀ n : ℕ, 0<n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  apply remove_powers
  · intro d k hd h
    simpa using scale (k:ℤ) d hd h
  intro n hn free
  by_cases h69984 : n%69984=0
  · rw [show (n:ℤ) = 69984*((n/69984:ℕ):ℤ) by omega]
    exact signed_progression ((n/69984:ℕ):ℤ)
  by_cases h64 : n%64=0
  · rw [show (n:ℤ) = 64*((n/64:ℕ):ℤ) by omega]
    exact positive64 (n/64)
  by_cases h1 : n%22=1
  · rw [show (n:ℤ) = 22*((n/22:ℕ):ℤ)+1 by omega]
    exact positive1 (n/22)
  by_cases h19 : n%22=19
  · rw [show (n:ℤ) = 22*((n/22:ℕ):ℤ)+19 by omega]
    exact positive19 (n/22)
  exact h n hn free h69984 h64 h1 h19

private lemma negative (h : H2) : ∀ n : ℕ, 0<n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  apply remove_powers
  · intro d k hd h
    simpa using scale (-(k:ℤ)) d hd h
  intro n hn free
  by_cases h69984 : n%69984=0
  · rw [show -(n:ℤ) = 69984*(-((n/69984:ℕ):ℤ)) by omega]
    exact signed_progression (-((n/69984:ℕ):ℤ))
  by_cases h8 : n%8=0
  · by_cases hsmall : n=8
    · subst n; exact ⟨5,1,2,by decide,by decide,by decide,by decide⟩
    rw [show -(n:ℤ) = -(8*(((n/8-2:ℕ):ℤ)+2)) by omega]
    exact negative8 (n/8-2)
  by_cases h21 : n%26=21
  · by_cases hsmall : n<99
    · have : n=21 ∨ n=47 ∨ n=73 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨7,3,1,by decide,by decide,by decide,by decide⟩
      · exact ⟨7,1,1,by decide,by decide,by decide,by decide⟩
      · exact ⟨145,6,12,by decide,by decide,by decide,by decide⟩
    rw [show -(n:ℤ) = -(26*(((n-99)/26:ℕ):ℤ)+99) by omega]
    exact negative26 ((n-99)/26)
  exact h n hn free h69984 h8 h21

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266364.main := by
  intro hp hn m
  rcases lt_trichotomy m 0 with h | rfl | h
  · simpa [Int.natCast_natAbs, abs_of_neg h] using negative hn m.natAbs (by omega)
  · exact ⟨3,2,1,by decide,by decide,by decide,by decide⟩
  · simpa [Int.toNat_of_nonneg (by omega : 0 ≤ m)] using positive hp m.toNat (by omega)

end OMA.R_oeis_a266364_R1
