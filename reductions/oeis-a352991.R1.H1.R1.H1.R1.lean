import OMAReductions.R_oeis_a352991_R1_H1_R1

/-!
# OEIS A352991, step H1 of R1.H1.R1 (squares, no rotation): quadratic residues modulo 7 primes

Q = 12345679012345679 = 7 * 11 * 13 * 19 * 37 * 52579 * 333667 = (10^18 - 1)/81.
N is 123...m (no rotation), C n = 123...n, L n = its number of digits and d = the number of digits of n.
Since 10^18 = 1 modulo Q, a block of numbers with d digits multiplies the running value by 10^d,
which depends only on d mod 18. Inside a block, C n is a fixed quadratic function of n (tables T
by d mod 18) plus a term G * 10^(L n). Since L n = d (n + 1) - (10^d - 1)/9 and the repunit
(10^d - 1)/9 is odd and equal to d modulo 9, L n mod 18 = (d (n + 9) + 9) mod 18. From block to
block the factor G moves by a step that repeats with period 18 in d (table D and the constant
5587750730258088). Proved here, for every n: C n mod Q is the closed form F n below (fitted by
computer, checked here for every n by induction).
A square is a square modulo each of the seven primes of Q, and only half of the units modulo each
of them are squares; so 123...m mod Q must be a square modulo Q. The step adds this condition
(both hypotheses keep every condition of the parent step) and splits by the digit sum: m mod 9 in
1, 4, 7 (then 3 does not divide N) or m mod 9 in 0, 8 (then 9 divides N, so N / 9 is a square too).
By computer (the tail condition tested on the last 40 digits): for m up to one million, 38561
values of m pass the parent conditions and 429 pass the new one (about 1.1 percent; first 4321,
4401, 4969, 8089).
-/

namespace OMA.R_oeis_a352991_R1_H1_R1_H1_R1

open OMA.S_oeis_a352991

/-- Squares, no rotation, 3 does not divide 123...m. -/
def H1 : Prop :=
  let d := fun n : ℕ => (Nat.digits 10 n).length
  let T : List ℕ := [6172839506172840,0,0,0,6858710562414266,2133821063862216,6734006734006734,7867677901347935,2958996258999660,9342676009342676,8842342509342843,4698893254449144,6734006734006734,12301342367682335,8671345304681939,0,2483975457038521,1586707373494972,6173006173006173,12345345679012346,12345567901123457,0,2854606458300152,3678809295316884,6734006734006734,2221995588998856,11938015338008639,3086420003086420,3086419503086420,1543209751543210,6734006734006734,9001348967679035,11938015338008639,0,9491072554045528,3678809295316884,6173006173006173,12345679012012346,12345567901123457,0,9861703555307159,1586707373494972,6734006734006734,11267681201341235,8671345304681939,9342676009342676,9509342509008843,4698893254449144,6734006734006734,3355666655329956,2958996258999660,0,5486968449931414,2133821063862216]
  let D : List ℕ := [12345678888888889,10211857948483463,361628628813272,12281784729447111,537331244120108,2430458958266362,5647837526704714,4504793684854532,4257687190940801,3767447709834484,558828819886572,7435890347686621,6249254992291449,5592454150197781,7464449605105908,3037889650324001,6969685173769350,3453930621395872]
  let w := fun n : ℕ => 10 ^ ((d n * (n + 9) + 9) % 18)
  let F := fun n : ℕ => T.getD (3 * (d n % 18)) 0 * (n * (n + 1)) + T.getD (3 * (d n % 18) + 1) 0 * n +
    T.getD (3 * (d n % 18) + 2) 0 + (D.getD (d n % 18) 0 + 5587750730258088 * (d n / 18)) * w n
  ∀ m b : ℕ, 2 ≤ m → m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ m → m % 4 ∈ [0, 1] ∧ m % 25 ∈ [0, 1, 4, 6, 9, 11, 14, 16, 19, 21, 24]) →
    (m < 10 → m ∈ [1, 6, 9]) →
    (∃ c : ℕ, c ^ 2 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 m))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 m)) →
    m % 9 ∈ [1, 4, 7] → (∃ c : ℕ, c ^ 2 % 12345679012345679 = F m % 12345679012345679) →
    OMA.S_oeis_a352991.concat (List.range' 1 m) ≠ b ^ 2

/-- Squares, no rotation, 9 divides 123...m. -/
def H2 : Prop :=
  let d := fun n : ℕ => (Nat.digits 10 n).length
  let T : List ℕ := [6172839506172840,0,0,0,6858710562414266,2133821063862216,6734006734006734,7867677901347935,2958996258999660,9342676009342676,8842342509342843,4698893254449144,6734006734006734,12301342367682335,8671345304681939,0,2483975457038521,1586707373494972,6173006173006173,12345345679012346,12345567901123457,0,2854606458300152,3678809295316884,6734006734006734,2221995588998856,11938015338008639,3086420003086420,3086419503086420,1543209751543210,6734006734006734,9001348967679035,11938015338008639,0,9491072554045528,3678809295316884,6173006173006173,12345679012012346,12345567901123457,0,9861703555307159,1586707373494972,6734006734006734,11267681201341235,8671345304681939,9342676009342676,9509342509008843,4698893254449144,6734006734006734,3355666655329956,2958996258999660,0,5486968449931414,2133821063862216]
  let D : List ℕ := [12345678888888889,10211857948483463,361628628813272,12281784729447111,537331244120108,2430458958266362,5647837526704714,4504793684854532,4257687190940801,3767447709834484,558828819886572,7435890347686621,6249254992291449,5592454150197781,7464449605105908,3037889650324001,6969685173769350,3453930621395872]
  let w := fun n : ℕ => 10 ^ ((d n * (n + 9) + 9) % 18)
  let F := fun n : ℕ => T.getD (3 * (d n % 18)) 0 * (n * (n + 1)) + T.getD (3 * (d n % 18) + 1) 0 * n +
    T.getD (3 * (d n % 18) + 2) 0 + (D.getD (d n % 18) 0 + 5587750730258088 * (d n / 18)) * w n
  ∀ m b : ℕ, 2 ≤ m → m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ m → m % 4 ∈ [0, 1] ∧ m % 25 ∈ [0, 1, 4, 6, 9, 11, 14, 16, 19, 21, 24]) →
    (m < 10 → m ∈ [1, 6, 9]) →
    (∃ c : ℕ, c ^ 2 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 m))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 m)) →
    m % 9 ∈ [0, 8] → (∃ c : ℕ, c ^ 2 % 12345679012345679 = F m % 12345679012345679) →
    OMA.S_oeis_a352991.concat (List.range' 1 m) ≠ b ^ 2

lemma C_succ (n : ℕ) : concat (List.range' 1 (n + 1)) =
    (n + 1) + 10 ^ (Nat.digits 10 (n + 1)).length * concat (List.range' 1 n) := by
  rw [OMA.R_oeis_a352991_R1.range'_snoc, OMA.R_oeis_a352991_R1.concat_snoc]

lemma L_succ (n : ℕ) : ((List.range' 1 (n + 1)).reverse.flatMap (Nat.digits 10)).length =
    ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length + (Nat.digits 10 (n + 1)).length := by
  rw [OMA.R_oeis_a352991_R1.range'_snoc]
  simp [List.reverse_append]
  omega

lemma len_step (n : ℕ) (hn : 1 ≤ n) :
    (Nat.digits 10 (n + 1)).length = (Nat.digits 10 n).length ∨
      (n + 1 = 10 ^ (Nat.digits 10 n).length ∧
        (Nat.digits 10 (n + 1)).length = (Nat.digits 10 n).length + 1) := by
  have h1 : n < 10 ^ (Nat.digits 10 n).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hmono : (Nat.digits 10 n).length ≤ (Nat.digits 10 (n + 1)).length :=
    Nat.le_length_digits_le 10 n (n + 1) (by omega)
  rcases Nat.lt_or_ge (n + 1) (10 ^ (Nat.digits 10 n).length) with h | h
  · left
    have := (Nat.digits_length_le_iff (by norm_num) (n + 1)).2 h
    omega
  · right
    have he : n + 1 = 10 ^ (Nat.digits 10 n).length := by omega
    refine ⟨he, ?_⟩
    have a := (Nat.digits_length_le_iff (by norm_num) (n + 1)).2
      (show n + 1 < 10 ^ ((Nat.digits 10 n).length + 1) by rw [pow_succ]; omega)
    have b := (Nat.lt_digits_length_iff (by norm_num) (n + 1)).2
      (show 10 ^ (Nat.digits 10 n).length ≤ n + 1 by omega)
    omega

/-- A positive power of 10 is 10 modulo 18. -/
lemma pow18 (e : ℕ) : 10 ^ (e + 1) % 18 = 10 := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]

/-- At the end of a block, n + 1 is a power of 10 with a positive exponent. -/
lemma end18 (n : ℕ) (hn : 1 ≤ n) (e1 : n + 1 = 10 ^ (Nat.digits 10 n).length) :
    (n + 1) % 18 = 10 := by
  have h1 : n < 10 ^ (Nat.digits 10 n).length := Nat.lt_base_pow_length_digits (by norm_num)
  rw [e1]
  rcases hd : (Nat.digits 10 n).length with _ | e
  · rw [hd] at h1
    simp at h1
    omega
  · exact pow18 e

/-- 10^k modulo Q has period 18. -/
lemma pow_mod18 (L : ℕ) : 10 ^ L ≡ 10 ^ (L % 18) [MOD 12345679012345679] := by
  conv_lhs => rw [← Nat.div_add_mod L 18, pow_add, pow_mul]
  have h : (10 ^ 18) ^ (L / 18) ≡ 1 [MOD 12345679012345679] := by
    have := (show 10 ^ 18 ≡ 1 [MOD 12345679012345679] by decide).pow (L / 18)
    simpa using this
  simpa using h.mul_right (10 ^ (L % 18))

lemma pR (k : ℕ) : 10 ^ k % 12345679012345679 = 10 ^ (k % 18) % 12345679012345679 := pow_mod18 k

lemma z18 (a : ℕ) : (10 : ZMod 12345679012345679) ^ a = 10 ^ (a % 18) := by
  have h : (10 : ZMod 12345679012345679) ^ 18 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' (10 ^ 18) 1 12345679012345679).2 (by norm_num)
    push_cast at this
    exact this
  conv_lhs => rw [← Nat.div_add_mod a 18, pow_add, pow_mul, h, one_pow, one_mul]

lemma castR {a b : ℕ} (h : a % 12345679012345679 = b % 12345679012345679) : (a : ZMod 12345679012345679) = b :=
  (ZMod.natCast_eq_natCast_iff' a b 12345679012345679).2 h

lemma uncastR {a b : ℕ} (h : (a : ZMod 12345679012345679) = b) : a % 12345679012345679 = b % 12345679012345679 :=
  (ZMod.natCast_eq_natCast_iff' a b 12345679012345679).1 h

/-- One step inside a block of numbers with d digits. -/
lemma sameR (n C d G X X' k a b c : ℕ) (hk : 10 ^ d % 12345679012345679 = k % 12345679012345679)
    (hX : X' % 18 = (X + d) % 18)
    (h1 : k * a % 12345679012345679 = a % 12345679012345679)
    (h2 : (k * b + 1) % 12345679012345679 = (2 * a + b) % 12345679012345679)
    (h3 : (k * c + 1) % 12345679012345679 = (2 * a + b + c) % 12345679012345679)
    (ih : C % 12345679012345679 = (a * (n * (n + 1)) + b * n + c + G * 10 ^ (X % 18)) % 12345679012345679) :
    (n + 1 + 10 ^ d * C) % 12345679012345679 =
      (a * ((n + 1) * (n + 1 + 1)) + b * (n + 1) + c + G * 10 ^ (X' % 18)) % 12345679012345679 := by
  apply uncastR
  have hk' := castR hk
  have h1' := castR h1
  have h2' := castR h2
  have h3' := castR h3
  have ih' := castR ih
  push_cast at hk' h1' h2' h3' ih' ⊢
  have eV : (10 : ZMod 12345679012345679) ^ (X' % 18) = 10 ^ (X % 18) * 10 ^ d := by
    rw [hX, ← z18, pow_add, z18 X]
  rw [eV, ih']
  linear_combination ((a : ZMod 12345679012345679) * (n * (n + 1)) + b * n + c) * hk' +
    ((n : ZMod 12345679012345679) * (n + 1)) * h1' + (n : ZMod 12345679012345679) * h2' + h3'

/-- The step from the last number with d digits to the first with d + 1 digits. -/
lemma growR (n C d j κ Dd Dd' G G' X X' x kn a b c a' b' c' : ℕ)
    (hn : n + 1 = 10 ^ d) (hkn : n % 12345679012345679 = kn % 12345679012345679) (hx : X % 18 = x)
    (hX : X' % 18 = (X + d + 1) % 18) (hG : G = Dd + κ * j) (hG' : G' = Dd' + κ * j)
    (g : (kn + 1 + 10 * (kn + 1) * (a * (kn * (kn + 1)) + b * kn + c + Dd * 10 ^ x)) % 12345679012345679 =
      (a' * ((kn + 1) * (kn + 1 + 1)) + b' * (kn + 1) + c' + Dd' * (10 ^ x * ((kn + 1) * 10))) %
        12345679012345679)
    (ih : C % 12345679012345679 = (a * (n * (n + 1)) + b * n + c + G * 10 ^ (X % 18)) % 12345679012345679) :
    (n + 1 + 10 ^ (d + 1) * C) % 12345679012345679 =
      (a' * ((n + 1) * (n + 1 + 1)) + b' * (n + 1) + c' + G' * 10 ^ (X' % 18)) % 12345679012345679 := by
  apply uncastR
  subst hG hG'
  have hn' := congrArg (Nat.cast : ℕ → ZMod 12345679012345679) hn
  have hkn' := castR hkn
  have g' := castR g
  have ih' := castR ih
  push_cast at hn' hkn' g' ih' ⊢
  rw [hx] at ih'
  have eV : (10 : ZMod 12345679012345679) ^ (X' % 18) = 10 ^ x * ((n : ZMod 12345679012345679) + 1) * 10 := by
    rw [hX, ← z18, pow_succ, pow_add, z18 X, hx, ← hn']
  rw [eV, pow_succ, ← hn', ih', hkn']
  linear_combination g'

/-- The table facts for a step inside a block. -/
lemma tabS (T : List ℕ) (hT : T = [6172839506172840, 0, 0, 0, 6858710562414266, 2133821063862216, 6734006734006734, 7867677901347935, 2958996258999660, 9342676009342676, 8842342509342843, 4698893254449144, 6734006734006734, 12301342367682335, 8671345304681939, 0, 2483975457038521, 1586707373494972, 6173006173006173, 12345345679012346, 12345567901123457, 0, 2854606458300152, 3678809295316884, 6734006734006734, 2221995588998856, 11938015338008639, 3086420003086420, 3086419503086420, 1543209751543210, 6734006734006734, 9001348967679035, 11938015338008639, 0, 9491072554045528, 3678809295316884, 6173006173006173, 12345679012012346, 12345567901123457, 0, 9861703555307159, 1586707373494972, 6734006734006734, 11267681201341235, 8671345304681939, 9342676009342676, 9509342509008843, 4698893254449144, 6734006734006734, 3355666655329956, 2958996258999660, 0, 5486968449931414, 2133821063862216]) :
    ∀ R < 18, 10 ^ R * T.getD (3 * R) 0 % 12345679012345679 = T.getD (3 * R) 0 % 12345679012345679 ∧
      (10 ^ R * T.getD (3 * R + 1) 0 + 1) % 12345679012345679 =
        (2 * T.getD (3 * R) 0 + T.getD (3 * R + 1) 0) % 12345679012345679 ∧
      (10 ^ R * T.getD (3 * R + 2) 0 + 1) % 12345679012345679 =
        (2 * T.getD (3 * R) 0 + T.getD (3 * R + 1) 0 + T.getD (3 * R + 2) 0) % 12345679012345679 := by
  subst hT
  decide

/-- The table facts for the step to a new block. -/
lemma tabG (T D : List ℕ) (hT : T = [6172839506172840, 0, 0, 0, 6858710562414266, 2133821063862216, 6734006734006734, 7867677901347935, 2958996258999660, 9342676009342676, 8842342509342843, 4698893254449144, 6734006734006734, 12301342367682335, 8671345304681939, 0, 2483975457038521, 1586707373494972, 6173006173006173, 12345345679012346, 12345567901123457, 0, 2854606458300152, 3678809295316884, 6734006734006734, 2221995588998856, 11938015338008639, 3086420003086420, 3086419503086420, 1543209751543210, 6734006734006734, 9001348967679035, 11938015338008639, 0, 9491072554045528, 3678809295316884, 6173006173006173, 12345679012012346, 12345567901123457, 0, 9861703555307159, 1586707373494972, 6734006734006734, 11267681201341235, 8671345304681939, 9342676009342676, 9509342509008843, 4698893254449144, 6734006734006734, 3355666655329956, 2958996258999660, 0, 5486968449931414, 2133821063862216]) (hD : D = [12345678888888889, 10211857948483463, 361628628813272, 12281784729447111, 537331244120108, 2430458958266362, 5647837526704714, 4504793684854532, 4257687190940801, 3767447709834484, 558828819886572, 7435890347686621, 6249254992291449, 5592454150197781, 7464449605105908, 3037889650324001, 6969685173769350, 3453930621395872]) :
    ∀ R < 18,
      ((10 ^ R + 12345679012345678) % 12345679012345679 + 1 + 10 * ((10 ^ R + 12345679012345678) % 12345679012345679 + 1) *
        (T.getD (3 * R) 0 * ((10 ^ R + 12345679012345678) % 12345679012345679 *
          ((10 ^ R + 12345679012345678) % 12345679012345679 + 1)) +
          T.getD (3 * R + 1) 0 * ((10 ^ R + 12345679012345678) % 12345679012345679) + T.getD (3 * R + 2) 0 +
          D.getD R 0 * 10 ^ 9)) % 12345679012345679 =
      (T.getD (3 * ((R + 1) % 18)) 0 * (((10 ^ R + 12345679012345678) % 12345679012345679 + 1) *
          ((10 ^ R + 12345679012345678) % 12345679012345679 + 1 + 1)) +
        T.getD (3 * ((R + 1) % 18) + 1) 0 * ((10 ^ R + 12345679012345678) % 12345679012345679 + 1) +
        T.getD (3 * ((R + 1) % 18) + 2) 0 +
        (D.getD ((R + 1) % 18) 0 + 5587750730258088 * ((R + 1) / 18)) *
          (10 ^ 9 * (((10 ^ R + 12345679012345678) % 12345679012345679 + 1) * 10))) % 12345679012345679 := by
  subst hT hD
  decide

/-- The exponent moves by d + 1 at the step to a new block. -/
lemma expoStep (n d : ℕ) (h0 : (n + 1) % 18 = 10) :
    ((d + 1) * (n + 1 + 9) + 9) % 18 = (d * (n + 9) + 9 + d + 1) % 18 := by
  rw [show (d + 1) * (n + 1 + 9) = d * (n + 9) + d + (n + 1) + 9 by ring]
  generalize d * (n + 9) = M
  omega

lemma l18 (n : ℕ) (hn : 1 ≤ n) :
    ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length % 18 =
      ((Nat.digits 10 n).length * (n + 9) + 9) % 18 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [L_succ]
    generalize ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length = L at ih ⊢
    rcases len_step n hn with e | ⟨e1, e2⟩
    · rw [e]
      generalize (Nat.digits 10 n).length = d at ih ⊢
      rw [show d * (n + 1 + 9) = d * (n + 9) + d by ring]
      generalize d * (n + 9) = M at ih ⊢
      omega
    · rw [e2]
      have h0 := end18 n hn e1
      generalize (Nat.digits 10 n).length = d at ih e1 e2 h0 ⊢
      rw [expoStep n d h0]
      generalize d * (n + 9) = M at ih ⊢
      omega

lemma c18 (T D : List ℕ) (hT : T = [6172839506172840, 0, 0, 0, 6858710562414266, 2133821063862216, 6734006734006734, 7867677901347935, 2958996258999660, 9342676009342676, 8842342509342843, 4698893254449144, 6734006734006734, 12301342367682335, 8671345304681939, 0, 2483975457038521, 1586707373494972, 6173006173006173, 12345345679012346, 12345567901123457, 0, 2854606458300152, 3678809295316884, 6734006734006734, 2221995588998856, 11938015338008639, 3086420003086420, 3086419503086420, 1543209751543210, 6734006734006734, 9001348967679035, 11938015338008639, 0, 9491072554045528, 3678809295316884, 6173006173006173, 12345679012012346, 12345567901123457, 0, 9861703555307159, 1586707373494972, 6734006734006734, 11267681201341235, 8671345304681939, 9342676009342676, 9509342509008843, 4698893254449144, 6734006734006734, 3355666655329956, 2958996258999660, 0, 5486968449931414, 2133821063862216]) (hD : D = [12345678888888889, 10211857948483463, 361628628813272, 12281784729447111, 537331244120108, 2430458958266362, 5647837526704714, 4504793684854532, 4257687190940801, 3767447709834484, 558828819886572, 7435890347686621, 6249254992291449, 5592454150197781, 7464449605105908, 3037889650324001, 6969685173769350, 3453930621395872]) (n : ℕ) (hn : 1 ≤ n) :
    concat (List.range' 1 n) % 12345679012345679 =
      (T.getD (3 * ((Nat.digits 10 n).length % 18)) 0 * (n * (n + 1)) +
        T.getD (3 * ((Nat.digits 10 n).length % 18) + 1) 0 * n +
        T.getD (3 * ((Nat.digits 10 n).length % 18) + 2) 0 +
        (D.getD ((Nat.digits 10 n).length % 18) 0 + 5587750730258088 * ((Nat.digits 10 n).length / 18)) *
          10 ^ (((Nat.digits 10 n).length * (n + 9) + 9) % 18)) % 12345679012345679 := by
  induction n, hn using Nat.le_induction with
  | base => subst hT hD; simp [concat]
  | succ n hn ih =>
    rw [C_succ]
    generalize concat (List.range' 1 n) = C at ih ⊢
    rcases len_step n hn with e | ⟨e1, e2⟩
    · rw [e]
      generalize (Nat.digits 10 n).length = d at ih ⊢
      obtain ⟨t1, t2, t3⟩ := tabS T hT (d % 18) (Nat.mod_lt _ (by norm_num))
      exact sameR n C d _ _ _ (10 ^ (d % 18)) _ _ _ (pR d)
        (by rw [show d * (n + 1 + 9) = d * (n + 9) + d by ring]; omega) t1 t2 t3 ih
    · rw [e2]
      have h0 := end18 n hn e1
      have hp := pR (Nat.digits 10 n).length
      rw [← e1] at hp
      generalize hd : (Nat.digits 10 n).length = d at ih e1 e2 h0 hp ⊢
      obtain g := tabG T D hT hD (d % 18) (Nat.mod_lt _ (by norm_num))
      rw [show (d + 1) % 18 = (d % 18 + 1) % 18 by omega]
      have hkn : n % 12345679012345679 = (10 ^ (d % 18) + 12345679012345678) % 12345679012345679 % 12345679012345679 := by
        have hpos : 1 ≤ 10 ^ (d % 18) := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.mod_mod]
        generalize 10 ^ (d % 18) = t at hp hpos ⊢
        omega
      have hx : (d * (n + 9) + 9) % 18 = 9 := by
        have hM : d * (n + 9) % 18 = d % 18 * ((n + 9) % 18) % 18 := Nat.mul_mod _ _ _
        rw [show (n + 9) % 18 = 0 by omega] at hM
        generalize d * (n + 9) = M at hM ⊢
        omega
      exact growR n C d (d / 18) 5587750730258088 _ _ _ _ _ _ _ _ _ _ _ _ _ _ e1 hkn hx
        (expoStep n d h0) rfl (by omega) g ih

/-- The closed form of 123...n modulo Q, and its length modulo 18. -/
lemma closed18 (T D : List ℕ) (hT : T = [6172839506172840, 0, 0, 0, 6858710562414266, 2133821063862216, 6734006734006734, 7867677901347935, 2958996258999660, 9342676009342676, 8842342509342843, 4698893254449144, 6734006734006734, 12301342367682335, 8671345304681939, 0, 2483975457038521, 1586707373494972, 6173006173006173, 12345345679012346, 12345567901123457, 0, 2854606458300152, 3678809295316884, 6734006734006734, 2221995588998856, 11938015338008639, 3086420003086420, 3086419503086420, 1543209751543210, 6734006734006734, 9001348967679035, 11938015338008639, 0, 9491072554045528, 3678809295316884, 6173006173006173, 12345679012012346, 12345567901123457, 0, 9861703555307159, 1586707373494972, 6734006734006734, 11267681201341235, 8671345304681939, 9342676009342676, 9509342509008843, 4698893254449144, 6734006734006734, 3355666655329956, 2958996258999660, 0, 5486968449931414, 2133821063862216]) (hD : D = [12345678888888889, 10211857948483463, 361628628813272, 12281784729447111, 537331244120108, 2430458958266362, 5647837526704714, 4504793684854532, 4257687190940801, 3767447709834484, 558828819886572, 7435890347686621, 6249254992291449, 5592454150197781, 7464449605105908, 3037889650324001, 6969685173769350, 3453930621395872]) (n : ℕ) (hn : 1 ≤ n) :
    concat (List.range' 1 n) % 12345679012345679 =
      (T.getD (3 * ((Nat.digits 10 n).length % 18)) 0 * (n * (n + 1)) +
        T.getD (3 * ((Nat.digits 10 n).length % 18) + 1) 0 * n +
        T.getD (3 * ((Nat.digits 10 n).length % 18) + 2) 0 +
        (D.getD ((Nat.digits 10 n).length % 18) 0 + 5587750730258088 * ((Nat.digits 10 n).length / 18)) *
          10 ^ (((Nat.digits 10 n).length * (n + 9) + 9) % 18)) % 12345679012345679 ∧
    ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length % 18 =
      ((Nat.digits 10 n).length * (n + 9) + 9) % 18 :=
  ⟨c18 T D hT hD n hn, l18 n hn⟩

lemma concat_append (l L : List ℕ) :
    concat (l ++ L) = concat L + 10 ^ (L.reverse.flatMap (Nat.digits 10)).length * concat l := by
  simp [concat, List.reverse_append, Nat.ofDigits_append]

lemma len_append (l L : List ℕ) :
    ((l ++ L).reverse.flatMap (Nat.digits 10)).length =
      (l.reverse.flatMap (Nat.digits 10)).length + (L.reverse.flatMap (Nat.digits 10)).length := by
  simp [List.reverse_append]
  omega

lemma rot_split (m r : ℕ) (hr : r ≤ m) :
    (List.range' 1 m).rotate r = List.range' (1 + r) (m - r) ++ List.range' 1 r ∧
      List.range' 1 m = List.range' 1 r ++ List.range' (1 + r) (m - r) := by
  have e : List.range' 1 m = List.range' 1 r ++ List.range' (1 + r) (m - r) := by
    have h := List.range'_append (s := 1) (m := r) (n := m - r) (step := 1)
    rw [one_mul, show r + (m - r) = m by omega] at h
    exact h.symm
  refine ⟨?_, e⟩
  have h := List.rotate_append_length_eq (List.range' 1 r) (List.range' (1 + r) (m - r))
  rw [List.length_range'] at h
  rw [e, h]

/-- A rotation modulo Q: N + 10^(L m) C r = C r + 10^(L r) C m. -/
lemma rot18 (m r : ℕ) (hr : r ≤ m) :
    concat ((List.range' 1 m).rotate r) +
        10 ^ (((List.range' 1 m).reverse.flatMap (Nat.digits 10)).length % 18) *
          concat (List.range' 1 r) ≡
      concat (List.range' 1 r) +
        10 ^ (((List.range' 1 r).reverse.flatMap (Nat.digits 10)).length % 18) *
          concat (List.range' 1 m) [MOD 12345679012345679] := by
  obtain ⟨e1, e2⟩ := rot_split m r hr
  rw [e1, e2, concat_append, concat_append, len_append]
  generalize concat (List.range' 1 r) = Cr
  generalize concat (List.range' (1 + r) (m - r)) = A
  generalize ((List.range' 1 r).reverse.flatMap (Nat.digits 10)).length = Lr
  generalize ((List.range' (1 + r) (m - r)).reverse.flatMap (Nat.digits 10)).length = LA
  have h1 := (pow_mod18 (Lr + LA)).symm.mul_right Cr
  have h2 := (pow_mod18 Lr).symm.mul_right (A + 10 ^ LA * Cr)
  have h3 : Cr + 10 ^ Lr * A + 10 ^ (Lr + LA) * Cr = Cr + 10 ^ Lr * (A + 10 ^ LA * Cr) := by ring
  calc Cr + 10 ^ Lr * A + 10 ^ ((Lr + LA) % 18) * Cr
      ≡ Cr + 10 ^ Lr * A + 10 ^ (Lr + LA) * Cr [MOD 12345679012345679] := h1.add_left _
    _ = Cr + 10 ^ Lr * (A + 10 ^ LA * Cr) := h3
    _ ≡ Cr + 10 ^ (Lr % 18) * (A + 10 ^ LA * Cr) [MOD 12345679012345679] := (h2.symm).add_left _

/-- Any rotation modulo Q, from the closed form F of 123...n:
N = F r + w r F m - w m F r, for 1 ≤ r < m, where w n = 10^(L n mod 18). -/
lemma N18 (F : ℕ → ℕ)
    (hF : ∀ n, 1 ≤ n → concat (List.range' 1 n) % 12345679012345679 = F n % 12345679012345679 ∧
      ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length % 18 =
        ((Nat.digits 10 n).length * (n + 9) + 9) % 18)
    (m r : ℕ) (hr : r < m) (h0 : 1 ≤ r) :
    concat ((List.range' 1 m).rotate r) % 12345679012345679 =
      (F r + 10 ^ (((Nat.digits 10 r).length * (r + 9) + 9) % 18) * F m +
        12345679012345678 * 10 ^ (((Nat.digits 10 m).length * (m + 9) + 9) % 18) * F r) % 12345679012345679 := by
  have hrot := rot18 m r hr.le
  obtain ⟨a1, a2⟩ := hF m (by omega)
  obtain ⟨b1, b2⟩ := hF r h0
  rw [← a2, ← b2]
  generalize 10 ^ (((List.range' 1 m).reverse.flatMap (Nat.digits 10)).length % 18) = wm at hrot ⊢
  generalize 10 ^ (((List.range' 1 r).reverse.flatMap (Nat.digits 10)).length % 18) = wr at hrot ⊢
  generalize concat ((List.range' 1 m).rotate r) = N at hrot ⊢
  generalize concat (List.range' 1 m) = Cm at hrot a1
  generalize concat (List.range' 1 r) = Cr at hrot b1
  have hm : Cm ≡ F m [MOD 12345679012345679] := a1
  have hr' : Cr ≡ F r [MOD 12345679012345679] := b1
  have k1 : N + wm * Cr + 12345679012345678 * wm * Cr ≡ Cr + wr * Cm + 12345679012345678 * wm * Cr
      [MOD 12345679012345679] := hrot.add_right _
  have k2 : N + wm * Cr + 12345679012345678 * wm * Cr = N + 12345679012345679 * (wm * Cr) := by ring
  rw [k2] at k1
  have k3 : N ≡ Cr + wr * Cm + 12345679012345678 * wm * Cr [MOD 12345679012345679] := by
    have : N + 12345679012345679 * (wm * Cr) ≡ N [MOD 12345679012345679] := by
      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    exact this.symm.trans k1
  have k4 : Cr + wr * Cm + 12345679012345678 * wm * Cr ≡
      F r + wr * F m + 12345679012345678 * wm * F r [MOD 12345679012345679] :=
    (hr'.add (hm.mul_left wr)).add (hr'.mul_left (12345679012345678 * wm))
  exact k3.trans k4

lemma mod9_split (m : ℕ) (h9 : m % 9 ∈ [0, 1, 4, 7, 8]) : m % 9 ∈ [1, 4, 7] ∨ m % 9 ∈ [0, 8] := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h9 ⊢
  omega

theorem main : H1 → H2 → OMA.R_oeis_a352991_R1_H1_R1.H1 := by
  intro h1 h2 m b hm h9 hA hB hT hN
  rcases mod9_split m h9 with h | h
  · refine h1 m b hm h9 hA hB hT h ⟨b, ?_⟩ hN
    rw [← hN]
    exact (closed18 _ _ rfl rfl m (by omega)).1
  · refine h2 m b hm h9 hA hB hT h ⟨b, ?_⟩ hN
    rw [← hN]
    exact (closed18 _ _ rfl rfl m (by omega)).1

end OMA.R_oeis_a352991_R1_H1_R1_H1_R1
