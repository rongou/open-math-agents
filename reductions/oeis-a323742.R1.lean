import OMAStatements.S_oeis_a323742

/-!
# Reducing three-base palindromes to synchronized prefix progressions

Credit: @PanoramicaSystems. Built on the digit-drop estimates of our mo-268590.R2,
the middle-digit parametrization of @davidNbreslauer in PR #119719 and the proof by @xor2k in PR #175506.
Source for the first-order and adjacent-power helpers, adapted here:
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-268590.R1.H1.R1.H1.lean

The middle base is the only one with two neighbors. Restrict its leading pair
by evaluating the outer palindromes modulo its square. A prefix interval then
pins down BOTH exterior pairs up to small offsets. Reversal forces three
residues whose exact common period uses an lcm, including when both outer
bases are even. For b at least 6k there are at most 18(2k-1)(2k+1) parameter
tuples before the progression index, uniformly in b. The remaining test
concerns just the inner 2k-3 digits in each base.

The 15-digit split at 9834 separates the ranges of a computational carry
certificate and a bounded lattice search. Both remain proof obligations here.
-/

namespace OMA.R_oeis_a323742_R1
open OMA.S_oeis_a323742
-- The digit-prefix formulas are from @PanoramicaSystems (mo-268590.R2).
private lemma palindrome_ends {q N p : ℕ} (hq : 2 ≤ q) (hp : 0 < p)
    (hlen : (q.digits N).length = p + 1) (hpal : (q.digits N).reverse = q.digits N) :
    0 < N % q ∧ N / q^p = N % q ∧
      N / q^(p - 1) = q * (N % q) + N / q % q ∧
      N % q^2 = N % q + q * (N / q % q) := by
  cases hd : q.digits N with
  | nil => simp [hd] at hlen
  | cons u tail =>
    cases ht : tail with
    | nil => simp [hd, ht] at hlen; omega
    | cons v rest =>
      have h : q.digits N = u :: v :: rest := by simpa [ht] using hd
      have hl : rest.length + 1 = p := by simp [h] at hlen; omega
      have hr : q.digits N = rest.reverse ++ [v, u] := by
        calc
          q.digits N = (q.digits N).reverse := hpal.symm
          _ = rest.reverse ++ [v, u] := by simp [h, List.reverse_cons, List.append_assoc]
      have hu : u = N % q := by simpa [h] using Nat.getD_digits N 0 hq
      have hv : v = N / q % q := by simpa [h] using Nat.getD_digits N 1 hq
      have hn : N ≠ 0 := by rintro rfl; simp at h
      have huPos : 0 < u := by
        have hx := Nat.getLast_digit_ne_zero q hn
        have hlast : (q.digits N).getLast! = u := by simp [hr]
        rw [List.getLast!_of_getLast? (List.getLast?_eq_some_getLast
          (Nat.digits_ne_nil_iff_ne_zero.mpr hn))] at hlast
        omega
      refine ⟨hu ▸ huPos, ?_, ?_, ?_⟩
      · rw [Nat.self_div_pow_eq_ofDigits_drop p N hq, hr, ← hl, List.drop_append]
        have hdrop : rest.reverse.drop (rest.length + 1) = [] :=
          List.drop_eq_nil_of_le (by simp)
        simp [hdrop, hu]
      · rw [Nat.self_div_pow_eq_ofDigits_drop (p - 1) N hq, hr, ← hl]
        simp [Nat.ofDigits_cons, hu, hv, add_comm]
      · rw [Nat.self_mod_pow_eq_ofDigits_take 2 N hq, h]
        simp [Nat.ofDigits_cons, hu, hv]

private lemma ofDigits_concat {R : Type*} [Semiring R] (z : R) (ds : List ℕ) (d : ℕ) :
    Nat.ofDigits z (ds ++ [d]) = Nat.ofDigits z ds + z^ds.length * (d : R) := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons a ds ih =>
    simp only [List.cons_append, List.length_cons, Nat.ofDigits, ih, mul_add, pow_succ',
      mul_assoc, add_assoc]

private lemma ofDigits_cons_concat {R : Type*} [Semiring R] (z : R) (ds : List ℕ) (d : ℕ) :
    Nat.ofDigits z (d :: (ds ++ [d])) =
      (d : R) + z * Nat.ofDigits z ds + z^(ds.length + 1) * (d : R) := by
  change (d : R) + z * Nat.ofDigits z (ds ++ [d]) = _
  rw [ofDigits_concat, mul_add, pow_succ', mul_assoc, add_assoc]

private lemma even_pow_first_order {R : Type*} [CommRing R] {a u : R}
    (ha : a^2 = 1) (hu : u^2 = 0) (k : ℕ) :
    (a + u)^(2*k) = 1 + 2 * (k : R) * a * u := by
  have hsq : (a + u)^2 = 1 + 2*a*u := by linear_combination ha + hu
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k + 1) = 2*k + 2 by omega, pow_add, ih, hsq, Nat.cast_succ]
    linear_combination (4 * (k : R) * a^2) * hu

/-- First-order evaluation of a reciprocal digit polynomial of degree `2*k`. -/
private lemma palindrome_first_order {R : Type*} [CommRing R] {a u : R}
    (ha : a^2 = 1) (hu : u^2 = 0) {ds : List ℕ} (hpal : ds.Palindrome)
    {k : ℕ} (hlen : ds.length = 2*k + 1) :
    Nat.ofDigits (a + u) ds = (1 + (k : R)*a*u) * Nat.ofDigits a ds := by
  induction hpal generalizing k with
  | nil => simp at hlen
  | singleton d =>
    have hk : k = 0 := by simp at hlen; omega
    subst k
    simp [Nat.ofDigits]
  | @cons_concat d ds _ ih =>
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add] at hlen
    cases k with
    | zero => omega
    | succ m =>
      have hlen' : ds.length = 2*m + 1 := by omega
      have hexp : ds.length + 1 = 2*(m + 1) := by omega
      have hpow : a^(2*(m + 1)) = 1 := by rw [pow_mul, ha, one_pow]
      rw [ofDigits_cons_concat, ofDigits_cons_concat, hexp, ih hlen',
        even_pow_first_order ha hu, hpow, Nat.cast_succ]
      linear_combination (m : R)*a*Nat.ofDigits a ds * hu - u*Nat.ofDigits a ds * ha

private lemma ofDigits_intCast {R : Type*} [Ring R] (a : ℤ) (ds : List ℕ) :
    (↑(Nat.ofDigits a ds) : R) = Nat.ofDigits (a : R) ds := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih => simp [Nat.ofDigits, ih]

private lemma palindrome_expansion {q r k N : ℕ} {a : ℤ}
    (hr : (r : ℤ) = a + q) (ha : a^2 = 1)
    (hlen : (r.digits N).length = 2*k + 1)
    (hpal : (r.digits N).reverse = r.digits N) :
    (q : ℤ)^2 ∣ (N : ℤ) - (1 + (k : ℤ)*a*q) * Nat.ofDigits a (r.digits N) := by
  let R := ZMod (q^2)
  have hu : (q : R)^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have ha' : (a : R)^2 = 1 := by
    simpa only [Int.cast_pow, Int.cast_one] using congrArg (fun i : ℤ => (i : R)) ha
  have hr' : (r : R) = (a : R) + (q : R) := by
    simpa only [Int.cast_add, Int.cast_natCast] using congrArg (fun i : ℤ => (i : R)) hr
  have h := palindrome_first_order ha' hu (List.Palindrome.of_reverse_eq hpal) hlen
  rw [← hr', ← Nat.coe_ofDigits, Nat.ofDigits_digits] at h
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let f : ℤ →+* R := Int.castRingHom R
  change f ((N : ℤ) - (1 + (k : ℤ)*a*q) * Nat.ofDigits a (r.digits N)) = 0
  rw [map_sub, map_mul, map_add, map_one, map_mul, map_mul]
  simp only [f, Int.coe_castRingHom, Int.cast_natCast, ofDigits_intCast]
  exact sub_eq_zero.mpr h

private lemma digit_eval_one_bounds {ds : List ℕ} {M : ℕ} (h : ∀ d ∈ ds, d ≤ M) :
    0 ≤ Nat.ofDigits (1 : ℤ) ds ∧ Nat.ofDigits (1 : ℤ) ds ≤ (ds.length : ℤ)*M := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih =>
    have hd : (d : ℤ) ≤ M := by exact_mod_cast h d (by simp)
    have hd0 : (0 : ℤ) ≤ d := by positivity
    obtain ⟨hl, hh⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [Nat.ofDigits_one_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    omega

private lemma digit_eval_neg_one_bounds {ds : List ℕ} {M k : ℕ}
    (hlen : ds.length = 2*k + 1) (h : ∀ d ∈ ds, d ≤ M) :
    -(k : ℤ)*M ≤ Nat.ofDigits (-1 : ℤ) ds ∧
      Nat.ofDigits (-1 : ℤ) ds ≤ ((k : ℤ)+1)*M := by
  induction k generalizing ds with
  | zero =>
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hlen)
    have hd : (d : ℤ) ≤ M := by exact_mod_cast h d (by simp)
    simp [Nat.ofDigits, hd]
  | succ k ih =>
    match ds with
    | [] => simp at hlen
    | [a] => simp at hlen
    | a :: d :: ds =>
      have hlen' : ds.length = 2*k + 1 := by simp at hlen; omega
      have ha : (a : ℤ) ≤ M := by exact_mod_cast h a (by simp)
      have hd : (d : ℤ) ≤ M := by exact_mod_cast h d (by simp)
      have ha0 : (0 : ℤ) ≤ a := by positivity
      have hd0 : (0 : ℤ) ≤ d := by positivity
      obtain ⟨hl, hh⟩ := ih hlen' (fun c hc => h c
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
      simp only [Nat.ofDigits, neg_one_mul, Nat.cast_succ, neg_add, add_mul, one_mul] at *
      omega

private lemma digit_carry {q N x y k r : ℕ} {a S : ℤ} (hq : 0 < q)
    (hxy : (N : ℤ) = (x : ℤ) + (q : ℤ)*y + (q : ℤ)^2*r)
    (h : (q : ℤ)^2 ∣ (N : ℤ) - (1 + (k : ℤ)*a*q) * S) :
    ∃ t : ℤ, S = (x : ℤ) + (q : ℤ)*t ∧
      (q : ℤ) ∣ (y : ℤ) - ((k : ℤ)*a*x + t) := by
  obtain ⟨s, hs⟩ := h
  let t : ℤ := (y : ℤ) - (k : ℤ)*a*S + (q : ℤ)*(r - s)
  have ht : S = (x : ℤ) + (q : ℤ)*t := by
    dsimp [t]
    linear_combination hxy - hs
  refine ⟨t, ht, (k : ℤ)*a*t + s - r, ?_⟩
  apply mul_left_cancel₀ (a := (q : ℤ)) (by exact_mod_cast hq.ne')
  rw [ht] at hs
  linear_combination hs - hxy

private lemma carry_bounds {S x q t lo hi : ℤ} (hq : 0 < q) (hx0 : 0 < x) (hx : x < q)
    (hS : S = x + q*t) (hlo : q*lo ≤ S) (hhi : S ≤ q*(hi + 1)) :
    lo ≤ t ∧ t ≤ hi := by
  constructor
  · by_contra! h
    have hm := mul_le_mul_of_nonneg_left (show t ≤ lo - 1 by omega) hq.le
    rw [mul_sub, mul_one] at hm
    omega
  · by_contra! h
    have hm := mul_le_mul_of_nonneg_left (show hi+1 ≤ t by omega) hq.le
    omega

/-- Subtracting the two carry congruences gives the index of the interior leading digit. -/
private lemma interior_index {N b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (len_minus : (b.digits N).length = 2*k + 1)
    (pal_minus : (b.digits N).reverse = b.digits N)
    (len_plus : ((b+2).digits N).length = 2*k + 1)
    (pal_plus : ((b+2).digits N).reverse = (b+2).digits N)
    (hx0 : 0 < N % (b+1))
    (hlow : N % (b+1)^2 = N % (b+1) + (b+1)*(N / (b+1) % (b+1))) :
    let q := b+1
    let x := N % q
    let y := N / q % q
    ∃ j t : ℕ, 0 < j ∧ t ≤ 2*k ∧ y = (k*x+t) % q ∧
      2*k*x ≤ q*j + k ∧ q*j ≤ 2*k*x + 3*k := by
  intro q x y
  have hq : 0 < q := by dsimp [q]; omega
  have hqi : (0 : ℤ) < q := by exact_mod_cast hq
  have hx0i : (0 : ℤ) < x := by exact_mod_cast hx0
  have hxi : (x : ℤ) < q := by exact_mod_cast Nat.mod_lt N hq
  have hxy : (N : ℤ) = (x : ℤ) + (q : ℤ)*y + (q : ℤ)^2*(N / q^2 : ℕ) := by
    have h := Nat.mod_add_div N (q^2)
    change N % q^2 = x + q*y at hlow
    rw [hlow] at h
    exact_mod_cast h.symm
  have hbminus : (b : ℤ) = -1 + (q : ℤ) := by dsimp [q]; omega
  have hbplus : ((b+2 : ℕ) : ℤ) = 1 + (q : ℤ) := by dsimp [q]; omega
  obtain ⟨t, hSt, hdt⟩ := digit_carry hq hxy
    (palindrome_expansion hbplus (by norm_num) len_plus pal_plus)
  obtain ⟨u, hSu, hdu⟩ := digit_carry hq hxy
    (palindrome_expansion hbminus (by norm_num) len_minus pal_minus)
  have hdplus : ∀ d ∈ (b+2).digits N, d ≤ q := by
    intro d hd
    have := Nat.digits_lt_base (by omega : 1 < b+2) hd
    dsimp [q]
    omega
  have hdminus : ∀ d ∈ b.digits N, d ≤ q := by
    intro d hd
    have := Nat.digits_lt_base (by omega : 1 < b) hd
    dsimp [q]
    omega
  have hsplus := digit_eval_one_bounds hdplus
  rw [len_plus] at hsplus
  push_cast at hsplus
  have ht := carry_bounds (lo := 0) (hi := 2*(k : ℤ)) hqi hx0i hxi hSt
    (by simpa using hsplus.1) (by simpa only [mul_comm] using hsplus.2)
  have hsminus := digit_eval_neg_one_bounds len_minus hdminus
  have hu := carry_bounds (lo := -(k : ℤ)) (hi := (k : ℤ)) hqi hx0i hxi hSu
    (by simpa only [mul_comm] using hsminus.1) (by simpa only [mul_comm] using hsminus.2)
  have hd : (q : ℤ) ∣ 2*(k : ℤ)*x + t - u := by
    have he : ((y : ℤ) - ((k : ℤ)*(-1)*x + u)) - ((y : ℤ) - ((k : ℤ)*1*x + t)) =
        2*(k : ℤ)*x + t - u := by ring
    rw [← he]
    exact dvd_sub hdu hdt
  obtain ⟨j, hj⟩ := hd
  have hki : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ x by omega) hki.le
  have hji : 0 < (q : ℤ)*j := by nlinarith only [hj, ht.1, hu.2, hm, hki]
  have hj0 := pos_of_mul_pos_right hji hqi.le
  lift t to ℕ using ht.1
  lift j to ℕ using hj0.le
  refine ⟨j, t, by exact_mod_cast hj0, by exact_mod_cast ht.2, ?_, ?_, ?_⟩
  · have hmod : (k : ℤ)*(x : ℤ) + t ≡ (y : ℤ) [ZMOD (q : ℤ)] :=
      Int.modEq_iff_dvd.mpr (by simpa only [mul_one] using hdt)
    have hmodN : k*x+t ≡ y [MOD q] :=
      Int.natCast_modEq_iff.mp (by simpa only [Nat.cast_add, Nat.cast_mul] using hmod)
    have hy : y < q := Nat.mod_lt _ hq
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hy] using hmodN.symm
  · exact_mod_cast (show 2*(k : ℤ)*x ≤ (q : ℤ)*j + k by
      linarith only [hj, ht.1, hu.2])
  · exact_mod_cast (show (q : ℤ)*j ≤ 2*(k : ℤ)*x + 3*(k : ℤ) by
      linarith only [hj, ht.2, hu.1])

private lemma leading_choices {q k x j : ℕ} (hk : 0 < k) (hx : x < q)
    (hlo : 2*k*x ≤ q*j+k) (hhi : q*j ≤ 2*k*x+3*k) :
    q*j ≤ 2*k*q+k ∧ ∃ e ≤ 2, x = (q*j+k)/(2*k)-e := by
  have hmul := Nat.mul_le_mul_left (2*k) (show x+1 ≤ q by omega)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have hp : 0 < 2*k := by omega
  have hl := (Nat.le_div_iff_mul_le hp).mpr (show x*(2*k) ≤ q*j+k by
    rwa [Nat.mul_comm x])
  have hh : (q*j+k)/(2*k) < x+3 := (Nat.div_lt_iff_lt_mul hp).mpr (by
    calc
      q*j+k ≤ 2*k*x+4*k := by omega
      _ < (x+3)*(2*k) := by nlinarith only [hk])
  refine ⟨by omega, (q*j+k)/(2*k)-x, by omega, by omega⟩

-- The adjacent-power estimates are from @PanoramicaSystems (mo-268590.R2).
private lemma adjacent_power_upper (q n : ℕ) :
    (q+1)^(n+1) ≤ q^(n+1) + (n+1)*(q+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_left q ih
    simp only [Nat.pow_succ] at *
    grind

private lemma adjacent_power_ratio (q p : ℕ) (hq : 3*p ≤ q) :
    2*(q+1)^p ≤ 3*q^p := by
  cases p with
  | zero => simp
  | succ n =>
    have hd := adjacent_power_upper q n
    have hm := Nat.mul_le_mul_left (3*(q+1)) hd
    have ht := Nat.mul_le_mul_right ((q+1)^(n+1)) (show 3*(n+1) ≤ q+1 by omega)
    apply Nat.le_of_mul_le_mul_left (c := q+1) _ (by omega)
    simp only [Nat.pow_succ] at *
    grind

/-- Transfer a middle prefix to a neighbor. The neighbor can gain at most d
    units of its prefix between the left endpoint and the actual number. -/
private lemma prefix_window {N M D a d : ℕ}
    (hm : 0 < M) (hd : 0 < D) (hw : M ≤ d*D) (htop : N / M = a) :
    ∃ e ≤ d, N / D = a*M / D + e := by
  have lo : a*M ≤ N := by rw [← htop]; exact Nat.div_mul_le_self N M
  have hi : N < (a+1)*M :=
    (Nat.div_lt_iff_lt_mul hm).mp (by omega)
  have le₁ : a*M / D ≤ N / D := Nat.div_le_div_right lo
  have hi₁ : a*M < (a*M / D + 1)*D :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hi₂ : N / D < a*M / D + d + 1 := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    simp only [Nat.add_mul, Nat.one_mul] at hi hi₁ ⊢
    omega
  exact ⟨N / D - a*M / D, by omega, by omega⟩

/-- The reversed suffix forced by a known two-digit prefix. -/
private lemma reverse_prefix {q A x y : ℕ} (hy : y < q) (hA : A = q*x+y) :
    x + q*y = A/q + q*(A%q) := by
  have hq : 0 < q := by omega
  have lo : x ≤ A/q := (Nat.le_div_iff_mul_le hq).mpr (by
    rw [Nat.mul_comm x q]
    omega)
  have hi : A/q < x+1 := (Nat.div_lt_iff_lt_mul hq).mpr (by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm x q]
    omega)
  have he : A/q = x := by omega
  have hs := Nat.mod_add_div A q
  rw [he] at hs
  have hr : A%q = y := by omega
  rw [he, hr]
/-- Combine three prescribed residues. The two outside squares need not be coprime. -/
private lemma combine_crt {a b c x y z N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (co : a.Coprime b) (hx : N ≡ x [MOD a]) (hy : N ≡ y [MOD b]) (hz : N ≡ z [MOD c]) :
    let R : ℕ := (Nat.chineseRemainder co x y).val
    ∃ r w : ℕ, r < Nat.lcm (a*b) c ∧ r ≡ R [MOD a*b] ∧ r ≡ z [MOD c] ∧
      N = r + Nat.lcm (a*b) c * w := by
  intro R
  have hab : N ≡ R [MOD a*b] := Nat.chineseRemainder_modEq_unique co hx hy
  have h : R ≡ z [MOD Nat.gcd (a*b) c] :=
    (hab.symm.of_dvd (Nat.gcd_dvd_left _ _)).trans (hz.of_dvd (Nat.gcd_dvd_right _ _))
  let X := Nat.chineseRemainder' h
  have hh : N ≡ X.val [MOD Nat.lcm (a*b) c] :=
    Nat.mod_lcm (hab.trans X.property.1.symm) (hz.trans X.property.2.symm)
  have hlt : X.val < Nat.lcm (a*b) c :=
    Nat.chineseRemainder'_lt_lcm h (Nat.mul_pos ha hb).ne' hc.ne'
  have hrem : N % Nat.lcm (a*b) c = X.val := Eq.trans hh (Nat.mod_eq_of_lt hlt)
  refine ⟨X.val, N / Nat.lcm (a*b) c, hlt, X.property.1, X.property.2, ?_⟩
  rw [← hrem, Nat.mod_add_div]

/-- Above 6k the interval cut out by the middle prefix spans at most two
    steps of the lower-base prefix. Below this threshold use integer division. -/
private lemma window_width {b k : ℕ} (hb : 2 ≤ b) :
    let p : ℕ := 2*k-1
    let d : ℕ := if 6*k ≤ b then 2 else (b+1)^p / b^p + 1
    (b+1)^p ≤ d*b^p := by
  intro p d
  dsimp only [d]
  split
  · have h := adjacent_power_ratio b p (by dsimp [p]; omega)
    omega
  · have hp : 0 < b^p := Nat.pow_pos (by omega)
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _) |>.le

theorem squares (b : ℕ) : (b^2).Coprime ((b+1)^2) :=
  ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right b)).pow_left 2).pow_right 2

/-- The constraints on the residue pick at most one progression. -/
theorem residue_unique {a c R z r s : ℕ}
    (hr : r < Nat.lcm a c) (hr₁ : r ≡ R [MOD a]) (hr₂ : r ≡ z [MOD c])
    (hs : s < Nat.lcm a c) (hs₁ : s ≡ R [MOD a]) (hs₂ : s ≡ z [MOD c]) :
    r = s :=
  (Nat.mod_lcm (hr₁.trans hs₁.symm) (hr₂.trans hs₂.symm)).eq_of_lt_of_lt hr hs

/-- Every witness occurs on one of the explicit progressions below. -/
theorem necessary {N b k : ℕ} (hb : 2 ≤ b) (hk : 4 ≤ k)
    (pal : ∀ i < 3, IsPalindromeWithDigits (b + i) (2*k+1) N) :
    let B : ℕ := b+1
    let C : ℕ := b+2
    let p : ℕ := 2*k-1
    let d : ℕ := if 6*k ≤ b then 2 else B^p / b^p + 1
    ∃ j e t u v : ℕ, 0 < j ∧ j < 2*k ∧ e ≤ 2 ∧ t ≤ 2*k ∧ u ≤ d ∧ v ≤ 1 ∧
    let x : ℕ := (B*j+k)/(2*k)-e
    let y : ℕ := (k*x+t)%B
    let L : ℕ := (B*x+y)*B^p
    let A : ℕ := L/b^p+u
    let D : ℕ := L/C^p+v
    let R : ℕ := (Nat.chineseRemainder (squares b) (A/b+b*(A%b)) (x+B*y)).val
    ∃ r w : ℕ, r < Nat.lcm (b^2*B^2) (C^2) ∧
    r ≡ R [MOD b^2*B^2] ∧ r ≡ D/C+C*(D%C) [MOD C^2] ∧
    N = r + Nat.lcm (b^2*B^2) (C^2)*w ∧
    (C^(2*k) ≤ N ∧ N < b^(2*k+1)) ∧ 0 < x ∧ x < b ∧
    N/b^p = A ∧ N/B^p = B*x+y ∧ N/C^p = D := by
  intro B C p d
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hC : 2 ≤ C := by dsimp [C]; omega
  have hp : 0 < 2*k := by omega
  have pa : IsPalindromeWithDigits b (2*k+1) N := pal 0 (by decide)
  have pm : IsPalindromeWithDigits B (2*k+1) N := pal 1 (by decide)
  have pc : IsPalindromeWithDigits C (2*k+1) N := pal 2 (by decide)
  obtain ⟨_, _, topA, lowA⟩ := palindrome_ends hb hp pa.1 pa.2
  obtain ⟨posB, leadB, topB, lowB⟩ := palindrome_ends hB hp pm.1 pm.2
  obtain ⟨_, _, topC, lowC⟩ := palindrome_ends hC hp pc.1 pc.2
  obtain ⟨j, t, j0, ht, yt, jlo, jhi⟩ :=
    interior_index hb (by omega : 2 ≤ k) pa.1 pa.2 pc.1 pc.2 posB lowB
  obtain ⟨_, e, he, xe⟩ := leading_choices (by omega : 0 < k)
    (Nat.mod_lt N (by omega : 0 < B)) jlo jhi
  have lo : C^(2*k) ≤ N :=
    (Nat.lt_digits_length_iff (by omega : 1 < C) N).mp (by rw [pc.1]; omega)
  have hi : N < b^(2*k+1) := (Nat.digits_length_le_iff (by omega : 1 < b) N).mp pa.1.le
  have hxb : N % B < b := by
    rw [← leadB, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < B))]
    rw [pow_succ, Nat.mul_comm] at hi
    exact hi.trans_le (Nat.mul_le_mul_left b (Nat.pow_le_pow_left (show b ≤ B by dsimp [B]; omega) _))
  have jlt : j < 2*k := by
    change B*j ≤ 2*k*(N%B)+3*k at jhi
    have hx : N%B + 2 ≤ B := by change N % B + 2 ≤ b + 1; omega
    have heq := Nat.mul_le_mul_left (2*k) hx
    rw [Nat.mul_add] at heq
    by_contra! hj
    have hh := Nat.mul_le_mul_left B hj
    rw [Nat.mul_comm B (2*k)] at hh
    omega
  let x : ℕ := (B*j+k)/(2*k)-e
  let y : ℕ := (k*x+t)%B
  have hx : x = N%B := xe.symm
  have hy : y = N/B%B := by dsimp only [y]; rw [hx, ← yt]
  have mid : N/B^p = B*x+y := by rw [hx, hy]; exact topB
  have hpA : 0 < b^p := Nat.pow_pos (by omega)
  have hpB : 0 < B^p := Nat.pow_pos (by omega)
  have hpC : 0 < C^p := Nat.pow_pos (by omega)
  obtain ⟨u, hu, hu'⟩ := prefix_window hpB hpA (window_width (k:=k) hb) mid
  have hw : B^p ≤ 1*C^p := by
    rw [Nat.one_mul]; exact Nat.pow_le_pow_left (by dsimp [B,C]; omega) _
  obtain ⟨v, hv, hv'⟩ := prefix_window hpB hpC hw mid
  refine ⟨j,e,t,u,v,j0,jlt,he,ht,hu,hv,?_⟩
  intro x' y' L A D R
  have hA : A = b*(N%b)+N/b%b := hu'.symm.trans topA
  have hD : D = C*(N%C)+N/C%C := hv'.symm.trans topC
  have ra : N ≡ A/b+b*(A%b) [MOD b^2] := by
    rw [← reverse_prefix (Nat.mod_lt _ (by omega : 0 < b)) hA, ← lowA]
    exact (Nat.mod_modEq _ _).symm
  have rm : N ≡ x+B*y [MOD B^2] := by
    rw [hx,hy,← lowB]; exact (Nat.mod_modEq _ _).symm
  have rc : N ≡ D/C+C*(D%C) [MOD C^2] := by
    rw [← reverse_prefix (Nat.mod_lt _ (by omega : 0 < C)) hD, ← lowC]
    exact (Nat.mod_modEq _ _).symm
  obtain ⟨r,w,hr,hr1,hr2,eq⟩ := combine_crt
     (Nat.pow_pos (by omega : 0 < b)) (Nat.pow_pos (by omega : 0 < B)) (Nat.pow_pos (by omega : 0 < C)) (squares b) ra rm rc
  exact ⟨r,w,hr,hr1,hr2,eq,⟨lo,hi⟩,(show 0 < x by rw [hx]; exact posB),(show x < b by rw [hx]; exact hxb),hu',mid,hv'⟩

/-- With both end pairs fixed it suffices to inspect the remaining digits. -/
theorem inner_palindrome {q N k : ℕ} (hk : 4 ≤ k) (h : IsPalindromeWithDigits q (2*k+1) N) :
    let inner := ((q.digits N).drop 2).take (2*k-3)
    inner.reverse = inner := by
  dsimp only
  rw [List.reverse_take, List.length_drop, List.reverse_drop, h.2, h.1,
    show 2*k+1-2-(2*k-3) = 2 by omega, List.drop_take,
    show 2*k+1-2-2 = 2*k-3 by omega]

/-- Lengths 9, 11 and 13. -/
def H1 : Prop :=
  ∀ k b : ℕ, 4 ≤ k → k ≤ 6 → 2 ≤ b →
    let B : ℕ := b+1
    let C : ℕ := b+2
    let p : ℕ := 2*k-1
    let d : ℕ := if 6*k ≤ b then 2 else B^p / b^p + 1
    ∀ j e t u v : ℕ, 0 < j → j < 2*k → e ≤ 2 → t ≤ 2*k → u ≤ d → v ≤ 1 →
    let x : ℕ := (B*j+k)/(2*k)-e
    let y : ℕ := (k*x+t)%B
    let L : ℕ := (B*x+y)*B^p
    let A : ℕ := L/b^p+u
    let D : ℕ := L/C^p+v
    let R : ℕ := (Nat.chineseRemainder (squares b) (A/b+b*(A%b)) (x+B*y)).val
    ∀ r w : ℕ, r < Nat.lcm (b^2*B^2) (C^2) →
    r ≡ R [MOD b^2*B^2] → r ≡ D/C+C*(D%C) [MOD C^2] →
    let N := r + Nat.lcm (b^2*B^2) (C^2)*w
    (C^(2*k) ≤ N ∧ N < b^(2*k+1)) → 0 < x → x < b →
    N/b^p = A → N/B^p = B*x+y → N/C^p = D →
    ¬ ∀ i < 3,
      let inner := (((b+i).digits N).drop 2).take (2*k-3)
      inner.reverse = inner

/-- Length 15 below the cutoff, a finite search. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → b < 9834 →
    let k : ℕ := 7
    let B : ℕ := b+1
    let C : ℕ := b+2
    let p : ℕ := 2*k-1
    let d : ℕ := if 6*k ≤ b then 2 else B^p / b^p + 1
    ∀ j e t u v : ℕ, 0 < j → j < 2*k → e ≤ 2 → t ≤ 2*k → u ≤ d → v ≤ 1 →
    let x : ℕ := (B*j+k)/(2*k)-e
    let y : ℕ := (k*x+t)%B
    let L : ℕ := (B*x+y)*B^p
    let A : ℕ := L/b^p+u
    let D : ℕ := L/C^p+v
    let R : ℕ := (Nat.chineseRemainder (squares b) (A/b+b*(A%b)) (x+B*y)).val
    ∀ r w : ℕ, r < Nat.lcm (b^2*B^2) (C^2) →
    r ≡ R [MOD b^2*B^2] → r ≡ D/C+C*(D%C) [MOD C^2] →
    let N := r + Nat.lcm (b^2*B^2) (C^2)*w
    (C^(2*k) ≤ N ∧ N < b^(2*k+1)) → 0 < x → x < b →
    N/b^p = A → N/B^p = B*x+y → N/C^p = D →
    ¬ ∀ i < 3,
      let inner := (((b+i).digits N).drop 2).take (2*k-3)
      inner.reverse = inner

/-- Length 15 at or above the cutoff. -/
def H3 : Prop :=
  ∀ b : ℕ, 9834 ≤ b →
    let k : ℕ := 7
    let B : ℕ := b+1
    let C : ℕ := b+2
    let p : ℕ := 2*k-1
    let d : ℕ := if 6*k ≤ b then 2 else B^p / b^p + 1
    ∀ j e t u v : ℕ, 0 < j → j < 2*k → e ≤ 2 → t ≤ 2*k → u ≤ d → v ≤ 1 →
    let x : ℕ := (B*j+k)/(2*k)-e
    let y : ℕ := (k*x+t)%B
    let L : ℕ := (B*x+y)*B^p
    let A : ℕ := L/b^p+u
    let D : ℕ := L/C^p+v
    let R : ℕ := (Nat.chineseRemainder (squares b) (A/b+b*(A%b)) (x+B*y)).val
    ∀ r w : ℕ, r < Nat.lcm (b^2*B^2) (C^2) →
    r ≡ R [MOD b^2*B^2] → r ≡ D/C+C*(D%C) [MOD C^2] →
    let N := r + Nat.lcm (b^2*B^2) (C^2)*w
    (C^(2*k) ≤ N ∧ N < b^(2*k+1)) → 0 < x → x < b →
    N/b^p = A → N/B^p = B*x+y → N/C^p = D →
    ¬ ∀ i < 3,
      let inner := (((b+i).digits N).drop 2).take (2*k-3)
      inner.reverse = inner

/-- Lengths 17 and above. -/
def H4 : Prop :=
  ∀ k b : ℕ, 8 ≤ k → 2 ≤ b →
    let B : ℕ := b+1
    let C : ℕ := b+2
    let p : ℕ := 2*k-1
    let d : ℕ := if 6*k ≤ b then 2 else B^p / b^p + 1
    ∀ j e t u v : ℕ, 0 < j → j < 2*k → e ≤ 2 → t ≤ 2*k → u ≤ d → v ≤ 1 →
    let x : ℕ := (B*j+k)/(2*k)-e
    let y : ℕ := (k*x+t)%B
    let L : ℕ := (B*x+y)*B^p
    let A : ℕ := L/b^p+u
    let D : ℕ := L/C^p+v
    let R : ℕ := (Nat.chineseRemainder (squares b) (A/b+b*(A%b)) (x+B*y)).val
    ∀ r w : ℕ, r < Nat.lcm (b^2*B^2) (C^2) →
    r ≡ R [MOD b^2*B^2] → r ≡ D/C+C*(D%C) [MOD C^2] →
    let N := r + Nat.lcm (b^2*B^2) (C^2)*w
    (C^(2*k) ≤ N ∧ N < b^(2*k+1)) → 0 < x → x < b →
    N/b^p = A → N/B^p = B*x+y → N/C^p = D →
    ¬ ∀ i < 3,
      let inner := (((b+i).digits N).drop 2).take (2*k-3)
      inner.reverse = inner


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a323742.main := by
  intro h1 h2 h3 h4 k hk
  rintro ⟨N,b,hb,pal⟩
  obtain ⟨j,e,t,u,v,hj,hjk,he,ht,hu,hv,r,w,hr,hr1,hr2,eq,limits,hx,hxb,ha,hm,hc⟩ :=
    necessary hb hk pal
  have inside := fun i hi => inner_palindrome hk (pal i hi)
  subst N
  by_cases mid : k = 7
  · subst k
    rcases lt_or_ge b 9834 with small | large
    · exact h2 b hb small j e t u v hj hjk he ht hu hv r w hr hr1 hr2
        limits hx hxb ha hm hc inside
    · exact h3 b large j e t u v hj hjk he ht hu hv r w hr hr1 hr2
        limits hx hxb ha hm hc inside
  · rcases le_or_gt k 6 with short | long
    · exact h1 k b hk short hb j e t u v hj hjk he ht hu hv r w hr hr1 hr2
        limits hx hxb ha hm hc inside
    · exact h4 k b (by omega) hb j e t u v hj hjk he ht hu hv r w hr hr1 hr2
        limits hx hxb ha hm hc inside
end OMA.R_oeis_a323742_R1
