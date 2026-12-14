import OMAStatements.S_mo_406342
import Mathlib

open OMA.S_mo_406342

namespace OMA.KummerProof

private def branches (m : ℕ) (l : List ℤ) :=
  l.filter (fun k => decide (¬ m ∣ k.natAbs))

private theorem mem_branches {m : ℕ} {l : List ℤ} {k : ℤ} :
    k ∈ branches m l ↔ k ∈ l ∧ ¬ m ∣ k.natAbs := by
  simp [branches]

private theorem branches_sum {m : ℕ} (l : List ℤ) :
    (m : ℤ) ∣ l.sum - (branches m l).sum := by
  induction l with
  | nil => simp [branches]
  | cons k l ih =>
    by_cases h : m ∣ k.natAbs
    · simp [branches, h, List.sum_cons] at ih ⊢
      rw [show k + l.sum - (List.filter (fun k => !decide (m ∣ k.natAbs)) l).sum =
        k + (l.sum - (List.filter (fun k => !decide (m ∣ k.natAbs)) l).sum) by ring]
      exact dvd_add (Int.natCast_dvd.mpr h) ih
    · simpa [branches, List.filter_cons, h, List.sum_cons] using ih

private theorem branches_ram (m : ℕ) (l : List ℤ) :
    ((branches m l).map (ramContrib m)).sum = (l.map (ramContrib m)).sum := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    by_cases h : m ∣ k.natAbs
    · simpa [branches, List.filter_cons, h, ramContrib, Nat.gcd_eq_left h] using ih
    · simpa [branches, List.filter_cons, h, List.map_cons, List.sum_cons] using
        congrArg (ramContrib m k + ·) ih

private theorem dvd_fold {d g : ℕ} (l : List ℤ) (hg : d ∣ g)
    (hl : ∀ k ∈ l, d ∣ k.natAbs) :
    d ∣ l.foldl (fun g k => Nat.gcd g k.natAbs) g := by
  induction l generalizing g with
  | nil => exact hg
  | cons k l ih =>
    exact ih (Nat.dvd_gcd hg (hl k (by simp))) (fun j hj => hl j (by simp [hj]))

private theorem gcd_bound {m : ℕ} {k : ℤ} (hm : 0 < m) (hk : ¬ m ∣ k.natAbs) :
    Nat.gcd m k.natAbs ≤ m ∧ 2 * Nat.gcd m k.natAbs ≤ m := by
  have hd := Nat.gcd_dvd_left m k.natAbs
  have hne : Nat.gcd m k.natAbs ≠ m := fun e => hk (e ▸ Nat.gcd_dvd_right m k.natAbs)
  refine ⟨Nat.le_of_dvd hm hd, ?_⟩
  obtain ⟨q, hq⟩ := hd
  have hq' : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> simp at hq <;> omega
  nlinarith

private theorem sum_bound {m : ℕ} (hm : 0 < m) (l : List ℤ)
    (hl : ∀ k ∈ l, ¬ m ∣ k.natAbs) :
    m * l.length ≤ 2 * (l.map (ramContrib m)).sum := by
  induction l with
  | nil => simp
  | cons k l ih =>
    obtain ⟨h₁, h₂⟩ := gcd_bound hm (hl k (by simp))
    specialize ih (fun j hj => hl j (by simp [hj]))
    simp only [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons, ramContrib] at ih ⊢
    omega

private theorem third_dvd {m d : ℕ} {a b c : ℤ}
    (hm : d ∣ m) (h : (m : ℤ) ∣ a + b + c)
    (ha : d ∣ a.natAbs) (hb : d ∣ b.natAbs) : d ∣ c.natAbs := by
  apply Int.natCast_dvd.mp
  have hs := dvd_trans (Int.natCast_dvd_natCast.mpr hm) h
  simpa only [add_sub_cancel_left] using
    dvd_sub hs (dvd_add (Int.natCast_dvd.mpr ha) (Int.natCast_dvd.mpr hb))

private theorem pair_coprime {m : ℕ} {a b c : ℤ}
    (h : (m : ℤ) ∣ a + b + c)
    (hp : ∀ d : ℕ, d ∣ m → d ∣ a.natAbs → d ∣ b.natAbs → d ∣ c.natAbs → d = 1) :
    Nat.Coprime (Nat.gcd m a.natAbs) (Nat.gcd m b.natAbs) := by
  let d := Nat.gcd (Nat.gcd m a.natAbs) (Nat.gcd m b.natAbs)
  have h₁ : d ∣ Nat.gcd m a.natAbs := Nat.gcd_dvd_left _ _
  have h₂ : d ∣ Nat.gcd m b.natAbs := Nat.gcd_dvd_right _ _
  have hd := dvd_trans h₁ (Nat.gcd_dvd_left m a.natAbs)
  have ha := dvd_trans h₁ (Nat.gcd_dvd_right m a.natAbs)
  have hb := dvd_trans h₂ (Nat.gcd_dvd_right m b.natAbs)
  exact hp d hd ha hb (third_dvd hd h ha hb)

private theorem small_factor {m a b c : ℕ} (hm : 2 < m)
    (ha : a ∣ m) (hab : Nat.Coprime a b) (hac : Nat.Coprime a c)
    (hbc : Nat.Coprime b c) (hb : b ∣ m) (hc : c ∣ m) (ha' : 2 * a ≤ m) (h : m < 3 * a) :
    a + b + c ≤ m := by
  obtain ⟨q, hq⟩ := ha
  have hq' : q < 3 := by
    by_contra! h'
    nlinarith
  have hbq : b ∣ q := hab.symm.dvd_of_dvd_mul_left (hq ▸ hb)
  have hcq : c ∣ q := hac.symm.dvd_of_dvd_mul_left (hq ▸ hc)
  have hbcq := hbc.mul_dvd_of_dvd_of_dvd hbq hcq
  have hqpos : 0 < q := by
    by_contra! hn
    simp [show q = 0 by omega] at hq
    omega
  have hb' := Nat.le_of_dvd hqpos hbq
  have hc' := Nat.le_of_dvd hqpos hcq
  have hbc' := Nat.le_of_dvd hqpos hbcq
  interval_cases q
  · simp at hq
    omega
  · by_cases h' : a = 2
    · subst a
      have hb₁ : b ≠ 2 := by rintro rfl; simp [Nat.Coprime] at hab
      have hc₁ : c ≠ 2 := by rintro rfl; simp [Nat.Coprime] at hac
      omega
    · have h' : 3 ≤ a := by omega
      nlinarith

private theorem triple_bound {m a b c : ℕ} (hm : 2 < m)
    (ha : a ∣ m) (hb : b ∣ m) (hc : c ∣ m)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    (ha' : 2 * a ≤ m) (hb' : 2 * b ≤ m) (hc' : 2 * c ≤ m) :
    a + b + c ≤ m := by
  by_cases h₁ : m < 3 * a
  · exact small_factor hm ha hab hac hbc hb hc ha' h₁
  by_cases h₂ : m < 3 * b
  · have := small_factor hm hb hab.symm hbc hac ha hc hb' h₂
    omega
  by_cases h₃ : m < 3 * c
  · have := small_factor hm hc hac.symm hbc.symm hab ha hb hc' h₃
    omega
  omega

private theorem list_class (m : ℕ) (l : List ℤ) (hm : 0 < m)
    (hs : (m : ℤ) ∣ l.sum) (hb : ∀ k ∈ l, ¬ m ∣ k.natAbs)
    (hp : ∀ d : ℕ, d ∣ m → (∀ k ∈ l, d ∣ k.natAbs) → d = 1) :
    let g : ℤ := 2 - 2 * (m : ℤ) + ((l.map (ramContrib m)).sum : ℤ)
    0 ≤ g ∧ l.length ≠ 1 ∧ (g = 0 ↔ l.length ≤ 2) := by
  dsimp only
  by_cases hlen : 4 ≤ l.length
  · have h := sum_bound hm l hb
    have hh : m * 4 ≤ m * l.length := Nat.mul_le_mul_left m hlen
    omega
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, l⟩⟩⟩⟩
  · have h := hp m (dvd_refl m) (by simp)
    simp [h]
  · have ha := hb a (by simp)
    exact (ha (Int.natCast_dvd.mp (by simpa using hs))).elim
  · have hs' : (m : ℤ) ∣ a + b := by simpa using hs
    have hg (x y : ℤ) (s : (m : ℤ) ∣ x + y)
        (hp' : ∀ d : ℕ, d ∣ m → d ∣ x.natAbs → d ∣ y.natAbs → d = 1) :
        Nat.gcd m x.natAbs = 1 := by
      have hd := Nat.gcd_dvd_left m x.natAbs
      have hx := Nat.gcd_dvd_right m x.natAbs
      exact hp' _ hd hx (third_dvd (a := x) (b := 0) hd (by simpa using s) hx (by simp))
    have hp' : ∀ d : ℕ, d ∣ m → d ∣ a.natAbs → d ∣ b.natAbs → d = 1 := by
      simpa using hp
    have hag := hg a b hs' hp'
    have hbg := hg b a (by rwa [add_comm]) (fun d hd h₁ h₂ => hp' d hd h₂ h₁)
    simp [ramContrib, hag, hbg]
    omega
  · have hs' : (m : ℤ) ∣ a + b + c := by simpa [add_assoc] using hs
    have ha := hb a (by simp)
    have hb' := hb b (by simp)
    have hc := hb c (by simp)
    have hm' : 2 < m := by
      by_contra! h
      interval_cases m
      · simp at ha
      · have ha' : ¬ (2 : ℤ) ∣ a := by
          exact fun h => ha (Int.natCast_dvd.mp h)
        have hb'' : ¬ (2 : ℤ) ∣ b := by
          exact fun h => hb' (Int.natCast_dvd.mp h)
        have hc' : ¬ (2 : ℤ) ∣ c := by
          exact fun h => hc (Int.natCast_dvd.mp h)
        change (2 : ℤ) ∣ a + b + c at hs'
        omega
    obtain ⟨hal, ha₂⟩ := gcd_bound hm ha
    obtain ⟨hbl, hb₂⟩ := gcd_bound hm hb'
    obtain ⟨hcl, hc₂⟩ := gcd_bound hm hc
    have hp' : ∀ d : ℕ, d ∣ m → d ∣ a.natAbs → d ∣ b.natAbs → d ∣ c.natAbs → d = 1 := by
      simpa using hp
    have hab := pair_coprime hs' hp'
    have hac := pair_coprime (a := a) (b := c) (c := b)
      (by simpa [add_left_comm, add_comm, add_assoc] using hs') (fun d hd h₁ h₂ h₃ => hp' d hd h₁ h₃ h₂)
    have hbc := pair_coprime (a := b) (b := c) (c := a)
      (by simpa [add_left_comm, add_comm, add_assoc] using hs') (fun d hd h₁ h₂ h₃ => hp' d hd h₃ h₁ h₂)
    have h := triple_bound hm' (Nat.gcd_dvd_left m a.natAbs)
      (Nat.gcd_dvd_left m b.natAbs) (Nat.gcd_dvd_left m c.natAbs) hab hac hbc ha₂ hb₂ hc₂
    simp [ramContrib]
    omega
  · simp at hlen

theorem classify (m : ℕ) (ks : List ℤ) (hi : isIrreducibleKummer m ks) :
    0 ≤ twoGenus m ks ∧ branchCount m ks ≠ 1 ∧
      (twoGenus m ks = 0 ↔ branchCount m ks ≤ 2) := by
  let l := -ks.sum :: ks
  have hrs : ((branches m l).map (ramContrib m)).sum = totalRam m ks := by
    rw [branches_ram]
    simp [l, totalRam, Nat.add_comm]
  have hlen : (branches m l).length = branchCount m ks := by
    by_cases h : m ∣ ks.sum.natAbs <;>
      simp [l, branchCount, branches, h, Nat.add_comm]
  have hs : (m : ℤ) ∣ (branches m l).sum := by
    have h := branches_sum (m := m) l
    have hl : l.sum = 0 := by simp [l]
    simpa [hl] using h
  have hp : ∀ d : ℕ, d ∣ m → (∀ k ∈ branches m l, d ∣ k.natAbs) → d = 1 := by
    intro d hd hmem
    have hf := dvd_fold ks hd (fun k hk => by
      by_cases hk' : m ∣ k.natAbs
      · exact dvd_trans hd hk'
      · exact hmem k (mem_branches.mpr ⟨by simp [l, hk], hk'⟩))
    rw [hi.2] at hf
    exact Nat.dvd_one.mp hf
  simpa only [twoGenus, hrs, hlen] using
    list_class m (branches m l) hi.1 hs (fun k hk => (mem_branches.mp hk).2) hp

open Polynomial

private noncomputable def asPoly : List ℚ → ℚ[X]
  | [] => 0
  | a :: l => C a + X * asPoly l

private theorem asPoly_eval (l : List ℚ) (z : ℚ) :
    (asPoly l).eval z = evalPoly l z := by
  induction l with
  | nil => simp [asPoly, evalPoly]
  | cons a l ih => simp [asPoly, evalPoly, ih]

private theorem asPoly_add (p q : List ℚ) :
    asPoly (polyAdd p q) = asPoly p + asPoly q := by
  induction p generalizing q with
  | nil => simp [polyAdd, asPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, asPoly]
    | cons b q =>
      simp only [polyAdd, asPoly, ih, map_add]
      ring

private theorem asPoly_scale (a : ℚ) (p : List ℚ) :
    asPoly (polyScale a p) = C a * asPoly p := by
  induction p with
  | nil => simp [polyScale, asPoly]
  | cons b p ih =>
    simp only [polyScale, asPoly, ih, map_mul]
    ring

private theorem asPoly_mul (p q : List ℚ) :
    asPoly (polyMul p q) = asPoly p * asPoly q := by
  induction p with
  | nil => simp [polyMul, asPoly]
  | cons a p ih =>
    simp only [polyMul, asPoly_add, asPoly_scale, asPoly, map_zero, zero_add, ih]
    ring

private theorem asPoly_pow (p : List ℚ) (n : ℕ) :
    asPoly (polyPow p n) = asPoly p ^ n := by
  induction n with
  | zero => simp [polyPow, asPoly]
  | succ n ih => rw [polyPow, asPoly_mul, ih, pow_succ']

private theorem asPoly_aux (p : List ℚ) (k : ℕ) :
    asPoly (derivPolyAux k p) = C (k : ℚ) * asPoly p + X * derivative (asPoly p) := by
  induction p generalizing k with
  | nil => simp [asPoly, derivPolyAux]
  | cons a p ih =>
    simp only [derivPolyAux, asPoly, ih, map_mul, Nat.cast_add, Nat.cast_one, map_add,
      Polynomial.C_1, derivative_C, derivative_mul, derivative_X,
      zero_add, one_mul]
    ring

private theorem asPoly_deriv (p : List ℚ) :
    asPoly (derivPoly p) = derivative (asPoly p) := by
  cases p with
  | nil => simp [derivPoly, asPoly]
  | cons a p => simp [derivPoly, asPoly_aux, asPoly, derivative_mul]

theorem pole (A B P Q₁ X' : List ℚ) (z₀ : ℚ) (d : ℕ) (hd : 1 ≤ d)
    (hp : evalPoly P z₀ ≠ 0) (hq : evalPoly Q₁ z₀ ≠ 0)
    (h : let Q := polyMul (polyPow [-z₀, 1] d) Q₁
      ∀ z : ℚ,
        evalPoly A z * (evalPoly (derivPoly P) z * evalPoly Q z -
          evalPoly P z * evalPoly (derivPoly Q) z) +
        evalPoly B z * evalPoly P z * evalPoly Q z * evalPoly X' z = 0) :
    evalPoly A z₀ = 0 := by
  cases d with
  | zero => omega
  | succ n =>
    let S : ℚ[X] := X - C z₀
    let a := asPoly A
    let b := asPoly B
    let p := asPoly P
    let q := asPoly Q₁
    let x := asPoly X'
    have hS : asPoly [-z₀, 1] = S := by simp [S, asPoly, sub_eq_add_neg, add_comm]
    have hzero : a * (derivative p * (S ^ (n + 1) * q) -
        p * derivative (S ^ (n + 1) * q)) + b * p * (S ^ (n + 1) * q) * x = 0 := by
      apply Polynomial.funext
      intro z
      dsimp only at h
      simpa only [← asPoly_eval, asPoly_mul, asPoly_pow, asPoly_deriv, hS,
        eval_add, eval_sub, eval_mul, eval_zero, a, b, p, q, x] using h z
    have hder : derivative S = 1 := by simp [S]
    let r := a * (derivative p * (S * q) -
        p * (C ((n : ℚ) + 1) * q + S * derivative q)) + b * p * (S * q) * x
    have hf : S ^ n * r = 0 := calc
      _ = a * (derivative p * (S ^ (n + 1) * q) -
          p * derivative (S ^ (n + 1) * q)) + b * p * (S ^ (n + 1) * q) * x := by
        rw [derivative_mul (f := S ^ (n + 1)), derivative_pow_succ, hder]
        simp only [r, mul_one, Nat.cast_succ, pow_succ, Polynomial.C_eq_natCast, map_add, map_one]
        ring
      _ = 0 := hzero
    have hSn : S ≠ 0 := by simp [S, X_sub_C_ne_zero]
    have hr := (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ hSn)
    have he := congrArg (Polynomial.eval z₀) hr
    have : evalPoly A z₀ * (-(evalPoly P z₀ * (((n : ℚ) + 1) * evalPoly Q₁ z₀))) = 0 := by
      simpa [r, S, a, p, q, asPoly_eval] using he
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_right (neg_ne_zero.mpr (mul_ne_zero hp (mul_ne_zero hn hq)))

theorem coordinates (r₁ r₂ : ℚ) (m d : ℕ) (hr : r₁ ≠ r₂) (hm : 2 ≤ m)
    (hd : 1 ≤ d) (z : ℚ) (hz : z ^ m ≠ 1) :
    (z ≠ 0 → (kummerX r₁ r₂ m z - r₁) / (kummerX r₁ r₂ m z - r₂) = z ^ m) ∧
    (z ^ d = 0 ↔ kummerXDeriv r₁ r₂ m z = 0) := by
  have hz' : z ^ m - 1 ≠ 0 := sub_ne_zero.mpr hz
  constructor
  · intro _
    have h₁ : kummerX r₁ r₂ m z - r₁ = (r₂ - r₁) * z ^ m / (z ^ m - 1) := by
      unfold kummerX
      field_simp
      ring
    have h₂ : kummerX r₁ r₂ m z - r₂ = (r₂ - r₁) / (z ^ m - 1) := by
      unfold kummerX
      field_simp
      ring
    have hr' : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.symm
    rw [h₁, h₂]
    field_simp
  · have hm' : (m : ℚ) ≠ 0 := by positivity
    simp [kummerXDeriv, div_eq_zero_iff, hz', hm', sub_ne_zero.mpr hr, pow_eq_zero_iff,
      show d ≠ 0 by omega, show m - 1 ≠ 0 by omega]

end OMA.KummerProof

theorem OMA.solution : type_of% @OMA.S_mo_406342.main := by
  refine ⟨OMA.KummerProof.classify, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    OMA.KummerProof.coordinates, OMA.KummerProof.pole⟩
  · intro x hx h1
    have ha : 1 - 4 * x ≠ 0 := by
      intro h
      exact hx (by linarith)
    have hb : 1 - x ≠ 0 := by
      intro h
      exact h1 (by linarith)
    have h4 : 4 * x - 1 ≠ 0 := by
      intro h
      exact hx (by linarith)
    have hc := sub_ne_zero.mpr hx
    have he := sub_ne_zero.mpr h1
    field_simp <;> ring
  · unfold isIrreducibleKummer
    decide
  · decide
  · decide
  · intro t ht
    have h := sub_ne_zero.mpr ht
    constructor <;> simp only [ex1X, ex1Y, ex1XDeriv, ex1YDeriv] <;> field_simp <;> ring
  · intro z hz h
    have hd : 1 - 4 * z ^ 3 ≠ 0 := sub_ne_zero.mpr h.symm
    constructor
    · have h₁ : ex1bX z - 1 = 3 * z ^ 3 / (1 - 4 * z ^ 3) := by
        unfold ex1bX
        apply (eq_div_iff hd).2
        rw [sub_mul, div_mul_cancel₀ _ hd]
        ring
      have h₂ : 4 * ex1bX z - 1 = 3 / (1 - 4 * z ^ 3) := by
        unfold ex1bX
        apply (eq_div_iff hd).2
        rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hd]
        ring
      rw [h₁, h₂]
      unfold ex1bY
      generalize 1 - 4 * z ^ 3 = w at hd ⊢
      field_simp <;> ring
    · simp only [ex1bX, ex1bY, ex1bXDeriv, ex1bYDeriv]
      field_simp <;> ring
  · intro z h
    have hd : 1 - 4 * z ^ 3 ≠ 0 := sub_ne_zero.mpr h.symm
    simp [ex1bXDeriv, div_eq_zero_iff, hd]
  · intro x hx h0
    have ha : 1 - 4 * x ≠ 0 := by
      intro h
      exact hx (by linarith)
    have h4 : 4 * x - 1 ≠ 0 := by
      intro h
      exact hx (by linarith)
    have hc := sub_ne_zero.mpr hx
    field_simp <;> ring
  · unfold isIrreducibleKummer
    decide
  · decide
  · decide
  · intro x hx
    constructor <;> simp only [ex2Y, ex2YDeriv] <;> field_simp <;> ring
  · intro x h1 h2
    have ha : 1 - x ≠ 0 := sub_ne_zero.mpr h1.symm
    have hb : x + 1 ≠ 0 := by
      intro h
      exact h2 (by linarith)
    have hc := sub_ne_zero.mpr h1
    field_simp <;> ring
  · unfold isIrreducibleKummer
    decide
  · decide
  · decide
  · intro x y y' hy h₁ h₂
    linear_combination 2 * y' * h₁ - y / 2 * h₂
