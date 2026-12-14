/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @mjkang-estrella (upstream commit da1456e49dce5afa4b75d579d7a59864ba392a23).
Proof from @bufoproover (PR #188600, commit 48b95ef1a5816fb450d4db4e9785007cdd99eede).
Source: https://github.com/bufoproover/open-math-agents/blob/48b95ef1a5816fb450d4db4e9785007cdd99eede/proofs/mo-195475.lean
Changes: identified the distance and length conventions in the upstream statement.
-/

import OMAStatements.S_mo_195475

open OMA.S_mo_195475
namespace Mo195475

noncomputable def nearestIntDist (x : ℝ) : ℝ :=
  ‖(x : UnitAddCircle)‖

noncomputable def euclideanLength {n : ℕ} (u : Fin n → ℤ) : ℝ :=
  ‖(WithLp.toLp 2 (fun i => (u i : ℝ)) : EuclideanSpace ℝ (Fin n))‖

def BestApproximation {n : ℕ} (m : Fin n → ℝ) (u : Fin n → ℤ) : Prop :=
  u ≠ 0 ∧
    ∀ v : Fin n → ℤ, v ≠ 0 → euclideanLength v ≤ euclideanLength u →
      nearestIntDist (dotProduct m (fun i => (u i : ℝ))) ≤
        nearestIntDist (dotProduct m (fun i => (v i : ℝ)))

def Confined {d : ℕ} (m : Fin (d + 1) → ℝ) : Prop :=
  ∀ u : Fin (d + 1) → ℤ, BestApproximation m u → u (Fin.last d) = 0

def NonSingular {n : ℕ} (m : Fin n → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ T₀ : ℝ, ∃ T : ℝ, T₀ < T ∧ 0 < T ∧
      ¬ ∃ q : ℕ, 0 < q ∧ (q : ℝ) < T ∧
        ‖(fun i : Fin n => (((q : ℝ) * m i : ℝ) : UnitAddCircle))‖ <
          δ / Real.rpow T (1 / (n : ℝ))


lemma powerExists (b : ℕ) (hb : 1 < b) (k : ℕ) : ∃ n : ℕ, k ≤ b^n := by
  refine ⟨k, ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; nlinarith [Nat.one_le_pow k b (by omega : 0 < b)]

noncomputable def nextDen (b k : ℕ) (hb : 1 < b) : ℕ := b ^ Nat.find (powerExists b hb k)

lemma nextDen_spec (b k : ℕ) (hb : 1 < b) (hk : 1 < k) : k ≤ nextDen b k hb ∧ nextDen b k hb ≤ b*k := by
  constructor
  · exact Nat.find_spec (powerExists b hb k)
  · unfold nextDen
    generalize he : Nat.find (powerExists b hb k) = e
    cases e with
    | zero => have := Nat.find_spec (powerExists b hb k); rw [he, pow_zero] at this; omega
    | succ e =>
      rw [pow_succ]
      have hh := Nat.find_min (powerExists b hb k) (show e < Nat.find (powerExists b hb k) by omega)
      nlinarith

def base (i : ℕ) : ℕ := if i % 2 = 0 then 2 else 3
lemma base_lo (i : ℕ) : 1 < base i := by unfold base; split <;> decide
lemma base_hi (i : ℕ) : base i ≤ 3 := by unfold base; split <;> decide
lemma base_two (i : ℕ) : base (i+2) = base i := by
  unfold base
  rw [show (i+2)%2 = i%2 by omega]

noncomputable def dn : ℕ → ℕ
  | 0 => 1
  | 1 => 81
  | i+2 => nextDen (base i) (64 * dn i * dn (i+1)^3) (base_lo i)

lemma dn_pow (i : ℕ) : ∃ e : ℕ, dn i = base i ^ e := by
  cases i with
  | zero => exact ⟨0, by simp [dn]⟩
  | succ i => cases i with
    | zero => exact ⟨4, by norm_num [dn, base]⟩
    | succ i => change ∃ e, dn (i+2) = base (i+2)^e; rw [dn, base_two]; exact ⟨_, rfl⟩

lemma dn_pos (i : ℕ) : 0 < dn i := by
  obtain ⟨e, he⟩ := dn_pow i
  rw [he]
  exact pow_pos (by have := base_lo i; omega) _

lemma dn_bounds (i : ℕ) :
    64 * dn i * dn (i+1)^3 ≤ dn (i+2) ∧ dn (i+2) ≤ 192 * dn i * dn (i+1)^3 := by
  have hp : 1 ≤ dn i := dn_pos i
  have hq : 1 ≤ dn (i+1)^3 := Nat.one_le_pow _ _ (dn_pos (i+1))
  have ht : 64 ≤ 64 * dn i * dn (i+1)^3 := by simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 64 hp) hq
  have h := nextDen_spec (base i) (64 * dn i * dn (i+1)^3) (base_lo i) (by omega)
  rw [dn]
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ 3 * (64 * dn i * dn (i+1)^3) := Nat.mul_le_mul_right _ (base_hi i)
    _ = _ := by ring

lemma dn_grow (i : ℕ) : 64 * dn i ≤ dn (i+1) := by
  cases i with
  | zero => decide
  | succ i =>
    change 64 * dn (i+1) ≤ dn (i+2)
    refine le_trans ?_ (dn_bounds i).1
    have hp : 1 ≤ dn i := dn_pos i
    have hq : dn (i+1) ≤ dn (i+1)^3 := by simpa using (Nat.pow_le_pow_right (dn_pos (i+1)) (by decide : 1 ≤ 3))
    simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 64 hp) hq

lemma dn_big (i : ℕ) : i+1 ≤ dn i := by
  induction i with
  | zero => decide
  | succ i ih => have := dn_grow i; omega

lemma base_coprime (i : ℕ) : IsCoprime (base i : ℤ) (base (i+1) : ℤ) := by
  unfold base
  split <;> split
  · omega
  · exact ⟨-1, 1, by norm_num⟩
  · exact ⟨1, -1, by norm_num⟩
  · omega

lemma dn_coprime (i : ℕ) : IsCoprime (dn i : ℤ) (dn (i+1) : ℤ) := by
  obtain ⟨e, he⟩ := dn_pow i
  obtain ⟨f, hf⟩ := dn_pow (i+1)
  simpa only [he, hf, Nat.cast_pow] using ((base_coprime i).pow_left (m := e)).pow_right (n := f)

lemma dn_factor (i : ℕ) : ∃ k : ℕ, dn (i+2) = dn i * (base i * k) := by
  obtain ⟨e, he⟩ := dn_pow i
  obtain ⟨f, hf⟩ := dn_pow (i+2)
  rw [base_two] at hf
  have hef : e < f := by
    by_contra! hn
    have hle := Nat.pow_le_pow_right (by have := base_lo i; omega : 0 < base i) hn
    rw [← he, ← hf] at hle
    have h₁ := dn_grow i
    have h₂ : 64 * dn (i+1) ≤ dn (i+2) := dn_grow (i+1)
    have hp := dn_pos i
    omega
  refine ⟨base i ^ (f-e-1), ?_⟩
  rw [he, hf, ← pow_succ', ← pow_add]
  congr 1
  omega

noncomputable def num : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | i+2 => num i * ((dn (i+2) / dn i : ℕ) : ℤ) + 1

lemma num_coprime (i : ℕ) : IsCoprime (dn i : ℤ) (num i) := by
  cases i with
  | zero => exact ⟨1, 0, by simp [dn]⟩
  | succ i => cases i with
    | zero => exact ⟨0, 1, by simp [num]⟩
    | succ i =>
      change IsCoprime (dn (i+2) : ℤ) (num (i+2))
      obtain ⟨e, he⟩ := dn_pow (i+2)
      obtain ⟨k, hk⟩ := dn_factor i
      have hdiv : dn (i+2) / dn i = base i * k := by rw [hk, Nat.mul_div_cancel_left _ (dn_pos i)]
      rw [he, base_two, Nat.cast_pow]
      apply IsCoprime.pow_left
      refine ⟨-num i * (k : ℤ), 1, ?_⟩
      rw [num, hdiv, Nat.cast_mul]
      ring

noncomputable def D (i : ℕ) : ℝ := dn i
noncomputable def P (i : ℕ) : ℝ := (num i : ℝ) / D i

lemma D_pos (i : ℕ) : 0 < D i := by unfold D; exact_mod_cast dn_pos i
lemma D_one (i : ℕ) : 1 ≤ D i := by unfold D; exact_mod_cast (dn_pos i : 1 ≤ dn i)
lemma D_bounds (i : ℕ) : 64 * D i * D (i+1)^3 ≤ D (i+2) ∧ D (i+2) ≤ 192 * D i * D (i+1)^3 := by
  unfold D
  exact ⟨by exact_mod_cast (dn_bounds i).1, by exact_mod_cast (dn_bounds i).2⟩
lemma D_grow (i : ℕ) : 64 * D i ≤ D (i+1) := by unfold D; exact_mod_cast dn_grow i
lemma D_step (i : ℕ) : D i ≤ D (i+1) := by linarith [D_grow i, D_one i]
lemma D_big (i : ℕ) : (i : ℝ)+1 ≤ D i := by unfold D; exact_mod_cast dn_big i
lemma D_cast (i : ℕ) : D i = ((dn i : ℤ) : ℝ) := by simp [D]

lemma P_step (i : ℕ) : P (i+2) = P i + 1 / D (i+2) := by
  obtain ⟨k, hk⟩ := dn_factor i
  have hdiv : dn (i+2) / dn i = base i * k := by rw [hk, Nat.mul_div_cancel_left _ (dn_pos i)]
  have hmul : D (i+2) = D i * ((base i * k : ℕ) : ℝ) := by unfold D; exact_mod_cast hk
  unfold P
  rw [num, hdiv, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]
  field_simp [ne_of_gt (D_pos i), ne_of_gt (D_pos (i+2))]
  rw [hmul]
  ring

lemma intervalNest (l r : ℕ → ℝ) (h : ∀ i, l i ≤ r i)
    (hl : ∀ i, l i ≤ l (i+1)) (hr : ∀ i, r (i+1) ≤ r i) :
    ∃ x : ℝ, ∀ i, l i ≤ x ∧ x ≤ r i := by
  have hl' : Monotone l := monotone_nat_of_le_succ hl
  have hr' : Antitone r := antitone_nat_of_succ_le hr
  have hb (i j : ℕ) : l j ≤ r i := by
    rcases le_total j i with hj | hj
    · exact (hl' hj).trans (h i)
    · exact (h j).trans (hr' hj)
  refine ⟨sSup (Set.range l), fun i => ⟨?_, ?_⟩⟩
  · exact le_csSup ⟨r i, by rintro _ ⟨j, rfl⟩; exact hb i j⟩ ⟨i, rfl⟩
  · exact csSup_le ⟨l 0, ⟨0, rfl⟩⟩ (by rintro _ ⟨j, rfl⟩; exact hb i j)

lemma planar (e : ℕ) : ∃ a : ℝ, ∀ j : ℕ,
    1 / D (2*j+e+2) ≤ a - P (2*j+e) ∧ a - P (2*j+e) ≤ 2 / D (2*j+e+2) := by
  let l (j : ℕ) := P (2*j+e+2)
  let r (j : ℕ) := P (2*j+e) + 2 / D (2*j+e+2)
  have hl (j : ℕ) : l j = P (2*j+e) + 1 / D (2*j+e+2) := P_step _
  obtain ⟨a, ha⟩ := intervalNest l r
    (fun j => by
      dsimp [r]; rw [hl]
      gcongr <;> first | exact (D_pos _).le | exact D_pos _ | norm_num)
    (fun j => by
      dsimp [l]; rw [show 2*(j+1)+e+2 = (2*j+e+2)+2 by omega, P_step (2*j+e+2)]
      exact le_add_of_nonneg_right (div_nonneg zero_le_one (D_pos _).le))
    (fun j => by
      dsimp [r]; rw [show 2*(j+1)+e = (2*j+e)+2 by omega, P_step]
      have h₁ := D_step (2*j+e+2)
      have h₂ : 64 * D (2*j+e+2+1) ≤ D (2*j+e+2+2) := D_grow _
      have h₃ : 2 / D (2*j+e+2+2) ≤ 1 / D (2*j+e+2) := by
        have := D_pos (2*j+e+2)
        apply (div_le_div_iff₀ (D_pos _) (D_pos _)).mpr
        linarith
      linarith [show 2 / D (2*j+e+2) = 2 * (1 / D (2*j+e+2)) by ring])
  refine ⟨a, fun j => ?_⟩
  obtain ⟨h₁,h₂⟩ := ha j
  rw [hl] at h₁
  dsimp [r] at h₂
  constructor <;> linarith

noncomputable def G : ℕ → ℤ
  | 0 => 0
  | i+1 => ⌈((G i : ℝ)+1/(2*D (i+1)))/(D i*D (i+1)) * (D (i+1)*D (i+2)) - 1/(2*D (i+2))⌉

lemma gamma : ∃ g : ℝ, ∀ i, ∃ k : ℤ,
      0 ≤ D i*D (i+1)*g - ((k : ℝ)+1/(2*D (i+1))) ∧
      D i*D (i+1)*g - ((k : ℝ)+1/(2*D (i+1))) ≤ 1/(8*D (i+1)^2) := by
  let l (i : ℕ) := ((G i : ℝ)+1/(2*D (i+1)))/(D i*D (i+1))
  let w (i : ℕ) := 1/(8*D i*D (i+1)^3)
  have hp := D_pos
  have hw (i : ℕ) : 0 < w i := by
    dsimp [w]; have := D_pos i; have := D_pos (i+1); positivity
  have hl (i : ℕ) : l i ≤ l (i+1) ∧ l (i+1) ≤ l i+1/(D (i+1)*D (i+2)) := by
    have hd : 0 < D (i+1)*D (i+2) := by exact mul_pos (hp _) (hp _)
    let t := l i*(D (i+1)*D (i+2))-1/(2*D (i+2))
    have ht : G (i+1) = ⌈t⌉ := by rw [G]
    change l i ≤ ((G (i+1) : ℝ)+1/(2*D (i+2)))/(D (i+1)*D (i+2)) ∧ _
    constructor
    · rw [ht]; apply (le_div_iff₀ hd).mpr; linarith [Int.le_ceil t]
    · change ((G (i+1) : ℝ)+1/(2*D (i+2)))/(D (i+1)*D (i+2)) ≤ _
      rw [ht]; apply (div_le_iff₀ hd).mpr
      rw [add_mul, div_mul_cancel₀ _ hd.ne']
      linarith [Int.ceil_lt_add_one t]
  have hr (i : ℕ) : l (i+1)+w (i+1) ≤ l i+w i := by
    have hx : 0 < D i := hp _
    have hy : 0 < D (i+1) := hp _
    have hxp : 0 < D (i+2) := hp _
    have h₁ : 1/(D (i+1)*D (i+2)) ≤ w i/2 := by
      dsimp [w]; rw [div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have ht : D (i+2) ≤ D (i+1)*D (i+2) := by simpa using mul_le_mul_of_nonneg_right (D_one (i+1)) hxp.le
      nlinarith [(D_bounds i).1, show 0 < D i*D (i+1)^3 by positivity]
    have h₂ : w (i+1) ≤ w i/2 := by
      dsimp [w]; rw [div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h : D (i+1)^3 ≤ D (i+2)^3 := by gcongr; exact D_step (i+1)
      have hh := mul_le_mul (D_grow i) h (by positivity) hy.le
      linarith [show 0 < D i*D (i+1)^3 by positivity]
    linarith [(hl i).2]
  obtain ⟨g, hg⟩ := intervalNest l (fun i => l i+w i) (fun i => le_add_of_nonneg_right (hw i).le) (fun i => (hl i).1) hr
  refine ⟨g, fun i => ?_⟩
  have hd : 0 < D i*D (i+1) := mul_pos (hp _) (hp _)
  refine ⟨G i, ?_, ?_⟩
  · apply sub_nonneg.mpr
    have h := (hg i).1
    exact (div_le_iff₀ hd).mp h |>.trans_eq (mul_comm _ _)
  · have h := mul_le_mul_of_nonneg_left (hg i).2 hd.le
    have he : D i*D (i+1)*(l i+w i) = ((G i : ℝ)+1/(2*D (i+1))) + 1/(8*D (i+1)^2) := by
      dsimp [l,w]; field_simp [hd.ne', (D_pos i).ne', (D_pos (i+1)).ne']
    linarith

lemma nd_le (x : ℝ) (k : ℤ) : nearestIntDist x ≤ |x - k| := by
  rw [nearestIntDist, UnitAddCircle.norm_eq]
  exact round_le x k

lemma nd_small {x : ℝ} (h : |x| ≤ 1/2) : nearestIntDist x = |x| := by
  apply (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr
  simpa using h

lemma nd_sub_le (x y : ℝ) : nearestIntDist x ≤ nearestIntDist y + |x-y| := by
  refine (nd_le x (round y)).trans ?_
  rw [nearestIntDist, UnitAddCircle.norm_eq, show x - (round y : ℝ) = (y-(round y : ℝ))+(x-y) by ring]
  exact abs_add_le ..

lemma nd_int_add (k : ℤ) (x : ℝ) : nearestIntDist ((k : ℝ)+x) = nearestIntDist x := by
  apply le_antisymm
  · refine (nd_le _ (k + round x)).trans_eq ?_
    rw [nearestIntDist, UnitAddCircle.norm_eq, Int.cast_add]
    congr 1; ring
  · refine (nd_le _ (round ((k : ℝ)+x) - k)).trans_eq ?_
    rw [nearestIntDist, UnitAddCircle.norm_eq, Int.cast_sub]
    congr 1; ring

lemma nd_mul (k : ℤ) (x : ℝ) : nearestIntDist ((k : ℝ)*x) ≤ |(k : ℝ)| * nearestIntDist x := by
  refine (nd_le _ (k * round x)).trans_eq ?_
  push_cast
  rw [← mul_sub, abs_mul, nearestIntDist, UnitAddCircle.norm_eq]

lemma int_abs_ge (k : ℤ) (hk : k ≠ 0) : 1 ≤ |(k : ℝ)| := by
  exact_mod_cast (show (1 : ℤ) ≤ |k| by rw [abs_eq_max_neg]; omega)

lemma smallRat (r d : ℤ) (hd : 0 < (d : ℝ))
    (h : nearestIntDist ((r : ℝ)/d) < 1 / (d : ℝ)) : d ∣ r := by
  rw [nearestIntDist, UnitAddCircle.norm_eq, lt_div_iff₀ hd] at h
  let k := round ((r : ℝ)/d)
  have hr : |((r-k*d : ℤ) : ℝ)| < 1 := by
    push_cast
    rw [← div_mul_cancel₀ (r : ℝ) hd.ne', ← sub_mul, abs_mul, abs_of_pos hd]
    exact h
  have he : r-k*d = 0 := by by_contra hn; exact (not_lt_of_ge (int_abs_ge _ hn)) hr
  exact ⟨k, by linarith [he, show k*d=d*k from mul_comm _ _]⟩

lemma abs_dvd_small (d k : ℤ) (hd : 0 < (d : ℝ)) (h : |(k : ℝ)| < d) (hv : d ∣ k) : k = 0 := by
  obtain ⟨j, rfl⟩ := hv
  by_contra hn
  have hj : j ≠ 0 := by intro H; simp [H] at hn
  rw [Int.cast_mul, abs_mul, abs_of_pos hd] at h
  nlinarith [mul_le_mul_of_nonneg_left (int_abs_ge _ hj) hd.le]

lemma gamma_local (y g : ℝ) (hy : 1 ≤ y) (k : ℤ)
    (hg : 0 ≤ g - ((k : ℝ)+1/(2*y))) (hg' : g - ((k : ℝ)+1/(2*y)) ≤ 1/(8*y^2))
    (c : ℤ) (hc : c ≠ 0) (hc' : |(c : ℝ)| ≤ y) :
    1/(4*y) ≤ nearestIntDist ((c : ℝ)*g) := by
  let e := g - ((k : ℝ)+1/(2*y))
  let t := (c : ℝ)/(2*y)
  have yp : 0 < y := by linarith
  have ht : |t| ≤ 1/2 := by dsimp [t]; rw [abs_div, abs_of_pos (by positivity : 0 < 2*y), div_le_iff₀ (by positivity : 0 < 2*y)]; linarith
  have ht' : 1/(2*y) ≤ |t| := by dsimp [t]; rw [abs_div, abs_of_pos (by positivity : 0 < 2*y)]; gcongr; exact int_abs_ge _ hc
  have he : |(c : ℝ)*e| ≤ 1/(8*y) := by
    rw [abs_mul, abs_of_nonneg hg]
    calc
      _ ≤ y * (1/(8*y^2)) := by gcongr
      _ = _ := by field_simp
  have hh : nearestIntDist ((c : ℝ)*g) = nearestIntDist (t + (c : ℝ)*e) := by
    rw [show (c : ℝ)*g = ((c*k : ℤ) : ℝ) + (t + (c : ℝ)*e) by push_cast; dsimp [t,e]; ring, nd_int_add]
  have h := nd_sub_le t (t+(c : ℝ)*e)
  rw [nd_small ht, show t-(t+(c : ℝ)*e) = -((c : ℝ)*e) by ring, abs_neg] at h
  rw [hh]
  have hconst : 1/(2*y) = 4*(1/(8*y)) := by ring
  have hconst' : 1/(4*y) = 2*(1/(8*y)) := by ring
  have hpos : 0 < 1/(8*y) := by positivity
  linarith

lemma errBound {y X Y E F : ℝ} (u v : ℤ) (Xp : 0 < X) (hY : X ≤ Y)
    (hu : |(u : ℝ)| ≤ y) (hv : |(v : ℝ)| ≤ y) (ha : 0 ≤ E) (ha' : E ≤ 2/X)
    (hb : 0 ≤ F) (hb' : F ≤ 2/Y) : |(u : ℝ)*E+(v : ℝ)*F| ≤ 4*y/X := by
  have Yp : 0 < Y := Xp.trans_le hY
  have hy : 0 ≤ y := (abs_nonneg _).trans hu
  calc
    _ ≤ |(u : ℝ)*E| + |(v : ℝ)*F| := abs_add_le ..
    _ ≤ y*(2/X) + y*(2/X) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have : 2/Y ≤ 2/X := by gcongr
      exact add_le_add (mul_le_mul hu ha' ha hy) (mul_le_mul hv (hb'.trans this) hb hy)
    _ = _ := by ring

lemma stageOutside {x y X Y a b g : ℝ} (d e A B : ℤ)
    (hx0 : x = d) (hy0 : y = e) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hX : 64*x*y^3 ≤ X) (hY : X ≤ Y)
    (ha : 0 ≤ a - A/x) (ha' : a - A/x ≤ 2/X)
    (hb : 0 ≤ b - B/y) (hb' : b - B/y ≤ 2/Y)
    (hg : ∀ c : ℤ, c ≠ 0 → |(c : ℝ)| ≤ y → 1/(4*y) ≤ nearestIntDist ((x*y)*(c*g)))
    (u v c : ℤ) (hu : |(u : ℝ)| ≤ y) (hv : |(v : ℝ)| ≤ y) (hc : c ≠ 0) (hc' : |(c : ℝ)| ≤ y) :
    2*x/X < nearestIntDist (a*u+b*v+g*c) := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have Xp : 0 < X := lt_of_lt_of_le (by positivity) hX
  let E := (u : ℝ)*(a-A/x) + (v : ℝ)*(b-B/y)
  have hE : |E| ≤ 4*y/X := errBound u v Xp hY hu hv ha ha' hb hb'
  let f := a*u+b*v+g*c
  change 2*x/X < nearestIntDist f
  have heq : x*y*f = ↑(A*u*e + B*v*d) + (x*y*(c*g) + x*y*E) := by
    push_cast; rw [← hx0, ← hy0]; dsimp [f,E]; field_simp; ring
  have hh := nd_sub_le (x*y*(c*g)) (x*y*(c*g) + x*y*E)
  rw [show x*y*(c*g) - (x*y*(c*g)+x*y*E) = -(x*y*E) by ring, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < x*y)] at hh
  have ht' : nearestIntDist (x*y*(c*g)+x*y*E) = nearestIntDist (x*y*f) := by rw [heq, nd_int_add]
  rw [ht'] at hh
  have hh' : nearestIntDist (x*y*f) ≤ x*y*nearestIntDist f := by
    rw [hx0, hy0, ← Int.cast_mul]
    have hpos : 0 ≤ ((d*e : ℤ) : ℝ) := by push_cast; rw [← hx0, ← hy0]; positivity
    simpa only [abs_of_nonneg hpos] using nd_mul (d*e) f
  have hh'' := hg c hc hc'
  by_contra! hn
  have ht : x*y * nearestIntDist f ≤ x*y*(2*y/X) := by gcongr; exact hn.trans (by gcongr)
  have he : x*y*|E| ≤ x*y*(4*y/X) := by gcongr
  have hs : 1/(4*y) ≤ 6*x*y^2/X := by linarith [show x*y*(2*y/X)+x*y*(4*y/X)=6*x*y^2/X by ring]
  have hs' := (div_le_div_iff₀ (by positivity : 0 < 4*y) Xp).mp hs
  nlinarith [show 0 < x*y^3 by positivity]

lemma stageNon {x y X Y a b g : ℝ} (d e A B : ℤ)
    (hx0 : x = d) (hy0 : y = e) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hX : 64*x*y^3 ≤ X) (hX' : X ≤ 192*x*y^3) (hY : 64*X ≤ Y)
    (ha : 1/X ≤ a - A/x) (ha' : a - A/x ≤ 2/X)
    (hb : 0 ≤ b - B/y) (hb' : b - B/y ≤ 2/Y)
    (hd : IsCoprime d A) (he : IsCoprime e B) (hde : IsCoprime d e)
    (hg : ∀ c : ℤ, c ≠ 0 → |(c : ℝ)| ≤ y → 1/(4*y) ≤ nearestIntDist ((x*y)*(c*g)))
    (q : ℤ) (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < y^3)
    (hqa : nearestIntDist (q*a) < (1/1024)/y) (hqb : nearestIntDist (q*b) < (1/1024)/y)
    (hqg : nearestIntDist (q*g) < (1/1024)/y) : False := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have Xp : 0 < X := lt_of_lt_of_le (by positivity) hX
  have Yp : 0 < Y := by linarith
  let E := a-A/x
  let F := b-B/y
  have Ep : 0 ≤ E := (by positivity : 0 ≤ 1/X).trans ha
  have ht : 0 ≤ x*(q*E) := by positivity
  have ht' : x*(q*E) ≤ 1/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have t : 2 * (x*(q*E)) ≤ 4*x*y^3/X := calc
      _ ≤ 2*(x*(y^3*(2/X))) := by gcongr
      _ = _ := by ring
    have t' : 4*x*y^3/X ≤ 1 := by apply (div_le_iff₀ Xp).mpr; nlinarith [show 0 ≤ x*y^3 by positivity]
    linarith
  have hscale : x*((q : ℝ)*a) = ((q*A : ℤ) : ℝ) + x*(q*E) := by push_cast; dsimp [E]; field_simp; ring
  have hmul : nearestIntDist (x*((q : ℝ)*a)) ≤ x*nearestIntDist ((q : ℝ)*a) := by
    rw [hx0]; have h : 0 ≤ (d : ℝ) := hx0 ▸ xp.le
    simpa only [abs_of_nonneg h] using nd_mul d ((q : ℝ)*a)
  rw [hscale, nd_int_add, nd_small (by rwa [abs_of_nonneg ht]), abs_of_nonneg ht] at hmul
  have herr : (q : ℝ)*E < (1/1024)/y := lt_of_mul_lt_mul_left (hmul.trans_lt (mul_lt_mul_of_pos_left hqa xp)) xp.le
  have hqE : (q : ℝ)/X < (1/1024)/y := (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ha hq.le : (q : ℝ)/X ≤ (q : ℝ)*E).trans_lt herr
  have hratA : nearestIntDist (((q*A : ℤ) : ℝ)/d) < 1/(d : ℝ) := by
    rw [← hx0, Int.cast_mul, mul_div_assoc]
    have h := nd_sub_le ((q : ℝ)*(A/x)) (q*a)
    rw [show (q : ℝ)*(A/x)-q*a = -(q*E) by dsimp [E]; ring, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)*E)] at h
    have hyx : 1/y ≤ 1/x := by gcongr
    linarith [show (1:ℝ)/y = 1024*((1/1024)/y) by ring, show 0 < (1:ℝ)/y by positivity]
  have hratB : nearestIntDist (((q*B : ℤ) : ℝ)/e) < 1/(e : ℝ) := by
    rw [← hy0, Int.cast_mul, mul_div_assoc]
    have h := nd_sub_le ((q : ℝ)*(B/y)) (q*b)
    rw [show (q : ℝ)*(B/y)-q*b = -(q*F) by dsimp [F]; ring, abs_neg, abs_of_nonneg (mul_nonneg hq.le hb)] at h
    have htF : F ≤ 1/X := by
      refine hb'.trans ?_
      apply (div_le_div_iff₀ Yp Xp).mpr
      linarith
    have hF : (q : ℝ)*F < (1/1024)/y := (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left htF hq.le : (q : ℝ)*F ≤ (q : ℝ)/X).trans_lt hqE
    linarith [show (1:ℝ)/y = 1024*((1/1024)/y) by ring, show 0 < (1:ℝ)/y by positivity]
  have hdivA := hd.dvd_of_dvd_mul_left (by simpa only [mul_comm q A] using smallRat _ _ (hx0 ▸ xp) hratA)
  have hdivB := he.dvd_of_dvd_mul_left (by simpa only [mul_comm q B] using smallRat _ _ (hy0 ▸ yp) hratB)
  obtain ⟨k, hk⟩ := hde.mul_dvd hdivA hdivB
  have hqk : (q : ℝ) = x*y*k := by rw [hx0, hy0]; exact_mod_cast hk
  have hkp : 0 < (k : ℝ) := by
    rw [hqk] at hq
    exact pos_of_mul_pos_right hq (by positivity)
  have hkY : |(k : ℝ)| ≤ y := by
    rw [abs_of_pos hkp]
    have h₁ := (div_lt_div_iff₀ Xp yp).mp hqE
    have h₂ : (q : ℝ)*y < (1/1024)*(192*x*y^3) := h₁.trans_le (by gcongr)
    have h₃ : (q : ℝ)*y ≤ x*y^3 := h₂.le.trans (by nlinarith [show 0 ≤ x*y^3 by positivity])
    rw [hqk] at h₃
    apply le_of_mul_le_mul_left _ (show 0 < x*y^2 by positivity)
    nlinarith
  have h := hg k (by exact_mod_cast hkp.ne') hkY
  rw [hqk] at hqg
  rw [show x*y*(k*g)=x*y*k*g by ring] at h
  linarith [show 1/(4*y) = 256*((1/1024)/y) by ring, show 0 < (1:ℝ)/(4*y) by positivity]

lemma stagePlanar {x y X Y a b : ℝ} (d e A B u v : ℤ)
    (hx0 : x = d) (hy0 : y = e) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hX : 64*x*y^3 ≤ X) (hY : X ≤ Y)
    (ha : 0 ≤ a-A/x) (ha' : a-A/x ≤ 2/X) (hb : 0 ≤ b-B/y) (hb' : b-B/y ≤ 2/Y)
    (hd : IsCoprime d A) (he : IsCoprime e B) (hde : IsCoprime d e)
    (hu : |(u : ℝ)| < x) (hv : |(v : ℝ)| < y)
    (hzero : nearestIntDist (a*u+b*v) = 0) : u = 0 ∧ v = 0 := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have Xp : 0 < X := lt_of_lt_of_le (by positivity) hX
  let E := (u : ℝ)*(a-A/x)+(v : ℝ)*(b-B/y)
  have hE : |E| ≤ 4*y/X := errBound u v Xp hY (hu.le.trans hxy) hv.le ha ha' hb hb'
  let z := round (a*u+b*v)
  rw [nearestIntDist, UnitAddCircle.norm_eq] at hzero
  have hz : a*u+b*v = (z : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp hzero)
  have heq : (((A*u*e+B*v*d-z*d*e : ℤ)) : ℝ) = -(x*y*E) := by
    push_cast
    rw [← hx0, ← hy0, ← hz]
    dsimp [E]
    field_simp
    ring
  have hnorm : |-(x*y*E)| < 1 := by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < x*y)]
    calc
      _ ≤ x*y*(4*y/X) := by gcongr
      _ = 4*x*y^2/X := by ring
      _ < 1 := by
        apply (div_lt_iff₀ Xp).mpr
        have hh : 4*x*y^2 ≤ 4*x*y^3 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc y^2 = y^2*1 := by ring
               _ ≤ y^2*y := by gcongr; linarith
               _ = _ := by ring
        nlinarith [show 0 < x*y^3 by positivity]
  have hij : A*u*e+B*v*d-z*d*e = 0 := by
    by_contra hn
    have h₂ := int_abs_ge _ hn
    rw [heq] at h₂
    linarith
  constructor
  · apply abs_dvd_small d u (hx0 ▸ xp) (hx0 ▸ hu)
    apply (hd.mul_right hde).dvd_of_dvd_mul_left
    refine ⟨z*e-B*v, ?_⟩
    linear_combination hij
  · apply abs_dvd_small e v (hy0 ▸ yp) (hy0 ▸ hv)
    apply (he.mul_right hde.symm).dvd_of_dvd_mul_left
    refine ⟨z*d-A*u, ?_⟩
    linear_combination hij

lemma rat_clear (r : Fin 4 → ℚ) : ∃ (C : ℝ) (k : Fin 4 → ℤ), 0 < C ∧ ∀ i, (k i : ℝ) = C*(r i : ℝ) := by
  classical
  let N := ∏ i : Fin 4, (r i).den
  have hpos : 0 < N := Finset.prod_pos (fun i _ => (r i).den_pos)
  have hd (i : Fin 4) : (r i).den ∣ N := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  choose l hl using hd
  refine ⟨N, fun i => (r i).num * (l i : ℤ), by exact_mod_cast hpos, fun i => ?_⟩
  have he : (r i : ℝ)*(r i).den = (r i).num := by exact_mod_cast Rat.mul_den_eq_num (r i)
  rw [hl i, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← he]
  ring

lemma li_of_int (a b g : ℝ)
    (h : ∀ u v c : ℤ, (u ≠ 0 ∨ v ≠ 0 ∨ c ≠ 0) → 0 < nearestIntDist (a*u+b*v+g*c)) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) ![a,b,g]) := by
  rw [Fintype.linearIndependent_iff]
  intro r hr i
  obtain ⟨C,k,hC,hk⟩ := rat_clear r
  let f : Fin 4 → ℝ := Fin.cons (1 : ℝ) ![a,b,g]
  have he : ∑ j : Fin 4, (k j : ℝ)*f j = 0 := by
    simp_rw [hk, mul_assoc]
    rw [← Finset.mul_sum]
    change ∑ j : Fin 4, r j • f j = 0 at hr
    simp only [Rat.smul_def] at hr
    rw [hr, mul_zero]
  have he' : (k 0 : ℝ) + (a*k 1+b*k 2+g*k 3) = 0 := by
    simp [Fin.sum_univ_succ, f] at he
    linarith only [he]
  have hZ : a*(k 1 : ℝ)+b*(k 2 : ℝ)+g*(k 3 : ℝ) = ((-k 0 : ℤ) : ℝ) := by push_cast; linarith
  have hn : ¬(k 1 ≠ 0 ∨ k 2 ≠ 0 ∨ k 3 ≠ 0) := by
    intro H
    have hh := h _ _ _ H
    rw [hZ, nearestIntDist, UnitAddCircle.norm_eq, round_intCast, sub_self, abs_zero] at hh
    exact (lt_irrefl _ hh)
  push Not at hn
  have hk0 : k 0 = 0 := by
    simp [hn.1, hn.2.1, hn.2.2] at he'
    exact_mod_cast he'
  have hk' : k i = 0 := by
    fin_cases i
    · exact hk0
    · exact hn.1
    · exact hn.2.1
    · exact hn.2.2
  have hi := hk i
  rw [hk', Int.cast_zero] at hi
  have := (mul_eq_zero.mp hi.symm).resolve_left hC.ne'
  exact_mod_cast this

lemma coord_le (u : Fin 3 → ℤ) (i : Fin 3) : |(u i : ℝ)| ≤ euclideanLength u := by
  rw [euclideanLength, EuclideanSpace.norm_eq]
  apply Real.le_sqrt_of_sq_le
  simpa [Real.norm_eq_abs] using (Finset.single_le_sum (f := fun j : Fin 3 => |(u j : ℝ)|^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

lemma unitlen (j : Fin 3) (k : ℕ) : euclideanLength (Pi.single j (k : ℤ)) = k := by
  have he : (fun i : Fin 3 => (((Pi.single j (k : ℤ) : Fin 3 → ℤ) i : ℤ) : ℝ)) = (Pi.single j (k : ℝ) : Fin 3 → ℝ) := by
    funext i
    by_cases hi : i=j
    · subst i; simp
    · simp [Pi.single_eq_of_ne hi]
  unfold euclideanLength
  rw [he, PiLp.toLp_single]
  simp

lemma dot3 (a b g : ℝ) (u : Fin 3 → ℤ) :
    dotProduct ![a,b,g] (fun i => (u i : ℝ)) = a*u 0+b*u 1+g*u 2 := by
  simp [dotProduct, Fin.sum_univ_succ]; ring

lemma dotSingle (m : Fin 3 → ℝ) (j : Fin 3) (k : ℕ) :
    dotProduct m (fun i => ((Pi.single j (k : ℤ) : Fin 3 → ℤ) i : ℝ)) = (k : ℝ)*m j := by
  unfold dotProduct
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro i hi hne; simp [Pi.single_eq_of_ne hne]
  · simp

lemma stageSelect (R : ℝ) (hR : 1 ≤ R) : ∃ i, D i ≤ R ∧ R < D (i+1) := by
  have h : ∃ i, R < D i := by
    obtain ⟨n, hn⟩ := exists_nat_gt R
    exact ⟨n, hn.trans_le (by linarith [D_big n])⟩
  have hs := Nat.find_spec h
  have hp : 0 < Nat.find h := by by_contra! hn; rw [show Nat.find h = 0 by omega, show D 0 = 1 by simp [D,dn]] at hs; linarith
  exact ⟨Nat.find h-1, le_of_not_gt (Nat.find_min h (by omega)), by rwa [show Nat.find h-1+1 = Nat.find h by omega]⟩

lemma rpowCube (y : ℝ) (hy : 0 < y) : (y^3 : ℝ) ^ (1/(3:ℝ)) = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
  norm_num

noncomputable def alt (a b : ℝ) (i : ℕ) : ℝ := if i%2=0 then a else b

lemma construction : ∃ a b g : ℝ, LinearIndependent ℚ (Fin.cons (1 : ℝ) ![a,b,g]) ∧
    NonSingular ![a,b,g] ∧ Confined ![a,b,g] := by
  obtain ⟨a, ha⟩ := planar 0
  obtain ⟨b, hb⟩ := planar 1
  obtain ⟨g, hg⟩ := gamma
  have hgam (i : ℕ) (c : ℤ) (hc : c ≠ 0) (hc' : |(c : ℝ)| ≤ D (i+1)) :
      1/(4*D (i+1)) ≤ nearestIntDist (D i*D (i+1)*(c*g)) := by
    obtain ⟨k,hk,hk'⟩ := hg i
    simpa only [mul_left_comm (c : ℝ), mul_assoc] using
      gamma_local _ _ (D_one (i+1)) k hk hk' c hc hc'
  have hApp (i : ℕ) : 1/D (i+2) ≤ alt a b i - P i ∧ alt a b i - P i ≤ 2/D (i+2) := by
    unfold alt
    split
    · rename_i h
      have hi : 2*(i/2)+0 = i := by omega
      simpa only [hi] using ha (i/2)
    · rename_i h
      have hi : 2*(i/2)+1 = i := by omega
      simpa only [hi] using hb (i/2)
  have hApp0 (i : ℕ) : 0 ≤ alt a b i - P i := (div_nonneg zero_le_one (D_pos _).le).trans (hApp i).1
  have hE (i : ℕ) (h : i%2=0) : alt a b i = a ∧ alt a b (i+1) = b := by
    simp [alt,h,show (i+1)%2 ≠ 0 by omega]
  have hO (i : ℕ) (h : i%2≠0) : alt a b i = b ∧ alt a b (i+1) = a := by
    simp [alt,h,show (i+1)%2 = 0 by omega]
  have out (i : ℕ) (u v c : ℤ) (hu : |(u : ℝ)| ≤ D (i+1)) (hv : |(v : ℝ)| ≤ D (i+1))
      (hc : c ≠ 0) (hc' : |(c : ℝ)| ≤ D (i+1)) :
      2*D i/D (i+2) < nearestIntDist (alt a b i*u+alt a b (i+1)*v+g*c) := by
    exact stageOutside _ _ (num i) (num (i+1)) (D_cast i) (D_cast (i+1)) (D_one i) (D_step i)
      (D_bounds i).1 (D_step (i+2)) (hApp0 i) (hApp i).2 (hApp0 (i+1)) (hApp (i+1)).2
      (hgam i) u v c hu hv hc hc'
  have out' (i : ℕ) (u v c : ℤ) (hu : |(u : ℝ)| ≤ D (i+1)) (hv : |(v : ℝ)| ≤ D (i+1))
      (hc : c ≠ 0) (hc' : |(c : ℝ)| ≤ D (i+1)) :
      2*D i/D (i+2) < nearestIntDist (a*u+b*v+g*c) := by
    by_cases h : i%2=0
    · simpa only [(hE i h).1,(hE i h).2] using out i u v c hu hv hc hc'
    · simpa only [(hO i h).1,(hO i h).2, add_comm (b*(v : ℝ)) (a*(u : ℝ))] using out i v u c hv hu hc hc'
  have comp (i : ℕ) : nearestIntDist (D i*alt a b i) ≤ 2*D i/D (i+2) := by
    refine (nd_le _ (num i)).trans ?_
    have he : D i*alt a b i-(num i : ℝ) = D i*(alt a b i-P i) := by
      unfold P; field_simp [(D_pos i).ne']
    rw [he, abs_mul, abs_of_pos (D_pos i), abs_of_nonneg (hApp0 i)]
    calc
      _ ≤ D i * (2 / D (i+2)) := mul_le_mul_of_nonneg_left (hApp i).2 (D_pos i).le
      _ = _ := by ring
  refine ⟨a,b,g,?_,?_,?_⟩
  · apply li_of_int
    intro u v c hn
    obtain ⟨j, hj⟩ := exists_nat_gt (max |(u : ℝ)| (max |(v : ℝ)| |(c : ℝ)|))
    let i := 2*j
    have hi : i%2=0 := by dsimp [i]; omega
    have hbig : max |(u : ℝ)| (max |(v : ℝ)| |(c : ℝ)|) < D i := by
      refine hj.trans_le ?_
      have h := D_big i
      dsimp [i] at h ⊢
      push_cast at h
      linarith [show 0 ≤ (j : ℝ) by positivity]
    have hu : |(u : ℝ)| < D i := (le_max_left _ _).trans_lt hbig
    have hv : |(v : ℝ)| < D (i+1) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hbig.trans_le (D_step i))
    have hc' : |(c : ℝ)| ≤ D (i+1) := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_of_lt hbig).trans (D_step i))
    by_cases hc : c = 0
    · subst c
      simp only [Int.cast_zero, mul_zero, add_zero] at hn ⊢
      have hnn : 0 ≤ nearestIntDist (a*u+b*v) := norm_nonneg _
      by_contra! hz
      have hzero : nearestIntDist (alt a b i*u+alt a b (i+1)*v) = 0 := by rw [(hE i hi).1,(hE i hi).2]; linarith
      obtain ⟨h₁,h₂⟩ := stagePlanar _ _ (num i) (num (i+1)) u v (D_cast i) (D_cast (i+1)) (D_one i) (D_step i)
        (D_bounds i).1 (D_step (i+2)) (hApp0 i) (hApp i).2 (hApp0 (i+1)) (hApp (i+1)).2
        (num_coprime i) (num_coprime (i+1)) (dn_coprime i) hu hv hzero
      simp [h₁,h₂] at hn
    · exact (by have := D_pos i; have := D_pos (i+2); positivity : 0 ≤ 2*D i/D (i+2)).trans_lt
        (out' i u v c (hu.le.trans (D_step i)) hv.le hc hc')
  · refine ⟨1/1024, by norm_num, fun T₀ => ?_⟩
    obtain ⟨j,hj⟩ := exists_nat_gt T₀
    let i := 2*j
    let y := D (i+1)
    have hy : 0 < y := D_pos _
    have hy1 : 1 ≤ y := D_one _
    have hT : T₀ < y^3 := by
      have h := D_big (i+1)
      push_cast at h
      have h' : (j : ℝ) ≤ y := by dsimp [i,y] at h ⊢; push_cast at h; linarith
      have h'' : y ≤ y^3 := by
        calc y = y^1 := by ring
             _ ≤ _ := by gcongr; decide
      linarith
    refine ⟨y^3,hT,by positivity,?_⟩
    rintro ⟨q,hq,hq',hn⟩
    have hpow : Real.rpow (y^3) (1/((3 : ℕ) : ℝ)) = y := by norm_num; exact rpowCube y hy
    change _ < (1/1024) / Real.rpow (y^3) (1/((3 : ℕ) : ℝ)) at hn
    rw [hpow] at hn
    have hc (j : Fin 3) : nearestIntDist ((q : ℝ)*(![a,b,g] : Fin 3 → ℝ) j) < (1/1024)/y :=
      (norm_le_pi_norm _ j).trans_lt hn
    have hi : i%2=0 := by dsimp [i]; omega
    have hqa : nearestIntDist (((q : ℕ) : ℝ)*alt a b i) < (1/1024)/y := by rw [(hE i hi).1]; exact hc 0
    have hqb : nearestIntDist (((q : ℕ) : ℝ)*alt a b (i+1)) < (1/1024)/y := by rw [(hE i hi).2]; exact hc 1
    exact stageNon _ _ (num i) (num (i+1)) (D_cast i) (D_cast (i+1)) (D_one i) (D_step i)
      (D_bounds i).1 (D_bounds i).2 (D_grow (i+2)) (hApp i).1 (hApp i).2 (hApp0 (i+1)) (hApp (i+1)).2
      (num_coprime i) (num_coprime (i+1)) (dn_coprime i) (hgam i) (q : ℤ)
      (by exact_mod_cast hq) (by exact_mod_cast hq') (by simpa using hqa) (by simpa using hqb) (by simpa using hc 2)
  · intro u hu
    change u 2 = 0
    by_contra hc
    have hR : 1 ≤ euclideanLength u := (int_abs_ge _ hc).trans (coord_le u 2)
    obtain ⟨i, hx,hy⟩ := stageSelect _ hR
    let j : Fin 3 := if i%2=0 then 0 else 1
    have hj : (![a,b,g] : Fin 3 → ℝ) j = alt a b i := by
      by_cases h : i%2=0 <;> simp [j,alt,h]
    let w : Fin 3 → ℤ := Pi.single j (dn i : ℤ)
    have hw : w ≠ 0 := by
      intro h
      have hwj := congrFun h j
      simp [w, (dn_pos i).ne'] at hwj
    have hwL : euclideanLength w ≤ euclideanLength u := by rw [show euclideanLength w = D i from unitlen _ _]; exact hx
    have hh := hu.2 w hw hwL
    rw [dot3, show dotProduct ![a,b,g] (fun i => (w i : ℝ)) = D i*alt a b i by simp only [w,dotSingle,hj,D]] at hh
    exact (not_lt_of_ge (hh.trans (comp i))) (out' i (u 0) (u 1) (u 2)
      ((coord_le u 0).trans hy.le) ((coord_le u 1).trans hy.le) hc ((coord_le u 2).trans hy.le))

lemma distance_eq (x : ℝ) : integerDistance x = nearestIntDist x := by
  rw [nearestIntDist, UnitAddCircle.norm_eq, integerDistance]
  refine le_antisymm (ciInf_le ?_ (round x)) (le_ciInf (round_le x))
  exact ⟨0, fun r hr => by
    obtain ⟨z, rfl⟩ := hr
    exact abs_nonneg _⟩

lemma length_eq {n : ℕ} (u : Fin n → ℤ) : euclideanLength u = Real.sqrt (sqLength u) := by
  rw [euclideanLength, EuclideanSpace.norm_eq]
  simp [sqLength, Real.norm_eq_abs, sq_abs]

end Mo195475

open Mo195475 in
theorem OMA.solution : type_of% @OMA.S_mo_195475.main := by
  obtain ⟨a, b, g, hl, _, hc⟩ := construction
  refine ⟨2, ![a,b,g], hl, fun u hu => hc u ⟨hu.1, ?_⟩⟩
  intro v hv huv
  have hsq : sqLength v ≤ sqLength u := by
    rw [length_eq, length_eq] at huv
    exact (Real.sqrt_le_sqrt_iff (by unfold sqLength; positivity)).mp huv
  simpa only [dotProduct, distance_eq] using hu.2 v hv hsq
