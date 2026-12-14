import OMAStatements.S_oeis_a308482

/-!
# Disproof of oeis-a308482

A308482 asks whether any composite other than 189 satisfies `T_{c-1} ≡ (c/3)·3^(c-1) (mod c^2)`.
`c = 413343 = 3^10 · 7` does: `3 ∣ c`, so `(c/3) = 0`, and `c^2 ∣ T_{c-1}`.

Certificate for `c^2 ∣ T_{c-1}` (`n = c - 1`, `M = c^2`). With `term n k = C(n,2k)·C(2k,k)` we have
`term n (k+1)·(k+1)^2 = term n k·(n-2k)(n-2k-1)`. The kernel runs a small-number state
`(k, a, b, w, s)` with the invariant: for some `D` coprime to 21 and some `W`,
`D·term n k = 3^a·7^b·W`, `W ≡ w` and `D·∑_{j<k} term n j ≡ s (mod M)`. Each step splits the
3- and 7-parts off `(n-2k)(n-2k-1)` and `(k+1)^2` and multiplies `D` by the 21-free part of
`(k+1)^2`. The run is split into chunks at small checkpoint states `X0, X1, ...`.
-/

namespace OMA.S_oeis_a308482

/-- `term n k = C(n,2k)·C(2k,k)`. -/
def term (n k : ℕ) : ℕ := n.choose (2 * k) * (2 * k).choose k

lemma term_succ (n k : ℕ) :
    term n (k + 1) * (k + 1) ^ 2 = term n k * (n - 2 * k) * (n - 2 * k - 1) := by
  unfold term
  have h1 : n.choose (2 * k + 1) * (2 * k + 1) = n.choose (2 * k) * (n - 2 * k) :=
    Nat.choose_succ_right_eq n (2 * k)
  have h2 : n.choose (2 * k + 2) * (2 * k + 2) = n.choose (2 * k + 1) * (n - (2 * k + 1)) :=
    Nat.choose_succ_right_eq n (2 * k + 1)
  have h3 : (k + 1) * Nat.centralBinom (k + 1) = 2 * (2 * k + 1) * Nat.centralBinom k :=
    Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h3
  have e : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [e] at h3 ⊢
  have e2 : n - 2 * k - 1 = n - (2 * k + 1) := by omega
  rw [e2]
  -- multiply out
  have : n.choose (2 * k + 2) * (2 * k + 2).choose (k + 1) * (k + 1) ^ 2
      * ((2 * k + 1) * 2) =
      n.choose (2 * k) * (2 * k).choose k * (n - 2 * k) * (n - (2 * k + 1)) * ((2 * k + 1) * 2) := by
    calc n.choose (2 * k + 2) * (2 * k + 2).choose (k + 1) * (k + 1) ^ 2 * ((2 * k + 1) * 2)
        = (n.choose (2 * k + 2) * (2 * k + 2)) * ((k + 1) * (2 * k + 2).choose (k + 1)) * (2 * k + 1) := by ring
      _ = (n.choose (2 * k + 1) * (n - (2 * k + 1))) * (2 * (2 * k + 1) * (2 * k).choose k) * (2 * k + 1) := by
          rw [h2, h3]
      _ = (n.choose (2 * k + 1) * (2 * k + 1)) * (n - (2 * k + 1)) * (2 * k).choose k * ((2 * k + 1) * 2) := by ring
      _ = _ := by rw [h1]; ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) this


/-- Split off factors `p` from `x` (at most `f` of them): `x = p ^ e * r`. -/
def strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, x => (0, x)
  | f + 1, x => if x % p = 0 ∧ 0 < x then ((strip p f (x / p)).1 + 1, (strip p f (x / p)).2) else (0, x)

lemma strip_spec (p f x : ℕ) : x = p ^ (strip p f x).1 * (strip p f x).2 := by
  induction f generalizing x with
  | zero => simp [strip]
  | succ f ih =>
    unfold strip
    split_ifs with h
    · have hx : x = p * (x / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)).symm
      conv_lhs => rw [hx, ih (x / p)]
      ring
    · simp

/-- One step of the certificate; `none` if a side condition fails. -/
def stepV (n M : ℕ) (st : ℕ × ℕ × ℕ × ℕ × ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  match st with
  | (k, a, b, w, s) =>
    let x3 := strip 3 40 ((n - 2 * k) * (n - 2 * k - 1))
    let x7 := strip 7 40 x3.2
    let y3 := strip 3 40 ((k + 1) ^ 2)
    let y7 := strip 7 40 y3.2
    if y7.2 % 3 ≠ 0 ∧ y7.2 % 7 ≠ 0 ∧ y3.1 ≤ a + x3.1 ∧ y7.1 ≤ b + x7.1 ∧ s < M ∧ w < M then
      some (k + 1, a + x3.1 - y3.1, b + x7.1 - y7.1, w * x7.2 % M,
        (y7.2 * s + y7.2 * (3 ^ a * 7 ^ b * w)) % M)
    else none

def runV (n M : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ → Option (ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0, st => some st
  | j + 1, st => match stepV n M st with
    | none => none
    | some st' => runV n M j st'

/-- The invariant carried by the state. -/
def Inv (n M : ℕ) (st : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ D W : ℕ, Nat.Coprime D 21 ∧ D * term n st.1 = 3 ^ st.2.1 * 7 ^ st.2.2.1 * W ∧
    W % M = st.2.2.2.1 ∧ (D * ∑ j ∈ Finset.range st.1, term n j) % M = st.2.2.2.2

lemma coprime21 {q : ℕ} (h3 : q % 3 ≠ 0) (h7 : q % 7 ≠ 0) : Nat.Coprime q 21 := by
  rw [show (21 : ℕ) = 3 * 7 by norm_num]
  refine Nat.Coprime.mul_right ?_ ?_
  · exact (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2
      (fun h => h3 (Nat.mod_eq_zero_of_dvd h))))
  · exact (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)).2
      (fun h => h7 (Nat.mod_eq_zero_of_dvd h))))

lemma stepV_inv {n M : ℕ} {st st' : ℕ × ℕ × ℕ × ℕ × ℕ} (h : stepV n M st = some st')
    (hi : Inv n M st) : Inv n M st' ∧ st'.1 = st.1 + 1 := by
  obtain ⟨k, a, b, w, s⟩ := st
  simp only [stepV] at h
  split_ifs at h with hc
  obtain ⟨hq3, hq7, hga, hde, -, -⟩ := hc
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨?_, rfl⟩
  obtain ⟨D, W, hD, hDW, hW, hS⟩ := hi
  simp only at hDW hW hS
  set P := (n - 2 * k) * (n - 2 * k - 1) with hPdef
  set x3 := strip 3 40 P
  set x7 := strip 7 40 x3.2
  set y3 := strip 3 40 ((k + 1) ^ 2)
  set y7 := strip 7 40 y3.2
  have hP : P = 3 ^ x3.1 * (7 ^ x7.1 * x7.2) := by
    rw [← strip_spec 7 40 x3.2]; exact strip_spec 3 40 P
  have hQ : (k + 1) ^ 2 = 3 ^ y3.1 * (7 ^ y7.1 * y7.2) := by
    rw [← strip_spec 7 40 y3.2]; exact strip_spec 3 40 _
  have hterm : term n (k + 1) * (k + 1) ^ 2 = term n k * P := by
    rw [term_succ, hPdef]; ring
  have e1 : 3 ^ (a + x3.1 - y3.1) * 3 ^ y3.1 = 3 ^ a * 3 ^ x3.1 := by
    rw [← pow_add, Nat.sub_add_cancel hga, pow_add]
  have e2 : 7 ^ (b + x7.1 - y7.1) * 7 ^ y7.1 = 7 ^ b * 7 ^ x7.1 := by
    rw [← pow_add, Nat.sub_add_cancel hde, pow_add]
  refine ⟨D * y7.2, W * x7.2, Nat.Coprime.mul hD (coprime21 hq3 hq7), ?_, ?_, ?_⟩
  · simp only
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 3 ^ y3.1 * 7 ^ y7.1 by positivity)
    calc D * y7.2 * term n (k + 1) * (3 ^ y3.1 * 7 ^ y7.1)
        = D * (term n (k + 1) * (3 ^ y3.1 * (7 ^ y7.1 * y7.2))) := by ring
      _ = D * (term n k * P) := by rw [← hQ, hterm]
      _ = (D * term n k) * P := by ring
      _ = 3 ^ a * 7 ^ b * W * (3 ^ x3.1 * (7 ^ x7.1 * x7.2)) := by rw [hDW, hP]
      _ = (3 ^ (a + x3.1 - y3.1) * 3 ^ y3.1) * (7 ^ (b + x7.1 - y7.1) * 7 ^ y7.1) * (W * x7.2) := by
          rw [e1, e2]; ring
      _ = _ := by ring
  · simp only
    rw [← hW, Nat.mod_mul_mod]
  · simp only
    rw [Finset.sum_range_succ]
    have : D * y7.2 * (∑ j ∈ Finset.range k, term n j + term n k) =
        y7.2 * (D * ∑ j ∈ Finset.range k, term n j) + y7.2 * (3 ^ a * 7 ^ b * W) := by
      rw [← hDW]; ring
    rw [this, ← hS, ← hW]
    show Nat.ModEq M _ _
    exact Nat.ModEq.add (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _).symm)
      (Nat.ModEq.mul_left _ (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _).symm))

lemma runV_inv {n M j : ℕ} {st st' : ℕ × ℕ × ℕ × ℕ × ℕ} (h : runV n M j st = some st')
    (hi : Inv n M st) : Inv n M st' ∧ st'.1 = st.1 + j := by
  induction j generalizing st with
  | zero => simp only [runV, Option.some.injEq] at h; subst h; exact ⟨hi, rfl⟩
  | succ j ih =>
    simp only [runV] at h
    split at h
    · exact absurd h (by simp)
    · rename_i st'' hs
      obtain ⟨hi'', hk''⟩ := stepV_inv hs hi
      obtain ⟨hi', hk'⟩ := ih h hi''
      exact ⟨hi', by omega⟩

/-- From the invariant at `k = K` with `n = 2K` and the final residue check, `M ∣ T n`. -/
lemma dvd_T_of_inv {n M K : ℕ} {st : ℕ × ℕ × ℕ × ℕ × ℕ} (hn : n = 2 * K) (hi : Inv n M st)
    (hk : st.1 = K) (hM : M ∣ 21 ^ 20)
    (hfin : (st.2.2.2.2 + 3 ^ st.2.1 * 7 ^ st.2.2.1 * st.2.2.2.1) % M = 0) : M ∣ T n := by
  obtain ⟨D, W, hD, hDW, hW, hS⟩ := hi
  rw [hk] at hDW hS
  have hT : T n = ∑ j ∈ Finset.range (K + 1), term n j := by
    unfold T
    rw [show n + 1 = (K + 1) + (n - K) by omega, Finset.sum_range_add]
    have : ∑ x ∈ Finset.range (n - K), n.choose (2 * (K + 1 + x)) * (2 * (K + 1 + x)).choose (K + 1 + x) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    rw [this, add_zero]; rfl
  have hdiv : M ∣ (∑ j ∈ Finset.range (K + 1), term n j) * D := by
    apply Nat.dvd_of_mod_eq_zero
    have : (∑ j ∈ Finset.range (K + 1), term n j) * D =
        D * ∑ j ∈ Finset.range K, term n j + 3 ^ st.2.1 * 7 ^ st.2.2.1 * W := by
      rw [Finset.sum_range_succ, ← hDW]; ring
    rw [this, ← hfin, ← hS, ← hW]
    show Nat.ModEq M _ _
    exact Nat.ModEq.add (Nat.mod_modEq _ _).symm (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _).symm)
  have hcop : Nat.Coprime M D := ((Nat.Coprime.pow_right 20 hD).coprime_dvd_right hM).symm
  rw [hT]; exact hcop.dvd_of_dvd_mul_right hdiv

def X0 : ℕ × ℕ × ℕ × ℕ × ℕ := (0, 0, 0, 1, 0)
def X1 : ℕ × ℕ × ℕ × ℕ × ℕ := (20000, 3, 2, 83610837577, 28480516407)
def X2 : ℕ × ℕ × ℕ × ℕ × ℕ := (40000, 5, 7, 39267805420, 1139952366)
def X3 : ℕ × ℕ × ℕ × ℕ × ℕ := (60000, 4, 7, 105533237759, 158843678427)
def X4 : ℕ × ℕ × ℕ × ℕ × ℕ := (80000, 7, 6, 20234317751, 51224556978)
def X5 : ℕ × ℕ × ℕ × ℕ × ℕ := (100000, 6, 11, 137895877904, 132467542074)
def X6 : ℕ × ℕ × ℕ × ℕ × ℕ := (120000, 5, 7, 7632954815, 1557951003)
def X7 : ℕ × ℕ × ℕ × ℕ × ℕ := (140000, 4, 3, 3485384720, 81004956228)
def X8 : ℕ × ℕ × ℕ × ℕ × ℕ := (160000, 5, 6, 14647177105, 19669649580)
def X9 : ℕ × ℕ × ℕ × ℕ × ℕ := (180000, 3, 7, 107445516970, 101223276399)
def X10 : ℕ × ℕ × ℕ × ℕ × ℕ := (200000, 1, 6, 67168244063, 86882232612)
def X11 : ℕ × ℕ × ℕ × ℕ × ℕ := (206671, 0, 3, 109729221002, 121265474743)

lemma c0 : runV 413342 170852435649 20000 X0 = some X1 := by decide +kernel
lemma c1 : runV 413342 170852435649 20000 X1 = some X2 := by decide +kernel
lemma c2 : runV 413342 170852435649 20000 X2 = some X3 := by decide +kernel
lemma c3 : runV 413342 170852435649 20000 X3 = some X4 := by decide +kernel
lemma c4 : runV 413342 170852435649 20000 X4 = some X5 := by decide +kernel
lemma c5 : runV 413342 170852435649 20000 X5 = some X6 := by decide +kernel
lemma c6 : runV 413342 170852435649 20000 X6 = some X7 := by decide +kernel
lemma c7 : runV 413342 170852435649 20000 X7 = some X8 := by decide +kernel
lemma c8 : runV 413342 170852435649 20000 X8 = some X9 := by decide +kernel
lemma c9 : runV 413342 170852435649 20000 X9 = some X10 := by decide +kernel
lemma c10 : runV 413342 170852435649 6671 X10 = some X11 := by decide +kernel

lemma T_witness : T 413342 % 413343 ^ 2 = 0 := by
  rw [show (413343 : ℕ) ^ 2 = 170852435649 by norm_num]
  apply Nat.mod_eq_zero_of_dvd
  have h0 : Inv 413342 170852435649 X0 := ⟨1, 1, by norm_num, by simp [X0, term], by norm_num [X0], by simp [X0]⟩
  have h1 := (runV_inv c0 h0).1
  have h2 := (runV_inv c1 h1).1
  have h3 := (runV_inv c2 h2).1
  have h4 := (runV_inv c3 h3).1
  have h5 := (runV_inv c4 h4).1
  have h6 := (runV_inv c5 h5).1
  have h7 := (runV_inv c6 h6).1
  have h8 := (runV_inv c7 h7).1
  have h9 := (runV_inv c8 h8).1
  have h10 := (runV_inv c9 h9).1
  have h11 := (runV_inv c10 h10).1
  exact dvd_T_of_inv (K := 206671) (by norm_num) h11 (by rw [(runV_inv c10 h10).2]; norm_num [X10, X11]) (by norm_num) (by norm_num [X11])

end OMA.S_oeis_a308482

open OMA.S_oeis_a308482 in
/-- 189 is not the only composite: `c = 413343 = 3^10·7` also satisfies
`T_{c-1} ≡ (c/3)·3^(c-1) (mod c^2)`, since `3 ∣ c` makes `(c/3) = 0` and `c^2 ∣ T_{c-1}`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308482.main) := by
  intro h
  have hc : (413343 : ℕ) = 189 := by
    refine (h 413343 (by norm_num) (by norm_num)).1 ?_
    have hj : jacobiSym ((413343 : ℕ) : ℤ) 3 = 0 := by
      rw [jacobiSym.mod_left]
      norm_num
    rw [hj, zero_mul]
    have hd : ((413343 : ℕ) : ℤ) ^ 2 ∣ ((T (413343 - 1) : ℕ) : ℤ) := by
      have := Nat.dvd_of_mod_eq_zero T_witness
      exact_mod_cast this
    exact (Int.modEq_zero_iff_dvd.2 hd)
  norm_num at hc
