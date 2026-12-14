import OMAStatements.S_mo_282234

namespace OMA.P_mo_282234

open OMA.S_mo_282234

/-! ### Section 1: 2D Vector Algebra -/

private lemma dot2_comm (p q : ℝ × ℝ) : dot2 p q = dot2 q p := by
  unfold dot2; ring

private lemma dot2_self_nonneg (p : ℝ × ℝ) : 0 ≤ dot2 p p := by
  unfold dot2; nlinarith

private lemma dot2_self_pos {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < dot2 p p := by
  rcases p with ⟨x, y⟩
  unfold dot2
  by_contra h
  have h0 : x * x + y * y ≤ 0 := le_of_not_gt h
  have hx : x = 0 := by nlinarith
  have hy : y = 0 := by nlinarith
  exact hp (Prod.ext hx hy)

private lemma dot2_add_left (p q r : ℝ × ℝ) : dot2 (p + q) r = dot2 p r + dot2 q r := by
  unfold dot2; simp; ring

private lemma dot2_add_right (p q r : ℝ × ℝ) : dot2 p (q + r) = dot2 p q + dot2 p r := by
  unfold dot2; simp; ring

private lemma dot2_sub_left (p q r : ℝ × ℝ) : dot2 (p - q) r = dot2 p r - dot2 q r := by
  unfold dot2; simp; ring

private lemma dot2_sub_right (p q r : ℝ × ℝ) : dot2 p (q - r) = dot2 p q - dot2 p r := by
  unfold dot2; simp; ring

private lemma dot2_smul_left (t : ℝ) (p q : ℝ × ℝ) : dot2 (t • p) q = t * dot2 p q := by
  unfold dot2; simp; ring

private lemma dot2_smul_right (t : ℝ) (p q : ℝ × ℝ) : dot2 p (t • q) = t * dot2 p q := by
  unfold dot2; simp; ring

private lemma dot2_neg_left (p q : ℝ × ℝ) : dot2 (-p) q = -dot2 p q := by
  unfold dot2; simp; ring

private lemma dot2_neg_right (p q : ℝ × ℝ) : dot2 p (-q) = -dot2 p q := by
  unfold dot2; simp; ring

private lemma cross2_self (p : ℝ × ℝ) : cross2 p p = 0 := by
  unfold cross2; ring

private lemma cross2_antisymm (p q : ℝ × ℝ) : cross2 p q = -cross2 q p := by
  unfold cross2; ring

private lemma cross2_add_left (p q r : ℝ × ℝ) : cross2 (p + q) r = cross2 p r + cross2 q r := by
  unfold cross2; simp; ring

private lemma cross2_add_right (p q r : ℝ × ℝ) : cross2 p (q + r) = cross2 p q + cross2 p r := by
  unfold cross2; simp; ring

private lemma cross2_sub_left (p q r : ℝ × ℝ) : cross2 (p - q) r = cross2 p r - cross2 q r := by
  unfold cross2; simp; ring

private lemma cross2_sub_right (p q r : ℝ × ℝ) : cross2 p (q - r) = cross2 p q - cross2 p r := by
  unfold cross2; simp; ring

private lemma cross2_smul_left (t : ℝ) (p q : ℝ × ℝ) : cross2 (t • p) q = t * cross2 p q := by
  unfold cross2; simp; ring

private lemma cross2_smul_right (t : ℝ) (p q : ℝ × ℝ) : cross2 p (t • q) = t * cross2 p q := by
  unfold cross2; simp; ring

private lemma cross2_decomp (e₁ e₂ w : ℝ × ℝ) (h : cross2 e₁ e₂ ≠ 0) :
    w = (cross2 w e₂ / cross2 e₁ e₂) • e₁ + (cross2 e₁ w / cross2 e₁ e₂) • e₂ := by
  rcases e₁ with ⟨x₁, y₁⟩
  rcases e₂ with ⟨x₂, y₂⟩
  rcases w with ⟨wx, wy⟩
  unfold cross2 at h ⊢
  dsimp only at h ⊢
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  ext <;> dsimp only
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]; ring

private lemma dot2_cross2_identity (u v w : ℝ × ℝ) :
    dot2 u v * cross2 u w - dot2 u w * cross2 u v = dot2 u u * cross2 v w := by
  unfold dot2 cross2; ring

private lemma quad_all_nonobtuse_eq_zero (A B C D : ℝ × ℝ)
    (hcA : 0 < cross2 (B - A) (D - A))
    (hcB : 0 < cross2 (C - B) (A - B))
    (hcC : 0 < cross2 (D - C) (B - C))
    (hcD : 0 < cross2 (A - D) (C - D))
    (hdA : 0 ≤ dot2 (B - A) (D - A))
    (hdB : 0 ≤ dot2 (C - B) (A - B))
    (hdC : 0 ≤ dot2 (D - C) (B - C))
    (hdD : 0 ≤ dot2 (A - D) (C - D)) :
    dot2 (B - A) (D - A) = 0 ∧ dot2 (C - B) (A - B) = 0 ∧
    dot2 (D - C) (B - C) = 0 ∧ dot2 (A - D) (C - D) = 0 := by
  have hneDA : D - A ≠ 0 := by
    intro h; rw [h] at hcA; unfold cross2 at hcA; simp at hcA
  have hneBA : B - A ≠ 0 := by
    intro h; rw [h] at hcA; unfold cross2 at hcA; simp at hcA
  have hneCB : C - B ≠ 0 := by
    intro h; rw [h] at hcB; unfold cross2 at hcB; simp at hcB
  have hneDC : D - C ≠ 0 := by
    intro h; rw [h] at hcC; unfold cross2 at hcC; simp at hcC
  set a := dot2 (B - A) (D - A)
  set a' := cross2 (B - A) (D - A)
  set b := dot2 (C - B) (A - B)
  set b' := cross2 (C - B) (A - B)
  set c := dot2 (D - C) (B - C)
  set c' := cross2 (D - C) (B - C)
  set d := dot2 (A - D) (C - D)
  set d' := cross2 (A - D) (C - D)
  set u₁ := a * b - a' * b'
  set v₁ := a * b' + a' * b
  set u₂ := c * d - c' * d'
  set v₂ := c * d' + c' * d
  have hre : u₁ * u₂ - v₁ * v₂ =
      dot2 (D - A) (D - A) * dot2 (B - A) (B - A) *
      dot2 (C - B) (C - B) * dot2 (D - C) (D - C) := by
    simp only [u₁, v₁, u₂, v₂, a, a', b, b', c, c', d, d', dot2, cross2,
      Prod.fst_sub, Prod.snd_sub]
    ring
  have him : u₁ * v₂ + v₁ * u₂ = 0 := by
    simp only [u₁, v₁, u₂, v₂, a, a', b, b', c, c', d, d', dot2, cross2,
      Prod.fst_sub, Prod.snd_sub]
    ring
  have hpos : 0 < u₁ * u₂ - v₁ * v₂ := by
    rw [hre]
    exact mul_pos (mul_pos (mul_pos (dot2_self_pos hneDA) (dot2_self_pos hneBA))
      (dot2_self_pos hneCB)) (dot2_self_pos hneDC)
  have hv1 : 0 ≤ v₁ := by
    have : 0 ≤ a * b' := mul_nonneg hdA (le_of_lt hcB)
    have : 0 ≤ a' * b := mul_nonneg (le_of_lt hcA) hdB
    linarith
  have hv2 : 0 ≤ v₂ := by
    have : 0 ≤ c * d' := mul_nonneg hdC (le_of_lt hcD)
    have : 0 ≤ c' * d := mul_nonneg (le_of_lt hcC) hdD
    linarith
  have hv1_zero : v₁ = 0 := by
    by_contra h1
    have h1p : 0 < v₁ := lt_of_le_of_ne hv1 (Ne.symm h1)
    by_cases h2 : v₂ = 0
    · have hc0 : c = 0 := by
        have hcd1 : 0 ≤ c * d' := mul_nonneg hdC (le_of_lt hcD)
        have hcd2 : 0 ≤ c' * d := mul_nonneg (le_of_lt hcC) hdD
        have hcz : c * d' = 0 := by linarith
        exact (mul_eq_zero.mp hcz).resolve_right (ne_of_gt hcD)
      have hd0 : d = 0 := by
        have hcd1 : 0 ≤ c * d' := mul_nonneg hdC (le_of_lt hcD)
        have hcd2 : 0 ≤ c' * d := mul_nonneg (le_of_lt hcC) hdD
        have hdz : c' * d = 0 := by linarith
        exact (mul_eq_zero.mp hdz).resolve_left (ne_of_gt hcC)
      have hu2 : u₂ < 0 := by
        have hcd : 0 < c' * d' := mul_pos hcC hcD
        show c * d - c' * d' < 0; rw [hc0, hd0]; linarith
      have hprod : v₁ * u₂ < 0 := mul_neg_of_pos_of_neg h1p hu2
      rw [h2, mul_zero, zero_add] at him
      linarith
    · have h2p : 0 < v₂ := lt_of_le_of_ne hv2 (Ne.symm h2)
      have hmul : v₁ * (u₁ * u₂) = -(u₁ * u₁ * v₂) := by linear_combination u₁ * him
      have hneg : v₁ * (u₁ * u₂) ≤ 0 := by
        rw [hmul]
        have : 0 ≤ u₁ * u₁ * v₂ := mul_nonneg (mul_self_nonneg u₁) hv2
        linarith
      have hu12 : u₁ * u₂ ≤ 0 := nonpos_of_mul_nonpos_right hneg h1p
      have hv12 : 0 < v₁ * v₂ := mul_pos h1p h2p
      linarith
  have hv2_zero : v₂ = 0 := by
    by_contra h2
    have h2p : 0 < v₂ := lt_of_le_of_ne hv2 (Ne.symm h2)
    have ha0 : a = 0 := by
      have hab1 : 0 ≤ a * b' := mul_nonneg hdA (le_of_lt hcB)
      have hab2 : 0 ≤ a' * b := mul_nonneg (le_of_lt hcA) hdB
      have haz : a * b' = 0 := by linarith
      exact (mul_eq_zero.mp haz).resolve_right (ne_of_gt hcB)
    have hb0 : b = 0 := by
      have hab1 : 0 ≤ a * b' := mul_nonneg hdA (le_of_lt hcB)
      have hab2 : 0 ≤ a' * b := mul_nonneg (le_of_lt hcA) hdB
      have hbz : a' * b = 0 := by linarith
      exact (mul_eq_zero.mp hbz).resolve_left (ne_of_gt hcA)
    have hu1 : u₁ < 0 := by
      have hab : 0 < a' * b' := mul_pos hcA hcB
      show a * b - a' * b' < 0; rw [ha0, hb0]; linarith
    have hprod : u₁ * v₂ < 0 := mul_neg_of_neg_of_pos hu1 h2p
    rw [hv1_zero, zero_mul, add_zero] at him
    linarith
  have ha0 : a = 0 := by
    have hab1 : 0 ≤ a * b' := mul_nonneg hdA (le_of_lt hcB)
    have hab2 : 0 ≤ a' * b := mul_nonneg (le_of_lt hcA) hdB
    have haz : a * b' = 0 := by linarith
    exact (mul_eq_zero.mp haz).resolve_right (ne_of_gt hcB)
  have hb0 : b = 0 := by
    have hab1 : 0 ≤ a * b' := mul_nonneg hdA (le_of_lt hcB)
    have hab2 : 0 ≤ a' * b := mul_nonneg (le_of_lt hcA) hdB
    have hbz : a' * b = 0 := by linarith
    exact (mul_eq_zero.mp hbz).resolve_left (ne_of_gt hcA)
  have hc0 : c = 0 := by
    have hcd1 : 0 ≤ c * d' := mul_nonneg hdC (le_of_lt hcD)
    have hcd2 : 0 ≤ c' * d := mul_nonneg (le_of_lt hcC) hdD
    have hcz : c * d' = 0 := by linarith
    exact (mul_eq_zero.mp hcz).resolve_right (ne_of_gt hcD)
  have hd0 : d = 0 := by
    have hcd1 : 0 ≤ c * d' := mul_nonneg hdC (le_of_lt hcD)
    have hcd2 : 0 ≤ c' * d := mul_nonneg (le_of_lt hcC) hdD
    have hdz : c' * d = 0 := by linarith
    exact (mul_eq_zero.mp hdz).resolve_left (ne_of_gt hcC)
  exact ⟨ha0, hb0, hc0, hd0⟩

/-! ### Section 2: Cyclic Indexing on `Fin n` -/

private lemma nextIdx_val {n : ℕ} (i : Fin n) : (nextIdx i).val = (i.val + 1) % n := rfl

private lemma prevIdx_val {n : ℕ} (i : Fin n) : (prevIdx i).val = (i.val + n - 1) % n := rfl

private lemma shiftIdx_val {n : ℕ} (i : Fin n) (m : ℕ) : (shiftIdx i m).val = (i.val + m) % n := rfl

private lemma nextIdx_prevIdx {n : ℕ} (i : Fin n) : nextIdx (prevIdx i) = i := by
  ext
  simp only [nextIdx_val, prevIdx_val]
  have hi := i.isLt
  have h1 : (i.val + n - 1) % n + 1 ≡ (i.val + n - 1) + 1 [MOD n] :=
    Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
  rw [Nat.ModEq] at h1
  rw [h1]
  have h2 : i.val + n - 1 + 1 = i.val + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma prevIdx_nextIdx {n : ℕ} (i : Fin n) : prevIdx (nextIdx i) = i := by
  ext
  simp only [nextIdx_val, prevIdx_val]
  have hi := i.isLt
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have h2 : i.val + 1 + n - 1 = i.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have h2 : i.val + 1 = n := by omega
    rw [h2, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma nextIdx_injective {n : ℕ} : Function.Injective (@nextIdx n) := by
  intro a b h
  have := congrArg prevIdx h
  simpa [prevIdx_nextIdx] using this

private lemma prevIdx_injective {n : ℕ} : Function.Injective (@prevIdx n) := by
  intro a b h
  have := congrArg nextIdx h
  simpa [nextIdx_prevIdx] using this

private lemma nextIdx_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : nextIdx i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextIdx_val] at hv
  have hi := i.isLt
  by_cases h1 : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have h2 : i.val + 1 = n := by omega
    rw [h2, Nat.mod_self] at hv; omega

private lemma prevIdx_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : prevIdx i ≠ i := by
  intro h
  exact nextIdx_ne_self hn (prevIdx i) (by rw [nextIdx_prevIdx, h])

private lemma nextIdx_ne_prevIdx {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : nextIdx i ≠ prevIdx i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextIdx_val, prevIdx_val] at hv
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at hv
    simp only [zero_add] at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · by_cases h1 : i.val + 1 < n
    · have h2 : (i.val + n - 1) % n = i.val - 1 := by
        have : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, h2] at hv; omega
    · have h2 : i.val + 1 = n := by omega
      have h3 : (i.val + n - 1) % n = i.val - 1 := by
        have : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2, Nat.mod_self, h3] at hv; omega

private lemma shiftIdx_zero {n : ℕ} (i : Fin n) : shiftIdx i 0 = i := by
  ext; simp [shiftIdx_val, Nat.mod_eq_of_lt i.isLt]

private lemma shiftIdx_one {n : ℕ} (i : Fin n) : shiftIdx i 1 = nextIdx i := rfl

private lemma shiftIdx_succ {n : ℕ} (i : Fin n) (m : ℕ) :
    shiftIdx i (m + 1) = nextIdx (shiftIdx i m) := by
  ext; simp only [shiftIdx_val, nextIdx_val]
  rw [Nat.mod_add_mod, add_assoc]

private lemma shiftIdx_add {n : ℕ} (i : Fin n) (m₁ m₂ : ℕ) :
    shiftIdx (shiftIdx i m₁) m₂ = shiftIdx i (m₁ + m₂) := by
  ext; simp only [shiftIdx_val]
  rw [Nat.mod_add_mod, add_assoc]

private lemma prevIdx_shiftIdx_succ {n : ℕ} (i : Fin n) (m : ℕ) :
    prevIdx (shiftIdx i (m + 1)) = shiftIdx i m := by
  rw [shiftIdx_succ, prevIdx_nextIdx]

private lemma ccwDist_lt {n : ℕ} (a b : Fin n) : ccwDist a b < n :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

private lemma shiftIdx_ccwDist {n : ℕ} (a b : Fin n) : shiftIdx a (ccwDist a b) = b := by
  ext
  simp only [shiftIdx_val, ccwDist]
  rw [Nat.add_mod_mod]
  have ha := a.isLt
  have hb := b.isLt
  have h1 : a.val + (b.val + n - a.val) = b.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma ccwDist_shiftIdx {n : ℕ} (a : Fin n) {m : ℕ} (hm : m < n) :
    ccwDist a (shiftIdx a m) = m := by
  simp only [ccwDist, shiftIdx_val]
  have ha := a.isLt
  by_cases h : a.val + m < n
  · rw [Nat.mod_eq_of_lt h]
    have h1 : a.val + m + n - a.val = m + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
  · have h1 : (a.val + m) % n = a.val + m - n := by
      calc (a.val + m) % n = ((a.val + m - n) + n) % n := by congr 1; omega
        _ = (a.val + m - n) % n := Nat.add_mod_right _ _
        _ = a.val + m - n := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : a.val + m - n + n - a.val = m := by omega
    rw [h2, Nat.mod_eq_of_lt hm]

private lemma ccwDist_self {n : ℕ} (a : Fin n) : ccwDist a a = 0 := by
  simpa [shiftIdx_zero] using ccwDist_shiftIdx a (Nat.zero_lt_of_lt a.isLt)

private lemma ccwDist_eq_zero_iff {n : ℕ} (a b : Fin n) : ccwDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    have := shiftIdx_ccwDist a b
    rw [h, shiftIdx_zero] at this
    exact this
  · intro h; subst h; exact ccwDist_self a

private lemma ccwDist_pos_of_ne {n : ℕ} {a b : Fin n} (h : a ≠ b) : 0 < ccwDist a b :=
  Nat.pos_of_ne_zero (fun h0 => h ((ccwDist_eq_zero_iff a b).mp h0))

private lemma ccwDist_symm {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    ccwDist a b + ccwDist b a = n := by
  have ha := a.isLt
  have hb := b.isLt
  have hne : a.val ≠ b.val := fun hv => h (Fin.ext hv)
  unfold ccwDist
  by_cases hlt : a.val < b.val
  · have h1 : (b.val + n - a.val) % n = b.val - a.val := by
      have : b.val + n - a.val = (b.val - a.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (a.val + n - b.val) % n = a.val + n - b.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  · have hgt : b.val < a.val := by omega
    have h1 : (b.val + n - a.val) % n = b.val + n - a.val :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : (a.val + n - b.val) % n = a.val - b.val := by
      have : a.val + n - b.val = (a.val - b.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega

private lemma shiftIdx_inj_of_lt {n : ℕ} (a : Fin n) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < n) (hm₂ : m₂ < n) (h : shiftIdx a m₁ = shiftIdx a m₂) : m₁ = m₂ := by
  have h1 := ccwDist_shiftIdx a hm₁
  have h2 := ccwDist_shiftIdx a hm₂
  rw [h] at h1
  omega

private lemma shiftIdx_eq_self_iff {n : ℕ} (a : Fin n) {m : ℕ} (hm : m < n) :
    shiftIdx a m = a ↔ m = 0 := by
  constructor
  · intro h
    exact shiftIdx_inj_of_lt a hm (Nat.zero_lt_of_lt a.isLt) (by simpa [shiftIdx_zero] using h)
  · intro h; subst h; exact shiftIdx_zero a

private lemma ccwDist_nextIdx {n : ℕ} (hn : 2 ≤ n) (a : Fin n) : ccwDist a (nextIdx a) = 1 :=
  ccwDist_shiftIdx a (by omega)

private lemma ccwDist_prevIdx {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    ccwDist a (prevIdx a) = n - 1 := by
  have hne : a ≠ prevIdx a := (prevIdx_ne_self hn a).symm
  have hsym := ccwDist_symm hne
  have h1 : ccwDist (prevIdx a) a = 1 := by
    simpa [nextIdx_prevIdx] using ccwDist_nextIdx hn (prevIdx a)
  omega

private lemma prevIdx_eq_shiftIdx {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    prevIdx a = shiftIdx a (n - 1) := by
  rw [← ccwDist_prevIdx hn a, shiftIdx_ccwDist]

private lemma ccwDist_add_shiftIdx {n : ℕ} (a : Fin n) {m₁ m₂ : ℕ}
    (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ < n) :
    ccwDist (shiftIdx a m₁) (shiftIdx a m₂) = m₂ - m₁ := by
  have h : shiftIdx (shiftIdx a m₁) (m₂ - m₁) = shiftIdx a m₂ := by
    rw [shiftIdx_add, Nat.add_sub_cancel' hm₁]
  rw [← h, ccwDist_shiftIdx _ (by omega)]

private lemma shiftIdx_n {n : ℕ} (a : Fin n) : shiftIdx a n = a := by
  ext; simp [shiftIdx_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private lemma ccwDist_shiftIdx_wrap {n : ℕ} (a : Fin n) {m₁ m₂ : ℕ}
    (h1 : m₂ < m₁) (hm₁ : m₁ < n) :
    ccwDist (shiftIdx a m₁) (shiftIdx a m₂) = n + m₂ - m₁ := by
  have h : shiftIdx (shiftIdx a m₁) (n + m₂ - m₁) = shiftIdx a m₂ := by
    rw [shiftIdx_add]
    have hadd : m₁ + (n + m₂ - m₁) = n + m₂ := by omega
    rw [hadd]
    ext; simp only [shiftIdx_val]
    have : a.val + (n + m₂) = (a.val + m₂) + n := by omega
    rw [this, Nat.add_mod_right]
  rw [← h, ccwDist_shiftIdx _ (by omega)]

/-! ### Section 3: Convex Polygon Geometry -/

private lemma convex_vertex_injective {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) : Function.Injective v := by
  intro a b hab
  by_contra hne
  by_cases hnext : b = nextIdx a
  · have h3 := hv.1
    let c : Fin n := nextIdx (nextIdx a)
    have hca : c ≠ a := by
      intro h
      have h1 := ccwDist_shiftIdx a (m := 2) (by omega)
      have hc : shiftIdx a 2 = c := by simp [c, shiftIdx_succ, shiftIdx_zero]
      rw [hc, h, ccwDist_self] at h1; omega
    have hcb : c ≠ nextIdx a := nextIdx_ne_self (by omega) (nextIdx a)
    have hpos := hv.2 a c hca hcb
    rw [← hnext, ← hab, sub_self] at hpos
    unfold cross2 at hpos; simp at hpos
  · have hpos := hv.2 a b (Ne.symm hne) hnext
    rw [hab, sub_self] at hpos
    unfold cross2 at hpos; simp at hpos

private lemma convex_vertex_ne {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) {i j : Fin n} (hij : i ≠ j) : v i ≠ v j :=
  fun h => hij (convex_vertex_injective hv h)

private lemma vertex_mem_polygonSet {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) (k : Fin n) : v k ∈ polygonSet v := by
  intro i
  by_cases h1 : k = i
  · subst h1; rw [sub_self]; unfold cross2; simp
  · by_cases h2 : k = nextIdx i
    · subst h2; rw [cross2_self]
    · exact le_of_lt (hv.2 i k h1 h2)

private lemma edgeSeg_subset_polygonSet {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) (i : Fin n) : edgeSeg v i ⊆ polygonSet v := by
  rintro p ⟨t, ht0, ht1, rfl⟩ j
  have h1 : 0 ≤ cross2 (v (nextIdx j) - v j) (v i - v j) := vertex_mem_polygonSet hv i j
  have h2 : 0 ≤ cross2 (v (nextIdx j) - v j) (v (nextIdx i) - v j) :=
    vertex_mem_polygonSet hv (nextIdx i) j
  have heq : ((1 - t) • v i + t • v (nextIdx i)) - v j =
      (1 - t) • (v i - v j) + t • (v (nextIdx i) - v j) := by
    ext <;> simp <;> ring
  rw [heq, cross2_add_right, cross2_smul_right, cross2_smul_right]
  nlinarith

private lemma edgeSeg_subset_polygonBoundary {n : ℕ} {v : Fin n → ℝ × ℝ} (i : Fin n) :
    edgeSeg v i ⊆ polygonBoundary v :=
  Set.subset_iUnion (edgeSeg v) i

private lemma polygonBoundary_subset_polygonSet {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) : polygonBoundary v ⊆ polygonSet v :=
  Set.iUnion_subset (edgeSeg_subset_polygonSet hv)

private lemma vertex_mem_edgeSeg_left {n : ℕ} (v : Fin n → ℝ × ℝ) (i : Fin n) :
    v i ∈ edgeSeg v i :=
  ⟨0, le_refl 0, zero_le_one, by simp⟩

private lemma vertex_mem_edgeSeg_right {n : ℕ} (v : Fin n → ℝ × ℝ) (i : Fin n) :
    v (nextIdx i) ∈ edgeSeg v i :=
  ⟨1, zero_le_one, le_refl 1, by simp⟩

private lemma vertex_mem_polygonBoundary {n : ℕ} (v : Fin n → ℝ × ℝ) (i : Fin n) :
    v i ∈ polygonBoundary v :=
  edgeSeg_subset_polygonBoundary i (vertex_mem_edgeSeg_left v i)

private lemma cross2_edge_eq_zero_of_mem_edgeSeg {n : ℕ} {v : Fin n → ℝ × ℝ} {i : Fin n}
    {p : ℝ × ℝ} (hp : p ∈ edgeSeg v i) :
    cross2 (v (nextIdx i) - v i) (p - v i) = 0 := by
  rcases hp with ⟨t, -, -, rfl⟩
  have heq : ((1 - t) • v i + t • v (nextIdx i)) - v i = t • (v (nextIdx i) - v i) := by
    ext <;> simp <;> ring
  rw [heq, cross2_smul_right, cross2_self, mul_zero]

private lemma cross2_strict_left_of_edge_interior {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) {i j : Fin n} (hij : j ≠ i) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < cross2 (v (nextIdx j) - v j) (((1 - t) • v i + t • v (nextIdx i)) - v j) := by
  have heq : ((1 - t) • v i + t • v (nextIdx i)) - v j =
      (1 - t) • (v i - v j) + t • (v (nextIdx i) - v j) := by
    ext <;> simp <;> ring
  rw [heq, cross2_add_right, cross2_smul_right, cross2_smul_right]
  have h1 : 0 ≤ cross2 (v (nextIdx j) - v j) (v i - v j) := vertex_mem_polygonSet hv i j
  have h2 : 0 ≤ cross2 (v (nextIdx j) - v j) (v (nextIdx i) - v j) :=
    vertex_mem_polygonSet hv (nextIdx i) j
  by_cases hi1 : i = nextIdx j
  · have hi2 : nextIdx i ≠ j := by
      intro h
      have h3 := hv.1
      rw [hi1] at h
      have : prevIdx (nextIdx (nextIdx j)) = prevIdx j := congrArg prevIdx h
      rw [prevIdx_nextIdx] at this
      exact nextIdx_ne_prevIdx h3 j this
    have hi3 : nextIdx i ≠ nextIdx j := by
      rw [← hi1]; exact nextIdx_ne_self (by omega) i
    have h2p : 0 < cross2 (v (nextIdx j) - v j) (v (nextIdx i) - v j) := hv.2 j (nextIdx i) hi2 hi3
    nlinarith
  · have h1p : 0 < cross2 (v (nextIdx j) - v j) (v i - v j) := hv.2 j i (Ne.symm hij) hi1
    nlinarith

private lemma edge_interior_not_mem_other_edge {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) {i j : Fin n} (hij : j ≠ i) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) • v i + t • v (nextIdx i)) ∉ edgeSeg v j := by
  intro hmem
  have h0 := cross2_edge_eq_zero_of_mem_edgeSeg hmem
  have hp := cross2_strict_left_of_edge_interior hv hij ht0 ht1
  linarith

private lemma edge_interior_ne_vertex {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) {i k : Fin n} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) • v i + t • v (nextIdx i)) ≠ v k := by
  intro heq
  by_cases hk : k = i
  · subst hk
    have hsub : t • (v (nextIdx k) - v k) = 0 := by
      have h1 : ((1 - t) • v k + t • v (nextIdx k)) - v k = 0 := sub_eq_zero.mpr heq
      have h2 : ((1 - t) • v k + t • v (nextIdx k)) - v k = t • (v (nextIdx k) - v k) := by
        ext <;> simp <;> ring
      rw [← h2]; exact h1
    have hvne : v (nextIdx k) - v k ≠ 0 :=
      sub_ne_zero.mpr (convex_vertex_ne hv (nextIdx_ne_self (by have := hv.1; omega) k))
    have ht0' : t = 0 := (smul_eq_zero.mp hsub).resolve_right hvne
    linarith
  · exact edge_interior_not_mem_other_edge hv hk ht0 ht1 (heq ▸ vertex_mem_edgeSeg_left v k)

private lemma vertex_not_mem_other_edge {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) {j k : Fin n} (h1 : k ≠ j) (h2 : k ≠ nextIdx j) :
    v k ∉ edgeSeg v j := by
  intro hmem
  have h0 := cross2_edge_eq_zero_of_mem_edgeSeg hmem
  have hp := hv.2 j k h1 h2
  linarith

private lemma edgeSeg_disjoint_of_nonadj {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) {i j : Fin n}
    (h1 : j ≠ i) (h2 : j ≠ nextIdx i) (h3 : i ≠ nextIdx j) :
    Disjoint (edgeSeg v i) (edgeSeg v j) := by
  rw [Set.disjoint_left]
  rintro p ⟨t, ht0, ht1, rfl⟩ hpj
  by_cases h0 : t = 0
  · subst h0; simp only [sub_zero, one_smul, zero_smul, add_zero] at hpj
    exact vertex_not_mem_other_edge hv (Ne.symm h1) h3 hpj
  · by_cases h1' : t = 1
    · subst h1'; simp only [sub_self, zero_smul, one_smul, zero_add] at hpj
      have hni : nextIdx i ≠ nextIdx j := fun h => h1 (nextIdx_injective h.symm)
      exact vertex_not_mem_other_edge hv (Ne.symm h2) hni hpj
    · exact edge_interior_not_mem_other_edge hv h1
        (lt_of_le_of_ne ht0 (Ne.symm h0)) (lt_of_le_of_ne ht1 h1') hpj

private lemma cross2_strict_of_ccw_order {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) (a : Fin n) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j < k) (hk : k < n) :
    0 < cross2 (v (shiftIdx a j) - v a) (v (shiftIdx a k) - v a) := by
  have hn := hv.1
  by_cases hj1 : j = 1
  · subst hj1
    rw [shiftIdx_one]
    have hka : shiftIdx a k ≠ a := by
      intro h; have := (shiftIdx_eq_self_iff a hk).mp h; omega
    have hkn : shiftIdx a k ≠ nextIdx a := by
      intro h
      rw [← shiftIdx_one] at h
      have := shiftIdx_inj_of_lt a hk (by omega) h
      omega
    exact hv.2 a (shiftIdx a k) hka hkn
  · set u := v (nextIdx a) - v a
    have hu_pos : 0 < dot2 u u :=
      dot2_self_pos (sub_ne_zero.mpr (convex_vertex_ne hv (nextIdx_ne_self (by omega) a)))
    have hdet_pos : ∀ m : ℕ, 2 ≤ m → m < n → 0 < cross2 u (v (shiftIdx a m) - v a) := by
      intro m hm2 hmn
      have hma : shiftIdx a m ≠ a := by
        intro h; have := (shiftIdx_eq_self_iff a hmn).mp h; omega
      have hmn' : shiftIdx a m ≠ nextIdx a := by
        intro h
        rw [← shiftIdx_one] at h
        have := shiftIdx_inj_of_lt a hmn (by omega) h
        omega
      exact hv.2 a (shiftIdx a m) hma hmn'
    have hconsec : ∀ m : ℕ, 1 ≤ m → m + 1 < n →
        0 < cross2 (v (shiftIdx a m) - v a) (v (shiftIdx a (m + 1)) - v a) := by
      intro m hm1 hm1n
      have ham : a ≠ shiftIdx a m := by
        intro h; have := (shiftIdx_eq_self_iff a (by omega)).mp h.symm; omega
      have ham1 : a ≠ nextIdx (shiftIdx a m) := by
        intro h
        rw [← shiftIdx_succ] at h
        have := (shiftIdx_eq_self_iff a hm1n).mp h.symm; omega
      have hpos := hv.2 (shiftIdx a m) a ham ham1
      rw [← shiftIdx_succ] at hpos
      have heq : cross2 (v (shiftIdx a (m + 1)) - v (shiftIdx a m)) (v a - v (shiftIdx a m)) =
          cross2 (v (shiftIdx a m) - v a) (v (shiftIdx a (m + 1)) - v a) := by
        unfold cross2; simp; ring
      linarith
    have hslope : ∀ d : ℕ, ∀ m : ℕ, 2 ≤ m → m + d + 1 < n →
        dot2 u (v (shiftIdx a (m + d + 1)) - v a) / cross2 u (v (shiftIdx a (m + d + 1)) - v a) <
        dot2 u (v (shiftIdx a m) - v a) / cross2 u (v (shiftIdx a m) - v a) := by
      intro d
      induction d with
      | zero =>
        intro m hm2 hmn
        have hd1 := hdet_pos m hm2 (by omega)
        have hd2 := hdet_pos (m + 1) (by omega) (by omega)
        have hc := hconsec m (by omega) (by omega)
        have hid := dot2_cross2_identity u (v (shiftIdx a m) - v a) (v (shiftIdx a (m + 1)) - v a)
        rw [div_lt_div_iff₀ hd2 hd1]
        nlinarith
      | succ d ih =>
        intro m hm2 hmn
        have hstep1 := ih m hm2 (by omega)
        have hd1 := hdet_pos (m + d + 1) (by omega) (by omega)
        have hd2 := hdet_pos (m + d + 2) (by omega) (by omega)
        have hc := hconsec (m + d + 1) (by omega) (by omega)
        have hid := dot2_cross2_identity u
          (v (shiftIdx a (m + d + 1)) - v a) (v (shiftIdx a (m + d + 2)) - v a)
        have hstep2 :
            dot2 u (v (shiftIdx a (m + d + 2)) - v a) /
              cross2 u (v (shiftIdx a (m + d + 2)) - v a) <
            dot2 u (v (shiftIdx a (m + d + 1)) - v a) /
              cross2 u (v (shiftIdx a (m + d + 1)) - v a) := by
          rw [div_lt_div_iff₀ hd2 hd1]
          nlinarith
        exact lt_trans hstep2 hstep1
    have hkd : j + (k - j - 1) + 1 = k := by omega
    have hsl := hslope (k - j - 1) j (by omega) (by omega)
    rw [hkd] at hsl
    have hdj := hdet_pos j (by omega) (by omega)
    have hdk := hdet_pos k (by omega) hk
    rw [div_lt_div_iff₀ hdk hdj] at hsl
    have hid := dot2_cross2_identity u (v (shiftIdx a j) - v a) (v (shiftIdx a k) - v a)
    nlinarith

private lemma cross2_strict_of_ccwDist {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) (a b c : Fin n)
    (hb : b ≠ a) (hbc : ccwDist a b < ccwDist a c) :
    0 < cross2 (v b - v a) (v c - v a) := by
  have h1 := cross2_strict_of_ccw_order hv a (ccwDist_pos_of_ne hb.symm) hbc (ccwDist_lt a c)
  simpa [shiftIdx_ccwDist] using h1

private lemma cross2_prev_next_pos {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) (c : Fin n) :
    0 < cross2 (v (nextIdx c) - v c) (v (prevIdx c) - v c) := by
  have hn := hv.1
  exact hv.2 c (prevIdx c) (prevIdx_ne_self (by omega) c) (nextIdx_ne_prevIdx hn c).symm

/-! ### Section 4: Radial Hit, Boundary Sliding, and Stuck Characterization -/

private lemma isRadialHit_self_of_nonincident_edge {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) {d i : Fin n} (hd1 : d ≠ i) (hd2 : d ≠ nextIdx i)
    {s p : ℝ × ℝ} (hs : s ∈ edgeSeg v i) :
    IsRadialHit v (v d) s p ↔ p = s := by
  have hpos : 0 < cross2 (v (nextIdx i) - v i) (v d - v i) := hv.2 i d hd1 hd2
  have hs0 : cross2 (v (nextIdx i) - v i) (s - v i) = 0 := cross2_edge_eq_zero_of_mem_edgeSeg hs
  have hray : ∀ t : ℝ, cross2 (v (nextIdx i) - v i) ((v d + t • (s - v d)) - v i) =
      (1 - t) * cross2 (v (nextIdx i) - v i) (v d - v i) := by
    intro t
    have heq : (v d + t • (s - v d)) - v i = (1 - t) • (v d - v i) + t • (s - v i) := by
      ext <;> simp <;> ring
    rw [heq, cross2_add_right, cross2_smul_right, cross2_smul_right, hs0, mul_zero, add_zero]
  constructor
  · rintro ⟨hp, t, ht1, rfl, -⟩
    have hnonneg : 0 ≤ cross2 (v (nextIdx i) - v i) ((v d + t • (s - v d)) - v i) := hp i
    rw [hray t] at hnonneg
    have ht_eq : t = 1 := by nlinarith
    rw [ht_eq, one_smul, add_sub_cancel]
  · intro hps
    rw [hps]
    refine ⟨edgeSeg_subset_polygonSet hv i hs, 1, le_refl 1, by simp, ?_⟩
    intro t' ht' hmem
    have hnonneg : 0 ≤ cross2 (v (nextIdx i) - v i) ((v d + t' • (s - v d)) - v i) := hmem i
    rw [hray t'] at hnonneg
    nlinarith

private lemma isRadialHit_vertex_self {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) {d c : Fin n} (hdc : d ≠ c) :
    IsRadialHit v (v d) (v c) (v c) := by
  have hn := hv.1
  by_cases h : d = nextIdx c
  · have h1 : d ≠ prevIdx c := by rw [h]; exact nextIdx_ne_prevIdx hn c
    have h2 : d ≠ nextIdx (prevIdx c) := by rw [nextIdx_prevIdx]; exact hdc
    have hmem : v c ∈ edgeSeg v (prevIdx c) := by
      simpa [nextIdx_prevIdx] using vertex_mem_edgeSeg_right v (prevIdx c)
    exact (isRadialHit_self_of_nonincident_edge hv h1 h2 hmem).mpr rfl
  · exact (isRadialHit_self_of_nonincident_edge hv hdc h (vertex_mem_edgeSeg_left v c)).mpr rfl

private lemma isRadialHit_dist_ge {n : ℕ} {v : Fin n → ℝ × ℝ} {x s p : ℝ × ℝ}
    (h : IsRadialHit v x s p) :
    dot2 (s - x) (s - x) ≤ dot2 (p - x) (p - x) := by
  rcases h with ⟨-, t, ht1, rfl, -⟩
  have hsub : x + t • (s - x) - x = t • (s - x) := by ext <;> simp
  rw [hsub, dot2_smul_left, dot2_smul_right]
  have hnn : 0 ≤ dot2 (s - x) (s - x) := dot2_self_nonneg _
  have ht2 : 1 ≤ t * t := by nlinarith
  calc dot2 (s - x) (s - x) = 1 * dot2 (s - x) (s - x) := by ring
    _ ≤ (t * t) * dot2 (s - x) (s - x) := mul_le_mul_of_nonneg_right ht2 hnn
    _ = t * (t * dot2 (s - x) (s - x)) := by ring

private lemma edgeSlide_dist_lt {n : ℕ} {v : Fin n → ℝ × ℝ} {g : Fin n} {x p₁ p₂ : ℝ × ℝ}
    (h : EdgeSlide v g x p₁ p₂) :
    dot2 (p₁ - x) (p₁ - x) < dot2 (p₂ - x) (p₂ - x) := by
  rcases h with ⟨i, a, b, t₁, t₂, -, -, ht12, -, rfl, rfl, hdir⟩
  have hpos : 0 < dot2 (((1 - t₁) • a + t₁ • b) - x) (b - a) := (hdir t₁ (le_refl t₁) ht12).2
  have hdiff : ((1 - t₂) • a + t₂ • b) - x =
      (((1 - t₁) • a + t₁ • b) - x) + (t₂ - t₁) • (b - a) := by
    ext <;> simp <;> ring
  rw [hdiff, dot2_add_left, dot2_add_right, dot2_add_right, dot2_smul_left, dot2_smul_right,
    dot2_smul_right, dot2_smul_left, dot2_comm (b - a)]
  have hnn : 0 ≤ dot2 (b - a) (b - a) := dot2_self_nonneg _
  have h1 : 0 < (t₂ - t₁) * dot2 (((1 - t₁) • a + t₁ • b) - x) (b - a) :=
    mul_pos (by linarith) hpos
  have h2 : 0 ≤ (t₂ - t₁) * ((t₂ - t₁) * dot2 (b - a) (b - a)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) hnn)
  linarith

private lemma slidesTo_dist_le {n : ℕ} {v : Fin n → ℝ × ℝ} {g : Fin n} {x p q : ℝ × ℝ}
    (h : SlidesTo v g x p q) :
    dot2 (p - x) (p - x) ≤ dot2 (q - x) (q - x) := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih => exact le_trans ih (le_of_lt (edgeSlide_dist_lt hstep))

private lemma reachesRestingPoint_ne_dog {n : ℕ} {v : Fin n → ℝ × ℝ} {g : Fin n}
    {x s q : ℝ × ℝ} (hsx : s ≠ x) (h : ReachesRestingPoint v g x s q) : q ≠ x := by
  rcases h with ⟨p, hrad, hsl, -⟩
  have hpos : 0 < dot2 (s - x) (s - x) := dot2_self_pos (sub_ne_zero.mpr hsx)
  have hle := le_trans (isRadialHit_dist_ge hrad) (slidesTo_dist_le hsl)
  intro hqx
  rw [hqx, sub_self] at hle
  have hzero : dot2 (0 : ℝ × ℝ) 0 = 0 := by unfold dot2; simp
  rw [hzero] at hle
  linarith

private lemma not_isStuck_of_edge_dir_pos {n : ℕ} {v : Fin n → ℝ × ℝ} {g : Fin n} {x : ℝ × ℝ}
    (i : Fin n) (a b : ℝ × ℝ)
    (hab : (a = v i ∧ b = v (nextIdx i)) ∨ (a = v (nextIdx i) ∧ b = v i))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hpos : 0 < dot2 (((1 - t) • a + t • b) - x) (b - a)) :
    ¬ IsStuck v g x ((1 - t) • a + t • b) := by
  intro hst
  have htan : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ((1 - t) • a + t • b) + ε • (b - a) ∈ polygonBoundary v := by
    refine ⟨1 - t, by linarith, fun ε hε0 hε1 => edgeSeg_subset_polygonBoundary i ?_⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨t + ε, by linarith, by linarith, ?_⟩
      ext <;> simp <;> ring
    · refine ⟨1 - (t + ε), by linarith, by linarith, ?_⟩
      ext <;> simp <;> ring
  have hle := hst.2.2 (b - a) htan
  linarith

private lemma isStuck_vertex_of_both_edges_le {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) {g c : Fin n} {x : ℝ × ℝ}
    (hcg : c ≠ g)
    (hnext : dot2 (v c - x) (v (nextIdx c) - v c) ≤ 0)
    (hprev : dot2 (v c - x) (v (prevIdx c) - v c) ≤ 0) :
    IsStuck v g x (v c) := by
  refine ⟨vertex_mem_polygonBoundary v c, convex_vertex_ne hv hcg, ?_⟩
  intro u ⟨δ, hδpos, hδ⟩
  -- Find ε ∈ (0, δ] keeping v c + ε • u strictly left of every edge j ∉ {c, prevIdx c}
  have hex : ∀ s : Finset (Fin n), ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
      ∀ j ∈ s, j ≠ c → j ≠ prevIdx c →
        0 < cross2 (v (nextIdx j) - v j) ((v c + ε • u) - v j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨δ, hδpos, le_refl δ, by simp⟩
    | @insert a s _ ih =>
      rcases ih with ⟨ε₁, hε1pos, hε1le, hs⟩
      by_cases ha : a = c ∨ a = prevIdx c
      · refine ⟨ε₁, hε1pos, hε1le, fun j hj h1 h2 => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · rcases ha with rfl | rfl <;> contradiction
        · exact hs j hjs h1 h2
      · push Not at ha
        have hna : c ≠ nextIdx a := fun h => ha.2 (by rw [h, prevIdx_nextIdx])
        have hca_pos : 0 < cross2 (v (nextIdx a) - v a) (v c - v a) := hv.2 a c ha.1.symm hna
        set d := cross2 (v (nextIdx a) - v a) u
        have hshrink : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
            ∀ j ∈ s, j ≠ c → j ≠ prevIdx c →
              0 < cross2 (v (nextIdx j) - v j) ((v c + ε • u) - v j) := by
          intro ε hεpos hεle j hjs h1 h2
          have hnj : c ≠ nextIdx j := fun h => h2 (by rw [h, prevIdx_nextIdx])
          have h0 := hv.2 j c h1.symm hnj
          have h1' := hs j hjs h1 h2
          have hlin1 : (v c + ε₁ • u) - v j = (v c - v j) + ε₁ • u := by ext <;> simp <;> ring
          have hlin : (v c + ε • u) - v j = (v c - v j) + ε • u := by ext <;> simp <;> ring
          rw [hlin1, cross2_add_right, cross2_smul_right] at h1'
          rw [hlin, cross2_add_right, cross2_smul_right]
          nlinarith
        by_cases hd : 0 ≤ d
        · refine ⟨ε₁, hε1pos, hε1le, fun j hj h1 h2 => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · have hlin : (v c + ε₁ • u) - v j = (v c - v j) + ε₁ • u := by ext <;> simp <;> ring
            rw [hlin, cross2_add_right, cross2_smul_right]
            nlinarith
          · exact hs j hjs h1 h2
        · have hdneg : d < 0 := lt_of_not_ge hd
          set ε₂ := min ε₁ (cross2 (v (nextIdx a) - v a) (v c - v a) / (2 * (-d)))
          have hε2pos : 0 < ε₂ := lt_min hε1pos (div_pos hca_pos (by linarith))
          have hε2le1 : ε₂ ≤ ε₁ := min_le_left _ _
          refine ⟨ε₂, hε2pos, le_trans hε2le1 hε1le, fun j hj h1 h2 => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · have hlin : (v c + ε₂ • u) - v j = (v c - v j) + ε₂ • u := by ext <;> simp <;> ring
            rw [hlin, cross2_add_right, cross2_smul_right]
            have hle : ε₂ ≤ cross2 (v (nextIdx j) - v j) (v c - v j) / (2 * (-d)) := min_le_right _ _
            have hmul : ε₂ * (2 * (-d)) ≤ cross2 (v (nextIdx j) - v j) (v c - v j) :=
              (le_div_iff₀ (by linarith)).mp hle
            nlinarith
          · exact hshrink ε₂ hε2pos hε2le1 j hjs h1 h2
  rcases hex Finset.univ with ⟨ε, hεpos, hεle, hall⟩
  have hmem : v c + ε • u ∈ polygonBoundary v := hδ ε hεpos hεle
  rw [polygonBoundary, Set.mem_iUnion] at hmem
  rcases hmem with ⟨j, hj⟩
  by_cases hjc : j = c
  · subst hjc
    rcases hj with ⟨t, ht0, -, hpt⟩
    have hu : ε • u = t • (v (nextIdx j) - v j) := by
      have h1 : (v j + ε • u) - v j = ((1 - t) • v j + t • v (nextIdx j)) - v j :=
        congrArg (fun z => z - v j) hpt
      have h2 : (v j + ε • u) - v j = ε • u := by ext <;> simp
      have h3 : ((1 - t) • v j + t • v (nextIdx j)) - v j = t • (v (nextIdx j) - v j) := by
        ext <;> simp <;> ring
      rw [← h2, ← h3]; exact h1
    have hdot := congrArg (dot2 (v j - x)) hu
    rw [dot2_smul_right, dot2_smul_right] at hdot
    nlinarith
  · by_cases hjp : j = prevIdx c
    · subst hjp
      rcases hj with ⟨t, -, ht1, hpt⟩
      rw [nextIdx_prevIdx] at hpt
      have hu : ε • u = (1 - t) • (v (prevIdx c) - v c) := by
        have h1 : (v c + ε • u) - v c = ((1 - t) • v (prevIdx c) + t • v c) - v c :=
          congrArg (fun z => z - v c) hpt
        have h2 : (v c + ε • u) - v c = ε • u := by ext <;> simp
        have h3 : ((1 - t) • v (prevIdx c) + t • v c) - v c = (1 - t) • (v (prevIdx c) - v c) := by
          ext <;> simp <;> ring
        rw [← h2, ← h3]; exact h1
      have hdot := congrArg (dot2 (v c - x)) hu
      rw [dot2_smul_right, dot2_smul_right] at hdot
      nlinarith
    · have h0 := cross2_edge_eq_zero_of_mem_edgeSeg hj
      have hpos := hall j (Finset.mem_univ j) hjc hjp
      linarith

/-! ### Section 5: Part 2 (`1`-Herdability Characterization) -/

private lemma isKHerdable_one_iff {n : ℕ} {v : Fin n → ℝ × ℝ} {g x₀ : Fin n} :
    IsKHerdable v g x₀ 1 ↔ x₀ ≠ g ∧ afterBark v g (v x₀) (polygonSet v \ {v x₀}) = ∅ := by
  constructor
  · rintro ⟨-, d, S, hdg, hd0, hS0, hSstep, -, hS1⟩
    have hx0 : d ⟨0, Nat.zero_lt_one⟩ = x₀ := hd0 Nat.zero_lt_one
    refine ⟨hx0 ▸ hdg ⟨0, Nat.zero_lt_one⟩, ?_⟩
    have h1 := hSstep ⟨0, Nat.zero_lt_one⟩
    rw [hx0, hS0] at h1
    rw [← h1]
    exact hS1
  · rintro ⟨hne, hempty⟩
    refine ⟨le_refl 1, fun _ => x₀,
      fun i => if i.val = 0 then polygonSet v \ {v x₀} else ∅,
      fun _ => hne, fun _ => rfl, rfl, ?_, ?_, rfl⟩
    · intro i
      have _ : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      simp [hempty]
    · intro i hi; omega

private lemma towardGate_of_ccw {n : ℕ} {g x₀ i : Fin n}
    (hlt : ccwDist x₀ i < ccwDist x₀ g) : towardGate g x₀ i = nextIdx i := by
  unfold towardGate; exact if_pos hlt

private lemma towardGate_of_cw {n : ℕ} {g x₀ i : Fin n}
    (hle : ccwDist x₀ g ≤ ccwDist x₀ i) : towardGate g x₀ i = prevIdx i := by
  unfold towardGate; exact if_neg (not_lt.mpr hle)

private lemma not_isStuck_on_ccw_edge {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) {g x₀ i : Fin n}
    (hdir : i = x₀ ∨ 0 < dot2 (v i - v x₀) (v (nextIdx i) - v i))
    {q : ℝ × ℝ} (hq : q ∈ edgeSeg v i) (hqx : q ≠ v x₀) (hqend : q ≠ v (nextIdx i)) :
    ¬ IsStuck v g (v x₀) q := by
  rcases hq with ⟨t, ht0, ht1, rfl⟩
  have htlt : t < 1 := by
    by_contra h
    have ht_eq : t = 1 := le_antisymm ht1 (le_of_not_gt h)
    apply hqend; rw [ht_eq]; simp
  have hvec : ((1 - t) • v i + t • v (nextIdx i)) - v x₀ =
      (v i - v x₀) + t • (v (nextIdx i) - v i) := by
    ext <;> simp <;> ring
  have hpos : 0 < dot2 (((1 - t) • v i + t • v (nextIdx i)) - v x₀) (v (nextIdx i) - v i) := by
    rw [hvec, dot2_add_left, dot2_smul_left]
    have hvne : v (nextIdx i) - v i ≠ 0 :=
      sub_ne_zero.mpr (convex_vertex_ne hv (nextIdx_ne_self (by have := hv.1; omega) i))
    have hsq : 0 < dot2 (v (nextIdx i) - v i) (v (nextIdx i) - v i) := dot2_self_pos hvne
    rcases hdir with rfl | hgt
    · have htpos : 0 < t := by
        by_contra h
        have ht_eq : t = 0 := le_antisymm (le_of_not_gt h) ht0
        apply hqx; rw [ht_eq]; simp
      rw [sub_self]; unfold dot2; simp
      exact mul_pos htpos hsq
    · nlinarith
  exact not_isStuck_of_edge_dir_pos i (v i) (v (nextIdx i)) (Or.inl ⟨rfl, rfl⟩) ht0 htlt hpos

private lemma not_isStuck_on_cw_edge {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) {g x₀ i : Fin n}
    (hdir : nextIdx i = x₀ ∨ 0 < dot2 (v (nextIdx i) - v x₀) (v i - v (nextIdx i)))
    {q : ℝ × ℝ} (hq : q ∈ edgeSeg v i) (hqx : q ≠ v x₀) (hqstart : q ≠ v i) :
    ¬ IsStuck v g (v x₀) q := by
  rcases hq with ⟨t, ht0, ht1, rfl⟩
  have htpos : 0 < t := by
    by_contra h
    have ht_eq : t = 0 := le_antisymm (le_of_not_gt h) ht0
    apply hqstart; rw [ht_eq]; simp
  set s := 1 - t
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s < 1 := by linarith
  have hpt : (1 - t) • v i + t • v (nextIdx i) = (1 - s) • v (nextIdx i) + s • v i := by
    ext <;> simp [s] <;> ring
  rw [hpt]
  have hvec : ((1 - s) • v (nextIdx i) + s • v i) - v x₀ =
      (v (nextIdx i) - v x₀) + s • (v i - v (nextIdx i)) := by
    ext <;> simp <;> ring
  have hpos : 0 < dot2 (((1 - s) • v (nextIdx i) + s • v i) - v x₀) (v i - v (nextIdx i)) := by
    rw [hvec, dot2_add_left, dot2_smul_left]
    have hvne : v i - v (nextIdx i) ≠ 0 :=
      sub_ne_zero.mpr (convex_vertex_ne hv (nextIdx_ne_self (by have := hv.1; omega) i).symm)
    have hsq : 0 < dot2 (v i - v (nextIdx i)) (v i - v (nextIdx i)) := dot2_self_pos hvne
    rcases hdir with hni | hgt
    · have hspos : 0 < s := by
        by_contra h
        have hs_eq : s = 0 := le_antisymm (le_of_not_gt h) hs0
        apply hqx; rw [hpt, hs_eq, hni]; simp
      rw [hni] at hsq ⊢
      have hzero : dot2 (v x₀ - v x₀) (v i - v x₀) = 0 := by rw [sub_self]; unfold dot2; simp
      rw [hzero, zero_add]
      exact mul_pos hspos hsq
    · nlinarith
  exact not_isStuck_of_edge_dir_pos i (v (nextIdx i)) (v i) (Or.inr ⟨rfl, rfl⟩) hs0 hs1 hpos

private lemma one_herdable_iff {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) (g x₀ : Fin n) (hxg : x₀ ≠ g) :
    IsKHerdable v g x₀ 1 ↔
      ∀ i : Fin n, i ≠ x₀ → i ≠ g →
        0 < dot2 (v i - v x₀) (v (towardGate g x₀ i) - v i) := by
  rw [isKHerdable_one_iff]
  have hn := hv.1
  constructor
  · rintro ⟨-, hempty⟩ i hix hig
    by_contra hle
    push Not at hle
    have hdg : 0 < ccwDist x₀ g := ccwDist_pos_of_ne hxg
    have hdi : 0 < ccwDist x₀ i := ccwDist_pos_of_ne hix.symm
    have hdig : ccwDist x₀ i ≠ ccwDist x₀ g := by
      intro h
      have := shiftIdx_ccwDist x₀ i
      rw [h, shiftIdx_ccwDist] at this
      exact hig this.symm
    by_cases hccw : ccwDist x₀ i < ccwDist x₀ g
    · -- Take minimum m ∈ (0, ccwDist x₀ g) with dot2 (v w_m - v x₀) (v w_{m+1} - v w_m) ≤ 0
      have hex : ∃ m : ℕ, 0 < m ∧ m < ccwDist x₀ g ∧
          dot2 (v (shiftIdx x₀ m) - v x₀) (v (nextIdx (shiftIdx x₀ m)) - v (shiftIdx x₀ m)) ≤ 0 := by
        refine ⟨ccwDist x₀ i, hdi, hccw, ?_⟩
        rw [shiftIdx_ccwDist]
        rwa [towardGate_of_ccw hccw] at hle
      classical
      let m := Nat.find hex
      have hm : 0 < m ∧ m < ccwDist x₀ g ∧
          dot2 (v (shiftIdx x₀ m) - v x₀) (v (nextIdx (shiftIdx x₀ m)) - v (shiftIdx x₀ m)) ≤ 0 :=
        Nat.find_spec hex
      set c := shiftIdx x₀ m
      have hmn : m < n := lt_trans hm.2.1 (ccwDist_lt x₀ g)
      have hcx : c ≠ x₀ := by
        intro h; have := (shiftIdx_eq_self_iff x₀ hmn).mp h; omega
      have hcg : c ≠ g := by
        intro h
        have h1 := ccwDist_shiftIdx x₀ hmn
        rw [show shiftIdx x₀ m = c from rfl, h] at h1; omega
      have hprev_le : dot2 (v c - v x₀) (v (prevIdx c) - v c) ≤ 0 := by
        have hpc : prevIdx c = shiftIdx x₀ (m - 1) := by
          have : m = (m - 1) + 1 := by omega
          conv_lhs => rw [show c = shiftIdx x₀ ((m - 1) + 1) by rw [← this]]
          exact prevIdx_shiftIdx_succ x₀ (m - 1)
        rw [hpc]
        by_cases hm1 : m = 1
        · rw [hm1, Nat.sub_self, shiftIdx_zero]
          have : dot2 (v c - v x₀) (v x₀ - v c) = -dot2 (v c - v x₀) (v c - v x₀) := by
            unfold dot2; simp; ring
          rw [this]
          linarith [dot2_self_nonneg (v c - v x₀)]
        · have hlt : m - 1 < m := by omega
          have hnot := Nat.find_min hex hlt
          push Not at hnot
          have hpos := hnot (by omega) (by omega)
          have hnc : nextIdx (shiftIdx x₀ (m - 1)) = c := by
            rw [← shiftIdx_succ, show m - 1 + 1 = m by omega]
          rw [hnc] at hpos
          have heq : dot2 (v c - v x₀) (v (shiftIdx x₀ (m - 1)) - v c) =
              -dot2 (v (shiftIdx x₀ (m - 1)) - v x₀) (v c - v (shiftIdx x₀ (m - 1))) -
              dot2 (v c - v (shiftIdx x₀ (m - 1))) (v c - v (shiftIdx x₀ (m - 1))) := by
            unfold dot2; simp; ring
          rw [heq]
          linarith [dot2_self_nonneg (v c - v (shiftIdx x₀ (m - 1)))]
      have hst : IsStuck v g (v x₀) (v c) := isStuck_vertex_of_both_edges_le hv hcg hm.2.2 hprev_le
      have hmem : v c ∈ afterBark v g (v x₀) (polygonSet v \ {v x₀}) :=
        ⟨convex_vertex_ne hv hcg, v c, ⟨vertex_mem_polygonSet hv c, convex_vertex_ne hv hcx⟩,
          v c, isRadialHit_vertex_self hv hcx.symm, Relation.ReflTransGen.refl, Or.inr hst⟩
      rw [hempty] at hmem
      exact hmem
    · -- CW chain: ccwDist x₀ g < ccwDist x₀ i, so 0 < ccwDist i x₀ < ccwDist g x₀
      have hgt : ccwDist x₀ g < ccwDist x₀ i := by omega
      have hsym_g := ccwDist_symm hxg
      have hsym_i := ccwDist_symm hix.symm
      -- Parameterize CW chain from x₀ by m ∈ (0, ccwDist g x₀): vertex is shiftIdx x₀ (n - m)
      have hex : ∃ m : ℕ, 0 < m ∧ m < ccwDist g x₀ ∧
          dot2 (v (shiftIdx x₀ (n - m)) - v x₀)
            (v (prevIdx (shiftIdx x₀ (n - m))) - v (shiftIdx x₀ (n - m))) ≤ 0 := by
        refine ⟨ccwDist i x₀, ccwDist_pos_of_ne hix, by omega, ?_⟩
        have hidx : shiftIdx x₀ (n - ccwDist i x₀) = i := by
          have : n - ccwDist i x₀ = ccwDist x₀ i := by omega
          rw [this, shiftIdx_ccwDist]
        rw [hidx]
        rwa [towardGate_of_cw (le_of_lt hgt)] at hle
      classical
      let m := Nat.find hex
      have hm : 0 < m ∧ m < ccwDist g x₀ ∧
          dot2 (v (shiftIdx x₀ (n - m)) - v x₀)
            (v (prevIdx (shiftIdx x₀ (n - m))) - v (shiftIdx x₀ (n - m))) ≤ 0 :=
        Nat.find_spec hex
      set c := shiftIdx x₀ (n - m)
      have hmn : n - m < n := by omega
      have hcx : c ≠ x₀ := by
        intro h; have := (shiftIdx_eq_self_iff x₀ hmn).mp h; omega
      have hcg : c ≠ g := by
        intro h
        have h1 := ccwDist_shiftIdx x₀ hmn
        rw [show shiftIdx x₀ (n - m) = c from rfl, h] at h1; omega
      have hnext_le : dot2 (v c - v x₀) (v (nextIdx c) - v c) ≤ 0 := by
        by_cases hm1 : m = 1
        · have hnc : nextIdx c = x₀ := by
            simp only [c, hm1]
            rw [← shiftIdx_succ, show n - 1 + 1 = n by omega, shiftIdx_n]
          rw [hnc]
          have : dot2 (v c - v x₀) (v x₀ - v c) = -dot2 (v c - v x₀) (v c - v x₀) := by
            unfold dot2; simp; ring
          rw [this]
          linarith [dot2_self_nonneg (v c - v x₀)]
        · have hlt : m - 1 < m := by omega
          have hnot := Nat.find_min hex hlt
          push Not at hnot
          have hpos := hnot (by omega) (by omega)
          have hnc : nextIdx c = shiftIdx x₀ (n - (m - 1)) := by
            simp only [c]
            rw [← shiftIdx_succ]
            congr 1; omega
          have hpc : prevIdx (shiftIdx x₀ (n - (m - 1))) = c := by
            rw [← hnc, prevIdx_nextIdx]
          rw [hpc] at hpos
          rw [hnc]
          have heq : dot2 (v c - v x₀) (v (shiftIdx x₀ (n - (m - 1))) - v c) =
              -dot2 (v (shiftIdx x₀ (n - (m - 1))) - v x₀) (v c - v (shiftIdx x₀ (n - (m - 1)))) -
              dot2 (v c - v (shiftIdx x₀ (n - (m - 1)))) (v c - v (shiftIdx x₀ (n - (m - 1)))) := by
            unfold dot2; simp; ring
          rw [heq]
          linarith [dot2_self_nonneg (v c - v (shiftIdx x₀ (n - (m - 1))))]
      have hst : IsStuck v g (v x₀) (v c) := isStuck_vertex_of_both_edges_le hv hcg hnext_le hm.2.2
      have hmem : v c ∈ afterBark v g (v x₀) (polygonSet v \ {v x₀}) :=
        ⟨convex_vertex_ne hv hcg, v c, ⟨vertex_mem_polygonSet hv c, convex_vertex_ne hv hcx⟩,
          v c, isRadialHit_vertex_self hv hcx.symm, Relation.ReflTransGen.refl, Or.inr hst⟩
      rw [hempty] at hmem
      exact hmem
  · intro hall
    refine ⟨hxg, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro q ⟨hqg, s, ⟨-, hsx⟩, hreach⟩
    have hqx : q ≠ v x₀ := reachesRestingPoint_ne_dog hsx hreach
    rcases hreach with ⟨p, -, -, hqeq | hst⟩
    · exact hqg hqeq
    · -- Show no point q ∈ ∂P \ {v x₀, v g} can be stuck
      have hbd : q ∈ polygonBoundary v := hst.1
      rw [polygonBoundary, Set.mem_iUnion] at hbd
      rcases hbd with ⟨i, hi⟩
      -- Determine whether edge i lies on the CCW chain or CW chain from x₀ to g
      by_cases hccw : ccwDist x₀ i < ccwDist x₀ g
      · -- Edge i = [v i, v (nextIdx i)] is on the CCW chain
        have hdir : i = x₀ ∨ 0 < dot2 (v i - v x₀) (v (nextIdx i) - v i) := by
          by_cases hix : i = x₀
          · exact Or.inl hix
          · right
            have hig : i ≠ g := by
              intro h; subst h; exact lt_irrefl _ hccw
            have h := hall i hix hig
            rwa [towardGate_of_ccw hccw] at h
        by_cases hqend : q = v (nextIdx i)
        · subst hqend
          set j := nextIdx i
          have hjx : j ≠ x₀ := fun h => hqx (congrArg v h)
          have hjg : j ≠ g := fun h => hqg (congrArg v h)
          have hpos := hall j hjx hjg
          set w := towardGate g x₀ j
          have hw : (w = nextIdx j) ∨ (w = prevIdx j) := by
            unfold w towardGate; split_ifs <;> simp
          rcases hw with hw | hw
          · rw [hw] at hpos
            exact not_isStuck_of_edge_dir_pos j (v j) (v (nextIdx j)) (Or.inl ⟨rfl, rfl⟩)
              (le_refl 0) zero_lt_one (by simpa using hpos) (by simpa using hst)
          · rw [hw] at hpos
            exact not_isStuck_of_edge_dir_pos (prevIdx j) (v j) (v (prevIdx j))
              (Or.inr ⟨by rw [nextIdx_prevIdx], rfl⟩) (le_refl 0) zero_lt_one
              (by simpa using hpos) (by simpa using hst)
        · exact not_isStuck_on_ccw_edge hv hdir hi hqx hqend hst
      · -- Edge i = [v i, v (nextIdx i)] is on the CW chain: ccwDist x₀ g ≤ ccwDist x₀ i
        have hle : ccwDist x₀ g ≤ ccwDist x₀ i := le_of_not_gt hccw
        have hdir : nextIdx i = x₀ ∨ 0 < dot2 (v (nextIdx i) - v x₀) (v i - v (nextIdx i)) := by
          by_cases hnix : nextIdx i = x₀
          · exact Or.inl hnix
          · right
            have hnig : nextIdx i ≠ g := by
              intro h
              have h1 := ccwDist_lt x₀ i
              have h2 : shiftIdx x₀ (ccwDist x₀ i + 1) = g := by
                rw [shiftIdx_succ, shiftIdx_ccwDist, h]
              have hlt_n : ccwDist x₀ i + 1 < n := by
                by_contra hge
                have heq : ccwDist x₀ i + 1 = n := by omega
                rw [heq, shiftIdx_n] at h2
                exact hxg h2
              have h3 := ccwDist_shiftIdx x₀ hlt_n
              rw [h2] at h3; omega
            have hle2 : ccwDist x₀ g ≤ ccwDist x₀ (nextIdx i) := by
              have hlt_i := ccwDist_lt x₀ i
              have hlt_n : ccwDist x₀ i + 1 < n := by
                by_contra hge
                have heq : ccwDist x₀ i + 1 = n := by omega
                have h2 : nextIdx i = x₀ := by
                  rw [← shiftIdx_ccwDist x₀ i, ← shiftIdx_succ, heq, shiftIdx_n]
                exact hnix h2
              have h3 : ccwDist x₀ (nextIdx i) = ccwDist x₀ i + 1 := by
                calc ccwDist x₀ (nextIdx i)
                    = ccwDist x₀ (shiftIdx x₀ (ccwDist x₀ i + 1)) := by
                        rw [shiftIdx_succ, shiftIdx_ccwDist]
                  _ = ccwDist x₀ i + 1 := ccwDist_shiftIdx x₀ hlt_n
              omega
            have h := hall (nextIdx i) hnix hnig
            rw [towardGate_of_cw hle2, prevIdx_nextIdx] at h
            exact h
        by_cases hqstart : q = v i
        · subst hqstart
          have hix : i ≠ x₀ := fun h => hqx (congrArg v h)
          have hig : i ≠ g := fun h => hqg (congrArg v h)
          have hpos := hall i hix hig
          rw [towardGate_of_cw hle] at hpos
          exact not_isStuck_of_edge_dir_pos (prevIdx i) (v i) (v (prevIdx i))
            (Or.inr ⟨by rw [nextIdx_prevIdx], rfl⟩) (le_refl 0) zero_lt_one
            (by simpa using hpos) (by simpa using hst)
        · exact not_isStuck_on_cw_edge hv hdir hi hqx hqstart hst

/-! ### Section 6: Negative Direction of Part 1 (`nonObtuseCount v ≥ 3 → not herdable`) -/

private lemma isStuck_of_isNonObtuseVertex {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) {g c d : Fin n}
    (hnon : IsNonObtuseVertex v c) (hcg : c ≠ g) (_hdc : d ≠ c) :
    IsStuck v g (v d) (v c) := by
  set e₁ := v (nextIdx c) - v c
  set e₂ := v (prevIdx c) - v c
  set w := v d - v c
  have hdet_pos : 0 < cross2 e₁ e₂ := cross2_prev_next_pos hv c
  have hdecomp := cross2_decomp e₁ e₂ w (ne_of_gt hdet_pos)
  have h1 : 0 ≤ cross2 e₁ w := vertex_mem_polygonSet hv d c
  have h2 : 0 ≤ cross2 w e₂ := by
    have hmem : 0 ≤ cross2 (v (nextIdx (prevIdx c)) - v (prevIdx c)) (v d - v (prevIdx c)) :=
      vertex_mem_polygonSet hv d (prevIdx c)
    rw [nextIdx_prevIdx] at hmem
    have heq : cross2 w e₂ = cross2 (v c - v (prevIdx c)) (v d - v (prevIdx c)) := by
      simp only [w, e₂]; unfold cross2; simp; ring
    linarith
  set l₁ := cross2 w e₂ / cross2 e₁ e₂
  set l₂ := cross2 e₁ w / cross2 e₁ e₂
  have hl1 : 0 ≤ l₁ := div_nonneg h2 (le_of_lt hdet_pos)
  have hl2 : 0 ≤ l₂ := div_nonneg h1 (le_of_lt hdet_pos)
  have hdot12 : 0 ≤ dot2 e₁ e₂ := by rw [dot2_comm]; exact hnon
  have hnext_le : dot2 (v c - v d) e₁ ≤ 0 := by
    have : v c - v d = -w := by simp [w]
    rw [this, dot2_neg_left, hdecomp, dot2_add_left, dot2_smul_left, dot2_smul_left, dot2_comm e₂ e₁]
    nlinarith [dot2_self_nonneg e₁]
  have hprev_le : dot2 (v c - v d) e₂ ≤ 0 := by
    have : v c - v d = -w := by simp [w]
    rw [this, dot2_neg_left, hdecomp, dot2_add_left, dot2_smul_left, dot2_smul_left]
    nlinarith [dot2_self_nonneg e₂]
  exact isStuck_vertex_of_both_edges_le hv hcg hnext_le hprev_le

private lemma clearedBoundaryReachable_target_not_mem {n : ℕ} {v : Fin n → ℝ × ℝ}
    {g a b : Fin n} {S : Set (ℝ × ℝ)}
    (h : ClearedBoundaryReachable v g S a b) : v b ∉ S := by
  rcases h with ⟨hvert, -⟩ | ⟨hvert, -⟩
  · have := (hvert (ccwDist a b) (le_refl _)).2
    rwa [shiftIdx_ccwDist] at this
  · have := (hvert 0 (Nat.zero_le _)).2
    rwa [shiftIdx_zero] at this

private lemma not_herdable_of_three_nonObtuse {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) (h3 : 3 ≤ nonObtuseCount v) :
    ¬ ∃ (g x₀ : Fin n) (k : ℕ), IsKHerdable v g x₀ k := by
  rintro ⟨g, x₀, k, hk, d, S, -, hd0, hS0, hSstep, hwalk, hSk⟩
  let _ : DecidablePred (IsNonObtuseVertex v) := Classical.decPred _
  let F : Finset (Fin n) := Finset.univ.filter (IsNonObtuseVertex v)
  have hFcard : 3 ≤ F.card := h3
  have hpair_card : ({g, x₀} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  have hne_sdiff : (F \ {g, x₀}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : F ⊆ {g, x₀} := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  rcases hne_sdiff with ⟨c, hc⟩
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hc
  push Not at hc
  rcases hc with ⟨⟨-, hcnon⟩, hcg, hcx0⟩
  -- Prove by induction on m ≤ k that v c ∈ S ⟨m, ...⟩
  have hstay : ∀ m : ℕ, (hm : m ≤ k) → v c ∈ S ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hS0]
      exact ⟨vertex_mem_polygonSet hv c, convex_vertex_ne hv hcx0⟩
    | succ m ih =>
      intro hm
      have hmlt : m < k := Nat.lt_of_succ_le hm
      have hprev : v c ∈ S ⟨m, Nat.lt_succ_of_lt hmlt⟩ := ih (Nat.le_of_lt hmlt)
      have hdm : d ⟨m, hmlt⟩ ≠ c := by
        cases m with
        | zero => rw [hd0 hk]; exact hcx0.symm
        | succ m' =>
          have hnotmem := clearedBoundaryReachable_target_not_mem (hwalk m' hmlt)
          intro heq
          rw [heq] at hnotmem
          exact hnotmem hprev
      rw [hSstep ⟨m, hmlt⟩]
      exact ⟨convex_vertex_ne hv hcg, v c, hprev, v c,
        isRadialHit_vertex_self hv hdm, Relation.ReflTransGen.refl,
        Or.inr (isStuck_of_isNonObtuseVertex hv hcnon hcg hdm)⟩
  have hcSk := hstay k (le_refl k)
  rw [hSk] at hcSk
  exact hcSk

/-! ### Section 7: Reflection Symmetry (Transports CW Sweep to CCW Sweep) -/

private def revIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(n - i.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def reflPt (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

private def reflPoly {n : ℕ} (v : Fin n → ℝ × ℝ) : Fin n → ℝ × ℝ :=
  fun i => reflPt (v (revIdx i))

private lemma reflPt_invol (p : ℝ × ℝ) : reflPt (reflPt p) = p := by
  rcases p with ⟨x, y⟩; simp [reflPt]

private lemma reflPt_injective : Function.Injective reflPt :=
  Function.LeftInverse.injective reflPt_invol

private lemma reflPt_add (p q : ℝ × ℝ) : reflPt (p + q) = reflPt p + reflPt q := by
  ext <;> (simp [reflPt]; try ring)

private lemma reflPt_sub (p q : ℝ × ℝ) : reflPt (p - q) = reflPt p - reflPt q := by
  ext <;> (simp [reflPt]; try ring)

private lemma reflPt_smul (t : ℝ) (p : ℝ × ℝ) : reflPt (t • p) = t • reflPt p := by
  ext <;> simp [reflPt]

private lemma dot2_reflPt (p q : ℝ × ℝ) : dot2 (reflPt p) (reflPt q) = dot2 p q := by
  unfold dot2 reflPt; simp

private lemma cross2_reflPt (p q : ℝ × ℝ) : cross2 (reflPt p) (reflPt q) = -cross2 p q := by
  unfold cross2 reflPt; simp; ring

private lemma revIdx_val {n : ℕ} (i : Fin n) : (revIdx i).val = (n - i.val) % n := rfl

private lemma revIdx_invol {n : ℕ} (i : Fin n) : revIdx (revIdx i) = i := by
  ext
  simp only [revIdx_val]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · have hm : (n - i.val) % n = n - i.val := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    have h1 : n - (n - i.val) = i.val := by omega
    rw [h1, Nat.mod_eq_of_lt hi]

private lemma revIdx_injective {n : ℕ} : Function.Injective (@revIdx n) :=
  Function.LeftInverse.injective revIdx_invol

private lemma revIdx_nextIdx {n : ℕ} (i : Fin n) : revIdx (nextIdx i) = prevIdx (revIdx i) := by
  ext
  simp only [revIdx_val, nextIdx_val, prevIdx_val]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, zero_add]
    by_cases hn1 : 1 < n
    · have hm1 : 1 % n = 1 := Nat.mod_eq_of_lt hn1
      rw [hm1, zero_add, Nat.mod_eq_of_lt (by omega)]
    · have : n = 1 := by omega
      subst this; simp
  · have hmi : (n - i.val) % n = n - i.val := Nat.mod_eq_of_lt (by omega)
    rw [hmi]
    by_cases h1 : i.val + 1 < n
    · have hm1 : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt h1
      rw [hm1, Nat.mod_eq_of_lt (by omega)]
      calc n - (i.val + 1) = (n - (i.val + 1)) % n := (Nat.mod_eq_of_lt (by omega)).symm
        _ = (n - (i.val + 1) + n) % n := (Nat.add_mod_right _ _).symm
        _ = (n - i.val + n - 1) % n := by congr 1; omega
    · have h2 : i.val + 1 = n := by omega
      rw [h2, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      have h3 : n - i.val + n - 1 = n := by omega
      rw [h3, Nat.mod_self]

private lemma revIdx_prevIdx {n : ℕ} (i : Fin n) : revIdx (prevIdx i) = nextIdx (revIdx i) := by
  have h := revIdx_nextIdx (prevIdx i)
  rw [nextIdx_prevIdx] at h
  have h2 := congrArg nextIdx h
  rw [nextIdx_prevIdx] at h2
  exact h2.symm

private lemma ccwDist_revIdx {n : ℕ} (a b : Fin n) :
    ccwDist (revIdx a) (revIdx b) = ccwDist b a := by
  by_cases hab : a = b
  · subst hab; simp [ccwDist_self]
  · have ha := a.isLt
    have hb := b.isLt
    unfold ccwDist
    simp only [revIdx_val]
    by_cases ha0 : a.val = 0
    · have hb0 : b.val ≠ 0 := fun h => hab (Fin.ext (by omega))
      have hmb : (n - b.val) % n = n - b.val := Nat.mod_eq_of_lt (by omega)
      rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, hmb, zero_add]
      calc (n - b.val + n) % n = (n - b.val) % n := Nat.add_mod_right _ _
        _ = (n - b.val) % n := rfl
    · by_cases hb0 : b.val = 0
      · have hma : (n - a.val) % n = n - a.val := Nat.mod_eq_of_lt (by omega)
        rw [hb0, Nat.sub_zero, Nat.mod_self, hma, zero_add, Nat.sub_zero]
        have h1 : n - (n - a.val) = a.val := by omega
        rw [h1, Nat.add_mod_right]
      · have hma : (n - a.val) % n = n - a.val := Nat.mod_eq_of_lt (by omega)
        have hmb : (n - b.val) % n = n - b.val := Nat.mod_eq_of_lt (by omega)
        rw [hma, hmb]
        congr 1; omega

private lemma shiftIdx_revIdx_add {n : ℕ} (a : Fin n) (m : ℕ) :
    shiftIdx (revIdx a) m = revIdx (shiftIdx a (n - m % n)) := by
  induction m with
  | zero =>
    rw [shiftIdx_zero, Nat.zero_mod, Nat.sub_zero, shiftIdx_n]
  | succ m ih =>
    rw [shiftIdx_succ, ih, ← revIdx_prevIdx]
    congr 1
    ext
    simp only [prevIdx_val, shiftIdx_val]
    have ha := a.isLt
    have hmod1 : (a.val + (n - m % n)) % n + n - 1 ≡ (a.val + (n - m % n)) + (n - 1) [MOD n] := by
      have h1 := Nat.ModEq.add_right (n - 1) (Nat.mod_modEq (a.val + (n - m % n)) n)
      have h2 : (a.val + (n - m % n)) % n + n - 1 = (a.val + (n - m % n)) % n + (n - 1) := by omega
      rwa [h2]
    rw [Nat.ModEq] at hmod1
    rw [hmod1]
    have hlt := Nat.mod_lt m (Nat.zero_lt_of_lt ha)
    by_cases hm : m % n + 1 < n
    · have hms : (m + 1) % n = m % n + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt hm]
      rw [hms]
      have h3 : a.val + (n - m % n) + (n - 1) = (a.val + (n - (m % n + 1))) + n := by omega
      rw [h3, Nat.add_mod_right]
    · have hms : (m + 1) % n = 0 := by
        have : m % n + 1 = n := by omega
        rw [Nat.add_mod]
        by_cases hn1 : n = 1
        · subst hn1; omega
        · rw [Nat.mod_eq_of_lt (show 1 < n by omega), this, Nat.mod_self]
      rw [hms, Nat.sub_zero]
      have h3 : m % n = n - 1 := by omega
      rw [h3]
      have h4 : a.val + (n - (n - 1)) + (n - 1) = a.val + n := by omega
      rw [h4]

private lemma reflPoly_isConvex {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) : IsConvexPolygon (reflPoly v) := by
  refine ⟨hv.1, fun i j hji hjn => ?_⟩
  simp only [reflPoly, ← reflPt_sub, cross2_reflPt, revIdx_nextIdx]
  set k := prevIdx (revIdx i)
  have hki : revIdx i = nextIdx k := (nextIdx_prevIdx (revIdx i)).symm
  have h1 : revIdx j ≠ k := by
    intro h
    apply hjn
    have := congrArg revIdx h
    rw [revIdx_invol] at this
    simpa [k, ← revIdx_nextIdx, revIdx_invol] using this
  have h2 : revIdx j ≠ nextIdx k := by
    rw [← hki]; exact fun h => hji (revIdx_injective h)
  have hpos := hv.2 k (revIdx j) h1 h2
  rw [← hki] at hpos
  have heq : -cross2 (v k - v (revIdx i)) (v (revIdx j) - v (revIdx i)) =
      cross2 (v (revIdx i) - v k) (v (revIdx j) - v k) := by
    unfold cross2; simp; ring
  rw [heq]; exact hpos

private lemma mem_edgeSeg_reflPoly_iff {n : ℕ} {v : Fin n → ℝ × ℝ} (i : Fin n) (p : ℝ × ℝ) :
    reflPt p ∈ edgeSeg (reflPoly v) i ↔ p ∈ edgeSeg v (prevIdx (revIdx i)) := by
  constructor
  · rintro ⟨t, ht0, ht1, hp⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    have := congrArg reflPt hp
    simp only [reflPt_invol, reflPt_add, reflPt_smul, reflPoly, revIdx_nextIdx] at this
    rw [nextIdx_prevIdx]
    rw [this]; ext <;> simp <;> ring
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    simp only [reflPoly, revIdx_nextIdx, nextIdx_prevIdx, reflPt_add, reflPt_smul]
    ext <;> simp <;> ring

private lemma mem_polygonSet_reflPoly_iff {n : ℕ} {v : Fin n → ℝ × ℝ} (p : ℝ × ℝ) :
    reflPt p ∈ polygonSet (reflPoly v) ↔ p ∈ polygonSet v := by
  constructor
  · intro hp j
    have h := hp (revIdx (nextIdx j))
    simp only [reflPoly, ← reflPt_sub, cross2_reflPt] at h
    rw [revIdx_invol, revIdx_nextIdx, revIdx_invol, prevIdx_nextIdx] at h
    have heq : -cross2 (v j - v (nextIdx j)) (p - v (nextIdx j)) =
        cross2 (v (nextIdx j) - v j) (p - v j) := by
      unfold cross2; simp; ring
    linarith
  · intro hp i
    simp only [reflPoly, ← reflPt_sub, cross2_reflPt, revIdx_nextIdx]
    have h := hp (prevIdx (revIdx i))
    rw [nextIdx_prevIdx] at h
    have heq : -cross2 (v (prevIdx (revIdx i)) - v (revIdx i)) (p - v (revIdx i)) =
        cross2 (v (revIdx i) - v (prevIdx (revIdx i))) (p - v (prevIdx (revIdx i))) := by
      unfold cross2; simp; ring
    linarith

private lemma mem_polygonBoundary_reflPoly_iff {n : ℕ} {v : Fin n → ℝ × ℝ} (p : ℝ × ℝ) :
    reflPt p ∈ polygonBoundary (reflPoly v) ↔ p ∈ polygonBoundary v := by
  simp only [polygonBoundary, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨prevIdx (revIdx i), (mem_edgeSeg_reflPoly_iff i p).mp hi⟩
  · rintro ⟨j, hj⟩
    refine ⟨revIdx (nextIdx j), (mem_edgeSeg_reflPoly_iff _ p).mpr ?_⟩
    rwa [revIdx_invol, prevIdx_nextIdx]

private lemma isRadialHit_reflPoly_iff {n : ℕ} {v : Fin n → ℝ × ℝ} (x s p : ℝ × ℝ) :
    IsRadialHit (reflPoly v) (reflPt x) (reflPt s) (reflPt p) ↔ IsRadialHit v x s p := by
  unfold IsRadialHit
  rw [mem_polygonSet_reflPoly_iff]
  constructor
  · rintro ⟨hp, t, ht1, hpt, hmax⟩
    refine ⟨hp, t, ht1, ?_, ?_⟩
    · apply reflPt_injective
      rw [hpt, reflPt_add, reflPt_smul, reflPt_sub]
    · intro t' ht' hmem
      apply hmax t' ht'
      rw [← reflPt_sub, ← reflPt_smul, ← reflPt_add, mem_polygonSet_reflPoly_iff]
      exact hmem
  · rintro ⟨hp, t, ht1, hpt, hmax⟩
    refine ⟨hp, t, ht1, ?_, ?_⟩
    · rw [hpt, reflPt_add, reflPt_smul, reflPt_sub]
    · intro t' ht' hmem
      apply hmax t' ht'
      rwa [← reflPt_sub, ← reflPt_smul, ← reflPt_add, mem_polygonSet_reflPoly_iff] at hmem

private lemma isStuck_reflPoly_iff {n : ℕ} {v : Fin n → ℝ × ℝ} (g : Fin n) (x q : ℝ × ℝ) :
    IsStuck (reflPoly v) (revIdx g) (reflPt x) (reflPt q) ↔ IsStuck v g x q := by
  unfold IsStuck
  simp only [reflPoly, revIdx_invol, mem_polygonBoundary_reflPoly_iff,
    reflPt_injective.ne_iff]
  constructor
  · rintro ⟨hbd, hne, hall⟩
    refine ⟨hbd, hne, fun u ⟨δ, hδpos, hδ⟩ => ?_⟩
    have h := hall (reflPt u) ⟨δ, hδpos, fun ε hε0 hε1 => by
      rw [← reflPt_smul, ← reflPt_add, mem_polygonBoundary_reflPoly_iff]
      exact hδ ε hε0 hε1⟩
    rwa [← reflPt_sub, dot2_reflPt] at h
  · rintro ⟨hbd, hne, hall⟩
    refine ⟨hbd, hne, fun u ⟨δ, hδpos, hδ⟩ => ?_⟩
    have h := hall (reflPt u) ⟨δ, hδpos, fun ε hε0 hε1 => by
      have := hδ ε hε0 hε1
      rwa [← reflPt_invol u, ← reflPt_smul, ← reflPt_add, mem_polygonBoundary_reflPoly_iff] at this⟩
    rw [← dot2_reflPt (q - x) (reflPt u), reflPt_sub, reflPt_invol] at h
    exact h

private lemma edgeSlide_reflPoly_iff {n : ℕ} {v : Fin n → ℝ × ℝ} (g : Fin n) (x p₁ p₂ : ℝ × ℝ) :
    EdgeSlide (reflPoly v) (revIdx g) (reflPt x) (reflPt p₁) (reflPt p₂) ↔
      EdgeSlide v g x p₁ p₂ := by
  constructor
  · rintro ⟨i, a, b, t₁, t₂, hab, ht0, ht12, ht2, hp1, hp2, hdir⟩
    refine ⟨prevIdx (revIdx i), reflPt a, reflPt b, t₁, t₂, ?_, ht0, ht12, ht2, ?_, ?_, ?_⟩
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; simp [reflPoly, revIdx_nextIdx, nextIdx_prevIdx, reflPt_invol]
      · left; simp [reflPoly, revIdx_nextIdx, nextIdx_prevIdx, reflPt_invol]
    · apply reflPt_injective; rw [hp1, reflPt_add, reflPt_smul, reflPt_smul, reflPt_invol, reflPt_invol]
    · apply reflPt_injective; rw [hp2, reflPt_add, reflPt_smul, reflPt_smul, reflPt_invol, reflPt_invol]
    · intro t h1 h2
      have h := hdir t h1 h2
      constructor
      · intro heq; apply h.1
        have := congrArg reflPt heq
        simpa [reflPoly, revIdx_invol, reflPt_add, reflPt_smul, reflPt_invol] using this
      · rw [← dot2_reflPt, reflPt_sub, reflPt_sub, reflPt_add, reflPt_smul, reflPt_smul,
          reflPt_invol, reflPt_invol]
        exact h.2
  · rintro ⟨i, a, b, t₁, t₂, hab, ht0, ht12, ht2, hp1, hp2, hdir⟩
    refine ⟨revIdx (nextIdx i), reflPt a, reflPt b, t₁, t₂, ?_, ht0, ht12, ht2, ?_, ?_, ?_⟩
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right
        simp only [reflPoly]
        rw [revIdx_invol, revIdx_nextIdx, revIdx_invol, prevIdx_nextIdx]
        exact ⟨rfl, rfl⟩
      · left
        simp only [reflPoly]
        rw [revIdx_invol, revIdx_nextIdx, revIdx_invol, prevIdx_nextIdx]
        exact ⟨rfl, rfl⟩
    · rw [hp1, reflPt_add, reflPt_smul, reflPt_smul]
    · rw [hp2, reflPt_add, reflPt_smul, reflPt_smul]
    · intro t h1 h2
      have h := hdir t h1 h2
      constructor
      · intro heq; apply h.1
        apply reflPt_injective
        simpa [reflPoly, revIdx_invol, reflPt_add, reflPt_smul] using heq
      · rw [← reflPt_smul, ← reflPt_smul, ← reflPt_add, ← reflPt_sub, ← reflPt_sub, dot2_reflPt]
        exact h.2

private lemma slidesTo_reflPoly_iff {n : ℕ} {v : Fin n → ℝ × ℝ} (g : Fin n) (x p q : ℝ × ℝ) :
    SlidesTo (reflPoly v) (revIdx g) (reflPt x) (reflPt p) (reflPt q) ↔
      SlidesTo v g x p q := by
  constructor
  · intro h
    have hgen : ∀ a b, SlidesTo (reflPoly v) (revIdx g) (reflPt x) a b →
        SlidesTo v g x (reflPt a) (reflPt b) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        rw [← edgeSlide_reflPoly_iff, reflPt_invol, reflPt_invol]
        exact hstep
    simpa [reflPt_invol] using hgen _ _ h
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih ((edgeSlide_reflPoly_iff g x _ _).mpr hstep)

private lemma reachesRestingPoint_reflPoly_iff {n : ℕ} {v : Fin n → ℝ × ℝ} (g : Fin n)
    (x s q : ℝ × ℝ) :
    ReachesRestingPoint (reflPoly v) (revIdx g) (reflPt x) (reflPt s) (reflPt q) ↔
      ReachesRestingPoint v g x s q := by
  constructor
  · rintro ⟨p, hrad, hsl, hstop⟩
    refine ⟨reflPt p, ?_, ?_, ?_⟩
    · rw [← isRadialHit_reflPoly_iff, reflPt_invol]; exact hrad
    · rw [← slidesTo_reflPoly_iff, reflPt_invol]; exact hsl
    · rcases hstop with heq | hst
      · left; apply reflPt_injective; simpa [reflPoly, revIdx_invol] using heq
      · right; exact (isStuck_reflPoly_iff g x q).mp hst
  · rintro ⟨p, hrad, hsl, hstop⟩
    refine ⟨reflPt p, (isRadialHit_reflPoly_iff x s p).mpr hrad,
      (slidesTo_reflPoly_iff g x p q).mpr hsl, ?_⟩
    rcases hstop with rfl | hst
    · left; simp [reflPoly, revIdx_invol]
    · right; exact (isStuck_reflPoly_iff g x q).mpr hst

private lemma afterBark_reflPoly {n : ℕ} {v : Fin n → ℝ × ℝ} (g : Fin n) (x : ℝ × ℝ)
    (S : Set (ℝ × ℝ)) :
    afterBark (reflPoly v) (revIdx g) (reflPt x) (reflPt '' S) =
      reflPt '' afterBark v g x S := by
  ext q
  constructor
  · rintro ⟨hqg, s', ⟨s, hs, rfl⟩, hreach⟩
    refine ⟨reflPt q, ⟨?_, s, hs, ?_⟩, reflPt_invol q⟩
    · intro heq; apply hqg; rw [← reflPt_invol q, heq]; simp [reflPoly, revIdx_invol]
    · rw [← reachesRestingPoint_reflPoly_iff, reflPt_invol]; exact hreach
  · rintro ⟨q₀, ⟨hqg, s, hs, hreach⟩, rfl⟩
    refine ⟨?_, reflPt s, ⟨s, hs, rfl⟩, (reachesRestingPoint_reflPoly_iff g x s q₀).mpr hreach⟩
    intro heq; apply hqg; apply reflPt_injective; simpa [reflPoly, revIdx_invol] using heq

private lemma clearedCCWChain_reflPoly {n : ℕ} {v : Fin n → ℝ × ℝ} (g : Fin n)
    (S : Set (ℝ × ℝ)) (a b : Fin n)
    (h : ClearedCCWChain (reflPoly v) (revIdx g) (reflPt '' S) (revIdx a) (revIdx b)) :
    ClearedCCWChain v g S b a := by
  rcases h with ⟨hvert, hedge⟩
  have hdist : ccwDist (revIdx a) (revIdx b) = ccwDist b a := ccwDist_revIdx a b
  have hne : ∀ m, m ≤ ccwDist b a →
      shiftIdx b m = revIdx (shiftIdx (revIdx a) (ccwDist b a - m)) := by
    intro m hm
    have h1 : shiftIdx (revIdx a) (ccwDist b a) = revIdx b := by
      rw [← hdist, shiftIdx_ccwDist]
    have h2 : shiftIdx (shiftIdx (revIdx a) (ccwDist b a - m)) m = revIdx b := by
      rw [shiftIdx_add, Nat.sub_add_cancel hm, h1]
    have h3 : ccwDist (shiftIdx (revIdx a) (ccwDist b a - m)) (revIdx b) = m := by
      have hmlt : m < n := lt_of_le_of_lt hm (ccwDist_lt b a)
      rw [← h2, ccwDist_shiftIdx _ hmlt]
    have h4 : ccwDist b (revIdx (shiftIdx (revIdx a) (ccwDist b a - m))) = m := by
      rw [← ccwDist_revIdx, revIdx_invol, h3]
    have h5 := shiftIdx_ccwDist b (revIdx (shiftIdx (revIdx a) (ccwDist b a - m)))
    rw [h4] at h5
    exact h5
  constructor
  · intro m hm
    have hstep := hvert (ccwDist b a - m) (by omega)
    rw [hne m hm]
    refine ⟨fun heq => hstep.1 (by rw [← heq, revIdx_invol]), fun hmem => hstep.2 ?_⟩
    exact ⟨v (revIdx (shiftIdx (revIdx a) (ccwDist b a - m))), hmem, rfl⟩
  · intro m hm
    rw [Set.disjoint_left]
    intro p hp hpS
    have hstep := hedge (ccwDist b a - 1 - m) (by omega)
    have hidx : prevIdx (revIdx (shiftIdx (revIdx a) (ccwDist b a - 1 - m))) = shiftIdx b m := by
      have h1 := hne (m + 1) (by omega)
      have h2 : ccwDist b a - (m + 1) = ccwDist b a - 1 - m := by omega
      rw [h2] at h1
      rw [← h1, prevIdx_shiftIdx_succ]
    have hp' : reflPt p ∈ edgeSeg (reflPoly v) (shiftIdx (revIdx a) (ccwDist b a - 1 - m)) := by
      rw [mem_edgeSeg_reflPoly_iff, hidx]; exact hp
    exact Set.disjoint_left.mp hstep hp' ⟨p, hpS, rfl⟩

private lemma isKHerdable_of_reflPoly {n : ℕ} {v : Fin n → ℝ × ℝ} {g x₀ : Fin n} {k : ℕ}
    (h : IsKHerdable (reflPoly v) (revIdx g) (revIdx x₀) k) :
    IsKHerdable v g x₀ k := by
  rcases h with ⟨hk, d, S, hdg, hd0, hS0, hSstep, hwalk, hSk⟩
  let d' : Fin k → Fin n := fun i => revIdx (d i)
  let S' : Fin (k + 1) → Set (ℝ × ℝ) := fun i => reflPt '' S i
  have hS_eq : ∀ i : Fin (k + 1), S i = reflPt '' S' i := by
    intro i; ext p
    simp only [S', Set.mem_image]
    constructor
    · intro hp; exact ⟨reflPt p, ⟨p, hp, rfl⟩, reflPt_invol p⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, heq⟩
      rw [reflPt_invol] at heq; exact heq ▸ hq
  refine ⟨hk, d', S', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i heq; apply hdg i
    have := congrArg revIdx heq
    simpa [d', revIdx_invol] using this
  · intro h0; simp [d', hd0 h0, revIdx_invol]
  · ext p
    simp only [S', Set.mem_image, hS0, Set.mem_sdiff, Set.mem_singleton_iff, reflPoly,
      revIdx_invol]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨(mem_polygonSet_reflPoly_iff _).mp (by simpa [reflPt_invol] using hq1),
        fun heq => hq2 (by rw [← heq, reflPt_invol])⟩
    · rintro ⟨hp1, hp2⟩
      exact ⟨reflPt p, ⟨(mem_polygonSet_reflPoly_iff p).mpr hp1,
        fun heq => hp2 (reflPt_injective heq)⟩, reflPt_invol p⟩
  · intro i
    have hstep := hSstep i
    rw [hS_eq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
      show reflPoly v (d i) = reflPt (v (d' i)) by rfl,
      afterBark_reflPoly] at hstep
    ext p
    simp only [S', hstep, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [reflPt_invol]
    · intro hp; exact ⟨reflPt p, ⟨p, hp, rfl⟩, reflPt_invol p⟩
  · intro i hi
    have hw := hwalk i hi
    rw [hS_eq ⟨i + 1, Nat.lt_succ_of_lt hi⟩] at hw
    have ha : d ⟨i, Nat.lt_of_succ_lt hi⟩ = revIdx (d' ⟨i, Nat.lt_of_succ_lt hi⟩) :=
      (revIdx_invol _).symm
    have hb : d ⟨i + 1, hi⟩ = revIdx (d' ⟨i + 1, hi⟩) := (revIdx_invol _).symm
    rw [ha, hb] at hw
    rcases hw with hccw | hcw
    · exact Or.inr (clearedCCWChain_reflPoly g _ _ _ hccw)
    · exact Or.inl (clearedCCWChain_reflPoly g _ _ _ hcw)
  · simp [S', hSk]

/-! ### Section 8: Positive Direction of Part 1 (Boundary Sweep + Quadrilateral Lemma) -/

/-- Remaining sheep region along the CCW chain from `x₀` to `g = shiftIdx x₀ r`, starting at
vertex `shiftIdx x₀ m` and excluding the gate `v g`. -/
private def remChainCCW {n : ℕ} (v : Fin n → ℝ × ℝ) (x₀ g : Fin n) (r m : ℕ) : Set (ℝ × ℝ) :=
  (⋃ (j : ℕ) (_ : m ≤ j) (_ : j < r), edgeSeg v (shiftIdx x₀ j)) \ {v g}

private lemma remChainCCW_eq_empty {n : ℕ} (v : Fin n → ℝ × ℝ) (x₀ g : Fin n) (r : ℕ) :
    remChainCCW v x₀ g r r = ∅ := by
  ext p
  simp only [remChainCCW, Set.mem_sdiff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨j, hj1, hj2, -⟩
  omega

private lemma remChainCCW_step_invariant {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) {x₀ g : Fin n} {r t : ℕ}
    (hr : r = ccwDist x₀ g) (ht1 : 1 ≤ t) (htr : t + 1 < r)
    (hobt : 0 < dot2 (v (shiftIdx x₀ (t + 1)) - v (shiftIdx x₀ t))
      (v (shiftIdx x₀ (t + 2)) - v (shiftIdx x₀ (t + 1)))) :
    afterBark v g (v (shiftIdx x₀ t)) (remChainCCW v x₀ g r (t + 1)) ⊆
      remChainCCW v x₀ g r (t + 2) := by
  have hrlt : r < n := hr ▸ ccwDist_lt x₀ g
  have hwg : shiftIdx x₀ r = g := hr ▸ shiftIdx_ccwDist x₀ g
  set d := shiftIdx x₀ t
  -- Step 1: Any EdgeSlide from a point in remChainCCW (t + 1) stays in remChainCCW (t + 1) ∪ {v g}
  have hedge_inv : ∀ y₁ y₂ : ℝ × ℝ,
      y₁ ∈ remChainCCW v x₀ g r (t + 1) →
      EdgeSlide v g (v d) y₁ y₂ →
      y₂ ∈ remChainCCW v x₀ g r (t + 1) ∪ {v g} := by
    intro y₁ y₂ hy₁ hsl
    rcases hsl with ⟨e, a, b, t₁, t₂, hab, ht₁0, ht₁₂, ht₂1, hy1eq, hy2eq, hdir⟩
    have hy1_edge : y₁ ∈ edgeSeg v e := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t₁, ht₁0, le_of_lt (lt_of_lt_of_le ht₁₂ ht₂1), hy1eq⟩
      · refine ⟨1 - t₁, by linarith, by linarith, ?_⟩
        rw [hy1eq]; ext <;> simp <;> ring
    have hy2_edge : y₂ ∈ edgeSeg v e := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t₂, le_of_lt (lt_of_le_of_lt ht₁0 ht₁₂), ht₂1, hy2eq⟩
      · refine ⟨1 - t₂, by linarith, by linarith, ?_⟩
        rw [hy2eq]; ext <;> simp <;> ring
    -- Show e = shiftIdx x₀ j for some t + 1 ≤ j < r (unless e = d, which is ruled out by direction)
    rcases hy₁ with ⟨hy1u, hy1g⟩
    simp only [Set.mem_iUnion] at hy1u
    rcases hy1u with ⟨j, hj1, hj2, hy1j⟩
    -- Check whether e = shiftIdx x₀ j, or y₁ is an endpoint of edge j
    have he_in_rem : (∃ j' : ℕ, t + 1 ≤ j' ∧ j' < r ∧ e = shiftIdx x₀ j') := by
      by_cases hej : e = shiftIdx x₀ j
      · exact ⟨j, hj1, hj2, hej⟩
      · rcases hy1j with ⟨s, hs0, hs1, hy1s⟩
        by_cases hs0' : s = 0
        · -- y₁ = v (shiftIdx x₀ j)
          subst hs0'
          simp only [sub_zero, one_smul, zero_smul, add_zero] at hy1s
          rw [hy1s] at hy1_edge
          -- Only edges containing v (shiftIdx x₀ j) are shiftIdx x₀ j and prevIdx (shiftIdx x₀ j)
          by_cases hep : e = prevIdx (shiftIdx x₀ j)
          · by_cases hjt : j = t + 1
            · -- Then e = shiftIdx x₀ t = d, and y₁ = v (nextIdx d), so slide must go to v d, impossible!
              exfalso
              have hed : e = d := by
                rw [hep, hjt, prevIdx_shiftIdx_succ]
              have hpos0 := (hdir t₁ (le_refl t₁) ht₁₂).2
              rw [← hy1eq, hy1s, hjt] at hpos0
              have hne_end : v (shiftIdx x₀ (t + 1)) = v (nextIdx e) := by
                rw [hed, shiftIdx_succ]
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · -- a = v e = v d, b = v (nextIdx e) = y₁, so t₁ = 1, contradicting t₁ < t₂ ≤ 1
                have ht1_eq : t₁ = 1 := by
                  have hsub : (1 - t₁) • (v e - v (nextIdx e)) = 0 := by
                    have h1 : ((1 - t₁) • v e + t₁ • v (nextIdx e)) - v (nextIdx e) = 0 := by
                      rw [← hy1eq, hy1s, hjt, hne_end, sub_self]
                    have h2 : ((1 - t₁) • v e + t₁ • v (nextIdx e)) - v (nextIdx e) =
                        (1 - t₁) • (v e - v (nextIdx e)) := by ext <;> simp <;> ring
                    rw [← h2]; exact h1
                  have hvne : v e - v (nextIdx e) ≠ 0 :=
                    sub_ne_zero.mpr (convex_vertex_ne hv (nextIdx_ne_self (by omega) e).symm)
                  have : 1 - t₁ = 0 := (smul_eq_zero.mp hsub).resolve_right hvne
                  linarith
                linarith
              · -- a = v (nextIdx e), b = v e = v d, so dot2 (y₁ - v d) (v d - y₁) ≤ 0, contradicting hpos0!
                rw [hed, ← shiftIdx_succ] at hpos0
                have hneg : dot2 (v (shiftIdx x₀ (t + 1)) - v d) (v d - v (shiftIdx x₀ (t + 1))) =
                    -dot2 (v (shiftIdx x₀ (t + 1)) - v d) (v (shiftIdx x₀ (t + 1)) - v d) := by
                  unfold dot2; simp; ring
                rw [hneg] at hpos0
                linarith [dot2_self_nonneg (v (shiftIdx x₀ (t + 1)) - v d)]
            · refine ⟨j - 1, by omega, by omega, ?_⟩
              rw [hep]
              have : j = (j - 1) + 1 := by omega
              conv_lhs => rw [this]
              exact prevIdx_shiftIdx_succ x₀ (j - 1)
          · exfalso
            have hne2 : shiftIdx x₀ j ≠ nextIdx e := fun h => hep (by rw [h, prevIdx_nextIdx])
            exact vertex_not_mem_other_edge hv (Ne.symm hej) hne2 hy1_edge
        · by_cases hs1' : s = 1
          · -- y₁ = v (nextIdx (shiftIdx x₀ j)) = v (shiftIdx x₀ (j + 1))
            subst hs1'
            simp only [sub_self, zero_smul, one_smul, zero_add] at hy1s
            rw [← shiftIdx_succ] at hy1s
            -- Note j + 1 < r because otherwise y₁ = v (shiftIdx x₀ r) = v g, contradicting hy1g
            have hj1r : j + 1 < r := by
              by_contra hge
              have : j + 1 = r := by omega
              rw [this, hwg] at hy1s
              exact hy1g hy1s
            rw [hy1s] at hy1_edge
            by_cases hej1 : e = shiftIdx x₀ (j + 1)
            · exact ⟨j + 1, by omega, hj1r, hej1⟩
            · exfalso
              have hne2 : shiftIdx x₀ (j + 1) ≠ nextIdx e := by
                intro h
                apply hej
                have := congrArg prevIdx h
                rw [prevIdx_shiftIdx_succ, prevIdx_nextIdx] at this
                exact this.symm
              exact vertex_not_mem_other_edge hv (Ne.symm hej1) hne2 hy1_edge
          · exfalso
            rw [hy1s] at hy1_edge
            exact edge_interior_not_mem_other_edge hv hej
              (lt_of_le_of_ne hs0 (Ne.symm hs0')) (lt_of_le_of_ne hs1 hs1') hy1_edge
    rcases he_in_rem with ⟨j', hj1', hj2', rfl⟩
    by_cases hy2g : y₂ = v g
    · exact Or.inr hy2g
    · left
      refine ⟨?_, hy2g⟩
      simp only [Set.mem_iUnion]
      exact ⟨j', hj1', hj2', hy2_edge⟩
  -- Step 2: Lift to SlidesTo
  have hsl_inv : ∀ y₁ y₂ : ℝ × ℝ,
      SlidesTo v g (v d) y₁ y₂ →
      y₁ ∈ remChainCCW v x₀ g r (t + 1) ∪ {v g} →
      y₂ ∈ remChainCCW v x₀ g r (t + 1) ∪ {v g} := by
    intro y₁ y₂ h
    induction h with
    | refl => intro hy; exact hy
    | tail _ hstep ih =>
      intro hy
      rcases ih hy with hrem | hg
      · exact hedge_inv _ _ hrem hstep
      · exfalso
        rcases hstep with ⟨_, a, b, t₁, t₂, -, -, ht12, -, heq, -, hdir⟩
        have hne := (hdir t₁ (le_refl t₁) ht12).1
        rw [← heq] at hne
        exact hne hg
  -- Step 3: Conclude for any q ∈ afterBark
  rintro q ⟨hqg, s, hs, p, hrad, hsl, hstop⟩
  -- Phase 1: s lies on an edge [w_j, w_{j+1}] with t + 1 ≤ j < r, not incident to d = w_t, so p = s
  have hp_eq : p = s := by
    rcases hs with ⟨hsu, -⟩
    simp only [Set.mem_iUnion] at hsu
    rcases hsu with ⟨j, hj1, hj2, hsj⟩
    have hd1 : d ≠ shiftIdx x₀ j := by
      intro h; have := shiftIdx_inj_of_lt x₀ (by omega) (by omega) h; omega
    have hd2 : d ≠ nextIdx (shiftIdx x₀ j) := by
      rw [← shiftIdx_succ]
      intro h; have := shiftIdx_inj_of_lt x₀ (by omega) (by omega) h; omega
    exact (isRadialHit_self_of_nonincident_edge hv hd1 hd2 hsj).mp hrad
  rw [hp_eq] at hsl
  have hq_in : q ∈ remChainCCW v x₀ g r (t + 1) := by
    rcases hsl_inv s q hsl (Or.inl hs) with hrem | hg
    · exact hrem
    · exact absurd hg hqg
  have hst : IsStuck v g (v d) q := hstop.resolve_left hqg
  -- Step 4: Rule out edge j = t + 1 (excluding its right endpoint w_{t+2})
  rcases hq_in with ⟨hqu, -⟩
  simp only [Set.mem_iUnion] at hqu
  rcases hqu with ⟨j, hj1, hj2, hqj⟩
  by_cases hjt : j = t + 1
  · subst hjt
    -- If q = v (nextIdx (shiftIdx x₀ (t + 1))) = v (shiftIdx x₀ (t + 2)):
    -- either t + 2 = r (so q = v g, contradiction) or q ∈ edgeSeg (t + 2) ⊆ remChainCCW (t + 2)!
    by_cases hqend : q = v (nextIdx (shiftIdx x₀ (t + 1)))
    · rw [← shiftIdx_succ] at hqend
      by_cases ht2r : t + 2 = r
      · rw [ht2r, hwg] at hqend; exact absurd hqend hqg
      · refine ⟨?_, hqg⟩
        simp only [Set.mem_iUnion]
        exact ⟨t + 2, le_refl _, by omega, hqend ▸ vertex_mem_edgeSeg_left v _⟩
    · exfalso
      have hdir : shiftIdx x₀ (t + 1) = d ∨
          0 < dot2 (v (shiftIdx x₀ (t + 1)) - v d)
            (v (nextIdx (shiftIdx x₀ (t + 1))) - v (shiftIdx x₀ (t + 1))) := by
        right; rw [← shiftIdx_succ]; exact hobt
      have hqd : q ≠ v d := by
        intro h
        have hd1 : d ≠ shiftIdx x₀ (t + 1) := by
          intro h'; have := shiftIdx_inj_of_lt x₀ (by omega) (by omega) h'; omega
        have hd2 : d ≠ nextIdx (shiftIdx x₀ (t + 1)) := by
          rw [← shiftIdx_succ]
          intro h'; have := shiftIdx_inj_of_lt x₀ (by omega) (by omega) h'; omega
        exact vertex_not_mem_other_edge hv hd1 hd2 (h ▸ hqj)
      exact not_isStuck_on_ccw_edge hv hdir hqj hqd hqend hst
  · refine ⟨?_, hqg⟩
    simp only [Set.mem_iUnion]
    exact ⟨j, by omega, hj2, hqj⟩

private lemma ccw_sweep_herdable {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) (g x₀ : Fin n) (hxg : x₀ ≠ g)
    (hcw_clear : ∀ i : Fin n, i ≠ x₀ → i ≠ g → ccwDist x₀ g ≤ ccwDist x₀ i →
      0 < dot2 (v i - v x₀) (v (prevIdx i) - v i))
    (hccw_obt : ∀ m : ℕ, 1 ≤ m → m < ccwDist x₀ g →
      ¬ IsNonObtuseVertex v (shiftIdx x₀ m)) :
    ∃ k : ℕ, k ≤ n - 2 ∧ IsKHerdable v g x₀ k := by
  have hn := hv.1
  set r := ccwDist x₀ g
  have hr_pos : 1 ≤ r := ccwDist_pos_of_ne hxg
  have hr_lt : r < n := ccwDist_lt x₀ g
  have hwg : shiftIdx x₀ r = g := shiftIdx_ccwDist x₀ g
  by_cases hr1 : r = 1
  · -- 1-herdable directly!
    refine ⟨1, by omega, (one_herdable_iff hv g x₀ hxg).mpr ?_⟩
    intro i hix hig
    have hle : r ≤ ccwDist x₀ i := by
      have hpos := ccwDist_pos_of_ne hix.symm
      omega
    rw [towardGate_of_cw hle]
    exact hcw_clear i hix hig hle
  · -- r ≥ 2: use k = r - 1 barks at w_0, w_1, ..., w_{r-2}
    have hr2 : 2 ≤ r := by omega
    set k := r - 1
    have hk1 : 1 ≤ k := by omega
    have hkn : k ≤ n - 2 := by omega
    let d : Fin k → Fin n := fun i => shiftIdx x₀ i.val
    let Sfn : ℕ → Set (ℝ × ℝ) :=
      Nat.rec (polygonSet v \ {v x₀}) (fun m prev => afterBark v g (v (shiftIdx x₀ m)) prev)
    let S : Fin (k + 1) → Set (ℝ × ℝ) := fun i => Sfn i.val
    have hobt_dot : ∀ m : ℕ, 1 ≤ m → m < r →
        0 < dot2 (v (shiftIdx x₀ m) - v (shiftIdx x₀ (m - 1)))
          (v (shiftIdx x₀ (m + 1)) - v (shiftIdx x₀ m)) := by
      intro m hm1 hmr
      have hnot := hccw_obt m hm1 hmr
      unfold IsNonObtuseVertex at hnot
      push Not at hnot
      have hp : prevIdx (shiftIdx x₀ m) = shiftIdx x₀ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this]
        exact prevIdx_shiftIdx_succ x₀ (m - 1)
      rw [hp, ← shiftIdx_succ] at hnot
      have heq : dot2 (v (shiftIdx x₀ m) - v (shiftIdx x₀ (m - 1)))
          (v (shiftIdx x₀ (m + 1)) - v (shiftIdx x₀ m)) =
          -dot2 (v (shiftIdx x₀ (m - 1)) - v (shiftIdx x₀ m))
            (v (shiftIdx x₀ (m + 1)) - v (shiftIdx x₀ m)) := by
        unfold dot2; simp; ring
      linarith
    -- Base invariant: Sfn 1 ⊆ remChainCCW v x₀ g r 2
    have hS1 : Sfn 1 ⊆ remChainCCW v x₀ g r 2 := by
      rintro q ⟨hqg, s, ⟨-, hsx⟩, hreach⟩
      rw [shiftIdx_zero] at hreach
      have hqx : q ≠ v x₀ := reachesRestingPoint_ne_dog hsx hreach
      rcases hreach with ⟨p, -, -, hqeq | hst⟩
      · exact absurd hqeq hqg
      · have hbd := hst.1
        rw [polygonBoundary, Set.mem_iUnion] at hbd
        rcases hbd with ⟨e, he⟩
        -- Express e as shiftIdx x₀ j with j = ccwDist x₀ e < n
        set j := ccwDist x₀ e
        have hjlt : j < n := ccwDist_lt x₀ e
        have hej : e = shiftIdx x₀ j := (shiftIdx_ccwDist x₀ e).symm
        rw [hej] at he
        by_cases hjr : j < r
        · by_cases hj2 : 2 ≤ j
          · refine ⟨?_, hqg⟩
            simp only [Set.mem_iUnion]
            exact ⟨j, hj2, hjr, he⟩
          · -- j = 0 or j = 1: show q cannot be stuck unless q = v (shiftIdx x₀ 2)
            by_cases hj0 : j = 0
            · rw [hj0, shiftIdx_zero] at he
              by_cases hq1 : q = v (nextIdx x₀)
              · exfalso
                have hpos := hobt_dot 1 (le_refl 1) (by omega)
                rw [Nat.sub_self, shiftIdx_zero, shiftIdx_one] at hpos
                rw [show shiftIdx x₀ 2 = nextIdx (nextIdx x₀) by simp [shiftIdx_succ, shiftIdx_zero]] at hpos
                exact not_isStuck_of_edge_dir_pos (nextIdx x₀) (v (nextIdx x₀)) (v (nextIdx (nextIdx x₀)))
                  (Or.inl ⟨rfl, rfl⟩) (le_refl 0) zero_lt_one (by simpa using hpos) (by simpa [hq1] using hst)
              · exfalso
                exact not_isStuck_on_ccw_edge hv (Or.inl rfl) he hqx hq1 hst
            · have hj1 : j = 1 := by omega
              rw [hj1] at he
              by_cases hq2 : q = v (nextIdx (shiftIdx x₀ 1))
              · rw [← shiftIdx_succ] at hq2
                by_cases hr2' : r = 2
                · change q = v (shiftIdx x₀ 2) at hq2
                  rw [← hr2', hwg] at hq2; exact absurd hq2 hqg
                · refine ⟨?_, hqg⟩
                  simp only [Set.mem_iUnion]
                  exact ⟨2, le_refl 2, by omega, hq2 ▸ vertex_mem_edgeSeg_left v _⟩
              · exfalso
                have hpos := hobt_dot 1 (le_refl 1) (by omega)
                rw [Nat.sub_self, shiftIdx_zero] at hpos
                rw [show shiftIdx x₀ (1 + 1) = nextIdx (shiftIdx x₀ 1) from shiftIdx_succ x₀ 1] at hpos
                exact not_isStuck_on_ccw_edge hv (Or.inr hpos) he hqx hq2 hst
        · -- e is on the CW chain: r ≤ j < n
          exfalso
          have hle : r ≤ j := le_of_not_gt hjr
          have hdir : nextIdx (shiftIdx x₀ j) = x₀ ∨
              0 < dot2 (v (nextIdx (shiftIdx x₀ j)) - v x₀)
                (v (shiftIdx x₀ j) - v (nextIdx (shiftIdx x₀ j))) := by
            by_cases hnj : j + 1 = n
            · left; rw [← shiftIdx_succ, hnj, shiftIdx_n]
            · right
              have hj1n : j + 1 < n := by omega
              have hne1 : shiftIdx x₀ (j + 1) ≠ x₀ := by
                intro h; have := (shiftIdx_eq_self_iff x₀ hj1n).mp h; omega
              have hne2 : shiftIdx x₀ (j + 1) ≠ g := by
                intro h; have := ccwDist_shiftIdx x₀ hj1n; rw [h] at this; omega
              have hle2 : r ≤ ccwDist x₀ (shiftIdx x₀ (j + 1)) := by
                rw [ccwDist_shiftIdx x₀ hj1n]; omega
              have h := hcw_clear (shiftIdx x₀ (j + 1)) hne1 hne2 hle2
              rw [prevIdx_shiftIdx_succ, shiftIdx_succ] at h
              exact h
          by_cases hqstart : q = v (shiftIdx x₀ j)
          · subst hqstart
            have hne1 : shiftIdx x₀ j ≠ x₀ := fun h => hqx (congrArg v h)
            have hne2 : shiftIdx x₀ j ≠ g := fun h => hqg (congrArg v h)
            have hpos := hcw_clear (shiftIdx x₀ j) hne1 hne2 (by rw [ccwDist_shiftIdx x₀ hjlt]; exact hle)
            exact not_isStuck_of_edge_dir_pos (prevIdx (shiftIdx x₀ j)) (v (shiftIdx x₀ j))
              (v (prevIdx (shiftIdx x₀ j))) (Or.inr ⟨by rw [nextIdx_prevIdx], rfl⟩)
              (le_refl 0) zero_lt_one (by simpa using hpos) (by simpa using hst)
          · exact not_isStuck_on_cw_edge hv hdir he hqx hqstart hst
    -- Inductive invariant: for 1 ≤ m ≤ k, Sfn m ⊆ remChainCCW v x₀ g r (m + 1)
    have hSinv : ∀ m : ℕ, 1 ≤ m → m ≤ k → Sfn m ⊆ remChainCCW v x₀ g r (m + 1) := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro _ hmk
        by_cases hm0 : m = 0
        · subst hm0; exact hS1
        · have hm1 : 1 ≤ m := by omega
          have hprev := ih hm1 (by omega)
          have hmono : afterBark v g (v (shiftIdx x₀ m)) (Sfn m) ⊆
              afterBark v g (v (shiftIdx x₀ m)) (remChainCCW v x₀ g r (m + 1)) := by
            rintro q ⟨hqg, s, hs, hreach⟩
            exact ⟨hqg, s, hprev hs, hreach⟩
          have hobt_m := hobt_dot (m + 1) (by omega) (by omega)
          rw [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega] at hobt_m
          have hstep := remChainCCW_step_invariant hv (rfl : r = ccwDist x₀ g) hm1 (by omega) hobt_m
          exact Set.Subset.trans hmono hstep
    refine ⟨k, hkn, hk1, d, S, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · intro i h
      dsimp only [d] at h
      have h1 := ccwDist_shiftIdx x₀ (lt_trans i.isLt (by omega))
      rw [h] at h1; omega
    · intro h0; exact shiftIdx_zero x₀
    · intro i; rfl
    · -- Cleared boundary walk from d i = shiftIdx x₀ i to d (i + 1) = shiftIdx x₀ (i + 1)
      intro i hi
      left
      have hsub := hSinv (i + 1) (by omega) (by omega)
      have hdist1 : ccwDist (shiftIdx x₀ i) (shiftIdx x₀ (i + 1)) = 1 := by
        rw [shiftIdx_succ, ccwDist_nextIdx (by omega)]
      -- Show edgeSeg v (shiftIdx x₀ i) is disjoint from remChainCCW v x₀ g r (i + 2)
      have hdisj_rem : Disjoint (edgeSeg v (shiftIdx x₀ i)) (remChainCCW v x₀ g r (i + 2)) := by
        rw [Set.disjoint_left]
        rintro p hpi ⟨hpu, hpg⟩
        simp only [Set.mem_iUnion] at hpu
        rcases hpu with ⟨j, hj1, hj2, hpj⟩
        have h1 : shiftIdx x₀ j ≠ shiftIdx x₀ i := by
          intro h; have := shiftIdx_inj_of_lt x₀ (by omega) (by omega) h; omega
        have h2 : shiftIdx x₀ j ≠ nextIdx (shiftIdx x₀ i) := by
          rw [← shiftIdx_succ]
          intro h; have := shiftIdx_inj_of_lt x₀ (by omega) (by omega) h; omega
        by_cases h3 : shiftIdx x₀ i = nextIdx (shiftIdx x₀ j)
        · -- Only possible if i = 0 and j + 1 = n, impossible since j < r < n!
          rw [← shiftIdx_succ] at h3
          have := shiftIdx_inj_of_lt x₀ (by omega) (by omega) h3
          omega
        · exact Set.disjoint_left.mp (edgeSeg_disjoint_of_nonadj hv h1 h2 h3) hpi hpj
      have hdisj_S : Disjoint (edgeSeg v (shiftIdx x₀ i)) (Sfn (i + 1)) :=
        Disjoint.mono_right hsub hdisj_rem
      constructor
      · intro m hm
        rw [hdist1] at hm
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl
        · rw [shiftIdx_zero]
          refine ⟨?_, Set.disjoint_left.mp hdisj_S (vertex_mem_edgeSeg_left v _)⟩
          intro h; dsimp only [d] at h; have := ccwDist_shiftIdx x₀ (show i < n by omega); rw [h] at this; omega
        · rw [shiftIdx_one, ← shiftIdx_succ]
          refine ⟨?_, Set.disjoint_left.mp hdisj_S (by
            simpa [shiftIdx_succ] using vertex_mem_edgeSeg_right v (shiftIdx x₀ i))⟩
          intro h; dsimp only [d] at h; have := ccwDist_shiftIdx x₀ (show i + 1 < n by omega); rw [h] at this; omega
      · intro m hm
        rw [hdist1] at hm
        have hm0 : m = 0 := by omega
        subst hm0
        rw [shiftIdx_zero]
        exact hdisj_S
    · -- S k = Sfn (r - 1) ⊆ remChainCCW v x₀ g r r = ∅
      have hsub := hSinv k hk1 (le_refl k)
      have hkr : k + 1 = r := by omega
      rw [hkr, remChainCCW_eq_empty] at hsub
      exact Set.subset_eq_empty hsub rfl

/-- In a convex polygon where `x₀` and `g` are non-obtuse and all other vertices are strictly
obtuse, at least one of the two boundary chains between `x₀` and `g` clears completely on a
single bark from `x₀`. -/
private lemma at_least_one_chain_clears {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) (x₀ g : Fin n) (hxg : x₀ ≠ g)
    (hx₀ : IsNonObtuseVertex v x₀) (hg : IsNonObtuseVertex v g)
    (hother : ∀ i : Fin n, i ≠ x₀ → i ≠ g → ¬ IsNonObtuseVertex v i) :
    (∀ i : Fin n, i ≠ x₀ → i ≠ g → ccwDist x₀ g ≤ ccwDist x₀ i →
      0 < dot2 (v i - v x₀) (v (prevIdx i) - v i)) ∨
    (∀ i : Fin n, i ≠ x₀ → i ≠ g → ccwDist x₀ i < ccwDist x₀ g →
      0 < dot2 (v i - v x₀) (v (nextIdx i) - v i)) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨u, hux, hug, hule, hudot⟩, ⟨w, hwx, hwg, hwlt, hwdot⟩⟩
  have hn := hv.1
  have hgu : ccwDist x₀ g < ccwDist x₀ u := by
    have hne : ccwDist x₀ u ≠ ccwDist x₀ g := by
      intro h; apply hug; rw [← shiftIdx_ccwDist x₀ u, h, shiftIdx_ccwDist]
    omega
  -- The four vertices x₀, w, g, u are in strict cyclic CCW order!
  have hdw_pos : 0 < ccwDist x₀ w := ccwDist_pos_of_ne hwx.symm
  have hdu_lt : ccwDist x₀ u < n := ccwDist_lt x₀ u
  -- 1. All 4 cross products of quadrilateral (x₀, w, g, u) are > 0
  have hcA : 0 < cross2 (v w - v x₀) (v u - v x₀) :=
    cross2_strict_of_ccwDist hv x₀ w u hwx (lt_trans hwlt hgu)
  have hcB : 0 < cross2 (v g - v w) (v x₀ - v w) := by
    have hwg_ne : g ≠ w := hwg.symm
    have h1 : ccwDist w g = ccwDist x₀ g - ccwDist x₀ w := by
      simpa [shiftIdx_ccwDist] using ccwDist_add_shiftIdx x₀ (le_of_lt hwlt) (ccwDist_lt x₀ g)
    have h2 : ccwDist w x₀ = n - ccwDist x₀ w := by
      have := ccwDist_symm hwx.symm; omega
    exact cross2_strict_of_ccwDist hv w g x₀ hwg_ne (by omega)
  have hcC : 0 < cross2 (v u - v g) (v w - v g) := by
    have h1 : ccwDist g u = ccwDist x₀ u - ccwDist x₀ g := by
      simpa [shiftIdx_ccwDist] using ccwDist_add_shiftIdx x₀ (le_of_lt hgu) hdu_lt
    have h2 : ccwDist g w = n + ccwDist x₀ w - ccwDist x₀ g := by
      simpa [shiftIdx_ccwDist] using ccwDist_shiftIdx_wrap x₀ hwlt (ccwDist_lt x₀ g)
    exact cross2_strict_of_ccwDist hv g u w hug (by omega)
  have hcD : 0 < cross2 (v x₀ - v u) (v g - v u) := by
    have h1 : ccwDist u x₀ = n - ccwDist x₀ u := by
      have := ccwDist_symm hux.symm; omega
    have h2 : ccwDist u g = n + ccwDist x₀ g - ccwDist x₀ u := by
      simpa [shiftIdx_ccwDist] using ccwDist_shiftIdx_wrap x₀ hgu hdu_lt
    exact cross2_strict_of_ccwDist hv u x₀ g hux.symm (by omega)
  -- 2. At x₀: 0 ≤ dot2 (v w - v x₀) (v u - v x₀) (and > 0 if w ≠ nextIdx x₀)
  have hcone_dot : ∀ (p a b : Fin n), IsNonObtuseVertex v p →
      0 ≤ cross2 (v (nextIdx p) - v p) (v a - v p) →
      0 ≤ cross2 (v a - v p) (v (prevIdx p) - v p) →
      0 ≤ cross2 (v (nextIdx p) - v p) (v b - v p) →
      0 ≤ cross2 (v b - v p) (v (prevIdx p) - v p) →
      0 ≤ dot2 (v a - v p) (v b - v p) := by
    intro p a b hp ha1 ha2 hb1 hb2
    set e₁ := v (nextIdx p) - v p
    set e₂ := v (prevIdx p) - v p
    have hdet : 0 < cross2 e₁ e₂ := cross2_prev_next_pos hv p
    have hda := cross2_decomp e₁ e₂ (v a - v p) (ne_of_gt hdet)
    have hdb := cross2_decomp e₁ e₂ (v b - v p) (ne_of_gt hdet)
    rw [hda, hdb, dot2_add_left, dot2_add_right, dot2_add_right,
      dot2_smul_left, dot2_smul_left, dot2_smul_left, dot2_smul_left,
      dot2_smul_right, dot2_smul_right, dot2_smul_right, dot2_smul_right,
      dot2_comm e₂ e₁]
    have h12 : 0 ≤ dot2 e₁ e₂ := by rw [dot2_comm]; exact hp
    have hα1 : 0 ≤ cross2 (v a - v p) e₂ / cross2 e₁ e₂ := div_nonneg ha2 (le_of_lt hdet)
    have hα2 : 0 ≤ cross2 e₁ (v a - v p) / cross2 e₁ e₂ := div_nonneg ha1 (le_of_lt hdet)
    have hβ1 : 0 ≤ cross2 (v b - v p) e₂ / cross2 e₁ e₂ := div_nonneg hb2 (le_of_lt hdet)
    have hβ2 : 0 ≤ cross2 e₁ (v b - v p) / cross2 e₁ e₂ := div_nonneg hb1 (le_of_lt hdet)
    have he1 := dot2_self_nonneg e₁
    have he2 := dot2_self_nonneg e₂
    positivity
  have hprev_nonneg : ∀ (p q : Fin n), 0 ≤ cross2 (v q - v p) (v (prevIdx p) - v p) := by
    intro p q
    have hmem := vertex_mem_polygonSet hv q (prevIdx p)
    rw [nextIdx_prevIdx] at hmem
    have heq : cross2 (v q - v p) (v (prevIdx p) - v p) =
        cross2 (v p - v (prevIdx p)) (v q - v (prevIdx p)) := by
      unfold cross2; simp; ring
    linarith
  have hdA : 0 ≤ dot2 (v w - v x₀) (v u - v x₀) :=
    hcone_dot x₀ w u hx₀ (vertex_mem_polygonSet hv w x₀) (hprev_nonneg x₀ w)
      (vertex_mem_polygonSet hv u x₀) (hprev_nonneg x₀ u)
  have hdC : 0 ≤ dot2 (v u - v g) (v w - v g) :=
    hcone_dot g u w hg (vertex_mem_polygonSet hv u g) (hprev_nonneg g u)
      (vertex_mem_polygonSet hv w g) (hprev_nonneg g w)
  -- 3. At w: 0 ≤ dot2 (v g - v w) (v x₀ - v w) (and > 0 if nextIdx w ≠ g)
  have hdB : 0 ≤ dot2 (v g - v w) (v x₀ - v w) := by
    by_cases hng : nextIdx w = g
    · rw [← hng]
      have : dot2 (v (nextIdx w) - v w) (v x₀ - v w) = -dot2 (v w - v x₀) (v (nextIdx w) - v w) := by
        unfold dot2; simp; ring
      linarith
    · set e₁ := v (nextIdx w) - v w
      set e₂ := v x₀ - v w
      have hdet : 0 < cross2 e₁ e₂ := hv.2 w x₀ hwx.symm (by
        intro h
        have hlt_w : ccwDist x₀ w + 1 < n := by omega
        have : ccwDist x₀ (nextIdx w) = ccwDist x₀ w + 1 := by
          calc ccwDist x₀ (nextIdx w)
              = ccwDist x₀ (shiftIdx x₀ (ccwDist x₀ w + 1)) := by
                  rw [shiftIdx_succ, shiftIdx_ccwDist]
            _ = ccwDist x₀ w + 1 := ccwDist_shiftIdx x₀ hlt_w
        rw [← h, ccwDist_self] at this; omega)
      have hdecomp := cross2_decomp e₁ e₂ (v g - v w) (ne_of_gt hdet)
      have h1 : 0 < cross2 e₁ (v g - v w) := hv.2 w g hwg.symm (Ne.symm hng)
      have h2 : 0 < cross2 (v g - v w) e₂ := hcB
      rw [hdecomp, dot2_add_left, dot2_smul_left, dot2_smul_left]
      have hl1 : 0 < cross2 (v g - v w) e₂ / cross2 e₁ e₂ := div_pos h2 hdet
      have hl2 : 0 < cross2 e₁ (v g - v w) / cross2 e₁ e₂ := div_pos h1 hdet
      have hdot1 : 0 ≤ dot2 e₁ e₂ := by
        have : dot2 e₁ e₂ = -dot2 (v w - v x₀) (v (nextIdx w) - v w) := by
          simp only [e₁, e₂]; unfold dot2; simp; ring
        linarith
      have he2 := dot2_self_nonneg e₂
      positivity
  -- 4. At u: 0 ≤ dot2 (v x₀ - v u) (v g - v u)
  have hdD : 0 ≤ dot2 (v x₀ - v u) (v g - v u) := by
    by_cases hpg : prevIdx u = g
    · rw [← hpg]
      have : dot2 (v x₀ - v u) (v (prevIdx u) - v u) = -dot2 (v u - v x₀) (v (prevIdx u) - v u) := by
        unfold dot2; simp; ring
      linarith
    · set e₁ := v x₀ - v u
      set e₂ := v (prevIdx u) - v u
      have hux_prev : prevIdx u ≠ x₀ := by
        intro h
        have h1 : ccwDist x₀ (prevIdx u) = ccwDist x₀ u - 1 := by
          have : u = shiftIdx x₀ ((ccwDist x₀ u - 1) + 1) := by
            rw [Nat.sub_add_cancel (by omega), shiftIdx_ccwDist]
          conv_lhs => rw [this]
          rw [prevIdx_shiftIdx_succ, ccwDist_shiftIdx x₀ (by omega)]
        rw [h, ccwDist_self] at h1; omega
      have hdet : 0 < cross2 e₁ e₂ := by
        have hmem := hv.2 (prevIdx u) x₀ hux_prev.symm (by rw [nextIdx_prevIdx]; exact hux.symm)
        rw [nextIdx_prevIdx] at hmem
        have heq : cross2 e₁ e₂ = cross2 (v u - v (prevIdx u)) (v x₀ - v (prevIdx u)) := by
          simp only [e₁, e₂]; unfold cross2; simp; ring
        linarith
      have hdecomp := cross2_decomp e₁ e₂ (v g - v u) (ne_of_gt hdet)
      have h1 : 0 < cross2 e₁ (v g - v u) := hcD
      have h2 : 0 < cross2 (v g - v u) e₂ := by
        have hmem := hv.2 (prevIdx u) g (Ne.symm hpg) (by rw [nextIdx_prevIdx]; exact hug.symm)
        rw [nextIdx_prevIdx] at hmem
        have heq : cross2 (v g - v u) e₂ = cross2 (v u - v (prevIdx u)) (v g - v (prevIdx u)) := by
          simp only [e₂]; unfold cross2; simp; ring
        linarith
      rw [hdecomp, dot2_add_right, dot2_smul_right, dot2_smul_right]
      have hl1 : 0 < cross2 (v g - v u) e₂ / cross2 e₁ e₂ := div_pos h2 hdet
      have hl2 : 0 < cross2 e₁ (v g - v u) / cross2 e₁ e₂ := div_pos h1 hdet
      have hdot2 : 0 ≤ dot2 e₁ e₂ := by
        have : dot2 e₁ e₂ = -dot2 (v u - v x₀) (v (prevIdx u) - v u) := by
          simp only [e₁, e₂]; unfold dot2; simp; ring
        linarith
      have he1 := dot2_self_nonneg e₁
      positivity
  -- 5. Apply quadrilateral lemma: all 4 dot products must be 0!
  obtain ⟨hA0, hB0, -, -⟩ :=
    quad_all_nonobtuse_eq_zero (v x₀) (v w) (v g) (v u) hcA hcB hcC hcD hdA hdB hdC hdD
  -- 6. From hA0 = 0, deduce w = nextIdx x₀
  have hw_next : w = nextIdx x₀ := by
    by_contra hwn
    set e₁ := v (nextIdx x₀) - v x₀
    set e₂ := v (prevIdx x₀) - v x₀
    have hdet : 0 < cross2 e₁ e₂ := cross2_prev_next_pos hv x₀
    have hdw := cross2_decomp e₁ e₂ (v w - v x₀) (ne_of_gt hdet)
    have hdu := cross2_decomp e₁ e₂ (v u - v x₀) (ne_of_gt hdet)
    have hw1 : 0 < cross2 e₁ (v w - v x₀) := hv.2 x₀ w hwx hwn
    have hun : u ≠ nextIdx x₀ := by
      intro h; rw [h, ccwDist_nextIdx (by omega)] at hgu
      have := ccwDist_pos_of_ne hxg; omega
    have hu1 : 0 < cross2 e₁ (v u - v x₀) := hv.2 x₀ u hux hun
    have hw2 : 0 ≤ cross2 (v w - v x₀) e₂ := hprev_nonneg x₀ w
    have hu2 : 0 ≤ cross2 (v u - v x₀) e₂ := hprev_nonneg x₀ u
    have he2pos : 0 < dot2 e₂ e₂ :=
      dot2_self_pos (sub_ne_zero.mpr (convex_vertex_ne hv (prevIdx_ne_self (by omega) x₀)))
    have h12 : 0 ≤ dot2 e₁ e₂ := by rw [dot2_comm]; exact hx₀
    have hα2 : 0 < cross2 e₁ (v w - v x₀) / cross2 e₁ e₂ := div_pos hw1 hdet
    have hβ2 : 0 < cross2 e₁ (v u - v x₀) / cross2 e₁ e₂ := div_pos hu1 hdet
    have hα1 : 0 ≤ cross2 (v w - v x₀) e₂ / cross2 e₁ e₂ := div_nonneg hw2 (le_of_lt hdet)
    have hβ1 : 0 ≤ cross2 (v u - v x₀) e₂ / cross2 e₁ e₂ := div_nonneg hu2 (le_of_lt hdet)
    rw [hdw, hdu, dot2_add_left, dot2_add_right, dot2_add_right,
      dot2_smul_left, dot2_smul_left, dot2_smul_left, dot2_smul_left,
      dot2_smul_right, dot2_smul_right, dot2_smul_right, dot2_smul_right,
      dot2_comm e₂ e₁] at hA0
    have hpos_term : 0 < (cross2 e₁ (v w - v x₀) / cross2 e₁ e₂) *
        ((cross2 e₁ (v u - v x₀) / cross2 e₁ e₂) * dot2 e₂ e₂) :=
      mul_pos hα2 (mul_pos hβ2 he2pos)
    have hterm1 : 0 ≤ (cross2 (v w - v x₀) e₂ / cross2 e₁ e₂) *
        ((cross2 (v u - v x₀) e₂ / cross2 e₁ e₂) * dot2 e₁ e₁) := by
      have := dot2_self_nonneg e₁; positivity
    have hterm2 : 0 ≤ (cross2 (v w - v x₀) e₂ / cross2 e₁ e₂) *
        ((cross2 e₁ (v u - v x₀) / cross2 e₁ e₂) * dot2 e₁ e₂) := by positivity
    have hterm3 : 0 ≤ (cross2 e₁ (v w - v x₀) / cross2 e₁ e₂) *
        ((cross2 (v u - v x₀) e₂ / cross2 e₁ e₂) * dot2 e₁ e₂) := by positivity
    linarith
  -- 7. From hB0 = 0, deduce nextIdx w = g
  have hwg_next : nextIdx w = g := by
    by_contra hng
    set e₁ := v (nextIdx w) - v w
    set e₂ := v x₀ - v w
    have hdet : 0 < cross2 e₁ e₂ := hv.2 w x₀ hwx.symm (by
      intro h
      have hlt_w : ccwDist x₀ w + 1 < n := by omega
      have : ccwDist x₀ (nextIdx w) = ccwDist x₀ w + 1 := by
        calc ccwDist x₀ (nextIdx w)
            = ccwDist x₀ (shiftIdx x₀ (ccwDist x₀ w + 1)) := by
                rw [shiftIdx_succ, shiftIdx_ccwDist]
          _ = ccwDist x₀ w + 1 := ccwDist_shiftIdx x₀ hlt_w
      rw [← h, ccwDist_self] at this; omega)
    have hdecomp := cross2_decomp e₁ e₂ (v g - v w) (ne_of_gt hdet)
    have h1 : 0 < cross2 e₁ (v g - v w) := hv.2 w g hwg.symm (Ne.symm hng)
    have h2 : 0 < cross2 (v g - v w) e₂ := hcB
    have hl1 : 0 < cross2 (v g - v w) e₂ / cross2 e₁ e₂ := div_pos h2 hdet
    have hl2 : 0 < cross2 e₁ (v g - v w) / cross2 e₁ e₂ := div_pos h1 hdet
    have he2pos : 0 < dot2 e₂ e₂ :=
      dot2_self_pos (sub_ne_zero.mpr (convex_vertex_ne hv hwx.symm))
    have hdot1 : 0 ≤ dot2 e₁ e₂ := by
      have : dot2 e₁ e₂ = -dot2 (v w - v x₀) (v (nextIdx w) - v w) := by
        simp only [e₁, e₂]; unfold dot2; simp; ring
      linarith
    rw [hdecomp, dot2_add_left, dot2_smul_left, dot2_smul_left] at hB0
    have hpos_term : 0 < (cross2 e₁ (v g - v w) / cross2 e₁ e₂) * dot2 e₂ e₂ :=
      mul_pos hl2 he2pos
    have hnn_term : 0 ≤ (cross2 (v g - v w) e₂ / cross2 e₁ e₂) * dot2 e₁ e₂ := by positivity
    linarith
  -- 8. Contradiction: w is non-obtuse since prevIdx w = x₀ and nextIdx w = g!
  have hw_nonobt : IsNonObtuseVertex v w := by
    unfold IsNonObtuseVertex
    rw [hw_next, prevIdx_nextIdx, ← hw_next, hwg_next, dot2_comm]
    linarith
  exact hother w hwx hwg hw_nonobt

private lemma herdable_of_le_two_nonObtuse {n : ℕ} {v : Fin n → ℝ × ℝ}
    (hv : IsConvexPolygon v) (hle : nonObtuseCount v ≤ 2) :
    ∃ (g x₀ : Fin n) (k : ℕ), k ≤ n - 2 ∧ IsKHerdable v g x₀ k := by
  have hn := hv.1
  let _ : DecidablePred (IsNonObtuseVertex v) := Classical.decPred _
  let F : Finset (Fin n) := Finset.univ.filter (IsNonObtuseVertex v)
  have hFcard : F.card ≤ 2 := hle
  by_cases hF2 : F.card = 2
  · obtain ⟨x₀, g, hxg, hFeq⟩ := Finset.card_eq_two.mp hF2
    have hx₀ : IsNonObtuseVertex v x₀ := by
      have : x₀ ∈ F := by rw [hFeq]; simp
      exact (Finset.mem_filter.mp this).2
    have hg : IsNonObtuseVertex v g := by
      have : g ∈ F := by rw [hFeq]; simp
      exact (Finset.mem_filter.mp this).2
    have hother : ∀ i : Fin n, i ≠ x₀ → i ≠ g → ¬ IsNonObtuseVertex v i := by
      intro i h1 h2 hnon
      have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnon⟩
      rw [hFeq, Finset.mem_insert, Finset.mem_singleton] at hiF
      rcases hiF with rfl | rfl <;> contradiction
    rcases at_least_one_chain_clears hv x₀ g hxg hx₀ hg hother with hcw | hccw
    · obtain ⟨k, hkn, hk⟩ := ccw_sweep_herdable hv g x₀ hxg hcw (fun m hm1 hmr => by
        have hmn : m < n := lt_trans hmr (ccwDist_lt x₀ g)
        refine hother (shiftIdx x₀ m) ?_ ?_
        · intro h; have := (shiftIdx_eq_self_iff x₀ hmn).mp h; omega
        · intro h; have := ccwDist_shiftIdx x₀ hmn; rw [h] at this; omega)
      exact ⟨g, x₀, k, hkn, hk⟩
    · -- Use reflection to reduce CW sweep to CCW sweep!
      have hv' := reflPoly_isConvex hv
      have hxg' : revIdx x₀ ≠ revIdx g := fun h => hxg (revIdx_injective h)
      have hcw' : ∀ i : Fin n, i ≠ revIdx x₀ → i ≠ revIdx g →
          ccwDist (revIdx x₀) (revIdx g) ≤ ccwDist (revIdx x₀) i →
          0 < dot2 (reflPoly v i - reflPoly v (revIdx x₀))
            (reflPoly v (prevIdx i) - reflPoly v i) := by
        intro i hix hig hle'
        set j := revIdx i
        have hjx : j ≠ x₀ := fun h => hix (by rw [← h, revIdx_invol])
        have hjg : j ≠ g := fun h => hig (by rw [← h, revIdx_invol])
        have hsym_g := ccwDist_symm hxg
        have hsym_j := ccwDist_symm hjx.symm
        have hdist_i : ccwDist (revIdx x₀) i = ccwDist j x₀ := by
          rw [← revIdx_invol i, ccwDist_revIdx]
        have hdist_g : ccwDist (revIdx x₀) (revIdx g) = ccwDist g x₀ := ccwDist_revIdx x₀ g
        rw [hdist_i, hdist_g] at hle'
        have hjne : ccwDist x₀ j ≠ ccwDist x₀ g := by
          intro h; apply hjg; rw [← shiftIdx_ccwDist x₀ j, h, shiftIdx_ccwDist]
        have hjlt : ccwDist x₀ j < ccwDist x₀ g := by omega
        have hpos := hccw j hjx hjg hjlt
        simp only [reflPoly, ← reflPt_sub, dot2_reflPt, revIdx_prevIdx, revIdx_invol]
        exact hpos
      have hobt' : ∀ m : ℕ, 1 ≤ m → m < ccwDist (revIdx x₀) (revIdx g) →
          ¬ IsNonObtuseVertex (reflPoly v) (shiftIdx (revIdx x₀) m) := by
        intro m hm1 hmr hnon
        have hmn : m < n := lt_trans hmr (ccwDist_lt _ _)
        set j := revIdx (shiftIdx (revIdx x₀) m)
        have hjx : j ≠ x₀ := by
          intro h
          have h1 : shiftIdx (revIdx x₀) m = revIdx x₀ := by
            have := congrArg revIdx h; simpa [j, revIdx_invol] using this
          have := (shiftIdx_eq_self_iff (revIdx x₀) hmn).mp h1; omega
        have hjg : j ≠ g := by
          intro h
          have h1 : shiftIdx (revIdx x₀) m = revIdx g := by
            have := congrArg revIdx h; simpa [j, revIdx_invol] using this
          have h2 := ccwDist_shiftIdx (revIdx x₀) hmn
          rw [h1] at h2; omega
        apply hother j hjx hjg
        unfold IsNonObtuseVertex at hnon ⊢
        simp only [reflPoly, revIdx_prevIdx, revIdx_nextIdx, ← reflPt_sub, dot2_reflPt] at hnon
        rwa [dot2_comm] at hnon
      obtain ⟨k, hkn, hk⟩ := ccw_sweep_herdable hv' (revIdx g) (revIdx x₀) hxg' hcw' hobt'
      exact ⟨g, x₀, k, hkn, isKHerdable_of_reflPoly hk⟩
  · -- F.card ≤ 1: pick g covering F (if any) and x₀ = nextIdx g!
    have hF1 : F.card ≤ 1 := by omega
    obtain ⟨g, hgcov⟩ : ∃ g : Fin n, ∀ i : Fin n, i ≠ g → ¬ IsNonObtuseVertex v i := by
      by_cases hemp : F = ∅
      · refine ⟨⟨0, by omega⟩, fun i _ hnon => ?_⟩
        have : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnon⟩
        rw [hemp] at this; exact absurd this (Finset.notMem_empty i)
      · have hcard1 : F.card = 1 := by
          have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
          omega
        obtain ⟨g, hFg⟩ := Finset.card_eq_one.mp hcard1
        refine ⟨g, fun i hig hnon => ?_⟩
        have : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnon⟩
        rw [hFg, Finset.mem_singleton] at this
        exact hig this
    set x₀ := nextIdx g
    have hxg : x₀ ≠ g := nextIdx_ne_self (by omega) g
    have hdist_g : ccwDist x₀ g = n - 1 := by
      have hsym := ccwDist_symm hxg
      have h1 : ccwDist g x₀ = 1 := ccwDist_nextIdx (by omega) g
      omega
    obtain ⟨k, hkn, hk⟩ := ccw_sweep_herdable hv g x₀ hxg
      (fun i hix hig hle => by
        have hlt := ccwDist_lt x₀ i
        have hdi : ccwDist x₀ i = n - 1 := by omega
        exfalso; apply hig
        rw [← shiftIdx_ccwDist x₀ i, hdi, ← hdist_g, shiftIdx_ccwDist])
      (fun m hm1 hmr => by
        refine hgcov (shiftIdx x₀ m) ?_
        intro h
        have := ccwDist_shiftIdx x₀ (show m < n by omega)
        rw [h] at this; omega)
    exact ⟨g, x₀, k, hkn, hk⟩

/-! ### Section 9: Part 3 (Regular `n`-gon for `n ≥ 5`) -/

private lemma regularPolygon_isConvex {n : ℕ} (hn : 5 ≤ n) :
    IsConvexPolygon (regularPolygon n) := by
  refine ⟨by omega, fun i j hji hjn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set θ : ℝ := 2 * Real.pi / (n : ℝ)
  have hθ_pos : 0 < θ := div_pos (by positivity) hn_pos
  set k : ℕ := ccwDist i j
  have hk_lt : k < n := ccwDist_lt i j
  have hk_ge2 : 2 ≤ k := by
    have hk_pos : 0 < k := ccwDist_pos_of_ne hji.symm
    have hk_ne1 : k ≠ 1 := by
      intro h1; apply hjn
      have h2 : shiftIdx i k = j := shiftIdx_ccwDist i j
      rw [h1, shiftIdx_one] at h2
      exact h2.symm
    omega
  -- Express regularPolygon angles relative to α = i.val * θ
  set α : ℝ := (i.val : ℝ) * θ
  have hvi : regularPolygon n i = (Real.cos α, Real.sin α) := by
    unfold regularPolygon; congr 1 <;> [congr 1; congr 1] <;> simp only [α, θ] <;> ring
  have hvn : regularPolygon n (nextIdx i) = (Real.cos (α + θ), Real.sin (α + θ)) := by
    unfold regularPolygon
    have hval : ((nextIdx i).val : ℝ) * θ = α + θ ∨ ((nextIdx i).val : ℝ) * θ = α + θ - 2 * Real.pi := by
      simp only [nextIdx_val]
      by_cases h1 : i.val + 1 < n
      · left; rw [Nat.mod_eq_of_lt h1]; push_cast; simp only [α]; ring
      · right
        have h2 : i.val + 1 = n := by omega
        rw [h2, Nat.mod_self]; simp only [Nat.cast_zero, zero_mul, α, θ]
        have hcast : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h2
        field_simp [ne_of_gt hn_pos]; linear_combination -2 * Real.pi * hcast
    have heq_ang : 2 * Real.pi * ((nextIdx i).val : ℝ) / (n : ℝ) = ((nextIdx i).val : ℝ) * θ := by
      simp only [θ]; ring
    rw [heq_ang]
    rcases hval with h | h
    · rw [h]
    · rw [h, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hvj : regularPolygon n j = (Real.cos (α + (k : ℝ) * θ), Real.sin (α + (k : ℝ) * θ)) := by
    unfold regularPolygon
    have hj_shift : j = shiftIdx i k := (shiftIdx_ccwDist i j).symm
    have hval : (j.val : ℝ) * θ = α + (k : ℝ) * θ ∨
        (j.val : ℝ) * θ = α + (k : ℝ) * θ - 2 * Real.pi := by
      rw [hj_shift, shiftIdx_val]
      have hi := i.isLt
      by_cases h1 : i.val + k < n
      · left; rw [Nat.mod_eq_of_lt h1]; push_cast; simp only [α]; ring
      · right
        have h2 : (i.val + k) % n = i.val + k - n := by
          calc (i.val + k) % n = ((i.val + k - n) + n) % n := by congr 1; omega
            _ = (i.val + k - n) % n := Nat.add_mod_right _ _
            _ = i.val + k - n := Nat.mod_eq_of_lt (by omega)
        rw [h2]
        have hcast : ((i.val + k - n : ℕ) : ℝ) = (i.val : ℝ) + (k : ℝ) - (n : ℝ) := by
          have hle : n ≤ i.val + k := by omega
          rw [Nat.cast_sub hle, Nat.cast_add]
        rw [hcast]
        simp only [α, θ]
        field_simp [ne_of_gt hn_pos]
    have heq_ang : 2 * Real.pi * (j.val : ℝ) / (n : ℝ) = (j.val : ℝ) * θ := by
      simp only [θ]; ring
    rw [heq_ang]
    rcases hval with h | h
    · rw [h]
    · rw [h, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  rw [hvi, hvn, hvj]
  -- Compute cross2 directly using angle subtraction and half-angle factorization!
  set A : ℝ := θ / 2
  set B : ℝ := ((k : ℝ) - 1) * θ / 2
  have hcross : cross2 ((Real.cos (α + θ), Real.sin (α + θ)) - (Real.cos α, Real.sin α))
      ((Real.cos (α + (k : ℝ) * θ), Real.sin (α + (k : ℝ) * θ)) - (Real.cos α, Real.sin α)) =
      4 * Real.sin A * Real.sin B * Real.sin (A + B) := by
    have h1 : Real.sin ((α + (k : ℝ) * θ) - (α + θ)) = Real.sin (2 * B) := by
      congr 1; simp only [B]; ring
    have h2 : Real.sin ((α + θ) - α) = Real.sin (2 * A) := by
      congr 1; simp only [A]; ring
    have h3 : Real.sin ((α + (k : ℝ) * θ) - α) = Real.sin (2 * (A + B)) := by
      congr 1; simp only [A, B]; ring
    have hcross_sin : cross2 ((Real.cos (α + θ), Real.sin (α + θ)) - (Real.cos α, Real.sin α))
        ((Real.cos (α + (k : ℝ) * θ), Real.sin (α + (k : ℝ) * θ)) - (Real.cos α, Real.sin α)) =
        Real.sin ((α + (k : ℝ) * θ) - (α + θ)) + Real.sin ((α + θ) - α) -
        Real.sin ((α + (k : ℝ) * θ) - α) := by
      unfold cross2; simp only [Prod.fst_sub, Prod.snd_sub]
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
      ring
    rw [hcross_sin, h1, h2, h3]
    have hs2A : Real.sin (2 * A) = 2 * Real.sin A * Real.cos A := Real.sin_two_mul A
    have hs2B : Real.sin (2 * B) = 2 * Real.sin B * Real.cos B := Real.sin_two_mul B
    have hs2AB : Real.sin (2 * (A + B)) = 2 * Real.sin (A + B) * Real.cos (A + B) :=
      Real.sin_two_mul (A + B)
    rw [hs2A, hs2B, hs2AB, Real.sin_add, Real.cos_add]
    have hcA := Real.sin_sq_add_cos_sq A
    have hcB := Real.sin_sq_add_cos_sq B
    linear_combination -2 * Real.sin B * Real.cos B * hcA - 2 * Real.sin A * Real.cos A * hcB
  rw [hcross]
  have hA_pos : 0 < A := by simp only [A]; linarith
  have hA_lt : A < Real.pi := by
    simp only [A, θ]
    have hn2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
    rw [div_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hk_real1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
    linarith
  have hk_real2 : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk_lt
  have hB_pos : 0 < B := by
    simp only [B]; exact div_pos (mul_pos (by linarith) hθ_pos) (by norm_num)
  have hAB_pos : 0 < A + B := by linarith
  have hAB_lt : A + B < Real.pi := by
    have hAB_eq : A + B = (k : ℝ) * Real.pi / (n : ℝ) := by simp only [A, B, θ]; ring
    rw [hAB_eq, div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  have hB_lt : B < Real.pi := by linarith
  have hsinA := Real.sin_pos_of_pos_of_lt_pi hA_pos hA_lt
  have hsinB := Real.sin_pos_of_pos_of_lt_pi hB_pos hB_lt
  have hsinAB := Real.sin_pos_of_pos_of_lt_pi hAB_pos hAB_lt
  positivity

private lemma regularPolygon_nonObtuseCount_zero {n : ℕ} (hn : 5 ≤ n) :
    nonObtuseCount (regularPolygon n) = 0 := by
  unfold nonObtuseCount
  refine Finset.card_eq_zero.mpr ((@Finset.filter_eq_empty_iff _ (IsNonObtuseVertex (regularPolygon n))
    (Classical.decPred _) Finset.univ).mpr ?_)
  intro i _ hnon
  unfold IsNonObtuseVertex at hnon
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set θ : ℝ := 2 * Real.pi / (n : ℝ)
  set α : ℝ := (i.val : ℝ) * θ
  have hvi : regularPolygon n i = (Real.cos α, Real.sin α) := by
    unfold regularPolygon; congr 1 <;> [congr 1; congr 1] <;> simp only [α, θ] <;> ring
  have hvn : regularPolygon n (nextIdx i) = (Real.cos (α + θ), Real.sin (α + θ)) := by
    unfold regularPolygon
    have hval : ((nextIdx i).val : ℝ) * θ = α + θ ∨ ((nextIdx i).val : ℝ) * θ = α + θ - 2 * Real.pi := by
      simp only [nextIdx_val]
      by_cases h1 : i.val + 1 < n
      · left; rw [Nat.mod_eq_of_lt h1]; push_cast; simp only [α]; ring
      · right
        have h2 : i.val + 1 = n := by omega
        rw [h2, Nat.mod_self]; simp only [Nat.cast_zero, zero_mul, α, θ]
        have hcast : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h2
        field_simp [ne_of_gt hn_pos]; linear_combination -2 * Real.pi * hcast
    have heq_ang : 2 * Real.pi * ((nextIdx i).val : ℝ) / (n : ℝ) = ((nextIdx i).val : ℝ) * θ := by
      simp only [θ]; ring
    rw [heq_ang]
    rcases hval with h | h
    · rw [h]
    · rw [h, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hvp : regularPolygon n (prevIdx i) = (Real.cos (α - θ), Real.sin (α - θ)) := by
    unfold regularPolygon
    have hval : ((prevIdx i).val : ℝ) * θ = α - θ ∨ ((prevIdx i).val : ℝ) * θ = α - θ + 2 * Real.pi := by
      simp only [prevIdx_val]
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · right
        rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hcast]; simp only [α, h0, Nat.cast_zero, zero_mul, zero_sub, θ]
        field_simp [ne_of_gt hn_pos]; ring
      · left
        have h1 : (i.val + n - 1) % n = i.val - 1 := by
          have : i.val + n - 1 = (i.val - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have hcast : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hcast]; simp only [α]; ring
    have heq_ang : 2 * Real.pi * ((prevIdx i).val : ℝ) / (n : ℝ) = ((prevIdx i).val : ℝ) * θ := by
      simp only [θ]; ring
    rw [heq_ang]
    rcases hval with h | h
    · rw [h]
    · rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [hvi, hvn, hvp] at hnon
  have hdot_eq : dot2 ((Real.cos (α - θ), Real.sin (α - θ)) - (Real.cos α, Real.sin α))
      ((Real.cos (α + θ), Real.sin (α + θ)) - (Real.cos α, Real.sin α)) =
      2 * Real.cos θ * (Real.cos θ - 1) := by
    unfold dot2; simp only [Prod.fst_sub, Prod.snd_sub]
    rw [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
    have hcα := Real.sin_sq_add_cos_sq α
    have hcθ := Real.sin_sq_add_cos_sq θ
    linear_combination ((Real.cos θ - 1) ^ 2 - Real.sin θ ^ 2) * hcα - hcθ
  rw [hdot_eq] at hnon
  have hθ_pos : 0 < θ := div_pos (by positivity) hn_pos
  have hθ_lt : θ < Real.pi / 2 := by
    simp only [θ]
    have hn4 : (4 : ℝ) < (n : ℝ) := by exact_mod_cast (show 4 < n by omega)
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]
    nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hcos_lt1 : Real.cos θ < 1 := by
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have hcθ := Real.sin_sq_add_cos_sq θ
    nlinarith
  nlinarith

private lemma regularPolygon_not_one_herdable {n : ℕ} (hn : 5 ≤ n) (g x₀ : Fin n) :
    ¬ IsKHerdable (regularPolygon n) g x₀ 1 := by
  intro h1
  have hv := regularPolygon_isConvex hn
  have hxg : x₀ ≠ g := (isKHerdable_one_iff.mp h1).1
  have hall := (one_herdable_iff hv g x₀ hxg).mp h1
  set v := regularPolygon n
  have hnorm : ∀ k : Fin n, dot2 (v k) (v k) = 1 := by
    intro k; unfold v regularPolygon dot2; simp only
    have := Real.cos_sq_add_sin_sq (2 * Real.pi * (k.val : ℝ) / (n : ℝ))
    linarith
  -- Unit-circle identity: dot2 (v k - v x₀) (v g - v k) = dot2 (v x₀ + v g) (v k - v g)
  have hcircle : ∀ k : Fin n,
      dot2 (v k - v x₀) (v g - v k) = dot2 (v x₀ + v g) (v k - v g) := by
    intro k
    have hk := hnorm k
    have hg := hnorm g
    unfold dot2 at hk hg ⊢
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    linarith
  -- Vector sum of the two neighbors of g: (v (nextIdx g) - v g) + (v (prevIdx g) - v g) = 2(cos θ - 1) v g
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set θ : ℝ := 2 * Real.pi / (n : ℝ)
  set α : ℝ := (g.val : ℝ) * θ
  have hvg : v g = (Real.cos α, Real.sin α) := by
    unfold v regularPolygon; congr 1 <;> [congr 1; congr 1] <;> simp only [α, θ] <;> ring
  have hvn : v (nextIdx g) = (Real.cos (α + θ), Real.sin (α + θ)) := by
    unfold v regularPolygon
    have hval : ((nextIdx g).val : ℝ) * θ = α + θ ∨ ((nextIdx g).val : ℝ) * θ = α + θ - 2 * Real.pi := by
      simp only [nextIdx_val]
      by_cases h1' : g.val + 1 < n
      · left; rw [Nat.mod_eq_of_lt h1']; push_cast; simp only [α]; ring
      · right
        have h2 : g.val + 1 = n := by omega
        rw [h2, Nat.mod_self]; simp only [Nat.cast_zero, zero_mul, α, θ]
        have hcast : (g.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h2
        field_simp [ne_of_gt hn_pos]; linear_combination -2 * Real.pi * hcast
    have heq_ang : 2 * Real.pi * ((nextIdx g).val : ℝ) / (n : ℝ) = ((nextIdx g).val : ℝ) * θ := by
      simp only [θ]; ring
    rw [heq_ang]
    rcases hval with h | h
    · rw [h]
    · rw [h, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hvp : v (prevIdx g) = (Real.cos (α - θ), Real.sin (α - θ)) := by
    unfold v regularPolygon
    have hval : ((prevIdx g).val : ℝ) * θ = α - θ ∨ ((prevIdx g).val : ℝ) * θ = α - θ + 2 * Real.pi := by
      simp only [prevIdx_val]
      have hg_lt := g.isLt
      by_cases h0 : g.val = 0
      · right
        rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hcast]; simp only [α, h0, Nat.cast_zero, zero_mul, zero_sub, θ]
        field_simp [ne_of_gt hn_pos]; ring
      · left
        have h1' : (g.val + n - 1) % n = g.val - 1 := by
          have : g.val + n - 1 = (g.val - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1']
        have hcast : ((g.val - 1 : ℕ) : ℝ) = (g.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hcast]; simp only [α]; ring
    have heq_ang : 2 * Real.pi * ((prevIdx g).val : ℝ) / (n : ℝ) = ((prevIdx g).val : ℝ) * θ := by
      simp only [θ]; ring
    rw [heq_ang]
    rcases hval with h | h
    · rw [h]
    · rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsum_vec : (v (nextIdx g) - v g) + (v (prevIdx g) - v g) = (2 * (Real.cos θ - 1)) • v g := by
    rw [hvg, hvn, hvp]
    ext
    · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      rw [Real.cos_add, Real.cos_sub]; ring
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      rw [Real.sin_add, Real.sin_sub]; ring
  -- Sum of the two neighbor dot products is ≤ 0!
  have hsum_le : dot2 (v (nextIdx g) - v x₀) (v g - v (nextIdx g)) +
      dot2 (v (prevIdx g) - v x₀) (v g - v (prevIdx g)) ≤ 0 := by
    rw [hcircle (nextIdx g), hcircle (prevIdx g), ← dot2_add_right, hsum_vec, dot2_smul_right,
      dot2_add_left, hnorm g]
    have hθ_pos : 0 < θ := div_pos (by positivity) hn_pos
    have hθ_lt : θ < Real.pi := by
      simp only [θ]
      have hn2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
      rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hcos_lt1 : Real.cos θ < 1 := by
      have := Real.sin_sq_add_cos_sq θ; nlinarith
    -- Cauchy-Schwarz: dot2 (v x₀) (v g) + 1 ≥ 0 since ‖v x₀ + v g‖² = 2 + 2 dot2 (v x₀) (v g) ≥ 0
    have hcs : 0 ≤ dot2 (v x₀) (v g) + 1 := by
      have hnn := dot2_self_nonneg (v x₀ + v g)
      rw [dot2_add_left, dot2_add_right, dot2_add_right, hnorm x₀, hnorm g, dot2_comm (v g)] at hnn
      linarith
    nlinarith
  -- Check towardGate for prevIdx g and nextIdx g
  have htg_prev : prevIdx g ≠ x₀ → towardGate g x₀ (prevIdx g) = g := by
    intro hne
    have hlt : ccwDist x₀ (prevIdx g) < ccwDist x₀ g := by
      have hdg := ccwDist_pos_of_ne hxg
      have h1 : ccwDist x₀ (prevIdx g) = ccwDist x₀ g - 1 := by
        have : g = shiftIdx x₀ ((ccwDist x₀ g - 1) + 1) := by
          rw [Nat.sub_add_cancel hdg, shiftIdx_ccwDist]
        conv_lhs => rw [this]
        rw [prevIdx_shiftIdx_succ, ccwDist_shiftIdx x₀ (by have := ccwDist_lt x₀ g; omega)]
      omega
    rw [towardGate_of_ccw hlt, nextIdx_prevIdx]
  have htg_next : nextIdx g ≠ x₀ → towardGate g x₀ (nextIdx g) = g := by
    intro hne
    have hle : ccwDist x₀ g ≤ ccwDist x₀ (nextIdx g) := by
      have hlt_n : ccwDist x₀ g + 1 < n := by
        by_contra hge
        have h1 : ccwDist x₀ g + 1 = n := by have := ccwDist_lt x₀ g; omega
        apply hne
        rw [← shiftIdx_ccwDist x₀ g, ← shiftIdx_succ, h1, shiftIdx_n]
      have h2 : ccwDist x₀ (nextIdx g) = ccwDist x₀ g + 1 := by
        calc ccwDist x₀ (nextIdx g)
            = ccwDist x₀ (shiftIdx x₀ (ccwDist x₀ g + 1)) := by
                rw [shiftIdx_succ, shiftIdx_ccwDist]
          _ = ccwDist x₀ g + 1 := ccwDist_shiftIdx x₀ hlt_n
      omega
    rw [towardGate_of_cw hle, prevIdx_nextIdx]
  have hng_ne : nextIdx g ≠ g := nextIdx_ne_self (by omega) g
  have hpg_ne : prevIdx g ≠ g := prevIdx_ne_self (by omega) g
  by_cases h1' : nextIdx g = x₀
  · have h2' : prevIdx g ≠ x₀ := by rw [← h1']; exact (nextIdx_ne_prevIdx (by omega) g).symm
    have hpos := hall (prevIdx g) h2' hpg_ne
    rw [htg_prev h2'] at hpos
    rw [h1', sub_self] at hsum_le
    have hzero : dot2 (0 : ℝ × ℝ) (v g - v x₀) = 0 := by unfold dot2; simp
    rw [hzero, zero_add] at hsum_le
    linarith
  · by_cases h2' : prevIdx g = x₀
    · have hpos := hall (nextIdx g) h1' hng_ne
      rw [htg_next h1'] at hpos
      rw [h2', sub_self] at hsum_le
      have hzero : dot2 (0 : ℝ × ℝ) (v g - v x₀) = 0 := by unfold dot2; simp
      rw [hzero, add_zero] at hsum_le
      linarith
    · have hpos1 := hall (nextIdx g) h1' hng_ne
      rw [htg_next h1'] at hpos1
      have hpos2 := hall (prevIdx g) h2' hpg_ne
      rw [htg_prev h2'] at hpos2
      linarith

end OMA.P_mo_282234

theorem OMA.solution : type_of% @OMA.S_mo_282234.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n v hv
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h
      by_contra hgt
      exact OMA.P_mo_282234.not_herdable_of_three_nonObtuse hv (by omega) h
    · intro hle
      obtain ⟨g, x₀, k, -, hk⟩ := OMA.P_mo_282234.herdable_of_le_two_nonObtuse hv hle
      exact ⟨g, x₀, k, hk⟩
    · exact OMA.P_mo_282234.herdable_of_le_two_nonObtuse hv
  · intro n v hv g x₀ hxg
    exact OMA.P_mo_282234.one_herdable_iff hv g x₀ hxg
  · intro n hn
    exact ⟨OMA.P_mo_282234.regularPolygon_isConvex hn,
      OMA.P_mo_282234.regularPolygon_nonObtuseCount_zero hn,
      OMA.P_mo_282234.regularPolygon_not_one_herdable hn⟩
