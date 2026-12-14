import FormalConjectures.ErdosProblems.«376»

/-! Shorter proof of `Erdos376.erdos_376.variants.prime`. When both primes are 3,
use the existing construction for the pair (3, 5) and keep the base-3 conclusion. -/

open Nat Finset

def G (p n : ℕ) : Prop := ∀ k : ℕ, 2 * (n % p ^ k) < p ^ k

lemma Gs {p c : ℕ} (h : 2 * c < p) : G p c := fun k => by
  rcases k with _ | k
  · simp [mod_one]
  · have : p ≤ p ^ (k + 1) := le_self_pow k.succ_ne_zero p
    rw [mod_eq_of_lt (by omega)]; omega

lemma Ga {p a d : ℕ} (hd : 2 * d < p) (h : G p a) : G p (p * a + d) := fun k => by
  rcases k with _ | k
  · simp [mod_one]
  · have h1 : (p * a + d) % p ^ (k + 1) = d + p * (a % p ^ k) := by
      rw [pow_succ', mod_mul, mul_add_mod, mod_eq_of_lt (by omega),
        mul_add_div (by omega), div_eq_of_lt (by omega), add_zero]
    have := mul_le_mul_left p (h k)
    rw [h1, pow_succ']; nlinarith

lemma st {p h X Y u V : ℕ} (hp : p = 2 * h + 1) (hX : 0 < X) (h1 : 2 * u ≤ 2 * V + Y)
    (h2 : 2 * V ≤ 2 * u + p * X) (hx : X ≤ Y) :
    ∃ d, 2 * d < p ∧ 2 * (u + d * X) ≤ 2 * V + Y ∧ 2 * V ≤ 2 * (u + d * X) + X := by
  subst hp
  by_cases hc : h ≤ (2 * V + Y - 2 * u) / (2 * X)
  · have := (le_div_iff_mul_le (by omega)).1 hc
    rw [mul_left_comm] at this
    exact ⟨h, by omega, by omega, by nlinarith⟩
  · set q := (2 * V + Y - 2 * u) / (2 * X)
    have h3 : q * (2 * X) ≤ 2 * V + Y - 2 * u := div_mul_le_self _ _
    have h4 : 2 * V + Y - 2 * u < q * (2 * X) + 2 * X := lt_div_mul_add (by omega)
    rw [mul_left_comm] at h3 h4
    exact ⟨q, by omega, by omega, by omega⟩

lemma ds {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    ∀ m i j a b : ℕ, i + j = m → G p a → G q b →
      2 * (a * p ^ i) ≤ 2 * (b * q ^ j) + q ^ j →
      2 * (b * q ^ j) ≤ 2 * (a * p ^ i) + p ^ i →
      q ^ j ≤ q * p ^ i → p ^ i ≤ p * q ^ j →
      ∃ n, G p n ∧ G q n ∧ a * p ^ i ≤ n ∧ b * q ^ j ≤ n := by
  obtain ⟨hh, hph⟩ := hp; obtain ⟨kk, hqk⟩ := hq
  have ppos : 0 < p := by omega
  have qpos : 0 < q := by omega
  intro m; induction m with
  | zero =>
    intro i j a b hij ha hb h1 h2 _ _
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp only [pow_zero, mul_one] at h1 h2 ⊢
    exact ⟨a, ha, (by omega : a = b) ▸ hb, le_rfl, by omega⟩
  | succ m ih =>
    intro i j a b hij ha hb h1 h2 h3 h4
    by_cases hc : ∃ i', i = i' + 1 ∧ q ^ j ≤ q * p ^ i'
    · obtain ⟨i', rfl, hc⟩ := hc
      have e1 : p ^ (i' + 1) = p * p ^ i' := pow_succ' p i'
      have hx : p ^ i' ≤ q ^ j := le_of_mul_le_mul_left (e1 ▸ h4) ppos
      obtain ⟨d, hd, s1, s2⟩ := st hph (Nat.pow_pos ppos) h1 (e1 ▸ h2) hx
      have e2 : (p * a + d) * p ^ i' = a * p ^ (i' + 1) + d * p ^ i' := by rw [e1]; ring
      obtain ⟨n, hn1, hn2, hn3, hn4⟩ := ih i' j (p * a + d) b (by omega) (Ga hd ha) hb
        (e2 ▸ s1) (e2 ▸ s2) hc (hx.trans (Nat.le_mul_of_pos_left _ ppos))
      exact ⟨n, hn1, hn2, by omega, hn4⟩
    · have hj : ∃ j', j = j' + 1 ∧ p ^ i ≤ p * q ^ j' := by
        cases j with
        | zero => exact absurd ⟨m, by omega, by rw [pow_zero]; exact mul_pos qpos (Nat.pow_pos ppos)⟩ hc
        | succ j' =>
          refine ⟨j', rfl, ?_⟩
          cases i with
          | zero => rw [pow_zero]; exact mul_pos ppos (Nat.pow_pos qpos)
          | succ i' =>
            have hlt : q * p ^ i' < q ^ (j' + 1) := by by_contra hcon; exact hc ⟨i', rfl, by omega⟩
            rw [pow_succ' q j'] at hlt
            rw [pow_succ' p i']
            exact mul_le_mul_left p (Nat.lt_of_mul_lt_mul_left hlt).le
      obtain ⟨j', rfl, hc'⟩ := hj
      have e1 : q ^ (j' + 1) = q * q ^ j' := pow_succ' q j'
      have hx : q ^ j' ≤ p ^ i := le_of_mul_le_mul_left (e1 ▸ h3) qpos
      obtain ⟨d, hd, s1, s2⟩ := st hqk (Nat.pow_pos qpos) h2 (e1 ▸ h1) hx
      have e2 : (q * b + d) * q ^ j' = b * q ^ (j' + 1) + d * q ^ j' := by rw [e1]; ring
      obtain ⟨n, hn1, hn2, hn3, hn4⟩ := ih i j' a (q * b + d) (by omega) ha (Ga hd hb)
        (e2 ▸ s2) (e2 ▸ s1) (hx.trans (Nat.le_mul_of_pos_left _ qpos)) hc'
      exact ⟨n, hn1, hn2, hn3, by omega⟩

lemma co {p q : ℕ} (hp : Odd p) (hq : Odd q) (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (N : ℕ) :
    ∃ n, N ≤ n ∧ G p n ∧ G q n := by
  have hyN : N < q ^ N := Nat.lt_pow_self (by omega)
  have hex : ∃ i, q ^ N ≤ p ^ i := ⟨q ^ N, (Nat.lt_pow_self (by omega)).le⟩
  have hi := Nat.find_spec hex
  have hmin := @Nat.find_min _ _ hex
  generalize Nat.find hex = i at hi hmin
  have h4 : p ^ i ≤ p * q ^ N := by
    cases i with
    | zero => rw [pow_zero]; exact mul_pos (by omega) (Nat.pow_pos (by omega))
    | succ i' => have := hmin (m := i') (lt_succ_self i'); rw [pow_succ' p i']; exact mul_le_mul_left p (by omega)
  have h3 : q ^ N ≤ q * p ^ i := hi.trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨a, b, ha, hb, hb1, e1, e2⟩ : ∃ a b : ℕ, 2 * a < p ∧ 2 * b < q ∧ 0 < b ∧
      2 * (a * p ^ i) ≤ 2 * (b * q ^ N) + q ^ N ∧ 2 * (b * q ^ N) ≤ 2 * (a * p ^ i) + p ^ i := by
    by_cases hA : 2 * q ^ N ≤ p ^ i
    · refine ⟨0, 1, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · by_cases hB : 2 * p ^ i ≤ 3 * q ^ N
      · refine ⟨1, 1, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · refine ⟨1, 2, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨n, hn1, hn2, -, hn4⟩ := ds hp hq (i + N) i N a b rfl (Gs ha) (Gs hb) e1 e2 h3 h4
  exact ⟨n, hyN.le.trans ((Nat.le_mul_of_pos_left _ hb1).trans hn4), hn1, hn2⟩

theorem OMA.solution : type_of% @Erdos376.erdos_376.variants.prime := by
  intro p q h₁ h₂ h₃ h₄
  have three {r : ℕ} (hr : r.Prime) (ho : Odd r) : 3 ≤ r := by
    obtain ⟨k, hk⟩ := ho
    have := hr.two_le
    omega
  have hndvd {r n : ℕ} (hr : r.Prime) (h : G r n) : n.centralBinom.Coprime r := by
    have key := Nat.Prime.emultiplicity_choose' (p := r) (n := n) (k := n)
      (b := log r (n + n) + 1) hr (lt_succ_self _)
    have he : filter (fun i => r ^ i ≤ n % r ^ i + n % r ^ i)
        (Ico 1 (log r (n + n) + 1)) = ∅ :=
      filter_eq_empty_iff.2 fun i _ hi => by have := h i; omega
    refine ((Nat.Prime.coprime_iff_not_dvd hr).2 ?_).symm
    rw [centralBinom_eq_two_mul_choose, two_mul, ← emultiplicity_eq_zero]
    simpa [he] using key
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
  obtain ⟨n, hn, h1, h2⟩ : ∃ n, B + 1 ≤ n ∧ G p n ∧ G q n := by
    by_cases hq5 : 5 ≤ q
    · exact co h₂ h₄ (three h₁ h₂) hq5 (B + 1)
    · by_cases hp5 : 5 ≤ p
      · obtain ⟨n, hn, h1, h2⟩ := co h₄ h₂ (three h₃ h₄) hp5 (B + 1); exact ⟨n, hn, h2, h1⟩
      · have : p = q := by
          have := h₁.two_le
          have := h₃.two_le
          obtain ⟨a, ha⟩ := h₂
          obtain ⟨b, hb⟩ := h₄
          omega
        obtain ⟨n, hn, h, -⟩ := co h₂ (q := 5) (by decide) (three h₁ h₂) (by decide) (B + 1)
        exact ⟨n, hn, h, this ▸ h⟩
  have := hB ((hndvd h₁ h1).mul_right (hndvd h₃ h2))
  omega
