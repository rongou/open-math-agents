import OMAStatements.S_mo_255215

open Finset BigOperators

namespace OMA.S_mo_255215

lemma qbinomAt_eq (n k : ℕ) (q : ℝ) :
    qbinomAt n k q = ∑ S ∈ powersetCard k (range n), q ^ (S.sum id - k * (k - 1) / 2) := by
  unfold qbinomAt qbinom
  rw [Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [Polynomial.eval₂_monomial]

lemma sum_lb : ∀ (n k : ℕ) (S : Finset ℕ), S ∈ powersetCard k (range n) →
    k * (k - 1) ≤ 2 * S.sum id := by
  intro n
  induction n with
  | zero =>
    intro k S hS
    rw [mem_powersetCard] at hS
    have : S = ∅ := by simpa using hS.1
    subst this
    have : k = 0 := by simpa using hS.2.symm
    subst this; simp
  | succ n ih =>
    intro k S hS
    rw [mem_powersetCard] at hS
    by_cases hn : n ∈ S
    · have hsub : S.erase n ⊆ range n := by
        intro x hx
        have hx1 := mem_of_mem_erase hx
        have hx2 := ne_of_mem_erase hx
        have := hS.1 hx1
        rw [mem_range] at this ⊢; omega
      have hcard : (S.erase n).card = k - 1 := by
        rw [card_erase_of_mem hn, hS.2]
      have h1 := ih (k - 1) (S.erase n) (mem_powersetCard.2 ⟨hsub, hcard⟩)
      have h2 : k - 1 ≤ n := by
        have := card_le_card hsub
        simp at this; omega
      have h3 : S.sum id = n + (S.erase n).sum id := by
        rw [← add_sum_erase S id hn]; rfl
      rw [h3]
      rcases k with _ | k
      · simp
      · rcases k with _ | k
        · simp
        · simp only [Nat.add_sub_cancel] at h1 h2 ⊢
          have : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          rw [this]
          omega
    · have hsub : S ⊆ range n := by
        intro x hx
        have := hS.1 hx
        rw [mem_range] at this ⊢
        rcases Nat.lt_or_ge x n with h | h
        · exact h
        · have : x = n := by omega
          subst this; exact absurd hx hn
      exact ih k S (mem_powersetCard.2 ⟨hsub, hS.2⟩)

lemma pascalB (n r : ℕ) (q : ℝ) :
    qbinomAt (n + 1) (r + 1) q = qbinomAt n (r + 1) q + q ^ (n - r) * qbinomAt n r q := by
  rw [qbinomAt_eq, qbinomAt_eq, qbinomAt_eq, range_add_one,
    powersetCard_succ_insert (by simp), sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun T hT => ?_
    have hlb := sum_lb n r T hT
    rw [mem_powersetCard] at hT
    have hnT : n ∉ T := fun h => by simpa using hT.1 h
    have hrn : r ≤ n := by
      have := card_le_card hT.1
      simp [hT.2] at this; omega
    rw [sum_insert hnT, ← pow_add]
    congr 1
    simp only [id]
    have : (r + 1) * (r + 1 - 1) = r * (r - 1) + 2 * r := by
      rcases r with _ | r
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    have h2 : (r + 1) * (r + 1 - 1) / 2 = r * (r - 1) / 2 + r := by
      rw [this]; omega
    rw [h2]
    have h3 : r * (r - 1) / 2 ≤ T.sum id := by omega
    simp only [id] at h3
    omega
  · intro x hx y hy hxy
    rw [mem_coe, mem_powersetCard] at hx hy
    have hnx : n ∉ x := fun h => by simpa using hx.1 h
    have hny : n ∉ y := fun h => by simpa using hy.1 h
    rw [← erase_insert hnx, ← erase_insert hny]
    exact congrArg (fun s => s.erase n) hxy
  · rw [disjoint_left]
    intro S hS hS'
    rw [mem_image] at hS'
    obtain ⟨T, _, rfl⟩ := hS'
    rw [mem_powersetCard] at hS
    have := hS.1 (mem_insert_self n T)
    simp at this


lemma qb_zero_right (n : ℕ) (q : ℝ) : qbinomAt n 0 q = 1 := by
  rw [qbinomAt_eq]; simp

lemma qb_eq_zero (n r : ℕ) (q : ℝ) (h : n < r) : qbinomAt n r q = 0 := by
  rw [qbinomAt_eq, powersetCard_eq_empty.2 (by simpa using h)]; simp

lemma qb_self (n : ℕ) (q : ℝ) : qbinomAt n n q = 1 := by
  induction n with
  | zero => exact qb_zero_right 0 q
  | succ n ih => rw [pascalB, qb_eq_zero _ _ _ (by omega), ih]; simp

lemma pascalA : ∀ (n r : ℕ) (q : ℝ),
    qbinomAt (n + 1) (r + 1) q = qbinomAt n r q + q ^ (r + 1) * qbinomAt n (r + 1) q := by
  intro n
  induction n with
  | zero =>
    intro r q
    rcases r with _ | r
    · rw [pascalB, qb_zero_right, qb_eq_zero 0 1 q (by omega)]; simp
    · rw [pascalB, qb_eq_zero 0 (r+1+1) q (by omega), qb_eq_zero 0 (r+1) q (by omega)]; simp
  | succ n ih =>
    intro r q
    rcases r with _ | s
    · have hB1 := pascalB (n+1) 0 q
      have hA := ih 0 q
      have hB0 := pascalB n 0 q
      simp only [qb_zero_right, Nat.sub_zero, zero_add, pow_one, mul_one] at hB1 hA hB0 ⊢
      linear_combination hB1 + hA - q * hB0
    · have E1 := pascalB (n+1) (s+1) q
      have E2 := ih s q
      have E3 := ih (s+1) q
      have E4 := pascalB n s q
      have E5 := pascalB n (s+1) q
      rcases Nat.lt_or_ge s n with h | h
      · obtain ⟨d, hd⟩ : ∃ d, n = s + 1 + d := ⟨n - (s+1), by omega⟩
        have e1 : n + 1 - (s + 1) = d + 1 := by omega
        have e2 : n - s = d + 1 := by omega
        have e3 : n - (s + 1) = d := by omega
        rw [e1] at E1; rw [e2] at E4; rw [e3] at E5
        linear_combination E1 + q ^ d * q * E2 + E3 - E4 - q ^ (s+1) * q * E5
      · have z1 := qb_eq_zero n (s+1) q (by omega)
        have z2 := qb_eq_zero n (s+1+1) q (by omega)
        have e1 : n + 1 - (s + 1) = 0 := by omega
        rw [e1] at E1
        rw [z1, z2] at E3
        rw [E1, E3]; ring

/-- q-integer -/
noncomputable def qi (q : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, q ^ i

/-- q-factorial -/
noncomputable def qf (q : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, qi q (i + 1)

lemma qi_succ (q : ℝ) (n : ℕ) : qi q (n + 1) = qi q n + q ^ n := by
  unfold qi; rw [sum_range_succ]

lemma qi_add (q : ℝ) (a b : ℕ) : qi q (a + b) = qi q a + q ^ a * qi q b := by
  induction b with
  | zero => simp [qi]
  | succ b ih => rw [← add_assoc, qi_succ, ih, qi_succ, pow_add]; ring

lemma qf_succ (q : ℝ) (n : ℕ) : qf q (n + 1) = qf q n * qi q (n + 1) := by
  unfold qf; rw [prod_range_succ]

lemma qi_pos {q : ℝ} (hq : 0 < q) (n : ℕ) (hn : 0 < n) : 0 < qi q n := by
  unfold qi
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ']
  have : 0 ≤ ∑ i ∈ range m, q ^ (i + 1) := sum_nonneg fun i _ => by positivity
  simp; linarith

lemma qf_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < qf q n := by
  unfold qf
  exact prod_pos fun i _ => qi_pos hq _ (by omega)

lemma qb_fact : ∀ (n r : ℕ) (q : ℝ), r ≤ n →
    qbinomAt n r q * (qf q r * qf q (n - r)) = qf q n := by
  intro n
  induction n with
  | zero => intro r q h; obtain rfl : r = 0 := by omega
            simp [qb_zero_right, qf]
  | succ n ih =>
    intro r q h
    rcases r with _ | r
    · simp [qb_zero_right, qf]
    · rw [pascalA]
      rcases Nat.lt_or_ge r n with h2 | h2
      · have i1 := ih r q (by omega)
        have i2 := ih (r+1) q (by omega)
        have e1 : n + 1 - (r + 1) = (n - (r + 1)) + 1 := by omega
        have e2 : n - r = (n - (r + 1)) + 1 := by omega
        rw [e2] at i1
        rw [e1, qf_succ, qf_succ, qf_succ]
        have e3 : qi q (n + 1) = qi q (r + 1) + q ^ (r + 1) * qi q (n - (r + 1) + 1) := by
          rw [← qi_add]; congr 1; omega
        rw [e3, qf_succ] at *
        linear_combination (qi q (r + 1)) * i1 + q ^ (r + 1) * qi q (n - (r + 1) + 1) * i2
      · obtain rfl : r = n := by omega
        rw [qb_eq_zero r (r+1) q (by omega), qb_self, Nat.sub_self, qf_succ]
        simp [qf]

noncomputable def Dt (n k : ℕ) (t q : ℝ) (j : ℕ) : ℝ :=
  q ^ (j ^ 2 + k * j) * qbinomAt n j q * qbinomAt n (k + j) q * t ^ j

lemma D_long (n k : ℕ) (t q : ℝ) (N : ℕ) (hN : n + 1 ≤ N) :
    D n k t q = ∑ j ∈ range N, Dt n k t q j := by
  unfold D
  apply sum_subset
  · intro j hj; simp only [mem_range] at hj ⊢; omega
  · intro j _ hj
    simp only [mem_range, not_lt] at hj
    rw [qb_eq_zero n (k + j) q (by omega)]; ring

lemma D_rec (n k : ℕ) (t q : ℝ) :
    D (n+1) (k+1) t q = D n k (q^2*t) q + q^(k+1)*(1+q*t)*D n (k+1) (q^2*t) q
      + q^(2*k+4)*t*D n (k+2) (q^2*t) q := by
  have L := D_long (n+1) (k+1) t q (n+3) (by omega)
  have A1 := D_long n k (q^2*t) q (n+3) (by omega)
  have A2 := D_long n (k+1) (q^2*t) q (n+3) (by omega)
  have A3 := D_long n (k+1) (q^2*t) q (n+2) (by omega)
  have A4 := D_long n (k+2) (q^2*t) q (n+2) (by omega)
  rw [sum_range_succ'] at L A1 A2
  have key : ∀ j, Dt (n+1) (k+1) t q (j+1) = Dt n k (q^2*t) q (j+1)
      + q^(k+1) * Dt n (k+1) (q^2*t) q (j+1) + q^(k+1)*q*t * Dt n (k+1) (q^2*t) q j
      + q^(2*k+4)*t*Dt n (k+2) (q^2*t) q j := by
    intro j
    unfold Dt
    have e1 : k + 1 + (j + 1) = (k + j + 1) + 1 := by ring
    have e2 : k + (j + 1) = k + j + 1 := by ring
    have e3 : k + 1 + j = k + j + 1 := by ring
    have e4 : k + 2 + j = k + j + 1 + 1 := by ring
    rw [e1, e2, e3, e4, pascalA n j, pascalA n (k + j + 1)]
    ring
  have key0 : Dt (n+1) (k+1) t q 0 = Dt n k (q^2*t) q 0 + q^(k+1) * Dt n (k+1) (q^2*t) q 0 := by
    unfold Dt
    simp only [add_zero, qb_zero_right]
    rw [pascalA n k]; ring
  have hs : ∑ j ∈ range (n+2), Dt (n+1) (k+1) t q (j+1) = ∑ j ∈ range (n+2),
      (Dt n k (q^2*t) q (j+1) + q^(k+1) * Dt n (k+1) (q^2*t) q (j+1)
       + q^(k+1)*q*t * Dt n (k+1) (q^2*t) q j + q^(2*k+4)*t*Dt n (k+2) (q^2*t) q j) :=
    sum_congr rfl fun j _ => key j
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hs
  rw [L, A1, A2, hs, key0]
  rw [show q^(k+1)*(1+q*t)*(∑ j ∈ range (n+2), Dt n (k+1) (q^2*t) q (j+1)
      + Dt n (k+1) (q^2*t) q 0) = q^(k+1)*(∑ j ∈ range (n+2), Dt n (k+1) (q^2*t) q (j+1)
      + Dt n (k+1) (q^2*t) q 0) + q^(k+1)*q*t*D n (k+1) (q^2*t) q by
    rw [A2]; ring]
  rw [A3, A4]; ring

lemma D_rec0 (n : ℕ) (t q : ℝ) :
    D (n+1) 0 t q = (1+q*t)*D n 0 (q^2*t) q + 2*q^2*t*D n 1 (q^2*t) q := by
  have L := D_long (n+1) 0 t q (n+3) (by omega)
  have A1 := D_long n 0 (q^2*t) q (n+3) (by omega)
  have A3 := D_long n 0 (q^2*t) q (n+2) (by omega)
  have A4 := D_long n 1 (q^2*t) q (n+2) (by omega)
  rw [sum_range_succ'] at L A1
  have key : ∀ j, Dt (n+1) 0 t q (j+1) = Dt n 0 (q^2*t) q (j+1)
      + q*t * Dt n 0 (q^2*t) q j + 2*q^2*t*Dt n 1 (q^2*t) q j := by
    intro j
    unfold Dt
    have e2 : 1 + j = j + 1 := by ring
    simp only [zero_add, e2]
    rw [pascalA n j]
    ring
  have key0 : Dt (n+1) 0 t q 0 = Dt n 0 (q^2*t) q 0 := by
    unfold Dt; simp [qb_zero_right]
  have hs : ∑ j ∈ range (n+2), Dt (n+1) 0 t q (j+1) = ∑ j ∈ range (n+2),
      (Dt n 0 (q^2*t) q (j+1) + q*t * Dt n 0 (q^2*t) q j + 2*q^2*t*Dt n 1 (q^2*t) q j) :=
    sum_congr rfl fun j _ => key j
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  rw [L, hs, key0]
  rw [show (1+q*t)*D n 0 (q^2*t) q = D n 0 (q^2*t) q + q*t*D n 0 (q^2*t) q by ring]
  nth_rewrite 1 [A1]
  rw [A3, A4]; ring


lemma qb_div {q : ℝ} (hq : 0 < q) (a b : ℕ) (h : b ≤ a) :
    qbinomAt a b q = qf q a / (qf q b * qf q (a - b)) := by
  rw [eq_div_iff (by have := qf_pos hq b; have := qf_pos hq (a-b); positivity)]
  exact qb_fact a b q h

lemma qb_pos {q : ℝ} (hq : 0 < q) (a b : ℕ) (h : b ≤ a) : 0 < qbinomAt a b q := by
  rw [qb_div hq a b h]
  have := qf_pos hq a; have := qf_pos hq b; have := qf_pos hq (a-b); positivity

noncomputable def TT (q : ℝ) (i j l : ℕ) : ℝ :=
  (-1:ℝ)^(j+l) * q^((j+l)*(j+l-1)/2 + (i+1)*j) *
    ((if j = 0 then 0 else qbinomAt (i+j-1) (j-1) q * qbinomAt (i+l-1) l q)
      + q^j * qbinomAt (i+l) l q * qbinomAt (i+j-1) j q)

lemma core_eq {q : ℝ} (hq : 0 < q) (j l e : ℕ) :
    qbinomAt (j+l+1+e) (j+l) q * qbinomAt (j+l) j q * qbinomAt (e+j) j q
      = qbinomAt (j+l+e) j q *
        ((if j = 0 then 0 else qbinomAt (e+j) (j-1) q * qbinomAt (l+e) l q)
          + q^j * qbinomAt (l+1+e) l q * qbinomAt (e+j) j q) := by
  have F := fun n => qf_pos hq n
  rw [qb_div hq _ _ (by omega), qb_div hq (j+l) j (by omega), qb_div hq (e+j) j (by omega),
    qb_div hq (j+l+e) j (by omega), qb_div hq (l+1+e) l (by omega)]
  have e1 : j + l + 1 + e - (j + l) = e + 1 := by omega
  have e2 : j + l - j = l := by omega
  have e3 : e + j - j = e := by omega
  have e4 : j + l + e - j = l + e := by omega
  have e5 : l + 1 + e - l = e + 1 := by omega
  rw [e1, e2, e3, e4, e5]
  have r1 : qf q (j+l+1+e) = qf q (j+l+e) * qi q (j+l+e+1) := by
    rw [show j+l+1+e = (j+l+e)+1 by ring, qf_succ]
  have r2 : qf q (l+1+e) = qf q (l+e) * qi q (l+e+1) := by
    rw [show l+1+e = (l+e)+1 by ring, qf_succ]
  have r3 : qf q (e+1) = qf q e * qi q (e+1) := qf_succ q e
  have r4 : qi q (j+l+e+1) = qi q j + q^j * qi q (l+e+1) := by
    rw [← qi_add]; congr 1; ring
  have hi1 : 0 < qi q (e+1) := qi_pos hq _ (by omega)
  have hi2 : 0 < qi q (l+e+1) := qi_pos hq _ (by omega)
  rcases j with _ | J
  · have qf0 : qf q 0 = 1 := by simp [qf]
    have qi0 : qi q 0 = 0 := by simp [qi]
    simp only [if_true, add_zero, zero_add, pow_zero] at r1 r4 ⊢
    simp only [r1, r3, qf0]
    have := F e; have := F l; have := F (l+e)
    field_simp
  · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [qb_div hq _ _ (by omega), qb_div hq (l+e) l (by omega)]
    have e6 : e + (J+1) - J = e + 1 := by omega
    have e7 : l + e - l = e := by omega
    rw [e6, e7, r1, r2, r3, r4]
    have r5 : qf q (J+1) = qf q J * qi q (J+1) := qf_succ q J
    have r6 : qf q (e + (J+1)) = qf q (e+J) * qi q (e+J+1) := by
      rw [show e+(J+1) = (e+J)+1 by ring, qf_succ]
    rw [r5]
    have := F J; have := F e; have := F l; have := F (l+e); have := F (e+J)
    have := F (J+1+l+e); have := F (J+1+l); have := F (e+(J+1))
    have hJ : 0 < qi q (J+1) := qi_pos hq _ (by omega)
    field_simp


lemma Rterm_lt {q : ℝ} (hq : 0 < q) (t : ℝ) (n k : ℕ) (hk : k < n) :
    (-1:ℝ)^k * q^(k*(k-1)/2) * qbinomAt n k q * c n k t q
      = ∑ j ∈ range (k+1), TT q (n-k) j (k-j) * t^j := by
  unfold c
  rw [dif_pos hk, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  obtain ⟨l, rfl⟩ : ∃ l, k = j + l := ⟨k - j, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, n = j + l + 1 + e := ⟨n - (j+l) - 1, by omega⟩
  have h0 := core_eq hq j l e
  have hp := qb_pos hq (j+l+e) j (by omega)
  have a1 : j + l + 1 + e + j - (j + l) - 1 = e + j := by omega
  have a2 : j + l + 1 + e - 1 = j + l + e := by omega
  have a3 : j + l + 1 + e + 1 - (j + l) = e + 2 := by omega
  have a4 : j + l + 1 + e - (j + l) = e + 1 := by omega
  have a5 : j + l - j = l := by omega
  have a6 : e + 1 + j - 1 = e + j := by omega
  have a7 : e + 1 + l - 1 = l + e := by omega
  have a8 : e + 1 + l = l + 1 + e := by omega
  rw [a1, a2, a3, a4, a5]
  unfold TT
  rw [a6, a7, a8]
  have : (e + 1 + 1) = e + 2 := rfl
  rw [this]
  rw [pow_add]
  field_simp
  linear_combination (q ^ ((j + l) * (j + l - 1) / 2) * q ^ ((e + 2) * j) * t ^ j) * h0

lemma Rterm_eq {q : ℝ} (t : ℝ) (n : ℕ) :
    (-1:ℝ)^n * q^(n*(n-1)/2) * qbinomAt n n q * c n n t q
      = ∑ j ∈ range (n+1), TT q (n-n) j (n-j) * t^j := by
  rw [Nat.sub_self, qb_self]
  rcases n with _ | m
  · simp [c, TT, qb_zero_right]
  · unfold c
    rw [dif_neg (by omega), dif_neg (by omega)]
    rw [sum_range_succ, sum_range_succ']
    rw [sum_eq_zero]
    · unfold TT
      simp only [Nat.sub_self, add_zero, zero_add, Nat.succ_ne_zero, if_false, if_true,
        Nat.add_sub_cancel, qb_self]
      rw [qb_eq_zero m (m+1) q (by omega)]
      simp only [Nat.sub_zero, Nat.add_sub_cancel, mul_zero, add_zero, pow_zero]
      ring
    · intro j hj
      rw [mem_range] at hj
      unfold TT
      rw [if_neg (by omega)]
      have b1 : 0 + (j+1) - 1 = j := by omega
      have b2 : 0 + (m + 1 - (j + 1)) - 1 = m - j - 1 := by omega
      have b3 : 0 + (m + 1 - (j + 1)) = m - j := by omega
      rw [b1, b2, b3, qb_eq_zero (m-j-1) (m+1-(j+1)) q (by omega),
        qb_eq_zero j (j+1) q (by omega)]
      ring


noncomputable def Bx (a b c n : ℕ) (G : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range a, ∑ j ∈ range b, ∑ l ∈ range c, if i + j + l = n then G i j l else 0

lemma sum_trunc (f : ℕ → ℝ) (a n : ℕ) (h : n < a) (hf : ∀ i, n < i → f i = 0) :
    ∑ i ∈ range a, f i = ∑ i ∈ range (n+1), f i := by
  symm
  apply sum_subset
  · intro i hi; simp only [mem_range] at hi ⊢; omega
  · intro i _ hi; simp only [mem_range, not_lt] at hi; exact hf i (by omega)

lemma Bx_ext (a b c n : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (ha : n < a) (hb : n < b) (hc : n < c) :
    Bx a b c n G = Bx (n+1) (n+1) (n+1) n G := by
  unfold Bx
  rw [sum_trunc _ a n ha]
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_trunc _ b n hb]
    · refine sum_congr rfl fun j _ => ?_
      rw [sum_trunc _ c n hc]
      intro l hl; rw [if_neg (by omega)]
    · intro j hj; exact sum_eq_zero fun l _ => if_neg (by omega)
  · intro i hi; exact sum_eq_zero fun j _ => sum_eq_zero fun l _ => if_neg (by omega)

lemma Bx_ext2 (a b c a' b' c' n : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (ha : n < a) (hb : n < b)
    (hc : n < c) (ha' : n < a') (hb' : n < b') (hc' : n < c') :
    Bx a b c n G = Bx a' b' c' n G := by
  rw [Bx_ext a b c n G ha hb hc, Bx_ext a' b' c' n G ha' hb' hc']

lemma Bx_shI (a b c n : ℕ) (G : ℕ → ℕ → ℕ → ℝ) :
    Bx (a+1) b c (n+1) (fun i j l => if i = 0 then 0 else G (i-1) j l) = Bx a b c n G := by
  unfold Bx
  rw [sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, ite_self, sum_const_zero,
    add_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  have : i + 1 + j + l = n + 1 ↔ i + j + l = n := by omega
  simp only [this]

lemma Bx_shJ (a b c n : ℕ) (G : ℕ → ℕ → ℕ → ℝ) :
    Bx a (b+1) c (n+1) (fun i j l => if j = 0 then 0 else G i (j-1) l) = Bx a b c n G := by
  unfold Bx
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, ite_self, sum_const_zero,
    add_zero]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  have : i + (j + 1) + l = n + 1 ↔ i + j + l = n := by omega
  simp only [this]

lemma Bx_shL (a b c n : ℕ) (G : ℕ → ℕ → ℕ → ℝ) :
    Bx a b (c+1) (n+1) (fun i j l => if l = 0 then 0 else G i j (l-1)) = Bx a b c n G := by
  unfold Bx
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, ite_self, add_zero]
  refine sum_congr rfl fun l _ => ?_
  have : i + j + (l + 1) = n + 1 ↔ i + j + l = n := by omega
  simp only [this]

lemma Bx_mul (a b c n : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (r : ℝ) :
    r * Bx a b c n G = Bx a b c n (fun i j l => r * G i j l) := by
  unfold Bx
  simp only [mul_sum, mul_ite, mul_zero]

lemma Bx_add (a b c n : ℕ) (G H : ℕ → ℕ → ℕ → ℝ) :
    Bx a b c n G + Bx a b c n H = Bx a b c n (fun i j l => G i j l + H i j l) := by
  unfold Bx
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

lemma Bx_congr (a b c n : ℕ) (G H : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ i j l, i + j + l = n → G i j l = H i j l) :
    Bx a b c n G = Bx a b c n H := by
  unfold Bx
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  split_ifs with h1
  · exact h i j l h1
  · rfl

lemma Bx_tri (n : ℕ) (G : ℕ → ℕ → ℕ → ℝ) :
    ∑ k ∈ range (n+1), ∑ j ∈ range (k+1), G (n-k) j (k-j) = Bx (n+1) (n+1) (n+1) n G := by
  unfold Bx
  have h1 : ∀ i j, ∑ l ∈ range (n+1), (if i + j + l = n then G i j l else 0)
      = if i + j ≤ n then G i j (n - i - j) else 0 := by
    intro i j
    split_ifs with h
    · rw [sum_eq_single (n - i - j)]
      · rw [if_pos (by omega)]
      · intro l _ hl; rw [if_neg (by omega)]
      · intro hl; simp at hl; omega
    · exact sum_eq_zero fun l _ => if_neg (by omega)
  simp only [h1]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have e : n + 1 - 1 - k = n - k := by omega
  rw [e, sum_trunc (fun j => if k + j ≤ n then G k j (n - k - j) else 0) (n+1) (n-k) (by omega)
    (fun j hj => if_neg (by omega))]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [if_pos (by omega)]
  have e2 : n - (n - k) = k := by omega
  rw [e2]


noncomputable def PP (q : ℝ) (i j l : ℕ) : ℝ :=
  (if j = 0 then 0 else qbinomAt (i+j-1) (j-1) q * qbinomAt (i+l-1) l q)
      + q^j * qbinomAt (i+l) l q * qbinomAt (i+j-1) j q

lemma TT_def (q : ℝ) (i j l : ℕ) :
    TT q i j l = (-1:ℝ)^(j+l) * q^((j+l)*(j+l-1)/2 + (i+1)*j) * PP q i j l := rfl

lemma PP_JL (q : ℝ) (p J L : ℕ) :
    q^(J+1) * PP q p (J+1) (L+1) = PP q (p+1) (J+1) (L+1) - q^(p+1) * PP q (p+1) (J+1) L
      - PP q (p+1) J (L+1) + q^(p+1) * PP q (p+1) J L := by
  unfold PP
  have n1 : p + 1 + J - 1 = p + J := by omega
  have n2 : p + 1 + (L + 1) - 1 = p + L + 1 := by omega
  have n3 : p + 1 + (L + 1) = p + L + 2 := by omega
  have n4 : p + 1 + L - 1 = p + L := by omega
  have n5 : p + 1 + L = p + L + 1 := by omega
  have n6 : p + (J + 1) - 1 = p + J := by omega
  have n7 : p + (L + 1) - 1 = p + L := by omega
  have n8 : p + (L + 1) = p + L + 1 := by omega
  have n9 : p + 1 + (J + 1) - 1 = p + J + 1 := by omega
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, n1, n3, n5, n6, n8, n9]
  have F1 : qbinomAt (p+J+1) J q - (if J = 0 then 0 else qbinomAt (p+J) (J-1) q)
      = q^J * qbinomAt (p+J) J q := by
    rcases J with _ | K
    · simp [qb_zero_right]
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [show p + (K+1) + 1 = (p + K + 1) + 1 by ring, show p + (K+1) = p + K + 1 by ring,
        pascalA]; ring
  have F2 := pascalB (p+L) L q
  have F3 := pascalB (p+L+1) L q
  rw [show p + L + 1 + 1 = p + L + 2 by ring] at F3
  have m1 : p + L + 2 - 1 = p + L + 1 := by omega
  have i1 : ∀ Y : ℝ, (if J = 0 then 0 else qbinomAt (p+J) (J-1) q * Y)
      = (if J = 0 then 0 else qbinomAt (p+J) (J-1) q) * Y := by
    intro Y; split_ifs <;> simp
  simp only [m1, i1]
  have F4 := pascalA (p+J) J q
  rw [show p + L - L = p by omega] at F2
  rw [show p + L + 1 - L = p + 1 by omega] at F3
  linear_combination
    (-(qbinomAt (p+L+1) (L+1) q - q^(p+1) * qbinomAt (p+L) L q)) * F1
    - (q^(J+1) * qbinomAt (p+J+1) (J+1) q - q^J * qbinomAt (p+J) J q) * F3
    + (- q^(J+1) * qbinomAt (p+L+1) (L+1) q) * F4
    + (- q^(J+1) * qbinomAt (p+J) J q) * F2


lemma PP_0L (q : ℝ) (p L : ℕ) :
    PP q p 0 (L+1) = PP q (p+1) 0 (L+1) - q^(p+1) * PP q (p+1) 0 L := by
  unfold PP
  simp only [if_true, zero_add, pow_zero, one_mul, qb_zero_right, mul_one]
  have F3 := pascalB (p+L+1) L q
  rw [show p + L + 1 - L = p + 1 by omega] at F3
  rw [show p + (L+1) = p + L + 1 by ring, show p + 1 + (L+1) = p + L + 1 + 1 by ring,
    show p + 1 + L = p + L + 1 by ring, F3]
  ring

lemma PP_J0 (q : ℝ) (p J : ℕ) :
    q^(J+1) * PP q p (J+1) 0 = PP q (p+1) (J+1) 0 - PP q (p+1) J 0 := by
  unfold PP
  have n1 : p + 1 + J - 1 = p + J := by omega
  have n6 : p + (J + 1) - 1 = p + J := by omega
  have n9 : p + 1 + (J + 1) - 1 = p + J + 1 := by omega
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, n1, n6, n9, add_zero,
    qb_zero_right, mul_one]
  have F1 : qbinomAt (p+J+1) J q - (if J = 0 then 0 else qbinomAt (p+J) (J-1) q)
      = q^J * qbinomAt (p+J) J q := by
    rcases J with _ | K
    · simp [qb_zero_right]
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [show p + (K+1) + 1 = (p + K + 1) + 1 by ring, show p + (K+1) = p + K + 1 by ring,
        pascalA]; ring
  have F4 := pascalA (p+J) J q
  linear_combination (-1:ℝ) * F1 - q^(J+1) * F4

lemma PP_00 (q : ℝ) (p : ℕ) : PP q p 0 0 = PP q (p+1) 0 0 := by
  unfold PP; simp [qb_zero_right]

lemma PP_zero (q : ℝ) (j l : ℕ) :
    PP q 0 j l = if j = 0 then 1 else if l = 0 then 1 else 0 := by
  unfold PP
  rcases j with _ | J <;> rcases l with _ | L
  · simp [qb_zero_right]
  · simp [qb_self]
  · simp only [Nat.succ_ne_zero, if_false, if_true, zero_add, Nat.add_sub_cancel, qb_self,
      qb_zero_right]
    rw [qb_eq_zero J (J+1) q (by omega)]; ring
  · simp only [Nat.succ_ne_zero, if_false, zero_add, Nat.add_sub_cancel, qb_self]
    rw [qb_eq_zero J (J+1) q (by omega), qb_eq_zero L (L+1) q (by omega)]; ring

lemma tri_succ (n : ℕ) : (n+1)*(n+1-1)/2 = n*(n-1)/2 + n := by
  rcases n with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have : (k + 1 + 1) * (k + 1) = (k + 1) * k + (k+1) * 2 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]


lemma tri_of (a b : ℕ) (h : a = b + 1) : a * (a - 1) / 2 = b * (b - 1) / 2 + b := by
  subst h; exact tri_succ b

lemma TT_s (q : ℝ) (i j l T : ℕ) (hT : (j+l)*(j+l-1)/2 = T) :
    TT q i j l = (-1:ℝ)^(j+l) * q^(T + (i+1)*j) * PP q i j l := by
  rw [TT_def, hT]

lemma key (q : ℝ) (i j l m : ℕ) (hm : i + j + l = m + 1) (h2 : ¬(i = 0 ∧ j = 1 ∧ l = 1)) :
    (if i = 0 then 0 else q^(2*j) * TT q (i-1) j l) = TT q i j l
      + (if l = 0 then 0 else q^m * TT q i j (l-1))
      + (if j = 0 then 0 else q^(m+1) * TT q i (j-1) l)
      + (if j = 0 then 0 else if l = 0 then 0 else q^(2*m) * TT q i (j-1) (l-1)) := by
  rcases i with _ | p <;> rcases j with _ | J <;> rcases l with _ | L
  · omega
  · -- (0,0,L+1)
    rw [show m = L by omega]
    simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel]
    rw [TT_s q 0 0 (L+1) (L*(L-1)/2 + L) (by rw [zero_add]; exact tri_succ L),
      TT_s q 0 0 L (L*(L-1)/2) (by rw [zero_add]), PP_zero, PP_zero]
    simp only [if_true]
    ring
  · -- (0,J+1,0)
    rw [show m = J by omega]
    simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel]
    rw [TT_s q 0 (J+1) 0 (J*(J-1)/2 + J) (by rw [add_zero]; exact tri_succ J),
      TT_s q 0 J 0 (J*(J-1)/2) (by rw [add_zero]), PP_zero, PP_zero]
    simp only [Nat.succ_ne_zero, if_false, if_true, ite_self]
    try ring
  · -- (0,J+1,L+1)
    rw [show m = J + L + 1 by omega]
    simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel]
    rw [TT_s q 0 (J+1) (L+1) ((J+L)*(J+L-1)/2 + (J+L) + (J+L+1))
        (by rw [tri_of _ (J+L+1) (by ring), tri_succ]),
      TT_s q 0 (J+1) L ((J+L)*(J+L-1)/2 + (J+L)) (by rw [tri_of _ (J+L) (by ring)]),
      TT_s q 0 J (L+1) ((J+L)*(J+L-1)/2 + (J+L)) (by rw [tri_of _ (J+L) (by ring)]),
      TT_s q 0 J L ((J+L)*(J+L-1)/2) rfl, PP_zero, PP_zero, PP_zero, PP_zero]
    rcases J with _ | J' <;> rcases L with _ | L'
    · simp at h2
    · simp only [Nat.succ_ne_zero, if_false, if_true]; try ring
    · simp only [Nat.succ_ne_zero, if_false, if_true]; try ring
    · simp only [Nat.succ_ne_zero, if_false, if_true]; try ring
  · -- (p+1,0,0)
    rw [show m = p by omega]
    simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel]
    rw [TT_s q p 0 0 0 rfl, TT_s q (p+1) 0 0 0 rfl, PP_00]
    ring
  · -- (p+1,0,L+1)
    rw [show m = p + L + 1 by omega]
    simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel]
    rw [TT_s q p 0 (L+1) (L*(L-1)/2 + L) (by rw [zero_add]; exact tri_succ L),
      TT_s q (p+1) 0 (L+1) (L*(L-1)/2 + L) (by rw [zero_add]; exact tri_succ L),
      TT_s q (p+1) 0 L (L*(L-1)/2) (by rw [zero_add])]
    linear_combination ((-1:ℝ)^(L+1) * q^(L*(L-1)/2 + L)) * PP_0L q p L
  · -- (p+1,J+1,0)
    rw [show m = p + J + 1 by omega]
    simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel]
    rw [TT_s q p (J+1) 0 (J*(J-1)/2 + J) (by rw [add_zero]; exact tri_succ J),
      TT_s q (p+1) (J+1) 0 (J*(J-1)/2 + J) (by rw [add_zero]; exact tri_succ J),
      TT_s q (p+1) J 0 (J*(J-1)/2) (by rw [add_zero])]
    linear_combination ((-1:ℝ)^(J+1) * q^(J*(J-1)/2 + J + (p+2)*(J+1))) * PP_J0 q p J
  · -- (p+1,J+1,L+1)
    rw [show m = p + J + L + 2 by omega]
    simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel]
    rw [TT_s q p (J+1) (L+1) ((J+L)*(J+L-1)/2 + (J+L) + (J+L+1))
        (by rw [tri_of _ (J+L+1) (by ring), tri_succ]),
      TT_s q (p+1) (J+1) (L+1) ((J+L)*(J+L-1)/2 + (J+L) + (J+L+1))
        (by rw [tri_of _ (J+L+1) (by ring), tri_succ]),
      TT_s q (p+1) (J+1) L ((J+L)*(J+L-1)/2 + (J+L)) (by rw [tri_of _ (J+L) (by ring)]),
      TT_s q (p+1) J (L+1) ((J+L)*(J+L-1)/2 + (J+L)) (by rw [tri_of _ (J+L) (by ring)]),
      TT_s q (p+1) J L ((J+L)*(J+L-1)/2) rfl]
    linear_combination ((-1:ℝ)^(J+L) * q^((J+L)*(J+L-1)/2 + (J+L) + (J+L+1) + (p+2)*(J+1)))
      * PP_JL q p J L


lemma R_box {q : ℝ} (hq : 0 < q) (m : ℕ) (x t : ℝ) :
    R m x t q = Bx (m+1) (m+1) (m+1) m (fun i j l => TT q i j l * x^i * t^j) := by
  rw [← Bx_tri]
  unfold R
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show ∀ a b c d e : ℝ, a * b * c * d * e = (a * b * c * d) * e from fun _ _ _ _ _ => by ring]
  rcases Nat.lt_or_ge k m with h | h
  · rw [Rterm_lt hq t m k h, sum_mul]
    refine sum_congr rfl fun j _ => by ring
  · obtain rfl : k = m := by omega
    rw [Rterm_eq t k, sum_mul]
    refine sum_congr rfl fun j _ => by ring

lemma rec_gen {q : ℝ} (hq : 0 < q) (m : ℕ) (hm : 2 ≤ m) (x t : ℝ) :
    x * R m x (q^2*t) q = R (m+1) x t q + q^m * R m x t q + q^(m+1) * t * R m x t q
      + q^(2*m) * t * R (m-1) x t q := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [R_box hq, R_box hq, R_box hq, R_box hq]
  have h1 : x * Bx (k+1+1) (k+1+1) (k+1+1) (k+1) (fun i j l => TT q i j l * x^i * (q^2*t)^j)
      = Bx (k+1+1+1) (k+1+1+1) (k+1+1+1) (k+1+1) (fun i j l => if i = 0 then 0 else
          x * (TT q (i-1) j l * x^(i-1) * (q^2*t)^j)) := by
    rw [Bx_mul, Bx_ext2 (k+1+1) (k+1+1) (k+1+1) (k+1+1) (k+1+1+1) (k+1+1+1) _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← Bx_shI]
  have h2 : q^(k+1) * Bx (k+1+1) (k+1+1) (k+1+1) (k+1) (fun i j l => TT q i j l * x^i * t^j)
      = Bx (k+1+1+1) (k+1+1+1) (k+1+1+1) (k+1+1) (fun i j l => if l = 0 then 0 else
          q^(k+1) * (TT q i j (l-1) * x^i * t^j)) := by
    rw [Bx_mul, Bx_ext2 (k+1+1) (k+1+1) (k+1+1) (k+1+1+1) (k+1+1+1) (k+1+1) _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← Bx_shL]
  have h3 : q^(k+1+1) * t * Bx (k+1+1) (k+1+1) (k+1+1) (k+1) (fun i j l => TT q i j l * x^i * t^j)
      = Bx (k+1+1+1) (k+1+1+1) (k+1+1+1) (k+1+1) (fun i j l => if j = 0 then 0 else
          q^(k+1+1) * t * (TT q i (j-1) l * x^i * t^(j-1))) := by
    rw [Bx_mul, Bx_ext2 (k+1+1) (k+1+1) (k+1+1) (k+1+1+1) (k+1+1) (k+1+1+1) _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← Bx_shJ]
  have h4 : q^(2*(k+1)) * t * Bx (k+1) (k+1) (k+1) k (fun i j l => TT q i j l * x^i * t^j)
      = Bx (k+1+1+1) (k+1+1+1) (k+1+1+1) (k+1+1) (fun i j l => if l = 0 then 0 else
          if j = 0 then 0 else
          q^(2*(k+1)) * t * (TT q i (j-1) (l-1) * x^i * t^(j-1))) := by
    rw [Bx_mul, Bx_ext2 (k+1) (k+1) (k+1) (k+1+1) (k+1) (k+1+1) _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← Bx_shJ,
      Bx_ext2 (k+1+1) (k+1+1) (k+1+1) (k+1+1+1) (k+1+1+1) (k+1+1) _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← Bx_shL]
  rw [h1, h2, h3, h4]
  rw [Bx_add, Bx_add, Bx_add]
  apply Bx_congr
  intro i j l hijl
  have K := key q i j l (k+1) hijl (by omega)
  have K' := congrArg (· * (x^i * t^j)) K
  rcases i with _ | i <;> rcases j with _ | j <;> rcases l with _ | l <;>
    simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel] at K' ⊢ <;>
    linear_combination K'


lemma R0 (x t q : ℝ) : R 0 x t q = 1 := by
  simp [R, c, qb_zero_right]

lemma R1 (x t q : ℝ) : R 1 x t q = x - (1 + q*t) := by
  simp [R, c, sum_range_succ, qb_zero_right, qb_self]
  ring

lemma qb21 (q : ℝ) : qbinomAt 2 1 q = 1 + q := by
  rw [show (2:ℕ) = 1 + 1 from rfl, pascalB, qb_self, qb_zero_right]; simp

lemma R2 (x t q : ℝ) : R 2 x t q = x^2 - (1+q)*(1+q^2*t)*x + q*(1+q^2*t^2) := by
  simp [R, c, sum_range_succ, qb_zero_right, qb_self, qb21]
  ring


noncomputable def EE (x t q : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then 2*q^2*t*R 0 x t q else q^(2*k)*t*R (k-1) x t q

lemma recE {q : ℝ} (hq : 0 < q) (x t : ℝ) (k : ℕ) :
    x * R k x (q^2*t) q = R (k+1) x t q + q^k*(1+q*t)*R k x t q + EE x t q k := by
  unfold EE
  rcases k with _ | k
  · simp only [if_true, R0, zero_add, R1]; ring
  · rcases k with _ | k
    · simp only [Nat.succ_ne_zero, if_false, if_true, zero_add, R0, R1,
        show (1:ℕ) + 1 = 2 from rfl, R2]; ring
    · simp only [Nat.succ_ne_zero, if_false, show k + 1 + 1 ≠ 1 by omega]
      rw [rec_gen hq (k+1+1) (by omega)]; ring

lemma D_zero (n k : ℕ) (t q : ℝ) (h : n < k) : D n k t q = 0 := by
  unfold D
  rw [show n - k = 0 by omega, sum_range_one, qb_eq_zero n (k + 0) q (by omega)]; ring

lemma main_step {q : ℝ} (hq : 0 < q) (x t : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+2), D (n+1) k t q * R k x t q
      = x * ∑ k ∈ range (n+1), D n k (q^2*t) q * R k x (q^2*t) q := by
  set t' := q^2*t with ht'
  have hL : ∑ k ∈ range (n+2), D (n+1) k t q * R k x t q
      = ∑ k ∈ range (n+1), D n k t' q * R (k+1) x t q
        + ∑ k ∈ range (n+1), q^(k+1)*(1+q*t)*D n (k+1) t' q * R (k+1) x t q
        + ∑ k ∈ range (n+1), q^(2*k+4)*t*D n (k+2) t' q * R (k+1) x t q
        + ((1+q*t)*D n 0 t' q + 2*q^2*t*D n 1 t' q) * R 0 x t q := by
    rw [sum_range_succ', D_rec0, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [D_rec]; ring
  have hR : x * ∑ k ∈ range (n+1), D n k t' q * R k x t' q
      = ∑ k ∈ range (n+1), D n k t' q * R (k+1) x t q
        + ∑ k ∈ range (n+1), D n k t' q * (q^k*(1+q*t)*R k x t q)
        + ∑ k ∈ range (n+1), D n k t' q * EE x t q k := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [show x * (D n k t' q * R k x t' q) = D n k t' q * (x * R k x t' q) by ring, ht',
      recE hq]
    ring
  have hB : ∑ k ∈ range (n+1), D n k t' q * (q^k*(1+q*t)*R k x t q)
      = ∑ k ∈ range (n+1), q^(k+1)*(1+q*t)*D n (k+1) t' q * R (k+1) x t q
        + (1+q*t)*D n 0 t' q * R 0 x t q := by
    rw [sum_range_succ', sum_range_succ (fun k => q^(k+1)*(1+q*t)*D n (k+1) t' q * R (k+1) x t q),
      D_zero n (n+1) t' q (by omega)]
    simp only [mul_zero, zero_mul, add_zero, pow_zero]
    congr 1
    · refine sum_congr rfl fun k _ => by ring
    · ring
  have hC : ∑ k ∈ range (n+1), D n k t' q * EE x t q k
      = ∑ k ∈ range (n+1), q^(2*k+4)*t*D n (k+2) t' q * R (k+1) x t q
        + 2*q^2*t*D n 1 t' q * R 0 x t q := by
    have ext : ∑ k ∈ range (n+1), D n k t' q * EE x t q k
        = ∑ k ∈ range (n+1+1+1), D n k t' q * EE x t q k := by
      rw [sum_range_succ _ (n+1+1), sum_range_succ _ (n+1), D_zero n (n+1) t' q (by omega),
        D_zero n (n+1+1) t' q (by omega)]
      ring
    rw [ext, sum_range_succ', sum_range_succ']
    unfold EE
    simp only [Nat.succ_ne_zero, if_false, if_true, show ∀ k : ℕ, k + 1 + 1 ≠ 1 from
      fun k => by omega, Nat.add_sub_cancel, mul_zero, add_zero]
    have : (0:ℕ) + 1 = 1 := rfl
    simp only [this]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [show 2 * (k+1+1) = 2*k+4 by ring]; ring
    · ring
  rw [hL, hR, hB, hC]
  ring

end OMA.S_mo_255215

theorem OMA.solution : type_of% @OMA.S_mo_255215.main := by
  intro n x t q hq
  induction n generalizing t with
  | zero =>
    simp [OMA.S_mo_255215.D, OMA.S_mo_255215.R0, OMA.S_mo_255215.qb_zero_right]
  | succ n ih =>
    rw [OMA.S_mo_255215.main_step hq, ih, pow_succ]
    ring
