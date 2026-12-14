import OMAReductions.R_oeis_a373998_R1

open OMA.S_oeis_a373998

namespace A373998Order

def history (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => f (n + 1) :: history f n

lemma mem_history (f : ℕ → ℕ) (m n : ℕ) :
    m ∈ history f n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ f i = m := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [history, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, hin, rfl⟩)
      · exact ⟨n + 1, by omega, le_rfl, rfl⟩
      · exact ⟨i, hi, by omega, rfl⟩
    · rintro ⟨i, hi, hin, rfl⟩
      rcases Nat.eq_or_lt_of_le hin with e | h
      · exact Or.inl (congrArg f e)
      · exact Or.inr ⟨i, hi, by omega, rfl⟩

lemma step (k : ℕ) : a (k + 5) = «next» (terms k) := by
  rw [a, if_neg (by omega), if_neg (by omega), show k + 5 - 4 = k + 1 by omega, terms]
  rfl

lemma terms_history (k : ℕ) : terms k = history a (k + 4) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change «next» (terms k) :: terms k = a (k + 5) :: history a (k + 4)
    rw [step, ih]

def Eligible (n m : ℕ) : Prop :=
  0 < m ∧ (∀ i, 1 ≤ i → i < n → a i ≠ m) ∧
  m.Coprime (a (n - 1)) ∧ m.Coprime (a (n - 2)) ∧
  ∃ i, 1 ≤ i ∧ i + 2 < n ∧ 1 < m.gcd (a i)

lemma step_inf {n : ℕ} (hn : 4 < n) : a n = sInf {m | Eligible n m} := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  rw [step, «next», terms_history]
  congr 1
  ext m
  change (0 < m ∧ m ∉ history a (k + 4) ∧ m.Coprime (a (k + 4)) ∧
    m.Coprime (a (k + 3)) ∧ (∃ x ∈ history a (k + 2), 1 < m.gcd x)) ↔
    (0 < m ∧ (∀ i, 1 ≤ i → i < k + 5 → a i ≠ m) ∧ m.Coprime (a (k + 4)) ∧
    m.Coprime (a (k + 3)) ∧ ∃ i, 1 ≤ i ∧ i + 2 < k + 5 ∧ 1 < m.gcd (a i))
  simp only [mem_history]
  constructor
  · rintro ⟨hm, hf, h₁, h₂, x, ⟨i, hi, hik, rfl⟩, hx⟩
    exact ⟨hm, fun t ht htk he => hf ⟨t, ht, by omega, he⟩, h₁, h₂, i, hi, by omega, hx⟩
  · rintro ⟨hm, hf, h₁, h₂, i, hi, hik, hx⟩
    refine ⟨hm, ?_, h₁, h₂, a i, ⟨i, hi, by omega, rfl⟩, hx⟩
    rintro ⟨t, ht, htk, he⟩
    exact hf t ht (by omega) he

lemma selected {n : ℕ} (hn : 4 < n) (ha : 0 < a n) : Eligible n (a n) := by
  rw [step_inf hn] at ha ⊢
  exact Nat.sInf_mem (Nat.nonempty_of_pos_sInf ha)

lemma least_term {n m : ℕ} (hn : 4 < n) (hm : Eligible n m) : a n ≤ m := by
  rw [step_inf hn]
  exact Nat.sInf_le hm

lemma seed_bounds {n : ℕ} (h₁ : 1 ≤ n) (h₄ : n ≤ 4) : 0 < a n ∧ a n ≤ 5 := by
  interval_cases n <;> decide

lemma seed_mono {i j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) (hi : i ≤ 4) : a j ≤ a i := by
  have : 1 ≤ i := by omega
  interval_cases i <;> interval_cases j <;> decide

lemma prime_after_seeds {n : ℕ} (hn : 4 < n) (hp : (a n).Prime) : 5 < a n := by
  obtain ⟨_, hf, _⟩ := selected hn hp.pos
  have h₂ : 2 ≠ a n := hf 2 (by omega) (by omega)
  have h₃ : 3 ≠ a n := hf 3 (by omega) (by omega)
  have h₅ : 5 ≠ a n := hf 4 (by omega) hn
  have h₄ : a n ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
  have := hp.two_le
  omega

lemma gcd_gt_one {m x : ℕ} (hm : 0 < m) (h : ¬ m.Coprime x) : 1 < m.gcd x := by
  change ¬ m.gcd x = 1 at h
  have := Nat.gcd_pos_of_pos_left x hm
  omega

-- By the first multiple of q, some multiple of p has occurred.
lemma earlier_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hseed : 5 < q) (n : ℕ) (hn : 1 ≤ n) (hd : q ∣ a n) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ p ∣ a i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra missing
    have noP (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : ¬ p ∣ a i :=
      fun h => missing ⟨i, hi, hin, h⟩
    have noQ (i : ℕ) (hi : 1 ≤ i) (hin : i < n) : ¬ q ∣ a i := by
      intro h
      obtain ⟨t, ht, hti, hpt⟩ := ih i hin hi h
      exact noP t ht (by omega) hpt
    have hw : 0 < a n := by
      by_contra! hz
      exact noP n hn le_rfl (by simp [show a n = 0 by omega])
    have hn₄ : 4 < n := by
      by_contra! hsmall
      have := (seed_bounds hn hsmall).2
      have := Nat.le_of_dvd hw hd
      omega
    obtain ⟨_, _, h₁, h₂, t, ht, htn, hshare⟩ := selected hn₄ hw
    obtain ⟨b, he⟩ := hd
    rw [he] at hw h₁ h₂ hshare
    have hb : 0 < b := by
      by_contra! hzero
      simp [show b = 0 by omega] at hw
    have hc (i : ℕ) (hi : 1 ≤ i) (hin : i < n) (h : (q * b).Coprime (a i)) :
        (p * b).Coprime (a i) :=
      Nat.coprime_mul_iff_left.mpr ⟨hp.coprime_iff_not_dvd.mpr (noP i hi hin.le),
        (Nat.coprime_mul_iff_left.mp h).2⟩
    have candidate : Eligible n (p * b) := by
      refine ⟨Nat.mul_pos hp.pos hb, ?_, hc _ (by omega) (by omega) h₁,
        hc _ (by omega) (by omega) h₂, t, ht, htn, ?_⟩
      · intro i hi hin e
        exact noP i hi hin.le (e ▸ dvd_mul_right p b)
      · apply gcd_gt_one (Nat.mul_pos hp.pos hb)
        intro h
        have hcop : (q * b).Coprime (a t) := Nat.coprime_mul_iff_left.mpr
          ⟨hq.coprime_iff_not_dvd.mpr (noQ t ht (by omega)), (Nat.coprime_mul_iff_left.mp h).2⟩
        exact (Nat.ne_of_gt hshare) hcop
    have hle := least_term hn₄ candidate
    rw [he] at hle
    exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right hpq hb)) hle

-- A second positive multiple would compete with the unused prime itself.
lemma no_second_multiple {p s n : ℕ} (hp : p.Prime) (hseed : 5 < p)
    (hs : 1 ≤ s) (hsn : s < n) (hsd : p ∣ a s)
    (hf : ∀ i, 1 ≤ i → i ≤ n → a i ≠ p) (hw : 0 < a n) : ¬ p ∣ a n := by
  intro hd
  have hle := Nat.le_of_dvd hw hd
  have hn₄ : 4 < n := by
    by_contra! hsmall
    have := (seed_bounds (n := n) (by omega) hsmall).2
    omega
  obtain ⟨_, _, h₁, h₂, _⟩ := selected hn₄ hw
  have hc₁ := Nat.Coprime.of_dvd_left hd h₁
  have hc₂ := Nat.Coprime.of_dvd_left hd h₂
  have hs₁ : s ≠ n - 1 := fun e => (hp.coprime_iff_not_dvd.mp hc₁) (e ▸ hsd)
  have hs₂ : s ≠ n - 2 := fun e => (hp.coprime_iff_not_dvd.mp hc₂) (e ▸ hsd)
  have candidate : Eligible n p :=
    ⟨hp.pos, fun i hi hin => hf i hi hin.le, hc₁, hc₂, s, hs, by omega,
      by simpa [Nat.gcd_eq_left hsd] using hp.one_lt⟩
  exact hf n (by omega) le_rfl (le_antisymm (least_term hn₄ candidate) hle)

end A373998Order

open A373998Order

theorem OMA.solution : OMA.R_oeis_a373998_R1.H2 := by
  intro i j hi hj hp hq hpq
  by_contra! hji
  by_cases hsmall : i ≤ 4
  · exact hpq.not_ge (seed_mono hj hji hsmall)
  have hi₄ : 4 < i := by omega
  have hp₅ := prime_after_seeds hi₄ hp
  have hj₄ : 4 < j := by
    by_contra! hjseed
    have := (seed_bounds hj hjseed).2
    omega
  have hji' : j < i := lt_of_le_of_ne hji (fun e => (e ▸ hpq).false)
  have hf := (selected hi₄ hp.pos).2.1
  obtain ⟨_, _, h₁, h₂, t, ht, htj, hshare⟩ := selected hj₄ hq.pos
  have hqt : a j ∣ a t := by
    by_contra h
    exact (Nat.ne_of_gt hshare) (hq.coprime_iff_not_dvd.mpr h)
  obtain ⟨s, hs, hst, hsd⟩ := earlier_factor hp hq hpq (by omega) t ht hqt
  have recent (k : ℕ) (hsk : s < k) (hkj : k < j) (hc : (a j).Coprime (a k)) :
      (a i).Coprime (a k) := by
    have hw : 0 < a k := by
      by_contra! hz
      exact (hq.coprime_iff_not_dvd.mp hc) (by simp [show a k = 0 by omega])
    apply hp.coprime_iff_not_dvd.mpr
    exact no_second_multiple hp hp₅ hs hsk hsd (fun u hu huk => hf u hu (by omega)) hw
  have candidate : Eligible j (a i) :=
    ⟨hp.pos, fun u hu huj => hf u hu (by omega), recent _ (by omega) (by omega) h₁,
      recent _ (by omega) (by omega) h₂, s, hs, by omega,
      by simpa [Nat.gcd_eq_left hsd] using hp.one_lt⟩
  exact hpq.not_ge (least_term hj₄ candidate)
