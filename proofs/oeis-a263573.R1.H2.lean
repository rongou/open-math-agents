import OMAReductions.R_oeis_a263573_R1
import Mathlib

-- Step oeis-a263573.R1.H2: hypothesis H2 of reduction oeis-a263573.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a263573


namespace OMA.AuxStep

open OMA.S_oeis_a263573

def prs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

def pv (k : ℕ) : ℕ := (prs.take k).prod

def sqIter : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, q, x => if (x + q / x) / 2 < x then sqIter f q ((x + q / x) / 2) else x

def isq (q : ℕ) : ℕ := sqIter 100 q (2 ^ (Nat.log2 q / 2 + 1))

def nsq (q : ℕ) : Bool := decide (isq q * isq q < q) && decide (q < (isq q + 1) * (isq q + 1))

theorem nsq_sound (q c : ℕ) (h : nsq q = true) : c ^ 2 ≠ q := by
  intro hc
  simp only [nsq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rcases Nat.lt_or_ge (isq q) c with h | h
  · have h' : isq q + 1 ≤ c := h
    have := Nat.mul_le_mul h' h'
    nlinarith
  · have := Nat.mul_le_mul h h
    nlinarith

def prodf : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: t => p ^ e * prodf t

def chk : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | A, B, [] => nsq (A * A + B * B)
  | A, B, (p, e) :: t => chk (A * p ^ e) B t && chk A (B * p ^ e) t

theorem split {p e r a b : ℕ} (hp : p.Prime) (hab : Nat.Coprime a b) (h : a * b = p ^ e * r) :
    (∃ a', a = p ^ e * a' ∧ a' * b = r) ∨ (∃ b', b = p ^ e * b' ∧ a * b' = r) := by
  by_cases hpa : p ∣ a
  · left
    have hpb : ¬ p ∣ b := fun hpb =>
      hp.one_lt.ne' (Nat.eq_one_of_dvd_one (Nat.Coprime.gcd_eq_one hab ▸ Nat.dvd_gcd hpa hpb))
    have hcop : Nat.Coprime (p ^ e) b :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpb)
    have hd : p ^ e ∣ a := hcop.dvd_of_dvd_mul_right (Dvd.intro r h.symm)
    obtain ⟨a', rfl⟩ := hd
    refine ⟨a', rfl, ?_⟩
    rw [mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) h
  · right
    have hcop : Nat.Coprime (p ^ e) a :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa)
    have hd : p ^ e ∣ b := hcop.dvd_of_dvd_mul_left (Dvd.intro r h.symm)
    obtain ⟨b', rfl⟩ := hd
    refine ⟨b', rfl, ?_⟩
    have : p ^ e * (a * b') = p ^ e * r := by rw [← h]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) this

theorem chk_sound : ∀ (fs : List (ℕ × ℕ)) (A B : ℕ), (∀ x ∈ fs, x.1.Prime) → chk A B fs = true →
    ∀ a b, Nat.Coprime a b → a * b = prodf fs → ∀ c, (A * a) ^ 2 + (B * b) ^ 2 ≠ c ^ 2 := by
  intro fs
  induction fs with
  | nil =>
    intro A B _ h a b _ hab c
    simp only [prodf, mul_eq_one] at hab
    obtain ⟨rfl, rfl⟩ := hab
    simp only [chk] at h
    intro hc
    exact nsq_sound _ c h (by rw [← hc]; ring)
  | cons x t ih =>
    obtain ⟨p, e⟩ := x
    intro A B hpr h a b hab hprod c
    simp only [chk, Bool.and_eq_true] at h
    simp only [prodf] at hprod
    have hp : p.Prime := hpr (p, e) (by simp)
    have ht : ∀ y ∈ t, y.1.Prime := fun y hy => hpr y (by simp [hy])
    rcases split hp hab hprod with ⟨a', rfl, h'⟩ | ⟨b', rfl, h'⟩
    · have := ih (A * p ^ e) B ht h.1 a' b (Nat.Coprime.coprime_mul_left hab) h' c
      intro hc; apply this; rw [← hc]; ring
    · have := ih A (B * p ^ e) ht h.2 a b' (Nat.Coprime.coprime_mul_left_right hab) h' c
      intro hc; apply this; rw [← hc]; ring

def vpg : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, p, n => if n % p = 0 then vpg f p (n / p) + 1 else 0

def fs (N : ℕ) : List (ℕ × ℕ) := (prs.map (fun p => (p, vpg 60 p N))).filter (fun x => x.2 != 0)

def good (N : ℕ) : Bool := prodf (fs (2 * N)) == 2 * N && chk 1 1 (fs (2 * N))

theorem prs_prime : ∀ p ∈ prs, p.Prime := by
  intro p hp
  simp only [prs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem good_sound (N : ℕ) (h : good N = true) : ¬ IsArea N := by
  rintro ⟨a, b, c, -, -, habc, hcop, hab⟩
  simp only [good, Bool.and_eq_true, beq_iff_eq] at h
  have hpr : ∀ x ∈ fs (2 * N), x.1.Prime := by
    intro x hx
    simp only [fs, List.mem_filter, List.mem_map] at hx
    obtain ⟨⟨p, hp, rfl⟩, -⟩ := hx
    exact prs_prime p hp
  exact chk_sound _ 1 1 hpr h.2 a b hcop (by rw [h.1, hab]) c (by simpa using habc)

theorem nth_of (i p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p :=
  hc ▸ Nat.nth_count hp

theorem nthp : ∀ i < 11, Nat.nth Nat.Prime i = prs.getD i 0 := by
  intro i hi
  interval_cases i
  · exact nth_of 0 2 (by norm_num) (by decide)
  · exact nth_of 1 3 (by norm_num) (by decide)
  · exact nth_of 2 5 (by norm_num) (by decide)
  · exact nth_of 3 7 (by norm_num) (by decide)
  · exact nth_of 4 11 (by norm_num) (by decide)
  · exact nth_of 5 13 (by norm_num) (by decide)
  · exact nth_of 6 17 (by norm_num) (by decide)
  · exact nth_of 7 19 (by norm_num) (by decide)
  · exact nth_of 8 23 (by norm_num) (by decide)
  · exact nth_of 9 29 (by norm_num) (by decide)
  · exact nth_of 10 31 (by norm_num) (by decide)

theorem hpv : ∀ k < 11, pv (k + 1) = pv k * prs.getD k 0 := by decide

theorem hQ : ∀ k ≤ 11, ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i = pv k := by
  intro k
  induction k with
  | zero => intro _; simp [pv]
  | succ k ih =>
    intro hk
    rw [Finset.prod_range_succ, nthp k (by omega), ih (by omega)]
    exact (hpv k (by omega)).symm

theorem ofSub (s : Finset ℕ) (h : s ⊆ Finset.Icc 1 11) : IsPrimorialProd (∏ k ∈ s, pv k) := by
  refine ⟨s, fun h0 => by have := h h0; simp at this, Finset.prod_congr rfl (fun k hk => ?_)⟩
  have := h hk
  simp only [Finset.mem_Icc] at this
  exact (hQ k this.2).symm

theorem memS (t a b c : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 11) (ht : (∏ k ∈ s, pv k) = t)
    (ha : 0 < a) (hb : 0 < b) (habc : a ^ 2 + b ^ 2 = c ^ 2) (hcop : Nat.Coprime a b)
    (hab : 2 * t = a * b) : t ∈ S :=
  ⟨⟨a, b, c, ha, hb, habc, hcop, hab⟩, ht ▸ ofSub s hs⟩

def T : List ℕ := [6, 30, 60, 180, 210, 2310, 4620, 60060, 510510, 10810800, 116396280]

theorem KEY : ∀ s ∈ (Finset.Icc 1 10).powerset, (∏ k ∈ s, pv k) < 200560490130 →
    (∏ k ∈ s, pv k) ∈ T ∨ good (∏ k ∈ s, pv k) = true := by
  decide +kernel

theorem hT : ∀ x ∈ T, x ∈ S := by
  intro x hx
  simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact memS _ 3 4 5 {2} (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact memS _ 5 12 13 {3} (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact memS _ 8 15 17 {1, 3} (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact memS _ 9 40 41 {2, 3} (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact memS _ 12 35 37 {4} (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact memS _ 21 220 221 {5} (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact memS _ 88 105 137 {1, 5} (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact memS _ 231 520 569 {1, 6} (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact memS _ 715 1428 1597 {7} (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact memS _ 351 61600 61601 {1, 2, 3, 6} (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact memS _ 9945 23408 25433 {1, 2, 8} (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem hXS : (200560490130 : ℕ) ∈ S :=
  memS _ 168245 2384148 2390077 {11} (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem hmem (x : ℕ) (hx : x ∈ S) (hlt : x < 200560490130) : x ∈ T := by
  obtain ⟨hA, s, hs0, hxs⟩ := hx
  have hQpos : ∀ k, 0 < ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i :=
    fun k => Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)
  have xpos : 0 < x := hxs ▸ Finset.prod_pos (fun k _ => hQpos k)
  have hsub : s ⊆ Finset.Icc 1 10 := by
    intro k hk
    have hk0 : k ≠ 0 := fun h => hs0 (h ▸ hk)
    by_contra hk'
    have hk11 : 11 ≤ k := by simp only [Finset.mem_Icc, not_and, not_le] at hk'; omega
    have h1 : (∏ i ∈ Finset.range 11, Nat.nth Nat.Prime i) ∣
        ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i :=
      Finset.prod_dvd_prod_of_subset _ _ _ (by intro i; simp only [Finset.mem_range]; omega)
    have h2 : (∏ i ∈ Finset.range k, Nat.nth Nat.Prime i) ∣ x := hxs ▸ Finset.dvd_prod_of_mem _ hk
    have h3 : (∏ i ∈ Finset.range 11, Nat.nth Nat.Prime i) = 200560490130 := by
      rw [hQ 11 le_rfl]; decide +kernel
    have := Nat.le_of_dvd xpos (h1.trans h2)
    omega
  have hx' : x = ∏ k ∈ s, pv k := hxs.trans (Finset.prod_congr rfl (fun k hk => hQ k (by
    have := hsub hk; simp only [Finset.mem_Icc] at this; omega)))
  have key := KEY s (Finset.mem_powerset.2 hsub)
  rw [← hx'] at key
  rcases key hlt with h | h
  · exact h
  · exact absurd hA (good_sound x h)

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a263573_R1.H2 := by
  unfold OMA.R_oeis_a263573_R1.H2
  classical
  have hlt : ∀ x ∈ OMA.AuxStep.T, x < 200560490130 := by decide +kernel
  have hF : (Finset.range 200560490130).filter (fun n => n ∈ OMA.S_oeis_a263573.S) =
      OMA.AuxStep.T.toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact OMA.AuxStep.hmem x h2 h1
    · intro hx
      exact ⟨hlt x hx, OMA.AuxStep.hT x hx⟩
  have hc : Nat.count (fun n => n ∈ OMA.S_oeis_a263573.S) 200560490130 = 11 := by
    rw [Nat.count_eq_card_filter_range, hF]
    decide +kernel
  have := Nat.nth_count (p := fun n => n ∈ OMA.S_oeis_a263573.S) OMA.AuxStep.hXS
  rw [hc] at this
  exact this
