import OMAReductions.R_oeis_a236548_R1
import Mathlib

-- Step oeis-a236548.R1.H1: hypothesis H1 of reduction oeis-a236548.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a236548


namespace OMA.AuxStep

def isPB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (min (n - 2) 98)).all (fun d => n % d != 0)

theorem isPB_iff (n : ℕ) (hn : n < 10000) : isPB n = true ↔ n.Prime := by
  unfold isPB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hlt := (Nat.not_prime_iff_minFac_lt h2).mp hp
    have hle := Nat.minFac_sq_le_self (by omega) hp
    have hm2 := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have h99 : n.minFac < 100 := by
      by_contra hc
      push Not at hc
      have := Nat.mul_le_mul hc hc
      rw [pow_two] at hle
      omega
    exact h n.minFac ⟨hm2, by omega⟩ (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun d hd hmod => ?_⟩
    have := (Nat.prime_def_lt.mp hp).2 d (by omega) (Nat.dvd_of_mod_eq_zero hmod)
    omega

theorem count_eq (n : ℕ) (hn : n ≤ 10000) :
    Nat.count Nat.Prime n = Nat.count (fun k => isPB k = true) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (by omega)]
    by_cases h : n.Prime
    · have h' : isPB n = true := (isPB_iff n (by omega)).mpr h
      simp [h, h']
    · have h' : ¬ isPB n = true := fun h'' => h ((isPB_iff n (by omega)).mp h'')
      simp [h, h']

def chain : List ℕ → Bool
  | a :: b :: rest => isPB a && decide (a < b) && decide (b < 10000) &&
      decide (Nat.count (fun i => isPB (a + i) = true) (b - a) = 1) && chain (b :: rest)
  | _ => true

theorem chain_spec : ∀ (L : List ℕ) (c : ℕ), chain L = true →
    Nat.count Nat.Prime (L.getD 0 0) = c →
    ∀ j, j + 1 < L.length → Nat.count Nat.Prime (L.getD j 0) = c + j ∧ (L.getD j 0).Prime
  | [], _, _, _, j, hj => by simp at hj
  | [a], _, _, _, j, hj => by simp at hj
  | a :: b :: rest, c, hch, h0, j, hj => by
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hch
    obtain ⟨⟨⟨⟨hpa, hab⟩, hb⟩, hcnt⟩, hrest⟩ := hch
    have hpa' : a.Prime := (isPB_iff a (by omega)).mp hpa
    simp only [List.getD_cons_zero] at h0
    match j with
    | 0 => exact ⟨by simpa using h0, by simpa using hpa'⟩
    | j + 1 =>
      have hb1 : Nat.count Nat.Prime b = c + 1 := by
        have e : b = a + (b - a) := by omega
        rw [count_eq b (by omega), e, Nat.count_add, ← count_eq a (by omega), h0]
        rw [hcnt]
      have := chain_spec (b :: rest) (c + 1) hrest (by simpa using hb1) j
        (by simp at hj ⊢; omega)
      simp only [List.getD_cons_succ]
      refine ⟨by omega, this.2⟩

def PL : List ℕ := (List.range 5700).filter isPB

theorem PL_facts : chain PL = true ∧ PL.getD 0 0 = 2 ∧ 738 < PL.length := by
  decide +kernel

theorem nth_PL (j : ℕ) (hj : j < 737) : Nat.nth Nat.Prime j = PL.getD j 0 := by
  obtain ⟨h1, h2, h3⟩ := PL_facts
  have h0 : Nat.count Nat.Prime (PL.getD 0 0) = 0 := by
    rw [h2, count_eq 2 (by norm_num)]
    decide +kernel
  obtain ⟨hc, hp⟩ := chain_spec PL 0 h1 h0 j (by omega)
  rw [zero_add] at hc
  have := Nat.nth_count hp
  rw [hc] at this
  exact this

def TL : List ℕ := [0, 1, 2, 6, 8, 20, 12, 42, 32, 54, 40, 110, 48, 156, 84, 120, 128, 272, 108,
  342, 160, 252, 220, 506, 192, 500, 312, 486, 336, 812, 240, 930]

theorem TL_eq : ∀ k < 32, Nat.totient (k ^ 2) = TL.getD k 0 := by
  decide +kernel

def witOK (n : ℕ) : Bool :=
  (List.range 32).any (fun k => decide (0 < k) && decide (k * k < n) &&
    decide (n - k * k - 1 < 737) && decide (TL.getD k 0 + PL.getD (n - k * k - 1) 0 < 10000) &&
    isPB (TL.getD k 0 + PL.getD (n - k * k - 1) 0))

theorem allOK : (List.range' 101 900).all witOK = true := by
  decide +kernel

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a236548_R1.H1 := by
  unfold OMA.R_oeis_a236548_R1.H1
  intro n h1 h2
  have hw := List.all_eq_true.mp OMA.AuxStep.allOK n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  unfold OMA.AuxStep.witOK at hw
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨k, hk, ⟨⟨⟨⟨hk0, hkn⟩, hidx⟩, hlt⟩, hp⟩⟩ := hw
  unfold OMA.S_oeis_a236548.a
  have hfin : {k : ℕ | 0 < k ∧ k ^ 2 < n ∧
      (Nat.totient (k ^ 2) + Nat.nth Nat.Prime (n - k ^ 2 - 1)).Prime}.Finite := by
    apply (Set.finite_Iio n).subset
    intro x hx
    obtain ⟨_, hx2, _⟩ := hx
    show x < n
    exact lt_of_le_of_lt (Nat.le_self_pow (by norm_num) x) hx2
  apply (Set.ncard_pos hfin).mpr
  refine ⟨k, hk0, by rw [pow_two]; exact hkn, ?_⟩
  rw [OMA.AuxStep.TL_eq k hk, pow_two, OMA.AuxStep.nth_PL _ hidx]
  exact (OMA.AuxStep.isPB_iff _ hlt).mp hp
