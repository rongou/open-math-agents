import OMAReductions.R_Erdos865_erdos_865_variants_sos_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos865.erdos_865.variants.sos.lean (author @gityosnax)
-- The declarations below are copied verbatim from that merged proof, trimmed to the ones this step uses.

-- Namespaces opened by the sections below (some lose all their declarations to pruning).
namespace OMA.CT
end OMA.CT
namespace OMA.Four
end OMA.Four
namespace OMA.GSrcLean
end OMA.GSrcLean
namespace OMA.Residue
end OMA.Residue
namespace OMA.TheoremG
end OMA.TheoremG

-- from module LemmaD
section
namespace OMA.Residue
open Finset
open scoped Classical
noncomputable section
def evenV (x : ℤ) : Prop := ∃ i : ℕ, ∃ m : ℤ, m % 2 = 1 ∧ x = 4 ^ i * m
def oddV (x : ℤ) : Prop := ∃ i : ℕ, ∃ m : ℤ, m % 2 = 1 ∧ x = 2 * (4 ^ i * m)
def ev (J : ℕ) (x : ℤ) : Prop := ∃ i : ℕ, 2 * i < J ∧ ∃ m : ℤ, m % 2 = 1 ∧ x = 4 ^ i * m
def od (J : ℕ) (x : ℤ) : Prop := ∃ i : ℕ, 2 * i + 1 < J ∧ ∃ m : ℤ, m % 2 = 1 ∧ x = 2 * (4 ^ i * m)
def NE (D : Finset ℤ) (J : ℕ) : ℕ :=
  ((range (2 ^ J)).filter (fun y : ℕ => ∀ d ∈ D, ev J ((y : ℤ) + d))).card
def NO (D : Finset ℤ) (J : ℕ) : ℕ :=
  ((range (2 ^ J)).filter (fun y : ℕ => ∀ d ∈ D, od J ((y : ℤ) + d))).card
def sub (D : Finset ℤ) (b : ℤ) : Finset ℤ :=
  (D.filter (fun d => (d + b) % 2 = 0)).image (fun d => (d + b) / 2)
theorem ev_odd {J : ℕ} {x : ℤ} (h : x % 2 = 1) : ev (J+1) x :=
  ⟨0, by omega, x, h, by simp⟩
theorem ev_double {J : ℕ} {z : ℤ} (h : od J z) : ev (J+1) (2*z) := by
  obtain ⟨i, hi, m, hm, rfl⟩ := h
  exact ⟨i+1, by omega, m, hm, by ring⟩
theorem od_double {J : ℕ} {z : ℤ} (h : ev J z) : od (J+1) (2*z) := by
  obtain ⟨i, hi, m, hm, rfl⟩ := h
  exact ⟨i, by omega, m, hm, rfl⟩
theorem evenV_of_ev {J : ℕ} {x : ℤ} (h : ev J x) : evenV x := by
  obtain ⟨i, -, m, hm, rfl⟩ := h
  exact ⟨i, m, hm, rfl⟩
theorem evenV_odd {x : ℤ} (h : x % 2 = 1) : evenV x := ⟨0, x, h, by simp⟩
theorem oddV_even {x : ℤ} (h : oddV x) : x % 2 = 0 := by
  obtain ⟨i, m, -, rfl⟩ := h
  generalize 4 ^ i * m = w
  omega
theorem not_oddV_odd {x : ℤ} (h : x % 2 = 1) : ¬ oddV x := fun ho => by
  have := oddV_even ho
  omega
theorem oddV_half {z : ℤ} (h : evenV (2*z)) : oddV z := by
  obtain ⟨i, m, hm, he⟩ := h
  cases i with
  | zero => simp at he; omega
  | succ i =>
    refine ⟨i, m, hm, ?_⟩
    rw [pow_succ] at he
    linarith
theorem evenV_half {z : ℤ} (h : oddV (2*z)) : evenV z := by
  obtain ⟨i, m, hm, he⟩ := h
  exact ⟨i, m, hm, by linarith⟩
theorem evenV_double {z : ℤ} (h : oddV z) : evenV (2*z) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  exact ⟨i+1, m, hm, by ring⟩
theorem oddV_double {z : ℤ} (h : evenV z) : oddV (2*z) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  exact ⟨i, m, hm, rfl⟩
theorem oddV_two : oddV 2 := ⟨0, 1, by norm_num, by norm_num⟩
theorem ev_lift {J : ℕ} {x : ℤ} (h : ev J x) (c : ℤ) : ev J (x + 2 ^ J * c) := by
  obtain ⟨i, hi, m, hm, rfl⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, J = 2 * i + 1 + k := ⟨J - 2 * i - 1, by omega⟩
  refine ⟨i, hi, m + 2 * (2 ^ k * c), ?_, ?_⟩
  · generalize 2 ^ k * c = w
    omega
  · have e : (2:ℤ) ^ (2 * i + 1 + k) = 4 ^ i * 2 * 2 ^ k := by
      rw [pow_add, pow_add, pow_mul]; norm_num
    rw [e]; ring
theorem mem_sub {D : Finset ℤ} {b e : ℤ} :
    e ∈ sub D b ↔ ∃ d ∈ D, (d + b) % 2 = 0 ∧ (d + b) / 2 = e := by
  unfold sub
  simp only [mem_image, mem_filter, and_assoc]
theorem card_sub (D : Finset ℤ) (b : ℤ) :
    (sub D b).card = (D.filter (fun d => (d + b) % 2 = 0)).card := by
  apply card_image_of_injOn
  intro x hx y hy hxy
  rw [mem_coe, mem_filter] at hx hy
  simp only at hxy
  omega
theorem card_sub_add (D : Finset ℤ) : (sub D 0).card + (sub D 1).card = D.card := by
  rw [card_sub, card_sub, ← card_filter_add_card_filter_not (s := D) (fun d : ℤ => (d + 0) % 2 = 0)]
  congr 1
  exact congrArg card (filter_congr (fun x _ => by omega))
theorem card_sub_all {D : Finset ℤ} {b : ℤ} (hall : ∀ d ∈ D, (d + b) % 2 = 0) :
    (sub D b).card = D.card := by
  rw [card_sub, filter_true_of_mem hall]
theorem lift_ev {D : Finset ℤ} {J : ℕ} {b y : ℤ}
    (h : ∀ e ∈ sub D b, od J (y + e)) : ∀ d ∈ D, ev (J+1) (2*y + b + d) := by
  intro d hd
  by_cases hp : (d + b) % 2 = 0
  · have he : (d + b) / 2 ∈ sub D b := mem_sub.mpr ⟨d, hd, hp, rfl⟩
    have := ev_double (h _ he)
    rwa [show 2 * (y + (d + b) / 2) = 2*y + b + d by omega] at this
  · exact ev_odd (by omega)
theorem lift_od {D : Finset ℤ} {J : ℕ} {b y : ℤ} (hall : ∀ d ∈ D, (d + b) % 2 = 0)
    (h : ∀ e ∈ sub D b, ev J (y + e)) : ∀ d ∈ D, od (J+1) (2*y + b + d) := by
  intro d hd
  have hp := hall d hd
  have he : (d + b) / 2 ∈ sub D b := mem_sub.mpr ⟨d, hd, hp, rfl⟩
  have := od_double (h _ he)
  rwa [show 2 * (y + (d + b) / 2) = 2*y + b + d by omega] at this
theorem NE_succ (D : Finset ℤ) (J : ℕ) : NO (sub D 0) J + NO (sub D 1) J ≤ NE D (J+1) := by
  unfold NO NE
  set T := (range (2 ^ (J+1))).filter (fun y : ℕ => ∀ d ∈ D, ev (J+1) ((y : ℤ) + d))
  have h0 : ((range (2 ^ J)).filter (fun y : ℕ => ∀ e ∈ sub D 0, od J ((y : ℤ) + e))).card ≤
      (T.filter (fun x => x % 2 = 0)).card := by
    apply card_le_card_of_injOn (fun y => 2 * y)
    · intro y hy
      rw [mem_coe, mem_filter, mem_range] at hy
      rw [mem_coe, mem_filter, mem_filter, mem_range]
      simp only
      refine ⟨⟨by rw [pow_succ]; omega, ?_⟩, by omega⟩
      have := lift_ev (b := 0) (y := (y : ℤ)) hy.2
      intro d hd
      have e : (((2 * y : ℕ)) : ℤ) + d = 2 * (y : ℤ) + 0 + d := by push_cast; ring
      rw [e]; exact this d hd
    · intro a _ b _ hab
      simp only at hab
      omega
  have h1 : ((range (2 ^ J)).filter (fun y : ℕ => ∀ e ∈ sub D 1, od J ((y : ℤ) + e))).card ≤
      (T.filter (fun x => ¬ x % 2 = 0)).card := by
    apply card_le_card_of_injOn (fun y => 2 * y + 1)
    · intro y hy
      rw [mem_coe, mem_filter, mem_range] at hy
      rw [mem_coe, mem_filter, mem_filter, mem_range]
      simp only
      refine ⟨⟨by rw [pow_succ]; omega, ?_⟩, by omega⟩
      have := lift_ev (b := 1) (y := (y : ℤ)) hy.2
      intro d hd
      have e : (((2 * y + 1 : ℕ)) : ℤ) + d = 2 * (y : ℤ) + 1 + d := by push_cast; ring
      rw [e]; exact this d hd
    · intro a _ b _ hab
      simp only at hab
      omega
  have hs := card_filter_add_card_filter_not (s := T) (fun x : ℕ => x % 2 = 0)
  omega
theorem NO_succ (D : Finset ℤ) (J : ℕ) {b : ℤ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hall : ∀ d ∈ D, (d + b) % 2 = 0) : NE (sub D b) J ≤ NO D (J+1) := by
  unfold NO NE
  apply card_le_card_of_injOn (fun y => 2 * y + b.toNat)
  · intro y hy
    rw [mem_coe, mem_filter, mem_range] at hy
    rw [mem_coe, mem_filter, mem_range]
    simp only
    refine ⟨by rw [pow_succ]; omega, ?_⟩
    have := lift_od (y := (y : ℤ)) hall hy.2
    intro d hd
    have e : (((2 * y + b.toNat : ℕ)) : ℤ) + d = 2 * (y : ℤ) + b + d := by
      push_cast; rw [Int.toNat_of_nonneg hb0]
    rw [e]; exact this d hd
  · intro a _ c _ hac
    simp only at hac
    omega
theorem NO_empty (J : ℕ) : NO ∅ J = 2 ^ J := by
  unfold NO
  simp
theorem odd_sub {D : Finset ℤ} {y : ℤ} (h : ∀ d ∈ D, evenV (y + d)) :
    ∀ e ∈ sub D (y % 2), oddV (y / 2 + e) := by
  intro e he
  obtain ⟨d, hd, hp, rfl⟩ := mem_sub.mp he
  have key : y + d = 2 * (y / 2 + (d + y % 2) / 2) := by omega
  have := h d hd
  rw [key] at this
  exact oddV_half this
theorem even_sub {D : Finset ℤ} {y : ℤ} (h : ∀ d ∈ D, oddV (y + d)) :
    (∀ d ∈ D, (d + y % 2) % 2 = 0) ∧ ∀ e ∈ sub D (y % 2), evenV (y / 2 + e) := by
  constructor
  · intro d hd
    have := oddV_even (h d hd)
    omega
  · intro e he
    obtain ⟨d, hd, hp, rfl⟩ := mem_sub.mp he
    have key : y + d = 2 * (y / 2 + (d + y % 2) / 2) := by omega
    have := h d hd
    rw [key] at this
    exact evenV_half this
theorem singleton_odd {B : Finset ℤ} (h : B.card = 1) : ∃ y, ∀ e ∈ B, oddV (y + e) := by
  obtain ⟨e0, rfl⟩ := card_eq_one.mp h
  refine ⟨2 - e0, fun e he => ?_⟩
  rw [mem_singleton] at he
  subst he
  simpa using oddV_two
theorem two_le_card {B : Finset ℤ} (hB : B.Nonempty) (h : ¬ ∃ y, ∀ e ∈ B, oddV (y + e)) :
    2 ≤ B.card := by
  have := hB.card_pos
  by_contra hc
  exact h (singleton_odd (by omega))
theorem two_le_pow {a : ℕ} (ha : 1 ≤ a) : 2 ≤ 2 ^ a :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
theorem four_le_pow {a : ℕ} (ha : 2 ≤ a) : 4 ≤ 2 ^ a :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
theorem arith_one {n P N x : ℕ} (hn : 1 ≤ n) (hN : P + x ≤ N) (h1 : n = 1 → 2*P ≤ 6*x + 4) :
    8*P ≤ 3*2^n*N + 2*n*2^n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have := h1 rfl
    norm_num
    omega
  · have h4 := four_le_pow h
    have hm := Nat.mul_le_mul_right N h4
    have e : 3 * 2^n * N = 3 * (2^n * N) := by ring
    rw [e]
    omega
theorem arith_two {a b P x z N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : x + z ≤ N)
    (h1 : 2*P ≤ 3*2^a*x + 2*a*2^a) (h2 : 2*P ≤ 3*2^b*z + 2*b*2^b) :
    8*P ≤ 3*2^(a+b)*N + 2*(a+b)*2^(a+b) := by
  have hA := two_le_pow ha
  have hB := two_le_pow hb
  rw [pow_add]
  set A := 2^a
  set B := 2^b
  have g1 := Nat.mul_le_mul_right B h1
  have g2 := Nat.mul_le_mul_right A h2
  have g3 := Nat.mul_le_mul_left (3*A*B) hN
  have g4 := Nat.mul_le_mul_left (2*P) hA
  have g5 := Nat.mul_le_mul_left (2*P) hB
  nlinarith [g1, g2, g3, g4, g5]
theorem arith_three {a b P x N : ℕ} (hb : 2 ≤ b) (hN : x ≤ N)
    (h1 : 2*P ≤ 3*2^a*x + 2*a*2^a) :
    8*P ≤ 3*2^(a+b)*N + 2*(a+b)*2^(a+b) := by
  have hB := four_le_pow hb
  rw [pow_add]
  set A := 2^a
  set B := 2^b
  have g1 := Nat.mul_le_mul_right B h1
  have g3 := Nat.mul_le_mul_left (3*A*B) hN
  have g4 := Nat.mul_le_mul_left (2*P) hB
  have g6 : 0 ≤ b*A*B := Nat.zero_le _
  nlinarith [g1, g3, g4, g6]
theorem stepE {D A B : Finset ℤ} {J : ℕ} (hD : D.Nonempty)
    (hsum : NO A J + NO B J ≤ NE D (J+1)) (hc : A.card + B.card = D.card)
    (hA : ∃ y, ∀ e ∈ A, oddV (y + e))
    (ihA : A.Nonempty → (∃ y, ∀ e ∈ A, oddV (y + e)) →
      2 * 2^J ≤ 3 * 2^A.card * NO A J + 2 * A.card * 2^A.card)
    (ihB : B.Nonempty → (∃ y, ∀ e ∈ B, oddV (y + e)) →
      2 * 2^J ≤ 3 * 2^B.card * NO B J + 2 * B.card * 2^B.card) :
    4 * 2^(J+1) ≤ 3 * 2^D.card * NE D (J+1) + 2 * D.card * 2^D.card := by
  have hn := hD.card_pos
  rw [pow_succ, show 4 * (2^J * 2) = 8 * 2^J by ring]
  rcases A.eq_empty_or_nonempty with hAe | hAn
  · 
    subst hAe
    rw [NO_empty] at hsum
    simp only [card_empty, zero_add] at hc
    have hBn : B.Nonempty := card_pos.mp (by omega)
    exact arith_one hn hsum (fun h1 => by
      have := ihB hBn (singleton_odd (by omega))
      rw [hc, h1] at this
      norm_num at this
      omega)
  rcases B.eq_empty_or_nonempty with hBe | hBn
  · 
    subst hBe
    rw [NO_empty] at hsum
    simp only [card_empty, add_zero] at hc
    exact arith_one (x := NO A J) hn (by omega) (fun h1 => by
      have := ihA hAn hA
      rw [hc, h1] at this
      norm_num at this
      omega)
  
  have ha := hAn.card_pos
  have hb := hBn.card_pos
  have h1 := ihA hAn hA
  rw [← hc]
  by_cases hBo : ∃ y, ∀ e ∈ B, oddV (y + e)
  · exact arith_two ha hb hsum h1 (ihB hBn hBo)
  · exact arith_three (two_le_card hBn hBo) (by omega) h1
theorem stepO {D C : Finset ℤ} {J : ℕ} (hle : NE C J ≤ NO D (J+1)) (hc : C.card = D.card)
    (hC : C.Nonempty) (hev : ∃ y, ∀ e ∈ C, evenV (y + e))
    (ihC : C.Nonempty → (∃ y, ∀ e ∈ C, evenV (y + e)) →
      4 * 2^J ≤ 3 * 2^C.card * NE C J + 2 * C.card * 2^C.card) :
    2 * 2^(J+1) ≤ 3 * 2^D.card * NO D (J+1) + 2 * D.card * 2^D.card := by
  have h := ihC hC hev
  rw [hc] at h
  have hm := Nat.mul_le_mul_left (3 * 2^D.card) hle
  rw [pow_succ]
  nlinarith [h, hm]
theorem lemmaD_core (J : ℕ) : ∀ D : Finset ℤ, D.Nonempty →
    ((∃ y, ∀ d ∈ D, evenV (y + d)) →
      4 * 2^J ≤ 3 * 2^D.card * NE D J + 2 * D.card * 2^D.card) ∧
    ((∃ y, ∀ d ∈ D, oddV (y + d)) →
      2 * 2^J ≤ 3 * 2^D.card * NO D J + 2 * D.card * 2^D.card) := by
  induction J with
  | zero =>
    intro D hD
    have h1 := hD.card_pos
    have h2 := two_le_pow h1
    have h3 := Nat.mul_le_mul h1 h2
    have e : 2 * D.card * 2 ^ D.card = 2 * (D.card * 2 ^ D.card) := by ring
    constructor <;> intro _ <;> rw [e] <;> simp only [pow_zero] <;> omega
  | succ J ih =>
    intro D hD
    have hc := card_sub_add D
    have hsum := NE_succ D J
    constructor
    · rintro ⟨y, hy⟩
      have hodd := odd_sub hy
      rcases Int.emod_two_eq_zero_or_one y with h | h
      · rw [h] at hodd
        exact stepE hD hsum hc ⟨_, hodd⟩ (fun hn => (ih _ hn).2) (fun hn => (ih _ hn).2)
      · rw [h] at hodd
        exact stepE (A := sub D 1) (B := sub D 0) hD (by omega) (by omega) ⟨_, hodd⟩ (fun hn => (ih _ hn).2)
          (fun hn => (ih _ hn).2)
    · rintro ⟨y, hy⟩
      obtain ⟨hall, hev⟩ := even_sub hy
      have hb0 : 0 ≤ y % 2 := Int.emod_nonneg _ (by norm_num)
      have hb1 : y % 2 ≤ 1 := by omega
      have hcard := card_sub_all hall
      exact stepO (NO_succ D J hb0 hb1 hall) hcard (card_pos.mp (by rw [hcard]; exact hD.card_pos))
        ⟨_, hev⟩ (fun hn => (ih _ hn).1)
theorem lemmaD (D : Finset ℤ) (hD : D.Nonempty) (h : ∃ y, ∀ d ∈ D, evenV (y + d)) (J : ℕ) :
    4 * 2^J ≤ 3 * 2^D.card * NE D J + 2 * D.card * 2^D.card :=
  (lemmaD_core J D hD).1 h
theorem certified_class {D : Finset ℤ} {J : ℕ} {c : ℤ} (hc : ∀ d ∈ D, ev J (c + d)) (q : ℤ) :
    ∀ d ∈ D, evenV (c + 2 ^ J * q + d) := by
  intro d hd
  have := ev_lift (hc d hd) q
  rw [show c + 2 ^ J * q + d = c + d + 2 ^ J * q by ring]
  exact evenV_of_ev this
end
end OMA.Residue
end

-- from module OMAReductions.R_Erdos865_erdos_865_variants_sos_R1
section
namespace OMA.R_Erdos865_erdos_865_variants_sos_R1
open Filter Asymptotics Finset Erdos865
def H1 : Prop :=
  ∃ C > 0, ∀ᶠ (N : ℕ) in atTop,
    ∀ A ⊆ Icc 1 N, A.card ≥ (5 / 8 : ℝ) * N + C →
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    a + b ∈ A ∧ a + c ∈ A ∧ b + c ∈ A
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ (N : ℕ) in atTop,
    ∀ A ⊆ Icc 1 N,
      ((1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r) + ε) * N ≤ A.card →
      ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A
lemma layer_sum_false {N x y r s : ℕ} (hx1 : x * 4 ^ r ≤ N) (hx2 : N < x * (2 * 4 ^ r))
    (hy1 : y * 4 ^ r ≤ N) (hy2 : N < y * (2 * 4 ^ r))
    (hs1 : (x + y) * 4 ^ s ≤ N) (hs2 : N < (x + y) * (2 * 4 ^ s)) : False := by
  rcases le_or_gt r s with hrs | hrs
  · have hP : 4 ^ r ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hrs
    have h1 : (x + y) * 4 ^ r ≤ (x + y) * 4 ^ s := Nat.mul_le_mul_left _ hP
    nlinarith
  · have hP : 4 ^ (s + 1) ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) hrs
    have h1 : (x + y) * 4 ^ (s + 1) ≤ (x + y) * 4 ^ r := Nat.mul_le_mul_left _ hP
    rw [pow_succ] at h1
    nlinarith
lemma layer_unique {N x r s : ℕ} (hrs : r < s) (hr2 : N < x * (2 * 4 ^ r))
    (hs1 : x * 4 ^ s ≤ N) : False := by
  have hP : 4 ^ (r + 1) ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hrs
  have h1 : x * 4 ^ (r + 1) ≤ x * 4 ^ s := Nat.mul_le_mul_left _ hP
  rw [pow_succ] at h1
  nlinarith
lemma layer_card (N r : ℕ) :
    (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ r * N - 1 ≤ ((N / 4 ^ r - N / (2 * 4 ^ r) : ℕ) : ℝ) := by
  have hD : 0 < 4 ^ r := by positivity
  have hDr : (0 : ℝ) < (4 : ℝ) ^ r := by positivity
  have h2 : N / (2 * 4 ^ r) = N / 4 ^ r / 2 := by
    rw [mul_comm, Nat.div_div_eq_div_mul]
  have h3 : N < 4 ^ r * (N / 4 ^ r + 1) := Nat.lt_mul_div_succ N hD
  have h3r : (N : ℝ) < (4 : ℝ) ^ r * ((N / 4 ^ r : ℕ) + 1) := by exact_mod_cast h3
  have h4 : (N : ℝ) / (4 : ℝ) ^ r < ((N / 4 ^ r : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hDr]; linarith
  have h5 : N / 4 ^ r / 2 ≤ N / 4 ^ r := Nat.div_le_self _ _
  have h6 : ((N / 4 ^ r / 2 : ℕ) : ℝ) ≤ ((N / 4 ^ r : ℕ) : ℝ) / 2 := Nat.cast_div_le
  rw [h2, Nat.cast_sub h5]
  have h7 : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ r * N = (N : ℝ) / (4 : ℝ) ^ r / 2 := by
    rw [one_div_pow]; field_simp
  rw [h7]
  linarith
lemma exists_free (N j : ℕ) :
    ∃ A ⊆ Icc 1 N, (∀ S ⊆ A, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A) → S.card ≤ j + 1) ∧
      (1 / 2 : ℝ) * (∑ r ∈ range (j + 1), (1 / 4 : ℝ) ^ r) * N - (j + 1) ≤ A.card := by
  classical
  have hmem : ∀ x, x ∈ (range (j + 1)).biUnion (fun r => Ioc (N / (2 * 4 ^ r)) (N / 4 ^ r)) ↔
      ∃ r, r < j + 1 ∧ N < x * (2 * 4 ^ r) ∧ x * 4 ^ r ≤ N := by
    intro x
    simp only [mem_biUnion, mem_range, mem_Ioc]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      exact ⟨r, hr, (Nat.div_lt_iff_lt_mul (by positivity)).mp h1,
        (Nat.le_div_iff_mul_le (by positivity)).mp h2⟩
    · rintro ⟨r, hr, h1, h2⟩
      exact ⟨r, hr, (Nat.div_lt_iff_lt_mul (by positivity)).mpr h1,
        (Nat.le_div_iff_mul_le (by positivity)).mpr h2⟩
  refine ⟨(range (j + 1)).biUnion (fun r => Ioc (N / (2 * 4 ^ r)) (N / 4 ^ r)), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, -, h1, h2⟩ := (hmem x).mp hx
    have hD : 0 < 4 ^ r := by positivity
    rw [mem_Icc]
    constructor
    · rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0; simp at h1
      · exact h0
    · nlinarith
  · intro S hS hsum
    by_contra hcard
    have hcard' : (range (j + 1)).card < S.card := by
      rw [card_range]; omega
    have hex : ∀ x ∈ S, ∃ r, r < j + 1 ∧ N < x * (2 * 4 ^ r) ∧ x * 4 ^ r ≤ N :=
      fun x hx => (hmem x).mp (hS hx)
    choose! g hg using hex
    have hmaps : ∀ x ∈ S, g x ∈ range (j + 1) := fun x hx => mem_range.mpr (hg x hx).1
    obtain ⟨x, hx, y, hy, hxy, hgxy⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard' hmaps
    obtain ⟨s, -, hs2, hs1⟩ := (hmem (x + y)).mp (hsum x hx y hy hxy)
    have hx' := hg x hx
    have hy' := hg y hy
    rw [← hgxy] at hy'
    exact layer_sum_false hx'.2.2 hx'.2.1 hy'.2.2 hy'.2.1 hs1 hs2
  · have hdisj : ∀ r ∈ range (j + 1), ∀ s ∈ range (j + 1), r ≠ s →
        Disjoint (Ioc (N / (2 * 4 ^ r)) (N / 4 ^ r)) (Ioc (N / (2 * 4 ^ s)) (N / 4 ^ s)) := by
      intro r _ s _ hrs
      rw [Finset.disjoint_left]
      intro x hxr hxs
      rw [mem_Ioc] at hxr hxs
      have hr2 := (Nat.div_lt_iff_lt_mul (by positivity)).mp hxr.1
      have hr1 := (Nat.le_div_iff_mul_le (by positivity)).mp hxr.2
      have hs2 := (Nat.div_lt_iff_lt_mul (by positivity)).mp hxs.1
      have hs1 := (Nat.le_div_iff_mul_le (by positivity)).mp hxs.2
      rcases Nat.lt_or_gt_of_ne hrs with h | h
      · exact layer_unique h hr2 hs1
      · exact layer_unique h hs2 hr1
    rw [card_biUnion hdisj]
    simp only [Nat.card_Ioc]
    rw [Nat.cast_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    have hsum : ∑ r ∈ range (j + 1), ((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ r * N) - 1) ≤
        ∑ r ∈ range (j + 1), ((N / 4 ^ r - N / (2 * 4 ^ r) : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      have := layer_card N r
      linarith
    rw [Finset.sum_sub_distrib] at hsum
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at hsum
    push_cast at hsum ⊢
    linarith
lemma f_lower (N j : ℕ) :
    (1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 j, (1 / 4 : ℝ) ^ r) * N - (j + 1) ≤ (f N (j + 2) : ℝ) := by
  obtain ⟨A, hA, hfree, hcard⟩ := exists_free N j
  have hne : {m | ∀ A ⊆ Icc 1 N, A.card ≥ m →
      ∃ S ⊆ A, S.card = j + 2 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A}.Nonempty := by
    refine ⟨N + 1, ?_⟩
    intro B hB hcardB
    have := card_le_card hB
    rw [Nat.card_Icc] at this
    omega
  have hmem := Nat.sInf_mem hne
  have hlt : A.card < f N (j + 2) := by
    by_contra hle
    obtain ⟨S, hS, hSc, hSs⟩ := hmem A hA (not_lt.mp hle)
    have := hfree S hS hSs
    omega
  have hsumeq : ∑ r ∈ range (j + 1), (1 / 4 : ℝ) ^ r = 1 + ∑ r ∈ Icc 1 j, (1 / 4 : ℝ) ^ r := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun r => (1 / 4 : ℝ) ^ r) 0 j 1]
    rfl
  rw [← hsumeq]
  have : (A.card : ℝ) ≤ (f N (j + 2) : ℝ) := by exact_mod_cast hlt.le
  linarith
lemma f_upper (N k : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ A ⊆ Icc 1 N, t ≤ (A.card : ℝ) →
      ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A) :
    (f N k : ℝ) ≤ t + 1 := by
  have hle : f N k ≤ ⌈t⌉₊ := by
    apply Nat.sInf_le
    intro A hA hcard
    exact h A hA ((Nat.ceil_le.mp hcard))
  have h1 : (f N k : ℝ) ≤ (⌈t⌉₊ : ℝ) := by exact_mod_cast hle
  have h2 := Nat.ceil_lt_add_one ht
  linarith
lemma equiv_of_bounds (g : ℕ → ℕ) (c K : ℝ) (hc : 0 < c)
    (hlow : ∀ N : ℕ, c * N - K ≤ (g N : ℝ))
    (hup : ∀ ε : ℝ, 0 < ε → ∃ K' : ℝ, ∀ᶠ (N : ℕ) in atTop, (g N : ℝ) ≤ (c + ε) * N + K') :
    (fun N ↦ (g N : ℝ)) ~[atTop] (fun N ↦ c * N) := by
  rw [IsEquivalent, isLittleO_iff]
  intro δ hδ
  obtain ⟨K', hK'⟩ := hup (δ * c / 2) (by positivity)
  have hev : ∀ᶠ (N : ℕ) in atTop, (2 * (|K| + |K'|) / (δ * c) : ℝ) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hK', hev] with N hN1 hN2
  have hδc : 0 < δ * c := by positivity
  have hN3 : 2 * (|K| + |K'|) ≤ δ * c * N := by
    rw [div_le_iff₀ hδc] at hN2; linarith
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlow' := hlow N
  have hKa := le_abs_self K
  have hKb := le_abs_self K'
  have hKc := abs_nonneg K
  have hKd := abs_nonneg K'
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c * N), abs_le]
  constructor <;> nlinarith
theorem main : H1 → H2 → type_of% @Erdos865.erdos_865.variants.sos := by
  intro h1 h2 k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hjj : j + 2 - 2 = j := by omega
  rw [hjj]
  have hsnn : (0 : ℝ) ≤ ∑ r ∈ Icc 1 j, (1 / 4 : ℝ) ^ r :=
    Finset.sum_nonneg (fun r _ => by positivity)
  have hc : (0 : ℝ) < (1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 j, (1 / 4 : ℝ) ^ r) := by positivity
  refine equiv_of_bounds (fun N => f N (j + 2)) _ (j + 1) hc (fun N => f_lower N j) ?_
  intro ε hε
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · 
      refine ⟨3, Filter.Eventually.of_forall (fun N => ?_)⟩
      have hup := f_upper N 2 ((N : ℝ) / 2 + 2) (by positivity) (by
        intro A hA hcard
        have hA' : A ⊆ Icc 1 (2 * ((N + 1) / 2)) :=
          hA.trans (Icc_subset_Icc_right (by omega))
        have hc2 : A.card ≥ (N + 1) / 2 + 2 := by
          have h3 : ((N : ℝ) + 4) / 2 ≤ (A.card : ℝ) := by linarith
          have h4 : (N + 4 : ℝ) ≤ 2 * (A.card : ℝ) := by linarith
          have h5 : N + 4 ≤ 2 * A.card := by exact_mod_cast h4
          omega
        obtain ⟨a, ha, b, hb, hab, habA⟩ := erdos_865.variants.k2 ((N + 1) / 2) A hA' hc2
        refine ⟨{a, b}, ?_, card_pair hab, ?_⟩
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro x hx y hy hxy
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            first
              | exact absurd rfl hxy
              | assumption
              | (rw [add_comm]; assumption))
      have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      simp only [Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), sum_empty, add_zero]
      nlinarith
    · 
      obtain ⟨C, hC, hev⟩ := h1
      refine ⟨C + 1, ?_⟩
      filter_upwards [hev] with N hN
      have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hup := f_upper N 3 ((5 / 8 : ℝ) * N + C) (by positivity) (by
        intro A hA hcard
        obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc, h4, h5, h6⟩ := hN A hA hcard
        refine ⟨{a, b, c}, ?_, card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩, ?_⟩
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · intro x hx y hy hxy
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first
              | exact absurd rfl hxy
              | assumption
              | (rw [add_comm]; assumption))
      simp only [Icc_self, sum_singleton, pow_one]
      nlinarith
  · 
    refine ⟨1, ?_⟩
    filter_upwards [h2 (j + 2) (by omega) ε hε] with N hN
    rw [hjj] at hN
    have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hup := f_upper N (j + 2)
      (((1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 j, (1 / 4 : ℝ) ^ r) + ε) * N) (by positivity) hN
    linarith
end OMA.R_Erdos865_erdos_865_variants_sos_R1
end

-- from module Base
section
namespace OMA.Cipollini
open Finset Filter
def PairSum (B : Finset ℕ) (n : ℕ) : Prop := ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x+y = n
noncomputable def collisions (m : ℕ) (B : Finset ℕ) : Finset ℕ := by
  classical
  exact (Ioo 0 m).filter fun r => PairSum B r ∧ PairSum B (m+r)
private theorem mem_coll {m r : ℕ} {B : Finset ℕ} : r ∈ collisions m B ↔
    (0 < r ∧ r < m) ∧ PairSum B r ∧ PairSum B (m+r) := by
  classical
  simp [collisions]
def Admissible (m : ℕ) (B : Finset ℕ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x+y ≠ m ∧ ∀ r ∈ B, x+y ≠ r ∧ x+y ≠ m+r
private theorem pair_mono {B D : Finset ℕ} (h : B ⊆ D) {n : ℕ} :
    PairSum B n → PairSum D n := by
  rintro ⟨x,hx,y,hy,hne,eq⟩
  exact ⟨x,h hx,y,h hy,hne,eq⟩
private theorem collisions_mono {B D : Finset ℕ} (h : B ⊆ D) (m : ℕ) :
    collisions m B ⊆ collisions m D := by
  intro r hr
  obtain ⟨hb,lo,hi⟩ := mem_coll.mp hr
  exact mem_coll.mpr ⟨hb,pair_mono h lo,pair_mono h hi⟩
private theorem adm_mono {B D : Finset ℕ} {m : ℕ} (h : B ⊆ D) (a : Admissible m D) :
    Admissible m B := by
  intro x hx y hy ne
  obtain ⟨hp,hs⟩ := a x (h hx) y (h hy) ne
  exact ⟨hp,fun r hr => hs r (h hr)⟩
private def reflect (m : ℕ) (B : Finset ℕ) := B.image (fun x => m-x)
private theorem reflect_range {B : Finset ℕ} {m : ℕ} (hb : B ⊆ Ioo 0 m) :
    reflect m B ⊆ Ioo 0 m := by
  intro x hx
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
  have := mem_Ioo.mp (hb hb')
  exact mem_Ioo.mpr ⟨by omega,by omega⟩
private theorem reflect_card {B : Finset ℕ} {m : ℕ} (hb : B ⊆ Ioo 0 m) :
    (reflect m B).card = B.card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  have := mem_Ioo.mp (hb hx)
  have := mem_Ioo.mp (hb hy)
  change m-x = m-y at eq
  omega
private theorem reflect_twice {B : Finset ℕ} {m : ℕ} (hb : B ⊆ Ioo 0 m) :
    reflect m (reflect m B) = B := by
  ext r
  constructor
  · intro hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_Ioo.mp (hb hy)
    rwa [show m-(m-y) = y by omega]
  · intro hr
    have := mem_Ioo.mp (hb hr)
    exact mem_image.mpr ⟨m-r,mem_image_of_mem _ hr,by omega⟩
private theorem reflect_adm {B : Finset ℕ} {m : ℕ} (hb : B ⊆ Ioo 0 m) (ad : Admissible m B) :
    Admissible m (reflect m B) := by
  intro x hx y hy hne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have bu := mem_Ioo.mp (hb hu)
  have bv := mem_Ioo.mp (hb hv)
  obtain ⟨pivot,sum⟩ := ad u hu v hv (by rintro rfl; exact hne rfl)
  refine ⟨by dsimp at *; omega,?_⟩
  intro r hr
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hr
  have bw := mem_Ioo.mp (hb hw)
  obtain ⟨low,high⟩ := sum w hw
  dsimp
  constructor <;> omega
private theorem reflect_pair {B : Finset ℕ} {m n : ℕ} (hb : B ⊆ Ioo 0 m) :
    PairSum B n → PairSum (reflect m B) (2*m-n) := by
  rintro ⟨x,hx,y,hy,ne,rfl⟩
  have := mem_Ioo.mp (hb hx)
  have := mem_Ioo.mp (hb hy)
  exact ⟨m-x,mem_image_of_mem _ hx,m-y,mem_image_of_mem _ hy,by omega,by omega⟩
private theorem reflect_collision {B : Finset ℕ} {m r : ℕ} (hb : B ⊆ Ioo 0 m)
    (h : r ∈ collisions m B) : m-r ∈ collisions m (reflect m B) := by
  obtain ⟨br,hlo,hhi⟩ := mem_coll.mp h
  have low := reflect_pair hb hhi
  have high := reflect_pair hb hlo
  exact mem_coll.mpr ⟨⟨by omega,by omega⟩,(by rwa [show 2*m-(m+r) = m-r by omega] at low),
    (by rwa [show 2*m-r = m+(m-r) by omega] at high)⟩
private theorem reflect_collisions {B : Finset ℕ} {m : ℕ} (hb : B ⊆ Ioo 0 m) :
    collisions m (reflect m B) = reflect m (collisions m B) := by
  ext r
  constructor
  · intro hr
    have br := (mem_coll.mp hr).1
    have h := reflect_collision (reflect_range hb) hr
    rw [reflect_twice hb] at h
    exact mem_image.mpr ⟨m-r,h,by omega⟩
  · intro hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact reflect_collision hb hx
private theorem union_four (A B C D : Finset ℕ) :
    A.card+B.card+C.card+D.card ≤ (A ∪ B ∪ C ∪ D).card+
      (A∩B).card+(A∩C).card+(A∩D).card+(B∩C).card+(B∩D).card+(C∩D).card := by
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A∪B) C
  have h3 := card_union_add_card_inter (A∪B∪C) D
  simp only [union_inter_distrib_right] at h2 h3
  have := card_union_le (A∩C) (B∩C)
  have := card_union_le (A∩D) (B∩D)
  have := card_union_le (A∩D ∪ B∩D) (C∩D)
  omega
private theorem atMostOne {S : Finset ℕ} (v : ℕ) (h : ∀ x ∈ S, x = v) : S.card ≤ 1 :=
  card_le_one.mpr (fun x hx y hy => (h x hx).trans (h y hy).symm)
private theorem atMostTwo {S : Finset ℕ} (v w : ℕ) (h : ∀ x ∈ S, x = v ∨ x = w) :
    S.card ≤ 2 :=
  (card_le_card (show S ⊆ {v,w} from fun x hx => by simpa using h x hx)).trans card_le_two
private theorem fourSets {m a b : ℕ} {B : Finset ℕ}
    (bound : B ⊆ Ioo 0 m) (ad : Admissible m B) (ha : a ∈ B) (hb : b ∈ B)
    (hab : a < b) (first : ∀ x ∈ B, a ≤ x) (second : ∀ x ∈ B, x ≠ a → b ≤ x)
    (low : a+b < m) (no : a+b ∉ collisions m B) : 4*B.card ≤ m+8 := by
  classical
  let R := reflect m B
  let T := (B.erase a).image (fun x => x-a)
  let flip (x : ℕ) := if x ≤ b then b-x else m+b-x
  let V := (B.erase b).image flip
  have aI := mem_Ioo.mp (bound ha)
  have bI := mem_Ioo.mp (bound hb)
  have rmem {z : ℕ} (hz : z ∈ R) : ∃ u ∈ B, z+u = m := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    have := mem_Ioo.mp (bound hu)
    exact ⟨u,hu,by omega⟩
  have tmem {z : ℕ} (hz : z ∈ T) : ∃ u ∈ B, u ≠ a ∧ z+a = u := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨ne,mem⟩ := mem_erase.mp hu
    exact ⟨u,mem,ne,Nat.sub_add_cancel (first u mem)⟩
  have fl (x : ℕ) (hx : x ∈ B) (ne : x ≠ b) :
      (0 < flip x ∧ flip x < m) ∧ (flip x+x=b ∨ flip x+x=m+b) := by
    have := mem_Ioo.mp (bound hx)
    unfold flip
    split <;> omega
  have vmem {z : ℕ} (hz : z ∈ V) : ∃ u ∈ B, u ≠ b ∧ (z+u=b ∨ z+u=m+b) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨ne,mem⟩ := mem_erase.mp hu
    exact ⟨u,mem,ne,(fl u mem ne).2⟩
  have tr : T ⊆ Ioo 0 m := by
    intro z hz
    obtain ⟨u,hu,ne,h⟩ := tmem hz
    have := mem_Ioo.mp (bound hu)
    exact mem_Ioo.mpr ⟨by omega,by omega⟩
  have vr : V ⊆ Ioo 0 m := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_Ioo.mpr (fl u (mem_erase.mp hu).2 (mem_erase.mp hu).1).1
  have tcard : T.card = B.card-1 := by
    rw [show T.card = (B.erase a).card from card_image_of_injOn (by
      intro u hu v hv eq
      have := first u (mem_erase.mp hu).2
      have := first v (mem_erase.mp hv).2
      change u-a = v-a at eq
      omega),card_erase_of_mem ha]
  have vcard : V.card = B.card-1 := by
    rw [show V.card = (B.erase b).card from card_image_of_injOn (by
      intro u hu v hv eq
      obtain ⟨nu,mu⟩ := mem_erase.mp hu
      obtain ⟨nv,mv⟩ := mem_erase.mp hv
      have := mem_Ioo.mp (bound mu)
      have := mem_Ioo.mp (bound mv)
      have := (fl u mu nu).2
      have := (fl v mv nv).2
      change flip u = flip v at eq
      omega),card_erase_of_mem hb]
  have br {z : ℕ} (hz : z ∈ B∩R) : z+z=m := by
    obtain ⟨hB,hR⟩ := mem_inter.mp hz
    obtain ⟨u,hu,eq⟩ := rmem hR
    by_cases ne : z = u
    · simpa [ne] using eq
    · exact ((ad z hB u hu ne).1 eq).elim
  have bt : (B∩T).card ≤ 1 := by
    apply atMostOne a
    intro z hz
    obtain ⟨hB,hT⟩ := mem_inter.mp hz
    obtain ⟨u,hu,_,eq⟩ := tmem hT
    by_contra ne
    exact ((ad z hB a ha ne).2 u hu).1 eq
  have bv : (B∩V).card ≤ 2 := by
    apply atMostTwo (b/2) ((m+b)/2)
    intro z hz
    obtain ⟨hB,hV⟩ := mem_inter.mp hz
    obtain ⟨u,hu,_,eq⟩ := vmem hV
    by_cases ne : z = u
    · omega
    · obtain ⟨n1,n2⟩ := (ad z hB u hu ne).2 b hb
      omega
  have rt : (R∩T).card ≤ 1 := by
    apply atMostOne (m-(m+a)/2)
    intro z hz
    obtain ⟨hR,hT⟩ := mem_inter.mp hz
    obtain ⟨u,hu,h1⟩ := rmem hR
    obtain ⟨v,hv,_,h2⟩ := tmem hT
    by_cases ne : u = v
    · omega
    · have h := ((ad u hu v hv ne).2 a ha).2
      omega
  have rv : (R∩V).card ≤ 1 := by
    apply atMostOne (m-b)
    intro z hz
    obtain ⟨hR,hV⟩ := mem_inter.mp hz
    obtain ⟨u,hu,h1⟩ := rmem hR
    obtain ⟨v,hv,_,h2⟩ := vmem hV
    by_cases ne : u = b
    · omega
    · obtain ⟨n1,n2⟩ := (ad u hu b hb ne).2 v hv
      omega
  have tv : (T∩V).card ≤ 2 := by
    apply atMostTwo (b-a) ((m+a+b)/2-a)
    intro z hz
    obtain ⟨hT,hV⟩ := mem_inter.mp hz
    obtain ⟨u,hu,nu,eq⟩ := tmem hT
    obtain ⟨v,hv,_,small|large⟩ := vmem hV
    · have := second u hu nu
      have := first v hv
      omega
    · by_cases ne : u = v
      · omega
      · exfalso
        exact no (mem_coll.mpr ⟨⟨by omega,low⟩,⟨a,ha,b,hb,hab.ne,rfl⟩,u,hu,v,hv,ne,by omega⟩)
  have whole : B ∪ R ∪ T ∪ V ⊆ Ioo 0 m :=
    union_subset (union_subset (union_subset bound (reflect_range bound)) tr) vr
  have capacity := card_le_card whole
  rw [Nat.card_Ioo] at capacity
  have count := union_four B R T V
  have rc : R.card = B.card := reflect_card bound
  have bc := card_pos.mpr (show B.Nonempty from ⟨a,ha⟩)
  by_cases even : m%2=0
  · have mids : (B∩R).card ≤ 1 := atMostOne (m/2) (fun _ hz => by have := br hz; omega)
    omega
  · have empty : B∩R = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ hz => by have := br hz; omega)
    rw [empty,card_empty] at count
    omega
private theorem deletion {m a b : ℕ} {B : Finset ℕ} (hab : a < b)
    (second : ∀ x ∈ B, x ≠ a → b ≤ x) (hit : a+b ∈ collisions m B) :
    (collisions m (B.erase a)).card < (collisions m B).card := by
  have lost : a+b ∉ collisions m (B.erase a) := by
    intro h
    obtain ⟨x,hx,y,hy,_,sum⟩ := (mem_coll.mp h).2.1
    have := second x (mem_erase.mp hx).2 (mem_erase.mp hx).1
    have := second y (mem_erase.mp hy).2 (mem_erase.mp hy).1
    omega
  apply card_lt_card
  exact (ssubset_iff_of_subset (collisions_mono (erase_subset _ _) m)).mpr ⟨_,hit,lost⟩
theorem foldedAdditive (m : ℕ) (B : Finset ℕ) (bound : B ⊆ Ioo 0 m)
    (ad : Admissible m B) : 4*B.card ≤ m+8+4*(collisions m B).card := by
  classical
  generalize hn : B.card = n
  induction n using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases tiny : n ≤ 1
    · omega
    have oriented (D : Finset ℕ) (hd : D.card = n) (bounds : D ⊆ Ioo 0 m)
        (adm : Admissible m D) (lo : ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ x+y < m) :
        4*n ≤ m+8+4*(collisions m D).card := by
      obtain ⟨x,hx,y,hy,ne,xy⟩ := lo
      let nonempty : D.Nonempty := ⟨x,hx⟩
      let a := D.min' nonempty
      have ha : a ∈ D := min'_mem _ _
      have first (z : ℕ) (hz : z ∈ D) : a ≤ z := min'_le _ _ hz
      have others : (D.erase a).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem ha]; omega
      let b := (D.erase a).min' others
      obtain ⟨ba,hb⟩ : b ≠ a ∧ b ∈ D := mem_erase.mp (min'_mem _ others)
      have hab : a < b := lt_of_le_of_ne (first b hb) ba.symm
      have second (z : ℕ) (hz : z ∈ D) (ne : z ≠ a) : b ≤ z :=
        min'_le _ _ (mem_erase.mpr ⟨ne,hz⟩)
      have low : a+b < m := by
        by_cases h : x = a
        · have := second y hy (by omega)
          omega
        · have := second x hx h
          have := first y hy
          omega
      by_cases coll : a+b ∈ collisions m D
      · have decr := deletion hab second coll
        have size := card_erase_of_mem ha
        have h := ih (D.erase a).card (by omega) (D.erase a) ((erase_subset _ _).trans bounds)
          (adm_mono (erase_subset _ _) adm) rfl
        omega
      · have := fourSets bounds adm ha hb hab first second low coll
        omega
    by_cases lo : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x+y < m
    · exact oriented B hn bound ad lo
    · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < B.card by omega)
      have notlo : ¬x+y < m := fun he => lo ⟨x,hx,y,hy,ne,he⟩
      have neq := (ad x hx y hy ne).1
      have := mem_Ioo.mp (bound hx)
      have := mem_Ioo.mp (bound hy)
      have rc := reflect_card bound
      have h := oriented (reflect m B) (rc.trans hn) (reflect_range bound) (reflect_adm bound ad)
        ⟨m-x,mem_image_of_mem _ hx,m-y,mem_image_of_mem _ hy,by omega,by omega⟩
      rw [reflect_collisions bound,reflect_card (fun _ hr => mem_Ioo.mpr (mem_coll.mp hr).1)] at h
      exact h
def HasTriple (A : Finset ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a+b ∈ A ∧ a+c ∈ A ∧ b+c ∈ A
private theorem triple_mono {A D : Finset ℕ} (h : A ⊆ D) : HasTriple A → HasTriple D := by
  rintro ⟨x,hx,y,hy,z,hz,d1,d2,d3,s1,s2,s3⟩
  exact ⟨x,h hx,y,h hy,z,h hz,d1,d2,d3,h s1,h s2,h s3⟩
def lower (A : Finset ℕ) (h : ℕ) := Ioo 0 h ∩ A
def upper (A : Finset ℕ) (h : ℕ) := (Ioo 0 h).filter (fun r => h+r ∈ A)
def both (A : Finset ℕ) (h : ℕ) := lower A h ∩ upper A h
def emptyRows (A : Finset ℕ) (h : ℕ) := Ioo 0 h \ (lower A h ∪ upper A h)
noncomputable def losses (A : Finset ℕ) (h : ℕ) := emptyRows A h \ collisions h (both A h)
private theorem both_mem {A : Finset ℕ} {h x : ℕ} : x ∈ both A h ↔
    (0 < x ∧ x < h) ∧ x ∈ A ∧ h+x ∈ A := by
  simp [both,lower,upper]
  tauto
private theorem noFoldSum {A : Finset ℕ} {h : ℕ} (pivot : h ∈ A) (free : ¬HasTriple A)
    {n : ℕ} (rep : PairSum (both A h) n) : n ∉ A := by
  rintro hn
  obtain ⟨x,hx,y,hy,ne,rfl⟩ := rep
  obtain ⟨bx,mx,sx⟩ := both_mem.mp hx
  obtain ⟨by',my,sy⟩ := both_mem.mp hy
  exact free ⟨x,mx,y,my,h,pivot,ne,bx.2.ne,by'.2.ne,hn,by rwa [add_comm],by rwa [add_comm]⟩
theorem pivotFold {A : Finset ℕ} {h : ℕ} (pos : 0 < h) (pivot : h ∈ A) (free : ¬HasTriple A) :
    4*((lower A h).card+(upper A h).card)+4*(losses A h).card ≤ 5*h+4 := by
  classical
  let B := both A h
  have bounds : B ⊆ Ioo 0 h := fun _ hr => mem_Ioo.mpr (both_mem.mp hr).1
  have adm : Admissible h B := by
    intro x hx y hy ne
    have forb := noFoldSum pivot free (show PairSum B (x+y) from ⟨x,hx,y,hy,ne,rfl⟩)
    refine ⟨fun he => forb (he ▸ pivot),?_⟩
    intro r hr
    obtain ⟨_,lo,hi⟩ := both_mem.mp hr
    exact ⟨fun he => forb (he ▸ lo),fun he => forb (he ▸ hi)⟩
  have colSub : collisions h B ⊆ emptyRows A h := by
    intro r hr
    obtain ⟨br,lo,hi⟩ := mem_coll.mp hr
    refine mem_sdiff.mpr ⟨mem_Ioo.mpr br,?_⟩
    intro covered
    rcases mem_union.mp covered with l|u
    · exact noFoldSum pivot free lo (mem_inter.mp l).2
    · exact noFoldSum pivot free hi (mem_filter.mp u).2
  have un : lower A h ∪ upper A h ⊆ Ioo 0 h :=
    union_subset inter_subset_left (filter_subset _ _)
  have h1 := card_union_add_card_inter (lower A h) (upper A h)
  have h2 := card_sdiff_add_card_eq_card un
  have h3 := card_sdiff_add_card_eq_card colSub
  change (lower A h ∪ upper A h).card+B.card = _ at h1
  change (emptyRows A h).card+_ = _ at h2
  change (losses A h).card+_ = _ at h3
  rw [Nat.card_Ioo] at h2
  have := foldedAdditive h B bounds adm
  omega
private theorem coverFold {N h : ℕ} {A : Finset ℕ} (bound : A ⊆ Icc 1 N) :
    A.card ≤ (lower A h).card+(upper A h).card+1+(N+1-2*h) := by
  let Y := (upper A h).image (fun r => h+r)
  have cover : A ⊆ lower A h ∪ Y ∪ {h} ∪ Icc (2*h) N := by
    intro x hx
    obtain ⟨pos,last⟩ := mem_Icc.mp (bound hx)
    by_cases small : x < h
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨mem_Ioo.mpr ⟨pos,small⟩,hx⟩)))
    by_cases eq : x = h
    · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr eq))
    by_cases tail : 2*h ≤ x
    · exact mem_union_right _ (mem_Icc.mpr ⟨tail,last⟩)
    have rep : h+(x-h) = x := by omega
    have hm : x-h ∈ upper A h := mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,by simpa only [rep] using hx⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x-h,hm,rep⟩)))
  have size := card_le_card cover
  have c1 := card_union_le (lower A h) Y
  have c2 := card_union_le (lower A h ∪ Y) {h}
  have c3 := card_union_le (lower A h ∪ Y ∪ {h}) (Icc (2*h) N)
  have c4 : Y.card ≤ (upper A h).card := card_image_le
  rw [card_singleton] at c2
  rw [Nat.card_Icc] at c3
  omega
private theorem centerAbove {H p q : ℕ} {A : Finset ℕ} (bound : A ⊆ Icc 1 (2*H))
    (free : ¬HasTriple A) (pivot : q ∈ A) (pH : p ≤ H) (Hq : H ≤ q)
    (gap : ∀ r, p < r → r < q → r ∉ A) (side : q-H ≤ 4*(H-p)) :
    4*A.card ≤ 5*H+24 := by
  obtain ⟨pos,qmax⟩ := mem_Icc.mp (bound pivot)
  let I := Ioo (max p (2*H-q)) q
  have saved : I ⊆ losses A q := by
    intro r hr
    obtain ⟨hl,hrq⟩ := mem_Ioo.mp hr
    have hp : p < r := (le_max_left _ _).trans_lt hl
    have ht : 2*H-q < r := (le_max_right _ _).trans_lt hl
    have missed : r ∈ emptyRows A q := by
      refine mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨by omega,hrq⟩,?_⟩
      intro cv
      rcases mem_union.mp cv with l|u
      · exact gap r hp hrq (mem_inter.mp l).2
      · have := (mem_Icc.mp (bound (mem_filter.mp u).2)).2
        omega
    refine mem_sdiff.mpr ⟨missed,?_⟩
    intro col
    obtain ⟨x,hx,y,hy,_,eq⟩ := (mem_coll.mp col).2.2
    have xcap := (mem_Icc.mp (bound (both_mem.mp hx).2.2)).2
    have ycap := (mem_Icc.mp (bound (both_mem.mp hy).2.2)).2
    omega
  have cost := card_le_card saved
  change (Ioo (max p (2*H-q)) q).card ≤ _ at cost
  rw [Nat.card_Ioo] at cost
  have fold := pivotFold (by omega) pivot free
  have total := coverFold (h := q) bound
  rcases le_total p (2*H-q) with hmax|hmax
  · rw [max_eq_right hmax] at cost
    omega
  · rw [max_eq_left hmax] at cost
    omega
private theorem centerBelow {H p q : ℕ} {A : Finset ℕ} (bound : A ⊆ Icc 1 (2*H))
    (free : ¬HasTriple A) (pivot : p ∈ A) (top : q ∈ A) (pH : p ≤ H) (Hq : H ≤ q)
    (gap : ∀ r, p < r → r < q → r ∉ A) (side : 4*(H-p) < q-H)
    (ih : ∀ j < H, ∀ S ⊆ Icc 1 (2*j), ¬HasTriple S → 4*S.card ≤ 5*j+24) :
    4*A.card ≤ 5*H+24 := by
  obtain ⟨pos,_⟩ := mem_Icc.mp (bound pivot)
  have qmax := (mem_Icc.mp (bound top)).2
  by_cases big : p < q-p
  · have cover : A ⊆ Icc 1 p ∪ Icc q (2*H) := by
      intro x hx
      obtain ⟨hx1,hxN⟩ := mem_Icc.mp (bound hx)
      by_cases left : x ≤ p
      · exact mem_union_left _ (mem_Icc.mpr ⟨hx1,left⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨by by_contra! lt; exact gap x (by omega) lt hx,hxN⟩)
    have total := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc,Nat.card_Icc] at total
    omega
  let t := q-p-1
  let S := Icc 1 t ∩ A
  let I := Icc 1 t \ S
  have tcap : t < p := by dsimp [t]; omega
  have unpaired (r : ℕ) (hr : r ∈ Icc 1 t) : p+r ∉ A := by
    obtain ⟨hpos,hl⟩ := mem_Icc.mp hr
    apply gap <;> dsimp [t] at * <;> omega
  have saved : I ⊆ losses A p := by
    intro r hr
    obtain ⟨ht,hs⟩ := mem_sdiff.mp hr
    obtain ⟨rpos,rcap⟩ := mem_Icc.mp ht
    have missed : r ∈ emptyRows A p := by
      refine mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨rpos,by omega⟩,?_⟩
      intro cv
      rcases mem_union.mp cv with l|u
      · exact hs (mem_inter.mpr ⟨ht,(mem_inter.mp l).2⟩)
      · exact unpaired r ht (mem_filter.mp u).2
    refine mem_sdiff.mpr ⟨missed,?_⟩
    intro col
    obtain ⟨x,hx,y,_,_,eq⟩ := (mem_coll.mp col).2.1
    obtain ⟨xb,_,xhit⟩ := both_mem.mp hx
    exact unpaired x (mem_Icc.mpr ⟨xb.1,by omega⟩) xhit
  have penalty := card_le_card saved
  have fold := pivotFold pos pivot free
  have total := coverFold (h := p) bound
  by_cases small : H-p ≤ 3
  · omega
  let j := (t+1)/2
  have shorter : j < H := by dsimp [j]; omega
  have clipped : S ⊆ Icc 1 (2*j) := by
    intro x hx
    obtain ⟨l,r⟩ := mem_Icc.mp (mem_inter.mp hx).1
    exact mem_Icc.mpr ⟨l,by dsimp [j]; omega⟩
  have ind := ih j shorter S clipped (fun h => free (triple_mono inter_subset_right h))
  have holes : I.card+S.card = t := by
    simpa [I,Nat.card_Icc] using card_sdiff_add_card_eq_card (show S ⊆ Icc 1 t from inter_subset_left)
  have tlarge : 5*(H-p) ≤ t := by dsimp [t]; omega
  dsimp [j] at ind
  omega
theorem evenBound (H : ℕ) (A : Finset ℕ) (bound : A ⊆ Icc 1 (2*H))
    (free : ¬HasTriple A) : 4*A.card ≤ 5*H+24 := by
  classical
  induction H using Nat.strong_induction_on generalizing A with
  | h H ih =>
    let L := A ∩ Icc 1 H
    let R := A ∩ Icc H (2*H)
    by_cases hasL : L.Nonempty
    · by_cases hasR : R.Nonempty
      · let p := L.max' hasL
        let q := R.min' hasR
        obtain ⟨hp,bp⟩ := mem_inter.mp (max'_mem L hasL)
        obtain ⟨hq,bq⟩ := mem_inter.mp (min'_mem R hasR)
        have pH : p ≤ H := (mem_Icc.mp bp).2
        have Hq : H ≤ q := (mem_Icc.mp bq).1
        have gap (r : ℕ) (pr : p < r) (rq : r < q) (hr : r ∈ A) : False := by
          obtain ⟨pos,top⟩ := mem_Icc.mp (bound hr)
          by_cases low : r ≤ H
          · exact pr.not_ge (le_max' L r (mem_inter.mpr ⟨hr,mem_Icc.mpr ⟨pos,low⟩⟩))
          · exact rq.not_ge (min'_le R r (mem_inter.mpr ⟨hr,mem_Icc.mpr ⟨by omega,top⟩⟩))
        rcases le_or_gt (q-H) (4*(H-p)) with side|side
        · exact centerAbove bound free hq pH Hq gap side
        · exact centerBelow bound free hp hq pH Hq gap side ih
      · have left : A ⊆ Icc 1 H := by
          intro x hx
          obtain ⟨pos,top⟩ := mem_Icc.mp (bound hx)
          refine mem_Icc.mpr ⟨pos,?_⟩
          by_contra! big
          exact hasR ⟨x,mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨big.le,top⟩⟩⟩
        have := card_le_card left
        rw [Nat.card_Icc] at this
        omega
    · have right : A ⊆ Ioc H (2*H) := by
        intro x hx
        obtain ⟨pos,top⟩ := mem_Icc.mp (bound hx)
        refine mem_Ioc.mpr ⟨?_,top⟩
        by_contra! small
        exact hasL ⟨x,mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨pos,small⟩⟩⟩
      have := card_le_card right
      rw [Nat.card_Ioc] at this
      omega
theorem finiteBound (N : ℕ) (A : Finset ℕ) (bound : A ⊆ Icc 1 N) (free : ¬HasTriple A) :
    8*A.card ≤ 5*N+53 := by
  let H := (N+1)/2
  have sub : A ⊆ Icc 1 (2*H) := bound.trans (Icc_subset_Icc_right (by dsimp [H]; omega))
  have h := evenBound H A sub free
  dsimp [H] at h
  omega
theorem atThreshold (N : ℕ) (A : Finset ℕ) (bound : A ⊆ Icc 1 N)
    (size : (5/8 : ℝ)*N+7 ≤ A.card) : HasTriple A := by
  by_contra free
  have h : 8*(A.card : ℝ) ≤ 5*(N : ℝ)+53 := by exact_mod_cast finiteBound N A bound free
  linarith
end OMA.Cipollini
namespace OMA
open Finset Filter
namespace Star
lemma cast_div_le (a k : ℕ) (hk : 0 < k) : ((a / k : ℕ) : ℝ) ≤ (a : ℝ) / k := by
  rw [le_div_iff₀ (by exact_mod_cast hk : (0:ℝ) < k)]
  calc ((a / k : ℕ) : ℝ) * k = ((a / k * k : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ (a : ℝ) := by exact_mod_cast Nat.div_mul_le_self a k
lemma cast_div_lt_mul_add (a k : ℕ) (hk : 0 < k) : (a : ℝ) < ((a / k : ℕ) : ℝ) * k + k := by
  have h2 : (a / k) * k + a % k = a := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod a k
  have h : ((a / k : ℕ) : ℝ) * k + ((a % k : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast h2
  have hmod : ((a % k : ℕ) : ℝ) < k := by exact_mod_cast Nat.mod_lt a hk
  linarith
lemma cast_div_gt_sub_one (a k : ℕ) (hk : 0 < k) : (a : ℝ) / k - 1 < ((a / k : ℕ) : ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := cast_div_lt_mul_add a k hk
  have h2 : (a : ℝ) / k < ((a / k : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hk']
    have h3 : (((a / k : ℕ) : ℝ) + 1) * k = ((a / k : ℕ) : ℝ) * k + k := by ring
    linarith
  linarith
noncomputable def mB (δ : ℝ) : ℕ := cornersTheoremBound (δ / 6)
lemma mB_pos (δ : ℝ) : 1 ≤ mB δ := by
  unfold mB cornersTheoremBound
  omega
def grid (N d r : ℕ) : Finset ℕ :=
  (Finset.range ((N - r) / d + 1)).image (fun j => r + j * d)
def res (d x : ℕ) : ℕ := (x - 1) % d + 1
lemma res_le (d x : ℕ) (hd : 1 ≤ d) : 1 ≤ res d x ∧ res d x ≤ d := by
  have h1 : (x - 1) % d < d := Nat.mod_lt (x - 1) hd
  unfold res
  omega
lemma mem_grid {N d r x : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) (hd1 : 1 ≤ d) (hrN : r ≤ N) :
    x ∈ grid N d r ↔ x ∈ Finset.Icc 1 N ∧ (x - 1) % d = (r - 1) % d := by
  constructor
  · intro hx
    simp only [grid, mem_image, mem_range] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    have hjd : j * d ≤ (N - r) / d * d := Nat.mul_le_mul_right d (Nat.le_of_lt_succ hj)
    have hjd2 : (N - r) / d * d ≤ N - r := Nat.div_mul_le_self _ _
    have hxr : j * d ≤ N - r := Nat.le_trans hjd hjd2
    have hx1 : x = r + j * d := by omega
    refine ⟨Finset.mem_Icc.2 ⟨by omega, ?_⟩, ?_⟩
    · omega
    · have hsplit : x - 1 = (r - 1) + j * d := by omega
      rw [hsplit, Nat.add_mul_mod_self_right]
  · rintro ⟨hx, hxmod⟩
    simp only [Finset.mem_Icc] at hx
    obtain ⟨hx1, hxN⟩ := hx
    have hd0 : 0 < d := hd1
    have hq : (x / d) * d + x % d = x := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod x d
    have hs_lt : x % d < d := Nat.mod_lt x hd0
    rcases Nat.eq_zero_or_pos (x % d) with hs0 | hs0
    · 
      have hxd : (x / d) * d = x := by omega
      have hqpos : 1 ≤ x / d := by
        by_contra hcon
        have h0 : x / d = 0 := Nat.lt_one_iff.1 (Nat.not_le.1 hcon)
        rw [h0, Nat.zero_mul] at hxd
        omega
      have hge : d ≤ x := by rw [← hxd]; exact Nat.le_mul_of_pos_left d hqpos
      have hmodx1 : (x - 1) % d = d - 1 := by
        have hsplit : x - 1 = (d - 1) + (x / d - 1) * d := by
          have hexp : (x / d - 1) * d = (x / d) * d - d := by rw [Nat.sub_mul, Nat.one_mul]
          rw [hexp, hxd]
          omega
        rw [hsplit, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hr_eq : r = d := by
        have h1 : (r - 1) % d = d - 1 := by rw [← hxmod]; exact hmodx1
        have h2 : r - 1 < d := by omega
        rw [Nat.mod_eq_of_lt h2] at h1
        omega
      simp only [grid, mem_image, mem_range]
      refine ⟨x / d - 1, ?_, ?_⟩
      · show x / d - 1 < (N - r) / d + 1
        rw [hr_eq]
        have hexp : (x / d - 1) * d = (x / d) * d - d := by rw [Nat.sub_mul, Nat.one_mul]
        have hmul : (x / d - 1) * d ≤ N - d := by omega
        exact Nat.lt_succ_of_le (Nat.le_div_iff_mul_le hd0 |>.2 hmul)
      · show r + (x / d - 1) * d = x
        rw [hr_eq]
        have hexp : (x / d - 1) * d = (x / d) * d - d := by rw [Nat.sub_mul, Nat.one_mul]
        omega
    · 
      have hmodx1 : (x - 1) % d = x % d - 1 := by
        have hsplit : x - 1 = (x % d - 1) + (x / d) * d := by omega
        rw [hsplit, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hr_eq : r = x % d := by
        have h1 : (r - 1) % d = x % d - 1 := by rw [← hxmod]; exact hmodx1
        have h2 : r - 1 < d := by omega
        rw [Nat.mod_eq_of_lt h2] at h1
        omega
      simp only [grid, mem_image, mem_range]
      refine ⟨x / d, ?_, ?_⟩
      · show x / d < (N - r) / d + 1
        rw [hr_eq]
        have hmul : (x / d) * d ≤ N - x % d := by omega
        exact Nat.lt_succ_of_le (Nat.le_div_iff_mul_le hd0 |>.2 hmul)
      · show r + (x / d) * d = x
        rw [hr_eq]
        omega
lemma card_grid (N d r : ℕ) (hd : 1 ≤ d) : (grid N d r).card = (N - r) / d + 1 := by
  have hinj : Set.InjOn (fun j => r + j * d) ↑(Finset.range ((N - r) / d + 1)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, mem_range] at ha hb
    dsimp only at hab
    have this : a * d = b * d := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) this
  rw [grid, Finset.card_image_of_injOn hinj, Finset.card_range]
def pairSet (C : Finset ℕ) : Finset (ℕ × ℕ) :=
  (C ×ˢ C).filter (fun p => p.1 ≠ p.2 ∧ ∃ y ∈ C, p.1 + p.2 = 2 * y)
lemma mem_pairSet {C : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ pairSet C ↔ p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2 ∧ ∃ y ∈ C, p.1 + p.2 = 2 * y := by
  constructor
  · intro h
    simp only [pairSet, mem_filter] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hm := mem_product.1 h1
    exact ⟨hm.1, hm.2, h2, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [pairSet, mem_filter]
    exact ⟨mem_product.2 ⟨h1, h2⟩, h3, h4⟩
lemma res_eq {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) (x : ℕ) :
    res d x = r ↔ (x - 1) % d = (r - 1) % d := by
  have h1 : r - 1 < d := by omega
  unfold res
  rw [Nat.mod_eq_of_lt h1]
  omega
lemma grid_eq_filter {N d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) (hd1 : 1 ≤ d) (hrN : r ≤ N) :
    grid N d r = (Finset.Icc 1 N).filter (fun x => res d x = r) := by
  ext x
  rw [mem_filter, mem_grid hr1 hrd hd1 hrN, res_eq hr1 hrd]
lemma sum_inter_grid {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) (C : Finset ℕ)
    (hC : C ⊆ Finset.Icc 1 N) :
    ∑ r ∈ Finset.Icc 1 d, (C ∩ grid N d r).card = C.card := by
  classical
  have hmap : Set.MapsTo (res d) ↑C ↑(Finset.Icc 1 d) := by
    intro x hx
    simp only [Finset.mem_coe]
    have hx' := hC hx
    have hle := res_le d x hd1
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  have hcard : C.card = ∑ r ∈ Finset.Icc 1 d, (C.filter (fun x => res d x = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  rw [hcard]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
  have hrd : r ≤ d := (Finset.mem_Icc.1 hr).2
  have hrN : r ≤ N := Nat.le_trans hrd hdN
  have hfilter : C.filter (fun x => res d x = r) = C ∩ grid N d r := by
    ext x
    constructor
    · intro hx
      have hxc : x ∈ C := (mem_filter.1 hx).1
      have hres : res d x = r := (mem_filter.1 hx).2
      refine mem_inter.2 ⟨hxc, ?_⟩
      rw [mem_grid hr1 hrd hd1 hrN]
      exact ⟨hC hxc, (res_eq hr1 hrd x).1 hres⟩
    · intro hx
      obtain ⟨hxc, hxg⟩ := mem_inter.1 hx
      refine mem_filter.2 ⟨hxc, ?_⟩
      rw [res_eq hr1 hrd x]
      exact ((mem_grid hr1 hrd hd1 hrN).1 hxg).2
  rw [hfilter]
lemma sum_grid_N {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    ∑ r ∈ Finset.Icc 1 d, (grid N d r).card = N := by
  classical
  have hmap : Set.MapsTo (res d) ↑(Finset.Icc 1 N) ↑(Finset.Icc 1 d) := by
    intro x hx
    simp only [Finset.mem_coe] at hx
    have hle := res_le d x hd1
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  have hcard : (Finset.Icc 1 N).card =
      ∑ r ∈ Finset.Icc 1 d, ((Finset.Icc 1 N).filter (fun x => res d x = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  have hIcc : (Finset.Icc 1 N).card = N := by simp
  rw [hIcc] at hcard
  calc ∑ r ∈ Finset.Icc 1 d, (grid N d r).card
      = ∑ r ∈ Finset.Icc 1 d, ((Finset.Icc 1 N).filter (fun x => res d x = r)).card := by
        refine Finset.sum_congr rfl ?_
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
        have hrd : r ≤ d := (Finset.mem_Icc.1 hr).2
        have hrN : r ≤ N := Nat.le_trans hrd hdN
        rw [grid_eq_filter hr1 hrd hd1 hrN]
    _ = N := hcard.symm
lemma grid_len_ge {δ : ℝ} {N d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) (hd0 : 0 < d)
    (hmd : mB δ * d ≤ N) : mB δ ≤ (N - r) / d + 1 := by
  have key : (mB δ - 1) * d ≤ N - r := by
    have h1 : (mB δ - 1) * d = mB δ * d - d := by
      rw [Nat.sub_mul, Nat.one_mul]
    have h2 : mB δ * d ≤ N := hmd
    have : d ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left d (mB_pos δ)) hmd
    omega
  have := Nat.le_div_iff_mul_le hd0 |>.2 key
  omega
lemma grid_len_le {δ : ℝ} {N d r : ℕ} (hd0 : 0 < d) (hr1 : 1 ≤ r)
    (hD1 : N / (2 * mB δ) + 1 ≤ d) : (N - r) / d + 1 ≤ 2 * mB δ := by
  have h1 : (2 * mB δ) * (N / (2 * mB δ)) + N % (2 * mB δ) = N :=
    Nat.div_add_mod N (2 * mB δ)
  have h2 : (2 * mB δ) * (N / (2 * mB δ)) + 2 * mB δ ≤ (2 * mB δ) * d := by
    have h := Nat.mul_le_mul_left (2 * mB δ) hD1
    rwa [Nat.mul_add, Nat.mul_one] at h
  have h3 : N % (2 * mB δ) < 2 * mB δ := Nat.mod_lt _ (by have := mB_pos δ; omega)
  have hlt : N < 2 * mB δ * d := by
    calc N = (2 * mB δ) * (N / (2 * mB δ)) + N % (2 * mB δ) := h1.symm
      _ < (2 * mB δ) * (N / (2 * mB δ)) + 2 * mB δ := by omega
      _ ≤ 2 * mB δ * d := h2
  have hdiv : (N - r) / d < 2 * mB δ := Nat.div_lt_iff_lt_mul hd0 |>.2 (by omega)
  omega
lemma rich_grid_pair {N d r : ℕ} {δ : ℝ} {C : Finset ℕ} (hδ : 0 < δ)
    (hr1 : 1 ≤ r) (hrd : r ≤ d) (hd1 : 1 ≤ d) (hrN : r ≤ N)
    (hmd : mB δ * d ≤ N) (hD1 : N / (2 * mB δ) + 1 ≤ d)
    (hrich : (δ/2) * (((N - r) / d + 1 : ℕ) : ℝ) ≤ ((C ∩ grid N d r).card : ℝ)) :
    ∃ p : ℕ × ℕ, ∃ t : ℕ, p ∈ pairSet C ∧ 1 ≤ t ∧ t * d = p.2 - p.1 ∧
      (p.1 - 1) % d + 1 = r ∧ t < 2 * mB δ := by
  have hd0 : 0 < d := hd1
  have hmL : mB δ ≤ (N - r) / d + 1 := grid_len_ge hr1 hrd hd0 hmd
  have hLle : (N - r) / d + 1 ≤ 2 * mB δ := grid_len_le hd0 hr1 hD1
  have hinj : Set.InjOn (fun j => r + j * d)
      ↑((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, mem_filter] at ha hb
    dsimp only at hab
    have hae : a * d = b * d := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) hae
  have himg : ((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C)).image
      (fun j => r + j * d) = C ∩ grid N d r := by
    ext x
    constructor
    · intro hx
      simp only [mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hj' := mem_filter.1 hj
      refine mem_inter.2 ⟨hj'.2, ?_⟩
      simp only [grid, mem_image]
      exact ⟨j, hj'.1, rfl⟩
    · intro hx
      obtain ⟨hxC, hxg⟩ := mem_inter.1 hx
      simp only [grid, mem_image] at hxg
      obtain ⟨j, hj, rfl⟩ := hxg
      refine mem_image.2 ⟨j, mem_filter.2 ⟨hj, hxC⟩, rfl⟩
  have hbij : (C ∩ grid N d r).card =
      ((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C)).card := by
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hAε : (δ/2) * (((N - r) / d + 1 : ℕ) : ℝ) ≤
      (((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C)).card : ℝ) := by
    rw [← hbij]
    exact hrich
  have hRoth := roth_3ap_theorem_nat (δ/2) (by positivity)
    (by rw [show ((δ:ℝ)/2)/3 = δ/6 from by ring]; exact hmL)
    ((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C))
    (Finset.filter_subset _ _) hAε
  rw [threeAPFree_iff_eq_right] at hRoth
  push_neg at hRoth
  obtain ⟨ja, hja, jb, hjb, jc, hjc, hsum, hne⟩ := hRoth
  have hmema := mem_filter.1 (Finset.mem_coe.1 hja)
  have hmemb := mem_filter.1 (Finset.mem_coe.1 hjb)
  have hememc := mem_filter.1 (Finset.mem_coe.1 hjc)
  have hjaL := Finset.mem_range.1 hmema.1
  have hjbL := Finset.mem_range.1 hmemb.1
  have hjcL := Finset.mem_range.1 hememc.1
  rcases Nat.lt_or_ge ja jc with hlt | hge
  · refine ⟨(r + ja * d, r + jc * d), jc - ja, ?_, ?_, ?_, ?_, ?_⟩
    · refine mem_pairSet.2 ⟨hmema.2, hememc.2, ?_, ⟨r + jb * d, hmemb.2, ?_⟩⟩
      · intro hcon
        have hcancel : ja * d = jc * d := by omega
        have : ja = jc := Nat.eq_of_mul_eq_mul_right hd0 hcancel
        omega
      · have hmul : ja * d + jc * d = jb * d + jb * d := by
          rw [← Nat.add_mul, ← Nat.add_mul, hsum]
        omega
    · omega
    · have hexp : (jc - ja) * d = (r + jc * d) - (r + ja * d) := by
        have hsub : (jc - ja) * d = jc * d - ja * d := by rw [Nat.sub_mul]
        omega
      omega
    · have hs : r + ja * d - 1 = (r - 1) + ja * d := by omega
      rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
  · have hgt : jc < ja := by omega
    refine ⟨(r + jc * d, r + ja * d), ja - jc, ?_, ?_, ?_, ?_, ?_⟩
    · refine mem_pairSet.2 ⟨hememc.2, hmema.2, ?_, ⟨r + jb * d, hmemb.2, ?_⟩⟩
      · intro hcon
        have hcancel : ja * d = jc * d := by omega
        have : ja = jc := Nat.eq_of_mul_eq_mul_right hd0 hcancel
        omega
      · have hmul : ja * d + jc * d = jb * d + jb * d := by
          rw [← Nat.add_mul, ← Nat.add_mul, hsum]
        omega
    · omega
    · have hexp : (ja - jc) * d = (r + ja * d) - (r + jc * d) := by
        have hsub : (ja - jc) * d = ja * d - jc * d := by rw [Nat.sub_mul]
        omega
      omega
    · have hs : r + jc * d - 1 = (r - 1) + jc * d := by omega
      rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
lemma pairSet_lower {N : ℕ} {δ : ℝ} {C : Finset ℕ} (hδ : 0 < δ)
    (hC : C ⊆ Finset.Icc 1 N) (hcard : δ * (N : ℝ) ≤ (C.card : ℝ))
    (hN : 4 * mB δ ≤ N) :
    (δ / (32 * ((mB δ : ℕ) : ℝ)^3)) * N^2 ≤ ((pairSet C).card : ℝ) := by
  classical
  set m := mB δ with hmdef
  have hm1 : 1 ≤ m := mB_pos δ
  have hmR : (0:ℝ) < (m : ℝ) := by positivity
  have hmR2 : (0:ℝ) < 2 * (m : ℝ) := by positivity
  have hmR3 : (0:ℝ) < 32 * ((m : ℝ)^3) := by positivity
  
  set D₁ := N / (2 * m) + 1 with hD₁def
  set D₂ := N / m with hD₂def
  
  have key : ∀ d ∈ Finset.Icc D₁ D₂,
      (δ/2) * N ≤ (((Finset.Icc 1 d).filter
        (fun r => (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) * (2*m) := by
    intro d hd
    have hd1 : 1 ≤ d := by
      have hD₁pos : 1 ≤ D₁ := by
        rw [hD₁def]
        have : 0 ≤ N / (2*m) := Nat.zero_le _
        omega
      have : D₁ ≤ d := (Finset.mem_Icc.1 hd).1
      omega
    have hdN : d ≤ N := by
      have hD₂le : d ≤ D₂ := (Finset.mem_Icc.1 hd).2
      have hD₂N : D₂ ≤ N := Nat.div_le_self N m
      omega
    have hD1 : N / (2 * m) + 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have hmd : m * d ≤ N := by
      have hD₂le : d ≤ D₂ := (Finset.mem_Icc.1 hd).2
      have hle : D₂ * m ≤ N := Nat.div_mul_le_self N m
      have hmono : m * d ≤ m * D₂ := Nat.mul_le_mul_left m hD₂le
      have hcomm : m * D₂ = D₂ * m := Nat.mul_comm _ _
      omega
    set R := (Finset.Icc 1 d).filter
      (fun r => (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ)) with hRdef
    
    have hsplit : ∑ r ∈ R, ((C ∩ grid N d r).card:ℝ)
        + ∑ r ∈ (Finset.Icc 1 d).filter
            (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
            ((C ∩ grid N d r).card:ℝ)
        = ∑ r ∈ Finset.Icc 1 d, ((C ∩ grid N d r).card:ℝ) :=
      Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 d)
        (fun r => (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))
        (fun r => ((C ∩ grid N d r).card:ℝ))
    
    have hpoor : ∑ r ∈ (Finset.Icc 1 d).filter
          (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
          ((C ∩ grid N d r).card:ℝ) ≤ (δ/2) * N := by
      have h1 : ∀ r ∈ (Finset.Icc 1 d).filter
          (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
          ((C ∩ grid N d r).card:ℝ) ≤ (δ/2) * ((grid N d r).card:ℝ) := by
        intro r hr
        simp only [mem_filter] at hr
        exact le_of_lt (not_le.1 hr.2)
      have h2 : ∀ r : ℕ, (δ/2) * ((grid N d r).card:ℝ) ≥ 0 := by
        intro _
        positivity
      calc ∑ r ∈ (Finset.Icc 1 d).filter
            (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
            ((C ∩ grid N d r).card:ℝ)
          ≤ ∑ r ∈ (Finset.Icc 1 d).filter
            (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
            (δ/2) * ((grid N d r).card:ℝ) := Finset.sum_le_sum h1
        _ ≤ ∑ r ∈ Finset.Icc 1 d, (δ/2) * ((grid N d r).card:ℝ) :=
            Finset.sum_mono_set_of_nonneg h2 (Finset.filter_subset _ _)
        _ = (δ/2) * N := by
            have hsumcast : ∑ r ∈ Finset.Icc 1 d, ((grid N d r).card:ℝ) = (N:ℝ) := by
              have hsum := sum_grid_N hd1 hdN
              exact_mod_cast hsum
            rw [← Finset.mul_sum, hsumcast]
    
    have hfull : ∑ r ∈ Finset.Icc 1 d, ((C ∩ grid N d r).card:ℝ) = (C.card : ℝ) := by
      have h := sum_inter_grid hd1 hdN C hC
      exact_mod_cast h
    have hrichmass : (δ/2) * N ≤ ∑ r ∈ R, ((C ∩ grid N d r).card:ℝ) := by
      have h4 : ∑ r ∈ R, ((C ∩ grid N d r).card:ℝ)
          = ∑ r ∈ Finset.Icc 1 d, ((C ∩ grid N d r).card:ℝ)
            - ∑ r ∈ (Finset.Icc 1 d).filter
              (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
              ((C ∩ grid N d r).card:ℝ) := by
        rw [← hsplit]
        linarith
      rw [h4, hfull]
      linarith
    
    have hcap : ∀ r ∈ R, ((C ∩ grid N d r).card:ℝ) ≤ 2 * (m:ℝ) := by
      intro r hr
      rw [hRdef] at hr
      simp only [mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨hr1, hrd⟩, -⟩ := hr
      have hle : (grid N d r).card ≤ 2 * m := by
        have hd0 : 0 < d := by omega
        have hlen : (N - r)/d + 1 ≤ 2 * m := grid_len_le (δ := δ) (N := N) (d := d) (r := r) hd0 hr1 hD1
        rw [card_grid N d r (by omega)]
        exact hlen
      have hsub : (C ∩ grid N d r).card ≤ (grid N d r).card :=
        Finset.card_le_card (Finset.inter_subset_right)
      have h1 : ((C ∩ grid N d r).card : ℝ) ≤ ((grid N d r).card : ℝ) := by
        exact_mod_cast hsub
      have h2 : ((grid N d r).card : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
        exact_mod_cast hle
      have h3 : ((2 * m : ℕ) : ℝ) = 2 * (m:ℝ) := by push_cast; ring
      linarith
    calc (δ/2) * N ≤ ∑ r ∈ R, ((C ∩ grid N d r).card:ℝ) := hrichmass
      _ ≤ ∑ r ∈ R, 2 * (m:ℝ) := Finset.sum_le_sum hcap
      _ = (R.card : ℝ) * (2*m) := by rw [Finset.sum_const]; ring
  
  set RG : Finset (ℕ × ℕ) := (Finset.Icc D₁ D₂).biUnion (fun d =>
    ((Finset.Icc 1 d).filter (fun r =>
      (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).image (fun r => (d, r)))
    with hRGdef
  have hRGmem : ∀ d r : ℕ, (d, r) ∈ RG ↔ d ∈ Finset.Icc D₁ D₂ ∧ 1 ≤ r ∧ r ≤ d ∧
      (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ) := by
    intro d r
    rw [hRGdef, mem_biUnion]
    constructor
    · rintro ⟨d₀, hd₀, hmem⟩
      obtain ⟨r', hr'mem, hdeq⟩ := Finset.mem_image.1 hmem
      obtain ⟨rfl, rfl⟩ : d₀ = d ∧ r' = r := Prod.ext_iff.1 hdeq
      obtain ⟨hmem2, hrich⟩ := Finset.mem_filter.1 hr'mem
      obtain ⟨hr1, hrd⟩ := Finset.mem_Icc.1 hmem2
      exact ⟨hd₀, hr1, hrd, hrich⟩
    · rintro ⟨hdc, hr1, hrd, hrich⟩
      refine ⟨d, hdc, Finset.mem_image.2 ⟨r, ?_, rfl⟩⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hr1, hrd⟩, hrich⟩
  
  have hall : ∀ q ∈ RG, ∃ p : ℕ × ℕ, ∃ t : ℕ, p ∈ pairSet C ∧ 1 ≤ t ∧
      t * q.1 = p.2 - p.1 ∧ (p.1 - 1) % q.1 + 1 = q.2 ∧ t < 2 * m := by
    rintro ⟨d, r⟩ hq
    obtain ⟨hdc, hr1, hrd, hrich⟩ := (hRGmem d r).1 hq
    have hD₁pos : 1 ≤ D₁ := by
      rw [hD₁def]
      have : 0 ≤ N / (2*m) := Nat.zero_le _
      omega
    have hd1 : 1 ≤ d := Nat.le_trans hD₁pos (Finset.mem_Icc.1 hdc).1
    have hdN : d ≤ N := by
      have hD₂le : d ≤ D₂ := (Finset.mem_Icc.1 hdc).2
      have hD₂N : D₂ ≤ N := Nat.div_le_self N m
      omega
    have hD1 : N / (2 * m) + 1 ≤ d := (Finset.mem_Icc.1 hdc).1
    have hmd : m * d ≤ N := by
      have hD₂le : d ≤ D₂ := (Finset.mem_Icc.1 hdc).2
      have hle : D₂ * m ≤ N := Nat.div_mul_le_self N m
      have hmono : m * d ≤ m * D₂ := Nat.mul_le_mul_left m hD₂le
      have hcomm : m * D₂ = D₂ * m := Nat.mul_comm _ _
      omega
    have hrN : r ≤ N := by omega
    have hrich' : (δ/2) * (((N - r)/d + 1 : ℕ):ℝ) ≤ ((C ∩ grid N d r).card:ℝ) := by
      rw [← card_grid N d r hd1]
      exact hrich
    exact rich_grid_pair hδ hr1 hrd hd1 hrN hmd hD1 hrich'
  have hall' : ∀ a : {q // q ∈ RG}, ∃ p : ℕ × ℕ, ∃ t : ℕ, p ∈ pairSet C ∧ 1 ≤ t ∧
      t * a.val.1 = p.2 - p.1 ∧ (p.1 - 1) % a.val.1 + 1 = a.val.2 ∧ t < 2 * m := by
    intro a
    exact hall a.val a.property
  choose pw tw hpw ht1 hspan hres htlt using hall'
  
  have hAmB : N / (2*m) ≤ N / m := Nat.div_le_div_left (by omega) (by omega)
  have hcardIcc : (Finset.Icc D₁ D₂).card = N / m - N / (2*m) := by
    have h : (Finset.Icc D₁ D₂).card = D₂ + 1 - D₁ := by simp
    rw [h, hD₁def, hD₂def]
    omega
  have hcast : ((Finset.Icc D₁ D₂).card : ℝ) = ((N/m : ℕ) : ℝ) - ((N/(2*m) : ℕ) : ℝ) := by
    rw [hcardIcc, Nat.cast_sub hAmB]
  have hlevels : ((N:ℝ))/(4*(m:ℝ)) ≤ ((Finset.Icc D₁ D₂).card : ℝ) := by
    have h1 : ((N/m : ℕ) : ℝ) > (N:ℝ)/m - 1 := cast_div_gt_sub_one N m (by omega)
    have h2 : ((N/(2*m) : ℕ) : ℝ) ≤ (N:ℝ)/(2*(m:ℝ)) := by
      have h2a := cast_div_le N (2*m) (by omega)
      have h2b : ((2*m : ℕ) : ℝ) = 2*(m:ℝ) := by push_cast; ring
      rw [h2b] at h2a
      exact h2a
    have hX : (N:ℝ)/m = 4 * ((N:ℝ)/(4*(m:ℝ))) := by field_simp
    have hY : (N:ℝ)/(2*(m:ℝ)) = 2 * ((N:ℝ)/(4*(m:ℝ))) := by field_simp; ring
    have hZ : (1:ℝ) ≤ (N:ℝ)/(4*(m:ℝ)) := by
      have hcast2 : ((4*m : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
      have h4m : ((4*m : ℕ) : ℝ) = 4*(m:ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
      rw [le_div_iff₀ (by linarith : (0:ℝ) < 4*(m:ℝ))]
      linarith
    rw [hcast]
    linarith
  
  have hfib : (RG.card : ℝ) = ∑ d ∈ Finset.Icc D₁ D₂,
      (((Finset.Icc 1 d).filter (fun r =>
        (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) := by
    have hmaps : Set.MapsTo (Prod.fst : ℕ × ℕ → ℕ) ↑RG ↑(Finset.Icc D₁ D₂) := by
      intro q hq
      simp only [Finset.mem_coe]
      obtain ⟨hdc, -⟩ := (hRGmem q.1 q.2).1 hq
      exact hdc
    have hcard : RG.card = ∑ d ∈ Finset.Icc D₁ D₂,
        (RG.filter (fun q => Prod.fst q = d)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have heq : ∀ d ∈ Finset.Icc D₁ D₂,
        (RG.filter (fun q => Prod.fst q = d)) =
        (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).image
          (fun r => (d, r))) := by
      intro d hd
      ext q
      constructor
      · intro hq
        obtain ⟨hqRG, hqd⟩ : q ∈ RG ∧ Prod.fst q = d := Finset.mem_filter.1 hq
        obtain ⟨-, hr1, hrd, hrich⟩ := (hRGmem q.1 q.2).1 hqRG
        rw [hqd] at hrd hrich
        refine Finset.mem_image.2 ⟨q.2, ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hr1, hrd⟩, hrich⟩
        · exact Prod.ext_iff.2 ⟨hqd.symm, rfl⟩
      · intro hq
        obtain ⟨r', hr'mem, hqr⟩ := Finset.mem_image.1 hq
        obtain ⟨rfl, rfl⟩ : d = q.1 ∧ r' = q.2 := Prod.ext_iff.1 hqr
        obtain ⟨hIcc, hrich⟩ := Finset.mem_filter.1 hr'mem
        obtain ⟨hr1, hrd⟩ := Finset.mem_Icc.1 hIcc
        exact Finset.mem_filter.2 ⟨(hRGmem q.1 q.2).2 ⟨hd, hr1, hrd, hrich⟩, rfl⟩
    calc (RG.card : ℝ) = ∑ d ∈ Finset.Icc D₁ D₂,
          ((RG.filter (fun q => Prod.fst q = d)).card : ℝ) := by
          exact_mod_cast hcard
      _ = ∑ d ∈ Finset.Icc D₁ D₂,
          ((((Finset.Icc 1 d).filter (fun r =>
            (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).image
            (fun r => (d, r))).card : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          rw [heq d hd]
      _ = ∑ d ∈ Finset.Icc D₁ D₂,
          (((Finset.Icc 1 d).filter (fun r =>
            (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          exact_mod_cast Finset.card_image_of_injOn
            (f := fun r => (d, r)) (s := (Finset.Icc 1 d).filter (fun r =>
              (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ)))
            (by
              intro a ha b hb hab
              have h : d = d ∧ a = b := Prod.ext_iff.1 hab
              omega)
  
  have hsumbound : ((Finset.Icc D₁ D₂).card : ℝ) * ((δ/2)*(N:ℝ)) ≤ (2*(m:ℝ)) * (RG.card:ℝ) := by
    have hterm : ∀ d ∈ Finset.Icc D₁ D₂,
        ((δ/2)*(N:ℝ)) ≤ (2*(m:ℝ)) * (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) :=
      fun d hd => le_trans (key d hd) (by rw [mul_comm])
    have h1 : ∑ d ∈ Finset.Icc D₁ D₂, ((δ/2)*(N:ℝ)) ≤ ∑ d ∈ Finset.Icc D₁ D₂,
        (2*(m:ℝ)) * (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) :=
      Finset.sum_le_sum hterm
    have h2 : ∑ d ∈ Finset.Icc D₁ D₂, ((δ/2)*(N:ℝ))
        = ((Finset.Icc D₁ D₂).card : ℝ) * ((δ/2)*(N:ℝ)) := by
      simp [Finset.sum_const]
    have h3 : ∑ d ∈ Finset.Icc D₁ D₂, (2*(m:ℝ)) * (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ)
        = (2*(m:ℝ)) * ∑ d ∈ Finset.Icc D₁ D₂, (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    rw [← h2, hfib, ← h3]
    exact h1
  
  have hinj : ∀ a₁ a₂ : {q // q ∈ RG}, (pw a₁, tw a₁) = (pw a₂, tw a₂) → a₁ = a₂ := by
    intro a₁ a₂ heq
    obtain ⟨heqp, heqt⟩ : pw a₁ = pw a₂ ∧ tw a₁ = tw a₂ := Prod.ext_iff.1 heq
    have hs1 := hspan a₁
    have hs2 := hspan a₂
    rw [heqp, heqt] at hs1
    have hdeq : a₁.val.1 = a₂.val.1 := by
      have h0 : (0:ℕ) < tw a₂ := ht1 a₂
      have hmid : tw a₂ * a₁.val.1 = tw a₂ * a₂.val.1 := by omega
      exact Nat.eq_of_mul_eq_mul_left h0 hmid
    have hr1' := hres a₁
    have hr2' := hres a₂
    rw [heqp, hdeq] at hr1'
    have hlast : a₁.val.2 = a₂.val.2 := by rw [← hr1', ← hr2']
    exact Subtype.ext (Prod.ext hdeq hlast)
  have himgcard : ((Finset.attach RG).image (fun a => (pw a, tw a))).card =
      (Finset.attach RG).card :=
    Finset.card_image_of_injOn (by
      intro a₁ _ a₂ _ hab
      exact hinj a₁ a₂ hab)
  have hsub : ((Finset.attach RG).image (fun a => (pw a, tw a))) ⊆
      (pairSet C) ×ˢ (Finset.range (2*m)) := by
    intro q hq
    simp only [mem_image] at hq
    obtain ⟨a, _, rfl⟩ := hq
    exact mem_product.2 ⟨hpw a, Finset.mem_range.2 (htlt a)⟩
  have hprod : ((pairSet C) ×ˢ (Finset.range (2*m))).card = (pairSet C).card * (2*m) := by
    rw [Finset.card_product, Finset.card_range]
  have hchain : (RG.card : ℝ) ≤ ((pairSet C).card : ℝ) * (2*m) := by
    calc (RG.card : ℝ) = ((Finset.attach RG).card : ℝ) := by
          exact_mod_cast (Finset.card_attach (s := RG)).symm
      _ = (((Finset.attach RG).image (fun a => (pw a, tw a))).card : ℝ) := by
          exact_mod_cast himgcard.symm
      _ ≤ (((pairSet C) ×ˢ (Finset.range (2*m))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = ((pairSet C).card : ℝ) * (2*m) := by
          exact_mod_cast hprod
  
  have hstep1 : ((N:ℝ))/(4*(m:ℝ)) * ((δ/2)*(N:ℝ)) ≤
      ((Finset.Icc D₁ D₂).card : ℝ) * ((δ/2)*(N:ℝ)) :=
    mul_le_mul_of_nonneg_right hlevels (by positivity)
  have hstep4 : (2*(m:ℝ)) * (RG.card:ℝ) ≤ (2*(m:ℝ)) * (((pairSet C).card : ℝ) * (2*(m:ℝ))) :=
    mul_le_mul_of_nonneg_left hchain (by positivity)
  have hchain' : ((N:ℝ)/(4*(m:ℝ))) * ((δ/2)*(N:ℝ)) ≤
      (2*(m:ℝ)) * (((pairSet C).card : ℝ) * (2*(m:ℝ))) := by
    linarith [hstep1, hsumbound, hstep4]
  have hnorm1 : ((N:ℝ)/(4*(m:ℝ))) * ((δ/2)*(N:ℝ)) =
      (4*(m:ℝ)^2) * ((δ/(32*(m:ℝ)^3)) * (N:ℝ)^2) := by
    field_simp; ring
  have hnorm2 : (2*(m:ℝ)) * (((pairSet C).card : ℝ) * (2*(m:ℝ))) =
      (4*(m:ℝ)^2) * ((pairSet C).card : ℝ) := by ring
  rw [hnorm1, hnorm2] at hchain'
  exact (mul_le_mul_iff_of_pos_left (by positivity : (0:ℝ) < 4*(m:ℝ)^2)).1 hchain'
lemma exists_star {N : ℕ} {δ : ℝ} {C : Finset ℕ} (hδ : 0 < δ)
    (hC : C ⊆ Finset.Icc 1 N) (hcard : δ * (N : ℝ) ≤ (C.card : ℝ))
    (hN : 4 * mB δ ≤ N) :
    ∃ x ∈ C, (δ / (32 * ((mB δ : ℕ) : ℝ)^3)) * (N : ℝ) ≤
      ((C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card : ℝ) := by
  classical
  set c := δ / (32 * ((mB δ : ℕ) : ℝ)^3) with hcdef
  have hmB1 : (1:ℕ) ≤ mB δ := mB_pos δ
  have hmBR : (0:ℝ) < ((mB δ : ℕ) : ℝ) := by
    have h1 : (0:ℕ) < mB δ := by omega
    exact_mod_cast h1
  have hden : (0:ℝ) < 32 * ((mB δ : ℕ) : ℝ)^3 :=
    mul_pos (by positivity) (pow_pos hmBR 3)
  have hcpos : (0:ℝ) < c := by rw [hcdef]; exact div_pos hδ hden
  have hNn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  by_contra hcon
  push_neg at hcon
  have hpair := pairSet_lower hδ hC hcard hN
  rw [← hcdef] at hpair
  have hCne : C.Nonempty := by
    have hNpos : (0:ℕ) < N := by omega
    have hpos : (0:ℝ) < δ * (N:ℝ) := mul_pos hδ (by exact_mod_cast hNpos)
    have hCpos : (0:ℝ) < (C.card : ℝ) := lt_of_lt_of_le hpos hcard
    exact Finset.card_pos.1 (Nat.cast_pos.1 hCpos)
  have hmaps : Set.MapsTo (Prod.fst : ℕ × ℕ → ℕ) ↑(pairSet C) ↑C := by
    intro p hp
    simp only [Finset.mem_coe]
    exact (mem_pairSet.1 hp).1
  have hfib : (pairSet C).card = ∑ x ∈ C, ((pairSet C).filter (fun p => p.1 = x)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hsub : ∀ x ∈ C, (((pairSet C).filter (fun p => p.1 = x)).image Prod.snd) ⊆
      (C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)) := by
    intro x hx z hz
    obtain ⟨p, hp_mem, hz_eq⟩ := Finset.mem_image.1 hz
    obtain ⟨hp_mem', hpx⟩ : p ∈ pairSet C ∧ p.1 = x := Finset.mem_filter.1 hp_mem
    obtain ⟨-, h2, hne, hy⟩ := mem_pairSet.1 hp_mem'
    refine Finset.mem_filter.2 ⟨hz_eq ▸ h2, ⟨?_, ?_⟩⟩
    · rw [← hz_eq, ← hpx]; exact hne.symm
    · obtain ⟨y, hyC, hyp⟩ := hy
      refine ⟨y, hyC, ?_⟩
      rw [← hpx, ← hz_eq]
      exact hyp
  have hcardimg : ∀ x ∈ C, ((pairSet C).filter (fun p => p.1 = x)).card =
      (((pairSet C).filter (fun p => p.1 = x)).image Prod.snd).card := by
    intro x hx
    refine (Finset.card_image_of_injOn ?_).symm
    intro a ha b hb hab
    have ha' : a.1 = x := (Finset.mem_filter.1 ha).2
    have hb' : b.1 = x := (Finset.mem_filter.1 hb).2
    exact Prod.ext (by rw [ha', hb']) hab
  have hsumR : ((pairSet C).card : ℝ) = ∑ x ∈ C,
      (((pairSet C).filter (fun p => p.1 = x)).card : ℝ) := by
    exact_mod_cast hfib
  have hle : ∑ x ∈ C, (((pairSet C).filter (fun p => p.1 = x)).card : ℝ) ≤
      ∑ x ∈ C, ((C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card : ℝ) := by
    refine Finset.sum_le_sum (fun x hx => ?_)
    have h1 := hsub x hx
    have h2 := hcardimg x hx
    have h3 : (((pairSet C).filter (fun p => p.1 = x)).image Prod.snd).card ≤
        (C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card :=
      Finset.card_le_card h1
    exact_mod_cast ((le_of_eq h2).trans h3)
  have hstrict : ∑ x ∈ C, ((C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card : ℝ) <
      (C.card : ℝ) * (c * (N:ℝ)) := by
    have h2 : ∑ x ∈ C, ((C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card : ℝ) <
        ∑ x ∈ C, (c * (N:ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hCne (fun x hx => hcon x hx)
    have h3 : ∑ x ∈ C, (c * (N:ℝ)) = (C.card : ℝ) * (c * (N:ℝ)) := by
      simp [Finset.sum_const]
    linarith
  have hCN : (C.card : ℝ) ≤ (N:ℝ) := by
    have h1 : C.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hC
    have h2 : (Finset.Icc 1 N).card = N := by simp
    rw [h2] at h1
    exact_mod_cast h1
  have h4 : (C.card : ℝ) * (c * (N:ℝ)) ≤ (N:ℝ) * (c * (N:ℝ)) :=
    mul_le_mul_of_nonneg_right hCN (mul_nonneg hcpos.le hNn)
  have h5 : (N:ℝ) * (c * (N:ℝ)) = c * (N:ℝ)^2 := by ring
  linarith
lemma star_step {N : ℕ} {δ : ℝ} {C : Finset ℕ} (hδ : 0 < δ)
    (hC : C ⊆ Finset.Icc 1 N) (hcard : δ * (N : ℝ) ≤ (C.card : ℝ))
    (hN : 4 * mB δ ≤ N) :
    ∃ x ∈ C, ∃ C' : Finset ℕ, C' ⊆ C ∧
      (δ / (32 * ((mB δ : ℕ) : ℝ)^3)) * (N : ℝ) ≤ (C'.card : ℝ) ∧
      ∀ z ∈ C', z ≠ x ∧ ∃ y ∈ C, x + z = 2*y := by
  obtain ⟨x, hx, hxle⟩ := exists_star hδ hC hcard hN
  refine ⟨x, hx, C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y),
    fun z hz => (Finset.mem_filter.1 hz).1, hxle, ?_⟩
  intro z hz
  exact (Finset.mem_filter.1 hz).2
noncomputable def dens (δ : ℝ) : ℕ → ℝ
  | 0 => δ
  | j+1 => dens δ j / (32 * ((mB (dens δ j) : ℕ) : ℝ)^3)
lemma dens_zero (δ : ℝ) : dens δ 0 = δ := rfl
lemma dens_succ (δ : ℝ) (j : ℕ) :
    dens δ (j+1) = dens δ j / (32 * ((mB (dens δ j) : ℕ) : ℝ)^3) := rfl
lemma mB_cast_pos (ρ : ℝ) : (0:ℝ) < ((mB ρ : ℕ) : ℝ) := by
  have h2 := mB_pos ρ
  have h1 : (0:ℕ) < mB ρ := by omega
  exact_mod_cast h1
lemma dens_pos {δ : ℝ} (hδ : 0 < δ) : ∀ j, 0 < dens δ j := by
  intro j
  induction j with
  | zero => rw [dens_zero]; exact hδ
  | succ j ih =>
    rw [dens_succ]
    exact div_pos ih (mul_pos (by positivity) (pow_pos (mB_cast_pos _) 3))
lemma star_chain {N k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hN : ∀ j ≤ k, 4 * mB (dens δ j) ≤ N)
    {D : Finset ℕ} (hDIcc : D ⊆ Finset.Icc 1 N) (hDcard : δ * (N:ℝ) ≤ (D.card : ℝ)) :
    ∃ (L : List ℕ), L.length = k ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ D) ∧
      (∀ x ∈ L, ∀ z ∈ L, x ≠ z → ∃ y ∈ D, x + z = 2*y) := by
  have main : ∀ j : ℕ, j ≤ k → ∃ (L : List ℕ) (C' : Finset ℕ),
      L.length = j ∧ L.Nodup ∧
      (∀ x ∈ L, x ∈ D) ∧
      (∀ x ∈ L, x ∉ C') ∧
      (∀ x ∈ L, ∀ z ∈ L, x ≠ z → ∃ y ∈ D, x + z = 2*y) ∧
      (∀ x ∈ L, ∀ z ∈ C', ∃ y ∈ D, x + z = 2*y) ∧
      C' ⊆ D ∧ (dens δ j)*(N:ℝ) ≤ (C'.card : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨[], D, rfl, List.nodup_nil, ?_, ?_, ?_, ?_, le_refl D, ?_⟩
      · intro x hx
        simp at hx
      · intro x hx
        simp at hx
      · intro x hx z hz hxz
        simp at hx
      · intro x hx
        simp at hx
      · rw [dens_zero]
        exact hDcard
    | succ j ih =>
      intro hjk
      obtain ⟨L, C', hlen, hnd, hLD, hLout, hLpair, hLfuture, hC'D, hC'card⟩ :=
        ih (le_trans (Nat.le_succ j) hjk)
      have hdens := dens_pos hδ j
      obtain ⟨x, hxC', C'', hC''C', hC''card, hC''prop⟩ :=
        star_step (δ := dens δ j) hdens (hC'D.trans hDIcc) hC'card
          (hN j (le_trans (Nat.le_succ j) hjk))
      have hxnotinL : x ∉ L := by
        intro hxin
        exact hLout x hxin hxC'
      have hnewcard : dens δ (j+1) * (N:ℝ) ≤ (C''.card : ℝ) := by
        rw [dens_succ]
        exact hC''card
      refine ⟨x :: L, C'', by simp [hlen], List.nodup_cons.2 ⟨hxnotinL, hnd⟩, ?_, ?_, ?_, ?_,
        hC''C'.trans hC'D, hnewcard⟩
      · intro a ha
        by_cases hax : a = x
        · subst a
          exact hC'D hxC'
        · have haL : a ∈ L := (List.mem_cons.1 ha).resolve_left hax
          exact hLD a haL
      · intro a ha hain
        by_cases hax : a = x
        · subst a
          obtain ⟨hne, -⟩ := hC''prop x hain
          exact hne rfl
        · have haL : a ∈ L := (List.mem_cons.1 ha).resolve_left hax
          exact hLout a haL (hC''C' hain)
      · intro a ha z hz haz
        by_cases hax : a = x
        · subst a
          by_cases hzx : z = x
          · subst z
            exact absurd haz (fun h => h rfl)
          · have hzL : z ∈ L := (List.mem_cons.1 hz).resolve_left hzx
            obtain ⟨y, hyD, hyp⟩ := hLfuture z hzL x hxC'
            exact ⟨y, hyD, by rw [Nat.add_comm]; exact hyp⟩
        · have haL : a ∈ L := (List.mem_cons.1 ha).resolve_left hax
          by_cases hzx : z = x
          · subst z
            obtain ⟨y, hyD, hyp⟩ := hLfuture a haL x hxC'
            exact ⟨y, hyD, hyp⟩
          · have hzL : z ∈ L := (List.mem_cons.1 hz).resolve_left hzx
            exact hLpair a haL z hzL haz
      · intro a ha z hz
        by_cases hax : a = x
        · subst a
          obtain ⟨-, hy⟩ := hC''prop z hz
          obtain ⟨y, hyC', hyp⟩ := hy
          exact ⟨y, hC'D hyC', hyp⟩
        · have haL : a ∈ L := (List.mem_cons.1 ha).resolve_left hax
          obtain ⟨y, hyD, hyp⟩ := hLfuture a haL z (hC''C' hz)
          exact ⟨y, hyD, hyp⟩
  obtain ⟨L, C', hlen, hnd, hLD, -, hLpair, -, -, -⟩ := main k (le_refl k)
  exact ⟨L, hlen, hnd, hLD, hLpair⟩
lemma case2_clique {N k : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    {ε : ℝ} (hε : 0 < ε) (hN : ∀ j ≤ k, 4 * mB (dens ε j) ≤ N)
    (hDcard : ε * (N:ℝ) ≤ ((A.filter (fun a => 2*a ≤ N ∧ 2*a ∈ A)).card : ℝ)) :
    ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A := by
  set D := A.filter (fun a => 2*a ≤ N ∧ 2*a ∈ A) with hDdef
  have hDIcc : D ⊆ Finset.Icc 1 N := (Finset.filter_subset (p := fun a => 2*a ≤ N ∧ 2*a ∈ A) A).trans hA
  obtain ⟨L, hlen, hnd, hLD, hLpair⟩ := star_chain hε hN hDIcc hDcard
  refine ⟨L.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    have hxD : x ∈ D := hLD x (List.mem_toFinset.1 hx)
    exact (Finset.mem_filter.1 hxD).1
  · rw [List.toFinset_card_of_nodup hnd]
    exact hlen
  · intro x hx z hz hxz
    obtain ⟨y, hyD, hyp⟩ :=
      hLpair x (List.mem_toFinset.1 hx) z (List.mem_toFinset.1 hz) hxz
    have hyA : 2*y ∈ A := ((Finset.mem_filter.1 hyD).2).2
    rw [hyp]
    exact hyA
noncomputable def Nbig (δ : ℝ) (k : ℕ) : ℕ :=
  ((Finset.range (k+1)).image (fun j => 4 * mB (dens δ j))).max'
    (⟨4 * mB (dens δ 0), Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩)
lemma le_Nbig (δ : ℝ) (k j : ℕ) (hj : j ≤ k) : 4 * mB (dens δ j) ≤ Nbig δ k := by
  refine Finset.le_max' ((Finset.range (k+1)).image (fun j => 4 * mB (dens δ j))) _ ?_
  exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩
end Star
end OMA
namespace OMA.Cipollini
open Finset Filter
def NearTriple (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    a+b ∈ A ∧ a+c ∈ A ∧ b+c ∈ A
private theorem noFoldSumLocal {A : Finset ℕ} {h : ℕ} (pivot : h ∈ A) {k : ℕ} (hk : h ≤ k) (free : ¬NearTriple A k)
    {n : ℕ} (rep : PairSum (both A h) n) : n ∉ A := by
  rintro hn
  obtain ⟨x,hx,y,hy,ne,rfl⟩ := rep
  obtain ⟨bx,mx,sx⟩ := both_mem.mp hx
  obtain ⟨by',my,sy⟩ := both_mem.mp hy
  exact free ⟨x,mx,y,my,h,pivot,by omega,by omega,hk,ne,bx.2.ne,by'.2.ne,hn,by rwa [add_comm],by rwa [add_comm]⟩
theorem pivotFoldLocal {A : Finset ℕ} {h : ℕ} (pos : 0 < h) (pivot : h ∈ A) {k : ℕ} (hk : h ≤ k) (free : ¬NearTriple A k) :
    4*((lower A h).card+(upper A h).card)+4*(losses A h).card ≤ 5*h+4 := by
  classical
  let B := both A h
  have bounds : B ⊆ Ioo 0 h := fun _ hr => mem_Ioo.mpr (both_mem.mp hr).1
  have adm : Admissible h B := by
    intro x hx y hy ne
    have forb := noFoldSumLocal pivot hk free (show PairSum B (x+y) from ⟨x,hx,y,hy,ne,rfl⟩)
    refine ⟨fun he => forb (he ▸ pivot),?_⟩
    intro r hr
    obtain ⟨_,lo,hi⟩ := both_mem.mp hr
    exact ⟨fun he => forb (he ▸ lo),fun he => forb (he ▸ hi)⟩
  have colSub : collisions h B ⊆ emptyRows A h := by
    intro r hr
    obtain ⟨br,lo,hi⟩ := mem_coll.mp hr
    refine mem_sdiff.mpr ⟨mem_Ioo.mpr br,?_⟩
    intro covered
    rcases mem_union.mp covered with l|u
    · exact noFoldSumLocal pivot hk free lo (mem_inter.mp l).2
    · exact noFoldSumLocal pivot hk free hi (mem_filter.mp u).2
  have un : lower A h ∪ upper A h ⊆ Ioo 0 h :=
    union_subset inter_subset_left (filter_subset _ _)
  have h1 := card_union_add_card_inter (lower A h) (upper A h)
  have h2 := card_sdiff_add_card_eq_card un
  have h3 := card_sdiff_add_card_eq_card colSub
  change (lower A h ∪ upper A h).card+B.card = _ at h1
  change (emptyRows A h).card+_ = _ at h2
  change (losses A h).card+_ = _ at h3
  rw [Nat.card_Ioo] at h2
  have := foldedAdditive h B bounds adm
  omega
private theorem centerAboveLocal {H p q : ℕ} {A : Finset ℕ} (bound : A ⊆ Icc 1 (2*H))
    (free : ¬NearTriple A q) (pivot : q ∈ A) (pH : p ≤ H) (Hq : H ≤ q)
    (gap : ∀ r, p < r → r < q → r ∉ A) (side : q-H ≤ 4*(H-p)) :
    4*A.card ≤ 5*H+24 := by
  obtain ⟨pos,qmax⟩ := mem_Icc.mp (bound pivot)
  let I := Ioo (max p (2*H-q)) q
  have saved : I ⊆ losses A q := by
    intro r hr
    obtain ⟨hl,hrq⟩ := mem_Ioo.mp hr
    have hp : p < r := (le_max_left _ _).trans_lt hl
    have ht : 2*H-q < r := (le_max_right _ _).trans_lt hl
    have missed : r ∈ emptyRows A q := by
      refine mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨by omega,hrq⟩,?_⟩
      intro cv
      rcases mem_union.mp cv with l|u
      · exact gap r hp hrq (mem_inter.mp l).2
      · have := (mem_Icc.mp (bound (mem_filter.mp u).2)).2
        omega
    refine mem_sdiff.mpr ⟨missed,?_⟩
    intro col
    obtain ⟨x,hx,y,hy,_,eq⟩ := (mem_coll.mp col).2.2
    have xcap := (mem_Icc.mp (bound (both_mem.mp hx).2.2)).2
    have ycap := (mem_Icc.mp (bound (both_mem.mp hy).2.2)).2
    omega
  have cost := card_le_card saved
  change (Ioo (max p (2*H-q)) q).card ≤ _ at cost
  rw [Nat.card_Ioo] at cost
  have fold := pivotFoldLocal (by omega) pivot le_rfl free
  have total := coverFold (h := q) bound
  rcases le_total p (2*H-q) with hmax|hmax
  · rw [max_eq_right hmax] at cost
    omega
  · rw [max_eq_left hmax] at cost
    omega
private theorem centerBelowLocal {H p q : ℕ} {A : Finset ℕ} (bound : A ⊆ Icc 1 (2*H))
    (free : ¬NearTriple A q) (pivot : p ∈ A) (top : q ∈ A) (pH : p ≤ H) (Hq : H ≤ q)
    (gap : ∀ r, p < r → r < q → r ∉ A) (side : 4*(H-p) < q-H)
    (ih : ∀ j < H, ∀ S ⊆ Icc 1 (2*j), ¬HasTriple S → 4*S.card ≤ 5*j+24) :
    4*A.card ≤ 5*H+24 := by
  obtain ⟨pos,_⟩ := mem_Icc.mp (bound pivot)
  have qmax := (mem_Icc.mp (bound top)).2
  by_cases big : p < q-p
  · have cover : A ⊆ Icc 1 p ∪ Icc q (2*H) := by
      intro x hx
      obtain ⟨hx1,hxN⟩ := mem_Icc.mp (bound hx)
      by_cases left : x ≤ p
      · exact mem_union_left _ (mem_Icc.mpr ⟨hx1,left⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨by by_contra! lt; exact gap x (by omega) lt hx,hxN⟩)
    have total := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc,Nat.card_Icc] at total
    omega
  let t := q-p-1
  let S := Icc 1 t ∩ A
  let I := Icc 1 t \ S
  have tcap : t < p := by dsimp [t]; omega
  have unpaired (r : ℕ) (hr : r ∈ Icc 1 t) : p+r ∉ A := by
    obtain ⟨hpos,hl⟩ := mem_Icc.mp hr
    apply gap <;> dsimp [t] at * <;> omega
  have saved : I ⊆ losses A p := by
    intro r hr
    obtain ⟨ht,hs⟩ := mem_sdiff.mp hr
    obtain ⟨rpos,rcap⟩ := mem_Icc.mp ht
    have missed : r ∈ emptyRows A p := by
      refine mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨rpos,by omega⟩,?_⟩
      intro cv
      rcases mem_union.mp cv with l|u
      · exact hs (mem_inter.mpr ⟨ht,(mem_inter.mp l).2⟩)
      · exact unpaired r ht (mem_filter.mp u).2
    refine mem_sdiff.mpr ⟨missed,?_⟩
    intro col
    obtain ⟨x,hx,y,_,_,eq⟩ := (mem_coll.mp col).2.1
    obtain ⟨xb,_,xhit⟩ := both_mem.mp hx
    exact unpaired x (mem_Icc.mpr ⟨xb.1,by omega⟩) xhit
  have penalty := card_le_card saved
  have fold := pivotFoldLocal pos pivot (by omega) free
  have total := coverFold (h := p) bound
  by_cases small : H-p ≤ 3
  · omega
  let j := (t+1)/2
  have shorter : j < H := by dsimp [j]; omega
  have clipped : S ⊆ Icc 1 (2*j) := by
    intro x hx
    obtain ⟨l,r⟩ := mem_Icc.mp (mem_inter.mp hx).1
    exact mem_Icc.mpr ⟨l,by dsimp [j]; omega⟩
  have subfree : ¬HasTriple S := by
    rintro ⟨a,ha,b,hb,c,hc,h1,h2,h3,h4,h5,h6⟩
    have leq {x : ℕ} (hx : x ∈ S) : x ≤ q := by
      have := (mem_Icc.mp (mem_inter.mp hx).1).2
      dsimp [t] at this; omega
    exact free ⟨a,(mem_inter.mp ha).2,b,(mem_inter.mp hb).2,c,(mem_inter.mp hc).2,
      leq ha,leq hb,leq hc,h1,h2,h3,(mem_inter.mp h4).2,(mem_inter.mp h5).2,(mem_inter.mp h6).2⟩
  have ind := ih j shorter S clipped subfree
  have holes : I.card+S.card = t := by
    simpa [I,Nat.card_Icc] using card_sdiff_add_card_eq_card (show S ⊆ Icc 1 t from inter_subset_left)
  have tlarge : 5*(H-p) ≤ t := by dsimp [t]; omega
  dsimp [j] at ind
  omega
theorem centeredTriple {H : ℕ} {A : Finset ℕ} (bound : A ⊆ Icc 1 (2*H))
    (rich : 5*H+24 < 4*A.card) :
    ∃ q ∈ A, H ≤ q ∧ q ≤ 2*H ∧ (∀ r, H ≤ r → r < q → r ∉ A) ∧ NearTriple A q := by
  classical
  let L := A ∩ Icc 1 H
  let R := A ∩ Icc H (2*H)
  have hasL : L.Nonempty := by
    by_contra h
    have sub : A ⊆ Ioc H (2*H) := by
      intro x hx
      have hb := mem_Icc.mp (bound hx)
      refine mem_Ioc.mpr ⟨?_,hb.2⟩
      by_contra! small
      exact h ⟨x,mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨hb.1,small⟩⟩⟩
    have := card_le_card sub
    rw [Nat.card_Ioc] at this; omega
  have hasR : R.Nonempty := by
    by_contra h
    have sub : A ⊆ Icc 1 H := by
      intro x hx
      have hb := mem_Icc.mp (bound hx)
      refine mem_Icc.mpr ⟨hb.1,?_⟩
      by_contra! big
      exact h ⟨x,mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨big.le,hb.2⟩⟩⟩
    have := card_le_card sub
    rw [Nat.card_Icc] at this; omega
  let p := L.max' hasL
  let q := R.min' hasR
  obtain ⟨hp,bp⟩ := mem_inter.mp (max'_mem L hasL)
  obtain ⟨hq,bq⟩ := mem_inter.mp (min'_mem R hasR)
  have pH : p ≤ H := (mem_Icc.mp bp).2
  have Hq : H ≤ q := (mem_Icc.mp bq).1
  have nop (x : ℕ) (hx : H ≤ x) (h' : x < q) (hA : x ∈ A) : False :=
    h'.not_ge (min'_le R x (mem_inter.mpr ⟨hA,mem_Icc.mpr ⟨hx,(mem_Icc.mp (bound hA)).2⟩⟩))
  refine ⟨q,hq,Hq,(mem_Icc.mp bq).2,nop,?_⟩
  by_contra noTri
  have gap (x : ℕ) (px : p < x) (xq : x < q) (hA : x ∈ A) : False := by
    by_cases hh : x ≤ H
    · exact px.not_ge (le_max' L x (mem_inter.mpr ⟨hA,mem_Icc.mpr ⟨(mem_Icc.mp (bound hA)).1,hh⟩⟩))
    · exact nop x (by omega) xq hA
  rcases le_or_gt (q-H) (4*(H-p)) with side|side
  · exact rich.not_ge (centerAboveLocal bound noTri hq pH Hq gap side)
  · exact rich.not_ge (centerBelowLocal bound noTri hp hq pH Hq gap side
       (fun j _ S hS h => evenBound j S hS h))
end OMA.Cipollini
namespace OMA.Four
open Finset Filter
noncomputable section
open scoped Classical
def mass (l r : ℤ) (f : ℤ → ℤ) : ℤ := ∑ x ∈ Ioc l r, f x
def bit (p : Prop) : ℤ := if p then 1 else 0
def count (l r : ℤ) (p : ℤ → Prop) := mass l r fun x => bit (p x)
theorem bit0 {p : Prop} (h : ¬p) : bit p = 0 := if_neg h
theorem bit1 {p : Prop} (h : p) : bit p = 1 := if_pos h
theorem nonneg_bit (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> omega
theorem le1_bit (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> omega
theorem mass_mono {l r : ℤ} {f g : ℤ → ℤ} (h : ∀ x, l < x → x ≤ r → f x ≤ g x) :
    mass l r f ≤ mass l r g := sum_le_sum fun x hx => h x (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2
theorem mass_eq {l r : ℤ} {f g : ℤ → ℤ} (h : ∀ x, l < x → x ≤ r → f x = g x) :
    mass l r f = mass l r g := sum_congr rfl fun x hx => h x (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2
theorem mass_add (l r : ℤ) (f g : ℤ → ℤ) : mass l r (fun x => f x+g x) = mass l r f+mass l r g := sum_add_distrib
theorem mass_sub (l r : ℤ) (f g : ℤ → ℤ) : mass l r (fun x => f x-g x) = mass l r f-mass l r g := sum_sub_distrib _ _
theorem mass_mul (l r c : ℤ) (f : ℤ → ℤ) : mass l r (fun x => c*f x) = c*mass l r f := (mul_sum _ _ _).symm
theorem mass_zero (l r : ℤ) : mass l r (fun _ => 0) = 0 := by simp [mass]
theorem mass_one {l r : ℤ} (h : l ≤ r) : mass l r (fun _ => 1) = r-l := by simp [mass,h]
theorem mass_shift (l r t : ℤ) (f : ℤ → ℤ) :
    mass l r (fun x => f (x+t)) = mass (l+t) (r+t) f := by
  apply sum_nbij' (fun x => x+t) (fun x => x-t)
  · intro x hx; obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx; apply mem_Ioc.mpr; omega
  · intro x hx; obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx; apply mem_Ioc.mpr; omega
  · intro x _; omega
  · intro x _; omega
  · intro _ _; rfl
theorem mass_split {l m r : ℤ} (h₁ : l ≤ m) (h₂ : m ≤ r) (f : ℤ → ℤ) :
    mass l r f = mass l m f + mass m r f := by
  have hu : Ioc l r = Ioc l m ∪ Ioc m r := by ext x; simp only [mem_Ioc,mem_union]; omega
  have hd : Disjoint (Ioc l m) (Ioc m r) := disjoint_left.mpr fun _ hx hy =>
    (mem_Ioc.mp hy).1.not_ge (mem_Ioc.mp hx).2
  unfold mass; rw [hu,sum_union hd]
theorem mass_subinterval {l r L R : ℤ} (h₁ : L ≤ l) (h₂ : r ≤ R) (f : ℤ → ℤ)
    (hf : ∀ x, 0 ≤ f x) : mass l r f ≤ mass L R f := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx; obtain ⟨hl,hr⟩ := mem_Ioc.mp hx; exact mem_Ioc.mpr ⟨h₁.trans_lt hl,hr.trans h₂⟩
  · exact fun x _ _ => hf x
theorem count_card (l r : ℤ) (p : ℤ → Prop) [DecidablePred p] :
    count l r p = ((Ioc l r).filter p).card  := by
  calc
    _ = ∑ x ∈ Ioc l r, (if p x then (1:ℤ) else 0) := mass_eq (fun x _ _ => by by_cases h : p x <;> simp [bit,h])
    _ = _ := by rw [sum_boole]
theorem mod_count {l r d t : ℤ} (h : l ≤ r) (hd : 0 < d) :
    count l r (fun x => x % d = t % d) = (r-t)/d - (l-t)/d := by
  rw [count_card]
  have e : ((Ioc l r).filter (fun x => x%d = t%d)).card =
      (Ioc ((l-t)/d) ((r-t)/d)).card := by
    apply card_nbij' (fun x => (x-t)/d) (fun j => d*j+t)
    · intro x hx
      obtain ⟨hb,hr⟩ := mem_filter.mp hx
      obtain ⟨hl,hx⟩ := mem_Ioc.mp hb
      have ex : d*((x-t)/d) = x-t := by
        have hh : (x-t)%d = 0 := by rw [Int.sub_emod,hr]; simp
        have := Int.emod_add_mul_ediv (x-t) d; omega
      apply mem_Ioc.mpr
      exact ⟨(Int.ediv_lt_iff_lt_mul hd).mpr (by rw [mul_comm,ex]; omega),
        Int.ediv_le_ediv hd (by omega)⟩
    · intro j hj
      dsimp only at *
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hj
      have hL := (Int.ediv_lt_iff_lt_mul hd).mp hl
      have hR := (Int.le_ediv_iff_mul_le hd).mp hr
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by rw [mul_comm] at hL; omega,by rw [mul_comm] at hR; omega⟩,
        by simp [Int.add_emod]⟩
    · intro x hx
      dsimp only
      have hr := (mem_filter.mp hx).2
      have hh : (x-t)%d = 0 := by rw [Int.sub_emod,hr]; simp
      have := Int.emod_add_mul_ediv (x-t) d; omega
    · intro j _; simp [Int.mul_ediv_cancel_left _ hd.ne']
  rw [e,Int.card_Ioc_of_le _ _ (Int.ediv_le_ediv hd (by omega))]
def Good (x : ℤ) := padicValNat 2 x.toNat % 2 = 0
def PosGood (x : ℤ) := x % 2 = 0 ∧ Good x
theorem goodOdd {x : ℤ} (h : x % 2 = 1) (hx : 0 ≤ x) : Good x := by
  unfold Good
  rw [padicValNat.eq_zero_of_not_dvd (show ¬2 ∣ x.toNat by omega)]
theorem goodDouble {x : ℤ} (hx : 0 < x) : Good (2*x) ↔ ¬Good x := by
  unfold Good
  rw [show (2*x).toNat = 2*x.toNat by omega, padicValNat.mul (by decide) (by omega),padicValNat_self]
  omega
theorem pos_mod {x : ℤ} (h : PosGood x) (hx : 0 < x) : x % 4 = 0 := by
  by_contra! bad
  have h1 := h.1
  have h2 := (goodDouble (x := x/2) (by omega)).mp (by convert h.2 using 1; omega)
  exact h2 (goodOdd (by omega) (by omega))
theorem mod8_pos {x : ℤ} (h : x % 8 = 4) (hx : 0 < x) : PosGood x := by
  refine ⟨by omega,?_⟩
  have ha := goodOdd (x := x/4) (by omega) (by omega)
  have hb := goodDouble (x := x/4) (by omega)
  have hc := goodDouble (x := x/2) (by omega)
  rw [show 2*(x/4) = x/2 by omega] at hb
  rw [show 2*(x/2) = x by omega] at hc
  tauto
theorem notGood_prefix (n : ℕ) :
    count 0 n (fun x => ¬Good x) = count 0 (n/2 : ℕ) Good := by
  rw [count_card,count_card]
  apply congrArg Nat.cast
  apply card_nbij' (fun x => x/2) (fun y => 2*y)
  · intro x hx
    dsimp only at *
    obtain ⟨hb,hh⟩ := mem_filter.mp hx
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hb
    have he : x % 2 = 0 := by by_contra! h; exact hh (goodOdd (by omega) hl.le)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
    have hx := goodDouble (x := x/2) (by omega)
    rw [show 2*(x/2) = x by omega] at hx
    tauto
  · intro y hy
    dsimp only at *
    obtain ⟨hb,hh⟩ := mem_filter.mp hy
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hb
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,fun h => (goodDouble hl).mp h hh⟩
  · intro x hx
    dsimp only at *
    obtain ⟨hb,hh⟩ := mem_filter.mp hx
    have hp := (mem_Ioc.mp hb).1
    by_contra! h; exact hh (goodOdd (by omega) hp.le)
  · intro y _; dsimp only; omega
theorem good_prefix (n : ℕ) :
    |3*count 0 n Good-2*n| ≤ (Nat.log 2 n : ℤ)+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n
      · simp [count,mass]
      · have he : Ioc (0:ℤ) 1 = {1} := by ext x; simp; omega
        have hg := goodOdd (x := 1) (by decide) (by decide)
        have hval : count 0 1 Good = 1 := by unfold count mass; rw [he,sum_singleton,bit1 hg]
        norm_num [hval]
    have hcov : count 0 n Good + count 0 n (fun x => ¬Good x) = n := by
      unfold count; rw [← mass_add]
      calc
        _ = mass 0 n (fun _ => 1) := mass_eq (fun x _ _ => by by_cases h : Good x <;> simp [bit,h])
        _ = _ := by rw [mass_one (by positivity),sub_zero]
    have hp := ih (n/2) (by omega)
    rw [Nat.log_div_base] at hp
    have hlog : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using not_lt.mp hn)
    rw [notGood_prefix] at hcov
    rw [abs_le] at hp ⊢
    omega
end
end OMA.Four
namespace OMA.Four
open Finset Filter
open scoped Classical
noncomputable section
theorem count_nonneg (l r : ℤ) (p : ℤ → Prop) : 0 ≤ count l r p := by rw [count_card]; positivity
theorem count_mono {l r : ℤ} {p q : ℤ → Prop} (h : ∀ x, l < x → x ≤ r → p x → q x) :
    count l r p ≤ count l r q := mass_mono (fun x hl hr => by
      by_cases hp : p x
      · rw [bit1 hp,bit1 (h x hl hr hp)]
      · rw [bit0 hp]; exact nonneg_bit _)
theorem count_eq {l r : ℤ} {p q : ℤ → Prop} (h : ∀ x, l < x → x ≤ r → (p x ↔ q x)) :
    count l r p = count l r q := mass_eq (fun x hl hr => congrArg bit (propext (h x hl hr)))
theorem count_split {l m r : ℤ} (h₁ : l ≤ m) (h₂ : m ≤ r) (p : ℤ → Prop) :
    count l r p = count l m p+count m r p := mass_split h₁ h₂ _
theorem count_part (l r : ℤ) (p q : ℤ → Prop) :
    count l r p = count l r (fun x => p x ∧ q x)+count l r (fun x => p x ∧ ¬q x) := by
  unfold count; rw [← mass_add]
  apply mass_eq; intro x _ _
  by_cases hp : p x <;> by_cases hq : q x <;> simp [bit,hp,hq]
theorem count_total {l r : ℤ} (hr : l ≤ r) (p : ℤ → Prop) :
    count l r p+count l r (fun x => ¬p x) = r-l := by
  unfold count; rw [← mass_add,← mass_one hr]
  apply mass_eq; intro x _ _; by_cases h : p x <;> simp [bit,h]
theorem count_subinterval {l r L R : ℤ} (h₁ : L ≤ l) (h₂ : r ≤ R) (p : ℤ → Prop) :
    count l r p ≤ count L R p := mass_subinterval h₁ h₂ _ (fun _ => nonneg_bit _)
theorem count_shift (l r d : ℤ) (p : ℤ → Prop) :
    count l r (fun x => p (x+d)) = count (l+d) (r+d) p := mass_shift l r d (fun x => bit (p x))
theorem count_dilate (l r d : ℤ) (hd : 0 < d) (p : ℤ → Prop) :
    count l r (fun x => x%d=0 ∧ p x) = count (l/d) (r/d) (fun x => p (d*x)) := by
  rw [count_card,count_card]; apply congrArg Nat.cast
  apply card_nbij' (fun x => x/d) (fun j => d*j)
  · intro x hx
    dsimp only at *
    obtain ⟨hb,hm,hp⟩ := mem_filter.mp hx
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hb
    apply mem_filter.mpr
    have he : d*(x/d) = x := by have := Int.emod_add_mul_ediv x d; omega
    exact ⟨mem_Ioc.mpr ⟨(Int.ediv_lt_iff_lt_mul hd).mpr (by rw [mul_comm,he]; omega),Int.ediv_le_ediv hd hr⟩,by rw [he]; exact hp⟩
  · intro j hj
    dsimp only at *
    obtain ⟨hb,hp⟩ := mem_filter.mp hj
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hb
    apply mem_filter.mpr
    have hL := (Int.ediv_lt_iff_lt_mul hd).mp hl
    have hR := (Int.le_ediv_iff_mul_le hd).mp hr
    rw [mul_comm j d] at hL hR
    exact ⟨mem_Ioc.mpr ⟨hL,hR⟩,by simp,hp⟩
  · intro x hx
    have hh := (mem_filter.mp hx).2.1
    dsimp only
    have := Int.emod_add_mul_ediv x d; omega
  · intro j _; simp [Int.mul_ediv_cancel_left _ hd.ne']
theorem mod2_count {l r : ℤ} (h : l ≤ r) (t : ℤ) :
    |2*count l r (fun x => x%2=t%2)-(r-l)| ≤ 1 := by
  rw [mod_count h (by decide),abs_le]; omega
theorem mod4_count {l r : ℤ} (h : l ≤ r) (t : ℤ) :
    |4*count l r (fun x => x%4=t%4)-(r-l)| ≤ 3 := by
  rw [mod_count h (by decide),abs_le]; omega
def err (N : ℕ) : ℤ := 16*((Nat.log 2 N : ℤ)+4)
theorem err_pos (N : ℕ) : 64 ≤ err N := by unfold err; omega
theorem good_count {N : ℕ} {l r : ℤ} (h₀ : 0 ≤ l) (h : l ≤ r) (hr : r ≤ N) :
    |3*count l r Good - 2*(r-l)| ≤ 2*((Nat.log 2 N : ℤ)+1) := by
  have hp := good_prefix l.toNat
  have hq := good_prefix r.toNat
  have hl' : (l.toNat : ℤ) = l := by omega
  have hr' : (r.toNat : ℤ) = r := by omega
  rw [hl'] at hp; rw [hr'] at hq
  have hs := count_split h₀ h Good
  have hlN : l.toNat ≤ N := by omega
  have hrN : r.toNat ≤ N := by omega
  have hlog := Nat.log_mono_right (b := 2) hlN
  have hlog' := Nat.log_mono_right (b := 2) hrN
  rw [abs_le] at hp hq ⊢; omega
theorem pos_count {N : ℕ} {l r : ℤ} (h₀ : 0 ≤ l) (h : l ≤ r) (hr : r ≤ N) :
    |6*count l r PosGood - (r-l)| ≤ err N := by
  have hg := good_count h₀ h hr
  have ho := mod2_count h 1
  have hs := count_part l r Good (fun x => x%2=0)
  have he : count l r (fun x => Good x ∧ x%2=0) = count l r PosGood :=
    count_eq fun _ _ _ => and_comm
  have he' : count l r (fun x => Good x ∧ ¬x%2=0) = count l r (fun x => x%2=1%2) := by
    apply count_eq; intro x hx _
    constructor
    · intro hh; omega
    · intro hh; exact ⟨goodOdd (by omega) (by omega),by omega⟩
  rw [he,he'] at hs
  rw [abs_le] at hg ho ⊢; unfold err; omega
theorem count_nat {A : Finset ℕ} {n : ℕ} (ha : A ⊆ Icc 1 n) :
    count 0 n (fun x => x.toNat ∈ A) = A.card := by
  rw [count_card]; apply congrArg Nat.cast
  apply card_nbij' Int.toNat Nat.cast
  · intro x hx; exact (mem_filter.mp hx).2
  · intro x hx; obtain ⟨h1,h2⟩ := mem_Icc.mp (ha hx)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by exact_mod_cast h2⟩,by simpa using hx⟩
  · intro x hx; have := (mem_Ioc.mp (mem_filter.mp hx).1).1; omega
  · intro x _; simp
theorem count_nat_filter {n : ℕ} (p : ℕ → Prop) :
    count 0 n (fun x => p x.toNat) = ((Icc 1 n).filter p).card := by
  rw [← count_nat (filter_subset p (Icc 1 n))]; apply count_eq
  intro x hl hr; simp only [mem_filter,mem_Icc]; constructor
  · intro hp; exact ⟨⟨by omega,by omega⟩,hp⟩
  · exact And.right
end
end OMA.Four
namespace OMA.Four
open Finset Filter
open scoped Classical
noncomputable section
abbrev oddZ (x : ℤ) := x%2=1
abbrev blank (p : ℤ → Prop) (x : ℤ) := ¬p x ∧ ¬p (2*x)
abbrev oddHole (p : ℤ → Prop) (x : ℤ) := oddZ x ∧ ¬p x
abbrev gHole (p : ℤ → Prop) (x : ℤ) := Good x ∧ ¬p x
abbrev posHole (p : ℤ → Prop) (x : ℤ) := PosGood x ∧ ¬p x
abbrev independent (p : ℤ → Prop) := ∀ x, 0 < x → p x → ¬p (2*x)
theorem odds_minus {l r : ℤ} (p : ℤ → Prop) :
    count l r (fun x => p x ∧ oddZ x)+count l r (oddHole p) = count l r oddZ := by
  have ht := count_part l r oddZ p
  rw [count_eq (p := fun x => p x ∧ oddZ x) (q := fun x => oddZ x ∧ p x) (fun _ _ _ => and_comm)]
  exact ht.symm
theorem hole_parts {l r : ℤ} (hl : 0 ≤ l) (p : ℤ → Prop) :
    count l r (oddHole p)+count l r (posHole p) = count l r (gHole p) := by
  unfold count; rw [← mass_add]; apply mass_eq
  intro x hx _
  by_cases he : oddZ x
  · have hg := goodOdd he (by omega)
    have hp : ¬PosGood x := fun h => by have := h.1; dsimp [oddZ] at he; omega
    unfold oddHole posHole gHole bit; split_ifs <;> tauto
  · have hre : x%2=0 := by dsimp [oddZ] at he; omega
    simp [bit,oddHole,posHole,gHole,he,PosGood,hre]
theorem capacity {t : ℤ} (ht : 0 ≤ t) (p : ℤ → Prop) (ind : independent p) :
    count 0 (2*t) p + count t (2*t) (gHole p) +
      count 0 t (fun x => Good x ∧ blank p x) = count 0 (2*t) Good := by
  let gp := fun x => Good x ∧ p x
  let gd := fun x => Good x ∧ p (2*x)
  have ht' := count_part 0 (2*t) p Good
  have hneg : count 0 (2*t) (fun x => p x ∧ ¬Good x) = count 0 t gd := by
    calc
      _ = count 0 (2*t) (fun x => x%2=0 ∧ (p x ∧ ¬Good x)) := count_eq (fun x hl _ => by
        constructor
        · intro hh
          have he : x%2=0 := by by_contra! bad; exact hh.2 (goodOdd (by omega) hl.le)
          exact ⟨he,hh⟩
        · exact And.right)
      _ = _ := by
        rw [count_dilate _ _ 2 (by decide),show (0:ℤ)/2=0 by decide,show 2*t/2=t by omega]
        apply count_eq; intro x hx _
        have he := goodDouble hx
        dsimp only [gd]; tauto
  have hc : count 0 (2*t) (fun x => p x ∧ Good x) = count 0 (2*t) gp := count_eq (fun _ _ _ => and_comm)
  rw [hc,hneg,count_split ht (by omega) gp] at ht'
  have ha : count 0 t gp + count 0 t gd + count 0 t (fun x => Good x ∧ blank p x) = count 0 t Good := by
    unfold count; rw [← mass_add,← mass_add]; apply mass_eq
    intro x hx _; have hi := ind x hx
    dsimp only [gp,gd]
    by_cases a : p x <;> by_cases b : p (2*x) <;> by_cases c : Good x <;> simp_all [bit]
  have hb := count_part t (2*t) Good p
  have hh := count_split ht (by omega : t ≤ 2*t) Good
  change _ = count t (2*t) gp + count t (2*t) (gHole p) at hb
  omega
theorem interval_budget {t : ℤ} (ht : 0 ≤ t) (p : ℤ → Prop) (ind : independent p) :
    count 0 (32*t) p + count (16*t) (32*t) (oddHole p) + count (8*t) (16*t) (blank p) =
      16*t+count 0 (8*t) p := by
  have h₁ := count_split (by omega : 0 ≤ 8*t) (by omega : 8*t ≤ 32*t) p
  have h₂ := count_split (by omega : 8*t ≤ 16*t) (by omega : 16*t ≤ 32*t) p
  have ho := odds_minus (l := 16*t) (r := 32*t) p
  have hn := mod_count (t := 1) (l := 16*t) (r := 32*t) (by omega) (show (0:ℤ)<2 by decide)
  change count (16*t) (32*t) oddZ = _ at hn
  have hp := count_part (16*t) (32*t) p oddZ
  have he : count (16*t) (32*t) (fun x => p x ∧ ¬oddZ x) =
      count (8*t) (16*t) (fun x => p (2*x)) := by
    calc
      _ = count (16*t) (32*t) (fun x => x%2=0 ∧ p x) := count_eq (fun x _ _ => by dsimp only [oddZ]; constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by first | assumption | omega,by first | assumption | omega⟩)
      _ = _ := by rw [count_dilate _ _ 2 (by decide)]; congr 1 <;> omega
  have cover : count (8*t) (16*t) p + count (8*t) (16*t) (fun x => p (2*x)) +
      count (8*t) (16*t) (blank p) = 8*t := by
    unfold count; rw [← mass_add,← mass_add]
    calc
      _ = mass (8*t) (16*t) (fun _ => 1) := mass_eq (fun x hx _ => by
        have hi := ind x (by omega)
        by_cases a : p x <;> by_cases b : p (2*x) <;> simp_all [bit])
      _ = _ := by rw [mass_one (by omega)]; omega
  omega
theorem lower_budget {t : ℤ} (ht : 0 ≤ t) (p : ℤ → Prop) (ind : independent p) :
    count 0 (8*t) p + count (4*t) (8*t) (oddHole p) ≤ 4*t + count 0 (2*t) (fun x => p (4*x)) := by
  have hg := count_part 0 (8*t) p oddZ
  have ho := count_split (by omega : 0 ≤ 4*t) (by omega : 4*t ≤ 8*t) (fun x => p x ∧ oddZ x)
  have hhi := odds_minus (l := 4*t) (r := 8*t) p
  have h1 := mod_count (t := 1) (l := 4*t) (r := 8*t) (by omega) (show (0:ℤ)<2 by decide)
  have h2 := mod_count (t := 1) (l := 0) (r := 4*t) (by omega) (show (0:ℤ)<2 by decide)
  change count (4*t) (8*t) oddZ = _ at h1
  change count 0 (4*t) oddZ = _ at h2
  have hev : count 0 (8*t) (fun x => p x ∧ ¬oddZ x) = count 0 (4*t) (fun x => p (2*x)) := by
    calc
      _ = count 0 (8*t) (fun x => x%2=0 ∧ p x) := count_eq (fun x _ _ => by dsimp only [oddZ]; constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by first | assumption | omega,by first | assumption | omega⟩)
      _ = _ := by rw [count_dilate _ _ 2 (by decide)]; congr 1 <;> omega
  have hsplit := count_part 0 (4*t) (fun x => p (2*x)) oddZ
  have h4 : count 0 (4*t) (fun x => p (2*x) ∧ ¬oddZ x) = count 0 (2*t) (fun x => p (4*x)) := by
    calc
      _ = count 0 (4*t) (fun x => x%2=0 ∧ p (2*x)) := count_eq (fun x _ _ => by dsimp only [oddZ]; constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by first | assumption | omega,by first | assumption | omega⟩)
      _ = _ := by
        rw [count_dilate _ _ 2 (by decide),show (0:ℤ)/2=0 by decide,show 4*t/2=2*t by omega]
        apply count_eq; intro x _ _; rw [show 2*(2*x)=4*x by omega]
  have hp : count 0 (4*t) (fun x => p x ∧ oddZ x) + count 0 (4*t) (fun x => p (2*x) ∧ oddZ x) ≤ count 0 (4*t) oddZ := by
    unfold count; rw [← mass_add]; apply mass_mono; intro x hx _
    have hi := ind x hx
    unfold bit; split_ifs <;> first | omega | tauto
  omega
end
end OMA.Four
namespace OMA.Four
open Finset Filter
open scoped Classical
noncomputable section
def blocked (l r : ℤ) (p : ℤ → Prop) (a b c d : ℤ) :=
  ∀ y, l < y → y ≤ r → ¬(p (y+a) ∧ p (y+b) ∧ p (y+c) ∧ p (y+d))
theorem count_cover4 {l r : ℤ} {s p q v w : ℤ → Prop}
    (hh : ∀ x, l < x → x ≤ r → s x → p x ∨ q x ∨ v x ∨ w x) :
    count l r s ≤ count l r p + count l r q + count l r v + count l r w := by
  unfold count; rw [← mass_add,← mass_add,← mass_add]
  apply mass_mono; intro x hx hr
  have h := hh x hx hr
  by_cases hs : s x
  · rcases h hs with h|h|h|h <;> rw [bit1 hs,bit1 h] <;>
      linarith [nonneg_bit (p x),nonneg_bit (q x),nonneg_bit (v x),nonneg_bit (w x)]
  · rw [bit0 hs]; linarith [nonneg_bit (p x),nonneg_bit (q x),nonneg_bit (v x),nonneg_bit (w x)]
theorem charge {l r a b c d : ℤ} {p S P Q V W : ℤ → Prop}
    (bl : blocked l r p a b c d)
    (hp : ∀ y, l < y → y ≤ r → S y → P (y+a) ∧ Q (y+b) ∧ V (y+c) ∧ W (y+d)) :
    count l r S ≤ count (l+a) (r+a) (fun x => P x ∧ ¬p x) +
      count (l+b) (r+b) (fun x => Q x ∧ ¬p x) + count (l+c) (r+c) (fun x => V x ∧ ¬p x) +
      count (l+d) (r+d) (fun x => W x ∧ ¬p x) := by
  have hh := count_cover4 (s := S) (p := fun y => P (y+a) ∧ ¬p (y+a))
    (q := fun y => Q (y+b) ∧ ¬p (y+b)) (v := fun y => V (y+c) ∧ ¬p (y+c))
    (w := fun y => W (y+d) ∧ ¬p (y+d)) (l := l) (r := r) (by
      intro y hl hr hs; have := bl y hl hr; have := hp y hl hr hs; tauto)
  simpa only [← count_shift] using hh
theorem pos_shift {n : ℕ} {l r a : ℤ} (hl : 0 ≤ l+a) (h : l ≤ r) (hr : r+a ≤ n) :
    |6*count l r (fun y => PosGood (y+a))-(r-l)| ≤ err n := by
  rw [count_shift]; simpa only [add_sub_add_right_eq_sub] using
    (pos_count hl (by omega) hr)
def clean (a b c : ℤ) := a%4≠0 ∧ b%4≠0 ∧ c%4≠0 ∧ a%4≠b%4 ∧ a%4≠c%4 ∧ b%4≠c%4
set_option maxHeartbeats 3000000 in
theorem residue_rule {n : ℕ} {t a b c : ℤ} {p : ℤ → Prop} (ht : 0 ≤ t) (hn : 32*t=n)
    (ha : 0 ≤ a ∧ a ≤ 8*t) (hb : 0 ≤ b ∧ b ≤ 8*t) (hc : 0 ≤ c ∧ c ≤ 8*t)
    (bl : blocked (16*t) (24*t) p 0 a b c)
    (tight : 96*count (16*t) (32*t) (gHole p) + 100*err n < 32*t) : clean a b c := by
  let U := count (16*t) (32*t) (gHole p)
  let O := count (16*t) (32*t) (oddHole p)
  let E := count (16*t) (32*t) (posHole p)
  have parts : O+E=U := hole_parts (by omega) p
  have hO : 0 ≤ O := count_nonneg _ _ _
  have hE : 0 ≤ E := count_nonneg _ _ _
  have herr := err_pos n
  change 96*U + 100*err n < 32*t at tight
  have oc (d : ℤ) (hd : 0 ≤ d ∧ d ≤ 8*t) :
      count (16*t+d) (24*t+d) (oddHole p) ≤ O := count_subinterval (by omega) (by omega) _
  have ec (d : ℤ) (hd : 0 ≤ d ∧ d ≤ 8*t) :
      count (16*t+d) (24*t+d) (posHole p) ≤ E := count_subinterval (by omega) (by omega) _
  have pp (d : ℤ) (hd : 0 ≤ d ∧ d ≤ 8*t) :
      8*t-err n ≤ 6*count (16*t) (24*t) (fun y => PosGood (y+d)) := by
    have hh := pos_shift (n := n) (l := 16*t) (r := 24*t) (a := d) (by omega) (by omega) (by omega)
    rw [abs_le] at hh; omega
  have allEven (h₁ : a%2=0) (h₂ : b%2=0) (h₃ : c%2=0) : False := by
    have h := charge (S := oddZ) (P := oddZ) (Q := oddZ) (V := oddZ) (W := oddZ) bl (by
      intro x _ _ hx; dsimp [oddZ] at *; omega)
    have hh := mod2_count (l := 16*t) (r := 24*t) (by omega) 1
    change |2*count (16*t) (24*t) oddZ - _| ≤ 1 at hh
    rw [abs_le] at hh
    change _ ≤ count _ _ (oddHole p)+count _ _ (oddHole p)+count _ _ (oddHole p)+count _ _ (oddHole p) at h
    have := oc 0 (by omega); have := oc a ha; have := oc b hb; have := oc c hc
    omega
  have one (i j k v : ℤ) (hi : 0 ≤ i ∧ i ≤ 8*t) (hj : 0 ≤ j ∧ j ≤ 8*t)
      (hk : 0 ≤ k ∧ k ≤ 8*t) (hv : 0 ≤ v ∧ v ≤ 8*t)
      (bb : blocked (16*t) (24*t) p i j k v)
      (hj' : i%2 ≠ j%2) (hk' : i%2 ≠ k%2) (hv' : i%2 ≠ v%2) : False := by
    have h := charge (S := fun y => PosGood (y+i)) (P := PosGood) (Q := oddZ) (V := oddZ) (W := oddZ) bb (by
      intro y _ _ h; refine ⟨h,?_⟩; have := h.1; dsimp only [oddZ]; omega)
    change _ ≤ count _ _ (posHole p)+count _ _ (oddHole p)+count _ _ (oddHole p)+count _ _ (oddHole p) at h
    have := ec i hi; have := oc j hj; have := oc k hk; have := oc v hv; have := pp i hi
    omega
  have two (i j k v : ℤ) (hi : 0 ≤ i ∧ i ≤ 8*t) (hj : 0 ≤ j ∧ j ≤ 8*t)
      (hk : 0 ≤ k ∧ k ≤ 8*t) (hv : 0 ≤ v ∧ v ≤ 8*t)
      (bb : blocked (16*t) (24*t) p i j k v)
      (hij : i%4 = j%4) (hk' : i%2 ≠ k%2) (hv' : i%2 ≠ v%2) : False := by
    let B := fun y => PosGood (y+i) ∧ PosGood (y+j)
    have h := charge (S := B) (P := PosGood) (Q := PosGood) (V := oddZ) (W := oddZ) bb (by
      intro y _ _ ⟨h1,h2⟩; refine ⟨h1,h2,?_⟩; have := h1.1; dsimp only [oddZ]; omega)
    change _ ≤ count _ _ (posHole p)+count _ _ (posHole p)+count _ _ (oddHole p)+count _ _ (oddHole p) at h
    have := ec i hi; have := ec j hj; have := oc k hk; have := oc v hv
    have pi := pp i hi; have pj := pp j hj
    have hu : count (16*t) (24*t) (fun y => PosGood (y+i)) + count (16*t) (24*t) (fun y => PosGood (y+j)) ≤
        count (16*t) (24*t) B + count (16*t) (24*t) (fun y => y%4=(-i)%4) := by
      unfold count; rw [← mass_add,← mass_add]; apply mass_mono
      intro y hy _; dsimp only [B]
      by_cases h1 : PosGood (y+i) <;> by_cases h2 : PosGood (y+j)
      all_goals try have h3 := pos_mod h1 (by omega)
      all_goals try have h4 := pos_mod h2 (by omega)
      all_goals by_cases h5 : y%4=(-i)%4 <;> simp [bit, h1, h2, h5] <;> omega
    have hh := mod4_count (l := 16*t) (r := 24*t) (by omega) (-i)
    rw [abs_le] at hh
    omega
  
  by_contra bad
  unfold clean at bad
  by_cases haeven : a%2=0
  · by_cases hbeven : b%2=0
    · by_cases hceven : c%2=0
      · exact allEven haeven hbeven hceven
      · exact one c 0 a b hc (by omega) ha hb (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
    · by_cases hceven : c%2=0
      · exact one b 0 a c hb (by omega) ha hc (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
      · by_cases dup : 0%4 = a%4
        · exact two 0 a b c (by omega) ha hb hc (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
        · exact two b c 0 a hb hc (by omega) ha (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
  · by_cases hbeven : b%2=0
    · by_cases hceven : c%2=0
      · exact one a 0 b c ha (by omega) hb hc (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
      · by_cases dup : 0%4 = b%4
        · exact two 0 b a c (by omega) hb ha hc (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
        · exact two a c 0 b ha hc (by omega) hb (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
    · by_cases hceven : c%2=0
      · by_cases dup : 0%4 = c%4
        · exact two 0 c a b (by omega) hc ha hb (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
        · exact two a b 0 c ha hb (by omega) hc (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
      · exact one 0 a b c (by omega) ha hb hc (by intro y hy hr; have := bl y hy hr; tauto) (by omega) (by omega) (by omega)
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
abbrev rTwo (v : ℤ) := v%4=2
abbrev occupied (p : ℤ → Prop) (v : ℤ) := rTwo v ∧ p v
abbrev qualifies (d v : ℤ) := PosGood (v+d)
abbrev proposal (p : ℤ → Prop) (d v : ℤ) := occupied p v ∧ qualifies d v
theorem two_of_qual {d v : ℤ} (hd : d%4=2) (hv : 0<v+d) (hq : qualifies d v) : rTwo v := by
  have := pos_mod hq hv; unfold rTwo; omega
theorem pair_qual {d v : ℤ} (hd : d%4=2) (h1 : 0 < v+d) (h2 : 0 < v+(-d)) (hv : rTwo v) :
    qualifies d v ∨ qualifies (-d) v := by
  dsimp only [rTwo] at hv
  by_cases h : (v+d)%8=4
  · exact Or.inl (mod8_pos h h1)
  · exact Or.inr (mod8_pos (by omega) h2)
theorem miss_one {n : ℕ} {l r d : ℤ} (hlr : l≤r) (hlo : 0 ≤ l+d) (hhi : r+d≤n) (hd : d%4=2) (p : ℤ → Prop) :
    12*(2*count l r (occupied p)-count l r (proposal p d)) ≤ 4*(r-l)+10*err n := by
  have hp : 2*count l r (occupied p)-count l r (proposal p d) ≤ 2*count l r rTwo-count l r (qualifies d) := by
    unfold count; rw [← mass_mul,← mass_mul,← mass_sub,← mass_sub]
    apply mass_mono; intro x hx _
    have hq := two_of_qual (v := x) hd (by omega)
    by_cases ha : rTwo x <;> by_cases hb : p x <;> by_cases hc : qualifies d x <;> simp [bit,proposal,occupied,ha,hb,hc] <;> first | (split_ifs <;> omega) | tauto
  have hm := mod4_count hlr 2
  change |4*count l r rTwo - _| ≤ 3 at hm
  have hg := pos_shift (l := l) (r := r) (a := d) hlo hlr hhi
  change |6*count l r (qualifies d)-_| ≤ err n at hg
  rw [abs_le] at hm hg; have := err_pos n; omega
theorem miss_two {n : ℕ} {l r d e : ℤ} (hlr : l≤r) (hd : d%4=2) (he : e%4=2)
    (ld : 0 ≤ l+d) (rd : r+d≤n) (le' : 0 ≤ l+e) (re : r+e≤n) (p : ℤ → Prop) :
    12*(2*count l r (occupied p)-count l r (proposal p d)-count l r (proposal p e)) ≤ 2*(r-l)+10*err n := by
  have hp : 2*count l r (occupied p)-count l r (proposal p d)-count l r (proposal p e) ≤
      2*count l r rTwo-count l r (qualifies d)-count l r (qualifies e) := by
    unfold count; rw [← mass_mul,← mass_mul,← mass_sub,← mass_sub,← mass_sub,← mass_sub]
    apply mass_mono; intro x hx _
    have h1 := two_of_qual (v := x) hd (by omega); have h2 := two_of_qual (v := x) he (by omega)
    by_cases ha : rTwo x <;> by_cases hb : p x <;> by_cases hc : qualifies d x <;> by_cases hh : qualifies e x <;>
      simp [bit,proposal,occupied,ha,hb,hc,hh] <;> first | (split_ifs <;> omega) | tauto
  have hm := mod4_count hlr 2
  change |4*count l r rTwo - _| ≤ 3 at hm
  have hg := pos_shift (l := l) (r := r) (a := d) ld hlr rd
  have hf := pos_shift (l := l) (r := r) (a := e) le' hlr re
  change |6*count l r (qualifies d)-_| ≤ err n at hg
  change |6*count l r (qualifies e)-_| ≤ err n at hf
  rw [abs_le] at hm hg hf; have := err_pos n; omega
theorem paid_pair {l r d : ℤ} (hd : d%4=2) (h1 : 0 ≤ l+d) (h2 : 0 ≤ l-d) (p : ℤ → Prop) :
    count l r (occupied p) ≤ count l r (proposal p d)+count l r (proposal p (-d)) := by
  unfold count; rw [← mass_add]; apply mass_mono; intro x hx _
  by_cases ho : occupied p x
  · have := pair_qual hd (by omega : 0<x+d) (by omega) ho.1
    rcases this with h|h
    · rw [bit1 ho,bit1 (show proposal p d x from ⟨ho,h⟩)]; have := nonneg_bit (proposal p (-d) x); omega
    · rw [bit1 ho,bit1 (show proposal p (-d) x from ⟨ho,h⟩)]; have := nonneg_bit (proposal p d x); omega
  · rw [bit0 ho]; exact add_nonneg (nonneg_bit _) (nonneg_bit _)
theorem miss_three {n : ℕ} {l r d e : ℤ} (hlr : l≤r) (hd : d%4=2) (he : e%4=2)
    (ld : 0 ≤ l+d) (ld' : 0 ≤ l-d) (le' : 0 ≤ l+e) (re : r+e≤n) (p : ℤ → Prop) :
    12*(2*count l r (occupied p)-count l r (proposal p d)-count l r (proposal p (-d))-count l r (proposal p e)) ≤
      (r-l)+10*err n := by
  have hpair := paid_pair (r := r) hd ld ld' p
  have hp : count l r (occupied p)-count l r (proposal p e) ≤ count l r rTwo-count l r (qualifies e) := by
    unfold count; rw [← mass_sub,← mass_sub]; apply mass_mono; intro x hx _
    have hq := two_of_qual (v := x) he (by omega)
    by_cases ha : rTwo x <;> by_cases hb : p x <;> by_cases hc : qualifies e x <;> simp [bit,proposal,occupied,ha,hb,hc] <;> first | (split_ifs <;> omega) | tauto
  have hm := mod4_count hlr 2
  change |4*count l r rTwo - _| ≤ 3 at hm
  have hg := pos_shift (l := l) (r := r) (a := e) le' hlr re
  change |6*count l r (qualifies e)-_| ≤ err n at hg
  rw [abs_le] at hm hg; have := err_pos n; omega
theorem proposal_hole {p : ℤ → Prop} {i j k v y : ℤ} (hi : 0<y+i) (hj : 0<y+j) (hk : 0<y+k) (hv : 0<y+v)
    (hkj : k%2 ≠ i%2) (hvj : v%2 ≠ i%2)
    (bb : ¬(p (y+i) ∧ p (y+j) ∧ p (y+k) ∧ p (y+v))) (h : proposal p (j-i) (y+i)) :
    gHole p (y+i) ∨ gHole p (y+j) ∨ gHole p (y+k) ∨ gHole p (y+v) := by
  obtain ⟨⟨hr, hp⟩, hq⟩ := h
  change PosGood (y+i+(j-i)) at hq
  rw [show y+i+(j-i)=y+j by omega] at hq
  dsimp only [rTwo] at hr
  have h1 := goodOdd (x := y+k) (by omega) hk.le
  have h2 := goodOdd (x := y+v) (by omega) hv.le
  have h3 := hq.2; unfold gHole; tauto
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000 in
theorem unique_proposals {p : ℤ → Prop} {l r i j k v : ℤ}
    (hh : ∀ y, l<y → 0<y+i ∧ 0<y+j ∧ 0<y+k ∧ 0<y+v)
    (cl : i%4≠j%4 ∧ i%4≠k%4 ∧ i%4≠v%4 ∧ j%4≠k%4 ∧ j%4≠v%4 ∧ k%4≠v%4)
    (hij : i%2=j%2) (hkv : k%2=v%2) (hik : i%2≠k%2)
    (bl : blocked l r p i j k v) :
    count (l+i) (r+i) (proposal p (j-i)) + count (l+j) (r+j) (proposal p (i-j)) + count (l+k) (r+k) (proposal p (v-k)) + count (l+v) (r+v) (proposal p (k-v)) ≤ count (l+i) (r+i) (gHole p) + count (l+j) (r+j) (gHole p) + count (l+k) (r+k) (gHole p) + count (l+v) (r+v) (gHole p) := by
  rw [← count_shift l r i (proposal p (j-i))]
  rw [← count_shift l r i (gHole p)]
  rw [← count_shift l r j (proposal p (i-j))]
  rw [← count_shift l r j (gHole p)]
  rw [← count_shift l r k (proposal p (v-k))]
  rw [← count_shift l r k (gHole p)]
  rw [← count_shift l r v (proposal p (k-v))]
  rw [← count_shift l r v (gHole p)]
  unfold count; repeat rw [← mass_add]
  apply mass_mono; intro y hy hyr
  obtain ⟨hi,hj,hk,hv⟩ := hh y hy
  have b := bl y hy hyr
  have c0 (h : proposal p (j-i) (y+i)) : gHole p (y+i) ∨ gHole p (y+j) ∨ gHole p (y+k) ∨ gHole p (y+v) := by
    have result := proposal_hole hi hj hk hv (by clear * - hij hkv hik; omega) (by clear * - hij hkv hik; omega) (by rintro ⟨hp0,hp1,hp2,hp3⟩; exact b ⟨hp0,hp1,hp2,hp3⟩) h
    rcases result with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have c1 (h : proposal p (i-j) (y+j)) : gHole p (y+i) ∨ gHole p (y+j) ∨ gHole p (y+k) ∨ gHole p (y+v) := by
    have result := proposal_hole hj hi hk hv (by clear * - hij hkv hik; omega) (by clear * - hij hkv hik; omega) (by rintro ⟨hp1,hp0,hp2,hp3⟩; exact b ⟨hp0,hp1,hp2,hp3⟩) h
    rcases result with h|h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have c2 (h : proposal p (v-k) (y+k)) : gHole p (y+i) ∨ gHole p (y+j) ∨ gHole p (y+k) ∨ gHole p (y+v) := by
    have result := proposal_hole hk hv hi hj (by clear * - hij hkv hik; omega) (by clear * - hij hkv hik; omega) (by rintro ⟨hp2,hp3,hp0,hp1⟩; exact b ⟨hp0,hp1,hp2,hp3⟩) h
    rcases result with h|h|h|h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have c3 (h : proposal p (k-v) (y+v)) : gHole p (y+i) ∨ gHole p (y+j) ∨ gHole p (y+k) ∨ gHole p (y+v) := by
    have result := proposal_hole hv hk hi hj (by clear * - hij hkv hik; omega) (by clear * - hij hkv hik; omega) (by rintro ⟨hp3,hp2,hp0,hp1⟩; exact b ⟨hp0,hp1,hp2,hp3⟩) h
    rcases result with h|h|h|h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases h0 : proposal p (j-i) (y+i)
  · have hiR := h0.1.1
    dsimp only [rTwo] at hiR
    have h1 : ¬(proposal p (i-j) (y+j)) := fun h => by have hr := h.1.1; dsimp only [rTwo] at hr; clear * - cl hiR hr; omega
    have h2 : ¬(proposal p (v-k) (y+k)) := fun h => by have hr := h.1.1; dsimp only [rTwo] at hr; clear * - cl hiR hr; omega
    have h3 : ¬(proposal p (k-v) (y+v)) := fun h => by have hr := h.1.1; dsimp only [rTwo] at hr; clear * - cl hiR hr; omega
    rcases c0 h0 with hh|hh|hh|hh <;> simp only [bit1 h0, bit0 h1, bit0 h2, bit0 h3, bit1 hh] <;> linarith only [nonneg_bit (gHole p (y+i)), nonneg_bit (gHole p (y+j)), nonneg_bit (gHole p (y+k)), nonneg_bit (gHole p (y+v))]
  · skip
    by_cases h1 : proposal p (i-j) (y+j)
    · have hiR := h1.1.1
      dsimp only [rTwo] at hiR
      have h2 : ¬(proposal p (v-k) (y+k)) := fun h => by have hr := h.1.1; dsimp only [rTwo] at hr; clear * - cl hiR hr; omega
      have h3 : ¬(proposal p (k-v) (y+v)) := fun h => by have hr := h.1.1; dsimp only [rTwo] at hr; clear * - cl hiR hr; omega
      rcases c1 h1 with hh|hh|hh|hh <;> simp only [bit0 h0, bit1 h1, bit0 h2, bit0 h3, bit1 hh] <;> linarith only [nonneg_bit (gHole p (y+i)), nonneg_bit (gHole p (y+j)), nonneg_bit (gHole p (y+k)), nonneg_bit (gHole p (y+v))]
    · skip
      by_cases h2 : proposal p (v-k) (y+k)
      · have hiR := h2.1.1
        dsimp only [rTwo] at hiR
        have h3 : ¬(proposal p (k-v) (y+v)) := fun h => by have hr := h.1.1; dsimp only [rTwo] at hr; clear * - cl hiR hr; omega
        rcases c2 h2 with hh|hh|hh|hh <;> simp only [bit0 h0, bit0 h1, bit1 h2, bit0 h3, bit1 hh] <;> linarith only [nonneg_bit (gHole p (y+i)), nonneg_bit (gHole p (y+j)), nonneg_bit (gHole p (y+k)), nonneg_bit (gHole p (y+v))]
      · skip
        by_cases h3 : proposal p (k-v) (y+v)
        · have hiR := h3.1.1
          dsimp only [rTwo] at hiR
          rcases c3 h3 with hh|hh|hh|hh <;> simp only [bit0 h0, bit0 h1, bit0 h2, bit1 h3, bit1 hh] <;> linarith only [nonneg_bit (gHole p (y+i)), nonneg_bit (gHole p (y+j)), nonneg_bit (gHole p (y+k)), nonneg_bit (gHole p (y+v))]
        · simp only [bit0 h0, bit0 h1, bit0 h2, bit0 h3]; linarith only [nonneg_bit (gHole p (y+i)), nonneg_bit (gHole p (y+j)), nonneg_bit (gHole p (y+k)), nonneg_bit (gHole p (y+v))]
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000 in
theorem geometryAB {n : ℕ} {t a b z : ℤ} {p : ℤ → Prop} (hn : 32*t=n)
    (ha : 0<a) (hb : a<b) (hz : b<z) (hq : z≤8*t) (cl : clean a b z)
    (par : a%2=0)
    (bl : blocked (16*t) (32*t-z) p 0 a b z) :
    24*count (16*t) (32*t) (occupied p) ≤ 48*count (16*t) (32*t) (gHole p) -
      12*count (16*t) (16*t+z) (gHole p)+5*z+60*err n := by
  unfold clean at cl
  have hd0 : (a-0)%4=2 := by omega
  have hd1 : (0-a)%4=2 := by omega
  have hd2 : (z-b)%4=2 := by omega
  have hd3 : (b-z)%4=2 := by omega
  have h0 := miss_one (n := n) (l := 16*t) (r := 16*t+a) (by omega) (by omega) (by omega) hd0 p
  have h1 := miss_two (n := n) (l := 16*t+a) (r := 16*t+b) (by omega) hd0 hd1 (by omega) (by omega) (by omega) (by omega) p
  have h2 := miss_three (n := n) (l := 16*t+b) (r := 16*t+z) (by omega) hd0 hd2 (by omega) (by omega) (by omega) (by omega) p
  rw [show -(a-0)=(0-a) by omega] at h2
  have h3_0 := paid_pair (l := 16*t+z) (r := 32*t-z) hd0 (by omega) (by omega) p
  rw [show -(a-0)=(0-a) by omega] at h3_0
  have h3_2 := paid_pair (l := 16*t+z) (r := 32*t-z) hd2 (by omega) (by omega) p
  rw [show -(z-b)=(b-z) by omega] at h3_2
  have h4 := miss_three (n := n) (l := 32*t-z) (r := 32*t-z+a) (by omega) hd2 hd1 (by omega) (by omega) (by omega) (by omega) p
  rw [show -(z-b)=(b-z) by omega] at h4
  have h5 := miss_two (n := n) (l := 32*t-z+a) (r := 32*t-z+b) (by omega) hd2 hd3 (by omega) (by omega) (by omega) (by omega) p
  have h6 := miss_one (n := n) (l := 32*t-z+b) (r := 32*t) (by omega) (by omega) (by omega) hd3 p
  have sO_1 := count_split (by omega : 16*t ≤ 16*t+a) (by omega : 16*t+a ≤ 32*t) (occupied p)
  have sO_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t) (occupied p)
  have sO_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t) (occupied p)
  have sO_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t) (occupied p)
  have sO_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t) (occupied p)
  have sO_6 := count_split (by omega : 32*t-z+a ≤ 32*t-z+b) (by omega : 32*t-z+b ≤ 32*t) (occupied p)
  have s0_1 := count_split (by omega : 16*t ≤ 16*t+a) (by omega : 16*t+a ≤ 32*t-z) (proposal p (a-0))
  have s0_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t-z) (proposal p (a-0))
  have s0_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z) (proposal p (a-0))
  have s1_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t-z+a) (proposal p (0-a))
  have s1_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z+a) (proposal p (0-a))
  have s1_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t-z+a) (proposal p (0-a))
  have s2_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z+b) (proposal p (z-b))
  have s2_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t-z+b) (proposal p (z-b))
  have s2_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t-z+b) (proposal p (z-b))
  have s3_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t) (proposal p (b-z))
  have s3_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t) (proposal p (b-z))
  have s3_6 := count_split (by omega : 32*t-z+a ≤ 32*t-z+b) (by omega : 32*t-z+b ≤ 32*t) (proposal p (b-z))
  have hc := unique_proposals (p := p) (l := 16*t) (r := 32*t-z) (i := 0) (j := a) (k := b) (v := z)
    (by intro y hy; omega) (by omega) (by omega) (by omega) (by omega) (by intro y hy hr; rintro ⟨hp0,hp1,hp2,hp3⟩; exact bl y hy hr ⟨hp0,hp1,hp2,hp3⟩)
  simp only [add_zero, sub_add_cancel] at hc
  have g0 := count_subinterval (by omega : 16*t≤16*t) (by omega : 32*t-z≤32*t) (gHole p)
  have g1 := count_subinterval (by omega : 16*t≤16*t+a) (by omega : 32*t-z+a≤32*t) (gHole p)
  have g2 := count_subinterval (by omega : 16*t≤16*t+b) (by omega : 32*t-z+b≤32*t) (gHole p)
  have g3 := count_split (by omega : 16*t≤16*t+z) (by omega : 16*t+z≤32*t) (gHole p)
  simp only [add_zero, sub_add_cancel, sub_zero, zero_sub] at *
  linear_combination h0 + h1 + h2 + h4 + h5 + h6 + 12*h3_0 + 12*h3_2 + 24*sO_1 + 24*sO_2 + 24*sO_3 + 24*sO_4 + 24*sO_5 + 24*sO_6 + 12*hc + 12*g0 + 12*g1 + 12*g2 + hb.le - 12*g3 - 12*s0_1 - 12*s0_2 - 12*s0_3 - 12*s1_2 - 12*s1_3 - 12*s1_4 - 12*s2_3 - 12*s2_4 - 12*s2_5 - 12*s3_4 - 12*s3_5 - 12*s3_6
set_option maxHeartbeats 3500000 in
theorem geometryAC {n : ℕ} {t a b z : ℤ} {p : ℤ → Prop} (hn : 32*t=n)
    (ha : 0<a) (hb : a<b) (hz : b<z) (hq : z≤8*t) (cl : clean a b z)
    (par : b%2=0)
    (bl : blocked (16*t) (32*t-z) p 0 a b z) :
    24*count (16*t) (32*t) (occupied p) ≤ 48*count (16*t) (32*t) (gHole p) -
      12*count (16*t) (16*t+z) (gHole p)+5*z+60*err n := by
  unfold clean at cl
  have hd0 : (b-0)%4=2 := by omega
  have hd1 : (z-a)%4=2 := by omega
  have hd2 : (0-b)%4=2 := by omega
  have hd3 : (a-z)%4=2 := by omega
  have h0 := miss_one (n := n) (l := 16*t) (r := 16*t+a) (by omega) (by omega) (by omega) hd0 p
  have h1 := miss_two (n := n) (l := 16*t+a) (r := 16*t+b) (by omega) hd0 hd1 (by omega) (by omega) (by omega) (by omega) p
  have h2 := miss_three (n := n) (l := 16*t+b) (r := 16*t+z) (by omega) hd0 hd1 (by omega) (by omega) (by omega) (by omega) p
  rw [show -(b-0)=(0-b) by omega] at h2
  have h3_0 := paid_pair (l := 16*t+z) (r := 32*t-z) hd0 (by omega) (by omega) p
  rw [show -(b-0)=(0-b) by omega] at h3_0
  have h3_1 := paid_pair (l := 16*t+z) (r := 32*t-z) hd1 (by omega) (by omega) p
  rw [show -(z-a)=(a-z) by omega] at h3_1
  have h4 := miss_three (n := n) (l := 32*t-z) (r := 32*t-z+a) (by omega) hd1 hd2 (by omega) (by omega) (by omega) (by omega) p
  rw [show -(z-a)=(a-z) by omega] at h4
  have h5 := miss_two (n := n) (l := 32*t-z+a) (r := 32*t-z+b) (by omega) hd2 hd3 (by omega) (by omega) (by omega) (by omega) p
  have h6 := miss_one (n := n) (l := 32*t-z+b) (r := 32*t) (by omega) (by omega) (by omega) hd3 p
  have sO_1 := count_split (by omega : 16*t ≤ 16*t+a) (by omega : 16*t+a ≤ 32*t) (occupied p)
  have sO_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t) (occupied p)
  have sO_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t) (occupied p)
  have sO_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t) (occupied p)
  have sO_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t) (occupied p)
  have sO_6 := count_split (by omega : 32*t-z+a ≤ 32*t-z+b) (by omega : 32*t-z+b ≤ 32*t) (occupied p)
  have s0_1 := count_split (by omega : 16*t ≤ 16*t+a) (by omega : 16*t+a ≤ 32*t-z) (proposal p (b-0))
  have s0_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t-z) (proposal p (b-0))
  have s0_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z) (proposal p (b-0))
  have s1_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t-z+a) (proposal p (z-a))
  have s1_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z+a) (proposal p (z-a))
  have s1_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t-z+a) (proposal p (z-a))
  have s2_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z+b) (proposal p (0-b))
  have s2_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t-z+b) (proposal p (0-b))
  have s2_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t-z+b) (proposal p (0-b))
  have s3_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t) (proposal p (a-z))
  have s3_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t) (proposal p (a-z))
  have s3_6 := count_split (by omega : 32*t-z+a ≤ 32*t-z+b) (by omega : 32*t-z+b ≤ 32*t) (proposal p (a-z))
  have hc := unique_proposals (p := p) (l := 16*t) (r := 32*t-z) (i := 0) (j := b) (k := a) (v := z)
    (by intro y hy; omega) (by omega) (by omega) (by omega) (by omega) (by intro y hy hr; rintro ⟨hp0,hp2,hp1,hp3⟩; exact bl y hy hr ⟨hp0,hp1,hp2,hp3⟩)
  simp only [add_zero, sub_add_cancel] at hc
  have g0 := count_subinterval (by omega : 16*t≤16*t) (by omega : 32*t-z≤32*t) (gHole p)
  have g1 := count_subinterval (by omega : 16*t≤16*t+a) (by omega : 32*t-z+a≤32*t) (gHole p)
  have g2 := count_subinterval (by omega : 16*t≤16*t+b) (by omega : 32*t-z+b≤32*t) (gHole p)
  have g3 := count_split (by omega : 16*t≤16*t+z) (by omega : 16*t+z≤32*t) (gHole p)
  simp only [add_zero, sub_add_cancel, sub_zero, zero_sub] at *
  linear_combination h0 + h1 + h2 + h4 + h5 + h6 + 12*h3_0 + 12*h3_1 + 24*sO_1 + 24*sO_2 + 24*sO_3 + 24*sO_4 + 24*sO_5 + 24*sO_6 + 12*hc + 12*g0 + 12*g1 + 12*g2 + hb.le - 12*g3 - 12*s0_1 - 12*s0_2 - 12*s0_3 - 12*s1_2 - 12*s1_3 - 12*s1_4 - 12*s2_3 - 12*s2_4 - 12*s2_5 - 12*s3_4 - 12*s3_5 - 12*s3_6
set_option maxHeartbeats 3500000 in
theorem geometryAD {n : ℕ} {t a b z : ℤ} {p : ℤ → Prop} (hn : 32*t=n)
    (ha : 0<a) (hb : a<b) (hz : b<z) (hq : z≤8*t) (cl : clean a b z)
    (par : z%2=0)
    (bl : blocked (16*t) (32*t-z) p 0 a b z) :
    24*count (16*t) (32*t) (occupied p) ≤ 48*count (16*t) (32*t) (gHole p) -
      12*count (16*t) (16*t+z) (gHole p)+5*z+60*err n := by
  unfold clean at cl
  have hd0 : (z-0)%4=2 := by omega
  have hd1 : (b-a)%4=2 := by omega
  have hd2 : (a-b)%4=2 := by omega
  have hd3 : (0-z)%4=2 := by omega
  have h0 := miss_one (n := n) (l := 16*t) (r := 16*t+a) (by omega) (by omega) (by omega) hd0 p
  have h1 := miss_two (n := n) (l := 16*t+a) (r := 16*t+b) (by omega) hd0 hd1 (by omega) (by omega) (by omega) (by omega) p
  have h2 := miss_three (n := n) (l := 16*t+b) (r := 16*t+z) (by omega) hd1 hd0 (by omega) (by omega) (by omega) (by omega) p
  rw [show -(b-a)=(a-b) by omega] at h2
  have h3_0 := paid_pair (l := 16*t+z) (r := 32*t-z) hd0 (by omega) (by omega) p
  rw [show -(z-0)=(0-z) by omega] at h3_0
  have h3_1 := paid_pair (l := 16*t+z) (r := 32*t-z) hd1 (by omega) (by omega) p
  rw [show -(b-a)=(a-b) by omega] at h3_1
  have h4 := miss_three (n := n) (l := 32*t-z) (r := 32*t-z+a) (by omega) hd1 hd3 (by omega) (by omega) (by omega) (by omega) p
  rw [show -(b-a)=(a-b) by omega] at h4
  have h5 := miss_two (n := n) (l := 32*t-z+a) (r := 32*t-z+b) (by omega) hd2 hd3 (by omega) (by omega) (by omega) (by omega) p
  have h6 := miss_one (n := n) (l := 32*t-z+b) (r := 32*t) (by omega) (by omega) (by omega) hd3 p
  have sO_1 := count_split (by omega : 16*t ≤ 16*t+a) (by omega : 16*t+a ≤ 32*t) (occupied p)
  have sO_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t) (occupied p)
  have sO_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t) (occupied p)
  have sO_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t) (occupied p)
  have sO_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t) (occupied p)
  have sO_6 := count_split (by omega : 32*t-z+a ≤ 32*t-z+b) (by omega : 32*t-z+b ≤ 32*t) (occupied p)
  have s0_1 := count_split (by omega : 16*t ≤ 16*t+a) (by omega : 16*t+a ≤ 32*t-z) (proposal p (z-0))
  have s0_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t-z) (proposal p (z-0))
  have s0_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z) (proposal p (z-0))
  have s1_2 := count_split (by omega : 16*t+a ≤ 16*t+b) (by omega : 16*t+b ≤ 32*t-z+a) (proposal p (b-a))
  have s1_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z+a) (proposal p (b-a))
  have s1_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t-z+a) (proposal p (b-a))
  have s2_3 := count_split (by omega : 16*t+b ≤ 16*t+z) (by omega : 16*t+z ≤ 32*t-z+b) (proposal p (a-b))
  have s2_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t-z+b) (proposal p (a-b))
  have s2_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t-z+b) (proposal p (a-b))
  have s3_4 := count_split (by omega : 16*t+z ≤ 32*t-z) (by omega : 32*t-z ≤ 32*t) (proposal p (0-z))
  have s3_5 := count_split (by omega : 32*t-z ≤ 32*t-z+a) (by omega : 32*t-z+a ≤ 32*t) (proposal p (0-z))
  have s3_6 := count_split (by omega : 32*t-z+a ≤ 32*t-z+b) (by omega : 32*t-z+b ≤ 32*t) (proposal p (0-z))
  have hc := unique_proposals (p := p) (l := 16*t) (r := 32*t-z) (i := 0) (j := z) (k := a) (v := b)
    (by intro y hy; omega) (by omega) (by omega) (by omega) (by omega) (by intro y hy hr; rintro ⟨hp0,hp3,hp1,hp2⟩; exact bl y hy hr ⟨hp0,hp1,hp2,hp3⟩)
  simp only [add_zero, sub_add_cancel] at hc
  have g0 := count_subinterval (by omega : 16*t≤16*t) (by omega : 32*t-z≤32*t) (gHole p)
  have g1 := count_subinterval (by omega : 16*t≤16*t+a) (by omega : 32*t-z+a≤32*t) (gHole p)
  have g2 := count_subinterval (by omega : 16*t≤16*t+b) (by omega : 32*t-z+b≤32*t) (gHole p)
  have g3 := count_split (by omega : 16*t≤16*t+z) (by omega : 16*t+z≤32*t) (gHole p)
  simp only [add_zero, sub_add_cancel, sub_zero, zero_sub] at *
  linear_combination h0 + h1 + h2 + h4 + h5 + h6 + 12*h3_0 + 12*h3_1 + 24*sO_1 + 24*sO_2 + 24*sO_3 + 24*sO_4 + 24*sO_5 + 24*sO_6 + 12*hc + 12*g0 + 12*g1 + 12*g2 + hb.le - 12*g3 - 12*s0_1 - 12*s0_2 - 12*s0_3 - 12*s1_2 - 12*s1_3 - 12*s1_4 - 12*s2_3 - 12*s2_4 - 12*s2_5 - 12*s3_4 - 12*s3_5 - 12*s3_6
theorem geometry {n : ℕ} {t a b z : ℤ} {p : ℤ → Prop} (hn : 32*t=n)
    (ha : 0<a) (hb : a<b) (hz : b<z) (hq : z≤8*t) (cl : clean a b z)
    (bl : blocked (16*t) (32*t-z) p 0 a b z) :
    24*count (16*t) (32*t) (occupied p) ≤ 48*count (16*t) (32*t) (gHole p) -
      12*count (16*t) (16*t+z) (gHole p)+5*z+60*err n := by
  by_cases h : a%2=0
  · exact geometryAB hn ha hb hz hq cl h bl
  by_cases hh : b%2=0
  · exact geometryAC hn ha hb hz hq cl hh bl
  apply geometryAD hn ha hb hz hq cl _ bl
  unfold clean at cl; omega
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
theorem count_length {l r : ℤ} (h : l ≤ r) (p : ℤ → Prop) : count l r p ≤ r-l := by
  have := count_total h p; have := count_nonneg l r (fun x => ¬p x); omega
theorem count_mask {L l r R : ℤ} (hl : L ≤ l) (hr : r ≤ R) (p : ℤ → Prop) :
    count L R (fun x => l < x ∧ x ≤ r ∧ p x) = count l r p := by
  rw [count_card,count_card]
  congr 2
  ext x; simp only [mem_filter,mem_Ioc]; constructor
  · rintro ⟨_,a,b,c⟩; exact ⟨⟨a,b⟩,c⟩
  · rintro ⟨⟨a,b⟩,c⟩; exact ⟨⟨by omega,by omega⟩,a,b,c⟩
theorem reflect_count (l r M : ℤ) (p : ℤ → Prop) :
    count l r (fun x => p (M-x)) = count (M-r-1) (M-l-1) p := by
  unfold count mass
  apply sum_nbij' (fun x => M-x) (fun y => M-y)
  · intro x hx; obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx; exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro y hy; obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy; exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro x _; omega
  · intro y _; omega
  · intro x _; rfl
theorem reflected_edge {l m : ℤ} (hl : 0 ≤ l) (hm : l ≤ m) (p : ℤ → Prop)
    (dense : m+8 < 2*count l m p) :
    ∃ i j, l < i ∧ i < j ∧ i+j ≤ m ∧ p i ∧ p j ∧ p (i+j) ∧ count l m p-2 ≤ j := by
  let B := (Ioc l m).filter p
  have hcard : count l m p = B.card := count_card _ _ _
  have hne : B.Nonempty := card_pos.mp (by omega)
  let M := B.max' hne
  have hM : M ∈ B := max'_mem _ _
  obtain ⟨hMb,hMp⟩ := mem_filter.mp hM
  obtain ⟨hMl,hMm⟩ := mem_Ioc.mp hMb
  let P := fun x => l < x ∧ x ≤ M ∧ p x
  have h : count 0 M P = count l m p := by
    rw [show count 0 M P=count l M p from count_mask hl le_rfl p]
    rw [count_split hMl.le hMm p]
    have hz : count M m p=0 := by
      unfold count; rw [← mass_zero M m]; apply mass_eq; intro x hx hr
      apply bit0; intro hp
      have hb : x∈B := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hr⟩,hp⟩
      exact hx.not_ge (le_max' _ _ hb)
    omega
  let k := count l m p-2
  have hbnd := count_length (by omega : 0 ≤ M) P
  have hk : 0 ≤ M-k ∧ M-k ≤ k-1 ∧ k ≤ M-1 := by dsimp only [k]; omega
  by_contra! bad
  have dis : count (k-1) (M-1) P + count 0 (M-k) P ≤ M-k := by
    rw [← show count (k-1) (M-1) (fun x => P (M-x)) = count 0 (M-k) P by
      simpa only [show M-(M-1)-1=0 by omega,show M-(k-1)-1=M-k by omega] using reflect_count (k-1) (M-1) M P]
    unfold count; rw [← mass_add]
    calc
      _ ≤ mass (k-1) (M-1) (fun _ => 1) := by
        apply mass_mono; intro x hx hr
        by_cases h1 : P x <;> by_cases h2 : P (M-x) <;> simp [bit,h1,h2]
        exfalso
        obtain ⟨hp,_,hp'⟩ := h1; obtain ⟨hq,_,hq'⟩ := h2
        have he : M-x+x=M := by omega
        have hb := bad (M-x) x hq (by omega) (by omega) hq' hp' (by rw [he]; exact hMp)
        dsimp only [k] at hx; omega
      _ = _ := by rw [mass_one (by omega)]; omega
  have hs := count_split hk.1 (by omega : M-k ≤ M) P
  have ht := count_split hk.2.1 (by omega : k-1 ≤ M) P
  have hu := count_split (by omega : k-1 ≤ M-1) (by omega : M-1 ≤ M) P
  have hv := count_length hk.2.1 P
  have hw := count_length (by omega : M-1 ≤ M) P
  dsimp only [k] at *; omega
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
abbrev common (p : ℤ → Prop) (e f x : ℤ) := oddZ x ∧ p x ∧ p (x+e) ∧ p (x+f)
abbrev classHole (p : ℤ → Prop) (r x : ℤ) := x%4=(-r)%4 ∧ ¬p x
theorem common_upper {n : ℕ} {t e f : ℤ} {p : ℤ → Prop} (hn : 32*t=n)
    (he : 0 < e) (hf : e < f) (hq : f ≤ 8*t) (em : e%4=0) (fm : f%4=0)
    (width : 6*count (16*t) (32*t) (gHole p)+12*count (16*t) (32*t) (oddHole p)+err n < f)
    (late : ∀ x, 4*t < x → x ≤ 16*t → common p e f x → 8*t < x)
    (excl : ∀ x, 4*t < x → x ≤ 16*t → common p e f x → blocked (16*t) (32*t-x) p 0 e f x) :
    count (4*t) (16*t) (common p e f) ≤ 3*count (16*t) (32*t) (gHole p)+err n := by
  let C := fun r => count (16*t) (32*t) (classHole p r)
  let O := count (16*t) (32*t) (oddHole p)
  let P := count (16*t) (32*t) (posHole p)
  have hs : C 1+C 3=O := by
    dsimp only [C,O]; unfold count; rw [← mass_add]; apply mass_eq
    intro x _ _; unfold oddHole oddZ classHole bit; by_cases hh : p x <;> simp only [hh,not_true_eq_false,and_false,ite_false,not_false_eq_true,and_true] <;> (try split_ifs) <;> omega
  have hp : O+P=count (16*t) (32*t) (gHole p) := hole_parts (by omega) p
  have mC (r : ℤ) (hr : r%2=1) : C r ≤ O := by
    apply count_mono; intro x _ _ ⟨hx,hh⟩; exact ⟨by unfold oddZ; omega,hh⟩
  have bound (x : ℤ) (hl : 4*t < x) (hu : x ≤ 16*t) (hh : common p e f x) :
      16*t-x ≤ 12*C x+6*P+err n := by
    have ho := hh.1; dsimp only [oddZ] at ho
    have hx := late x hl hu hh
    let l := 16*t
    let r := 32*t-x
    have h := charge (S := fun y => PosGood (y+x)) (P := fun v => v%4=(-x)%4)
      (Q := fun v => v%4=(-x)%4) (V := fun v => v%4=(-x)%4) (W := PosGood) (excl x hl hu hh)
      (by intro y hy hr h; have ha := pos_mod h (by omega); exact ⟨by omega,by omega,by omega,h⟩)
    simp only [add_zero] at h
    change count l r (fun y => PosGood (y+x)) ≤ count l r (classHole p x)+
      count (l+e) (r+e) (classHole p x)+count (l+f) (r+f) (classHole p x)+
      count (l+x) (r+x) (posHole p) at h
    have h1 : count l r (classHole p x) ≤ C x := count_subinterval le_rfl (by dsimp [r]; omega) _
    have h2 : count (l+e) (r+e) (classHole p x) ≤ C x := count_subinterval (by dsimp [l]; omega) (by dsimp [r]; omega) _
    have h3 : count (l+f) (r+f) (classHole p x) ≤ C x := count_subinterval (by dsimp [l]; omega) (by dsimp [r]; omega) _
    have h4 : count (l+x) (r+x) (posHole p) ≤ P := count_subinterval (by dsimp [l]; omega) (by dsimp [r]; omega) _
    have hh' := pos_shift (n := n) (l := l) (r := r) (a := x) (by dsimp [l]; omega)
      (by dsimp [l,r]; omega) (by dsimp [r]; omega)
    rw [abs_le] at hh'
    have eq : r-l=16*t-x := by dsimp [l,r]; omega
    have := mC x ho
    change 6*_+12*O+err n < f at width
    have gap : r ≤ l+f := by omega
    have h5 : count l r (classHole p x)+count (l+f) (r+f) (classHole p x) ≤ C x := by
      have h6 := count_split (by dsimp [l,r]; omega : l ≤ r) (by dsimp [r]; omega : r ≤ 32*t) (classHole p x)
      have h7 := count_subinterval gap (by dsimp [r]; omega : r+f ≤ 32*t) (classHole p x)
      change C x = _ at h6; omega
    omega
  let T := common p e f
  let length := fun r => 12*C r+6*P+err n
  have per (r : ℤ) : 4*count (4*t) (16*t) (fun x => T x ∧ x%4=r%4) ≤ length r +4 := by
    let l := min (4*t) (16*t-length r-1)
    let lo := 16*t-length r-1
    let R := fun x : ℤ => x%4=r%4
    have h1 : count (4*t) (16*t) (fun x => T x ∧ x%4=r%4) ≤ count (4*t) (16*t) (fun x => lo < x ∧ x ≤ 16*t ∧ R x) := by
      apply count_mono; intro x hl hr ⟨hh,heq⟩
      have h := bound x hl hr hh
      have eq : C x=C r := by
        apply count_eq; intro v _ _; unfold classHole; have heq' : (-x)%4=(-r)%4 := by omega
        rw [heq']
      dsimp only [length,lo]; rw [eq] at h; exact ⟨by omega,hr,heq⟩
    have h2 := count_subinterval (min_le_left (4*t) lo) (le_rfl : 16*t ≤ 16*t) (fun x => lo < x ∧ x ≤ 16*t ∧ R x)
    rw [count_mask (min_le_right _ _) le_rfl] at h2
    have hpos := count_nonneg (16*t) (32*t) (classHole p r)
    have hp' : 0 ≤ P := count_nonneg _ _ _
    have her := err_pos n
    have hlo : lo ≤ 16*t := by dsimp only [lo,length,C]; omega
    have h3 := mod4_count hlo r
    change |4*count lo (16*t) R-(16*t-lo)|≤3 at h3; rw [abs_le] at h3
    dsimp only [lo] at *; omega
  have h1 := per 1; have h3 := per 3
  have hT : count (4*t) (16*t) T = count (4*t) (16*t) (fun x => T x ∧ x%4=1%4)+count (4*t) (16*t) (fun x => T x ∧ x%4=3%4) := by
    unfold count; rw [← mass_add]; apply mass_eq; intro x _ _
    by_cases h : T x
    · have ho := h.1; dsimp only [oddZ] at ho
      by_cases hr : x%4=1
      · have hh : x%4≠3 := by omega
        simp [bit,h,hr,hh]
      · have hh : x%4=3 := by omega
        simp [bit,h,hr,hh]
    · simp [bit,h]
  change count _ _ T ≤ _; dsimp only [length] at h1 h3
  have := err_pos n; omega
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
abbrev oddBlank (p : ℤ → Prop) (x : ℤ) := oddZ x ∧ blank p x
theorem gap_odd {t s : ℤ} {p : ℤ → Prop} (hs : 0 ≤ s) (gap : ∀ x, 4*t ≤ x → x < 4*t+s → ¬p x) :
    s-2 ≤ 2*count (4*t) (4*t+max 0 (s-1)) (oddHole p) := by
  by_cases h : s=0
  · have := count_nonneg (4*t) (4*t+max 0 (s-1)) (oddHole p); omega
  have eq : max 0 (s-1)=s-1 := by omega
  rw [eq]
  have h1 : count (4*t) (4*t+(s-1)) (oddHole p)=count (4*t) (4*t+(s-1)) oddZ := by
    apply count_eq; intro x hx hr; have hh := gap x (by omega) (by omega)
    exact ⟨And.left,fun h => ⟨h,hh⟩⟩
  have hh := mod2_count (by omega : 4*t ≤ 4*t+(s-1)) 1
  change |2*count (4*t) (4*t+(s-1)) oddZ-_| ≤ 1 at hh
  rw [abs_le] at hh; omega
theorem missing_lower {n : ℕ} {t s e f : ℤ} {p : ℤ → Prop}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hes : s < e) (hef : e < f) (hfh : 4*t < f) (hfu : f ≤ 8*t)
    (em : e%4=0) (fm : f%4=0) (smax : s ≤ 4*t)
    (gap : ∀ x, 4*t ≤ x → x < 4*t+s → ¬p x)
    (hT : count (4*t) (16*t) (common p e f) ≤ 3*count (16*t) (32*t) (gHole p)+err n) :
    12*t+s ≤ 6*count (16*t) (32*t) (occupied p) + 6*count (16*t) (32*t) (gHole p) +
      4*(count (4*t) (8*t) (oddHole p)+count (16*t) (32*t) (oddHole p)) +
      6*count (8*t) (16*t) (oddBlank p)+2*err n+2 := by
  let H := oddHole p
  let D := 4*t+max 0 (s-1)
  have hcov := count_cover4 (l := 4*t) (r := 16*t) (s := oddZ) (p := common p e f)
    (q := H) (v := fun x => H (x+e)) (w := fun x => H (x+f)) (by
      intro x _ _ hx; have he : oddZ (x+e) := by dsimp only [oddZ] at *; omega
      have hf : oddZ (x+f) := by dsimp only [oddZ] at *; omega
      dsimp only [H,oddHole,common]; tauto)
  rw [count_shift,count_shift] at hcov
  have hg := gap_odd hs gap
  change s-2 ≤ 2*count (4*t) D H at hg
  have h1 := count_split (by omega : 4*t ≤ 8*t) (by omega : 8*t ≤ 16*t) H
  have h2 := count_subinterval (by dsimp [D]; omega : D ≤ 4*t+e) (by omega : 16*t+e ≤ 32*t) H
  have h3 := count_subinterval (by omega : 8*t ≤ 4*t+f) (by omega : 16*t+f ≤ 32*t) H
  have h4 := count_split (by dsimp [D]; omega : 4*t ≤ D) (by dsimp [D]; omega : D ≤ 32*t) H
  have h5 := count_split (by omega : 4*t ≤ 8*t) (by omega : 8*t ≤ 32*t) H
  have h6 := count_split (by omega : 8*t ≤ 16*t) (by omega : 16*t ≤ 32*t) H
  have ho := mod_count (t := 1) (l := 4*t) (r := 16*t) (by omega) (show (0:ℤ) < 2 by decide)
  change count (4*t) (16*t) oddZ = _ at ho
  have hodd : count (4*t) (16*t) oddZ=6*t := by omega
  have h7 : count (8*t) (16*t) H ≤ count (8*t) (16*t) (oddBlank p)+count (16*t) (32*t) (occupied p) := by
    have hd := count_dilate (16*t) (32*t) 2 (by decide) (occupied p)
    rw [show 16*t/2=8*t by omega,show 32*t/2=16*t by omega] at hd
    have hx : count (16*t) (32*t) (fun x => x%2=0 ∧ occupied p x) ≤ count (16*t) (32*t) (occupied p) :=
      count_mono (fun _ _ _ => And.right)
    rw [hd] at hx
    have hz : count (8*t) (16*t) H ≤ count (8*t) (16*t) (oddBlank p)+count (8*t) (16*t) (fun x => occupied p (2*x)) := by
      unfold count; rw [← mass_add]; apply mass_mono; intro x _ _
      change bit (H x) ≤ bit (oddBlank p x)+bit (occupied p (2*x))
      by_cases hh : H x
      · obtain ⟨hh',hp⟩ := hh
        have hres : rTwo (2*x) := by dsimp only [rTwo,oddZ] at *; omega
        by_cases h' : p (2*x)
        · have := le1_bit (H x); have := nonneg_bit (oddBlank p x)
          rw [bit1 (show occupied p (2*x) from ⟨hres,h'⟩)]; omega
        · have := le1_bit (H x); have := nonneg_bit (occupied p (2*x))
          rw [bit1 (show oddBlank p x from ⟨hh',hp,h'⟩)]; omega
      · rw [bit0 hh]; exact add_nonneg (nonneg_bit _) (nonneg_bit _)
    omega
  change _ ≤ _ + _ + 4*(count _ _ H + count _ _ H) + _ + _ + _; omega
theorem gap_budget {t s z : ℤ} {p : ℤ → Prop} (ht : 0 ≤ t) (hs : 0 ≤ s) (smax : s ≤ 4*t)
    (h4 : 4*s ≤ z) (gap : ∀ x, 4*t ≤ x → x < 4*t+s → ¬p x) (ind : independent p) :
    s-2 ≤ 2*(count (4*t) (4*t+max 0 (s-1)) (oddBlank p)+count (16*t) (16*t+z) (gHole p)) := by
  let D := 4*t+max 0 (s-1)
  have hg := gap_odd hs gap
  change _ ≤ 2*count (4*t) D (oddHole p) at hg
  have h1 : count (4*t) D (oddHole p) ≤ count (4*t) D (oddBlank p) + count (4*t) D (fun x => gHole p (4*x)) := by
    unfold count; rw [← mass_add]; apply mass_mono; intro x hl hr
    change bit (oddHole p x) ≤ bit (oddBlank p x)+bit (gHole p (4*x))
    by_cases hh : oddHole p x
    · have ho := hh.1; have hn := hh.2
      by_cases hp : p (2*x)
      · have h48 : (4*x)%8=4 := by dsimp only [oddZ] at ho; omega
        have hG := (mod8_pos h48 (by omega)).2
        have not4 := ind (2*x) (by omega) hp
        rw [show 2*(2*x)=4*x by omega] at not4
        rw [bit1 hh,bit1 (show gHole p (4*x) from ⟨hG,not4⟩)]; have := nonneg_bit (oddBlank p x); omega
      · rw [bit1 hh,bit1 (show oddBlank p x from ⟨ho,hn,hp⟩)]; have := nonneg_bit (gHole p (4*x)); omega
    · rw [bit0 hh]; exact add_nonneg (nonneg_bit _) (nonneg_bit _)
  have h2 := count_dilate (16*t) (4*D) 4 (by decide) (gHole p)
  rw [show 16*t/4=4*t by omega,show 4*D/4=D by omega] at h2
  have h3 : count (16*t) (4*D) (fun x => x%4=0 ∧ gHole p x) ≤ count (16*t) (4*D) (gHole p) :=
    count_mono (fun _ _ _ => And.right)
  have h5 := count_subinterval (le_rfl : 16*t ≤ 16*t) (by dsimp [D]; omega : 4*D ≤ 16*t+z) (gHole p)
  change _ ≤ 2*(count (4*t) D (oddBlank p)+_); omega
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
def tri (p : ℤ → Prop) (a b c : ℤ) := p a ∧ p b ∧ p c ∧ a≠b ∧ a≠c ∧ b≠c ∧
    p (a+b) ∧ p (a+c) ∧ p (b+c)
def noFour (p : ℤ → Prop) := ∀ a b c, 0 < a → 0 < b → 0 < c → tri p a b c →
    ∀ y, a < y → b < y → c < y → ¬(p y ∧ p (y+a) ∧ p (y+b) ∧ p (y+c))
theorem triangle_block {p : ℤ → Prop} (free : noFour p) {a b c l r : ℤ}
    (hpos : 0 < a ∧ 0 < b ∧ 0 < c) (hmax : a ≤ l ∧ b ≤ l ∧ c ≤ l) (tr : tri p a b c) :
    blocked l r p 0 a b c := by
  intro y hl _; simpa only [add_zero] using free a b c hpos.1 hpos.2.1 hpos.2.2 tr y (by omega) (by omega) (by omega)
theorem tri_swap {p : ℤ → Prop} {a b c : ℤ} (tr : tri p a b c) : tri p b a c := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := tr
  exact ⟨h2,h1,h3,Ne.symm h4,h6,h5,by simpa [add_comm] using h7,h9,h8⟩
theorem tri_rotate {p : ℤ → Prop} {a b c : ℤ} (tr : tri p a b c) : tri p b c a := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := tr
  exact ⟨h2,h3,h1,h6,Ne.symm h4,Ne.symm h5,h9,by simpa [add_comm] using h7,by simpa [add_comm] using h8⟩
theorem sort_tri {p : ℤ → Prop} {a b c k : ℤ} (tr : tri p a b c)
    (ha : 0 < a ∧ a ≤ k) (hb : 0 < b ∧ b ≤ k) (hc : 0 < c ∧ c ≤ k) :
    ∃ u v z, 0 < u ∧ u < v ∧ v < z ∧ z ≤ k ∧ tri p u v z := by
  have h1 := tr.2.2.2.1; have h2 := tr.2.2.2.2.1; have h3 := tr.2.2.2.2.2.1
  by_cases ab : a < b <;> by_cases bc : b < c <;> by_cases ac : a < c
  all_goals first
    | exact ⟨a,b,c,by omega,by omega,by omega,by omega,tr⟩
    | exact ⟨b,c,a,by omega,by omega,by omega,by omega,tri_rotate tr⟩
    | exact ⟨c,a,b,by omega,by omega,by omega,by omega,tri_rotate (tri_rotate tr)⟩
    | exact ⟨b,a,c,by omega,by omega,by omega,by omega,tri_swap tr⟩
    | exact ⟨c,b,a,by omega,by omega,by omega,by omega,tri_swap (tri_rotate tr)⟩
    | exact ⟨a,c,b,by omega,by omega,by omega,by omega,tri_swap (tri_rotate (tri_rotate tr))⟩
theorem count_from_nat (m : ℕ) (p : ℤ → Prop) :
    count 0 m p = ((Icc 1 m).filter fun j : ℕ => p j).card := by
  rw [← count_nat_filter]
  apply count_eq; intro x hx _; rw [Int.toNat_of_nonneg (by omega : 0 ≤ x)]
theorem scale_bound {t : ℕ} {p : ℤ → Prop}
    (res : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ≤ 8*t → b ≤ 8*t → c ≤ 8*t → tri p a b c → clean a b c) :
    8*count 0 (2*t) (fun x => p (4*x)) ≤ 10*t+53 := by
  let S := (Icc 1 (2*t)).filter fun x : ℕ => p (4*(x:ℤ))
  have he : count 0 (2*t) (fun x => p (4*x)) = S.card := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using count_from_nat (2*t) (fun x => p (4*x))
  have hf : ¬Cipollini.HasTriple S := by
    rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc,h1,h2,h3⟩
    obtain ⟨ha',pa⟩ := mem_filter.mp ha; obtain ⟨hb',pb⟩ := mem_filter.mp hb; obtain ⟨hc',pc⟩ := mem_filter.mp hc
    obtain ⟨a1,a2⟩ := mem_Icc.mp ha'; obtain ⟨b1,b2⟩ := mem_Icc.mp hb'; obtain ⟨c1,c2⟩ := mem_Icc.mp hc'
    have s1 := (mem_filter.mp h1).2; have s2 := (mem_filter.mp h2).2; have s3 := (mem_filter.mp h3).2
    simp only [Nat.cast_add,mul_add] at s1 s2 s3
    have hh := res (4*a) (4*b) (4*c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ⟨pa,pb,pc,by omega,by omega,by omega,s1,s2,s3⟩
    have := hh.1; omega
  have h := Cipollini.finiteBound (2*t) S (filter_subset _ _) hf
  omega
theorem local_triangle {t : ℕ} {p : ℤ → Prop} (rich : 20*t+24 < 4*count 0 (8*t) p) :
    ∃ s a b z : ℤ, 0 ≤ s ∧ s ≤ 4*t ∧ (∀ x : ℤ, 4*t ≤ x → x < 4*t+s → ¬p x) ∧
      0 < a ∧ a < b ∧ b < z ∧ z ≤ 4*t+s ∧ tri p a b z := by
  let L := (Icc 1 (8*t)).filter fun j : ℕ => p j
  have he : count 0 (8*t) p = L.card := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using count_from_nat (8*t) p
  have hL : L⊆Icc 1 (2*(4*t)) := by rw [show 2*(4*t)=8*t by omega]; exact filter_subset _ _
  obtain ⟨q,hq,lo,hi,hgap,a,ha,b,hb,c,hc,ak,bk,ck,ab,ac,bc,h1,h2,h3⟩ :=
    Cipollini.centeredTriple hL (by omega)
  have pos (x : ℕ) (hx : x∈L) : 0 < (x:ℤ) := by have := (mem_Icc.mp (mem_filter.mp hx).1).1; omega
  have s1 := (mem_filter.mp h1).2; have s2 := (mem_filter.mp h2).2; have s3 := (mem_filter.mp h3).2
  simp only [Nat.cast_add] at s1 s2 s3
  obtain ⟨u,v,z,hu,hv,hz,hqz,tr⟩ := sort_tri (p := p) (a := a) (b := b) (c := c) (k := q)
    ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2,(mem_filter.mp hc).2,by omega,by omega,by omega,s1,s2,s3⟩
    ⟨pos _ ha,by omega⟩ ⟨pos _ hb,by omega⟩ ⟨pos _ hc,by omega⟩
  refine ⟨q-4*(t:ℤ),u,v,z,by omega,by omega,?_,hu,hv,hz,by omega,tr⟩
  intro x hx hr hp
  have ht : 0 < t := by omega
  apply hgap x.toNat (by omega) (by omega)
  apply mem_filter.mpr
  exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ x)] using hp⟩
end
end OMA.Four
namespace OMA.Four
open Finset Filter
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
theorem charge' {l r a b c d : ℤ} {p S P Q V W : ℤ → Prop}
    (bl : ∀ y, l < y → y ≤ r → S y → ¬(p (y+a) ∧ p (y+b) ∧ p (y+c) ∧ p (y+d)))
    (hp : ∀ y, l < y → y ≤ r → S y → P (y+a) ∧ Q (y+b) ∧ V (y+c) ∧ W (y+d)) :
    count l r S ≤ count (l+a) (r+a) (fun x => P x ∧ ¬p x) +
      count (l+b) (r+b) (fun x => Q x ∧ ¬p x) + count (l+c) (r+c) (fun x => V x ∧ ¬p x) +
      count (l+d) (r+d) (fun x => W x ∧ ¬p x) := by
  have hh := count_cover4 (s := S) (p := fun y => P (y+a) ∧ ¬p (y+a))
    (q := fun y => Q (y+b) ∧ ¬p (y+b)) (v := fun y => V (y+c) ∧ ¬p (y+c))
    (w := fun y => W (y+d) ∧ ¬p (y+d)) (l := l) (r := r) (by
      intro y hl hr hs; have := bl y hl hr hs; have := hp y hl hr hs; tauto)
  simpa only [← count_shift] using hh
theorem common_upper' {n : ℕ} {t e f : ℤ} {p : ℤ → Prop} (hn : 32*t=n)
    (he : 0 < e) (hf : e < f) (hq : f ≤ 8*t) (em : e%4=0) (fm : f%4=0)
    (width : 6*count (16*t) (32*t) (gHole p)+12*count (16*t) (32*t) (oddHole p)+err n < f)
    (late : ∀ x, 4*t < x → x ≤ 16*t → common p e f x → 8*t < x)
    (excl : ∀ x, 8*t < x → x ≤ 16*t → common p e f x →
      ∀ y, 16*t < y → y ≤ 32*t-x → PosGood (y+x) → ¬(p (y+0) ∧ p (y+e) ∧ p (y+f) ∧ p (y+x))) :
    count (4*t) (16*t) (common p e f) ≤ 3*count (16*t) (32*t) (gHole p)+err n := by
  let C := fun r => count (16*t) (32*t) (classHole p r)
  let O := count (16*t) (32*t) (oddHole p)
  let P := count (16*t) (32*t) (posHole p)
  have hs : C 1+C 3=O := by
    dsimp only [C,O]; unfold count; rw [← mass_add]; apply mass_eq
    intro x _ _; unfold oddHole oddZ classHole bit; by_cases hh : p x <;> simp only [hh,not_true_eq_false,and_false,ite_false,not_false_eq_true,and_true] <;> (try split_ifs) <;> omega
  have hp : O+P=count (16*t) (32*t) (gHole p) := hole_parts (by omega) p
  have mC (r : ℤ) (hr : r%2=1) : C r ≤ O := by
    apply count_mono; intro x _ _ ⟨hx,hh⟩; exact ⟨by unfold oddZ; omega,hh⟩
  have bound (x : ℤ) (hl : 4*t < x) (hu : x ≤ 16*t) (hh : common p e f x) :
      16*t-x ≤ 12*C x+6*P+err n := by
    have ho := hh.1; dsimp only [oddZ] at ho
    have hx := late x hl hu hh
    let l := 16*t
    let r := 32*t-x
    have h := charge' (S := fun y => PosGood (y+x)) (P := fun v => v%4=(-x)%4)
      (Q := fun v => v%4=(-x)%4) (V := fun v => v%4=(-x)%4) (W := PosGood) (excl x hx hu hh)
      (by intro y hy hr h; have ha := pos_mod h (by omega); exact ⟨by omega,by omega,by omega,h⟩)
    simp only [add_zero] at h
    change count l r (fun y => PosGood (y+x)) ≤ count l r (classHole p x)+
      count (l+e) (r+e) (classHole p x)+count (l+f) (r+f) (classHole p x)+
      count (l+x) (r+x) (posHole p) at h
    have h1 : count l r (classHole p x) ≤ C x := count_subinterval le_rfl (by dsimp [r]; omega) _
    have h2 : count (l+e) (r+e) (classHole p x) ≤ C x := count_subinterval (by dsimp [l]; omega) (by dsimp [r]; omega) _
    have h3 : count (l+f) (r+f) (classHole p x) ≤ C x := count_subinterval (by dsimp [l]; omega) (by dsimp [r]; omega) _
    have h4 : count (l+x) (r+x) (posHole p) ≤ P := count_subinterval (by dsimp [l]; omega) (by dsimp [r]; omega) _
    have hh' := pos_shift (n := n) (l := l) (r := r) (a := x) (by dsimp [l]; omega)
      (by dsimp [l,r]; omega) (by dsimp [r]; omega)
    rw [abs_le] at hh'
    have eq : r-l=16*t-x := by dsimp [l,r]; omega
    have := mC x ho
    change 6*_+12*O+err n < f at width
    have gap : r ≤ l+f := by omega
    have h5 : count l r (classHole p x)+count (l+f) (r+f) (classHole p x) ≤ C x := by
      have h6 := count_split (by dsimp [l,r]; omega : l ≤ r) (by dsimp [r]; omega : r ≤ 32*t) (classHole p x)
      have h7 := count_subinterval gap (by dsimp [r]; omega : r+f ≤ 32*t) (classHole p x)
      change C x = _ at h6; omega
    omega
  let T := common p e f
  let length := fun r => 12*C r+6*P+err n
  have per (r : ℤ) : 4*count (4*t) (16*t) (fun x => T x ∧ x%4=r%4) ≤ length r +4 := by
    let l := min (4*t) (16*t-length r-1)
    let lo := 16*t-length r-1
    let R := fun x : ℤ => x%4=r%4
    have h1 : count (4*t) (16*t) (fun x => T x ∧ x%4=r%4) ≤ count (4*t) (16*t) (fun x => lo < x ∧ x ≤ 16*t ∧ R x) := by
      apply count_mono; intro x hl hr ⟨hh,heq⟩
      have h := bound x hl hr hh
      have eq : C x=C r := by
        apply count_eq; intro v _ _; unfold classHole; have heq' : (-x)%4=(-r)%4 := by omega
        rw [heq']
      dsimp only [length,lo]; rw [eq] at h; exact ⟨by omega,hr,heq⟩
    have h2 := count_subinterval (min_le_left (4*t) lo) (le_rfl : 16*t ≤ 16*t) (fun x => lo < x ∧ x ≤ 16*t ∧ R x)
    rw [count_mask (min_le_right _ _) le_rfl] at h2
    have hpos := count_nonneg (16*t) (32*t) (classHole p r)
    have hp' : 0 ≤ P := count_nonneg _ _ _
    have her := err_pos n
    have hlo : lo ≤ 16*t := by dsimp only [lo,length,C]; omega
    have h3 := mod4_count hlo r
    change |4*count lo (16*t) R-(16*t-lo)|≤3 at h3; rw [abs_le] at h3
    dsimp only [lo] at *; omega
  have h1 := per 1; have h3 := per 3
  have hT : count (4*t) (16*t) T = count (4*t) (16*t) (fun x => T x ∧ x%4=1%4)+count (4*t) (16*t) (fun x => T x ∧ x%4=3%4) := by
    unfold count; rw [← mass_add]; apply mass_eq; intro x _ _
    by_cases h : T x
    · have ho := h.1; dsimp only [oddZ] at ho
      by_cases hr : x%4=1
      · have hh : x%4≠3 := by omega
        simp [bit,h,hr,hh]
      · have hh : x%4=3 := by omega
        simp [bit,h,hr,hh]
    · simp [bit,h]
  change count _ _ T ≤ _; dsimp only [length] at h1 h3
  have := err_pos n; omega
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
theorem block_capacity {M : ℤ} (hM : 0 ≤ M) (p : ℤ → Prop) (ind : independent p) :
    count M (4*M) p ≤ 2*M := by
  have h₁ := count_split (by omega : M ≤ 2*M) (by omega : 2*M ≤ 4*M) p
  have ho := odds_minus (l := 2*M) (r := 4*M) p
  have hn := mod_count (t := 1) (l := 2*M) (r := 4*M) (by omega) (show (0:ℤ)<2 by decide)
  change count (2*M) (4*M) oddZ = _ at hn
  have hp := count_part (2*M) (4*M) p oddZ
  have he : count (2*M) (4*M) (fun x => p x ∧ ¬oddZ x) =
      count M (2*M) (fun x => p (2*x)) := by
    calc
      _ = count (2*M) (4*M) (fun x => x%2=0 ∧ p x) := count_eq (fun x _ _ => by dsimp only [oddZ]; constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by first | assumption | omega,by first | assumption | omega⟩)
      _ = _ := by rw [count_dilate _ _ 2 (by decide)]; congr 1 <;> omega
  have cover : count M (2*M) p + count M (2*M) (fun x => p (2*x)) ≤ M := by
    unfold count; rw [← mass_add]
    calc
      _ ≤ mass M (2*M) (fun _ => 1) := mass_mono (fun x hx _ => by
        have hi := ind x (by omega)
        by_cases a : p x <;> by_cases b : p (2*x) <;> simp_all [bit])
      _ = _ := by rw [mass_one (by omega)]; omega
  have hnn := count_nonneg (2*M) (4*M) (oddHole p)
  omega
theorem reduction_step (m t : ℕ) (p : ℤ → Prop) (ind : independent p) :
    count 0 (32*t*4^m) p ≤ count 0 (32*t) p + ∑ j ∈ Finset.range m, 16*(t:ℤ)*4^(m-j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    set M : ℤ := 32*(t:ℤ)*4^m with hMdef
    have hM : (0:ℤ) ≤ M := by positivity
    have hb := block_capacity hM p ind
    have hs := count_split hM (by linarith : M ≤ 4*M) p
    have hL : ∑ j ∈ Finset.range (m+1), 16*(t:ℤ)*4^(m+1-j) =
        (∑ j ∈ Finset.range m, 16*(t:ℤ)*4^(m-j)) + 16*(t:ℤ)*4^(m+1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
    have e1 : (32:ℤ)*t*4^(m+1) = 4*M := by rw [hMdef]; ring
    have e2 : (16:ℤ)*t*4^(m+1) = 2*M := by rw [hMdef]; ring
    rw [hL, e1, e2]
    linarith
def cc (k : ℕ) : ℚ := (1/2) * ∑ r ∈ Finset.range (k-1), ((4:ℚ)^r)⁻¹
theorem geom_aux (m : ℕ) (t : ℚ) :
    21*t + ∑ j ∈ Finset.range m, 16*t*4^(m-j) =
      (1/2) * (∑ r ∈ Finset.range (m+3), ((4:ℚ)^r)⁻¹) * (32*t*4^m) := by
  induction m with
  | zero => norm_num [Finset.sum_range_succ]; ring
  | succ m ih =>
    have hL : ∑ j ∈ Finset.range (m+1), 16*t*(4:ℚ)^(m+1-j) =
        (∑ j ∈ Finset.range m, 16*t*(4:ℚ)^(m-j)) + 16*t*4^(m+1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
    have hS : ∑ r ∈ Finset.range (m+1+3), ((4:ℚ)^r)⁻¹ =
        1 + (∑ r ∈ Finset.range (m+3), ((4:ℚ)^r)⁻¹) * 4⁻¹ := by
      rw [show m+1+3 = (m+3)+1 by omega, Finset.sum_range_succ', Finset.sum_mul, pow_zero, inv_one,
        add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      rw [pow_succ, mul_inv]
    rw [hL, hS]
    linear_combination ih
theorem budget_identity (m t : ℕ) :
    ((21*(t:ℤ) + ∑ j ∈ Finset.range m, 16*(t:ℤ)*4^(m-j) : ℤ) : ℚ) =
      cc (m+4) * ((32*(t:ℤ)*4^m : ℤ) : ℚ) := by
  unfold cc
  rw [show m+4-1 = m+3 by omega]
  push_cast
  linear_combination geom_aux m (t:ℚ)
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000 in
theorem finite_four (t : ℕ) (p : ℤ → Prop) (ind : independent p) (free : noFour p) :
    count 0 (32*t) p ≤ 21*t+1000*err (32*t) := by
  let n := 32*t
  let T : ℤ := t
  have hn : 32*T=n := by simp [n,T]
  have ht : 0 ≤ T := by dsimp only [T]; positivity
  let Z := count 0 (32*T) p-21*T
  let U := count (16*T) (32*T) (gHole p)
  let O := count (16*T) (32*T) (oddHole p)
  let w := O+count (8*T) (16*T) (blank p)
  let u := count (4*T) (8*T) (oddHole p)
  let L := count 0 (8*T) p
  let S := count 0 (2*T) (fun x => p (4*x))
  let Bo := count (8*T) (16*T) (oddBlank p)
  let W := count 0 (16*T) (fun x => Good x ∧ blank p x)
  have hO : 0 ≤ O := count_nonneg _ _ _
  have hu : 0 ≤ u := count_nonneg _ _ _
  have hU : 0 ≤ U := count_nonneg _ _ _
  have hw : O ≤ w := by dsimp only [w]; have := count_nonneg (8*T) (16*T) (blank p); omega
  have hW : 0 ≤ W := count_nonneg _ _ _
  have hBo : 0 ≤ Bo := count_nonneg _ _ _
  have herr := err_pos n
  by_contra! small
  change 21*T+1000*err n < count 0 (32*T) p at small
  have hZ : 1000*err n < Z := by dsimp only [Z]; clear * - small; omega
  have cap := capacity (t := 16*T) (by clear * - ht; omega) p ind
  rw [show 2*(16*T)=32*T by clear * - ht; omega] at cap
  have gc := good_count (N := n) (l := 0) (r := 32*T) (by clear * - ht hn; omega) (by clear * - ht hn; omega) (by clear * - ht hn; omega)
  have er : 2*((Nat.log 2 n:ℤ)+1) ≤ err n := by dsimp only [err]; clear * - n; omega
  rw [abs_le] at gc
  have hcap : 3*(U+W) ≤ T-3*Z+err n := by dsimp only [U,W,Z]; clear * - cap gc er; omega
  have tight : 96*U+100*err n < 32*T := by clear * - hcap hZ hW herr; omega
  have res (a b c : ℤ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) (aq : a ≤ 8*T) (bq : b ≤ 8*T) (cq : c ≤ 8*T)
      (tr : tri p a b c) : clean a b c := residue_rule ht hn ⟨ap.le,aq⟩ ⟨bp.le,bq⟩ ⟨cp.le,cq⟩
        (triangle_block free ⟨ap,bp,cp⟩ (by clear * - aq bq cq ht; omega) tr) tight
  have sb : 8*S ≤ 10*T+53 := scale_bound (t := t) res
  have it := interval_budget ht p ind
  have lo := lower_budget ht p ind
  have hL : L=5*T+Z+w := by dsimp only [L,w,O,Z]; clear * - it; omega
  have hS : T+Z+w+u ≤ S := by change L+u ≤ 4*T+S at lo; clear * - hL lo; omega
  obtain ⟨s,a,b,z,hs,sh,gap,ap,ab,bz,zh,tr⟩ := local_triangle (t := t) (p := p) (by change 20*T+24 < 4*L; clear * - hL hZ hw hO herr; omega)
  change s ≤ 4*T at sh
  change z ≤ 4*T+s at zh
  change ∀ x, 4*T ≤ x → x < 4*T+s → ¬p x at gap
  let D := 4*T+max 0 (s-1)
  let G := count (4*T) D (oddBlank p)
  let K := count (16*T) (16*T+z) (gHole p)
  let V := count (16*T) (32*T) (occupied p)
  have hk : 0 ≤ K := count_nonneg _ _ _
  have hG : 0 ≤ G := count_nonneg _ _ _
  have hg := gap_odd hs gap
  have sub := count_subinterval (le_rfl : 4*T ≤ 4*T) (by dsimp only [D]; clear * - ht hs sh; omega : D ≤ 8*T) (oddHole p)
  change _ ≤ 2*count (4*T) D (oddHole p) at hg
  change _ ≤ u at sub
  have su : s ≤ 2*u+2 := by clear * - hg sub; omega
  have cover : Bo+G ≤ W := by
    let B := fun x => Good x ∧ blank p x
    have c1 : Bo ≤ count (8*T) (16*T) B := count_mono (fun x hx _ h => ⟨goodOdd h.1 (by clear * - ht hx; omega),h.2⟩)
    have c2 : G ≤ count (4*T) D B := count_mono (fun x hx _ h => ⟨goodOdd h.1 (by clear * - ht hx; omega),h.2⟩)
    have c3 := count_subinterval (by clear * - ht hs sh; omega : 0 ≤ 4*T) (by dsimp only [D]; clear * - ht hs sh; omega : D ≤ 8*T) B
    have c4 := count_split (by clear * - ht; omega : 0 ≤ 8*T) (by clear * - ht; omega : 8*T ≤ 16*T) B
    change W=_ at c4; clear * - c1 c2 c3 c4; omega
  have vhi : 24*V ≤ 48*U-12*K+5*z+60*err n :=
    geometry hn ap ab bz (by clear * - ap ab bz zh sh; omega) (res a b z ap (by clear * - ap ab bz zh sh; omega) (by clear * - ap ab bz zh sh; omega) (by clear * - ap ab bz zh sh; omega) (by clear * - ap ab bz zh sh; omega) (by clear * - ap ab bz zh sh; omega) tr)
      (triangle_block free (by clear * - ap ab bz zh sh ht; omega) (by clear * - ap ab bz zh sh ht; omega) tr)
  let P := fun x : ℤ => p (4*x)
  have ss := count_split (by clear * - hs sh ht; omega : 0 ≤ s/4) (by clear * - hs sh ht; omega : s/4 ≤ 2*T) P
  have ss0 := count_length (by clear * - hs; omega : 0 ≤ s/4) P
  change S = _ at ss
  obtain ⟨i,j,hi,ij,ijq,pe,pf,pef,jbig⟩ := reflected_edge (l := s/4) (m := 2*T) (by clear * - ss ss0 hS hZ herr su hw hO hu hs sh ht; omega) (by clear * - ss ss0 hS hZ herr su hw hO hu hs sh ht; omega) P (by clear * - ss ss0 hS hZ herr su hw hO hu hs sh ht; omega)
  let e := 4*i
  let f := 4*j
  have he : s < e := by dsimp only [e]; clear * - hi; omega
  have hef : e < f := by dsimp only [e,f]; clear * - ij; omega
  have hq : f ≤ 8*T := by dsimp only [f]; clear * - hs hi ijq; omega
  have hlarge : 4*T+4*(Z+w+u)-s-8 ≤ f := by dsimp only [f]; clear * - jbig ss ss0 hS; omega
  have em : e%4=0 := by dsimp only [e]; clear * - i; omega
  have fm : f%4=0 := by dsimp only [f]; clear * - j; omega
  have hsum : p (e+f) := by change p (4*i+4*j); rw [← mul_add]; exact pef
  have ctri (x : ℤ) (hx : common p e f x) : tri p e f x := by
    obtain ⟨ho,px,pxe,pxf⟩ := hx
    dsimp only [oddZ] at ho
    exact ⟨pe,pf,px,by clear * - hef em fm ho; omega,by clear * - hef em fm ho; omega,by clear * - hef em fm ho; omega,hsum,by simpa only [add_comm] using pxe,by simpa only [add_comm] using pxf⟩
  have width : 6*U+12*O+err n < f := by clear * - hlarge su hcap hW hS sb hw hO hu hZ herr; omega
  have hh := common_upper hn (by clear * - hs he; omega : 0 < e) hef hq em fm width
    (by intro x hl hr hx; by_contra! no
        have h := (res e f x (by clear * - he hs ht hl hef hq; omega) (by clear * - he hs ht hl hef hq; omega) (by clear * - he hs ht hl hef hq; omega) (by clear * - he hs ht hl hef hq; omega) hq no (ctri x hx)).1; exact h em)
    (by intro x hl hr hx; exact triangle_block free (by clear * - he hs ht hl hr hef hq; omega) (by clear * - he hs ht hl hr hef hq; omega) (ctri x hx))
  have hv := missing_lower ht hs he hef (by clear * - hlarge su hZ herr hw hO hu; omega) hq em fm sh gap hh
  change 12*T+s ≤ 6*V+6*U+4*(u+O)+6*Bo+2*err n+2 at hv
  by_cases low : z ≤ 4*T
  · linarith only [low, hv, vhi, hcap, cover, hw, hS, sb, hs, hZ, hk, hG, hBo, herr]
  · have h4 : 4*s ≤ z := by clear * - hS sb hw hO hu hZ su herr low; omega
    have hgb := gap_budget ht hs sh h4 gap ind
    change s-2 ≤ 2*(G+K) at hgb
    linarith only [hgb,zh, hv, vhi, hcap, cover, hw, hS, sb, hs, hZ, hk, hG, hBo, herr]
end
end OMA.Four
end

-- from module AStar
section
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
theorem count_cover2 {l r : ℤ} {s P Q : ℤ → Prop}
    (hh : ∀ x, l < x → x ≤ r → s x → P x ∨ Q x) :
    count l r s ≤ count l r P + count l r Q := by
  unfold count; rw [← mass_add]
  apply mass_mono; intro x hx hr
  have h := hh x hx hr
  by_cases hs : s x
  · rcases h hs with h|h <;> rw [bit1 hs,bit1 h] <;> linarith [nonneg_bit (P x),nonneg_bit (Q x)]
  · rw [bit0 hs]; linarith [nonneg_bit (P x),nonneg_bit (Q x)]
theorem count_three_two {l r : ℤ} {P1 P2 P3 H : ℤ → Prop}
    (hh : ∀ x, l < x → x ≤ r → (P1 x → H x) ∧ (P2 x → H x) ∧ (P3 x → H x) ∧ ¬(P1 x ∧ P2 x)) :
    count l r P1 + count l r P2 + count l r P3 ≤ 2*count l r H := by
  unfold count; rw [← mass_add,← mass_add,← mass_mul]
  apply mass_mono; intro x hx hr
  obtain ⟨h1,h2,h3,h4⟩ := hh x hx hr
  by_cases a : P1 x <;> by_cases b : P2 x <;> by_cases c : P3 x <;> by_cases d : H x <;>
    simp_all [bit]
theorem shift_hole_le {l r d L R : ℤ} {q : ℤ → Prop} (hl : L ≤ l+d) (hr : r+d ≤ R) :
    count l r (fun y => q (y+d)) ≤ count L R q := by
  rw [count_shift]; exact count_subinterval hl hr q
theorem v2_holes {t : ℤ} {p : ℤ → Prop} (ht : 0 ≤ t) (ind : independent p) :
    count (64*t) (128*t) (fun x => x%8=4 ∧ ¬p x) ≤
      count (16*t) (32*t) (oddHole p) + count (32*t) (64*t) (fun q => q%4=2 ∧ blank p q) := by
  have d4 : count (64*t) (128*t) (fun x => x%8=4 ∧ ¬p x) =
      count (16*t) (32*t) (fun r => r%2=1 ∧ ¬p (4*r)) := by
    calc
      _ = count (64*t) (128*t) (fun x => x%4=0 ∧ (x%8=4 ∧ ¬p x)) :=
          count_eq (fun x _ _ => ⟨fun ⟨h1,h2⟩ => ⟨by omega,h1,h2⟩,fun ⟨_,h⟩ => h⟩)
      _ = count (64*t/4) (128*t/4) (fun r => (4*r)%8=4 ∧ ¬p (4*r)) := count_dilate _ _ 4 (by decide) _
      _ = _ := by
        rw [show 64*t/4 = 16*t by omega, show 128*t/4 = 32*t by omega]
        exact count_eq (fun r _ _ => ⟨fun ⟨h1,h2⟩ => ⟨by omega,h2⟩,fun ⟨h1,h2⟩ => ⟨by omega,h2⟩⟩)
  have sp : count (16*t) (32*t) (fun r => r%2=1 ∧ ¬p (4*r)) ≤
      count (16*t) (32*t) (oddHole p) + count (16*t) (32*t) (fun r => r%2=1 ∧ ¬p (2*r) ∧ ¬p (2*(2*r))) :=
    count_cover2 (fun r hl _ ⟨h1,h2⟩ => by
      by_cases hr : p r
      · right; exact ⟨h1,ind r (by omega) hr,by rw [show 2*(2*r) = 4*r by ring]; exact h2⟩
      · left; exact ⟨h1,hr⟩)
  have d2 : count (32*t) (64*t) (fun q => q%4=2 ∧ blank p q) =
      count (16*t) (32*t) (fun r => r%2=1 ∧ ¬p (2*r) ∧ ¬p (2*(2*r))) := by
    calc
      _ = count (32*t) (64*t) (fun q => q%2=0 ∧ (q%4=2 ∧ blank p q)) :=
          count_eq (fun x _ _ => ⟨fun ⟨h1,h2⟩ => ⟨by omega,h1,h2⟩,fun ⟨_,h⟩ => h⟩)
      _ = count (32*t/2) (64*t/2) (fun r => (2*r)%4=2 ∧ blank p (2*r)) := count_dilate _ _ 2 (by decide) _
      _ = _ := by
        rw [show 32*t/2 = 16*t by omega, show 64*t/2 = 32*t by omega]
        exact count_eq (fun r _ _ => ⟨fun ⟨h1,h2⟩ => ⟨by omega,h2⟩,fun ⟨h1,h2⟩ => ⟨by omega,h2⟩⟩)
  linarith
end
end OMA.Four
end

-- from module CT
section
namespace OMA.CT
open Finset OMA.Four
open scoped Classical
noncomputable section
def F (n : ℤ) : ℤ := (n+1)/2 + (n/4+1)/2
def CTset (p : ℤ → Prop) (n : ℤ) : Prop := ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c →
  a + b ≤ n → a + c ≤ n → b + c ≤ n → tri p a b c → clean a b c
theorem count_or_add {l r : ℤ} {A B : ℤ → Prop} (h : ∀ x, l < x → x ≤ r → A x → B x → False) :
    count l r A + count l r B ≤ count l r (fun x => A x ∨ B x) := by
  unfold count; rw [← mass_add]; apply mass_mono; intro x hl hr
  have hx := h x hl hr
  by_cases a : A x <;> by_cases b : B x
  · exact absurd b (hx a)
  · rw [bit1 a, bit0 b, bit1 (Or.inl a)]; omega
  · rw [bit0 a, bit1 b, bit1 (Or.inr b)]; omega
  · rw [bit0 a, bit0 b]; exact nonneg_bit _
theorem count_ge_one {l r x : ℤ} {P : ℤ → Prop} (hl : l < x) (hr : x ≤ r) (hP : P x) : 1 ≤ count l r P := by
  rw [count_card]
  have : 0 < ((Ioc l r).filter P).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hr⟩, hP⟩⟩
  omega
theorem count_le_one_of {x : ℤ} (P : ℤ → Prop) : count (x-1) x P ≤ 1 := by
  have := count_length (show x - 1 ≤ x by omega) P; omega
theorem parity_lemma : ∀ (T : ℕ) (A : ℤ → Prop),
    (∀ a b : ℤ, 0 < a → 0 < b → a + b ≤ T → A a → A b → a%2 = b%2 → ¬A (a+b)) →
    count 0 T A ≤ ((T:ℤ)+1)/2 := by
  intro T
  induction T with
  | zero =>
    intro A _
    have := count_length (show (0:ℤ) ≤ 0 by omega) A
    simp only [Nat.cast_zero] at this ⊢
    omega
  | succ T ih =>
    intro A hA
    have ih' := ih A (fun a b ha hb hab => hA a b ha hb (by push_cast; omega))
    push_cast
    have sp := count_split (show (0:ℤ) ≤ T by positivity) (show (T:ℤ) ≤ T+1 by omega) A
    have one := count_le_one_of (x := (T:ℤ)+1) A
    rw [show (T:ℤ)+1-1 = T by ring] at one
    by_cases hT : A ((T:ℤ)+1)
    · rcases Int.emod_two_eq_zero_or_one ((T:ℤ)+1) with he | ho
      · 
        set z : ℤ := (T:ℤ)+1 with hz
        set m : ℤ := z/2 with hm
        have hz2 : z = 2*m := by omega
        have hm0 : 1 ≤ m := by omega
        have nm : ¬A m := fun h => hA m m (by omega) (by omega) (by omega) h h rfl (by rw [← two_mul, ← hz2]; exact hT)
        have s1 := count_split (show (0:ℤ) ≤ m-1 by omega) (show m-1 ≤ (T:ℤ) by omega) A
        have s2 := count_split (show m-1 ≤ m by omega) (show m ≤ (T:ℤ) by omega) A
        have zm : count (m-1) m A = 0 := by
          have h0 := count_nonneg (m-1) m A
          have h1 : count (m-1) m A ≤ count (m-1) m (fun _ => False) :=
            count_mono (fun x hl hr hx => by
              have : x = m := by omega
              subst this; exact nm hx)
          have h2 : count (m-1) m (fun _ => False) = 0 := by
            unfold count; simp only [bit, if_false]; exact mass_zero _ _
          omega
        have refl := reflect_count 0 (m-1) z A
        rw [show z - (m-1) - 1 = m by omega, show z - 0 - 1 = (T:ℤ) by omega] at refl
        have pair := count_or_add (l := 0) (r := m-1) (A := A) (B := fun x => A (z - x)) (by
          intro x hl hr h1 h2
          exact hA x (z - x) hl (by omega) (by omega) h1 h2 (by omega) (by rw [show x + (z - x) = z by ring]; exact hT))
        have len := count_length (show (0:ℤ) ≤ m-1 by omega) (fun x => A x ∨ A (z - x))
        omega
      · omega
    · have z0 : count (T:ℤ) (T+1) A = 0 := by
        have h0 := count_nonneg (T:ℤ) (T+1) A
        have h1 : count (T:ℤ) (T+1) A ≤ count (T:ℤ) (T+1) (fun _ => False) :=
          count_mono (fun x hl hr hx => by
            have : x = (T:ℤ)+1 := by omega
            subst this; exact hT hx)
        have h2 : count (T:ℤ) (T+1) (fun _ => False) = 0 := by
          unfold count; simp only [bit, if_false]; exact mass_zero _ _
        omega
      omega
theorem ineq1a {p : ℤ → Prop} (ind : independent p) {n : ℤ} (hn : 0 ≤ n) :
    count 0 n p + count (n/2) n (oddHole p) ≤ (n - n/2) + count 0 (n/4) p := by
  have s1 := count_split (show (0:ℤ) ≤ n/4 by omega) (show n/4 ≤ n/2 by omega) p
  have s2 := count_split (show (0:ℤ) ≤ n/2 by omega) (show n/2 ≤ n by omega) p
  have pt := count_part (n/2) n p oddZ
  have om := odds_minus (l := n/2) (r := n) p
  
  have d1 : count (n/4) (n/2) p ≤ count (n/4) (n/2) (fun x => (fun y => y%2=0 ∧ ¬p y) (2*x)) :=
    count_mono (fun x hl _ hx => ⟨by omega, ind x (by omega) hx⟩)
  have d2 := count_dilate (2*(n/4)+1) (2*(n/2)) 2 (by norm_num) (fun y => ¬p y)
  rw [show (2*(n/4)+1)/2 = n/4 by omega, show 2*(n/2)/2 = n/2 by omega] at d2
  have d3 : count (2*(n/4)+1) (2*(n/2)) (fun x => x%2=0 ∧ ¬p x) ≤ count (n/2) n (fun x => x%2=0 ∧ ¬p x) :=
    count_subinterval (by omega) (by omega) _
  have e1 : count (n/4) (n/2) (fun x => (fun y => y%2=0 ∧ ¬p y) (2*x)) =
      count (n/4) (n/2) (fun x => ¬p (2*x)) :=
    count_eq (fun x _ _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩)
  have c1 : count (n/2) n (fun x => p x ∧ ¬oddZ x) + count (n/2) n (fun x => x%2=0 ∧ ¬p x) =
      count (n/2) n (fun x => ¬oddZ x) := by
    unfold count; rw [← mass_add]; apply mass_eq; intro x _ _
    by_cases a : p x <;> by_cases b : x%2=1 <;> simp [bit, oddZ, a, b] <;> omega
  have tot := count_total (show n/2 ≤ n by omega) oddZ
  linarith
theorem ineq1b {p : ℤ → Prop} (ind : independent p) {n : ℤ} (hn : 0 ≤ n) :
    count 0 n p + count (n/2) n (oddHole p) ≤ (n - n/2) + count 0 (n/4) (fun j => p (4*j)) := by
  have part : count 0 n p = count 0 n (fun x => x%2=1 ∧ p x) + count 0 n (fun x => x%2=0 ∧ ((x/2)%2=1 ∧ p x)) +
      count 0 n (fun x => x%4=0 ∧ p x) := by
    unfold count; rw [← mass_add, ← mass_add]; apply mass_eq; intro x _ _
    by_cases a : p x
    · rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with h|h|h|h <;>
        simp [bit, a] <;> omega
    · simp [bit, a]
  have m4 : count 0 n (fun x => x%4=0 ∧ p x) = count 0 (n/4) (fun j => p (4*j)) := by
    rw [count_dilate _ _ 4 (by norm_num), show (0:ℤ)/4 = 0 by norm_num]
  have m2 : count 0 n (fun x => x%2=0 ∧ ((x/2)%2=1 ∧ p x)) = count 0 (n/2) (fun y => y%2=1 ∧ p (2*y)) := by
    rw [count_dilate _ _ 2 (by norm_num), show (0:ℤ)/2 = 0 by norm_num]
    exact count_eq (fun y _ _ => by simp only [show 2*y/2 = y by omega])
  have sp := count_split (show (0:ℤ) ≤ n/2 by omega) (show n/2 ≤ n by omega) (fun x => x%2=1 ∧ p x)
  have low : count 0 (n/2) (fun x => x%2=1 ∧ p x) + count 0 (n/2) (fun y => y%2=1 ∧ p (2*y)) ≤
      count 0 (n/2) (fun x => x%2=1) := by
    unfold count; rw [← mass_add]; apply mass_mono; intro x hx _
    have hi := ind x hx
    rcases Int.emod_two_eq_zero_or_one x with c|c
    · have n1 : ¬(x%2=1 ∧ p x) := fun h => by omega
      have n2 : ¬(x%2=1 ∧ p (2*x)) := fun h => by omega
      rw [bit0 n1, bit0 n2]; exact nonneg_bit _
    · by_cases a : p x
      · have n2 : ¬(x%2=1 ∧ p (2*x)) := fun h => hi a h.2
        rw [bit1 ⟨c, a⟩, bit0 n2, bit1 c]; norm_num
      · have n1 : ¬(x%2=1 ∧ p x) := fun h => a h.2
        rw [bit0 n1]
        by_cases b : p (2*x)
        · rw [bit1 ⟨c, b⟩, bit1 c]; omega
        · rw [bit0 (fun h => b h.2), add_zero]; exact nonneg_bit _
  have om := odds_minus (l := n/2) (r := n) p
  have e1 : count (n/2) n (fun x => p x ∧ oddZ x) = count (n/2) n (fun x => x%2=1 ∧ p x) :=
    count_eq (fun x _ _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)
  have o1 := mod_count (t := 1) (l := 0) (r := n/2) (by omega) (show (0:ℤ)<2 by decide)
  have o2 := mod_count (t := 1) (l := n/2) (r := n) (by omega) (show (0:ℤ)<2 by decide)
  have e2 : count 0 (n/2) (fun x => x%2=1) = count 0 (n/2) (fun x => x%2=1%2) := rfl
  change count (n/2) n oddZ = _ at o2
  have e3 : count (n/2) n oddZ = count (n/2) n (fun x => x%2=1%2) := rfl
  omega
theorem count_three_le' {l r : ℤ} {s A B C : ℤ → Prop}
    (hh : ∀ x, l < x → x ≤ r → s x → A x ∨ B x ∨ C x) :
    count l r s ≤ count l r A + count l r B + count l r C := by
  have h := count_cover4 (l := l) (r := r) (s := s) (p := A) (q := B) (v := C) (w := fun _ => False)
    (fun x hl hr hs => by rcases hh x hl hr hs with h|h|h <;> simp [h])
  have z : count l r (fun _ => False) = 0 := by
    unfold count; simp only [bit, if_false]; exact mass_zero _ _
  linarith
theorem claim {p : ℤ → Prop} {n a b : ℤ} (hn : 0 ≤ n) (hct : CTset p n)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ n/4) (ea : a%2=0) (eb : b%2=0)
    (pa : p a) (pb : p b) (pab : p (a+b)) (habn : a + b ≤ n) :
    (n/4/4 + 1)/2 ≤ count (n/2) n (oddHole p) := by
  have bl : ∀ c, n/2 < c → c ≤ n - b → c%2=1 → ¬(p (c+0) ∧ p (c+a) ∧ p (c+b)) := by
    intro c h1 h2 co ⟨q0,qa,qb⟩
    rw [add_zero] at q0
    have cl := hct a b c ha (by omega) (by omega) habn (by omega) (by omega)
      ⟨pa, pb, q0, by omega, by omega, by omega, pab, by rw [add_comm]; exact qa, by rw [add_comm]; exact qb⟩
    unfold clean at cl; omega
  have cov := count_three_le' (l := n/2) (r := n-b) (s := fun c => c%2=1)
    (A := fun c => oddHole p (c+0)) (B := fun c => oddHole p (c+a)) (C := fun c => oddHole p (c+b)) (by
      intro c hl hr co
      have hb' := bl c hl hr co
      rcases em (p (c+0)) with a0|a0
      swap; · exact Or.inl ⟨by dsimp only [oddZ]; omega, a0⟩
      rcases em (p (c+a)) with a1|a1
      swap; · exact Or.inr (Or.inl ⟨by dsimp only [oddZ]; omega, a1⟩)
      rcases em (p (c+b)) with a2|a2
      swap; · exact Or.inr (Or.inr ⟨by dsimp only [oddZ]; omega, a2⟩)
      exact absurd ⟨a0,a1,a2⟩ hb')
  have w : ∀ e, 0 ≤ e → e ≤ b → count (n/2) (n-b) (fun c => oddHole p (c+e)) ≤ count (n/2) n (oddHole p) := by
    intro e h0 h1
    rw [count_shift]; exact count_subinterval (by omega) (by omega) _
  have w0 := w 0 le_rfl (by omega)
  have wa := w a (by omega) (by omega)
  have wb := w b (by omega) le_rfl
  have mc := mod_count (t := 1) (l := n/2) (r := n-b) (by omega) (show (0:ℤ)<2 by decide)
  have e : count (n/2) (n-b) (fun c => c%2=1) = count (n/2) (n-b) (fun x => x%2=1%2) := rfl
  omega
theorem odd_in_of_zero {p : ℤ → Prop} {l r x : ℤ} (h0 : count l r (oddHole p) = 0) (hl : l < x) (hr : x ≤ r)
    (xo : x%2=1) : p x := by
  by_contra hx
  have := count_ge_one (P := oddHole p) hl hr ⟨xo, hx⟩
  omega
theorem arith3 (K : ℤ) (h : 0 ≤ K) (k6 : ¬K%8=6) :
    (K/4+1)/2 + (3*K/8 - K/4) + (K - 3*K/4) ≤ (K+1)/2 := by
  obtain ⟨t, r, rfl, hr0, hr8⟩ : ∃ t r, K = 8*t + r ∧ 0 ≤ r ∧ r < 8 := ⟨K/8, K%8, by omega, by omega, by omega⟩
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
set_option maxHeartbeats 8000000 in
theorem ct_bound : ∀ n : ℕ, ∀ p : ℤ → Prop, independent p → CTset p n → count 0 n p ≤ F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p ind hct
  have hn : (0:ℤ) ≤ n := by positivity
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have := count_length (show (0:ℤ) ≤ 0 by omega) p
    unfold F; simp only [Nat.cast_zero] at *; omega
  
  have hK : ((n/4 : ℕ) : ℤ) = (n:ℤ)/4 := by push_cast; omega
  have hL := ih (n/4) (by omega) (fun x => p x ∧ x ≤ (n:ℤ)/4) (fun x hx h1 h2 => ind x hx h1.1 h2.1) (by
    intro a b c pa pb pc hab hac hbc tr
    obtain ⟨qa,qb,qc,dab,dac,dbc,sab,sac,sbc⟩ := tr
    exact hct a b c pa pb pc (by omega) (by omega) (by omega)
      ⟨qa.1,qb.1,qc.1,dab,dac,dbc,sab.1,sac.1,sbc.1⟩)
  rw [hK] at hL
  have eL : count 0 ((n:ℤ)/4) (fun x => p x ∧ x ≤ (n:ℤ)/4) = count 0 ((n:ℤ)/4) p :=
    count_eq (fun x _ hr => ⟨fun h => h.1, fun h => ⟨h, hr⟩⟩)
  have i1 := ineq1a ind hn
  have i2 := ineq1b ind hn
  have hd0 := count_nonneg ((n:ℤ)/2) n (oddHole p)
  unfold F at hL ⊢
  by_cases hds : ((n:ℤ)/4/4 + 1)/2 ≤ count ((n:ℤ)/2) n (oddHole p)
  · omega
  push_neg at hds
  have cl : ∀ a b : ℤ, 0 < a → a < b → b ≤ (n:ℤ)/4 → a%2=0 → b%2=0 → p a → p b → p (a+b) →
      a + b ≤ n → False := fun a b ha hab hb ea eb pa pb pab habn => by
    have := claim hn hct ha hab hb ea eb pa pb pab habn; omega
  by_cases piv : ∃ q, p q ∧ q%4 = 0 ∧ (n:ℤ)/2 < q ∧ q ≤ n - (n:ℤ)/4
  · 
    obtain ⟨q, pq, q4, hq1, hq2⟩ := piv
    have hpar := parity_lemma (n/4) (fun a => 0 < a ∧ a ≤ (n:ℤ)/4 ∧ p a ∧ (a%2=0 ∨ p (q+a))) (by
      intro a b ha hb hab ⟨_, ha', pa, oa⟩ ⟨_, hb', pb, ob⟩ hs ⟨_, _, pab, _⟩
      rw [hK] at hab
      by_cases e : a = b
      · subst e; exact ind a ha pa (by rw [two_mul]; exact pab)
      rcases Int.emod_two_eq_zero_or_one a with ea|oa'
      · rcases lt_or_gt_of_ne e with h|h
        · exact cl a b ha h hb' ea (by omega) pa pb pab (by omega)
        · exact cl b a hb h ha' (by omega) ea pb pa (by rw [add_comm]; exact pab) (by omega)
      · have qa : p (q+a) := oa.resolve_left (by omega)
        have qb : p (q+b) := ob.resolve_left (by omega)
        have cln := hct a b q ha hb (by omega) (by omega) (by omega) (by omega)
          ⟨pa, pb, pq, e, by omega, by omega, pab, by rw [add_comm]; exact qa, by rw [add_comm]; exact qb⟩
        unfold clean at cln; omega)
    rw [hK] at hpar
    have cov := count_three_le' (l := 0) (r := (n:ℤ)/4) (s := p)
      (A := fun a => 0 < a ∧ a ≤ (n:ℤ)/4 ∧ p a ∧ (a%2=0 ∨ p (q+a))) (B := fun a => oddHole p (a+q)) (C := fun _ => False) (by
        intro a hl hr pa
        by_cases h : a%2=0 ∨ p (q+a)
        · exact Or.inl ⟨hl, hr, pa, h⟩
        · push_neg at h
          exact Or.inr (Or.inl ⟨by dsimp only [oddZ]; omega, by rw [add_comm]; exact h.2⟩))
    have zF : count 0 ((n:ℤ)/4) (fun _ => False) = 0 := by
      unfold count; simp only [bit, if_false]; exact mass_zero _ _
    have sh : count 0 ((n:ℤ)/4) (fun a => oddHole p (a+q)) ≤ count ((n:ℤ)/2) n (oddHole p) := by
      rw [count_shift]; exact count_subinterval (by omega) (by omega) _
    omega
  · 
    push_neg at piv
    set K : ℤ := (n:ℤ)/4 with hKdef
    have hK0 : 0 ≤ K := by omega
    have s1 := count_split (show (0:ℤ) ≤ 3*K/8 by omega) (show 3*K/8 ≤ K/2 by omega) (fun j => p (4*j))
    have s2 := count_split (show (0:ℤ) ≤ K/2 by omega) (show K/2 ≤ 3*K/4 by omega) (fun j => p (4*j))
    have s3 := count_split (show (0:ℤ) ≤ 3*K/4 by omega) (show 3*K/4 ≤ K by omega) (fun j => p (4*j))
    
    have zJV : count (K/2) (3*K/4) (fun j => p (4*j)) = 0 := by
      have h0 := count_nonneg (K/2) (3*K/4) (fun j => p (4*j))
      have h1 : count (K/2) (3*K/4) (fun j => p (4*j)) ≤ count (K/2) (3*K/4) (fun _ => False) :=
        count_mono (fun j hl hr hj => by
          have := piv (4*j) hj (by omega) (by omega); omega)
      have h2 : count (K/2) (3*K/4) (fun _ => False) = 0 := by
        unfold count; simp only [bit, if_false]; exact mass_zero _ _
      omega
    
    have hWJ : count (3*K/8) (K/2) (fun j => p (4*j)) ≤ count (3*K/4) K (fun j => ¬p (4*j)) := by
      have d1 : count (3*K/8) (K/2) (fun j => p (4*j)) ≤ count (3*K/8) (K/2) (fun j => ¬p (4*(2*j))) :=
        count_mono (fun j hl _ hj => by
          have := ind (4*j) (by omega) hj; rwa [show 2*(4*j) = 4*(2*j) by ring] at this)
      have d2 : count (2*(3*K/8)+1) (2*(K/2)) (fun x => x%2=0 ∧ ¬p (4*x)) =
          count (3*K/8) (K/2) (fun j => ¬p (4*(2*j))) := by
        rw [count_dilate _ _ 2 (by norm_num), show (2*(3*K/8)+1)/2 = 3*K/8 by omega,
          show 2*(K/2)/2 = K/2 by omega]
      have d3 : count (2*(3*K/8)+1) (2*(K/2)) (fun x => x%2=0 ∧ ¬p (4*x)) ≤ count (3*K/4) K (fun j => ¬p (4*j)) :=
        calc
          _ ≤ count (2*(3*K/8)+1) (2*(K/2)) (fun j => ¬p (4*j)) := count_mono (fun _ _ _ h => h.2)
          _ ≤ _ := count_subinterval (by omega) (by omega) _
      linarith
    have hVK : count (3*K/4) K (fun j => p (4*j)) + count (3*K/4) K (fun j => ¬p (4*j)) = K - 3*K/4 :=
      count_total (show 3*K/4 ≤ K by omega) (fun j => p (4*j))
    have s4 := count_split (show (0:ℤ) ≤ K/4 by omega) (show K/4 ≤ 3*K/8 by omega) (fun j => p (4*j))
    have hlen := count_length (show K/4 ≤ 3*K/8 by omega) (fun j => p (4*j))
    
    have hu : ((n/16 : ℕ) : ℤ) = K/4 := by push_cast; omega
    have hpar := parity_lemma (n/16) (fun j => 0 < j ∧ j ≤ K/4 ∧ p (4*j)) (by
      intro i j hi hj hij ⟨_, hi', pi⟩ ⟨_, hj', pj⟩ _ ⟨_, _, pij⟩
      rw [hu] at hij
      by_cases e : i = j
      · subst e; exact ind (4*i) (by omega) pi (by rw [show 2*(4*i) = 4*(i+i) by ring]; exact pij)
      rcases lt_or_gt_of_ne e with h|h
      · exact cl (4*i) (4*j) (by omega) (by omega) (by omega) (by omega) (by omega) pi pj
          (by rw [show 4*i+4*j = 4*(i+j) by ring]; exact pij) (by omega)
      · exact cl (4*j) (4*i) (by omega) (by omega) (by omega) (by omega) (by omega) pj pi
          (by rw [show 4*j+4*i = 4*(i+j) by ring]; exact pij) (by omega))
    rw [hu] at hpar
    have eu : count 0 (K/4) (fun j => 0 < j ∧ j ≤ K/4 ∧ p (4*j)) = count 0 (K/4) (fun j => p (4*j)) :=
      count_eq (fun j hl hr => ⟨fun h => h.2.2, fun h => ⟨hl, hr, h⟩⟩)
    by_cases k6 : K%8 = 6
    · by_cases hd1 : 1 ≤ count ((n:ℤ)/2) n (oddHole p)
      · omega
      · 
        have hd00 : count ((n:ℤ)/2) n (oddHole p) = 0 := by omega
        have hw : ((3*(n/4)/8 : ℕ) : ℤ) = 3*K/8 := by push_cast; omega
        have hpar2 := parity_lemma (3*(n/4)/8) (fun j => 0 < j ∧ j ≤ 3*K/8 ∧ p (4*j)) (by
          intro i j hi hj hij ⟨_, hi', pi⟩ ⟨_, hj', pj⟩ _ ⟨_, _, pij⟩
          rw [hw] at hij
          by_cases e : i = j
          · subst e; exact ind (4*i) (by omega) pi (by rw [show 2*(4*i) = 4*(i+i) by ring]; exact pij)
          set c : ℤ := (n:ℤ)/2 + 1 + ((n:ℤ)/2)%2 with hc
          have pc : p c := odd_in_of_zero hd00 (by omega) (by omega) (by omega)
          have pci : p (c + 4*i) := odd_in_of_zero hd00 (by omega) (by omega) (by omega)
          have pcj : p (c + 4*j) := odd_in_of_zero hd00 (by omega) (by omega) (by omega)
          have cln := hct (4*i) (4*j) c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            ⟨pi, pj, pc, by omega, by omega, by omega, by rw [show 4*i+4*j = 4*(i+j) by ring]; exact pij,
              by rw [add_comm]; exact pci, by rw [add_comm]; exact pcj⟩
          unfold clean at cln; omega)
        rw [hw] at hpar2
        have ew : count 0 (3*K/8) (fun j => 0 < j ∧ j ≤ 3*K/8 ∧ p (4*j)) = count 0 (3*K/8) (fun j => p (4*j)) :=
          count_eq (fun j hl hr => ⟨fun h => h.2.2, fun h => ⟨hl, hr, h⟩⟩)
        omega
    · have hB : count 0 K (fun j => p (4*j)) ≤ (K/4+1)/2 + (3*K/8 - K/4) + (K - 3*K/4) := by linarith
      have ar := arith3 K hK0 k6
      have hh : (n:ℤ) - (n:ℤ)/2 = ((n:ℤ)+1)/2 := by omega
      linarith
end
end OMA.CT
end

-- from module CTRes
section
namespace OMA.CT
open Finset OMA.Four
open scoped Classical
noncomputable section
theorem ctset_of_res {p : ℤ → Prop} {t : ℕ}
    (res : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ≤ 8*(t:ℤ) → b ≤ 8*(t:ℤ) → c ≤ 8*(t:ℤ) →
      tri p a b c → clean a b c) : CTset p ((8*t : ℕ) : ℤ) := by
  intro a b c pa pb pc hab hac hbc tr
  push_cast at hab hac hbc
  exact res a b c pa pb pc (by omega) (by omega) (by omega) tr
theorem lemmaR (t : ℕ) (p : ℤ → Prop) (ind : independent p)
    (res : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ≤ 8*(t:ℤ) → b ≤ 8*(t:ℤ) → c ≤ 8*(t:ℤ) →
      tri p a b c → clean a b c) :
    count 0 (32*(t:ℤ)) p ≤ 16*t + F (8*t) ∧ count 0 (32*(t:ℤ)) p ≤ 21*t := by
  have hc := ct_bound (8*t) p ind (ctset_of_res res)
  push_cast at hc
  have bc := block_capacity (M := 8*(t:ℤ)) (by positivity) p ind
  rw [show 4*(8*(t:ℤ)) = 32*t by ring] at bc
  have sp := count_split (show (0:ℤ) ≤ 8*t by positivity) (show 8*(t:ℤ) ≤ 32*t by omega) p
  have hF : F (8*(t:ℤ)) = 5*t := by unfold F; omega
  constructor <;> omega
theorem finite_reduction_res (m t : ℕ) (p : ℤ → Prop) (ind : independent p)
    (res : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ≤ 8*(t:ℤ) → b ≤ 8*(t:ℤ) → c ≤ 8*(t:ℤ) →
      tri p a b c → clean a b c) :
    count 0 (32*t*4^m) p ≤ 21*t + ∑ j ∈ Finset.range m, 16*(t:ℤ)*4^(m-j) := by
  have h1 := reduction_step m t p ind
  have h2 := (lemmaR t p ind res).2
  linarith
theorem finite_reduction_density_res (m t : ℕ) (p : ℤ → Prop) (ind : independent p)
    (res : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ≤ 8*(t:ℤ) → b ≤ 8*(t:ℤ) → c ≤ 8*(t:ℤ) →
      tri p a b c → clean a b c) :
    ((count 0 (32*t*4^m) p : ℤ) : ℚ) ≤ cc (m+4) * ((32*(t:ℤ)*4^m : ℤ) : ℚ) := by
  have h := finite_reduction_res m t p ind res
  have h' : ((count 0 (32*t*4^m) p : ℤ) : ℚ) ≤
      ((21*t + ∑ j ∈ Finset.range m, 16*(t:ℤ)*4^(m-j) : ℤ) : ℚ) := by
    exact_mod_cast h
  rw [← budget_identity m t]
  exact h'
end
end OMA.CT
end

-- from module Residue
section
namespace OMA.Residue
open Finset OMA.Four
open scoped Classical
noncomputable section
theorem good_evenV_aux (n : ℕ) : ∀ x : ℤ, 0 < x → x.toNat ≤ n →
    ((Good x ↔ evenV x) ∧ (¬ Good x ↔ oddV x)) := by
  induction n with
  | zero => intro x hx h; omega
  | succ n ih =>
    intro x hx hn
    rcases Int.emod_two_eq_zero_or_one x with he | ho
    · obtain ⟨z, rfl⟩ : ∃ z, x = 2 * z := ⟨x / 2, by omega⟩
      have hz : 0 < z := by omega
      have h := ih z hz (by omega)
      have gd := goodDouble hz
      constructor
      · rw [gd, h.2]; exact ⟨evenV_double, oddV_half⟩
      · rw [gd, not_not, h.1]; exact ⟨oddV_double, evenV_half⟩
    · have hg := goodOdd ho hx.le
      exact ⟨⟨fun _ => evenV_odd ho, fun _ => hg⟩,
        ⟨fun h => absurd hg h, fun h => absurd h (not_oddV_odd ho)⟩⟩
theorem good_iff_evenV {x : ℤ} (hx : 0 < x) : Good x ↔ evenV x :=
  (good_evenV_aux x.toNat x hx le_rfl).1
theorem count_certified (D : Finset ℤ) (J : ℕ) {l r : ℤ} :
    (NE D J : ℤ) * ((r - l) - 2 * 2 ^ J) ≤ 2 ^ J * count l r (fun y => ∀ d ∈ D, evenV (y + d)) := by
  set M : ℤ := 2 ^ J with hMdef
  have hM : 0 < M := by positivity
  have hcnt := count_nonneg l r (fun y => ∀ d ∈ D, evenV (y + d))
  have hNE0 : (0 : ℤ) ≤ NE D J := by positivity
  by_cases hsmall : r - l < 2 * M
  · nlinarith
  push Not at hsmall
  set C := (range (2 ^ J)).filter (fun y : ℕ => ∀ d ∈ D, ev J ((y : ℤ) + d)) with hC
  have hNE : NE D J = C.card := rfl
  set base : ℤ := M * (l / M + 1) with hbase
  set q : ℤ := (r - base) / M with hq
  have hl1 := Int.emod_add_mul_ediv l M
  have hl2 := Int.emod_nonneg l (ne_of_gt hM)
  have hl3 := Int.emod_lt_of_pos l hM
  have hr1 := Int.emod_add_mul_ediv (r - base) M
  have hr2 := Int.emod_nonneg (r - base) (ne_of_gt hM)
  have hr3 := Int.emod_lt_of_pos (r - base) hM
  have hb1 : l < base := by rw [hbase, mul_add]; linarith
  have hb2 : base ≤ l + M := by rw [hbase, mul_add]; linarith
  have hMq : M * q ≤ r - base := by rw [hq]; linarith
  have hMq' : r - base - M < M * q := by rw [hq]; linarith
  have hq0 : 0 ≤ q := by
    by_contra hneg
    push Not at hneg
    have : M * q ≤ M * (-1) := mul_le_mul_of_nonneg_left (by omega) hM.le
    linarith
  
  have key : C.card * q.toNat ≤
      ((Ioc l r).filter (fun y => ∀ d ∈ D, evenV (y + d))).card := by
    rw [← card_range q.toNat, ← card_product]
    apply card_le_card_of_injOn (fun pr : ℕ × ℕ => base + M * (pr.2 : ℤ) + (pr.1 : ℤ))
    · intro pr hpr
      rw [mem_coe, mem_product] at hpr
      obtain ⟨hc, hj⟩ := hpr
      rw [mem_filter, mem_range] at hc
      rw [mem_range] at hj
      have hcM : (pr.1 : ℤ) < M := by rw [hMdef]; exact_mod_cast hc.1
      have hjq : (pr.2 : ℤ) ≤ q - 1 := by omega
      have hMj : M * (pr.2 : ℤ) ≤ M * (q - 1) := mul_le_mul_of_nonneg_left hjq hM.le
      have hj0 : 0 ≤ M * (pr.2 : ℤ) := by positivity
      rw [mem_coe, mem_filter, mem_Ioc]
      simp only
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have := certified_class (J := J) (c := (pr.1 : ℤ)) hc.2 (l / M + 1 + pr.2)
      rw [show base + M * (pr.2 : ℤ) + (pr.1 : ℤ) = (pr.1 : ℤ) + 2 ^ J * (l / M + 1 + pr.2) by
        rw [hbase, hMdef]; ring]
      exact this
    · intro pr hpr pr' hpr' heq
      rw [mem_coe, mem_product, mem_filter, mem_range] at hpr hpr'
      simp only at heq
      have hc1 : (pr.1 : ℤ) < M := by rw [hMdef]; exact_mod_cast hpr.1.1
      have hc2 : (pr'.1 : ℤ) < M := by rw [hMdef]; exact_mod_cast hpr'.1.1
      have e0 : (pr.1 : ℤ) + M * pr.2 = pr'.1 + M * pr'.2 := by linarith
      have e1 : ((pr.1 : ℤ) + M * pr.2) % M = pr.1 := by
        rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hc1]
      have e2 : ((pr'.1 : ℤ) + M * pr'.2) % M = pr'.1 := by
        rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hc2]
      rw [e0, e2] at e1
      have h1 : pr.1 = pr'.1 := by omega
      have e3 : M * (pr.2 : ℤ) = M * pr'.2 := by rw [h1] at e0; linarith
      have h2 : pr.2 = pr'.2 := by
        have := mul_left_cancel₀ (ne_of_gt hM) e3
        omega
      exact Prod.ext h1 h2
  have hcount : (NE D J : ℤ) * q ≤ count l r (fun y => ∀ d ∈ D, evenV (y + d)) := by
    rw [count_card, hNE]
    have : ((C.card * q.toNat : ℕ) : ℤ) = (C.card : ℤ) * q := by
      push_cast; rw [Int.toNat_of_nonneg hq0]
    rw [← this]
    exact_mod_cast key
  have h1 : (r - l) - 2 * M ≤ M * q := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hNE0
  have h3 := mul_le_mul_of_nonneg_left hcount hM.le
  nlinarith [h2, h3]
theorem count_blocked {t : ℤ} {p : ℤ → Prop} {D : Finset ℤ} (hD : ∀ d ∈ D, 0 ≤ d ∧ d ≤ 32*t)
    (bl : ∀ y, 64*t < y → y ≤ 96*t → ¬ ∀ d ∈ D, p (y + d)) :
    count (64*t) (96*t) (fun y => ∀ d ∈ D, Good (y + d)) ≤
      D.card * count (64*t) (128*t) (gHole p) := by
  calc count (64*t) (96*t) (fun y => ∀ d ∈ D, Good (y + d))
      ≤ ∑ d ∈ D, count (64*t) (96*t) (fun y => gHole p (y + d)) := by
        simp only [count, mass]
        rw [Finset.sum_comm]
        apply sum_le_sum
        intro y hy
        rw [mem_Ioc] at hy
        by_cases hY : ∀ d ∈ D, Good (y + d)
        · obtain ⟨d, hd, hnp⟩ : ∃ d ∈ D, ¬ p (y + d) := by
            by_contra hc
            push Not at hc
            exact bl y hy.1 hy.2 hc
          rw [bit1 hY]
          calc (1 : ℤ) = bit (gHole p (y + d)) := (bit1 ⟨hY d hd, hnp⟩).symm
            _ ≤ ∑ d ∈ D, bit (gHole p (y + d)) :=
              single_le_sum (f := fun d => bit (gHole p (y + d))) (fun d _ => nonneg_bit _) hd
        · rw [bit0 hY]
          exact sum_nonneg (fun d _ => nonneg_bit _)
    _ ≤ ∑ _d ∈ D, count (64*t) (128*t) (gHole p) := by
        apply sum_le_sum
        intro d hd
        rw [count_shift]
        exact count_subinterval (by linarith [hD d hd]) (by linarith [hD d hd]) _
    _ = D.card * count (64*t) (128*t) (gHole p) := by
        rw [sum_const, nsmul_eq_mul]
theorem n_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have := Nat.one_le_two_pow (n := k)
    rw [pow_succ]
    omega
theorem thirtytwo_le (n : ℕ) (hn : 6 ≤ n) : 32 * n ≤ 3 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h64 : 64 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
    rw [pow_succ]
    omega
theorem residue_core {t : ℤ} {p : ℤ → Prop} {D : Finset ℤ} (hn : 6 ≤ D.card)
    (hD : ∀ d ∈ D, 0 ≤ d ∧ d ≤ 32*t) (big : 4 ^ (D.card + 1) ≤ t)
    (bl : ∀ y, 64*t < y → y ≤ 96*t → ¬ ∀ d ∈ D, p (y + d))
    (tight : 3 * 4 ^ (D.card - 1) * count (64*t) (128*t) (gHole p) ≤ 256*t) :
    ¬ ∃ y, ∀ d ∈ D, evenV (y + d) := by
  intro hy
  have hDne : D.Nonempty := card_pos.mp (by omega)
  have LD := lemmaD D hDne hy (2 * D.card + 2)
  have LDz : (4:ℤ) * 2 ^ (2 * D.card + 2) ≤
      3 * 2 ^ D.card * (NE D (2 * D.card + 2) : ℤ) + 2 * (D.card : ℤ) * 2 ^ D.card := by
    exact_mod_cast LD
  have CT := count_certified D (2 * D.card + 2) (l := 64*t) (r := 96*t)
  have mono : count (64*t) (96*t) (fun y => ∀ d ∈ D, evenV (y + d)) ≤
      count (64*t) (96*t) (fun y => ∀ d ∈ D, Good (y + d)) := by
    apply count_mono
    intro y hl _ hy d hd
    have h0 : (0:ℤ) ≤ 4 ^ (D.card + 1) := by positivity
    exact (good_iff_evenV (by linarith [hD d hd])).mpr (hy d hd)
  have BL := count_blocked hD bl
  have hnK : ((D.card : ℕ) : ℤ) ≤ 2 ^ D.card := by exact_mod_cast n_le_two_pow D.card
  have h32 : 32 * ((D.card : ℕ) : ℤ) ≤ 3 * 2 ^ D.card := by exact_mod_cast thirtytwo_le D.card hn
  have hKK : (2:ℤ) ^ D.card * 2 ^ D.card = 4 * 4 ^ (D.card - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, D.card = m + 1 := ⟨D.card - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, ← mul_pow, pow_succ]
    norm_num
    ring
  have hM : (2:ℤ) ^ (2 * D.card + 2) = 4 * (2 ^ D.card * 2 ^ D.card) := by ring
  have hT : (4:ℤ) ^ (D.card + 1) = 2 ^ (2 * D.card + 2) := by
    rw [show (4:ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring_nf
  rw [hT] at big
  
  set n : ℤ := ((D.card : ℕ) : ℤ)
  set K : ℤ := 2 ^ D.card
  set Q : ℤ := 4 ^ (D.card - 1)
  set M : ℤ := 2 ^ (2 * D.card + 2)
  set N : ℤ := (NE D (2 * D.card + 2) : ℤ)
  set U := count (64*t) (128*t) (gHole p)
  set X := count (64*t) (96*t) (fun y => ∀ d ∈ D, evenV (y + d))
  have hK0 : 0 < K := by positivity
  have hM0 : 0 < M := by positivity
  have hn0 : 0 ≤ n := by positivity
  have hU0 : 0 ≤ U := count_nonneg _ _ _
  have ht0 : 0 < t := by linarith
  have hXU : X ≤ n * U := le_trans mono BL
  
  have s1 : 7 * M ≤ 6 * K * N := by
    have := mul_le_mul_of_nonneg_left hnK hK0.le
    nlinarith [LDz, this, hM]
  
  have CT' : N * (32 * t - 2 * M) ≤ M * X := by
    have e : (96 * t - 64 * t) - 2 * M = 32 * t - 2 * M := by ring
    rw [e] at CT
    exact CT
  have hpos : 0 ≤ 32 * t - 2 * M := by linarith
  have s2 := mul_le_mul_of_nonneg_right s1 hpos
  have s3 := mul_le_mul_of_nonneg_left CT' (by positivity : (0:ℤ) ≤ 6 * K)
  have s4 : 6 * K * (M * X) ≤ 6 * K * (M * (n * U)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXU hM0.le) (by positivity)
  have s5 : M * (7 * (32 * t - 2 * M)) ≤ M * (6 * K * n * U) := by nlinarith [s2, s3, s4]
  have s6 : 7 * (32 * t - 2 * M) ≤ 6 * K * n * U := le_of_mul_le_mul_left s5 hM0
  have s7 := mul_le_mul_of_nonneg_left s6 hK0.le
  have s8 : K * (6 * K * n * U) = 8 * n * (3 * Q * U) := by
    rw [show K * (6 * K * n * U) = 6 * (K * K) * n * U by ring, hKK]
    ring
  have s9 : 8 * n * (3 * Q * U) ≤ 8 * n * (256 * t) := mul_le_mul_of_nonneg_left tight (by positivity)
  have s10 := mul_le_mul_of_nonneg_right h32 ht0.le
  have s11 : K * (7 * (32 * t - 2 * M)) ≤ K * (192 * t) := by nlinarith [s7, s8, s9, s10]
  have s12 : 7 * (32 * t - 2 * M) ≤ 192 * t := le_of_mul_le_mul_left s11 hK0
  linarith
def IsClique (p : ℤ → Prop) (K : Finset ℤ) : Prop :=
  (∀ a ∈ K, 0 < a ∧ p a) ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → p (a + b)
def NoClique (p : ℤ → Prop) (k : ℕ) : Prop := ∀ K : Finset ℤ, K.card = k → ¬ IsClique p K
theorem zero_not_mem_clique {p : ℤ → Prop} {K : Finset ℤ} (cl : IsClique p K) : (0:ℤ) ∉ K :=
  fun h => by have := (cl.1 0 h).1; omega
theorem card_insert_zero {p : ℤ → Prop} {K : Finset ℤ} (cl : IsClique p K) :
    (insert 0 K).card = K.card + 1 :=
  card_insert_of_notMem (zero_not_mem_clique cl)
end
end OMA.Residue
end

-- from module ResidueAll
section
namespace OMA.Residue
open Finset OMA.Four Filter
open scoped Classical
noncomputable section
theorem err_small {c : ℝ} (hc : 0 < c) : ∀ᶠ t : ℕ in atTop, (err (128*t) : ℝ) ≤ c * t := by
  have small := (Real.isLittleO_logb_id_atTop (b := (2:ℝ))).bound
    (show 0 < c/10000 by positivity)
  have hl := tendsto_natCast_atTop_atTop.eventually small
  rw [eventually_atTop] at hl
  obtain ⟨n0, hn0⟩ := hl
  have large : ∀ᶠ t : ℕ in atTop, (100:ℝ)/c ≤ t :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop n0, large] with t hN hlarge
  have hm := hn0 (128*t) (by omega)
  change ‖Real.logb 2 ((128*t : ℕ) : ℝ)‖ ≤ c/10000 * ‖((128*t : ℕ) : ℝ)‖ at hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (128*t) : (0:ℝ) ≤ ((128*t : ℕ) : ℝ))] at hm
  have hlm := Real.natLog_le_logb (128*t) 2
  have hh : (Nat.log 2 (128*t) : ℝ) ≤ c/10000 * ((128*t : ℕ) : ℝ) :=
    hlm.trans ((le_abs_self _).trans hm)
  push_cast at hh
  have hl' := (div_le_iff₀ hc).mp hlarge
  unfold err
  push_cast
  nlinarith
end
end OMA.Residue
end

-- from module Clean
section
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
theorem charge4S {l r L R : ℤ} {p S P1 P2 P3 P4 : ℤ → Prop} {i j k m : ℤ}
    (hlo : L ≤ l+i ∧ L ≤ l+j ∧ L ≤ l+k ∧ L ≤ l+m) (hhi : r+i ≤ R ∧ r+j ≤ R ∧ r+k ≤ R ∧ r+m ≤ R)
    (bl : ∀ y, l < y → y ≤ r → S y → ¬(p (y+i) ∧ p (y+j) ∧ p (y+k) ∧ p (y+m)))
    (hS : ∀ y, l < y → y ≤ r → S y → P1 (y+i) ∧ P2 (y+j) ∧ P3 (y+k) ∧ P4 (y+m)) :
    count l r S ≤ count L R (fun x => P1 x ∧ ¬p x) + count L R (fun x => P2 x ∧ ¬p x) +
      count L R (fun x => P3 x ∧ ¬p x) + count L R (fun x => P4 x ∧ ¬p x) := by
  have cov := count_cover4 (l := l) (r := r) (s := S)
    (p := fun y => (fun x => P1 x ∧ ¬p x) (y+i)) (q := fun y => (fun x => P2 x ∧ ¬p x) (y+j))
    (v := fun y => (fun x => P3 x ∧ ¬p x) (y+k)) (w := fun y => (fun x => P4 x ∧ ¬p x) (y+m)) (by
      intro y h1 h2 hs
      have hb := bl y h1 h2 hs; have hq := hS y h1 h2 hs
      by_contra! hc
      exact hb ⟨hc.1 hq.1,hc.2.1 hq.2.1,hc.2.2.1 hq.2.2.1,hc.2.2.2 hq.2.2.2⟩)
  have s1 := shift_hole_le (l := l) (r := r) (d := i) (L := L) (R := R) (q := fun x => P1 x ∧ ¬p x) hlo.1 hhi.1
  have s2 := shift_hole_le (l := l) (r := r) (d := j) (L := L) (R := R) (q := fun x => P2 x ∧ ¬p x)
    hlo.2.1 hhi.2.1
  have s3 := shift_hole_le (l := l) (r := r) (d := k) (L := L) (R := R) (q := fun x => P3 x ∧ ¬p x)
    hlo.2.2.1 hhi.2.2.1
  have s4 := shift_hole_le (l := l) (r := r) (d := m) (L := L) (R := R) (q := fun x => P4 x ∧ ¬p x)
    hlo.2.2.2 hhi.2.2.2
  linarith
theorem pos_low {n : ℕ} {t d r : ℤ} (ht : 0 ≤ t) (hn : 128*t=n) (hd : 0 ≤ d ∧ d ≤ 8*t) (hr : 16*t ≤ r ∧ r ≤ 24*t) :
    r-16*t-err n ≤ 6*count (16*t) r (fun y => PosGood (y+d)) := by
  have hh := pos_shift (n := n) (l := 16*t) (r := r) (a := d) (by omega) (by omega) (by omega)
  rw [abs_le] at hh; omega
theorem pos_pair {n : ℕ} {t d d' : ℤ} (ht : 0 ≤ t) (hn : 128*t=n) (hd : 0 ≤ d ∧ d ≤ 8*t) (hd' : 0 ≤ d' ∧ d' ≤ 8*t)
    (cl : d%4=d'%4) :
    8*t-4*err n-9 ≤ 12*count (16*t) (24*t) (fun y => PosGood (y+d) ∧ PosGood (y+d')) := by
  have p1 := pos_low ht hn hd (r := 24*t) ⟨by omega,le_rfl⟩
  have p2 := pos_low ht hn hd' (r := 24*t) ⟨by omega,le_rfl⟩
  have hu : count (16*t) (24*t) (fun y => PosGood (y+d)) + count (16*t) (24*t) (fun y => PosGood (y+d')) ≤
      count (16*t) (24*t) (fun y => PosGood (y+d) ∧ PosGood (y+d')) +
        count (16*t) (24*t) (fun y => y%4=(-d)%4) := by
    unfold count; rw [← mass_add,← mass_add]; apply mass_mono
    intro y hy _
    by_cases h1 : PosGood (y+d) <;> by_cases h2 : PosGood (y+d')
    all_goals try have h3 := pos_mod h1 (by omega)
    all_goals try have h4 := pos_mod h2 (by omega)
    all_goals by_cases h5 : y%4=(-d)%4 <;> simp only [bit, h1, h2, h5, and_self, and_true, true_and,
      and_false, false_and, if_true, if_false] <;> omega
  have hh := mod4_count (l := 16*t) (r := 24*t) (by omega) (-d)
  rw [abs_le] at hh
  omega
end
end OMA.Four
end

-- from module GBudget
section
namespace OMA.TheoremG
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
theorem three_budget (m t : ℕ) :
    3 * (21*(t:ℤ) + ∑ j ∈ range m, 16*(t:ℤ)*4^(m-j)) = 64*t*4^m-t := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [pow_succ]
    linear_combination ih
theorem cc_mass (m t : ℕ) :
    3 * (cc (m+4) * ((32*(t:ℤ)*4^m : ℤ) : ℚ)) = 64*(t:ℚ)*4^m-t := by
  rw [← budget_identity]
  exact_mod_cast three_budget m t
theorem level_capacity (t h m : ℕ) (hm : h ≤ m) (p : ℤ → Prop) (ind : independent p) :
    3 * count 0 (32*(t:ℤ)*4^m) p ≤
      3 * count 0 (32*(t:ℤ)*4^h) p + 64*t*4^m - 64*t*4^h := by
  induction m, hm using Nat.le_induction with
  | base => omega
  | succ m hm ih =>
    have hn : (0:ℤ) ≤ 32*t*4^m := by positivity
    have hb := block_capacity hn p ind
    have hs := count_split hn (show 32*(t:ℤ)*4^m ≤ 4*(32*t*4^m) by linarith) p
    rw [show 4*(32*(t:ℤ)*4^m) = 32*t*4^(m+1) by ring] at hb hs
    rw [pow_succ] at hb hs ⊢
    linarith
theorem density_levels (m t h : ℕ) (hh : h ≤ m) (ε : ℚ) {p : ℤ → Prop}
    (ind : independent p)
    (dense : (cc (m+4) + ε) * ((32*(t:ℤ)*4^m : ℤ) : ℚ) ≤
      ((count 0 (32*(t:ℤ)*4^m) p : ℤ) : ℚ)) :
    64*(t:ℚ)*4^h-t + 3*ε*(32*(t:ℚ)*4^m) ≤
      3*(count 0 (32*(t:ℤ)*4^h) p : ℚ) := by
  have hc := level_capacity t h m hh p ind
  have hc' : 3*(count 0 (32*(t:ℤ)*4^m) p : ℚ) ≤
      3*(count 0 (32*(t:ℤ)*4^h) p : ℚ) + 64*(t:ℚ)*4^m-64*(t:ℚ)*4^h := by
    exact_mod_cast hc
  have hb := cc_mass m t
  push_cast at dense hb
  nlinarith
theorem hole_budget (m t h : ℕ) (hh : h ≤ m) (ε : ℚ) {p : ℤ → Prop}
    (ind : independent p)
    (dense : (cc (m+4) + ε) * ((32*(t:ℤ)*4^m : ℤ) : ℚ) ≤
      ((count 0 (32*(t:ℤ)*4^m) p : ℤ) : ℚ)) :
    3*(count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (gHole p) : ℚ) ≤
      t - 3*ε*(32*(t:ℚ)*4^m) + (err (32*t*4^h) : ℚ) := by
  have den := density_levels m t h hh ε ind dense
  have cap := capacity (t := 16*(t:ℤ)*4^h) (by positivity) p ind
  rw [show 2*(16*(t:ℤ)*4^h) = 32*t*4^h by ring] at cap
  have gc := good_count (N := 32*t*4^h) (l := 0) (r := 32*(t:ℤ)*4^h)
    le_rfl (by positivity) (by push_cast; rfl)
  rw [abs_le] at gc
  have nb := count_nonneg 0 (16*(t:ℤ)*4^h) (fun x => Good x ∧ blank p x)
  have er : 2*((Nat.log 2 (32*t*4^h) : ℤ)+1) ≤ err (32*t*4^h) := by unfold err; omega
  have iz : 3*count 0 (32*(t:ℤ)*4^h) p +
      3*count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (gHole p) ≤
      64*(t:ℤ)*4^h + err (32*t*4^h) := by linarith
  have iq : 3*(count 0 (32*(t:ℤ)*4^h) p : ℚ) +
      3*(count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (gHole p) : ℚ) ≤
      64*(t:ℚ)*4^h + (err (32*t*4^h) : ℚ) := by exact_mod_cast iz
  linarith
theorem err_mono {a b : ℕ} (h : a ≤ b) : err a ≤ err b := by
  have := Nat.log_mono_right (b := 2) h
  unfold err
  omega
theorem scaled_err_small (A : ℕ) {c : ℚ} (hc : 0 < c) :
    ∀ᶠ t : ℕ in atTop, (err (A*t) : ℚ) ≤ c*t := by
  have hcR : (0:ℝ) < c := by exact_mod_cast hc
  have small := (Real.isLittleO_logb_id_atTop (b := (2:ℝ))).bound
    (show 0 < (c:ℝ)/(100*(A+1)) by positivity)
  have hl := tendsto_natCast_atTop_atTop.eventually small
  rw [eventually_atTop] at hl
  obtain ⟨n0, hn0⟩ := hl
  have large : ∀ᶠ t : ℕ in atTop, (100:ℝ)/c ≤ t :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop n0, large] with t ht hlarge
  have hm := hn0 ((A+1)*t) (by nlinarith)
  change ‖Real.logb 2 (((A+1)*t : ℕ) : ℝ)‖ ≤
    (c:ℝ)/(100*(A+1)) * ‖(((A+1)*t : ℕ) : ℝ)‖ at hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg ((A+1)*t) : (0:ℝ) ≤ (((A+1)*t : ℕ) : ℝ))] at hm
  have hh := (Real.natLog_le_logb ((A+1)*t) 2).trans ((le_abs_self _).trans hm)
  have hlog := Nat.log_mono_right (b := 2) (show A*t ≤ (A+1)*t by nlinarith)
  have hlogR : (Nat.log 2 (A*t) : ℝ) ≤ Nat.log 2 ((A+1)*t) := by exact_mod_cast hlog
  push_cast at hh
  have hh' : (Nat.log 2 (A*t) : ℝ) ≤ (c:ℝ)*t/100 := by
    calc _ ≤ (c:ℝ)/(100*(A+1)) * ((A+1)*t) := hlogR.trans hh
      _ = _ := by field_simp
  have hc' := (div_le_iff₀ hcR).mp hlarge
  have ans : (err (A*t) : ℝ) ≤ (c:ℝ)*t := by
    unfold err
    push_cast
    nlinarith
  exact_mod_cast ans
theorem eventual_budgets (m : ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ p : ℤ → Prop, independent p →
      (cc (m+4) + ε) * ((32*(t:ℤ)*4^m : ℤ) : ℚ) ≤
        ((count 0 (32*(t:ℤ)*4^m) p : ℤ) : ℚ) →
      (∀ h ≤ m, 3*(count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (gHole p) : ℚ) ≤
        t - ε*t) ∧
      96*count (16*(t:ℤ)) (32*(t:ℤ)) (gHole p) + 100*err (32*t) < 32*t := by
  filter_upwards [scaled_err_small (128*4^m) (c := ε/1000) (by positivity),
    eventually_gt_atTop 0] with t ht ht0
  intro p ind dense
  have herr : ∀ h ≤ m, (err (32*t*4^h) : ℚ) ≤ ε/1000*t := by
    intro h hh
    apply le_trans _ ht
    apply Int.cast_le.mpr
    apply err_mono
    calc 32*t*4^h ≤ 32*t*4^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hh)
      _ = 32*(t*4^m) := by ring
      _ ≤ 128*(t*4^m) := Nat.mul_le_mul_right _ (by decide)
      _ = (128*4^m)*t := by ring
  have hM : (32:ℚ)*t ≤ 32*t*4^m :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hEM := mul_le_mul_of_nonneg_left hM hε.le
  have hb : ∀ h ≤ m, 3*(count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (gHole p) : ℚ) ≤
      t - ε*t := by
    intro h hh
    have := hole_budget m t h hh ε ind dense
    have := herr h hh
    nlinarith
  refine ⟨hb, ?_⟩
  have h0 := hb 0 (Nat.zero_le m)
  have he0 := herr 0 (Nat.zero_le m)
  simp only [pow_zero, mul_one] at h0 he0
  have htQ : (0:ℚ) < t := by exact_mod_cast ht0
  have ans : 96*(count (16*(t:ℤ)) (32*(t:ℤ)) (gHole p) : ℚ) +
      100*(err (32*t) : ℚ) < 32*t := by nlinarith [mul_pos hε htQ]
  exact_mod_cast ans
end OMA.TheoremG
end

-- from module GMove
section
namespace OMA.TheoremG
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
theorem evenV_add_power {d : ℤ} (hd : d = 0 ∨ evenV d) :
    ∃ E : ℕ, ∀ e, E ≤ e → evenV ((4:ℤ)^e + d) := by
  rcases hd with rfl | ⟨i, v, hv, rfl⟩
  · exact ⟨0, fun e _ => ⟨e, 1, by norm_num, by simp⟩⟩
  · refine ⟨i + 1, ?_⟩
    intro e he
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    refine ⟨i, 4^(j+1) + v, ?_, ?_⟩
    · rw [pow_succ]
      omega
    · rw [show i + 1 + j = i + (j + 1) by omega, pow_add]
      ring
theorem all_good_move (D : Finset ℤ) (hd : ∀ d ∈ D, d = 0 ∨ evenV d) :
    ∃ y : ℤ, ∀ d ∈ D, evenV (y + d) := by
  have aux : ∃ E : ℕ, ∀ e, E ≤ e → ∀ d ∈ D, evenV ((4:ℤ)^e + d) := by
    induction D using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a D ha ih =>
      obtain ⟨E, hE⟩ := ih (fun d h => hd d (mem_insert_of_mem h))
      obtain ⟨F, hF⟩ := evenV_add_power (hd a (mem_insert_self _ _))
      refine ⟨max E F, ?_⟩
      intro e he d h
      rcases mem_insert.mp h with rfl | h
      · exact hF e (le_trans (le_max_right _ _) he)
      · exact hE e (le_trans (le_max_left _ _) he) d h
  obtain ⟨E, hE⟩ := aux
  exact ⟨4^E, hE E le_rfl⟩
theorem clique_move {p : ℤ → Prop} {Q : Finset ℤ} (cl : IsClique p Q)
    (good : ∀ x ∈ Q, Good x) :
    ∃ y : ℤ, ∀ d ∈ insert 0 Q, evenV (y + d) := by
  apply all_good_move
  intro d hd
  rcases mem_insert.mp hd with rfl | hd
  · exact Or.inl rfl
  · exact Or.inr ((good_iff_evenV (cl.1 d hd).1).mp (good d hd))
theorem good_holes (p : ℤ → Prop) :
    gHole (fun x => p x ∧ Good x) = gHole p := by
  funext x
  apply propext
  simp only [gHole]
  tauto
theorem clique_insert {p : ℤ → Prop} {Q : Finset ℤ} (cl : IsClique p Q)
    {y : ℤ} (hy : 0 < y) (hall : ∀ d ∈ insert 0 Q, p (y + d)) :
    IsClique p (insert y Q) := by
  have py : p y := by simpa using hall 0 (mem_insert_self _ _)
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨hy, py⟩
    · exact cl.1 a ha
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · exact hall b (mem_insert_of_mem hb')
    · rw [add_comm]; exact hall a (mem_insert_of_mem ha')
    · exact cl.2 a ha' b hb' hab
theorem count_blocked_window {l r L R : ℤ} {p : ℤ → Prop} {D : Finset ℤ}
    (hD : ∀ d ∈ D, L ≤ l + d ∧ r + d ≤ R)
    (bl : ∀ y, l < y → y ≤ r → ¬ ∀ d ∈ D, p (y + d)) :
    count l r (fun y => ∀ d ∈ D, Good (y + d)) ≤ D.card * count L R (gHole p) := by
  calc count l r (fun y => ∀ d ∈ D, Good (y + d))
      ≤ ∑ d ∈ D, count l r (fun y => gHole p (y + d)) := by
        simp only [count, mass]
        rw [Finset.sum_comm]
        apply sum_le_sum
        intro y hy
        rw [mem_Ioc] at hy
        by_cases hY : ∀ d ∈ D, Good (y + d)
        · obtain ⟨d, hd, hnp⟩ : ∃ d ∈ D, ¬ p (y + d) := by
            by_contra hc
            push Not at hc
            exact bl y hy.1 hy.2 hc
          rw [bit1 hY]
          calc (1 : ℤ) = bit (gHole p (y + d)) := (bit1 ⟨hY d hd, hnp⟩).symm
            _ ≤ ∑ d ∈ D, bit (gHole p (y + d)) :=
              single_le_sum (f := fun d => bit (gHole p (y + d))) (fun d _ => nonneg_bit _) hd
        · rw [bit0 hY]
          exact sum_nonneg (fun d _ => nonneg_bit _)
    _ ≤ ∑ _d ∈ D, count L R (gHole p) := by
        apply sum_le_sum
        intro d hd
        rw [count_shift]
        exact count_subinterval (hD d hd).1 (hD d hd).2 _
    _ = D.card * count L R (gHole p) := by rw [sum_const, nsmul_eq_mul]
end OMA.TheoremG
end

-- from module GSrcDefs
section
namespace OMA.GSrcLean
open OMA.Four OMA.Residue
def Nh (t h : ℕ) : ℚ := 32 * (t : ℚ) * 4 ^ h
def Lc (t h : ℕ) (g q : ℤ) : ℚ :=
  min (3 * Nh t h / 8) (Nh t h / 4 + (g : ℚ) - (q : ℚ)) - max (Nh t h / 4) (Nh t h / 8 + (g : ℚ))
def GSrc (t : ℕ) (p : ℤ → Prop) (h : ℕ) : Prop :=
  ∃ C : Finset ℤ, ∃ g q : ℤ,
    C.card = h + 2 ∧ IsClique p C ∧ (∀ c ∈ C, (4 : ℤ) ∣ c) ∧
    g ∈ C ∧ q ∈ C ∧ q < g ∧ (∀ c ∈ C, c ≤ g) ∧ (∀ c ∈ C, c ≠ g → c ≤ q) ∧
    Nh t h / 32 + (4 / 3 : ℚ) * ((h : ℚ) + 2) * ((h : ℚ) + 3) * (t : ℚ) ≤ Lc t h g q
end OMA.GSrcLean
end

-- from module AllKDefs
section
namespace OMA.AllK
open Finset Filter OMA.Four OMA.Residue OMA.GSrcLean
def Complete4 (K : Finset ℤ) : Prop :=
  (∃ a ∈ K, a % 4 = 1) ∧ (∃ b ∈ K, b % 4 = 2) ∧ (∃ c ∈ K, c % 4 = 3)
def SH (p : ℤ → Prop) (m t : ℕ) : Prop :=
  ∃ Q : Finset ℤ, ∃ z : ℤ, Q.card = m + 3 ∧ IsClique p (insert z Q) ∧
    (∀ q ∈ Q, q ≤ 8*(t:ℤ)*4^m) ∧ 16*(t:ℤ)*4^m < z ∧ z ≤ 24*(t:ℤ)*4^m
def RSCStrong (m : ℕ) : Prop :=
  ∀ η : ℚ, 0 < η → ∀ᶠ t : ℕ in atTop, ∀ p : ℤ → Prop, independent p →
    (∀ x, p x → 0 < x ∧ x ≤ 32*(t:ℤ)*4^m) →
    (cc (m+4) + η) * ((32*(t:ℤ)*4^m : ℤ) : ℚ) ≤ ((count 0 (32*(t:ℤ)*4^m) p : ℤ) : ℚ) →
    SH p m t
def S4Bound : Prop :=
  ∀ N : ℕ, ∀ p : ℤ → Prop, independent p → (∀ x, p x → 0 < x ∧ x ≤ (N:ℤ)) →
    (∀ K : Finset ℤ, K.card = 4 → IsClique p K → Complete4 K) →
    32 * count 0 (N:ℤ) p ≤ 21 * (N:ℤ) + 32 * (84 + err (128 * ((N + 127) / 128)))
def ShapedTypeI (m : ℕ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∀ᶠ t : ℕ in atTop, ∀ p : ℤ → Prop, independent p →
    (∀ x, p x → 0 < x ∧ x ≤ 32*(t:ℤ)*4^m) → ¬ SH p m t →
    (cc (m+4) + ε) * ((32*(t:ℤ)*4^m : ℤ) : ℚ) ≤ ((count 0 (32*(t:ℤ)*4^m) p : ℤ) : ℚ) →
    ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ≤ 8*(t:ℤ) → b ≤ 8*(t:ℤ) → c ≤ 8*(t:ℤ) →
      tri p a b c → Good a → Good b → Good c → clean a b c
def ShapedResII (m : ℕ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∀ᶠ t : ℕ in atTop, ∀ p : ℤ → Prop, independent p →
    (∀ x, p x → 0 < x ∧ x ≤ 32*(t:ℤ)*4^m) → ¬ SH p m t →
    (cc (m+4) + ε) * ((32*(t:ℤ)*4^m : ℤ) : ℚ) ≤ ((count 0 (32*(t:ℤ)*4^m) p : ℤ) : ℚ) →
    (∀ h : ℕ, 3 ≤ h → h ≤ m → GSrc t p h) →
    ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ≤ 8*(t:ℤ) → b ≤ 8*(t:ℤ) → c ≤ 8*(t:ℤ) →
      tri p a b c → ¬ (Good a ∧ Good b ∧ Good c) → clean a b c
end OMA.AllK
end

-- from module GSteps
section
namespace OMA.TheoremG
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
def GoodFree (p : ℤ → Prop) (k : ℕ) (B : ℤ) : Prop :=
  ∀ Q : Finset ℤ, Q.card = k → IsClique p Q → (∀ x ∈ Q, Good x) →
    ¬ ∀ x ∈ Q, x ≤ B
theorem good_clique_blocked {p : ℤ → Prop} {Q : Finset ℤ} {k : ℕ} {B l r : ℤ}
    (free : GoodFree p (k+1) B) (cl : IsClique p Q) (card : Q.card = k)
    (good : ∀ x ∈ Q, Good x) (low : ∀ x ∈ Q, x ≤ l) (hl : 0 ≤ l) (hr : r ≤ B) :
    ∀ y, l < y → y ≤ r → ¬ ∀ d ∈ insert 0 Q, p (y+d) ∧ Good (y+d) := by
  intro y hy hyr hall
  have yQ : y ∉ Q := fun h => (not_lt_of_ge (low y h)) hy
  have gy : Good y := by simpa using (hall 0 (mem_insert_self _ _)).2
  apply free (insert y Q) (by rw [card_insert_of_notMem yQ, card])
    (clique_insert cl (by omega) (fun d hd => (hall d hd).1))
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact gy
    · exact good x hx
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hyr.trans hr
    · exact (low x hx).trans (by omega)
theorem step_positive {p : ℤ → Prop} {t : ℕ} {h : ℕ} (hh : 1 ≤ h)
    (big : 4^6 ≤ t)
    (tight : 3*count (16*(t:ℤ)*4^(h+1)) (32*(t:ℤ)*4^(h+1)) (gHole p) ≤ t)
    (free : GoodFree p (h+1+4) (32*(t:ℤ)*4^(h+1))) :
    GoodFree p (h+4) (32*(t:ℤ)*4^h) := by
  intro Q card cl good low
  have cd : (insert 0 Q).card = h+5 := by rw [card_insert_zero cl, card]
  have ht : (0:ℤ) ≤ t := by positivity
  have hp : (0:ℤ) < 4^h := by positivity
  have bigZ : (4:ℤ)^6 ≤ t := by exact_mod_cast big
  have bl := good_clique_blocked (k := h+4) (l := 64*((t:ℤ)*4^h))
    (r := 96*((t:ℤ)*4^h)) (by convert free using 1) cl card good
    (fun x hx => le_trans (low x hx) (by nlinarith)) (by positivity)
    (by rw [pow_succ]; nlinarith)
  apply residue_core (t := (t:ℤ)*4^h) (p := fun x => p x ∧ Good x)
    (D := insert 0 Q) (by omega) ?_ ?_ bl ?_ (clique_move cl good)
  · intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨(cl.1 d hd).1.le, by nlinarith [low d hd]⟩
  · rw [cd, show h+5+1 = h+6 by omega, pow_add]
    exact mul_le_mul_of_nonneg_left bigZ hp.le |>.trans_eq (mul_comm _ _)
  · rw [good_holes, cd, show h+5-1 = h+4 by omega, pow_add]
    have he1 : 16*(t:ℤ)*4^(h+1) = 64*((t:ℤ)*4^h) := by ring
    have he2 : 32*(t:ℤ)*4^(h+1) = 128*((t:ℤ)*4^h) := by ring
    rw [he1, he2] at tight
    have := mul_le_mul_of_nonneg_left tight (show (0:ℤ) ≤ 256*4^h by positivity)
    norm_num
    nlinarith
theorem bottom_count_contradiction {t : ℕ} {ε : ℚ} (_hε : 0 < ε) {J : ℕ}
    (hJ : 160 ≤ ε * 2^J) (htJ : 2^J ≤ t) (htε : (2:ℚ)^J ≤ ε*t)
    {D : Finset ℤ} (card : D.card = 5)
    (move : ∃ y : ℤ, ∀ d ∈ D, evenV (y+d))
    {p : ℤ → Prop} (hD : ∀ d ∈ D, 0 ≤ d ∧ d ≤ 24*(t:ℤ))
    (bl : ∀ y, 64*(t:ℤ) < y → y ≤ 104*t → ¬ ∀ d ∈ D, p (y+d))
    (tight : 3*(count (64*(t:ℤ)) (128*(t:ℤ)) (gHole p) : ℚ) ≤ t-ε*t) : False := by
  have ld := lemmaD D (card_pos.mp (by omega)) move J
  rw [card] at ld
  have ldQ : (4:ℚ)*2^J ≤ 96*(NE D J : ℚ)+320 := by norm_num at ld; exact_mod_cast ld
  have ct := count_certified D J (l := 64*(t:ℤ)) (r := 104*(t:ℤ))
  have ctQ : (NE D J : ℚ) * (40*(t:ℚ)-2*2^J) ≤
      2^J*(count (64*(t:ℤ)) (104*(t:ℤ)) (fun y => ∀ d ∈ D, evenV (y+d)) : ℚ) := by
    have : (104*(t:ℤ)-64*t)-2*2^J = 40*t-2*2^J := by ring
    rw [this] at ct
    exact_mod_cast ct
  have mono : count (64*(t:ℤ)) (104*(t:ℤ)) (fun y => ∀ d ∈ D, evenV (y+d)) ≤
      count (64*(t:ℤ)) (104*(t:ℤ)) (fun y => ∀ d ∈ D, Good (y+d)) := by
    apply count_mono
    intro y hy _ hall d hd
    exact (good_iff_evenV (by have := (hD d hd).1; omega)).mpr (hall d hd)
  have bc := count_blocked_window (l := 64*(t:ℤ)) (r := 104*(t:ℤ))
    (L := 64*(t:ℤ)) (R := 128*(t:ℤ))
    (fun d hd => by constructor <;> linarith [hD d hd]) bl
  rw [card] at bc
  have ub : (count (64*(t:ℤ)) (104*(t:ℤ)) (fun y => ∀ d ∈ D, evenV (y+d)) : ℚ) ≤
      5*(count (64*(t:ℤ)) (128*(t:ℤ)) (gHole p) : ℚ) := by
    exact_mod_cast mono.trans bc
  have htQ : (2:ℚ)^J ≤ t := by exact_mod_cast htJ
  have Spos : (0:ℚ) < 2^J := by positivity
  have pos : (0:ℚ) ≤ 40*t-2*2^J := by linarith
  have a := mul_le_mul_of_nonneg_right ldQ pos
  have b := mul_le_mul_of_nonneg_left ub (show (0:ℚ) ≤ 96*2^J by positivity)
  have c := mul_le_mul_of_nonneg_left tight (show (0:ℚ) ≤ 160*2^J by positivity)
  have d := mul_le_mul_of_nonneg_right hJ (show (0:ℚ) ≤ 80*t by positivity)
  have e := mul_le_mul_of_nonneg_left htε (show (0:ℚ) ≤ 80*2^J by positivity)
  nlinarith [sq_pos_of_pos Spos]
theorem step_zero {p : ℤ → Prop} {t : ℕ} {ε : ℚ} (hε : 0 < ε) {J : ℕ}
    (hJ : 160 ≤ ε*2^J) (htJ : 2^J ≤ t) (htε : (2:ℚ)^J ≤ ε*t)
    (tight : 3*(count (64*(t:ℤ)) (128*(t:ℤ)) (gHole p) : ℚ) ≤ t-ε*t)
    (free : GoodFree p 5 (128*(t:ℤ))) : GoodFree p 4 (24*(t:ℤ)) := by
  intro Q card cl good low
  have bl := good_clique_blocked (k := 4) (l := 64*(t:ℤ)) (r := 104*(t:ℤ))
    free cl card good (fun x hx => by linarith [low x hx]) (by positivity) (by omega)
  apply bottom_count_contradiction hε hJ htJ htε
    (D := insert 0 Q) (p := fun x => p x ∧ Good x)
    (by rw [card_insert_zero cl, card]) (clique_move cl good) ?_ bl ?_
  · intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨(cl.1 d hd).1.le, low d hd⟩
  · rw [good_holes]
    exact tight
end OMA.TheoremG
end

-- from module Main
section
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
theorem lower_identity {t : ℤ} (ht : 0 ≤ t) (p : ℤ → Prop) (ind : independent p) :
    count 0 (32*t) p + count (16*t) (32*t) (oddHole p) + count 0 (16*t) (fun x => oddZ x ∧ blank p x) =
      16*t + count 0 (8*t) (fun x => p (4*x)) := by
  have hg := count_part 0 (32*t) p oddZ
  have ho := count_split (by omega : 0 ≤ 16*t) (by omega : 16*t ≤ 32*t) (fun x => p x ∧ oddZ x)
  have hhi := odds_minus (l := 16*t) (r := 32*t) p
  have h1 := mod_count (t := 1) (l := 16*t) (r := 32*t) (by omega) (show (0:ℤ)<2 by decide)
  have h2 := mod_count (t := 1) (l := 0) (r := 16*t) (by omega) (show (0:ℤ)<2 by decide)
  change count (16*t) (32*t) oddZ = _ at h1
  change count 0 (16*t) oddZ = _ at h2
  have hev : count 0 (32*t) (fun x => p x ∧ ¬oddZ x) = count 0 (16*t) (fun x => p (2*x)) := by
    calc
      _ = count 0 (32*t) (fun x => x%2=0 ∧ p x) := count_eq (fun x _ _ => by
          dsimp only [oddZ]; constructor <;> rintro ⟨h1,h2⟩ <;>
            exact ⟨by first | assumption | omega,by first | assumption | omega⟩)
      _ = _ := by rw [count_dilate _ _ 2 (by decide)]; congr 1 <;> omega
  have hsplit := count_part 0 (16*t) (fun x => p (2*x)) oddZ
  have h4 : count 0 (16*t) (fun x => p (2*x) ∧ ¬oddZ x) = count 0 (8*t) (fun x => p (4*x)) := by
    calc
      _ = count 0 (16*t) (fun x => x%2=0 ∧ p (2*x)) := count_eq (fun x _ _ => by
          dsimp only [oddZ]; constructor <;> rintro ⟨h1,h2⟩ <;>
            exact ⟨by first | assumption | omega,by first | assumption | omega⟩)
      _ = _ := by
        rw [count_dilate _ _ 2 (by decide),show (0:ℤ)/2=0 by decide,show 16*t/2=8*t by omega]
        apply count_eq; intro x _ _; rw [show 2*(2*x)=4*x by ring]
  have hp : count 0 (16*t) (fun x => p x ∧ oddZ x) + count 0 (16*t) (fun x => p (2*x) ∧ oddZ x) +
      count 0 (16*t) (fun x => oddZ x ∧ blank p x) = count 0 (16*t) oddZ := by
    unfold count; rw [← mass_add,← mass_add]; apply mass_eq; intro x hx _
    have hi := ind x hx
    rcases em (p x) with a|a <;> rcases em (p (2*x)) with b|b <;> rcases em (oddZ x) with c|c
    all_goals first
      | exact absurd b (hi a)
      | simp [bit, blank, a, b, c]
  have ho2 := count_split (by omega : 0 ≤ 16*t) (by omega : 16*t ≤ 32*t) (fun x => p x ∧ oddZ x)
  omega
open Filter
end
end OMA.Four
end

-- from module ASCount
section
namespace OMA.AllK.ASProof
open Finset Filter OMA.Four OMA.Residue OMA.GSrcLean
theorem quarter_count (L : ℤ) (hL : 0 ≤ L) (p : ℤ → Prop) (ind : independent p) :
    count 0 (4*L) p ≤ count 0 L (fun f => p (4*f)) + 2*L := by
  classical
  let s := (Ioc 0 (4*L)).filter (fun x => p x ∧ x % 4 ≠ 0)
  let o := (Ioc 0 (4*L)).filter (fun x => x % 2 = 1)
  let f : ℤ → ℤ := fun x => if x % 2 = 1 then x else x / 2
  have maps : ∀ x ∈ s, f x ∈ o := by
    intro x hx
    obtain ⟨hx, hp, hm⟩ := mem_filter.mp hx
    obtain ⟨hx0, hxL⟩ := mem_Ioc.mp hx
    apply mem_filter.mpr
    dsimp [f]
    split_ifs with ho
    · exact ⟨mem_Ioc.mpr ⟨hx0, hxL⟩, ho⟩
    · exact ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  have inj : Set.InjOn f s := by
    intro x hx y hy he
    obtain ⟨hx, hpx, hmx⟩ := mem_filter.mp hx
    obtain ⟨hy, hpy, hmy⟩ := mem_filter.mp hy
    obtain ⟨hx0, hxL⟩ := mem_Ioc.mp hx
    obtain ⟨hy0, hyL⟩ := mem_Ioc.mp hy
    dsimp [f] at he
    split_ifs at he with hox hoy hoy
    · exact he
    · exfalso
      exact ind x hx0 hpx (by convert hpy using 1 <;> omega)
    · exfalso
      exact ind y hy0 hpy (by convert hpx using 1 <;> omega)
    · omega
  have hcard := card_le_card_of_injOn f maps inj
  have ho := mod2_count (show (0:ℤ) ≤ 4*L by omega) 1
  norm_num at ho
  rw [abs_le] at ho
  have hn : count 0 (4*L) (fun x => p x ∧ x % 4 ≠ 0) ≤ 2*L := by
    rw [count_card]
    change (s.card : ℤ) ≤ 2*L
    have ho' : (o.card : ℤ) = count 0 (4*L) (fun x => x % 2 = 1) := by
      rw [count_card]
    have hc : (s.card : ℤ) ≤ o.card := by exact_mod_cast hcard
    omega
  have split := count_part 0 (4*L) p (fun x => x % 4 = 0)
  have div := count_dilate 0 (4*L) 4 (by norm_num) p
  have he : count 0 (4*L) (fun x => p x ∧ x % 4 = 0) =
      count 0 (4*L) (fun x => x % 4 = 0 ∧ p x) :=
    count_eq (fun _ _ _ => and_comm)
  simp only [Int.zero_ediv, Int.mul_ediv_cancel_left _ (by norm_num : (4:ℤ) ≠ 0)] at div
  rw [he, div] at split
  rw [split]
  exact add_le_add le_rfl hn
theorem quarter_density (m t j : ℕ) (hj : j + 1 ≤ m) (η : ℚ) (hη : 0 ≤ η)
    (p : ℤ → Prop) (ind : independent p)
    (dense : (cc (m+4) + η) * ((32*(t:ℤ)*4^m : ℤ) : ℚ) ≤
      (count 0 (32*(t:ℤ)*4^m) p : ℚ)) :
    (cc (j+4) + η) * ((32*(t:ℤ)*4^j : ℤ) : ℚ) ≤
      (count 0 (32*(t:ℤ)*4^j) (fun f => p (4*f) ∧ 0 < f ∧ f ≤ 32*(t:ℤ)*4^j) : ℚ) := by
  have d := OMA.TheoremG.density_levels m t (j+1) hj η ind dense
  have f := quarter_count (32*(t:ℤ)*4^j) (by positivity) p ind
  have c := OMA.TheoremG.cc_mass j t
  have eqmask : count 0 (32*(t:ℤ)*4^j)
      (fun f => p (4*f) ∧ 0 < f ∧ f ≤ 32*(t:ℤ)*4^j) =
      count 0 (32*(t:ℤ)*4^j) (fun f => p (4*f)) :=
    count_eq (fun _ hl hr => ⟨And.left, fun hp => ⟨hp, hl, hr⟩⟩)
  rw [eqmask]
  rw [show 4*(32*(t:ℤ)*4^j) = 32*t*4^(j+1) by ring] at f
  have fq : (count 0 (32*(t:ℤ)*4^(j+1)) p : ℚ) ≤
      (count 0 (32*(t:ℤ)*4^j) (fun f => p (4*f)) : ℚ) + 2*(32*(t:ℚ)*4^j) := by
    exact_mod_cast f
  have powers : (4:ℚ)^j ≤ 4^m := pow_le_pow_right₀ (by norm_num) (by omega : j ≤ m)
  have scale : 32*(t:ℚ)*4^j ≤ 32*t*4^m := mul_le_mul_of_nonneg_left powers (by positivity)
  have excess := mul_le_mul_of_nonneg_left scale hη
  push_cast at c ⊢
  simp only [pow_succ] at d fq
  nlinarith
end OMA.AllK.ASProof
end

-- from module ASNat
section
namespace OMA.AllK.ASProof
open Finset Filter Asymptotics OMA.Four OMA.Residue
def NatClique (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A
theorem clique_nat {A : Finset ℕ} {K : Finset ℤ} {p : ℤ → Prop}
    (hp : ∀ x, p x → x.toNat ∈ A) (cl : IsClique p K) : NatClique A K.card := by
  classical
  refine ⟨K.image Int.toNat, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact hp y (cl.1 y hy).2
  · rw [card_image_of_injOn]
    intro x hx y hy he
    have hx0 := (cl.1 x hx).1
    have hy0 := (cl.1 y hy).1
    omega
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    have hx0 := (cl.1 x hx).1
    have hy0 := (cl.1 y hy).1
    have hxy : x ≠ y := fun he => hab (by rw [he])
    have h := hp _ (cl.2 x hx y hy hxy)
    rwa [show (x+y).toNat = x.toNat+y.toNat by omega] at h
theorem shape_nat {A : Finset ℕ} {p : ℤ → Prop} {m t : ℕ}
    (hp : ∀ x, p x → x.toNat ∈ A) (shape : SH p m t) : NatClique A (m+4) := by
  classical
  obtain ⟨Q, z, card, cl, small, lo, hi⟩ := shape
  have zn : z ∉ Q := by
    intro hz
    have := small z hz
    have hn : (0:ℤ) ≤ (t:ℤ)*4^m := by positivity
    nlinarith
  have hc : (insert z Q).card = m+4 := by rw [card_insert_of_notMem zn, card]
  rw [← hc]
  exact clique_nat hp cl
theorem nat_clique_mono {A B : Finset ℕ} {k : ℕ} (hAB : A ⊆ B)
    (cl : NatClique A k) : NatClique B k := by
  obtain ⟨S, hs, hc, sums⟩ := cl
  exact ⟨S, hs.trans hAB, hc, fun x hx y hy hxy => hAB (sums x hx y hy hxy)⟩
theorem nat_clique_down {A : Finset ℕ} {k l : ℕ} (hkl : k ≤ l)
    (cl : NatClique A l) : NatClique A k := by
  obtain ⟨S, hs, hc, sums⟩ := cl
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (hc ▸ hkl)
  exact ⟨T, hTS.trans hs, hT, fun x hx y hy hxy => sums x (hTS hx) y (hTS hy) hxy⟩
theorem cc_nonneg (k : ℕ) : 0 ≤ cc k := by
  unfold cc
  positivity
theorem cc_official (k : ℕ) (hk : 2 ≤ k) :
    (cc k : ℝ) = (1/2:ℝ)*(1+∑ r ∈ Icc 1 (k-2), (1/4:ℝ)^r) := by
  have he : Icc 1 (k-2) = Ico 1 (k-1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [he, sum_Ico_eq_sub (fun r : ℕ => (1/4:ℝ)^r) (by omega)]
  simp only [sum_range_one, pow_zero]
  unfold cc
  push_cast
  have poweq : ∀ r : ℕ, ((4:ℝ)^r)⁻¹ = (1/4:ℝ)^r := by
    intro r
    rw [← inv_pow]
    norm_num
  simp_rw [poweq]
  ring
theorem dense_doubles (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N,
      δ*(N:ℝ) ≤ ((A.filter (fun a => 2*a ≤ N ∧ 2*a ∈ A)).card : ℝ) →
      NatClique A (k+1) := by
  classical
  filter_upwards [eventually_ge_atTop (OMA.Star.Nbig δ (k+1))] with N hN A hA hD
  exact OMA.Star.case2_clique hA hδ
    (fun j hj => (OMA.Star.le_Nbig δ (k+1) j hj).trans hN) hD
theorem forcing_of_double_free (k : ℕ)
    (df : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Icc 1 N → (∀ x ∈ A, 2*x ∉ A) →
      ((cc k:ℝ)+ε)*N ≤ A.card → NatClique A k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N,
      ((cc k:ℝ)+ε)*N ≤ A.card → NatClique A k := by
  classical
  have he2 : (0:ℝ) < ε/2 := by positivity
  filter_upwards [dense_doubles k (ε/2) he2, df (ε/2) he2] with N hD hB
  intro A hA dense
  let D := A.filter (fun a => 2*a ≤ N ∧ 2*a ∈ A)
  by_cases dlarge : (ε/2)*(N:ℝ) ≤ (D.card:ℝ)
  · exact nat_clique_down (by omega) (hD A hA dlarge)
  · push Not at dlarge
    let B := A \ D
    have BA : B ⊆ A := sdiff_subset
    have BI : B ⊆ Icc 1 N := BA.trans hA
    have hdf : ∀ x ∈ B, 2*x ∉ B := by
      intro x hx hx2
      have ha := (mem_sdiff.mp hx).1
      have hd := (mem_sdiff.mp hx).2
      exact hd (mem_filter.mpr ⟨ha, (mem_Icc.mp (hA (BA hx2))).2, BA hx2⟩)
    have sum : B.card+D.card = A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have sumR : (B.card:ℝ)+(D.card:ℝ) = (A.card:ℝ) := by exact_mod_cast sum
    exact nat_clique_mono BA (hB B BI hdf (by nlinarith))
end OMA.AllK.ASProof
end

-- from module GAssembly
section
namespace OMA.TheoremG
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
theorem triangle_is_clique {p : ℤ → Prop} {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (tr : tri p a b c) :
    IsClique p {a,b,c} := by
  obtain ⟨pa, pb, pc, hab, hac, hbc, pab, pac, pbc⟩ := tr
  constructor
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [⟨ha, pa⟩, ⟨hb, pb⟩, ⟨hc, pc⟩]
  · intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp_all [add_comm]
theorem bottom_res_typeI {p : ℤ → Prop} {t : ℕ}
    (free : GoodFree p 4 (24*(t:ℤ)))
    (tight : 96*count (16*(t:ℤ)) (32*(t:ℤ)) (gHole p) + 100*err (32*t) < 32*t)
    {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ 8*(t:ℤ)) (hb' : b ≤ 8*(t:ℤ)) (hc' : c ≤ 8*(t:ℤ))
    (tr : tri p a b c) (ga : Good a) (gb : Good b) (gc : Good c) : clean a b c := by
  have card : ({a,b,c} : Finset ℤ).card = 3 := by
    obtain ⟨_, _, _, hab, hac, hbc, _⟩ := tr
    simp [hab, hac, hbc]
  have bl := good_clique_blocked (k := 3) (l := 16*(t:ℤ)) (r := 24*(t:ℤ))
    free (triangle_is_clique ha hb hc tr) card
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega) (by positivity) le_rfl
  apply OMA.Four.residue_rule (n := 32*t) (t := (t:ℤ)) (p := fun x => p x ∧ Good x)
    (by positivity) (by push_cast; rfl) ⟨ha.le, ha'⟩ ⟨hb.le, hb'⟩ ⟨hc.le, hc'⟩ ?_ ?_
  · intro y hy hyr hall
    apply bl y hy hyr
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    exacts [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
  · rw [good_holes]
    exact tight
end OMA.TheoremG
end

-- from module K6Basic
section
namespace OMA.Six
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem evenV_four : evenV 4 := ⟨1, 1, by norm_num, by norm_num⟩
theorem good3 (a b : ℤ) : ∃ y, evenV y ∧ evenV (y+a) ∧ evenV (y+b) := by
  rcases Int.emod_two_eq_zero_or_one a with ha|ha <;> rcases Int.emod_two_eq_zero_or_one b with hb|hb
  · exact ⟨1, evenV_odd (by norm_num), evenV_odd (by omega), evenV_odd (by omega)⟩
  · exact ⟨4-b, evenV_odd (by omega), evenV_odd (by omega), by rw [show 4-b+b = 4 by ring]; exact evenV_four⟩
  · exact ⟨4-a, evenV_odd (by omega), by rw [show 4-a+a = 4 by ring]; exact evenV_four, evenV_odd (by omega)⟩
  · exact ⟨4, evenV_four, evenV_odd (by omega), evenV_odd (by omega)⟩
theorem dens3 (a b : ℤ) (J : ℕ) {l r δ : ℤ} (hlr : l ≤ r) (h1 : 12*(r-l) ≤ δ*2^J)
    (h2 : 2*2^J ≤ δ) :
    (r - l) - 2*δ ≤ 6 * count l r (fun y => evenV y ∧ evenV (y+a) ∧ evenV (y+b)) := by
  set D : Finset ℤ := {0, a, b} with hD
  have hDne : D.Nonempty := ⟨0, by simp [hD]⟩
  have hex : ∃ y, ∀ d ∈ D, evenV (y + d) := by
    obtain ⟨y, h0, ha, hb⟩ := good3 a b
    refine ⟨y, fun d hd => ?_⟩
    simp only [hD, mem_insert, mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · simpa using h0
    · exact ha
    · exact hb
  have hcard : D.card ≤ 3 := by
    rw [hD]; exact le_trans (card_insert_le _ _) (by
      have := card_insert_le a ({b} : Finset ℤ); rw [card_singleton] at this; omega)
  have hL := lemmaD D hDne hex J
  have hp : 2 ^ D.card ≤ 8 := by
    calc 2 ^ D.card ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hcard
      _ = 8 := by norm_num
  have hL' : 4 * 2^J ≤ 24 * NE D J + 48 := by
    have e1 : 3 * 2^D.card * NE D J ≤ 24 * NE D J := by
      have := Nat.mul_le_mul_right (NE D J) (Nat.mul_le_mul_left 3 hp); simpa [mul_assoc] using this
    have e2 : 2 * D.card * 2^D.card ≤ 48 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcard) hp; omega
    omega
  have hC := count_certified D J (l := l) (r := r)
  have heq : count l r (fun y => ∀ d ∈ D, evenV (y + d)) =
      count l r (fun y => evenV y ∧ evenV (y+a) ∧ evenV (y+b)) := by
    apply count_eq; intro y _ _
    simp only [hD, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, add_zero]
  rw [heq] at hC
  set Q : ℤ := 2^J with hQ
  set N : ℤ := (NE D J : ℤ) with hN
  set C := count l r (fun y => evenV y ∧ evenV (y+a) ∧ evenV (y+b)) with hCdef
  have hQpos : 0 < Q := by positivity
  have hN0 : 0 ≤ N := by positivity
  have hC0 : 0 ≤ C := count_nonneg _ _ _
  have hL'' : 4 * Q ≤ 24 * N + 48 := by rw [hQ, hN]; exact_mod_cast hL'
  by_cases hsmall : r - l < 2*Q
  · nlinarith
  push_neg at hsmall
  
  have k1 : 6*N*((r-l) - 2*Q) ≤ 6*Q*C := by nlinarith
  have k2 : (Q-12)*((r-l) - 2*Q) ≤ 6*N*((r-l) - 2*Q) := by
    have : Q - 12 ≤ 6*N := by linarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have k3 : Q*((r-l) - 2*δ) ≤ (Q-12)*((r-l) - 2*Q) := by nlinarith
  have k4 : Q*((r-l) - 2*δ) ≤ Q*(6*C) := by nlinarith
  exact le_of_mul_le_mul_left k4 hQpos
end
end OMA.Six
end

-- from module S4Basic
section
namespace OMA.AllK.S4Proof
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
def CompleteCliques (p : ℤ → Prop) : Prop :=
  ∀ K : Finset ℤ, K.card = 4 → IsClique p K → Complete4 K
def LowRule (p : ℤ → Prop) (t : ℤ) : Prop :=
  ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ≤ 8*t → b ≤ 8*t → c ≤ 8*t →
    tri p a b c → a%4 = 2 ∨ b%4 = 2 ∨ c%4 = 2
theorem four_clique {p : ℤ → Prop} {a b c y : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hy : 0 < y)
    (tr : tri p a b c) (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c)
    (py : p y) (pya : p (y+a)) (pyb : p (y+b)) (pyc : p (y+c)) :
    ({a,b,c,y} : Finset ℤ).card = 4 ∧ IsClique p {a,b,c,y} := by
  obtain ⟨pa,pb,pc,ab,ac,bc,pab,pac,pbc⟩ := tr
  constructor
  · simp [ab,ac,bc,ya.symm,yb.symm,yc.symm]
  · constructor
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> exact ⟨by assumption, by assumption⟩
    · intro x hx z hz hne
      simp only [mem_insert, mem_singleton] at hx hz
      rcases hx with rfl|rfl|rfl|rfl <;>
        rcases hz with rfl|rfl|rfl|rfl <;>
        first | exact (hne rfl).elim | assumption | simpa [add_comm] using pya |
          simpa [add_comm] using pyb | simpa [add_comm] using pyc |
          simpa [add_comm] using pab | simpa [add_comm] using pac | simpa [add_comm] using pbc
theorem block_missing {p : ℤ → Prop} (hK : CompleteCliques p) {a b c y r : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hy : 0 < y)
    (tr : tri p a b c) (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c)
    (hr : r = 1 ∨ r = 2 ∨ r = 3)
    (ar : a%4 ≠ r) (br : b%4 ≠ r) (cr : c%4 ≠ r) (yr : y%4 ≠ r) :
    ¬(p y ∧ p (y+a) ∧ p (y+b) ∧ p (y+c)) := by
  rintro ⟨py,pya,pyb,pyc⟩
  obtain ⟨hcard,hcl⟩ := four_clique ha hb hc hy tr ya yb yc py pya pyb pyc
  have complete := hK _ hcard hcl
  have hit : ∃ v ∈ ({a,b,c,y} : Finset ℤ), v%4 = r := by
    rcases hr with rfl|rfl|rfl
    · exact complete.1
    · exact complete.2.1
    · exact complete.2.2
  obtain ⟨v,hv,vr⟩ := hit
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl <;> contradiction
theorem count_false (l r : ℤ) : count l r (fun _ => False) = 0 := by
  unfold count
  simp only [bit, if_false]
  exact mass_zero _ _
theorem count_zero {l r : ℤ} {p : ℤ → Prop}
    (h : ∀ x, l < x → x ≤ r → ¬p x) : count l r p = 0 := by
  have h1 : count l r p ≤ count l r (fun _ => False) := count_mono h
  have h2 := count_nonneg l r p
  rw [count_false] at h1
  omega
theorem scaled_independent {p : ℤ → Prop} (ind : independent p) {d : ℤ}
    (hd : 0 < d) : independent (fun j => p (d*j)) := by
  intro x hx h1 h2
  apply ind (d*x) (mul_pos hd hx) h1
  simpa only [mul_left_comm d 2 x] using h2
end
end OMA.AllK.S4Proof
end

-- from module ASPlain
section
namespace OMA.AllK.ASProof
open Finset Filter OMA.Four OMA.Residue
theorem double_free_upper (m : ℕ) (R : RSCStrong m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (∀ x ∈ A, 2*x ∉ A) → ¬NatClique A (m+4) →
      (A.card:ℝ) ≤ ((cc (m+4):ℝ)+ε)*N := by
  classical
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (show (0:ℝ) < ε/2 by positivity)
  have hq : (0:ℚ) < q := by exact_mod_cast hq0
  obtain ⟨t0, ht0⟩ := eventually_atTop.mp (R q hq)
  let step : ℕ := 32*4^m
  have stepPos : 0 < step := by dsimp [step]; positivity
  have cc0 : (0:ℝ) ≤ cc (m+4) := by exact_mod_cast cc_nonneg (m+4)
  have large : ∀ᶠ N : ℕ in atTop,
      (((cc (m+4):ℝ)+q)*step)/(ε/2) ≤ N :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (t0*step), large] with N hN hlarge
  intro A hA df free
  let t := N/step+1
  have ht : t0 ≤ t := by
    have := (Nat.le_div_iff_mul_le stepPos).mpr hN
    dsimp [t]; omega
  have Nle : N ≤ step*t := by
    have := Nat.mod_lt N stepPos
    have := Nat.mod_add_div N step
    dsimp [t]; nlinarith
  have Mle : step*t ≤ N+step := by
    have := Nat.div_mul_le_self N step
    dsimp [t]; nlinarith
  let p : ℤ → Prop := fun x => 0 < x ∧ x.toNat ∈ A
  have ind : independent p := by
    intro x hx h1 h2
    apply df _ h1.2
    have h2' := h2.2
    rwa [show (2*x).toNat = 2*x.toNat by omega] at h2'
  have he : 32*(t:ℤ)*4^m = ((step*t:ℕ):ℤ) := by dsimp [step]; push_cast; ring
  have supp : ∀ x, p x → 0 < x ∧ x ≤ 32*(t:ℤ)*4^m := by
    intro x hx
    have bound := (mem_Icc.mp (hA hx.2)).2
    rw [he]
    exact ⟨hx.1, by omega⟩
  have card : count 0 (32*(t:ℤ)*4^m) p = A.card := by
    rw [he]
    calc count 0 (step*t:ℕ) p = count 0 (step*t:ℕ) (fun x => x.toNat ∈ A) :=
        count_eq (fun _ hl _ => ⟨And.right, fun h => ⟨hl, h⟩⟩)
      _ = _ := count_nat (hA.trans (Icc_subset_Icc_right Nle))
  have hbound : (A.card:ℚ) < (cc (m+4)+q)*((step*t:ℕ):ℚ) := by
    by_contra hd
    have dense : (cc (m+4)+q)*((32*(t:ℤ)*4^m:ℤ):ℚ) ≤
        (count 0 (32*(t:ℤ)*4^m) p : ℚ) := by
      rw [card, he]
      exact_mod_cast (le_of_not_gt hd)
    exact free (shape_nat (fun _ hx => hx.2) (ht0 t ht p ind supp dense))
  have hreal : (A.card:ℝ) < ((cc (m+4):ℝ)+q)*(step*t:ℕ) := by exact_mod_cast hbound
  have hM : (step*t:ℕ) ≤ (N:ℝ)+step := by exact_mod_cast Mle
  have hcq : 0 ≤ (cc (m+4):ℝ)+q := by linarith
  have up := mul_le_mul_of_nonneg_left hM hcq
  have large' := (div_le_iff₀ (show (0:ℝ)<ε/2 by positivity)).mp hlarge
  have qN := mul_le_mul_of_nonneg_right hqε.le (Nat.cast_nonneg N : (0:ℝ)≤N)
  nlinarith
theorem plain_from_rsc (m : ℕ) (R : RSCStrong m) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (∀ x ∈ A, 2*x ∉ A) → ((cc (m+4):ℝ)+ε)*N ≤ A.card → NatClique A (m+4) := by
  filter_upwards [double_free_upper m R (ε := ε/2) (by positivity),
    eventually_gt_atTop 0] with N hN hpos
  intro A hA df dense
  by_contra free
  have := hN A hA df free
  have np : (0:ℝ) < N := by exact_mod_cast hpos
  nlinarith [mul_pos hε np]
end OMA.AllK.ASProof
end

-- from module ASShape
section
namespace OMA.AllK.ASProof
open Finset Filter OMA.Four OMA.Residue OMA.GSrcLean
theorem source_margin (h : ℕ) (hh : 3 ≤ h) :
    4*(h+2)*(h+3) ≤ 3*4^h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    rw [pow_succ]
    nlinarith
theorem source_length (t h : ℕ) (hh : 3 ≤ h) (g q : ℤ)
    (hg : Nh t h / 8 < (g:ℚ)) (hg' : (g:ℚ) ≤ 3*Nh t h/16)
    (hq : (q:ℚ) ≤ Nh t h/16) :
    Nh t h/32 + (4/3:ℚ)*((h:ℚ)+2)*((h:ℚ)+3)*t ≤ Lc t h g q := by
  have hn : 0 ≤ Nh t h := by unfold Nh; positivity
  have margin : (4:ℚ)*((h:ℚ)+2)*((h:ℚ)+3) ≤ 3*4^h := by
    exact_mod_cast source_margin h hh
  have mt := mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg t : (0:ℚ) ≤ t)
  have len : Nh t h/16 ≤ Lc t h g q := by
    unfold Lc
    rw [max_eq_right (by linarith : Nh t h/4 ≤ Nh t h/8+(g:ℚ))]
    have hm : Nh t h/16 + (Nh t h/8+(g:ℚ)) ≤
        min (3*Nh t h/8) (Nh t h/4+(g:ℚ)-(q:ℚ)) :=
      le_min (by linarith) (by linarith)
    linarith
  apply le_trans _ len
  unfold Nh
  nlinarith
theorem source_of_shape (j t : ℕ) (hj : 1 ≤ j) (p : ℤ → Prop)
    (shape : SH (fun f => p (4*f) ∧ 0 < f ∧ f ≤ 32*(t:ℤ)*4^j) j t) :
    GSrc t p (j+2) := by
  classical
  obtain ⟨Q, z, card, cl, small, lo, hi⟩ := shape
  have qne : Q.Nonempty := card_pos.mp (by omega)
  let q := Q.max' qne
  have qmem : q ∈ Q := max'_mem Q qne
  have qbound := small q qmem
  have tnonneg : (0:ℤ) ≤ t := Int.natCast_nonneg t
  have powpos : (0:ℤ) < 4^j := by positivity
  have qlt : q < z := by nlinarith
  have znot : z ∉ Q := by
    intro hz
    have := small z hz
    nlinarith
  have inj4 : Function.Injective (fun x : ℤ => 4*x) := by
    intro a b he
    change 4*a = 4*b at he
    omega
  let C := (insert z Q).image (fun x : ℤ => 4*x)
  refine ⟨C, 4*z, 4*q, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inj4, card_insert_of_notMem znot, card]
  · constructor
    · intro c hc
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
      have h := cl.1 x hx
      exact ⟨by omega, h.2.1⟩
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      have xy : x ≠ y := by intro he; subst y; exact hab rfl
      have h := (cl.2 x hx y hy xy).1
      convert h using 1 <;> ring
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    exact dvd_mul_right 4 x
  · exact mem_image.mpr ⟨z, mem_insert_self z Q, rfl⟩
  · exact mem_image.mpr ⟨q, mem_insert_of_mem qmem, rfl⟩
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    · have := small x hx
      nlinarith
  · intro c hc hcg
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    rcases mem_insert.mp hx with rfl | hx
    · exact (hcg rfl).elim
    · have := le_max' Q x hx
      change x ≤ q at this
      omega
  · have loQ : 16*(t:ℚ)*4^j < (z:ℚ) := by exact_mod_cast lo
    have hiQ : (z:ℚ) ≤ 24*(t:ℚ)*4^j := by exact_mod_cast hi
    have qbQ : (q:ℚ) ≤ 8*(t:ℚ)*4^j := by exact_mod_cast qbound
    apply source_length t (j+2) (by omega)
    all_goals unfold Nh; push_cast; rw [pow_add]; norm_num; nlinarith
end OMA.AllK.ASProof
end

-- from module K6Budget
section
namespace OMA.Six
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem budget_gen {s : ℤ} (hs : 0 ≤ s) {N : ℕ} (hN : 2*s ≤ N) (p : ℤ → Prop) (ind : independent p) :
    3*(count s (2*s) (gHole p) + count 0 s (fun x => Good x ∧ blank p x)) + 3*count 0 (2*s) p ≤
      4*s + 2*((Nat.log 2 N : ℤ)+1) := by
  have cap := capacity hs p ind
  have g := good_count (N := N) (l := 0) (r := 2*s) le_rfl (by omega) hN
  rw [abs_le] at g
  omega
theorem err_two_log (N : ℕ) : 2*((Nat.log 2 N : ℤ)+1) ≤ err N := by unfold err; omega
end
end OMA.Six
end

-- from module S4Limit
section
namespace OMA.AllK.S4Proof
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
theorem round_bound
    (finite : ∀ (n : ℕ), 128 ∣ n → ∀ p : ℤ → Prop, independent p →
      (∀ x, p x → 0 < x ∧ x ≤ (n:ℤ)) → CompleteCliques p →
      32*count 0 (n:ℤ) p ≤ 21*(n:ℤ)+32*err n) : S4Bound := by
  intro N p ind supp hK
  let n := 128*((N+127)/128)
  have hN : N ≤ n := by dsimp only [n]; omega
  have hn : n ≤ N+127 := by dsimp only [n]; omega
  have hd : 128 ∣ n := dvd_mul_right _ _
  have hf := finite n hd p ind (fun x hx => ⟨(supp x hx).1, by
    have := (supp x hx).2
    exact le_trans this (by exact_mod_cast hN)⟩) hK
  have split := count_split (show (0:ℤ) ≤ N by positivity)
    (show (N:ℤ) ≤ n by exact_mod_cast hN) p
  have zero : count (N:ℤ) n p = 0 := count_zero (fun x hx _ hp => by
    have := (supp x hp).2
    omega)
  have hn' : (n:ℤ) ≤ (N:ℤ)+127 := by exact_mod_cast hn
  change 32*count 0 (N:ℤ) p ≤ 21*(N:ℤ)+32*(84+err n)
  omega
end OMA.AllK.S4Proof
end

-- from module S4Pivot
section
namespace OMA.AllK.S4Proof
open Finset OMA.Four OMA.Residue OMA.CT
open scoped Classical
noncomputable section
theorem scaled_CT {t : ℤ} {p : ℤ → Prop} (ht : 0 ≤ t) (h4 : t%4=0)
    (ind : independent p) (low : LowRule p t) :
    4*count 0 (2*t) (fun j => p (4*j)) ≤ 5*t := by
  have he : ((2*t).toNat : ℤ) = 2*t := Int.toNat_of_nonneg (by omega)
  have h := ct_bound (2*t).toNat (fun j => p (4*j))
    (scaled_independent ind (by norm_num)) (by
      intro a b c ha hb hc hab hac hbc tr
      rw [he] at hab hac hbc
      obtain ⟨pa,pb,pc,ab,ac,bc,pab,pac,pbc⟩ := tr
      have hh := low (4*a) (4*b) (4*c) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        ⟨pa,pb,pc,by omega,by omega,by omega,
          by convert pab using 1 <;> ring,
          by convert pac using 1 <;> ring,
          by convert pbc using 1 <;> ring⟩
      omega)
  rw [he] at h
  unfold F at h
  omega
set_option maxHeartbeats 2000000 in
theorem even_edge {t : ℤ} {p : ℤ → Prop} (ht : 0 ≤ t) (h4 : t%4=0)
    (ind : independent p) (low : LowRule p t) (rich : 5*t < count 0 (8*t) p) :
    ∃ a b : ℤ, 0 < a ∧ a < b ∧ b ≤ 2*t ∧ a%2=0 ∧ b%2=0 ∧
      p a ∧ p b ∧ p (a+b) := by
  by_contra! bad
  have cl : ∀ a b : ℤ, 0 < a → a < b → b ≤ 2*t → a%2=0 → b%2=0 →
      p a → p b → p (a+b) → False := by
    intro a b ha hab hb ea eb pa pb pab
    exact bad a b ha hab hb ea eb pa pb pab
  have hK : ((2*t).toNat : ℤ) = 2*t := Int.toNat_of_nonneg (by omega)
  have i1 := ineq1a ind (show 0 ≤ 8*t by omega)
  rw [show 8*t/2=4*t by omega, show 8*t/4=2*t by omega] at i1
  have i2 := lower_budget ht p ind
  have hd0 := count_nonneg (4*t) (8*t) (oddHole p)
  by_cases piv : ∃ q, p q ∧ q%4=0 ∧ 4*t < q ∧ q ≤ 6*t
  · obtain ⟨q,pq,q4,hq1,hq2⟩ := piv
    have hpar := parity_lemma (2*t).toNat
      (fun a => 0 < a ∧ a ≤ 2*t ∧ p a ∧ (a%2=0 ∨ p (q+a))) (by
        intro a b ha hb hab ⟨_,ha',pa,oa⟩ ⟨_,hb',pb,ob⟩ hs ⟨_,_,pab,_⟩
        by_cases e : a=b
        · subst e; exact ind a ha pa (by rw [two_mul]; exact pab)
        rcases Int.emod_two_eq_zero_or_one a with ea|oa'
        · rcases lt_or_gt_of_ne e with h|h
          · exact cl a b ha h hb' ea (by omega) pa pb pab
          · exact cl b a hb h ha' (by omega) ea pb pa (by rwa [add_comm])
        · have qa : p (q+a) := oa.resolve_left (by omega)
          have qb : p (q+b) := ob.resolve_left (by omega)
          have hh := low a b q ha hb (by omega) (by omega) (by omega) (by omega)
            ⟨pa,pb,pq,e,by omega,by omega,pab,
              by rwa [add_comm],by rwa [add_comm]⟩
          omega)
    rw [hK] at hpar
    have cov := count_three_le' (l := 0) (r := 2*t) (s := p)
      (A := fun a => 0 < a ∧ a ≤ 2*t ∧ p a ∧ (a%2=0 ∨ p (q+a)))
      (B := fun a => oddHole p (a+q)) (C := fun _ => False) (by
        intro a hl hr pa
        by_cases h : a%2=0 ∨ p (q+a)
        · exact Or.inl ⟨hl,hr,pa,h⟩
        · push Not at h
          exact Or.inr (Or.inl ⟨by dsimp only [oddZ]; omega, by rw [add_comm]; exact h.2⟩))
    rw [count_false] at cov
    have sh : count 0 (2*t) (fun a => oddHole p (a+q)) ≤ count (4*t) (8*t) (oddHole p) := by
      rw [count_shift]
      exact count_subinterval (by omega) (by omega) _
    omega
  · push Not at piv
    let B := fun j => p (4*j)
    have s1 := count_split (show (0:ℤ) ≤ 3*t/4 by omega) (show 3*t/4 ≤ t by omega) B
    have s2 := count_split (show (0:ℤ) ≤ t by omega) (show t ≤ 3*t/2 by omega) B
    have s3 := count_split (show (0:ℤ) ≤ 3*t/2 by omega) (show 3*t/2 ≤ 2*t by omega) B
    have zJV : count t (3*t/2) B = 0 := by
      apply count_zero
      intro j hl hr hj
      have := piv (4*j) hj (by omega) (by omega)
      omega
    have hWJ : count (3*t/4) t B ≤ count (3*t/2) (2*t) (fun j => ¬B j) := by
      have d1 : count (3*t/4) t B ≤ count (3*t/4) t (fun j => ¬B (2*j)) :=
        count_mono (fun j hl _ hj => by
          have := ind (4*j) (by omega) hj
          simpa only [B, mul_left_comm 4 2 j] using this)
      have d2 := count_dilate (2*(3*t/4)) (2*t) 2 (by norm_num) (fun j => ¬B j)
      rw [show 2*(3*t/4)/2=3*t/4 by omega, show 2*t/2=t by omega] at d2
      have d3 : count (2*(3*t/4)) (2*t) (fun j => j%2=0 ∧ ¬B j) ≤
          count (3*t/2) (2*t) (fun j => ¬B j) := by
        rw [show 2*(3*t/4)=3*t/2 by omega]
        exact count_mono (fun _ _ _ h => h.2)
      omega
    have hVK := count_total (show 3*t/2 ≤ 2*t by omega) B
    have s4 := count_split (show (0:ℤ) ≤ t/2 by omega) (show t/2 ≤ 3*t/4 by omega) B
    have hlen := count_length (show t/2 ≤ 3*t/4 by omega) B
    have hu : ((t/2).toNat : ℤ) = t/2 := Int.toNat_of_nonneg (by omega)
    have hpar := parity_lemma (t/2).toNat (fun j => 0 < j ∧ j ≤ t/2 ∧ B j) (by
      intro i j hi hj hij ⟨_,hi',pi⟩ ⟨_,hj',pj⟩ _ ⟨_,_,pij⟩
      by_cases e : i=j
      · subst e
        exact ind (4*i) (by omega) pi (by convert pij using 1 <;> ring)
      rcases lt_or_gt_of_ne e with h|h
      · exact cl (4*i) (4*j) (by omega) (by omega) (by omega) (by omega) (by omega) pi pj
          (by convert pij using 1 <;> ring)
      · exact cl (4*j) (4*i) (by omega) (by omega) (by omega) (by omega) (by omega) pj pi
          (by convert pij using 1 <;> ring))
    rw [hu] at hpar
    have eu : count 0 (t/2) (fun j => 0 < j ∧ j ≤ t/2 ∧ B j) = count 0 (t/2) B :=
      count_eq (fun j hl hr => ⟨fun h => h.2.2, fun h => ⟨hl,hr,h⟩⟩)
    change _ ≤ 4*t+count 0 (2*t) B at i2
    omega
end
end OMA.AllK.S4Proof
end

-- from module S4Residue
section
namespace OMA.AllK.S4Proof
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000 in
theorem weak_residue_count {n : ℕ} {t Z a b c : ℤ} {p : ℤ → Prop}
    (ht : 0 ≤ t) (hn : 32*t=n)
    (ha : 0 ≤ a ∧ a ≤ 8*t) (hb : 0 ≤ b ∧ b ≤ 8*t) (hc : 0 ≤ c ∧ c ≤ 8*t)
    (am : a%4 ≠ 2) (bm : b%4 ≠ 2) (cm : c%4 ≠ 2)
    (bl : ∀ y, 16*t < y → y ≤ 24*t → y%4 ≠ 2 →
      ¬(p (y+0) ∧ p (y+a) ∧ p (y+b) ∧ p (y+c)))
    (budget : 3*count (16*t) (32*t) (gHole p)+3*Z ≤ t+err n)
    (rich : err n < Z) : False := by
  let U := count (16*t) (32*t) (gHole p)
  let O := count (16*t) (32*t) (oddHole p)
  let E := count (16*t) (32*t) (posHole p)
  have parts : O+E=U := hole_parts (by omega) p
  have hO : 0 ≤ O := count_nonneg _ _ _
  have hE : 0 ≤ E := count_nonneg _ _ _
  have herr := err_pos n
  change 3*U+3*Z ≤ t+err n at budget
  have oc (d : ℤ) (hd : 0 ≤ d ∧ d ≤ 8*t) :
      count (16*t+d) (24*t+d) (oddHole p) ≤ O := count_subinterval (by omega) (by omega) _
  have ec (d : ℤ) (hd : 0 ≤ d ∧ d ≤ 8*t) :
      count (16*t+d) (24*t+d) (posHole p) ≤ E := count_subinterval (by omega) (by omega) _
  have pp (d : ℤ) (hd : 0 ≤ d ∧ d ≤ 8*t) :
      8*t-err n ≤ 6*count (16*t) (24*t) (fun y => PosGood (y+d)) := by
    have hh := pos_shift (n := n) (l := 16*t) (r := 24*t) (a := d) (by omega) (by omega) (by omega)
    rw [abs_le] at hh; omega
  have allEven (h₁ : a%2=0) (h₂ : b%2=0) (h₃ : c%2=0) : False := by
    have h := charge' (S := oddZ) (P := oddZ) (Q := oddZ) (V := oddZ) (W := oddZ) (by
      intro y hl hr hy; apply bl y hl hr; dsimp [oddZ] at hy; omega) (by
      intro x _ _ hx; dsimp [oddZ] at *; omega)
    have hh := mod2_count (l := 16*t) (r := 24*t) (by omega) 1
    change |2*count (16*t) (24*t) oddZ - _| ≤ 1 at hh
    rw [abs_le] at hh
    change _ ≤ count _ _ (oddHole p)+count _ _ (oddHole p)+count _ _ (oddHole p)+count _ _ (oddHole p) at h
    have := oc 0 (by omega); have := oc a ha; have := oc b hb; have := oc c hc
    omega
  have one (i j k v : ℤ) (hi : 0 ≤ i ∧ i ≤ 8*t) (hj : 0 ≤ j ∧ j ≤ 8*t)
      (hk : 0 ≤ k ∧ k ≤ 8*t) (hv : 0 ≤ v ∧ v ≤ 8*t)
      (bb : ∀ y, 16*t < y → y ≤ 24*t → y%4 ≠ 2 →
        ¬(p (y+i) ∧ p (y+j) ∧ p (y+k) ∧ p (y+v)))
      (im : i%4 ≠ 2) (hj' : i%2 ≠ j%2) (hk' : i%2 ≠ k%2) (hv' : i%2 ≠ v%2) : False := by
    have h := charge' (S := fun y => PosGood (y+i)) (P := PosGood) (Q := oddZ) (V := oddZ) (W := oddZ) (by
      intro y hl hr hy; apply bb y hl hr
      have := pos_mod hy (by omega); omega) (by
      intro y _ _ h; refine ⟨h,?_⟩; have := h.1; dsimp only [oddZ]; omega)
    change _ ≤ count _ _ (posHole p)+count _ _ (oddHole p)+count _ _ (oddHole p)+count _ _ (oddHole p) at h
    have := ec i hi; have := oc j hj; have := oc k hk; have := oc v hv; have := pp i hi
    omega
  have two (i j k v : ℤ) (hi : 0 ≤ i ∧ i ≤ 8*t) (hj : 0 ≤ j ∧ j ≤ 8*t)
      (hk : 0 ≤ k ∧ k ≤ 8*t) (hv : 0 ≤ v ∧ v ≤ 8*t)
      (bb : ∀ y, 16*t < y → y ≤ 24*t → y%4 ≠ 2 →
        ¬(p (y+i) ∧ p (y+j) ∧ p (y+k) ∧ p (y+v)))
      (im : i%4 ≠ 2) (hij : i%4 = j%4) (hk' : i%2 ≠ k%2) (hv' : i%2 ≠ v%2) : False := by
    let B := fun y => PosGood (y+i) ∧ PosGood (y+j)
    have h := charge' (S := B) (P := PosGood) (Q := PosGood) (V := oddZ) (W := oddZ) (by
      intro y hl hr hy; apply bb y hl hr
      have := pos_mod hy.1 (by omega); omega) (by
      intro y _ _ ⟨h1,h2⟩; refine ⟨h1,h2,?_⟩; have := h1.1; dsimp only [oddZ]; omega)
    change _ ≤ count _ _ (posHole p)+count _ _ (posHole p)+count _ _ (oddHole p)+count _ _ (oddHole p) at h
    have := ec i hi; have := ec j hj; have := oc k hk; have := oc v hv
    have pi := pp i hi; have pj := pp j hj
    have hu : count (16*t) (24*t) (fun y => PosGood (y+i)) + count (16*t) (24*t) (fun y => PosGood (y+j)) ≤
        count (16*t) (24*t) B + count (16*t) (24*t) (fun y => y%4=(-i)%4) := by
      unfold count; rw [← mass_add,← mass_add]; apply mass_mono
      intro y hy _; dsimp only [B]
      by_cases h1 : PosGood (y+i) <;> by_cases h2 : PosGood (y+j)
      all_goals try have h3 := pos_mod h1 (by omega)
      all_goals try have h4 := pos_mod h2 (by omega)
      all_goals by_cases h5 : y%4=(-i)%4 <;> simp [bit, h1, h2, h5] <;> omega
    have hh := mod4_count (l := 16*t) (r := 24*t) (by omega) (-i)
    rw [abs_le] at hh
    omega
  by_cases ae : a%2=0
  · by_cases be : b%2=0
    · by_cases ce : c%2=0
      · exact allEven ae be ce
      · exact one c 0 a b hc (by omega) ha hb
          (by intro y hy hr hm; have := bl y hy hr hm; tauto) cm
          (by omega) (by omega) (by omega)
    · by_cases ce : c%2=0
      · exact one b 0 a c hb (by omega) ha hc
          (by intro y hy hr hm; have := bl y hy hr hm; tauto) bm
          (by omega) (by omega) (by omega)
      · exact two 0 a b c (by omega) ha hb hc
          (by intro y hy hr hm; have := bl y hy hr hm; tauto) (by norm_num)
          (by omega) (by omega) (by omega)
  · by_cases be : b%2=0
    · by_cases ce : c%2=0
      · exact one a 0 b c ha (by omega) hb hc
          (by intro y hy hr hm; have := bl y hy hr hm; tauto) am
          (by omega) (by omega) (by omega)
      · exact two 0 b a c (by omega) hb ha hc
          (by intro y hy hr hm; have := bl y hy hr hm; tauto) (by norm_num)
          (by omega) (by omega) (by omega)
    · by_cases ce : c%2=0
      · exact two 0 c a b (by omega) hc ha hb
          (by intro y hy hr hm; have := bl y hy hr hm; tauto) (by norm_num)
          (by omega) (by omega) (by omega)
      · exact one 0 a b c (by omega) ha hb hc
          (by intro y hy hr hm; have := bl y hy hr hm; tauto) (by norm_num)
          (by omega) (by omega) (by omega)
theorem weak_residue {n : ℕ} {t Z : ℤ} {p : ℤ → Prop}
    (ht : 0 ≤ t) (hn : 32*t=n) (hK : CompleteCliques p)
    (budget : 3*count (16*t) (32*t) (gHole p)+3*Z ≤ t+err n)
    (rich : err n < Z) : LowRule p t := by
  intro a b c ha hb hc hau hbu hcu tr
  by_contra bad
  push Not at bad
  apply weak_residue_count ht hn ⟨ha.le,hau⟩ ⟨hb.le,hbu⟩ ⟨hc.le,hcu⟩
    bad.1 bad.2.1 bad.2.2 ?_ budget rich
  intro y hl hr hm
  simpa only [add_zero] using block_missing hK ha hb hc (by omega) tr
    (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)) bad.1 bad.2.1 bad.2.2 hm
end
end OMA.AllK.S4Proof
end

-- from module S4Upper
section
namespace OMA.AllK.S4Proof
open Finset OMA.Four OMA.Residue OMA.CT
open scoped Classical
noncomputable section
theorem early_odd {t a b : ℤ} {p : ℤ → Prop}
    (ht : 4 ≤ t) (ha : 0 < a) (hab : a < b) (hb : b ≤ 2*t)
    (ae : a%2=0) (be : b%2=0)
    (small : 4*count (4*t) (8*t) (oddHole p) ≤ t) :
    ∃ c : ℤ, 4*t < c ∧ c ≤ 4*t+6*count (4*t) (8*t) (oddHole p)+2 ∧
      c%2=1 ∧ p c ∧ p (c+a) ∧ p (c+b) := by
  let u := count (4*t) (8*t) (oddHole p)
  have hu : 0 ≤ u := count_nonneg _ _ _
  change 4*u ≤ t at small
  by_contra! bad
  have cover := count_three_le' (l := 4*t) (r := 4*t+6*u+2) (s := oddZ)
    (A := oddHole p) (B := fun c => oddHole p (c+a)) (C := fun c => oddHole p (c+b)) (by
      intro c hl hr hc
      have bad' := bad c hl hr hc
      have ca : oddZ (c+a) := by dsimp [oddZ] at *; omega
      have cb : oddZ (c+b) := by dsimp [oddZ] at *; omega
      change oddHole p c ∨ oddHole p (c+a) ∨ oddHole p (c+b)
      dsimp only [oddHole]
      tauto)
  have ch (d : ℤ) (hd : 0 ≤ d) (hdb : d ≤ b) :
      count (4*t+d) (4*t+6*u+2+d) (oddHole p) ≤ u :=
    count_subinterval (by omega) (by omega) _
  have h0 := ch 0 (by omega) (by omega)
  simp only [add_zero] at h0
  have h1 := ch a (by omega) (by omega)
  have h2 := ch b (by omega) (by omega)
  rw [count_shift,count_shift] at cover
  have hc := mod_count (t := 1) (l := 4*t) (r := 4*t+6*u+2) (by omega)
    (show (0:ℤ)<2 by norm_num)
  change count (4*t) (4*t+6*u+2) oddZ = _ at hc
  omega
set_option maxHeartbeats 1000000 in
theorem occupied_upper {t a b c : ℤ} {p : ℤ → Prop}
    (ht : 0 ≤ t) (hK : CompleteCliques p) (low : LowRule p t)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 2*t)
    (ae : a%2=0) (be : b%2=0) (hc : 4*t < c) (hcu : c ≤ 8*t) (co : c%2=1)
    (tr : tri p a b c) :
    4*count (16*t) (32*t) (occupied p) ≤
      8*count (16*t) (32*t) (oddHole p)+c+3 := by
  have ab2 := low a b c ha (by omega) (by omega) (by omega) (by omega) hcu tr
  have ab2' : a%4=2 ∨ b%4=2 := by omega
  let R := fun (d x : ℤ) => x%4=(c+d)%4 ∧ ¬p x
  let S := fun y => y%4=c%4 ∧ p (y+c)
  have bl (y : ℤ) (hl : 16*t < y) (hr : y ≤ 32*t-c) (hy : S y) :
      ¬(p y ∧ p (y+a) ∧ p (y+b)) := by
    intro all
    apply block_missing hK (y := y) ha (by omega) (by omega) (by omega) tr
      (by omega) (by omega) (by omega) (r := (-c)%4)
      (by omega) (by omega) (by omega) (by omega) (by have := hy.1; omega)
    exact ⟨all.1,all.2.1,all.2.2,hy.2⟩
  have cov := count_three_le' (l := 16*t) (r := 32*t-c) (s := S)
    (A := R 0) (B := fun y => R a (y+a)) (C := fun y => R b (y+b)) (by
      intro y hl hr hy
      have hh := bl y hl hr hy
      have h0 : y%4=(c+0)%4 := by have := hy.1; omega
      have h1 : (y+a)%4=(c+a)%4 := by have := hy.1; omega
      have h2 : (y+b)%4=(c+b)%4 := by have := hy.1; omega
      dsimp only [R]
      tauto)
  rw [count_shift,count_shift] at cov
  have h0 : count (16*t) (32*t-c) (R 0) ≤ count (16*t) (32*t) (R 0) :=
    count_subinterval le_rfl (by omega) _
  have h1 : count (16*t+a) (32*t-c+a) (R a) ≤ count (16*t) (32*t) (R a) :=
    count_subinterval (by omega) (by omega) _
  have h2 : count (16*t+b) (32*t-c+b) (R b) ≤ count (16*t) (32*t) (R b) :=
    count_subinterval (by omega) (by omega) _
  have mult : count (16*t) (32*t) (R 0)+count (16*t) (32*t) (R a)+
      count (16*t) (32*t) (R b) ≤ 2*count (16*t) (32*t) (oddHole p) := by
    unfold count
    rw [← mass_add,← mass_add,← mass_mul]
    apply mass_mono
    intro x _ _
    dsimp only [R]
    by_cases hp : p x
    · simp [bit,oddHole,hp]
    · by_cases h0 : x%4=(c+0)%4 <;> by_cases h1 : x%4=(c+a)%4 <;>
        by_cases h2 : x%4=(c+b)%4 <;> by_cases ho : oddZ x <;>
        simp only [bit,hp,not_false_eq_true,and_true,h0,h1,h2,ho,oddHole,
          if_true,if_false] <;> dsimp only [oddZ] at ho <;> omega
  have tail : count (16*t+c) (32*t) (occupied p) = count (16*t) (32*t-c) S := by
    have shift := count_shift (16*t) (32*t-c) c (occupied p)
    rw [show 32*t-c+c=32*t by omega] at shift
    rw [← shift]
    apply count_eq
    intro y _ _
    dsimp only [occupied,rTwo,S]
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by omega,h2⟩
  have front : 4*count (16*t) (16*t+c) (occupied p) ≤ c+3 := by
    have h := count_mono (l := 16*t) (r := 16*t+c) (fun x _ _ (h : occupied p x) => h.1)
    have hm := mod4_count (show 16*t ≤ 16*t+c by omega) 2
    change |4*count (16*t) (16*t+c) rTwo-_| ≤ 3 at hm
    rw [abs_le] at hm
    omega
  have sp := count_split (show 16*t ≤ 16*t+c by omega) (show 16*t+c ≤ 32*t by omega) (occupied p)
  omega
theorem early_upper {t : ℤ} {p : ℤ → Prop} (ht : 4 ≤ t)
    (hK : CompleteCliques p) (low : LowRule p t)
    (edge : ∃ a b : ℤ, 0 < a ∧ a < b ∧ b ≤ 2*t ∧ a%2=0 ∧ b%2=0 ∧
      p a ∧ p b ∧ p (a+b))
    (small : 4*count (4*t) (8*t) (oddHole p) ≤ t) :
    2*count (16*t) (32*t) (occupied p) ≤
      2*t+3*count (4*t) (8*t) (oddHole p)+4*count (16*t) (32*t) (oddHole p)+4 := by
  obtain ⟨a,b,ha,hab,hb,ae,be,pa,pb,pab⟩ := edge
  obtain ⟨c,hc,hcu,co,pc,pca,pcb⟩ := early_odd ht ha hab hb ae be small
  have hu := count_nonneg (4*t) (8*t) (oddHole p)
  have upper := occupied_upper (by omega) hK low ha hab hb ae be hc (by omega) co
    ⟨pa,pb,pc,by omega,by omega,by omega,pab,by rwa [add_comm],by rwa [add_comm]⟩
  omega
end
end OMA.AllK.S4Proof
end

-- from module ASFour
section
namespace OMA.AllK.ASProof
open Finset Filter OMA.Four OMA.Residue
theorem four_error_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (84:ℝ) + (err (128*((N+127)/128)) : ℝ) < ε*N := by
  have small := OMA.Residue.err_small (c := ε/4) (by positivity)
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp small
  have large : ∀ᶠ N : ℕ in atTop, (168:ℝ)/ε < N :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [eventually_ge_atTop (128*n0), eventually_ge_atTop 1, large]
    with N hN hpos hlarge
  let t := (N+127)/128
  have ht : n0 ≤ t := by dsimp [t]; omega
  have tN : t ≤ N := by dsimp [t]; omega
  have herr := hn0 t ht
  have tNR : (t:ℝ) ≤ N := by exact_mod_cast tN
  have hmul := mul_le_mul_of_nonneg_left tNR (show (0:ℝ) ≤ ε/4 by positivity)
  have hbig := (div_lt_iff₀ hε).mp hlarge
  change 84 + (err (128*t) : ℝ) < ε*N
  linarith
theorem plain_four (S4 : S4Bound) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (∀ x ∈ A, 2*x ∉ A) → ((cc 4:ℝ)+ε)*N ≤ A.card → NatClique A 4 := by
  classical
  filter_upwards [four_error_small ε hε] with N hN
  intro A hA df dense
  by_contra free
  let p : ℤ → Prop := fun x => 0 < x ∧ x.toNat ∈ A
  have ind : independent p := by
    intro x hx h1 h2
    apply df _ h1.2
    have h := h2.2
    rwa [show (2*x).toNat = 2*x.toNat by omega] at h
  have supp : ∀ x, p x → 0 < x ∧ x ≤ (N:ℤ) := by
    intro x hx
    have hn := (mem_Icc.mp (hA hx.2)).2
    exact ⟨hx.1, by omega⟩
  have all4 : ∀ K : Finset ℤ, K.card = 4 → IsClique p K → Complete4 K := by
    intro K card cl
    have h := clique_nat (fun _ hx => hx.2) cl
    rw [card] at h
    exact (free h).elim
  have bound := S4 N p ind supp all4
  have card : count 0 (N:ℤ) p = A.card := by
    calc count 0 (N:ℤ) p = count 0 (N:ℤ) (fun x => x.toNat ∈ A) :=
        count_eq (fun _ hl _ => ⟨And.right, fun h => ⟨hl, h⟩⟩)
      _ = _ := count_nat hA
  rw [card] at bound
  have boundR : 32*(A.card:ℝ) ≤ 21*(N:ℝ) +
      32*(84+(err (128*((N+127)/128)) : ℝ)) := by exact_mod_cast bound
  have c4 : cc 4 = 21/32 := by norm_num [cc, sum_range_succ]
  rw [c4] at dense
  norm_num at dense
  nlinarith
end OMA.AllK.ASProof
end

-- from module ASSource
section
namespace OMA.AllK.ASProof
open Finset Filter OMA.Four OMA.Residue OMA.GSrcLean
theorem sources (m : ℕ) (IH : ∀ j : ℕ, 1 ≤ j → j+2 ≤ m → RSCStrong j)
    (η : ℚ) (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, ∀ p : ℤ → Prop, independent p →
      (∀ x, p x → 0 < x ∧ x ≤ 32*(t:ℤ)*4^m) →
      (cc (m+4)+η)*((32*(t:ℤ)*4^m:ℤ):ℚ) ≤ (count 0 (32*(t:ℤ)*4^m) p : ℚ) →
      ∀ h : ℕ, 3 ≤ h → h ≤ m → GSrc t p h := by
  have each : ∀ h ∈ Icc 3 m, ∀ᶠ t : ℕ in atTop,
      ∀ p : ℤ → Prop, independent p →
      (cc (m+4)+η)*((32*(t:ℤ)*4^m:ℤ):ℚ) ≤ (count 0 (32*(t:ℤ)*4^m) p : ℚ) →
      GSrc t p h := by
    intro h hh
    obtain ⟨h3, hm⟩ := mem_Icc.mp hh
    have hj : 1 ≤ h-2 := by omega
    have jeq : h-2+2 = h := by omega
    filter_upwards [IH (h-2) hj (by omega) η hη] with t ht
    intro p ind dense
    let Y : ℤ → Prop := fun f => p (4*f) ∧ 0 < f ∧ f ≤ 32*(t:ℤ)*4^(h-2)
    have iy : independent Y := by
      intro f hf hy hy2
      apply ind (4*f) (by omega) hy.1
      convert hy2.1 using 1 <;> ring
    have sy : ∀ f, Y f → 0 < f ∧ f ≤ 32*(t:ℤ)*4^(h-2) := fun _ hy => hy.2
    have dy := quarter_density m t (h-2) (by omega) η hη.le p ind dense
    have shape := ht Y iy sy dy
    have src := source_of_shape (h-2) t hj p shape
    rwa [jeq] at src
  filter_upwards [(eventually_all_finset (Icc 3 m)).mpr each] with t ht
  intro p ind supp dense h h3 hm
  exact ht h (mem_Icc.mpr ⟨h3, hm⟩) p ind dense
end OMA.AllK.ASProof
end

-- from module GSAssembly
section
namespace OMA.GSrcLean
open Finset Filter Asymptotics OMA.Four OMA.Residue
open scoped Classical
def Sources (m t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ h : ℕ, 3 ≤ h → h ≤ m → GSrc t p h
structure BottomTriangle (t : ℕ) (p : ℤ → Prop) (a b c : ℤ) : Prop where
  apos : 0 < a
  bpos : 0 < b
  cpos : 0 < c
  ale : a ≤ 8*(t:ℤ)
  ble : b ≤ 8*(t:ℤ)
  cle : c ≤ 8*(t:ℤ)
  triangle : tri p a b c
theorem BottomTriangle.swap {t p a b c} (h : BottomTriangle t p a b c) :
    BottomTriangle t p b a c :=
  ⟨h.bpos, h.apos, h.cpos, h.ble, h.ale, h.cle, tri_swap h.triangle⟩
theorem BottomTriangle.rotate {t p a b c} (h : BottomTriangle t p a b c) :
    BottomTriangle t p b c a :=
  ⟨h.bpos, h.cpos, h.apos, h.ble, h.cle, h.ale, tri_rotate h.triangle⟩
def FamilyA (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ a b c, BottomTriangle t p a b c → a%2=0 → b%2=0 → c%2=0 → False
def FamilyBi (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ a b c, BottomTriangle t p a b c → a%4=0 → b%4=0 → c%2=1 → False
def FamilyBii (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ a b c, BottomTriangle t p a b c → a%4=2 → b%4=2 → a%8=b%8 → c%2=1 → False
def FamilyBother (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ a b c, BottomTriangle t p a b c → a%4=2 → b%2=0 →
    ¬ (b%4=2 ∧ a%8=b%8) → c%2=1 → False
def FamilyCi (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ a b c, BottomTriangle t p a b c → a%4=2 → b%2=1 → c%2=1 → b%4=c%4 → False
def FamilyCii (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ a b c, BottomTriangle t p a b c → a%4=0 → b%2=1 → c%2=1 → b%4=c%4 → False
def FamilyD (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ a b c, BottomTriangle t p a b c → a%4=0 → b%2=1 → c%2=1 → b%4≠c%4 → False
def BottomResII (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ a b c, BottomTriangle t p a b c → ¬ (Good a ∧ Good b ∧ Good c) → clean a b c
theorem good_of_odd {a : ℤ} (ha : 0 < a) (ho : a%2=1) : Good a := by
  apply (good_iff_evenV ha).mpr
  exact ⟨0, a, ho, by simp⟩
theorem bottom_resII_of_families {t : ℕ} {p : ℤ → Prop}
    (familyA : FamilyA t p) (familyBi : FamilyBi t p) (familyBii : FamilyBii t p)
    (familyBother : FamilyBother t p) (familyCi : FamilyCi t p)
    (familyCii : FamilyCii t p) (familyD : FamilyD t p) : BottomResII t p := by
  have one : ∀ a b c, BottomTriangle t p a b c → a%2=0 → b%2=0 → c%2=1 → False := by
    intro a b c tr ea eb oc
    by_cases hab : a%4=0 ∧ b%4=0
    · exact familyBi a b c tr hab.1 hab.2 oc
    have other : ∀ a b, BottomTriangle t p a b c → a%4=2 → b%2=0 → False := by
      intro a b tr ha hb
      by_cases h : b%4=2 ∧ a%8=b%8
      · exact familyBii a b c tr ha h.1 h.2 oc
      · exact familyBother a b c tr ha hb h oc
    by_cases ha : a%4=2
    · exact other a b tr ha eb
    · exact other b a tr.swap (by omega) ea
  have two : ∀ a b c, BottomTriangle t p a b c → a%2=0 → b%2=1 → c%2=1 → clean a b c := by
    intro a b c tr ea ob oc
    by_cases hbc : b%4=c%4
    · by_cases ha : a%4=0
      · exact (familyCii a b c tr ha ob oc hbc).elim
      · exact (familyCi a b c tr (by omega) ob oc hbc).elim
    · by_cases ha : a%4=0
      · exact (familyD a b c tr ha ob oc hbc).elim
      · unfold clean; omega
  intro a b c tr notgood
  rcases Int.emod_two_eq_zero_or_one a with ea | ea <;>
    rcases Int.emod_two_eq_zero_or_one b with eb | eb <;>
    rcases Int.emod_two_eq_zero_or_one c with ec | ec
  · exact (familyA a b c tr ea eb ec).elim
  · exact (one a b c tr ea eb ec).elim
  · exact (one a c b tr.rotate.rotate.swap ea ec eb).elim
  · exact two a b c tr ea eb ec
  · exact (one b c a tr.rotate eb ec ea).elim
  · have h := two b a c tr.swap eb ea ec
    unfold clean at h ⊢; tauto
  · have h := two c a b tr.rotate.rotate ec ea eb
    unfold clean at h ⊢; tauto
  · exact (notgood ⟨good_of_odd tr.apos ea, good_of_odd tr.bpos eb,
      good_of_odd tr.cpos ec⟩).elim
end OMA.GSrcLean
end

-- from module K6Top
section
namespace OMA.Six
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem count_cover6 {l r : ℤ} {s p1 p2 p3 p4 p5 p6 : ℤ → Prop}
    (hh : ∀ x, l < x → x ≤ r → s x → p1 x ∨ p2 x ∨ p3 x ∨ p4 x ∨ p5 x ∨ p6 x) :
    count l r s ≤ count l r p1 + count l r p2 + count l r p3 + count l r p4 + count l r p5 +
      count l r p6 := by
  unfold count; rw [← mass_add,← mass_add,← mass_add,← mass_add,← mass_add]
  apply mass_mono; intro x hx hr
  have h := hh x hx hr
  by_cases hs : s x
  · rcases h hs with h|h|h|h|h|h <;> rw [bit1 hs,bit1 h] <;>
      linarith [nonneg_bit (p1 x),nonneg_bit (p2 x),nonneg_bit (p3 x),nonneg_bit (p4 x),
        nonneg_bit (p5 x),nonneg_bit (p6 x)]
  · rw [bit0 hs]
    linarith [nonneg_bit (p1 x),nonneg_bit (p2 x),nonneg_bit (p3 x),nonneg_bit (p4 x),
      nonneg_bit (p5 x),nonneg_bit (p6 x)]
end
end OMA.Six
end

-- from module RBMoves
section
namespace OMA.AllK.RBProof
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
theorem small_move (D : Finset ℤ) (hc : D.card ≤ 3) :
    ∃ y : ℤ, ∀ d ∈ D, evenV (y + d) := by
  classical
  let A := D.filter (fun d => d % 2 = 0)
  let B := D.filter (fun d => d % 2 ≠ 0)
  have hs : A.card + B.card = D.card := card_filter_add_card_filter_not _
  have aux (b : ℤ) (hb : b = 0 ∨ b = 1)
      (hsmall : (D.filter (fun d => d % 2 = b)).card ≤ 1) :
      ∃ y : ℤ, ∀ d ∈ D, evenV (y+d) := by
    rcases (D.filter (fun d => d % 2 = b)).eq_empty_or_nonempty with he | hn
    · refine ⟨b, ?_⟩
      intro d hd
      have hn : d % 2 ≠ b := by
        intro h
        have : d ∈ D.filter (fun d => d % 2 = b) := mem_filter.mpr ⟨hd, h⟩
        rw [he] at this
        simp at this
      exact evenV_odd (by rcases hb with rfl | rfl <;> omega)
    · obtain ⟨a, ha⟩ := card_eq_one.mp (show (D.filter (fun d => d % 2 = b)).card = 1 by
        have := hn.card_pos; omega)
      have ham : a ∈ D.filter (fun d => d % 2 = b) := by rw [ha]; simp
      have hab : a % 2 = b := (mem_filter.mp ham).2
      refine ⟨4-a, ?_⟩
      intro d hd
      by_cases hdb : d % 2 = b
      · have hda : d = a := by
          have : d ∈ D.filter (fun d => d % 2 = b) := mem_filter.mpr ⟨hd, hdb⟩
          rwa [ha, mem_singleton] at this
        subst d
        exact ⟨1, 1, by norm_num, by ring⟩
      · exact evenV_odd (by rcases hb with rfl | rfl <;> omega)
  by_cases ha : A.card ≤ 1
  · exact aux 0 (Or.inl rfl) ha
  · apply aux 1 (Or.inr rfl)
    have he : D.filter (fun d => d % 2 = 1) = B := by
      apply filter_congr
      intro d _
      dsimp [B]
      omega
    rw [he]
    omega
theorem small_certificates (D : Finset ℤ) (hc : D.card ≤ 3) :
    16336 ≤ 24 * (NE D 12 : ℤ) ∧
    (D.card ≤ 2 → 16368 ≤ 12 * (NE D 12 : ℤ)) := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hn
  · simp [NE]
  · have h := lemmaD D hn (small_move D hc) 12
    have hp := hn.card_pos
    generalize he : NE D 12 = v at *
    interval_cases hd : D.card <;> norm_num [hd] at h ⊢ <;> omega
end OMA.AllK.RBProof
end

-- from module RBShapedG
section
namespace OMA.AllK.RBProof
open Finset Filter OMA.Four OMA.Residue OMA.TheoremG
open scoped Classical
theorem terminal_step {p : ℤ → Prop} {t h : ℕ} (hh : 1 ≤ h)
    (big : 4^6 ≤ t)
    (tight : 3*count (16*(t:ℤ)*4^(h+1)) (32*(t:ℤ)*4^(h+1)) (gHole p) ≤ t)
    (free : ¬ SH p (h+1) t) : GoodFree p (h+4) (32*(t:ℤ)*4^h) := by
  intro Q card cl good low
  have cd : (insert 0 Q).card = h+5 := by rw [card_insert_zero cl, card]
  have ht : (0:ℤ) ≤ t := by positivity
  have hp : (0:ℤ) < 4^h := by positivity
  have bigZ : (4:ℤ)^6 ≤ t := by exact_mod_cast big
  have bl : ∀ y : ℤ, 64*((t:ℤ)*4^h) < y → y ≤ 96*((t:ℤ)*4^h) →
      ¬ ∀ d ∈ insert 0 Q, p (y+d) ∧ Good (y+d) := by
    intro y hy hyr hall
    apply free
    refine ⟨Q, y, by omega, clique_insert cl (by nlinarith) (fun d hd => (hall d hd).1), ?_, ?_, ?_⟩
    · intro q hq
      have := low q hq
      rw [pow_succ]
      nlinarith
    · rw [pow_succ]; nlinarith
    · rw [pow_succ]; nlinarith
  apply residue_core (t := (t:ℤ)*4^h) (p := fun x => p x ∧ Good x)
    (D := insert 0 Q) (by omega) ?_ ?_ bl ?_ (clique_move cl good)
  · intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨(cl.1 d hd).1.le, by nlinarith [low d hd]⟩
  · rw [cd, show h+5+1 = h+6 by omega, pow_add]
    exact mul_le_mul_of_nonneg_left bigZ hp.le |>.trans_eq (mul_comm _ _)
  · rw [good_holes, cd, show h+5-1 = h+4 by omega, pow_add]
    have he1 : 16*(t:ℤ)*4^(h+1) = 64*((t:ℤ)*4^h) := by ring
    have he2 : 32*(t:ℤ)*4^(h+1) = 128*((t:ℤ)*4^h) := by ring
    rw [he1, he2] at tight
    have := mul_le_mul_of_nonneg_left tight (show (0:ℤ) ≤ 256*4^h by positivity)
    norm_num
    nlinarith
theorem shaped_good_free (m : ℕ) (hm : 2 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ p : ℤ → Prop, independent p → ¬ SH p m t →
      (cc (m+4) + ε) * ((32*(t:ℤ)*4^m : ℤ) : ℚ) ≤
        ((count 0 (32*(t:ℤ)*4^m) p : ℤ) : ℚ) →
      GoodFree p 4 (24*(t:ℤ)) := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (160/ε) (show (1:ℚ) < 2 by norm_num)
  have hJ' : 160 ≤ ε*(2:ℚ)^J := by
    have := (div_lt_iff₀ hε).mp hJ
    nlinarith
  have large : ∀ᶠ t : ℕ in atTop, (2:ℚ)^J/ε ≤ t :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventual_budgets m ε hε, eventually_ge_atTop (4^6),
    eventually_ge_atTop (2^J), large] with t hb big htJ htε
  intro p ind free dense
  obtain ⟨holes, _⟩ := hb p ind dense
  have tight : ∀ j ≤ m,
      3*count (16*(t:ℤ)*4^j) (32*(t:ℤ)*4^j) (gHole p) ≤ t := by
    intro j hj
    have hz : 3*(count (16*(t:ℤ)*4^j) (32*(t:ℤ)*4^j) (gHole p) : ℚ) ≤ t :=
      (holes j hj).trans (sub_le_self _ (mul_nonneg hε.le (by positivity)))
    exact_mod_cast hz
  have steps : ∀ h, 1 ≤ h → h ≤ m-1 → GoodFree p (h+4) (32*(t:ℤ)*4^h) := by
    intro h hh hhm
    apply Nat.decreasingInduction' (P := fun j => GoodFree p (j+4) (32*(t:ℤ)*4^j))
      (n := m-1) (m := h) ?_ hhm ?_
    · intro j hj hhj ih
      exact step_positive (hh.trans hhj) big (tight (j+1) (by omega)) ih
    · apply terminal_step (by omega) big (tight (m-1+1) (by omega))
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using free
  have h1 := steps 1 le_rfl (by omega)
  have hU := holes 1 (by omega)
  simp only [pow_one] at h1 hU
  rw [show 32*(t:ℤ)*4 = 128*t by ring] at h1 hU
  rw [show 16*(t:ℤ)*4 = 64*t by ring] at hU
  apply step_zero hε hJ' htJ ?_ hU h1
  simpa only [mul_comm] using (div_le_iff₀ hε).mp htε
theorem shaped_result (m : ℕ) (hm : 2 ≤ m) : ShapedTypeI m := by
  intro ε hε
  filter_upwards [shaped_good_free m hm ε hε, eventual_budgets m ε hε] with t hf hb
  intro p ind _ free dense a b c ha hb' hc ha' hb'' hc' tr ga gb gc
  exact bottom_res_typeI (hf p ind free dense) (hb p ind dense).2
    ha hb' hc ha' hb'' hc' tr ga gb gc
end OMA.AllK.RBProof
end

-- from module S4Finite
section
namespace OMA.AllK.S4Proof
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000 in
theorem finite_bound {n : ℕ} {t : ℤ} {p : ℤ → Prop}
    (ht : 4 ≤ t) (h4 : t%4=0) (hn : 32*t=n)
    (ind : independent p) (hK : CompleteCliques p) :
    count 0 (32*t) p ≤ 21*t+err n := by
  let Z := count 0 (32*t) p-21*t
  let U := count (16*t) (32*t) (gHole p)
  let O := count (16*t) (32*t) (oddHole p)
  let w := O+count (8*t) (16*t) (blank p)
  let u := count (4*t) (8*t) (oddHole p)
  let L := count 0 (8*t) p
  let S := count 0 (2*t) (fun x => p (4*x))
  let Bo := count (8*t) (16*t) (oddBlank p)
  let W := count 0 (16*t) (fun x => Good x ∧ blank p x)
  let V := count (16*t) (32*t) (occupied p)
  have hO : 0 ≤ O := count_nonneg _ _ _
  have hu : 0 ≤ u := count_nonneg _ _ _
  have hU : 0 ≤ U := count_nonneg _ _ _
  have hw : O ≤ w := by
    dsimp only [w]
    have := count_nonneg (8*t) (16*t) (blank p)
    omega
  have hW : 0 ≤ W := count_nonneg _ _ _
  have herr := err_pos n
  by_contra! small
  have hZ : err n < Z := by dsimp only [Z]; omega
  have cap := capacity (t := 16*t) (by omega) p ind
  rw [show 2*(16*t)=32*t by ring] at cap
  have gc := good_count (N := n) (l := 0) (r := 32*t) (by omega) (by omega) (by omega)
  have er : 2*((Nat.log 2 n:ℤ)+1) ≤ err n := by dsimp only [err]; omega
  rw [abs_le] at gc
  have hcap : 3*(U+W)+3*Z ≤ t+err n := by
    dsimp only [U,W,Z]
    omega
  have low : LowRule p t := weak_residue (by omega) hn hK (by
    change 3*U+3*Z ≤ t+err n
    omega) hZ
  have sb : 4*S ≤ 5*t := scaled_CT (by omega) h4 ind low
  have it := interval_budget (by omega : 0 ≤ t) p ind
  have lo := lower_budget (by omega : 0 ≤ t) p ind
  have hL : L=5*t+Z+w := by dsimp only [L,w,O,Z]; omega
  have hS : t+Z+w+u ≤ S := by change L+u ≤ 4*t+S at lo; omega
  have defect : 4*(Z+w+u) ≤ t := by omega
  have edge := even_edge (by omega) h4 ind low (by change 5*t < L; omega)
  have vhi : 2*V ≤ 2*t+3*u+4*O+4 := early_upper ht hK low edge (by
    change 4*u ≤ t
    omega)
  have cover : Bo ≤ W := by
    calc
      Bo ≤ count (8*t) (16*t) (fun x => Good x ∧ blank p x) :=
        count_mono (fun x hx _ h => ⟨goodOdd h.1 (by omega),h.2⟩)
      _ ≤ W := count_subinterval (by omega) le_rfl _
  let P := fun x : ℤ => p (4*x)
  obtain ⟨i,j,hi,ij,ijq,pe,pf,pef,jbig⟩ := reflected_edge (l := 0) (m := 2*t)
    (by omega) (by omega) P (by change 2*t+8 < 2*S; omega)
  let e := 4*i
  let f := 4*j
  have he : 0 < e := by dsimp only [e]; omega
  have hef : e < f := by dsimp only [e,f]; omega
  have hq : f ≤ 8*t := by dsimp only [f]; omega
  have hlarge : 4*t+4*(Z+w+u)-8 ≤ f := by dsimp only [f]; change S-2 ≤ j at jbig; omega
  have em : e%4=0 := by dsimp only [e]; omega
  have fm : f%4=0 := by dsimp only [f]; omega
  have hsum : p (e+f) := by change p (4*i+4*j); rw [← mul_add]; exact pef
  have ctri (x : ℤ) (hx : common p e f x) : tri p e f x := by
    obtain ⟨ho,px,pxe,pxf⟩ := hx
    dsimp only [oddZ] at ho
    exact ⟨pe,pf,px,by omega,by omega,by omega,hsum,
      by simpa only [add_comm] using pxe,by simpa only [add_comm] using pxf⟩
  have width : 6*U+12*O+err n < f := by omega
  have hh := common_upper' hn he hef hq em fm width
    (by
      intro x hl hr hx
      by_contra! early
      have h := low e f x he (by omega) (by omega) (by omega) hq early (ctri x hx)
      have := hx.1
      dsimp only [oddZ] at this
      omega)
    (by
      intro x hl hr hx y hy hyr hpg
      rw [add_zero]
      have xo := hx.1
      dsimp only [oddZ] at xo
      have yo : y%2=1 := by have := hpg.1; omega
      exact block_missing hK he (by omega) (by omega) (by omega) (ctri x hx)
        (by omega) (by omega) (by omega) (r := 2) (Or.inr (Or.inl rfl))
        (by omega) (by omega) (by omega) (by omega))
  have hv := missing_lower (n := n) (s := 0) (by omega : 0 ≤ t) (by omega) he hef
    (by omega) hq em fm (by omega) (by intro x hl hr; omega) hh
  change 12*t+0 ≤ 6*V+6*U+4*(u+O)+6*Bo+2*err n+2 at hv
  omega
end
end OMA.AllK.S4Proof
end

-- from module ASStep
section
namespace OMA.AllK.ASProof
open Finset Filter OMA.Four OMA.Residue OMA.GSrcLean
theorem step (m : ℕ) (hm : 2 ≤ m) (G : ShapedTypeI m) (C : ShapedResII m)
    (IH : ∀ j : ℕ, 1 ≤ j → j < m → RSCStrong j) : RSCStrong m := by
  intro η hη
  have IH' : ∀ j : ℕ, 1 ≤ j → j+2 ≤ m → RSCStrong j :=
    fun j hj hle => IH j hj (by omega)
  filter_upwards [G η hη, C η hη, sources m IH' η hη, eventually_gt_atTop 0]
    with t hg hc hs ht
  intro p ind supp dense
  by_contra no
  have src := hs p ind supp dense
  have res : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c →
      a ≤ 8*(t:ℤ) → b ≤ 8*(t:ℤ) → c ≤ 8*(t:ℤ) → tri p a b c → clean a b c := by
    intro a b c ha hb hc0 hat hbt hct tr
    by_cases good : Good a ∧ Good b ∧ Good c
    · exact hg p ind supp no dense a b c ha hb hc0 hat hbt hct tr good.1 good.2.1 good.2.2
    · exact hc p ind supp no dense src a b c ha hb hc0 hat hbt hct tr good
  have bound := OMA.CT.finite_reduction_density_res m t p ind res
  have tpos : (0:ℚ) < t := by exact_mod_cast ht
  have excess : 0 < η*(32*(t:ℚ)*4^m) := by positivity
  push_cast at dense bound
  nlinarith
theorem all (base : RSCStrong 1) (G : ∀ m : ℕ, 2 ≤ m → ShapedTypeI m)
    (C : ∀ m : ℕ, 2 ≤ m → ShapedResII m) : ∀ m : ℕ, 1 ≤ m → RSCStrong m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m IH =>
    intro hm
    by_cases h1 : m = 1
    · simpa [h1] using base
    · have hm2 : 2 ≤ m := by omega
      exact step m hm2 (G m hm2) (C m hm2) (fun j hj hjm => IH j hjm hj)
end OMA.AllK.ASProof
end

-- from module GSASArithmetic
section
namespace OMA.GSrcLean
theorem as_cutoff_impossible {t η o u b O W Z : ℚ}
    (ho : o ≤ 8*t) (hb : 0 ≤ b) (hW : 0 ≤ W) (hZ : 0 ≤ Z)
    (c5 : u+b+O+W+Z ≤ t/4+η*t)
    (large : 32*η*t+20 < t)
    (P : 41*t ≤ 16*t+2*o+32*(u+O)+16*W+20) : False := by
  linarith
theorem as_lower_bound {t η o y g u b O W Z E : ℚ}
    (hb : 0 ≤ b) (hW : 0 ≤ W) (hZ : 0 ≤ Z)
    (c5 : u+b+O+W+Z ≤ t/4+η*t)
    (triangle : g ≤ 18*t-6*(u+b+O+W)-6*Z+E)
    (P : 64*t-y/2+o/2-g ≤ 16*t+2*o+32*(u+O)+16*W+20) :
    47*t-52*η*t-2*E-40 ≤ y+3*o := by
  linarith
end OMA.GSrcLean
end

-- from module GSBudget
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
def holes (t h : ℕ) (p : ℤ → Prop) : ℤ :=
  count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (gHole p)
def oddHoles (t h : ℕ) (p : ℤ → Prop) : ℤ :=
  count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (oddHole p)
def fourHoles (t h : ℕ) (p : ℤ → Prop) : ℤ :=
  count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (fun x => x%8=4 ∧ ¬p x)
def oddBlanks (t h : ℕ) (p : ℤ → Prop) : ℤ :=
  count (8*(t:ℤ)*4^h) (16*(t:ℤ)*4^h) (fun x => oddZ x ∧ blank p x)
def BudgetBound (m t : ℕ) (ε : ℚ) : ℚ :=
  (t:ℚ)/3 - ε*Nh t m + (err (32*t*4^m):ℚ)/3
theorem odd_four_le_holes (t h : ℕ) (p : ℤ → Prop) :
    oddHoles t h p + fourHoles t h p ≤ holes t h p := by
  have hs := hole_parts (l := 16*(t:ℤ)*4^h) (r := 32*(t:ℤ)*4^h) (by positivity) p
  have hv : fourHoles t h p ≤ count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (posHole p) := by
    apply count_mono
    intro x hx _ hh
    have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx
    exact ⟨mod8_pos hh.1 hx0, hh.2⟩
  change oddHoles t h p + _ = holes t h p at hs
  omega
theorem hole_blank_budget (m t h : ℕ) (hh : h ≤ m) (ε : ℚ) {p : ℤ → Prop}
    (ind : independent p)
    (dense : (cc (m+4)+ε)*((32*(t:ℤ)*4^m:ℤ):ℚ) ≤ (count 0 (32*(t:ℤ)*4^m) p:ℚ)) :
    (holes t h p + oddBlanks t h p : ℚ) ≤ BudgetBound m t ε := by
  have cap := OMA.Six.budget_gen (s := 16*(t:ℤ)*4^h) (by positivity)
    (N := 32*t*4^h) (by push_cast; ring_nf; rfl) p ind
  have hb : oddBlanks t h p ≤ count 0 (16*(t:ℤ)*4^h) (fun x => Good x ∧ blank p x) := by
    calc oddBlanks t h p
        ≤ count (8*(t:ℤ)*4^h) (16*(t:ℤ)*4^h) (fun x => Good x ∧ blank p x) := by
          apply count_mono
          intro x hx _ hx'
          exact ⟨goodOdd hx'.1 (le_trans (by positivity) hx.le), hx'.2⟩
      _ ≤ _ := count_subinterval (by positivity) le_rfl _
  have he := OMA.Six.err_two_log (32*t*4^h)
  have hp : (4:ℕ)^h ≤ 4^m := Nat.pow_le_pow_right (by decide) hh
  have hem := OMA.TheoremG.err_mono (Nat.mul_le_mul_left (32*t) hp)
  rw [show 2*(16*(t:ℤ)*4^h)=32*(t:ℤ)*4^h by ring] at cap
  have cap' : 3*(holes t h p + oddBlanks t h p) + 3*count 0 (32*(t:ℤ)*4^h) p ≤
      64*(t:ℤ)*4^h + err (32*t*4^m) := by dsimp [holes]; linarith
  have capQ : 3*(holes t h p + oddBlanks t h p : ℚ) + 3*(count 0 (32*(t:ℤ)*4^h) p:ℚ) ≤
      64*(t:ℚ)*4^h + (err (32*t*4^m):ℚ) := by exact_mod_cast cap'
  have den := OMA.TheoremG.density_levels m t h hh ε ind dense
  unfold BudgetBound Nh
  linarith
theorem safe_collision_contradiction {t B r s m n O V W Oprev ell : ℚ}
    (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r) (hm : m ≤ r) (hn : n ≤ r)
    (hO : 0 ≤ O) (hV : 0 ≤ V) (hW : 0 ≤ W) (hOp : 0 ≤ Oprev)
    (budget : O+V+W ≤ B) (prev : Oprev ≤ B)
    (saving : 1 < r*(r+1)*(t/3-B))
    (length : r*(r+1)*t/3-1 ≤ ell/4-1)
    (collision : ell/4-1 ≤ m*O+n*V+s*W+s*r*Oprev) : False := by
  have hb : 0 ≤ B := le_trans hOp prev
  have h1 := mul_le_mul_of_nonneg_right hm hO
  have h2 := mul_le_mul_of_nonneg_right hn hV
  have h3 := mul_le_mul_of_nonneg_right hsr hW
  have h4 := mul_le_mul_of_nonneg_left prev (mul_nonneg hs hr.le)
  have h5 := mul_le_mul_of_nonneg_right hsr (mul_nonneg hr.le hb)
  have h6 := mul_le_mul_of_nonneg_left budget hr.le
  nlinarith
end
end OMA.GSrcLean
end

-- from module GSGeometry
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
def sourceLeft (t h : ℕ) (g : ℤ) : ℤ :=
  max (8*(t:ℤ)*4^h) (4*(t:ℤ)*4^h+g)
def sourceRight (t h : ℕ) (g q : ℤ) : ℤ :=
  min (12*(t:ℤ)*4^h) (8*(t:ℤ)*4^h+g-q)
structure SourceData (p : ℤ → Prop) (C : Finset ℤ) (g q : ℤ) : Prop where
  clique : IsClique p C
  four : ∀ c ∈ C, (4:ℤ) ∣ c
  gmem : g ∈ C
  qmem : q ∈ C
  qlt : q < g
  max : ∀ c ∈ C, c ≤ g
  second : ∀ c ∈ C, c ≠ g → c ≤ q
theorem source_length (t h : ℕ) (g q : ℤ) :
    Lc t h g q = (sourceRight t h g q : ℚ) - (sourceLeft t h g : ℚ) := by
  unfold Lc Nh sourceRight sourceLeft
  push_cast
  congr 1 <;> congr 1 <;> ring
theorem source_max_lt {t h : ℕ} {g q : ℤ} (hL : 0 < Lc t h g q) :
    (g:ℚ) < Nh t h / 4 := by
  unfold Lc at hL
  have h1 := min_le_left (3*Nh t h/8) (Nh t h/4+(g:ℚ)-(q:ℚ))
  have h2 := le_max_right (Nh t h/4) (Nh t h/8+(g:ℚ))
  linarith
theorem gsrc_data {t h : ℕ} {p : ℤ → Prop} (src : GSrc t p h) :
    ∃ C g q, C.card = h+2 ∧ SourceData p C g q ∧
      Nh t h / 32 + (4/3:ℚ)*((h:ℚ)+2)*((h:ℚ)+3)*(t:ℚ) ≤ Lc t h g q := by
  obtain ⟨C, g, q, card, cl, four, gm, qm, qg, mx, sec, len⟩ := src
  exact ⟨C, g, q, card, ⟨cl, four, gm, qm, qg, mx, sec⟩, len⟩
theorem gsrc_positive_length {t h : ℕ} {p : ℤ → Prop} (ht : 0 < t)
    {C : Finset ℤ} {g q : ℤ} (_data : SourceData p C g q)
    (len : Nh t h / 32 + (4/3:ℚ)*((h:ℚ)+2)*((h:ℚ)+3)*(t:ℚ) ≤ Lc t h g q) :
    0 < Lc t h g q := by
  have hN : 0 < Nh t h := by unfold Nh; positivity
  have hprod : 0 ≤ (4/3:ℚ)*((h:ℚ)+2)*((h:ℚ)+3)*(t:ℚ) := by positivity
  linarith
theorem source_shift_bounds {t h : ℕ} {p : ℤ → Prop} {C : Finset ℤ} {g q z d : ℤ}
    (src : SourceData p C g q)
    (hz : sourceLeft t h g < z) (hz' : z ≤ sourceRight t h g q)
    (hd : d ∈ insert 0 (C.erase g)) :
    4*(t:ℤ)*4^h < z-g+d ∧ z-g+d ≤ 8*(t:ℤ)*4^h := by
  have hl : 4*(t:ℤ)*4^h+g < z := lt_of_le_of_lt (le_max_right _ _) hz
  have hr : z ≤ 8*(t:ℤ)*4^h+g-q := le_trans hz' (min_le_right _ _)
  have hq : 0 < q := (src.clique.1 q src.qmem).1
  rcases mem_insert.mp hd with rfl | hd
  · constructor <;> linarith
  · have hdc := (mem_erase.mp hd).2
    have hdg := (mem_erase.mp hd).1
    have hp := (src.clique.1 d hdc).1
    have hmax := src.second d hdc hdg
    constructor <;> linarith
theorem low_source_length {t : ℕ} {g q : ℤ}
    (hg : 64*(t:ℤ) ≤ g) (hg' : g ≤ 96*(t:ℤ)) (hq : q ≤ 32*(t:ℤ)) :
    32*(t:ℚ) ≤ Lc t 2 g q := by
  have hgQ : 64*(t:ℚ) ≤ (g:ℚ) := by exact_mod_cast hg
  have hgQ' : (g:ℚ) ≤ 96*(t:ℚ) := by exact_mod_cast hg'
  have hqQ : (q:ℚ) ≤ 32*(t:ℚ) := by exact_mod_cast hq
  unfold Lc Nh
  norm_num
  rw [max_eq_right (by linarith : 32*(t:ℚ)*16/4 ≤ 32*t*16/8+(g:ℚ))]
  apply le_sub_iff_add_le.mpr
  apply le_min <;> linarith
end OMA.GSrcLean
end

-- from module GSSAssembly
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
structure Counterexample (m t : ℕ) (ε : ℚ) (p : ℤ → Prop) : Prop where
  ind : independent p
  support : ∀ x, p x → 0 < x ∧ x ≤ 32*(t:ℤ)*4^m
  free : ¬ OMA.AllK.SH p m t
  dense : (cc (m+4)+ε)*((32*(t:ℤ)*4^m:ℤ):ℚ) ≤ (count 0 (32*(t:ℤ)*4^m) p:ℚ)
def EventuallyFromSources (m : ℕ) (ε : ℚ) (P : ℕ → (ℤ → Prop) → Prop) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ p, Counterexample m t ε p → Sources m t p → P t p
structure PaperFamilyInputs (m : ℕ) : Prop where
  familyA : ∀ ε : ℚ, 0 < ε → EventuallyFromSources m ε FamilyA
  familyBi : ∀ ε : ℚ, 0 < ε → EventuallyFromSources m ε FamilyBi
  familyBii : ∀ ε : ℚ, 0 < ε → EventuallyFromSources m ε FamilyBii
  familyBother : ∀ ε : ℚ, 0 < ε → EventuallyFromSources m ε FamilyBother
  familyCi : ∀ ε : ℚ, 0 < ε → EventuallyFromSources m ε FamilyCi
  familyCii : ∀ ε : ℚ, 0 < ε → EventuallyFromSources m ε FamilyCii
  familyD : ∀ ε : ℚ, 0 < ε → EventuallyFromSources m ε FamilyD
theorem shaped_resII_from_inputs (m : ℕ) (inputs : PaperFamilyInputs m) : OMA.AllK.ShapedResII m := by
  intro ε hε
  filter_upwards [inputs.familyA ε hε, inputs.familyBi ε hε, inputs.familyBii ε hε,
    inputs.familyBother ε hε, inputs.familyCi ε hε, inputs.familyCii ε hε, inputs.familyD ε hε]
    with t hA hBi hBii hBo hCi hCii hD
  intro p ind supp free dense src a b c ha hb hc ha' hb' hc' tr ng
  have ctx : Counterexample m t ε p := ⟨ind,supp,free,dense⟩
  exact bottom_resII_of_families (hA p ctx src) (hBi p ctx src) (hBii p ctx src)
    (hBo p ctx src) (hCi p ctx src) (hCii p ctx src) (hD p ctx src)
    a b c ⟨ha,hb,hc,ha',hb',hc',tr⟩ ng
end OMA.GSrcLean.Shaped
end

-- from module RBCount
section
namespace OMA.AllK.RBProof
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
theorem count_affine (l r b : ℤ) (hb0 : 0 ≤ b) (hb4 : b < 4) (P : ℤ → Prop) :
    count l r (fun z => z%4 = b ∧ P z) =
      count ((l-b)/4) ((r-b)/4) (fun u => P (4*u+b)) := by
  have hs := count_shift (l-b) (r-b) b (fun z => z%4=b ∧ P z)
  have he : (fun z => (z+b)%4=b ∧ P (z+b)) =
      (fun z => z%4=0 ∧ P (z+b)) := by
    funext z
    apply propext
    have : (z+b)%4=b ↔ z%4=0 := by omega
    rw [this]
  rw [show l-b+b=l by ring, show r-b+b=r by ring, he] at hs
  rw [← hs, count_dilate _ _ 4 (by norm_num)]
theorem residue_charge {t b K : ℤ} {D : Finset ℤ} {p : ℤ → Prop}
    (hD : ∀ d ∈ D, 0 ≤ d ∧ d ≤ 32*t)
    (multiplicity : ∀ r, ((D.filter (fun d => d%4=r)).card : ℤ) ≤ K)
    (bl : ∀ y, 64*t < y → y ≤ 96*t → ¬ ∀ d ∈ D, p (y+d)) :
    count (64*t) (96*t) (fun y => y%4=b ∧ ∀ d ∈ D, Good (y+d)) ≤
      K * count (64*t) (128*t) (gHole p) := by
  classical
  calc
    count (64*t) (96*t) (fun y => y%4=b ∧ ∀ d ∈ D, Good (y+d))
      ≤ ∑ d ∈ D, count (64*t) (96*t) (fun y => y%4=b ∧ gHole p (y+d)) := by
        simp only [count, mass]
        rw [Finset.sum_comm]
        apply sum_le_sum
        intro y hy
        rw [mem_Ioc] at hy
        by_cases hY : y%4=b ∧ ∀ d ∈ D, Good (y+d)
        · obtain ⟨d, hd, hnp⟩ : ∃ d ∈ D, ¬p (y+d) := by
            by_contra hc
            push Not at hc
            exact bl y hy.1 hy.2 hc
          rw [bit1 hY]
          calc (1:ℤ) = bit (y%4=b ∧ gHole p (y+d)) := (bit1 ⟨hY.1, hY.2 d hd, hnp⟩).symm
            _ ≤ ∑ d ∈ D, bit (y%4=b ∧ gHole p (y+d)) :=
              single_le_sum (fun d _ => nonneg_bit _) hd
        · rw [bit0 hY]
          exact sum_nonneg (fun d _ => nonneg_bit _)
    _ ≤ ∑ d ∈ D, count (64*t) (128*t) (fun x => (x-d)%4=b ∧ gHole p x) := by
        apply sum_le_sum
        intro d hd
        have he : count (64*t) (96*t) (fun y => y%4=b ∧ gHole p (y+d)) =
            count (64*t+d) (96*t+d) (fun x => (x-d)%4=b ∧ gHole p x) := by
          rw [← count_shift]
          simp only [add_sub_cancel_right]
        rw [he]
        exact count_subinterval (by linarith [(hD d hd).1]) (by linarith [(hD d hd).2]) _
    _ ≤ K * count (64*t) (128*t) (gHole p) := by
        simp only [count, mass]
        rw [Finset.sum_comm, mul_sum]
        apply sum_le_sum
        intro x _
        by_cases hg : gHole p x
        · rw [bit1 hg, mul_one]
          have he : ∑ d ∈ D, bit ((x-d)%4=b ∧ gHole p x) =
              ((D.filter (fun d => (x-d)%4=b)).card : ℤ) := by
            calc
              _ = ∑ d ∈ D, (if (x-d)%4=b then (1:ℤ) else 0) := by
                apply sum_congr rfl
                intro d _
                rw [show ((x-d)%4=b ∧ gHole p x) ↔ (x-d)%4=b from and_iff_left hg]
                by_cases he : (x-d)%4=b <;> simp [bit, he]
              _ = _ := by rw [sum_boole]
          rw [he]
          calc ((D.filter (fun d => (x-d)%4=b)).card : ℤ)
              ≤ ((D.filter (fun d => d%4=(x-b)%4)).card : ℤ) := by
                apply Nat.cast_le.mpr
                apply card_le_card
                intro d hd
                obtain ⟨hd, he⟩ := mem_filter.mp hd
                exact mem_filter.mpr ⟨hd, by omega⟩
            _ ≤ K := multiplicity _
        · simp [bit, hg]
noncomputable def divided (D : Finset ℤ) (b : ℤ) :=
  (D.filter (fun d => (b+d)%4=0)).image (fun d => (b+d)/4)
theorem divided_card (D : Finset ℤ) (b : ℤ) :
    (divided D b).card ≤ (D.filter (fun d => (b+d)%4=0)).card := card_image_le
theorem evenV_four {u : ℤ} (hu : evenV u) : evenV (4*u) := by
  obtain ⟨i, v, hv, rfl⟩ := hu
  exact ⟨i+1, v, hv, by ring⟩
theorem divided_good {t b : ℤ} {D : Finset ℤ}
    (hD : ∀ d ∈ D, 0 ≤ d ∧ d ≤ 32*t)
    (avoid : ∀ d ∈ D, (b+d)%4 ≠ 2)
    {u : ℤ} (hy : 64*t < 4*u+b) (ht : 0 ≤ t)
    (hall : ∀ e ∈ divided D b, evenV (u+e)) :
    ∀ d ∈ D, Good (4*u+b+d) := by
  intro d hd
  apply (good_iff_evenV (by linarith [(hD d hd).1])).mpr
  by_cases he : (b+d)%4=0
  · have hm : (b+d)/4 ∈ divided D b := mem_image.mpr ⟨d, mem_filter.mpr ⟨hd, he⟩, rfl⟩
    have hh := evenV_four (hall _ hm)
    convert hh using 1
    omega
  · exact evenV_odd (by have := avoid d hd; omega)
end OMA.AllK.RBProof
end

-- from module RBResidues
section
namespace OMA.AllK.RBProof
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable def fiber (D : Finset ℤ) (r : ℤ) := D.filter (fun d => d % 4 = r)
theorem fiber_insert_card (D : Finset ℤ) (a r : ℤ) (ha : a ∉ D) :
    (fiber (insert a D) r).card = (fiber D r).card + if a%4=r then 1 else 0 := by
  classical
  simp only [fiber, filter_insert]
  split_ifs <;> simp [ha]
theorem fiber_partition (D : Finset ℤ) :
    (fiber D 0).card + (fiber D 1).card + (fiber D 2).card + (fiber D 3).card = D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [fiber]
  | @insert a D ha ih =>
    have hr0 : 0 ≤ a % 4 := Int.emod_nonneg _ (by norm_num)
    have hr4 : a % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
    simp only [fiber_insert_card D a _ ha, card_insert_of_notMem ha]
    interval_cases hr : a % 4 <;> norm_num [hr] <;> omega
theorem fiber_bound {D : Finset ℤ}
    (h0 : (fiber D 0).card ≤ 3) (h1 : (fiber D 1).card ≤ 3)
    (h2 : (fiber D 2).card ≤ 3) (h3 : (fiber D 3).card ≤ 3) :
    ∀ r, (fiber D r).card ≤ 3 := by
  intro r
  by_cases hr : 0 ≤ r ∧ r < 4
  · obtain ⟨hr0, hr4⟩ := hr
    interval_cases r <;> assumption
  · have he : fiber D r = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro d _ hd
      have := Int.emod_nonneg d (by norm_num : (4:ℤ) ≠ 0)
      have := Int.emod_lt_of_pos d (by norm_num : (0:ℤ) < 4)
      omega
    rw [he]; simp
theorem select_residue {D : Finset ℤ} (hc : D.card = 5) (hz : (0:ℤ) ∈ D)
    (missing : (fiber D 1).card = 0 ∨ (fiber D 2).card = 0 ∨ (fiber D 3).card = 0) :
    ∃ b : ℤ, 0 ≤ b ∧ b < 4 ∧ (∀ d ∈ D, (b+d)%4 ≠ 2) ∧
      (D.filter (fun d => (b+d)%4 = 0)).card ≤ 3 ∧
      ((D.filter (fun d => (b+d)%4 = 0)).card ≤ 2 ∨ ∀ r, (fiber D r).card ≤ 3) := by
  classical
  have sum := fiber_partition D
  have nz : 1 ≤ (fiber D 0).card := by
    apply card_pos.mpr
    exact ⟨0, mem_filter.mpr ⟨hz, by norm_num⟩⟩
  have choices :
      ((fiber D 2).card = 0 ∧ (fiber D 0).card ≤ 3 ∧
        ((fiber D 0).card ≤ 2 ∨ ((fiber D 0).card ≤ 3 ∧ (fiber D 1).card ≤ 3 ∧
          (fiber D 2).card ≤ 3 ∧ (fiber D 3).card ≤ 3))) ∨
      ((fiber D 1).card = 0 ∧ (fiber D 3).card ≤ 3 ∧
        ((fiber D 3).card ≤ 2 ∨ ((fiber D 0).card ≤ 3 ∧ (fiber D 1).card ≤ 3 ∧
          (fiber D 2).card ≤ 3 ∧ (fiber D 3).card ≤ 3))) ∨
      ((fiber D 3).card = 0 ∧ (fiber D 1).card ≤ 3 ∧
        ((fiber D 1).card ≤ 2 ∨ ((fiber D 0).card ≤ 3 ∧ (fiber D 1).card ≤ 3 ∧
          (fiber D 2).card ≤ 3 ∧ (fiber D 3).card ≤ 3))) := by omega
  have absent (r : ℤ) (hr : (fiber D r).card = 0) : ∀ d ∈ D, d%4 ≠ r := by
    intro d hd he
    have hmem : d ∈ fiber D r := mem_filter.mpr ⟨hd, he⟩
    rw [card_eq_zero.mp hr] at hmem
    simp at hmem
  rcases choices with ⟨ha, hc, hbound⟩ | ⟨ha, hc, hbound⟩ | ⟨ha, hc, hbound⟩
  · refine ⟨0, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · simpa using absent 2 ha
    · simpa [fiber] using hc
    · rcases hbound with hs | ⟨h0,h1,h2,h3⟩
      · exact Or.inl (by simpa [fiber] using hs)
      · exact Or.inr (fiber_bound h0 h1 h2 h3)
  · have he : D.filter (fun d => (1+d)%4 = 0) = fiber D 3 := by
      apply filter_congr; intro d _; omega
    refine ⟨1, by norm_num, by norm_num, ?_, by rwa [he], ?_⟩
    · intro d hd; have := absent 1 ha d hd; omega
    · rw [he]
      exact hbound.imp id (fun ⟨h0,h1,h2,h3⟩ => fiber_bound h0 h1 h2 h3)
  · have he : D.filter (fun d => (3+d)%4 = 0) = fiber D 1 := by
      apply filter_congr; intro d _; omega
    refine ⟨3, by norm_num, by norm_num, ?_, by rwa [he], ?_⟩
    · intro d hd; have := absent 3 ha d hd; omega
    · rw [he]
      exact hbound.imp id (fun ⟨h0,h1,h2,h3⟩ => fiber_bound h0 h1 h2 h3)
theorem missing_of_live {Q : Finset ℤ} (live : ¬ Complete4 Q) :
    (fiber (insert 0 Q) 1).card = 0 ∨ (fiber (insert 0 Q) 2).card = 0 ∨
      (fiber (insert 0 Q) 3).card = 0 := by
  classical
  by_contra h
  push Not at h
  apply live
  have aux (r : ℤ) (hr : r ≠ 0) (hc : (fiber (insert 0 Q) r).card ≠ 0) :
      ∃ a ∈ Q, a%4 = r := by
    obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
    obtain ⟨ha, har⟩ := mem_filter.mp ha
    rcases mem_insert.mp ha with rfl | ha
    · norm_num at har; exact (hr har.symm).elim
    · exact ⟨a, ha, har⟩
  exact ⟨aux 1 (by norm_num) h.1, aux 2 (by norm_num) h.2.1, aux 3 (by norm_num) h.2.2⟩
end OMA.AllK.RBProof
end

-- from module S4Main
section
namespace OMA.AllK
open Finset Filter OMA.Four OMA.Residue
theorem s4_mod4 (n : ℕ) (h128 : 128 ∣ n) (p : ℤ → Prop) (ind : independent p)
    (supp : ∀ x, p x → 0 < x ∧ x ≤ (n:ℤ))
    (hK : ∀ K : Finset ℤ, K.card = 4 → IsClique p K → Complete4 K) :
    32 * count 0 (n:ℤ) p ≤ 21 * (n:ℤ) + 32 * err n := by
  obtain ⟨q,rfl⟩ := h128
  by_cases hq : q=0
  · subst q
    simp only [Nat.mul_zero,Nat.cast_zero]
    have h := count_length (show (0:ℤ) ≤ 0 by omega) p
    have he := err_pos 0
    omega
  · have hn : 32*(4*(q:ℤ)) = (128*q:ℕ) := by push_cast; ring
    have h := S4Proof.finite_bound (n := 128*q) (t := 4*(q:ℤ))
      (by omega) (by omega) hn ind hK
    rw [hn] at h
    push_cast at h ⊢
    omega
theorem s4_bound_all : S4Bound := by
  exact S4Proof.round_bound s4_mod4
end OMA.AllK
end

-- from module ASOfficial
section
namespace OMA.AllK.ASProof
open Finset Filter Asymptotics OMA.Four OMA.Residue
theorem official (S4 : S4Bound) (base : RSCStrong 1)
    (G : ∀ m : ℕ, 2 ≤ m → ShapedTypeI m) (C : ∀ m : ℕ, 2 ≤ m → ShapedResII m) :
    type_of% @Erdos865.erdos_865.variants.sos := by
  apply OMA.R_Erdos865_erdos_865_variants_sos_R1.main
  · refine ⟨7, by norm_num, Filter.Eventually.of_forall ?_⟩
    intro N A hA hcard
    exact OMA.Cipollini.atThreshold N A hA hcard
  · intro k hk ε hε
    have df : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
        A ⊆ Icc 1 N → (∀ x ∈ A, 2*x ∉ A) →
        ((cc k:ℝ)+δ)*N ≤ A.card → NatClique A k := by
      by_cases h4 : k = 4
      · subst k
        exact plain_four S4
      · have hm : 1 ≤ k-4 := by omega
        have he : k-4+4 = k := by omega
        intro δ hδ
        have h := plain_from_rsc (k-4) (all base G C (k-4) hm) δ hδ
        rwa [he] at h
    have forcing := forcing_of_double_free k df ε hε
    rw [cc_official k (by omega)] at forcing
    exact forcing
end OMA.AllK.ASProof
end

-- from module GSCollision
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
theorem count_charge_finset {D : Finset ℤ} {l r L R : ℤ}
    {P H : ℤ → Prop} {shift : ℤ → ℤ}
    (bounds : ∀ d ∈ D, L ≤ l+shift d ∧ r+shift d ≤ R)
    (cover : ∀ y, l < y → y ≤ r → P y → ∃ d ∈ D, H (y+shift d)) :
    count l r P ≤ (D.card:ℤ)*count L R H := by
  calc count l r P ≤ ∑ d ∈ D, count l r (fun y => H (y+shift d)) := by
        simp only [count, mass]
        rw [Finset.sum_comm]
        apply sum_le_sum
        intro y hy
        rw [mem_Ioc] at hy
        by_cases hp : P y
        · obtain ⟨d, hd, hH⟩ := cover y hy.1 hy.2 hp
          rw [bit1 hp]
          calc (1:ℤ) = bit (H (y+shift d)) := (bit1 hH).symm
            _ ≤ ∑ d ∈ D, bit (H (y+shift d)) :=
              single_le_sum (fun d _ => nonneg_bit _) hd
        · rw [bit0 hp]
          exact sum_nonneg (fun d _ => nonneg_bit _)
    _ ≤ ∑ _d ∈ D, count L R H := by
        apply sum_le_sum
        intro d hd
        rw [count_shift]
        exact count_subinterval (bounds d hd).1 (bounds d hd).2 H
    _ = _ := by rw [sum_const, nsmul_eq_mul]
structure RelationClass (D S : Finset ℤ) (κ : ℤ) : Prop where
  subset : S ⊆ D
  bad : ∀ d ∈ D, d ∈ S ↔ (κ+d)%4=2
  good : ∀ d ∈ D, d ∉ S → (κ+d)%2=1 ∨ (κ+d)%8=4
theorem collision_missing_position {p : ℤ → Prop} {D S : Finset ℤ} {κ z : ℤ}
    (rel : RelationClass D S κ) (hz : z%8=κ%8)
    (blocked : ¬ ∀ d ∈ D, p (z+d)) :
    (∃ d ∈ D, d ∉ S ∧ (z+d)%2=1 ∧ ¬p (z+d)) ∨
    (∃ d ∈ D, d ∉ S ∧ (z+d)%8=4 ∧ ¬p (z+d)) ∨
    (∃ d ∈ S, ((z+d)/2)%2=1 ∧
      (blank p ((z+d)/2) ∨ p ((z+d)/2))) := by
  obtain ⟨d, hd, hp⟩ : ∃ d ∈ D, ¬p (z+d) := by simpa using blocked
  by_cases hS : d ∈ S
  · right; right
    have hbad := (rel.bad d hd).mp hS
    have heq : z+d = 2*((z+d)/2) := by omega
    refine ⟨d, hS, by omega, ?_⟩
    by_cases hhalf : p ((z+d)/2)
    · exact Or.inr hhalf
    · exact Or.inl ⟨hhalf, by rwa [← heq]⟩
  · rcases rel.good d hd hS with ho | hv
    · left; exact ⟨d, hd, hS, by omega, hp⟩
    · right; left; exact ⟨d, hd, hS, by omega, hp⟩
end OMA.GSrcLean
end

-- from module GSLowSource
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
theorem independent_four {p : ℤ → Prop} (ind : independent p) :
    independent (fun x => p (4*x)) := by
  intro x hx px px2
  exact ind (4*x) (by omega) px (by convert px2 using 1 <;> ring)
theorem ct_completed_triangle {t : ℕ} {f : ℤ → Prop} (ind : independent f)
    (dense : 21*(t:ℤ) < count 0 (32*(t:ℤ)) f)
    (tight : 96*count (16*(t:ℤ)) (32*(t:ℤ)) (gHole f)+100*err (32*t) < 32*t) :
    ∃ a b c v : ℤ, BottomTriangle t f a b c ∧ 16*(t:ℤ) < v ∧ v ≤ 24*(t:ℤ) ∧
      IsClique f (insert v {a,b,c}) := by
  have witness : ∃ a b c : ℤ, BottomTriangle t f a b c ∧ ¬clean a b c := by
    by_contra no
    push Not at no
    have res : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c →
        a ≤ 8*(t:ℤ) → b ≤ 8*(t:ℤ) → c ≤ 8*(t:ℤ) → tri f a b c → clean a b c := by
      intro a b c ha hb hc ha' hb' hc' tr
      exact no a b c ⟨ha, hb, hc, ha', hb', hc', tr⟩
    exact (not_lt_of_ge (OMA.CT.lemmaR t f ind res).2) dense
  obtain ⟨a,b,c,tr,nc⟩ := witness
  have completion : ∃ v : ℤ, 16*(t:ℤ) < v ∧ v ≤ 24*(t:ℤ) ∧
      f v ∧ f (v+a) ∧ f (v+b) ∧ f (v+c) := by
    by_contra no
    push Not at no
    apply nc
    apply residue_rule (n := 32*t) (by positivity) (by push_cast; rfl)
      ⟨tr.apos.le, tr.ale⟩ ⟨tr.bpos.le, tr.ble⟩ ⟨tr.cpos.le, tr.cle⟩ ?_ tight
    intro v hv hv' hall
    simp only [add_zero] at hall
    exact no v hv hv' hall.1 hall.2.1 hall.2.2.1 hall.2.2.2
  obtain ⟨v,hv,hv',pv,pva,pvb,pvc⟩ := completion
  refine ⟨a,b,c,v,tr,hv,hv',?_⟩
  apply OMA.TheoremG.clique_insert (OMA.TheoremG.triangle_is_clique tr.apos tr.bpos tr.cpos tr.triangle)
    (lt_of_le_of_lt (by positivity) hv)
  intro d hd
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · simpa using pv
  · exact pva
  · exact pvb
  · exact pvc
theorem clique_four_image {p : ℤ → Prop} {Q : Finset ℤ}
    (cl : IsClique (fun x => p (4*x)) Q) :
    IsClique p (Q.image (fun x => 4*x)) := by
  constructor
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨by have := (cl.1 x hx).1; omega, (cl.1 x hx).2⟩
  · intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have hxy : x ≠ y := fun h => hab (by rw [h])
    have hp := cl.2 x hx y hy hxy
    change p (4*(x+y)) at hp
    convert hp using 1 <;> ring
def LowSource (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∃ C : Finset ℤ, ∃ g q : ℤ, C.card=4 ∧ SourceData p C g q ∧
    q ≤ 32*(t:ℤ) ∧ 64*(t:ℤ) < g ∧ g ≤ 96*(t:ℤ) ∧ 32*(t:ℚ) ≤ Lc t 2 g q
theorem low_source_of_completion {t : ℕ} {p : ℤ → Prop} {a b c v : ℤ}
    (tr : BottomTriangle t (fun x => p (4*x)) a b c)
    (hv : 16*(t:ℤ) < v) (hv' : v ≤ 24*(t:ℤ))
    (cl : IsClique (fun x => p (4*x)) (insert v {a,b,c})) : LowSource t p := by
  let Q : Finset ℤ := {a,b,c}
  let C := (insert v Q).image (fun x => 4*x)
  let q := max a (max b c)
  have qmem : q ∈ Q := by
    dsimp [q, Q]
    rcases le_total a (max b c) with ha | ha
    · rw [max_eq_right ha]
      rcases le_total b c with hb | hb
      · simp [max_eq_right hb]
      · simp [max_eq_left hb]
    · simp [max_eq_left ha]
  have qbound : q ≤ 8*(t:ℤ) := max_le tr.ale (max_le tr.ble tr.cle)
  have mx : ∀ x ∈ Q, x ≤ q := by
    intro x hx
    simp only [Q, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have qv : q < v := by
    have ht : (0:ℤ) ≤ t := by positivity
    omega
  have vn : v ∉ Q := fun h => (not_lt_of_ge (mx v h)) qv
  have cardQ : Q.card=3 := by
    obtain ⟨_,_,_,hab,hac,hbc,_⟩ := tr.triangle
    simp [Q,hab,hac,hbc]
  have inj : Function.Injective (fun x : ℤ => 4*x) := by
    intro x y he
    dsimp only at he
    omega
  have cardC : C.card=4 := by
    rw [card_image_of_injective _ inj, card_insert_of_notMem vn, cardQ]
  have data : SourceData p C (4*v) (4*q) := by
    refine ⟨clique_four_image cl, ?_, ?_, ?_, by omega, ?_, ?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact dvd_mul_right 4 y
    · exact mem_image.mpr ⟨v,mem_insert_self _ _,rfl⟩
    · exact mem_image.mpr ⟨q,mem_insert_of_mem qmem,rfl⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rcases mem_insert.mp hy with rfl | hy
      · rfl
      · have := mx y hy; omega
    · intro x hx ne
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have hy' : y ∈ Q := (mem_insert.mp hy).resolve_left (by intro he; subst y; exact ne rfl)
      have := mx y hy'
      omega
  refine ⟨C,4*v,4*q,cardC,data,by omega,by omega,by omega,?_⟩
  exact low_source_length (by omega) (by omega) (by omega)
end OMA.GSrcLean
end

-- from module GSOneOdd
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
theorem one_odd_window_growth (h : ℕ) (hh : 1 ≤ h) :
    2*(h+3) ≤ 4*4^h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    rw [pow_succ]
    nlinarith
end OMA.GSrcLean
end

-- from module RBExtend
section
namespace OMA.AllK.RBProof
open Finset Filter OMA.Four OMA.Residue OMA.TheoremG
open scoped Classical
theorem proposal_lower {t : ℕ} (ht : 10000 ≤ t) {D : Finset ℤ} {b : ℤ}
    (hb0 : 0 ≤ b) (hb4 : b < 4)
    (hD : ∀ d ∈ D, 0 ≤ d ∧ d ≤ 32*(t:ℤ))
    (avoid : ∀ d ∈ D, (b+d)%4 ≠ 2)
    (hc : (D.filter (fun d => (b+d)%4=0)).card ≤ 3) :
    (t:ℤ) < count (64*(t:ℤ)) (96*(t:ℤ)) (fun y => y%4=b ∧ ∀ d ∈ D, Good (y+d)) ∧
    ((D.filter (fun d => (b+d)%4=0)).card ≤ 2 →
      2*(t:ℤ) < count (64*(t:ℤ)) (96*(t:ℤ)) (fun y => y%4=b ∧ ∀ d ∈ D, Good (y+d))) := by
  let A := divided D b
  let l := (64*(t:ℤ)-b)/4
  let r := (96*(t:ℤ)-b)/4
  have hlen : r-l = 8*(t:ℤ) := by dsimp [r,l]; omega
  have hcA : A.card ≤ 3 := (divided_card D b).trans hc
  have cert := small_certificates A hcA
  have ct := count_certified A 12 (l := l) (r := r)
  rw [hlen] at ct
  norm_num only [Nat.reducePow, Int.reducePow] at ct
  have mono : count l r (fun u => ∀ e ∈ A, evenV (u+e)) ≤
      count (64*(t:ℤ)) (96*(t:ℤ)) (fun y => y%4=b ∧ ∀ d ∈ D, Good (y+d)) := by
    rw [count_affine _ _ b hb0 hb4]
    apply count_mono
    intro u hu _ hall
    exact divided_good hD avoid (by dsimp [l] at hu; omega) (by positivity) hall
  have hz : (10000:ℤ) ≤ t := by exact_mod_cast ht
  have hp : 0 ≤ 8*(t:ℤ)-8192 := by omega
  constructor
  · have hh := mul_le_mul_of_nonneg_right cert.1 hp
    nlinarith
  · intro hc2
    have hh := mul_le_mul_of_nonneg_right (cert.2 ((divided_card D b).trans hc2)) hp
    nlinarith
theorem live_four_result :
    ∀ᶠ t : ℕ in atTop, ∀ p : ℤ → Prop,
      3 * count (64*(t:ℤ)) (128*(t:ℤ)) (gHole p) ≤ (t:ℤ) →
      ∀ Q : Finset ℤ, Q.card = 4 → IsClique p Q → (∀ q ∈ Q, q ≤ 32*(t:ℤ)) → ¬ Complete4 Q →
        ∃ z : ℤ, 64*(t:ℤ) < z ∧ z ≤ 96*(t:ℤ) ∧ ∀ d ∈ insert 0 Q, p (z + d) ∧ Good (z + d) := by
  classical
  filter_upwards [eventually_ge_atTop 10000] with t ht
  intro p tight Q card cl low live
  by_contra h
  have bl : ∀ z, 64*(t:ℤ) < z → z ≤ 96*(t:ℤ) →
      ¬ ∀ d ∈ insert 0 Q, p (z+d) ∧ Good (z+d) := by
    intro z hz hz' hall
    exact h ⟨z,hz,hz',hall⟩
  have cd : (insert 0 Q).card = 5 := by rw [card_insert_zero cl, card]
  have hD : ∀ d ∈ insert 0 Q, 0 ≤ d ∧ d ≤ 32*(t:ℤ) := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨(cl.1 d hd).1.le, low d hd⟩
  obtain ⟨b,hb0,hb4,avoid,hc,choice⟩ :=
    select_residue cd (mem_insert_self _ _) (missing_of_live live)
  have lower := proposal_lower ht hb0 hb4 hD avoid hc
  rcases choice with small | mult
  · have multiplicity : ∀ r, (((insert 0 Q).filter (fun d => d%4=r)).card : ℤ) ≤ 5 := by
      intro r
      exact_mod_cast (card_filter_le (insert 0 Q) (fun d => d%4=r)).trans_eq cd
    have upper := residue_charge (b := b) (p := fun x => p x ∧ Good x) hD multiplicity bl
    rw [good_holes] at upper
    have := lower.2 small
    linarith
  · have multiplicity : ∀ r, (((insert 0 Q).filter (fun d => d%4=r)).card : ℤ) ≤ 3 := by
      intro r
      exact_mod_cast mult r
    have upper := residue_charge (b := b) (p := fun x => p x ∧ Good x) hD multiplicity bl
    rw [good_holes] at upper
    linarith [lower.1]
end OMA.AllK.RBProof
end

-- from module ASMain
section
namespace OMA.AllK
open Finset Filter Asymptotics OMA.Four OMA.Residue OMA.GSrcLean
theorem erdos_865_sos_all_of (S4 : S4Bound) (base : RSCStrong 1)
    (G : ∀ m : ℕ, 2 ≤ m → ShapedTypeI m) (C : ∀ m : ℕ, 2 ≤ m → ShapedResII m) :
    type_of% @Erdos865.erdos_865.variants.sos := by
  exact ASProof.official S4 base G C
end OMA.AllK
end

-- from module GSCharge
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
theorem count_exists_le_sum {D : Finset ℤ} {l r : ℤ} {H : ℤ → ℤ → Prop} :
    count l r (fun y => ∃ d ∈ D, H d y) ≤ ∑ d ∈ D, count l r (H d) := by
  simp only [count, mass]
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro y hy
  by_cases hh : ∃ d ∈ D, H d y
  · rw [bit1 hh]
    obtain ⟨d, hd, hh'⟩ := hh
    calc (1:ℤ) = bit (H d y) := (bit1 hh').symm
      _ ≤ ∑ d ∈ D, bit (H d y) := single_le_sum (fun d _ => nonneg_bit _) hd
  · rw [bit0 hh]
    exact sum_nonneg (fun d _ => nonneg_bit _)
theorem count_class_shift {l r L R d κ : ℤ} {H : ℤ → Prop}
    (low : L ≤ l+d) (high : r+d ≤ R) :
    count l r (fun y => y%8=κ%8 ∧ H (y+d)) ≤
      count L R (fun x => x%8=(κ+d)%8 ∧ H x) := by
  have he : count l r (fun y => y%8=κ%8 ∧ H (y+d)) =
      count l r (fun y => (fun x => x%8=(κ+d)%8 ∧ H x) (y+d)) := by
    apply count_eq
    intro y _ _
    constructor <;> rintro ⟨h, hp⟩ <;> exact ⟨by omega, hp⟩
  rw [he, count_shift l r d (fun x => x%8=(κ+d)%8 ∧ H x)]
  exact count_subinterval low high _
theorem sum_class_holes_le {D : Finset ℤ} {L R κ : ℤ} {H : ℤ → Prop} {m : ℕ}
    (multiplicity : ∀ v : ℤ, (D.filter (fun d => (κ+d)%8=v)).card ≤ m) :
    (∑ d ∈ D, count L R (fun x => x%8=(κ+d)%8 ∧ H x)) ≤ (m:ℤ)*count L R H := by
  simp only [count, mass]
  rw [Finset.sum_comm, mul_sum]
  apply sum_le_sum
  intro x hx
  by_cases hp : H x
  · have he : (∑ d ∈ D, bit (x%8=(κ+d)%8 ∧ H x)) =
        ((D.filter (fun d => (κ+d)%8=x%8)).card:ℤ) := by
      simp only [bit, hp, and_true]
      rw [← sum_boole]
      apply sum_congr rfl
      intro d hd
      by_cases hc : x%8=(κ+d)%8 <;> simp [hc, eq_comm]
    rw [he, bit1 hp, mul_one]
    exact_mod_cast multiplicity (x%8)
  · simp [bit, hp]
theorem count_half_le {l r a b d κ : ℤ} {H : ℤ → Prop}
    (bad : (κ+d)%4=2) (low : 2*a ≤ l+d) (high : r+d ≤ 2*b) :
    count l r (fun z => z%8=κ%8 ∧ H ((z+d)/2)) ≤
      count a b (fun x => oddZ x ∧ H x) := by
  have hc : count l r (fun z => z%8=κ%8 ∧ H ((z+d)/2)) ≤
      count l r (fun z => (z+d)%2=0 ∧ (oddZ ((z+d)/2) ∧ H ((z+d)/2))) := by
    apply count_mono
    intro z _ _ hz
    exact ⟨by omega, by dsimp [oddZ]; omega, hz.2⟩
  have he : count l r (fun z => (z+d)%2=0 ∧ (oddZ ((z+d)/2) ∧ H ((z+d)/2))) =
      count ((l+d)/2) ((r+d)/2) (fun x => oddZ x ∧ H x) := by
    rw [count_shift l r d (fun x => x%2=0 ∧ (oddZ (x/2) ∧ H (x/2))),
      count_dilate _ _ 2 (by decide)]
    apply count_eq
    intro x _ _
    simp
  rw [he] at hc
  exact hc.trans (count_subinterval (by omega) (by omega) _)
end OMA.GSrcLean
end

-- from module K6Level
section
namespace OMA.Six
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
def blocked5c (l r κ : ℤ) (p : ℤ → Prop) (a b c d e : ℤ) :=
  ∀ y, l < y → y ≤ r → y%8 = κ → ¬(p (y+a) ∧ p (y+b) ∧ p (y+c) ∧ p (y+d) ∧ p (y+e))
theorem forced_translates6 {t o o' e1 e2 R κ : ℤ} {p : ℤ → Prop}
    (ho : 0 ≤ o ∧ o ≤ R) (ho' : 0 ≤ o' ∧ o' ≤ R) (he1 : 0 ≤ e1 ∧ e1 ≤ R) (he2 : 0 ≤ e2 ∧ e2 ≤ R)
    (e1m : e1%2=0 ∧ e1%8≠0) (e2m : e2%2=0) (hκ : κ%2=1) (hκ' : (κ+o')%8=4) (κr : 0 ≤ κ ∧ κ < 8)
    (bl : blocked5c (64*t) (128*t-R) κ p 0 o o' e1 e2) :
    count (64*t) (128*t-R) (fun y => y%8=κ ∧ p (y+o)) ≤
      2*count (64*t) (128*t) (oddHole p) + count (64*t) (128*t) (fun x => x%8=4 ∧ ¬p x) := by
  have cov := count_cover4 (l := 64*t) (r := 128*t-R) (s := fun y => y%8=κ ∧ p (y+o))
    (p := fun y => (fun x => (x-0)%8=κ ∧ ¬p x) (y+0))
    (q := fun y => (fun x => (x-e1)%8=κ ∧ ¬p x) (y+e1))
    (v := fun y => (fun x => (x-e2)%8=κ ∧ ¬p x) (y+e2))
    (w := fun y => (fun x => (x-o')%8=κ ∧ ¬p x) (y+o')) (by
      intro y hl hr ⟨hm,hpo⟩
      have hb := bl y hl hr hm
      simp only [add_zero, add_sub_cancel_right, sub_zero] at hb ⊢
      by_contra! hc
      exact hb ⟨hc.1 hm,hpo,hc.2.2.2 hm,hc.2.1 hm,hc.2.2.1 hm⟩)
  have s0 := shift_hole_le (l := 64*t) (r := 128*t-R) (d := 0) (L := 64*t) (R := 128*t)
    (q := fun x => (x-0)%8=κ ∧ ¬p x) (by omega) (by omega)
  have s1 := shift_hole_le (l := 64*t) (r := 128*t-R) (d := e1) (L := 64*t) (R := 128*t)
    (q := fun x => (x-e1)%8=κ ∧ ¬p x) (by omega) (by omega)
  have s2 := shift_hole_le (l := 64*t) (r := 128*t-R) (d := e2) (L := 64*t) (R := 128*t)
    (q := fun x => (x-e2)%8=κ ∧ ¬p x) (by omega) (by omega)
  have s3 := shift_hole_le (l := 64*t) (r := 128*t-R) (d := o') (L := 64*t) (R := 128*t)
    (q := fun x => (x-o')%8=κ ∧ ¬p x) (by omega) (by omega)
  have m3 : count (64*t) (128*t) (fun x => (x-o')%8=κ ∧ ¬p x) ≤
      count (64*t) (128*t) (fun x => x%8=4 ∧ ¬p x) :=
    count_mono (fun x _ _ ⟨h1,h2⟩ => ⟨by omega,h2⟩)
  have two := count_three_two (l := 64*t) (r := 128*t)
    (P1 := fun x => (x-0)%8=κ ∧ ¬p x) (P2 := fun x => (x-e1)%8=κ ∧ ¬p x)
    (P3 := fun x => (x-e2)%8=κ ∧ ¬p x) (H := oddHole p) (by
      intro x _ _
      refine ⟨fun ⟨h1,h2⟩ => ⟨by dsimp [oddZ]; omega,h2⟩,fun ⟨h1,h2⟩ => ⟨by dsimp [oddZ]; omega,h2⟩,
        fun ⟨h1,h2⟩ => ⟨by dsimp [oddZ]; omega,h2⟩,fun ⟨⟨h1,_⟩,⟨h2,_⟩⟩ => by omega⟩)
  linarith
theorem forced_class6 {t o o' e1 e2 R κ c jl jr : ℤ} {p : ℤ → Prop} (ht : 0 ≤ t) (ind : independent p)
    (ho : 0 < o ∧ o ≤ R) (ho' : 0 ≤ o' ∧ o' ≤ R) (he1 : 0 ≤ e1 ∧ e1 ≤ R) (he2 : 0 ≤ e2 ∧ e2 ≤ R)
    (hR : R ≤ 64*t) (oodd : o%2=1)
    (e1m : e1%2=0 ∧ e1%8≠0) (e2m : e2%2=0) (hκ : κ%2=1) (hκ' : (κ+o')%8=4) (κr : 0 ≤ κ ∧ κ < 8)
    (hc : 2*c = (κ+o)%8) (codd : c%2=1)
    (hjl : 2*jl = 64*t+o-1) (hjr : 2*jr ≤ 128*t-R+o)
    (bl : blocked5c (64*t) (128*t-R) κ p 0 o o' e1 e2) :
    count jl jr (fun q => q%4=c ∧ ¬p q) ≤
      2*count (64*t) (128*t) (oddHole p) + count (16*t) (32*t) (oddHole p) + count (32*t) (64*t) (blank p) := by
  have ft := forced_translates6 ⟨ho.1.le,ho.2⟩ ho' he1 he2 e1m e2m hκ hκ' κr bl
  have vh := v2_holes ht ind (p := p)
  have sp : count jl jr (fun q => q%4=c ∧ ¬p q) ≤
      count jl jr (fun q => q%4=c ∧ p (2*q)) + count jl jr (fun q => q%2=1 ∧ blank p q) :=
    count_cover2 (fun q _ _ ⟨h1,h2⟩ => by
      by_cases h : p (2*q)
      · left; exact ⟨h1,h⟩
      · right; exact ⟨by omega,h2,h⟩)
  
  have dq : count jl jr (fun q => q%4=c ∧ p (2*q)) ≤
      count (64*t) (128*t-R) (fun y => y%8=κ ∧ p (y+o)) := by
    have e1' : count jl jr (fun q => q%4=c ∧ p (2*q)) =
        count (2*jl) (2*jr) (fun h => h%2=0 ∧ (h%8=(2*c)%8 ∧ p h)) := by
      rw [count_dilate _ _ 2 (by decide), show 2*jl/2 = jl by omega, show 2*jr/2 = jr by omega]
      exact count_eq (fun q _ _ => ⟨fun ⟨h1,h2⟩ => ⟨by omega,h2⟩,fun ⟨h1,h2⟩ => ⟨by omega,h2⟩⟩)
    have e2' : count (2*jl) (2*jr) (fun h => h%2=0 ∧ (h%8=(2*c)%8 ∧ p h)) =
        count (2*jl-o) (2*jr-o) (fun y => (fun h => h%2=0 ∧ (h%8=(2*c)%8 ∧ p h)) (y+o)) := by
      have hs := count_shift (2*jl-o) (2*jr-o) o (fun h => h%2=0 ∧ (h%8=(2*c)%8 ∧ p h))
      rw [show 2*jl-o+o = 2*jl by ring, show 2*jr-o+o = 2*jr by ring] at hs
      exact hs.symm
    have e3 : count (2*jl-o) (2*jr-o) (fun y => (fun h => h%2=0 ∧ (h%8=(2*c)%8 ∧ p h)) (y+o)) ≤
        count (2*jl-o) (128*t-R) (fun y => y%8=κ ∧ p (y+o)) := by
      calc
        _ = count (2*jl-o) (2*jr-o) (fun y => y%8=κ ∧ p (y+o)) :=
            count_eq (fun y _ _ => ⟨fun ⟨_,h1,h2⟩ => ⟨by omega,h2⟩,fun ⟨h1,h2⟩ => ⟨by omega,by omega,h2⟩⟩)
        _ ≤ _ := count_subinterval le_rfl (by omega) _
    have e4 : count (2*jl-o) (128*t-R) (fun y => y%8=κ ∧ p (y+o)) =
        count (64*t) (128*t-R) (fun y => y%8=κ ∧ p (y+o)) := by
      by_cases hw : 64*t ≤ 128*t-R
      · rw [count_split (show 2*jl-o ≤ 64*t by omega) hw]
        have z : count (2*jl-o) (64*t) (fun y => y%8=κ ∧ p (y+o)) = 0 := by
          rw [show 2*jl-o = 64*t-1 by omega]
          calc
            _ = count (64*t-1) (64*t) (fun _ => False) :=
                count_eq (fun y hl hr => ⟨fun ⟨h1,_⟩ => by omega,fun h => h.elim⟩)
            _ = 0 := by unfold count; simp only [bit, if_false]; exact mass_zero _ _
        rw [z,zero_add]
      · omega
    linarith
  have wb : count jl jr (fun q => q%2=1 ∧ blank p q) +
      count (32*t) (64*t) (fun q => q%4=2 ∧ blank p q) ≤ count (32*t) (64*t) (blank p) := by
    have h1 : count jl jr (fun q => q%2=1 ∧ blank p q) ≤ count (32*t) (64*t) (fun q => q%2=1 ∧ blank p q) :=
      count_subinterval (by omega) (by omega) _
    have h2 : count (32*t) (64*t) (fun q => q%2=1 ∧ blank p q) +
        count (32*t) (64*t) (fun q => q%4=2 ∧ blank p q) ≤ count (32*t) (64*t) (blank p) := by
      unfold count; rw [← mass_add]; apply mass_mono; intro x _ _
      by_cases a : x%2=1 <;> by_cases b : x%4=2 <;> by_cases h1 : p x <;> by_cases h2 : p (2*x) <;>
        simp [bit,blank,a,b,h1,h2] <;> omega
    linarith
  linarith
theorem astar6_core {t o o' e1 e2 R κ c jl jr X1 g a4 b4 c4 : ℤ} {p : ℤ → Prop}
    (ht : 0 ≤ t) (ind : independent p)
    (ho : 0 < o ∧ o ≤ R) (ho' : 0 ≤ o' ∧ o' ≤ R) (he1 : 0 ≤ e1 ∧ e1 ≤ R) (he2 : 0 ≤ e2 ∧ e2 ≤ R)
    (hR : R ≤ 64*t) (oodd : o%2=1)
    (e1m : e1%2=0 ∧ e1%8≠0) (e2m : e2%2=0) (hκ : κ%2=1) (hκ' : (κ+o')%8=4) (κr : 0 ≤ κ ∧ κ < 8)
    (hc : 2*c = (κ+o)%8) (codd : c%2=1) (cr : 0 ≤ c ∧ c < 4)
    (hjl : 2*jl = 64*t+o-1) (hjr : 2*jr ≤ 128*t-R+o) (hjr' : 128*t-R+o-1 ≤ 2*jr)
    (bl : blocked5c (64*t) (128*t-R) κ p 0 o o' e1 e2)
    (ha4 : 0 < a4 ∧ a4 ≤ g ∧ a4%4=0) (hb4 : 0 < b4 ∧ b4 ≤ g ∧ b4%4=0) (hc4 : 0 < c4 ∧ c4 ≤ g ∧ c4%4=0)
    (hX : X1+g ≤ jr)
    (step4 : ∀ x, x%2=1 → 16*t < x → x ≤ X1 → ¬(p x ∧ p (x+a4) ∧ p (x+b4) ∧ p (x+c4))) :
    X1 ≤ 16*t+2*o+32*(count (16*t) (32*t) (oddHole p)+count (64*t) (128*t) (oddHole p))+
      16*count (32*t) (64*t) (blank p)+13 := by
  have fc := forced_class6 ht ind ho ho' he1 he2 hR oodd e1m e2m hκ hκ' κr hc codd hjl hjr bl
  by_contra! big
  have hu := count_nonneg (16*t) (32*t) (oddHole p)
  have hO := count_nonneg (64*t) (128*t) (oddHole p)
  have hW := count_nonneg (32*t) (64*t) (blank p)
  
  let H := fun x : ℤ => x%4=c ∧ ¬p x
  have cov := count_cover4 (l := 16*t) (r := X1) (s := fun x => x%4=c)
    (p := fun x => H (x+0)) (q := fun x => H (x+a4)) (v := fun x => H (x+b4)) (w := fun x => H (x+c4)) (by
      intro x hl hr hx
      have hs := step4 x (by omega) hl hr
      dsimp only [H]; simp only [add_zero]
      by_contra! hn
      exact hs ⟨(hn.1 hx),(hn.2.1 (by omega)),(hn.2.2.1 (by omega)),(hn.2.2.2 (by omega))⟩)
  have win : ∀ d, 0 ≤ d → d ≤ g → count (16*t) X1 (fun x => H (x+d)) ≤ count (16*t) jr H :=
    fun d h0 h1 => shift_hole_le (by omega) (by omega)
  have w0 := win 0 le_rfl (by omega)
  have wa := win a4 (by omega) ha4.2.1
  have wb := win b4 (by omega) hb4.2.1
  have wc := win c4 (by omega) hc4.2.1
  have hjl' : 32*t ≤ jl := by omega
  have hjj : jl ≤ jr := by omega
  have three : count (16*t) jr H = count (16*t) (32*t) H + count (32*t) jl H + count jl jr H := by
    rw [count_split (show 16*t ≤ 32*t by omega) (show 32*t ≤ jr by omega),
      count_split hjl' hjj]; ring
  have hlow : count (16*t) (32*t) H ≤ count (16*t) (32*t) (oddHole p) :=
    count_mono (fun x _ _ ⟨h1,h2⟩ => ⟨by dsimp [oddZ]; omega,h2⟩)
  have hgap : 4*count (32*t) jl H ≤ jl-32*t+3 := by
    have h1 : count (32*t) jl H ≤ count (32*t) jl (fun x => x%4=c%4) :=
      count_mono (fun x _ _ ⟨h1,_⟩ => by omega)
    have h2 := mod4_count (l := 32*t) (r := jl) hjl' c
    rw [abs_le] at h2; omega
  have hcnt : X1-16*t-3 ≤ 4*count (16*t) X1 (fun x => x%4=c) := by
    have h2 := mod4_count (l := 16*t) (r := X1) (by omega) c
    rw [abs_le] at h2
    have : count (16*t) X1 (fun x => x%4=c) = count (16*t) X1 (fun x => x%4=c%4) :=
      count_eq (fun x _ _ => by constructor <;> intro h <;> omega)
    omega
  have fc' : count jl jr H ≤ _ := fc
  omega
end
end OMA.Six
end

-- from module RBBase
section
namespace OMA.AllK.RBProof
open Finset Filter OMA.Four OMA.Residue OMA.TheoremG
open scoped Classical
theorem bottom_live_four (S4 : S4Bound) (η : ℚ) (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, ∀ p : ℤ → Prop, independent p →
      (cc (1+4) + η) * ((32*(t:ℤ)*4^1 : ℤ) : ℚ) ≤
        ((count 0 (32*(t:ℤ)*4^1) p : ℤ) : ℚ) →
      ∃ Q : Finset ℤ, Q.card = 4 ∧ IsClique p Q ∧
        (∀ q ∈ Q, q ≤ 32*(t:ℤ)) ∧ ¬ Complete4 Q := by
  classical
  have large : ∀ᶠ t : ℕ in atTop, (85:ℚ)/η ≤ t :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [scaled_err_small 160 hη, large, eventually_ge_atTop 1] with t herr ht ht1
  intro p ind dense
  let Y : ℤ → Prop := fun x => 0 < x ∧ x ≤ 32*(t:ℤ) ∧ p x
  have yind : independent Y := by
    intro x hx hy h2
    exact ind x hx hy.2.2 h2.2.2
  have ysupp : ∀ x, Y x → 0 < x ∧ x ≤ ((32*t:ℕ):ℤ) := by
    intro x hx
    exact ⟨hx.1, by simpa using hx.2.1⟩
  have cy : count 0 ((32*t:ℕ):ℤ) Y = count 0 (32*(t:ℤ)) p := by
    push_cast
    apply count_eq
    intro x hx hx'
    exact ⟨fun h => h.2.2, fun h => ⟨hx,hx',h⟩⟩
  have er : (err (128*((32*t+127)/128)) : ℚ) ≤ η*t := by
    apply le_trans _ herr
    exact_mod_cast err_mono (show 128*((32*t+127)/128) ≤ 160*t by omega)
  have margin : 85 ≤ η*(t:ℚ) := by
    have := (div_le_iff₀ hη).mp ht
    nlinarith
  have den := density_levels 1 t 0 (by omega) η ind dense
  norm_num only [pow_zero, pow_one, mul_one] at den
  have existsQ : ∃ Q : Finset ℤ, Q.card = 4 ∧ IsClique Y Q ∧ ¬ Complete4 Q := by
    by_contra h
    have all : ∀ K : Finset ℤ, K.card = 4 → IsClique Y K → Complete4 K := by
      intro K hc hk
      by_contra hn
      exact h ⟨K,hc,hk,hn⟩
    have bound := S4 (32*t) Y yind ysupp all
    rw [cy] at bound
    have boundQ : 32*(count 0 (32*(t:ℤ)) p : ℚ) ≤
        21*(32*(t:ℚ)) + 32*(84+(err (128*((32*t+127)/128)) : ℚ)) := by
      exact_mod_cast bound
    nlinarith
  obtain ⟨Q,hcard,hcl,hlive⟩ := existsQ
  refine ⟨Q,hcard,?_,fun q hq => (hcl.1 q hq).2.2.1,hlive⟩
  exact ⟨fun q hq => ⟨(hcl.1 q hq).1,(hcl.1 q hq).2.2.2⟩,
    fun a ha b hb hab => (hcl.2 a ha b hb hab).2.2⟩
theorem base_result (S4 : S4Bound) : RSCStrong 1 := by
  intro η hη
  filter_upwards [bottom_live_four S4 η hη, live_four_result, eventual_budgets 1 η hη]
    with t live extend budget
  intro p ind _ dense
  obtain ⟨Q,card,cl,low,notComplete⟩ := live p ind dense
  have holes := (budget p ind dense).1 1 le_rfl
  have tightQ : 3*(count (64*(t:ℤ)) (128*(t:ℤ)) (gHole p) : ℚ) ≤ t := by
    norm_num only [pow_one] at holes
    rw [show 16*(t:ℤ)*4=64*t by ring, show 32*(t:ℤ)*4=128*t by ring] at holes
    exact holes.trans (sub_le_self _ (mul_nonneg hη.le (by positivity)))
  have tight : 3*count (64*(t:ℤ)) (128*(t:ℤ)) (gHole p) ≤ t := by exact_mod_cast tightQ
  obtain ⟨z,hz,hz',hall⟩ := extend p tight Q card cl low notComplete
  refine ⟨Q,z,by omega,clique_insert cl (by omega)
    (fun d hd => (hall d hd).1),?_,?_,?_⟩
  · intro q hq
    norm_num only [pow_one]
    linarith [low q hq]
  · norm_num only [pow_one]
    linarith
  · norm_num only [pow_one]
    linarith
end OMA.AllK.RBProof
end

-- from module GSWindow
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
def oddOffsets (D : Finset ℤ) (κ : ℤ) : Finset ℤ :=
  D.filter (fun d => (κ+d)%2=1)
def fourOffsets (D : Finset ℤ) (κ : ℤ) : Finset ℤ :=
  D.filter (fun d => (κ+d)%8=4)
end
end OMA.GSrcLean
end

-- from module RBMain
section
namespace OMA.AllK
open Finset Filter OMA.Four OMA.Residue
theorem rsc_base_of_s4 (S4 : S4Bound) : RSCStrong 1 := by
  exact RBProof.base_result S4
theorem shaped_typeI (m : ℕ) (hm : 2 ≤ m) : ShapedTypeI m := by
  exact RBProof.shaped_result m hm
end OMA.AllK
end

-- from module AllKFinal
section
namespace OMA.AllK
theorem erdos_865_sos_all_of_C (C : ∀ m : ℕ, 2 ≤ m → ShapedResII m) :
    type_of% @Erdos865.erdos_865.variants.sos :=
  erdos_865_sos_all_of s4_bound_all (rsc_base_of_s4 s4_bound_all) shaped_typeI C
end OMA.AllK
end

-- from module GSClassCount
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem good_class_charge {D : Finset ℤ} {p P : ℤ → Prop} {κ l r L R : ℤ} {m : ℕ}
    (bounds : ∀ d ∈ D, L ≤ l+d ∧ r+d ≤ R)
    (good : ∀ d ∈ D, (κ+d)%2=1 ∨ (κ+d)%8=4)
    (mult : ∀ v : ℤ, ((oddOffsets D κ).filter (fun d => (κ+d)%8=v)).card ≤ m)
    (cls : ∀ z, l < z → z ≤ r → P z → z%8=κ%8)
    (blocked : ∀ z, l < z → z ≤ r → P z → ¬∀ d ∈ D, p (z+d)) :
    count l r P ≤
      (m:ℤ)*count L R (oddHole p) +
      ((fourOffsets D κ).card:ℤ)*count L R (fun x => x%8=4 ∧ ¬p x) := by
  have cover := count_cover2 (l := l) (r := r) (s := P)
    (P := fun z => ∃ d ∈ oddOffsets D κ, z%8=κ%8 ∧ oddHole p (z+d))
    (Q := fun z => ∃ d ∈ fourOffsets D κ, z%8=κ%8 ∧ ((z+d)%8=4 ∧ ¬p (z+d))) (by
      intro z hz hz' hp
      have hk := cls z hz hz' hp
      have hn := blocked z hz hz' hp
      push Not at hn
      obtain ⟨d,hd,hn⟩ := hn
      rcases good d hd with ho | hf
      · exact Or.inl ⟨d,mem_filter.mpr ⟨hd,ho⟩,hk,by dsimp [oddZ]; omega,hn⟩
      · exact Or.inr ⟨d,mem_filter.mpr ⟨hd,hf⟩,hk,by omega,hn⟩)
  have oddCount : count l r (fun z => ∃ d ∈ oddOffsets D κ, z%8=κ%8 ∧ oddHole p (z+d)) ≤
      (m:ℤ)*count L R (oddHole p) := by
    apply count_exists_le_sum.trans
    apply le_trans _ (sum_class_holes_le mult)
    apply sum_le_sum
    intro d hd
    exact count_class_shift (bounds d (mem_filter.mp hd).1).1 (bounds d (mem_filter.mp hd).1).2
  have fourCount : count l r (fun z => ∃ d ∈ fourOffsets D κ,
      z%8=κ%8 ∧ ((z+d)%8=4 ∧ ¬p (z+d))) ≤
      ((fourOffsets D κ).card:ℤ)*count L R (fun x => x%8=4 ∧ ¬p x) := by
    apply count_exists_le_sum.trans
    calc (∑ d ∈ fourOffsets D κ, count l r (fun z => z%8=κ%8 ∧ ((z+d)%8=4 ∧ ¬p (z+d))))
        ≤ ∑ _d ∈ fourOffsets D κ, count L R (fun x => x%8=4 ∧ ¬p x) := by
          apply sum_le_sum
          intro d hd
          apply (count_class_shift (κ := κ) (H := fun x => x%8=4 ∧ ¬p x)
            (bounds d (mem_filter.mp hd).1).1 (bounds d (mem_filter.mp hd).1).2).trans
          exact count_mono (fun _ _ _ hp => hp.2)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  omega
theorem good_class_count {D : Finset ℤ} {p : ℤ → Prop} {κ l r L R : ℤ} {m : ℕ}
    (bounds : ∀ d ∈ D, L ≤ l+d ∧ r+d ≤ R)
    (good : ∀ d ∈ D, (κ+d)%2=1 ∨ (κ+d)%8=4)
    (mult : ∀ v : ℤ, ((oddOffsets D κ).filter (fun d => (κ+d)%8=v)).card ≤ m)
    (blocked : ∀ z, l < z → z ≤ r → z%8=κ%8 → ¬∀ d ∈ D, p (z+d)) :
    count l r (fun z => z%8=κ%8) ≤
      (m:ℤ)*count L R (oddHole p) +
      ((fourOffsets D κ).card:ℤ)*count L R (fun x => x%8=4 ∧ ¬p x) :=
  good_class_charge bounds good mult (fun _ _ _ hc => hc) blocked
end
end OMA.GSrcLean
end

-- from module GSHigh
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
structure SafeClass (t h : ℕ) (Q S : Finset ℤ) (κ d0 d1 : ℤ) : Prop where
  relation : RelationClass (insert 0 Q) S κ
  low : 0 ≤ d0
  order : d0 ≤ d1
  small : d1 ≤ 2*(t:ℤ)*4^h
  offsets : ∀ d ∈ S, d0 ≤ d ∧ d ≤ d1
  size : S.card ≤ h+2
  oddMultiplicity : ∀ v : ℤ,
    ((oddOffsets (insert 0 Q) κ).filter (fun d => (κ+d)%8=v)).card ≤ h+2
  fourSize : (fourOffsets (insert 0 Q) κ).card ≤ h+2
def collisionLeft (t h : ℕ) (g d0 : ℤ) : ℤ :=
  max (16*(t:ℤ)*4^h) (2*sourceLeft t h g-d0)
def collisionRight (t h : ℕ) (g q d0 d1 : ℤ) : ℤ :=
  min (24*(t:ℤ)*4^h-(d1-d0)) (2*sourceRight t h g q-d1)
theorem collision_window_length {t h : ℕ} {g q d0 d1 : ℤ}
    (h0 : 0 ≤ d0) :
    2*((sourceRight t h g q:ℤ)-sourceLeft t h g)-d1 ≤
      collisionRight t h g q d0 d1-collisionLeft t h g d0 := by
  have ha := le_max_left (8*(t:ℤ)*4^h) (4*(t:ℤ)*4^h+g)
  have hb := min_le_left (12*(t:ℤ)*4^h) (8*(t:ℤ)*4^h+g-q)
  change 8*(t:ℤ)*4^h ≤ sourceLeft t h g at ha
  change sourceRight t h g q ≤ 12*(t:ℤ)*4^h at hb
  have hv : 2*sourceRight t h g q-d1 ≤ 24*(t:ℤ)*4^h-(d1-d0) := by linarith
  have hu : collisionLeft t h g d0 ≤ 2*sourceLeft t h g := by
    apply max_le <;> linarith
  unfold collisionRight
  rw [min_eq_right hv]
  omega
end
end OMA.GSrcLean
end

-- from module GSSCollision
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
def SourceExclusion (t h : ℕ) (p : ℤ → Prop) (C : Finset ℤ) : Prop :=
  ∀ x : ℤ, x%2=1 → 4*(t:ℤ)*4^h < x → x ≤ 8*(t:ℤ)*4^h →
    ¬IsClique p (insert x C)
def QOO (t : ℕ) (p : ℤ → Prop) (h : ℕ) : Prop :=
  ∀ E : Finset ℤ, E.card=h+2 → IsClique p E → (∀ e ∈ E, (4:ℤ) ∣ e) →
    (∀ e ∈ E, e ≤ 8*(t:ℤ)*4^h) → ∀ x : ℤ, x%2=1 → x ≤ 8*(t:ℤ)*4^h →
    ¬IsClique p (insert x E)
theorem source_collision_hole {t h : ℕ} {p : ℤ → Prop} {C : Finset ℤ} {g q z : ℤ}
    (src : SourceData p C g q) (oo : SourceExclusion t h p C)
    (hz : sourceLeft t h g < z) (hz' : z ≤ sourceRight t h g q)
    (odd : z%2=1) (pz : p z) :
    ∃ d ∈ insert 0 (C.erase g),
      4*(t:ℤ)*4^h < z-g+d ∧ z-g+d ≤ 8*(t:ℤ)*4^h ∧
      (z-g+d)%2=1 ∧ ¬ p (z-g+d) := by
  have hg4 := src.four g src.gmem
  have hg0 := (src.clique.1 g src.gmem).1
  have hx : 4*(t:ℤ)*4^h < z-g := by
    have := lt_of_le_of_lt (le_max_right _ _) hz
    linarith
  have hx' : z-g ≤ 8*(t:ℤ)*4^h := by
    have := le_trans hz' (min_le_right _ _)
    have := (src.clique.1 q src.qmem).1
    linarith
  have hxodd : (z-g)%2=1 := by omega
  have hole : ∃ d ∈ insert 0 (C.erase g), ¬ p (z-g+d) := by
    by_contra nohole
    push Not at nohole
    apply oo (z-g) hxodd hx hx'
    have hxpos : 0 < z-g := lt_of_le_of_lt (by positivity) hx
    apply OMA.TheoremG.clique_insert src.clique hxpos
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · simpa using nohole 0 (mem_insert_self _ _)
    · by_cases hdg : d=g
      · subst d; simpa using pz
      · exact nohole d (mem_insert_of_mem (mem_erase.mpr ⟨hdg, hd⟩))
  obtain ⟨d, hd, hnp⟩ := hole
  obtain ⟨low, high⟩ := source_shift_bounds src hz hz' hd
  refine ⟨d, hd, low, high, ?_, hnp⟩
  rcases mem_insert.mp hd with rfl | hd
  · simpa using hxodd
  · have hd4 := src.four d (mem_erase.mp hd).2
    omega
theorem source_collision {t h : ℕ} {p : ℤ → Prop} {C : Finset ℤ} {g q : ℤ}
    (src : SourceData p C g q) (oo : SourceExclusion t h p C) :
    count (sourceLeft t h g) (sourceRight t h g q) (fun z => oddZ z ∧ p z) ≤
      (C.card:ℤ)*count (4*(t:ℤ)*4^h) (8*(t:ℤ)*4^h) (oddHole p) := by
  have zero : (0:ℤ) ∉ C := by
    intro hc
    have := (src.clique.1 0 hc).1
    omega
  have cd : (insert 0 (C.erase g)).card = C.card := by
    rw [card_insert_of_notMem (fun h => zero (mem_of_mem_erase h))]
    exact card_erase_add_one src.gmem
  have charged := count_charge_finset (D := insert 0 (C.erase g))
    (l := sourceLeft t h g) (r := sourceRight t h g q)
    (L := 4*(t:ℤ)*4^h) (R := 8*(t:ℤ)*4^h)
    (P := fun z => oddZ z ∧ p z) (H := oddHole p) (shift := fun d => d-g)
  rw [cd] at charged
  apply charged
  · intro d hd
    have hl := le_max_right (8*(t:ℤ)*4^h) (4*(t:ℤ)*4^h+g)
    have hr := min_le_right (12*(t:ℤ)*4^h) (8*(t:ℤ)*4^h+g-q)
    change 4*(t:ℤ)*4^h+g ≤ sourceLeft t h g at hl
    change sourceRight t h g q ≤ 8*(t:ℤ)*4^h+g-q at hr
    have hq := (src.clique.1 q src.qmem).1
    rcases mem_insert.mp hd with rfl | hd
    · constructor <;> linarith
    · have hpos := (src.clique.1 d (mem_erase.mp hd).2).1
      have hmax := src.second d (mem_erase.mp hd).2 (mem_erase.mp hd).1
      constructor <;> linarith
  · intro z hz hz' hp
    obtain ⟨d, hd, _, _, ho, hn⟩ := source_collision_hole src oo hz hz' hp.1 hp.2
    refine ⟨d, hd, ?_⟩
    rw [show z+(d-g)=z-g+d by ring]
    exact ⟨ho, hn⟩
theorem collision_count {t h : ℕ} {p : ℤ → Prop} {C D S : Finset ℤ} {g q κ l r : ℤ}
    {m : ℕ} (src : SourceData p C g q) (oo : SourceExclusion t h p C)
    (rel : RelationClass D S κ)
    (bounds : ∀ d ∈ D, 16*(t:ℤ)*4^h ≤ l+d ∧ r+d ≤ 32*(t:ℤ)*4^h)
    (halfWindow : ∀ d ∈ S, 2*sourceLeft t h g ≤ l+d ∧ r+d ≤ 2*sourceRight t h g q)
    (mult : ∀ v : ℤ, ((oddOffsets D κ).filter (fun d => (κ+d)%8=v)).card ≤ m)
    (blocked : ∀ z, l < z → z ≤ r → z%8=κ%8 → ¬ ∀ d ∈ D, p (z+d)) :
    count l r (fun z => z%8=κ%8) ≤
      (m:ℤ)*oddHoles t h p + ((fourOffsets D κ).card:ℤ)*fourHoles t h p +
      (S.card:ℤ)*oddBlanks t h p +
      (S.card:ℤ)*(C.card:ℤ)*count (4*(t:ℤ)*4^h) (8*(t:ℤ)*4^h) (oddHole p) := by
  have cover := count_cover4 (l := l) (r := r) (s := fun z => z%8=κ%8)
    (p := fun z => ∃ d ∈ oddOffsets D κ, z%8=κ%8 ∧ oddHole p (z+d))
    (q := fun z => ∃ d ∈ fourOffsets D κ, z%8=κ%8 ∧ ((z+d)%8=4 ∧ ¬p (z+d)))
    (v := fun z => ∃ d ∈ S, z%8=κ%8 ∧ blank p ((z+d)/2))
    (w := fun z => ∃ d ∈ S, z%8=κ%8 ∧ p ((z+d)/2)) (by
      intro z hz hz' hc
      rcases collision_missing_position rel hc (blocked z hz hz' hc) with hO | hV | hS
      · obtain ⟨d, hd, _, ho, hn⟩ := hO
        exact Or.inl ⟨d, mem_filter.mpr ⟨hd, by omega⟩, hc, ho, hn⟩
      · obtain ⟨d, hd, _, hv, hn⟩ := hV
        exact Or.inr (Or.inl ⟨d, mem_filter.mpr ⟨hd, by omega⟩, hc, hv, hn⟩)
      · obtain ⟨d, hd, _, hb | hp⟩ := hS
        · exact Or.inr (Or.inr (Or.inl ⟨d, hd, hc, hb⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨d, hd, hc, hp⟩)))
  have oddCount : count l r (fun z => ∃ d ∈ oddOffsets D κ, z%8=κ%8 ∧ oddHole p (z+d)) ≤
      (m:ℤ)*oddHoles t h p := by
    apply count_exists_le_sum.trans
    apply le_trans _ (sum_class_holes_le mult)
    apply sum_le_sum
    intro d hd
    exact count_class_shift (bounds d (mem_filter.mp hd).1).1 (bounds d (mem_filter.mp hd).1).2
  have fourCount : count l r (fun z => ∃ d ∈ fourOffsets D κ,
      z%8=κ%8 ∧ ((z+d)%8=4 ∧ ¬p (z+d))) ≤
      ((fourOffsets D κ).card:ℤ)*fourHoles t h p := by
    apply count_exists_le_sum.trans
    calc (∑ d ∈ fourOffsets D κ, count l r (fun z => z%8=κ%8 ∧ ((z+d)%8=4 ∧ ¬p (z+d))))
        ≤ ∑ _d ∈ fourOffsets D κ, fourHoles t h p := by
          apply sum_le_sum
          intro d hd
          apply (count_class_shift (κ := κ) (H := fun x => x%8=4 ∧ ¬p x)
            (bounds d (mem_filter.mp hd).1).1 (bounds d (mem_filter.mp hd).1).2).trans
          exact count_mono (fun _ _ _ hp => hp.2)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have halves : ∀ H : ℤ → Prop,
      count l r (fun z => ∃ d ∈ S, z%8=κ%8 ∧ H ((z+d)/2)) ≤
        (S.card:ℤ)*count (sourceLeft t h g) (sourceRight t h g q) (fun x => oddZ x ∧ H x) := by
    intro H
    apply count_exists_le_sum.trans
    calc (∑ d ∈ S, count l r (fun z => z%8=κ%8 ∧ H ((z+d)/2)))
        ≤ ∑ _d ∈ S, count (sourceLeft t h g) (sourceRight t h g q) (fun x => oddZ x ∧ H x) := by
          apply sum_le_sum
          intro d hd
          exact count_half_le ((rel.bad d (rel.subset hd)).mp hd)
            (halfWindow d hd).1 (halfWindow d hd).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have blanks : count (sourceLeft t h g) (sourceRight t h g q)
      (fun x => oddZ x ∧ blank p x) ≤ oddBlanks t h p := by
    apply count_subinterval (le_max_left _ _)
    have hb := min_le_left (12*(t:ℤ)*4^h) (8*(t:ℤ)*4^h+g-q)
    have ht : (0:ℤ) ≤ (t:ℤ)*4^h := by positivity
    change sourceRight t h g q ≤ 12*(t:ℤ)*4^h at hb
    linarith
  have blankCount := (halves (blank p)).trans
    (mul_le_mul_of_nonneg_left blanks (Nat.cast_nonneg S.card))
  have sourceCount := (halves p).trans
    (mul_le_mul_of_nonneg_left (source_collision src oo) (Nat.cast_nonneg S.card))
  nlinarith
theorem collision_inequality {t h : ℕ} {p : ℤ → Prop} {C D S : Finset ℤ} {g q κ l r : ℤ}
    {m : ℕ} (src : SourceData p C g q) (oo : SourceExclusion t h p C)
    (rel : RelationClass D S κ) (hlr : l ≤ r)
    (bounds : ∀ d ∈ D, 16*(t:ℤ)*4^h ≤ l+d ∧ r+d ≤ 32*(t:ℤ)*4^h)
    (halfWindow : ∀ d ∈ S, 2*sourceLeft t h g ≤ l+d ∧ r+d ≤ 2*sourceRight t h g q)
    (mult : ∀ v : ℤ, ((oddOffsets D κ).filter (fun d => (κ+d)%8=v)).card ≤ m)
    (blocked : ∀ z, l < z → z ≤ r → z%8=κ%8 → ¬ ∀ d ∈ D, p (z+d)) :
    ((r:ℚ)-l)/8-1 ≤
      (m:ℚ)*oddHoles t h p + ((fourOffsets D κ).card:ℚ)*fourHoles t h p +
      (S.card:ℚ)*oddBlanks t h p +
      (S.card:ℚ)*(C.card:ℚ)*count (4*(t:ℤ)*4^h) (8*(t:ℤ)*4^h) (oddHole p) := by
  have hc := collision_count src oo rel bounds halfWindow mult blocked
  have modcnt := mod_count (t := κ) hlr (show (0:ℤ)<8 by decide)
  have lower : r-l-7 ≤ 8*count l r (fun z => z%8=κ%8) := by omega
  have lowerQ : (r:ℚ)-l-7 ≤ 8*(count l r (fun z => z%8=κ%8):ℚ) := by exact_mod_cast lower
  have hcQ : (count l r (fun z => z%8=κ%8):ℚ) ≤
      (m:ℚ)*oddHoles t h p + ((fourOffsets D κ).card:ℚ)*fourHoles t h p +
      (S.card:ℚ)*oddBlanks t h p +
      (S.card:ℚ)*(C.card:ℚ)*count (4*(t:ℤ)*4^h) (8*(t:ℤ)*4^h) (oddHole p) := by exact_mod_cast hc
  linarith
theorem source_exclusion_of_qoo {t h : ℕ} {p : ℤ → Prop} {C : Finset ℤ} {g q : ℤ}
    (oo : QOO t p h) (src : SourceData p C g q) (card : C.card=h+2)
    (positive : 0 < Lc t h g q) : SourceExclusion t h p C := by
  have gmax := source_max_lt positive
  have gb : g ≤ 8*(t:ℤ)*4^h := by
    have gQ : (g:ℚ) < 8*(t:ℚ)*4^h := by unfold Nh at gmax; linarith
    exact_mod_cast gQ.le
  intro x xo _ xb
  exact oo C card src.clique src.four (fun d hd => (src.max d hd).trans gb) x xo xb
end OMA.GSrcLean.Shaped
end

-- from module GSClimb
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
def ExtensionAt (t : ℕ) (p : ℤ → Prop) (h : ℕ) : Prop :=
  ∀ Q S : Finset ℤ, ∀ κ d0 d1 : ℤ, IsClique p Q →
    (∀ x ∈ Q, x ≤ 8*(t:ℤ)*4^h) → SafeClass t h Q S κ d0 d1 →
    ∃ z : ℤ, z%8=κ%8 ∧ 16*(t:ℤ)*4^h < z ∧
      z ≤ 24*(t:ℤ)*4^h-(d1-d0) ∧ IsClique p (insert z Q)
structure Persistent (t j : ℕ) (p : ℤ → Prop) (Q S : Finset ℤ) (κ d1 : ℤ) : Prop where
  clique : IsClique p Q
  card : Q.card=j+3
  bound : ∀ x ∈ Q, x ≤ 8*(t:ℤ)*4^j
  kappa : κ%4=2
  evenClass : ∀ x ∈ Q, x%4=2 → x%8=κ%8
  offsets : S=insert 0 (Q.filter (fun x => x%4=0))
  offsetBound : ∀ d ∈ S, d ≤ d1
  small : d1 ≤ 2*(t:ℤ)*4^j
  size : S.card ≤ j+2
  oddNonempty : (Q.filter oddZ).Nonempty
  oddSize : (Q.filter oddZ).card ≤ j+2
theorem persistent_safe {t j : ℕ} {p : ℤ → Prop} {Q S : Finset ℤ} {κ d1 : ℤ}
    (P : Persistent t j p Q S κ d1) : SafeClass t j Q S κ 0 d1 := by
  have Smem : ∀ d ∈ insert 0 Q, d ∈ S ↔ d%4=0 := by
    intro d hd
    rw [P.offsets]
    simp only [mem_insert, mem_filter]
    rcases mem_insert.mp hd with rfl | hd
    · simp
    · constructor
      · rintro (rfl | ⟨_, h⟩)
        · norm_num
        · exact h
      · intro h; exact Or.inr ⟨hd, h⟩
  have sub : S ⊆ insert 0 Q := by
    intro d hd
    rw [P.offsets] at hd
    rcases mem_insert.mp hd with rfl | hd
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mp hd).1
  have oddEq : oddOffsets (insert 0 Q) κ = Q.filter oddZ := by
    ext d
    simp only [oddOffsets, mem_filter, mem_insert]
    have hk := P.kappa
    constructor
    · rintro ⟨rfl | hd, ho⟩
      · omega
      · exact ⟨hd, by dsimp [oddZ]; omega⟩
    · rintro ⟨hd, ho⟩
      exact ⟨Or.inr hd, by dsimp [oddZ] at ho; omega⟩
  have zero : (0:ℤ) ∉ Q := by
    intro h
    have := (P.clique.1 0 h).1
    omega
  obtain ⟨o, ho⟩ := P.oddNonempty
  have omem := (mem_filter.mp ho).1
  have oodd := (mem_filter.mp ho).2
  have fourSub : fourOffsets (insert 0 Q) κ ⊆ Q.erase o := by
    intro d hd
    obtain ⟨hd, hfour⟩ := mem_filter.mp hd
    have hk := P.kappa
    have dm : d ∈ Q := by
      rcases mem_insert.mp hd with rfl | hd
      · omega
      · exact hd
    exact mem_erase.mpr ⟨by intro he; subst d; dsimp [oddZ] at oodd; omega, dm⟩
  refine ⟨⟨sub, ?_, ?_⟩, le_rfl, ?_, P.small, ?_, P.size, ?_, ?_⟩
  · intro d hd
    have hk := P.kappa
    exact (Smem d hd).trans ⟨fun h => by omega, fun h => by omega⟩
  · intro d hd hS
    have dn : d%4≠0 := fun he => hS ((Smem d hd).mpr he)
    have dk : d ∈ Q := by
      rcases mem_insert.mp hd with rfl | hd
      · omega
      · exact hd
    have hk := P.kappa
    by_cases odd : d%2=1
    · left; omega
    · have e := P.evenClass d dk (by omega)
      right; omega
  · exact P.offsetBound 0 (by rw [P.offsets]; exact mem_insert_self _ _)
  · intro d hd
    refine ⟨?_, P.offsetBound d hd⟩
    rcases mem_insert.mp (sub hd) with rfl | hd
    · rfl
    · exact (P.clique.1 d hd).1.le
  · intro v
    rw [oddEq]
    exact (card_le_card (filter_subset _ _)).trans P.oddSize
  · have hc := card_le_card fourSub
    rw [card_erase_of_mem omem, P.card] at hc
    omega
theorem persistent_insert {t j : ℕ} {p : ℤ → Prop} {Q S : Finset ℤ} {κ d1 z : ℤ}
    (P : Persistent t j p Q S κ d1) (hz : z%8=κ%8)
    (low : 16*(t:ℤ)*4^j < z) (high : z ≤ 24*(t:ℤ)*4^j-d1)
    (cl : IsClique p (insert z Q)) : Persistent t (j+1) p (insert z Q) S κ d1 := by
  have hk := P.kappa
  have zfour : z%4=2 := by omega
  have zodd : ¬oddZ z := by dsimp [oddZ]; omega
  have d0 : 0 ≤ d1 := P.offsetBound 0 (by rw [P.offsets]; exact mem_insert_self _ _)
  have hn : (0:ℤ) ≤ (t:ℤ)*4^j := by positivity
  have znot : z ∉ Q := by
    intro hzQ
    have := P.bound z hzQ
    nlinarith
  have fourEq : (insert z Q).filter (fun x => x%4=0) = Q.filter (fun x => x%4=0) := by
    rw [filter_insert]
    simp [zfour]
  have oddEq : (insert z Q).filter oddZ = Q.filter oddZ := by
    rw [filter_insert]
    simp [zodd]
  have sz := P.size
  refine ⟨cl, ?_, ?_, hk, ?_, ?_, P.offsetBound, ?_, by omega, ?_, ?_⟩
  · rw [card_insert_of_notMem znot, P.card]
  · intro x hx
    rw [pow_succ]
    rcases mem_insert.mp hx with rfl | hx
    · nlinarith
    · have := P.bound x hx; nlinarith
  · intro x hx he
    rcases mem_insert.mp hx with rfl | hx
    · exact hz
    · exact P.evenClass x hx he
  · rw [fourEq]; exact P.offsets
  · rw [pow_succ]
    nlinarith [P.small]
  · rw [oddEq]; exact P.oddNonempty
  · rw [oddEq]; have := P.oddSize; omega
end OMA.GSrcLean
end

-- from module K6Res
section
namespace OMA.Six
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem good_mul4 {w : ℤ} (hw : 0 < w) (g : Good w) : Good (4*w) := by
  rw [show 4*w = 2*(2*w) by ring, goodDouble (by omega), goodDouble hw, not_not]; exact g
theorem pg_mul4 {w : ℤ} (hw : 0 < w) (g : Good w) : PosGood (4*w) := ⟨by omega, good_mul4 hw g⟩
theorem dil4_le {l r d : ℤ} (q : ℤ → Prop) :
    count l r (fun w => q (4*w + d)) ≤ count (4*l + d) (4*r + d) q := by
  have h1 : count (4*l + d) (4*r + d) (fun x => (x - d)%4 = 0 ∧ q x) ≤ count (4*l + d) (4*r + d) q :=
    count_mono (fun x _ _ h => h.2)
  have h2 := count_shift (4*l) (4*r) d (fun x => (x - d)%4 = 0 ∧ q x)
  have h3 : count (4*l) (4*r) (fun y => (fun x => (x - d)%4 = 0 ∧ q x) (y + d)) =
      count (4*l) (4*r) (fun y => y%4 = 0 ∧ q (y + d)) :=
    count_eq (fun y _ _ => by simp only [add_sub_cancel_right])
  have h4 := count_dilate (4*l) (4*r) 4 (by norm_num) (fun y => q (y + d))
  rw [show 4*l/4 = l by omega, show 4*r/4 = r by omega] at h4
  have h5 : count l r (fun w => q (4*w + d)) = count l r (fun x => q (4*x + d)) := rfl
  linarith
theorem tcount {p : ℤ → Prop} {t W g1 g2 o1 o2 o3 δ : ℤ} (J : ℕ) (ht : 0 ≤ t)
    (hW : 16*t ≤ W ∧ W ≤ 24*t) (hg : 0 ≤ g1 ∧ 0 ≤ g2 ∧ W + g1 ≤ 32*t ∧ W + g2 ≤ 32*t)
    (ho : o1%2=1 ∧ o2%2=1 ∧ o3%2=1 ∧ 0 ≤ o1 ∧ 0 ≤ o2 ∧ 0 ≤ o3 ∧ 4*W+o1 ≤ 128*t ∧ 4*W+o2 ≤ 128*t ∧
      4*W+o3 ≤ 128*t)
    (hδ : 12*(W - 16*t) ≤ δ*2^J ∧ 2*2^J ≤ δ)
    (bl : ∀ w, 16*t < w → w ≤ W → evenV w → evenV (w+g1) → evenV (w+g2) →
      ¬(p (4*w+0) ∧ p (4*w+4*g1) ∧ p (4*w+4*g2) ∧ p (4*w+o1) ∧ p (4*w+o2) ∧ p (4*w+o3))) :
    (W - 16*t) - 2*δ ≤ 6*(3*count (64*t) (128*t) (posHole p) + 3*count (64*t) (128*t) (oddHole p)) := by
  have d3 := dens3 g1 g2 J (l := 16*t) (r := W) hW.1 hδ.1 hδ.2
  have cov := count_cover6 (l := 16*t) (r := W) (s := fun w => evenV w ∧ evenV (w+g1) ∧ evenV (w+g2))
    (p1 := fun w => posHole p (4*w+0)) (p2 := fun w => posHole p (4*w+4*g1))
    (p3 := fun w => posHole p (4*w+4*g2)) (p4 := fun w => oddHole p (4*w+o1))
    (p5 := fun w => oddHole p (4*w+o2)) (p6 := fun w => oddHole p (4*w+o3)) (by
      intro w hl hr ⟨e0,e1,e2⟩
      have hb := bl w hl hr e0 e1 e2
      have g0 : Good w := (good_iff_evenV (by omega)).mpr e0
      have g1' : Good (w+g1) := (good_iff_evenV (by omega)).mpr e1
      have g2' : Good (w+g2) := (good_iff_evenV (by omega)).mpr e2
      rcases em (p (4*w+0)) with a0|a0
      swap; · exact Or.inl ⟨by rw [add_zero]; exact pg_mul4 (by omega) g0, a0⟩
      rcases em (p (4*w+4*g1)) with a1|a1
      swap; · exact Or.inr (Or.inl ⟨by rw [← mul_add]; exact pg_mul4 (by omega) g1', a1⟩)
      rcases em (p (4*w+4*g2)) with a2|a2
      swap; · exact Or.inr (Or.inr (Or.inl ⟨by rw [← mul_add]; exact pg_mul4 (by omega) g2', a2⟩))
      rcases em (p (4*w+o1)) with a3|a3
      swap; · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only [oddZ]; omega, a3⟩)))
      rcases em (p (4*w+o2)) with a4|a4
      swap; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only [oddZ]; omega, a4⟩))))
      rcases em (p (4*w+o3)) with a5|a5
      swap; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp only [oddZ]; omega, a5⟩))))
      exact absurd ⟨a0,a1,a2,a3,a4,a5⟩ hb)
  have k0 := dil4_le (l := 16*t) (r := W) (d := 0) (posHole p)
  have k1 := dil4_le (l := 16*t) (r := W) (d := 4*g1) (posHole p)
  have k2 := dil4_le (l := 16*t) (r := W) (d := 4*g2) (posHole p)
  have k3 := dil4_le (l := 16*t) (r := W) (d := o1) (oddHole p)
  have k4 := dil4_le (l := 16*t) (r := W) (d := o2) (oddHole p)
  have k5 := dil4_le (l := 16*t) (r := W) (d := o3) (oddHole p)
  have j0 := count_subinterval (show 64*t ≤ 4*(16*t)+0 by omega) (show 4*W+0 ≤ 128*t by omega) (posHole p)
  have j1 := count_subinterval (show 64*t ≤ 4*(16*t)+4*g1 by omega) (show 4*W+4*g1 ≤ 128*t by omega) (posHole p)
  have j2 := count_subinterval (show 64*t ≤ 4*(16*t)+4*g2 by omega) (show 4*W+4*g2 ≤ 128*t by omega) (posHole p)
  have j3 := count_subinterval (show 64*t ≤ 4*(16*t)+o1 by omega) (show 4*W+o1 ≤ 128*t by omega) (oddHole p)
  have j4 := count_subinterval (show 64*t ≤ 4*(16*t)+o2 by omega) (show 4*W+o2 ≤ 128*t by omega) (oddHole p)
  have j5 := count_subinterval (show 64*t ≤ 4*(16*t)+o3 by omega) (show 4*W+o3 ≤ 128*t by omega) (oddHole p)
  have e : count (16*t) W (fun w => evenV w ∧ evenV (w+g1) ∧ evenV (w+g2)) =
      count (16*t) W (fun y => evenV y ∧ evenV (y+g1) ∧ evenV (y+g2)) := rfl
  linarith
end
end OMA.Six
end

-- from module GSRegressCount
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
theorem one_odd_count {t h : ℕ} {p : ℤ → Prop} {E : Finset ℤ} {x : ℤ}
    (card : E.card=h+2) (cl : IsClique p (insert x E))
    (four : ∀ e ∈ E, (4:ℤ) ∣ e) (odd : x%2=1)
    (bound : ∀ e ∈ insert x E, e ≤ 16*(t:ℤ)*4^h-2*((h:ℤ)+3)*t)
    (blocked : ∀ y : ℤ, 16*(t:ℤ)*4^h < y →
      y ≤ 16*(t:ℤ)*4^h+2*((h:ℤ)+3)*t → PosGood (y+x) →
      ¬IsClique p (insert y (insert x E))) :
    2*((h:ℤ)+3)*t-err (32*t*4^h) ≤
      6*(((h:ℤ)+3)*oddHoles t h p+
        count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (posHole p)) := by
  let l : ℤ := 16*(t:ℤ)*4^h
  let r : ℤ := l+2*((h:ℤ)+3)*t
  have xpos := (cl.1 x (mem_insert_self _ _)).1
  have xmax := bound x (mem_insert_self _ _)
  have ln : 0 ≤ l := by dsimp [l]; positivity
  have lr : l ≤ r := by
    dsimp [r]
    exact le_add_of_nonneg_right (by positivity)
  have zero : (0:ℤ) ∉ E := by
    intro he
    have := (cl.1 0 (mem_insert_of_mem he)).1
    omega
  have cd : (insert 0 E).card=h+3 := by rw [card_insert_of_notMem zero,card]
  have bounds : ∀ d ∈ insert 0 E, l ≤ l+d ∧ r+d ≤ 32*(t:ℤ)*4^h := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · constructor
      · omega
      · dsimp [r,l]; nlinarith
    · have dp := (cl.1 d (mem_insert_of_mem hd)).1
      have dm := bound d (mem_insert_of_mem hd)
      constructor
      · omega
      · dsimp [r,l]; nlinarith
  have oddPositions : ∀ y, l < y → PosGood (y+x) → ∀ d ∈ insert 0 E, oddZ (y+d) := by
    intro y hy pg d hd
    have yodd : y%2=1 := by have := pg.1; omega
    rcases mem_insert.mp hd with rfl | hd
    · simpa using yodd
    · have := four d hd
      dsimp [oddZ]; omega
  have cover := count_cover4 (l := l) (r := r) (s := fun y => PosGood (y+x))
    (p := fun y => ∃ d ∈ insert 0 E, oddHole p (y+d))
    (q := fun y => posHole p (y+x)) (v := fun _ => False) (w := fun _ => False) (by
      intro y hy hy' pg
      by_cases px : p (y+x)
      · left
        by_contra no
        push Not at no
        apply blocked y hy hy' pg
        apply OMA.TheoremG.clique_insert cl (lt_of_le_of_lt ln hy)
        intro d hd
        rcases mem_insert.mp hd with rfl | hd
        · by_contra hnp
          exact no 0 (mem_insert_self _ _) ⟨oddPositions y hy pg 0 (mem_insert_self _ _), hnp⟩
        · rcases mem_insert.mp hd with rfl | hd
          · exact px
          · by_contra hnp
            exact no d (mem_insert_of_mem hd) ⟨oddPositions y hy pg d (mem_insert_of_mem hd), hnp⟩
      · exact Or.inr (Or.inl ⟨pg,px⟩))
  have falseCount : count l r (fun _ => False)=0 := by simp [count,mass,bit]
  rw [falseCount] at cover
  have oddCount : count l r (fun y => ∃ d ∈ insert 0 E, oddHole p (y+d)) ≤
      ((h:ℤ)+3)*oddHoles t h p := by
    have hc := count_charge_finset (D := insert 0 E) (shift := id) (H := oddHole p)
      (P := fun y => ∃ d ∈ insert 0 E, oddHole p (y+d))
      (L := l) (R := 32*(t:ℤ)*4^h) bounds (fun _ _ _ hp => hp)
    rw [cd] at hc
    exact_mod_cast hc
  have evenCount : count l r (fun y => posHole p (y+x)) ≤
      count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (posHole p) := by
    rw [count_shift]
    apply count_subinterval
    · dsimp [l]; omega
    · dsimp [r,l]; nlinarith
  have poscnt := pos_shift (n := 32*t*4^h) (l := l) (r := r) (a := x)
    (by omega) lr (by dsimp [l,r]; push_cast; nlinarith)
  rw [abs_le] at poscnt
  dsimp [r,l] at *
  linarith
theorem one_odd_count_contradiction {t h : ℕ} {ε : ℚ} (hε : 0 < ε) (ht : 0 < t)
    {p : ℤ → Prop}
    (tight : 3*(holes t h p:ℚ) ≤ t-ε*t)
    (error : (err (32*t*4^h):ℚ) ≤ ε*t)
    (counted : 2*((h:ℤ)+3)*t-err (32*t*4^h) ≤
      6*(((h:ℤ)+3)*oddHoles t h p+
        count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (posHole p))) : False := by
  have parts := hole_parts (l := 16*(t:ℤ)*4^h) (r := 32*(t:ℤ)*4^h) (by positivity) p
  have on := count_nonneg (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (oddHole p)
  have pn := count_nonneg (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (posHole p)
  have oq : (0:ℚ) ≤ oddHoles t h p := by exact_mod_cast on
  have pq : (0:ℚ) ≤ count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (posHole p) := by exact_mod_cast pn
  have partsQ : (oddHoles t h p:ℚ)+count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (posHole p)=holes t h p := by
    exact_mod_cast parts
  have countedQ : 2*((h:ℚ)+3)*t-(err (32*t*4^h):ℚ) ≤
      6*(((h:ℚ)+3)*oddHoles t h p+
        count (16*(t:ℤ)*4^h) (32*(t:ℤ)*4^h) (posHole p)) := by exact_mod_cast counted
  have weighted := mul_le_mul_of_nonneg_left tight (show (0:ℚ) ≤ 2*((h:ℚ)+3) by positivity)
  have nonneg := mul_nonneg (show (0:ℚ) ≤ (h:ℚ)+2 by positivity) pq
  have saving := mul_pos hε (show (0:ℚ)<t by exact_mod_cast ht)
  have extra := mul_nonneg (Nat.cast_nonneg h : (0:ℚ)≤h) saving.le
  nlinarith
end OMA.GSrcLean
end

-- from module GSRegress
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
theorem two_odd_persistent {t h : ℕ} {p : ℤ → Prop} {E : Finset ℤ} {x y : ℤ}
    (card : E.card=h+2) (four : ∀ e ∈ E, (4:ℤ) ∣ e)
    (ebound : ∀ e ∈ E, e ≤ 8*(t:ℤ)*4^h)
    (xo : x%2=1) (yo : y%2=1) (xb : x ≤ 16*(t:ℤ)*4^h)
    (yl : 16*(t:ℤ)*4^h < y) (yb : y ≤ 24*(t:ℤ)*4^h)
    (cl : IsClique p (insert y (insert x E))) :
    Persistent t (h+1) p (insert y (insert x E)) (insert 0 E) 2 (8*(t:ℤ)*4^h) := by
  have xn : x ∉ E := by intro hx; have := four x hx; omega
  have yn : y ∉ insert x E := by
    intro hy
    rcases mem_insert.mp hy with rfl | hy
    · omega
    · have := four y hy; omega
  have zn : (0:ℤ) ∉ E := by
    intro hz
    have := (cl.1 0 (mem_insert_of_mem (mem_insert_of_mem hz))).1
    omega
  have efour : E.filter (fun z => z%4=0)=E := by
    apply filter_eq_self.mpr
    intro z hz; have := four z hz; omega
  have eodd : E.filter oddZ=∅ := by
    apply filter_eq_empty_iff.mpr
    intro z hz; have := four z hz; dsimp [oddZ]; omega
  have oddEq : (insert y (insert x E)).filter oddZ = {y,x} := by
    simp [filter_insert, oddZ, xo, yo, eodd]
  have fourEq : (insert y (insert x E)).filter (fun z => z%4=0)=E := by
    simp only [filter_insert, show x%4≠0 by omega, show y%4≠0 by omega, if_false, efour]
  have hn : (0:ℤ) ≤ (t:ℤ)*4^h := by positivity
  refine ⟨cl, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem yn, card_insert_of_notMem xn, card]
  · intro z hz
    rw [pow_succ]
    rcases mem_insert.mp hz with rfl | hz
    · nlinarith
    · rcases mem_insert.mp hz with rfl | hz
      · nlinarith
      · have := ebound z hz; nlinarith
  · intro z hz hz2
    rcases mem_insert.mp hz with rfl | hz
    · omega
    · rcases mem_insert.mp hz with rfl | hz
      · omega
      · have := four z hz; omega
  · rw [fourEq]
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · positivity
    · exact ebound z hz
  · rw [pow_succ]
    nlinarith
  · rw [card_insert_of_notMem zn,card]
  · rw [oddEq]
    exact ⟨y,mem_insert_self _ _⟩
  · rw [oddEq]
    have ne : y ≠ x := by omega
    simp [ne]
end OMA.GSrcLean
end

-- from module GSAlternating
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
structure Alternating (t j : ℕ) (p : ℤ → Prop) (Q : Finset ℤ) (r s : ℤ) : Prop where
  clique : IsClique p Q
  card : Q.card=j+3
  bound : ∀ x ∈ Q, x ≤ 8*(t:ℤ)*4^j
  rodd : r%2=1
  sodd : s%2=1
  sum : (r+s)%8=4
  classes : ∀ x ∈ Q, x%2=1 → x%8=r%8 ∨ x%8=s%8
  rmem : ∃ x ∈ Q, x%8=r%8
  smem : ∃ x ∈ Q, x%8=s%8
  active : ∀ x ∈ Q, x%8=r%8 → x ≤ 2*(t:ℤ)*4^j
  evenSize : ((insert 0 Q).filter (fun x => x%2=0)).card ≤ 5
theorem alternating_safe {t j : ℕ} {p : ℤ → Prop} {Q : Finset ℤ} {r s : ℤ}
    (hj : 3 ≤ j) (A : Alternating t j p Q r s) :
    SafeClass t j Q (Q.filter (fun x => x%8=r%8)) r 0 (2*(t:ℤ)*4^j) := by
  have ro := A.rodd
  have so := A.sodd
  have rs := A.sum
  have neq : r%8≠s%8 := by omega
  have sub : Q.filter (fun x => x%8=r%8) ⊆ insert 0 Q := by
    intro x hx; exact mem_insert_of_mem (mem_filter.mp hx).1
  have rel : RelationClass (insert 0 Q) (Q.filter (fun x => x%8=r%8)) r := by
    refine ⟨sub, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp only [mem_filter]; constructor
        · intro h; omega
        · omega
      · simp only [mem_filter, hx, true_and]
        by_cases odd : x%2=1
        · have := A.classes x hx odd
          omega
        · omega
    · intro x hx notS
      by_cases even : x%2=0
      · left; omega
      · have odd : x%2=1 := by omega
        have xQ : x ∈ Q := (mem_insert.mp hx).resolve_left (by intro he; subst x; omega)
        have cls := A.classes x xQ odd
        have notr : x%8≠r%8 := fun he => notS (mem_filter.mpr ⟨xQ,he⟩)
        right; omega
  obtain ⟨xr,hr,rr⟩ := A.rmem
  obtain ⟨xs,hs,ss⟩ := A.smem
  have size : (Q.filter (fun x => x%8=r%8)).card ≤ j+2 := by
    have sub' : Q.filter (fun x => x%8=r%8) ⊆ Q.erase xs := by
      intro x hx
      exact mem_erase.mpr ⟨by intro he; subst x; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩
    have hc := card_le_card sub'
    rw [card_erase_of_mem hs,A.card] at hc
    omega
  have fourSub : fourOffsets (insert 0 Q) r ⊆ Q.erase xr := by
    intro x hx
    obtain ⟨hx,hmod⟩ := mem_filter.mp hx
    have xQ : x ∈ Q := (mem_insert.mp hx).resolve_left (by intro he; subst x; omega)
    exact mem_erase.mpr ⟨by intro he; subst x; omega,xQ⟩
  refine ⟨rel,le_rfl,by positivity,le_rfl,?_,size,?_,?_⟩
  · intro x hx
    have hx' := mem_filter.mp hx
    exact ⟨(A.clique.1 x hx'.1).1.le,A.active x hx'.1 hx'.2⟩
  · intro v
    have sub' : (oddOffsets (insert 0 Q) r).filter (fun x => (r+x)%8=v) ⊆
        (insert 0 Q).filter (fun x => x%2=0) := by
      intro x hx
      obtain ⟨hx,_⟩ := mem_filter.mp hx
      obtain ⟨hx,ho⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,by omega⟩
    have := (card_le_card sub').trans A.evenSize
    omega
  · have hc := card_le_card fourSub
    rw [card_erase_of_mem hr,A.card] at hc
    omega
theorem alternating_insert {t j : ℕ} {p : ℤ → Prop} {Q : Finset ℤ} {r s z : ℤ}
    (A : Alternating t j p Q r s) (hz : z%8=r%8)
    (low : 16*(t:ℤ)*4^j < z) (high : z ≤ 24*(t:ℤ)*4^j)
    (cl : IsClique p (insert z Q)) : Alternating t (j+1) p (insert z Q) s r := by
  have ro := A.rodd
  have so := A.sodd
  have rs := A.sum
  have hn : (0:ℤ) ≤ (t:ℤ)*4^j := by positivity
  have zn : z ∉ Q := by intro h; have := A.bound z h; nlinarith
  have zo : z%2=1 := by omega
  refine ⟨cl,?_,?_,so,ro,by omega,?_,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem zn,A.card]
  · intro x hx
    rw [pow_succ]
    rcases mem_insert.mp hx with rfl | hx
    · nlinarith
    · have := A.bound x hx; nlinarith
  · intro x hx odd
    rcases mem_insert.mp hx with rfl | hx
    · exact Or.inr hz
    · exact (A.classes x hx odd).symm
  · obtain ⟨x,hx,hmod⟩ := A.smem
    exact ⟨x,mem_insert_of_mem hx,hmod⟩
  · exact ⟨z,mem_insert_self _ _,hz⟩
  · intro x hx hs
    have xQ : x ∈ Q := (mem_insert.mp hx).resolve_left (by intro he; subst x; omega)
    have := A.bound x xQ
    rw [pow_succ]
    nlinarith
  · have eq : ((insert 0 (insert z Q)).filter (fun x => x%2=0)) =
        ((insert 0 Q).filter (fun x => x%2=0)) := by
      rw [insert_comm 0 z,filter_insert]
      simp only [show ¬z%2=0 by omega,if_false]
    rw [eq]
    exact A.evenSize
theorem alternating_initial {t : ℕ} {p : ℤ → Prop} {Q : Finset ℤ} {r s : ℤ}
    (cl : IsClique p Q) (card : Q.card=6) (bound : ∀ x ∈ Q, x ≤ 512*(t:ℤ))
    (ro : r%2=1) (so : s%2=1) (rs : (r+s)%8=4)
    (classes : ∀ x ∈ Q, x%2=1 → x%8=r%8 ∨ x%8=s%8)
    (rm : ∃ x ∈ Q, x%8=r%8) (sm : ∃ x ∈ Q, x%8=s%8)
    (active : ∀ x ∈ Q, x%8=r%8 → x ≤ 128*(t:ℤ)) : Alternating t 3 p Q r s := by
  refine ⟨cl,card,?_,ro,so,rs,classes,rm,sm,?_,?_⟩
  · intro x hx; norm_num; convert bound x hx using 1 <;> ring
  · intro x hx hr; norm_num; convert active x hx hr using 1 <;> ring
  · obtain ⟨x,hx,xr⟩ := rm
    obtain ⟨y,hy,ys⟩ := sm
    have xo : x%2=1 := by omega
    have yo : y%2=1 := by omega
    have ne : y ≠ x := by intro he; subst y; omega
    have zero : (0:ℤ) ∉ Q := by intro h; have := (cl.1 0 h).1; omega
    have sub : (insert 0 Q).filter (fun z => z%2=0) ⊆ ((insert 0 Q).erase x).erase y := by
      intro z hz
      obtain ⟨hz,ze⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨by intro he; subst z; omega,
        mem_erase.mpr ⟨by intro he; subst z; omega,hz⟩⟩
    have hc := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,mem_insert_of_mem hy⟩),
      card_erase_of_mem (mem_insert_of_mem hx),card_insert_of_notMem zero,card] at hc
    exact hc
end OMA.GSrcLean
end

-- from module GSLowBudget
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
def Fone (t : ℕ) (p : ℤ → Prop) (x : ℤ) : Prop :=
  0 < x ∧ x ≤ 8*(t:ℤ) ∧ p (4*x)
def lambdaOne (t : ℕ) (p : ℤ → Prop) : ℤ :=
  count (16*(t:ℤ)) (32*(t:ℤ)) (oddHole p) +
  count 0 (16*(t:ℤ)) (fun x => oddZ x ∧ blank p x) +
  count (64*(t:ℤ)) (128*(t:ℤ)) (oddHole p) +
  count (32*(t:ℤ)) (64*(t:ℤ)) (blank p)
def excessOne (t : ℕ) (p : ℤ → Prop) : ℤ := count 0 (128*(t:ℤ)) p-85*t
theorem lambda_identity {t : ℕ} {p : ℤ → Prop} (ind : independent p) :
    count 0 (8*(t:ℤ)) (fun x => p (4*x)) = 5*t+excessOne t p+lambdaOne t p := by
  have low := lower_identity (t := (t:ℤ)) (by positivity) p ind
  have top := interval_budget (t := 4*(t:ℤ)) (by positivity) p ind
  norm_num [← mul_assoc] at top
  unfold excessOne lambdaOne
  linarith
theorem noFour_of_no_clique {f : ℤ → Prop} (free : NoClique f 4) : noFour f := by
  intro a b c ha hb hc tr y hy1 hy2 hy3 hall
  have cl := OMA.TheoremG.triangle_is_clique ha hb hc tr
  have card : ({a,b,c}:Finset ℤ).card=3 := by
    obtain ⟨_,_,_,hab,hac,hbc,_⟩ := tr
    simp [hab,hac,hbc]
  have yn : y ∉ ({a,b,c}:Finset ℤ) := by simp; omega
  apply free (insert y {a,b,c})
  · rw [card_insert_of_notMem yn,card]
  · apply OMA.TheoremG.clique_insert cl (by omega)
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simpa using hall.1
    · exact hall.2.1
    · exact hall.2.2.1
    · exact hall.2.2.2
theorem eventual_c5_of_four_free (η : ℚ) (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, ∀ p, independent p → NoClique (Fone t p) 4 →
      (lambdaOne t p+excessOne t p:ℚ) ≤ (t:ℚ)/4+η*t := by
  have large : ∀ᶠ t : ℕ in atTop, (42:ℚ)/η ≤ t :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [OMA.TheoremG.scaled_err_small 40 (c := η/2000) (by positivity),
    large, eventually_gt_atTop 0] with t herr hlarge ht
  intro p ind free
  let s := t/4+1
  have low : 8*t ≤ 32*s := by dsimp [s]; omega
  have high : 32*s ≤ 40*t := by dsimp [s]; omega
  have small : 4*s ≤ t+4 := by dsimp [s]; omega
  have smallQ : 4*(s:ℚ) ≤ (t:ℚ)+4 := by exact_mod_cast small
  have indF : independent (Fone t p) := by
    intro x hx h1 h2
    apply ind (4*x) (by omega) h1.2.2
    convert h2.2.2 using 1 <;> ring
  have ub := finite_four s (Fone t p) indF (noFour_of_no_clique free)
  have equ : count 0 (8*(t:ℤ)) (fun x => p (4*x)) = count 0 (8*(t:ℤ)) (Fone t p) := by
    apply count_eq
    intro x hx hx'
    exact ⟨fun hp => ⟨hx,hx',hp⟩, fun hp => hp.2.2⟩
  have mono := count_subinterval (l := 0) (r := 8*(t:ℤ)) (L := 0) (R := (32*s:ℕ))
    le_rfl (by exact_mod_cast low) (Fone t p)
  rw [← equ] at mono
  have total := mono.trans ub
  have totalQ : (count 0 (8*(t:ℤ)) (fun x => p (4*x)):ℚ) ≤ 21*(s:ℚ)+1000*(err (32*s):ℚ) := by
    exact_mod_cast total
  have er : (err (32*s):ℚ) ≤ err (40*t) := by exact_mod_cast OMA.TheoremG.err_mono high
  have large' := (div_le_iff₀ hη).mp hlarge
  have ident := lambda_identity (t := t) ind
  have identQ : (count 0 (8*(t:ℤ)) (fun x => p (4*x)):ℚ) =
      5*(t:ℚ)+(excessOne t p:ℚ)+lambdaOne t p := by exact_mod_cast ident
  linarith
end
end OMA.GSrcLean
end

-- from module GSLowCollision
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
structure LowClass (t : ℕ) (Q S : Finset ℤ) (κ d0 d1 : ℤ) : Prop where
  relation : RelationClass (insert 0 Q) S κ
  low : 0 ≤ d0
  order : d0 ≤ d1
  offsets : ∀ d ∈ S, d0 ≤ d ∧ d ≤ d1
  bounds :
    (S.card ≤ 1 ∧ d1 ≤ 24*(t:ℤ) ∧
      (∀ v : ℤ, ((oddOffsets (insert 0 Q) κ).filter (fun d => (κ+d)%8=v)).card ≤ 5) ∧
      (fourOffsets (insert 0 Q) κ).card ≤ 5) ∨
    (S.card ≤ 2 ∧ d1 ≤ 8*(t:ℤ) ∧
      (∀ v : ℤ, ((oddOffsets (insert 0 Q) κ).filter (fun d => (κ+d)%8=v)).card ≤ 3) ∧
      (fourOffsets (insert 0 Q) κ).card ≤ 1)
def LowExtension (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ Q S : Finset ℤ, ∀ κ d0 d1 : ℤ,
    IsClique p Q → (∀ x ∈ Q, x ≤ 128*(t:ℤ)) → LowClass t Q S κ d0 d1 →
    ∃ z : ℤ, z%8=κ%8 ∧ 256*(t:ℤ) < z ∧
      z ≤ 384*(t:ℤ)-(d1-d0) ∧ IsClique p (insert z Q)
end
end OMA.GSrcLean
end

-- from module GSForcing
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem doubled_class_count {a b l r d κ c : ℤ} {p : ℤ → Prop}
    (hc : (2*c)%8=(κ+d)%8) (low : l ≤ 2*a-d) (high : 2*b-d ≤ r) :
    count a b (fun q => q%4=c%4 ∧ p (2*q)) ≤
      count l r (fun z => z%8=κ%8 ∧ p (z+d)) := by
  have eq1 : count a b (fun q => q%4=c%4 ∧ p (2*q)) =
      count (2*a) (2*b) (fun x => x%2=0 ∧ (x%8=(2*c)%8 ∧ p x)) := by
    rw [count_dilate _ _ 2 (by decide), show 2*a/2=a by omega, show 2*b/2=b by omega]
    apply count_eq
    intro q _ _
    constructor <;> rintro ⟨h,hp⟩ <;> exact ⟨by omega,hp⟩
  have eq2 : count (2*a) (2*b) (fun x => x%2=0 ∧ (x%8=(2*c)%8 ∧ p x)) =
      count (2*a-d) (2*b-d) (fun z => z%8=κ%8 ∧ p (z+d)) := by
    have hs := count_shift (2*a-d) (2*b-d) d (fun x => x%2=0 ∧ (x%8=(2*c)%8 ∧ p x))
    rw [show 2*a-d+d=2*a by ring, show 2*b-d+d=2*b by ring] at hs
    rw [← hs]
    apply count_eq
    intro z _ _
    constructor
    · rintro ⟨_,h,hp⟩; exact ⟨by omega,hp⟩
    · rintro ⟨h,hp⟩; exact ⟨by omega,by omega,hp⟩
  rw [eq1,eq2]
  exact count_subinterval low high _
end
end OMA.GSrcLean
end

-- from module GSLowKernels
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem persistent_initial {t : ℕ} {p : ℤ → Prop} {Q : Finset ℤ} {κ : ℤ}
    (cl : IsClique p Q) (card : Q.card=6) (bound : ∀ d ∈ Q, d ≤ 512*(t:ℤ))
    (kc : κ%4=2) (classes : ∀ d ∈ Q, d%4=2 → d%8=κ%8)
    (fourBound : ∀ d ∈ Q, d%4=0 → d ≤ 128*(t:ℤ))
    (fourSize : (Q.filter (fun d => d%4=0)).card ≤ 4)
    (oddNonempty : (Q.filter oddZ).Nonempty) (oddSize : (Q.filter oddZ).card ≤ 5) :
    Persistent t 3 p Q (insert 0 (Q.filter (fun d => d%4=0))) κ (128*(t:ℤ)) := by
  refine ⟨cl,card,?_,kc,classes,rfl,?_,?_,?_,oddNonempty,oddSize⟩
  · intro d hd; convert bound d hd using 1 <;> ring
  · intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · positivity
    · exact fourBound d (mem_filter.mp hd).1 (mem_filter.mp hd).2
  · norm_num; ring_nf; rfl
  · have := card_insert_le 0 (Q.filter (fun d => d%4=0)); omega
theorem low_singleton_class {t : ℕ} {p : ℤ → Prop} {Q : Finset ℤ} {κ d : ℤ}
    (cl : IsClique p Q) (card : Q.card=5)
    (rel : RelationClass (insert 0 Q) {d} κ) (dp : 0 ≤ d) (small : d ≤ 24*(t:ℤ)) :
    LowClass t Q {d} κ d d := by
  have zero : (0:ℤ) ∉ Q := by intro h; have := (cl.1 0 h).1; omega
  have dm : d ∈ insert 0 Q := rel.subset (mem_singleton_self _)
  have bad : (κ+d)%4=2 := (rel.bad d dm).mp (mem_singleton_self _)
  have ec : ((insert 0 Q).erase d).card=5 := by
    rw [card_erase_of_mem dm,card_insert_of_notMem zero,card]
  have oddSub : oddOffsets (insert 0 Q) κ ⊆ (insert 0 Q).erase d := by
    intro x hx
    obtain ⟨hx,hm⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨by intro he; subst x; omega,hx⟩
  have fourSub : fourOffsets (insert 0 Q) κ ⊆ (insert 0 Q).erase d := by
    intro x hx
    obtain ⟨hx,hm⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨by intro he; subst x; omega,hx⟩
  refine ⟨rel,dp,le_rfl,?_,Or.inl ⟨by simp,small,?_,?_⟩⟩
  · intro x hx; simp only [mem_singleton] at hx; subst x; exact ⟨le_rfl,le_rfl⟩
  · intro v
    calc _ ≤ (oddOffsets (insert 0 Q) κ).card := card_filter_le _ _
         _ ≤ ((insert 0 Q).erase d).card := card_le_card oddSub
         _ = 5 := ec
  · exact (card_le_card fourSub).trans_eq ec
end
end OMA.GSrcLean
end

-- from module GSSClimb
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
theorem persistent_shape {t j0 m : ℕ} {p : ℤ → Prop} {Q S : Finset ℤ} {κ d1 : ℤ}
    (hj : j0 ≤ m)
    (ext : ∀ j : ℕ, j0 ≤ j → j ≤ m → ExtensionAt t p j)
    (P : Persistent t j0 p Q S κ d1) : OMA.AllK.SH p m t := by
  have climb : ∀ j : ℕ, j0 ≤ j → j ≤ m → ∃ Q' : Finset ℤ, Persistent t j p Q' S κ d1 := by
    intro j hle
    induction j, hle using Nat.le_induction with
    | base => intro _; exact ⟨Q,P⟩
    | succ j hle ih =>
      intro hjm
      obtain ⟨Q',P'⟩ := ih (by omega)
      obtain ⟨z,hz,low,high,cl⟩ := ext j hle (by omega) Q' S κ 0 d1
        P'.clique P'.bound (persistent_safe P')
      exact ⟨insert z Q',persistent_insert P' hz low (by simpa using high) cl⟩
  obtain ⟨Q',P'⟩ := climb m hj le_rfl
  obtain ⟨z,hz,low,high,cl⟩ := ext m hj le_rfl Q' S κ 0 d1
    P'.clique P'.bound (persistent_safe P')
  have nonneg : 0 ≤ d1 := P'.offsetBound 0 (by rw [P'.offsets]; simp)
  exact ⟨Q',z,P'.card,cl,P'.bound,low,by linarith⟩
theorem persistent_impossible {t j0 m : ℕ} {p : ℤ → Prop} {Q S : Finset ℤ} {κ d1 : ℤ}
    (hj : j0 ≤ m) (free : ¬OMA.AllK.SH p m t)
    (ext : ∀ j : ℕ, j0 ≤ j → j ≤ m → ExtensionAt t p j)
    (P : Persistent t j0 p Q S κ d1) : False :=
  free (persistent_shape hj ext P)
theorem alternating_shape {t m : ℕ} {p : ℤ → Prop} {Q : Finset ℤ} {r s : ℤ}
    (hm : 3 ≤ m) (ext : ∀ j, 3 ≤ j → j ≤ m → ExtensionAt t p j)
    (A : Alternating t 3 p Q r s) : OMA.AllK.SH p m t := by
  have climb : ∀ j, 3 ≤ j → j ≤ m → ∃ Q' r' s', Alternating t j p Q' r' s' := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => intro _; exact ⟨Q,r,s,A⟩
    | succ j hj ih =>
      intro hjm
      obtain ⟨Q',r',s',A'⟩ := ih (by omega)
      obtain ⟨z,hz,low,high,cl⟩ := ext j hj (by omega) Q'
        (Q'.filter (fun x => x%8=r'%8)) r' 0 (2*(t:ℤ)*4^j)
        A'.clique A'.bound (alternating_safe hj A')
      refine ⟨insert z Q',s',r',alternating_insert A' hz low ?_ cl⟩
      have : (0:ℤ) ≤ 2*(t:ℤ)*4^j := by positivity
      linarith
  obtain ⟨Q',r',s',A'⟩ := climb m hm le_rfl
  obtain ⟨z,hz,low,high,cl⟩ := ext m hm le_rfl Q'
    (Q'.filter (fun x => x%8=r'%8)) r' 0 (2*(t:ℤ)*4^m)
    A'.clique A'.bound (alternating_safe hm A')
  have : (0:ℤ) ≤ 2*(t:ℤ)*4^m := by positivity
  exact ⟨Q',z,A'.card,cl,A'.bound,low,by linarith⟩
theorem alternating_impossible {t m : ℕ} {p : ℤ → Prop} {Q : Finset ℤ} {r s : ℤ}
    (hm : 3 ≤ m) (free : ¬OMA.AllK.SH p m t)
    (ext : ∀ j, 3 ≤ j → j ≤ m → ExtensionAt t p j)
    (A : Alternating t 3 p Q r s) : False :=
  free (alternating_shape hm ext A)
end OMA.GSrcLean.Shaped
end

-- from module GSTriangle
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
theorem centered_gap_bound {t : ℕ} {f : ℤ → Prop} {s z : ℤ}
    (ind : independent f) (hs : 0 ≤ s) (hs' : s ≤ 4*(t:ℤ))
    (gap : ∀ x : ℤ, 4*(t:ℤ) ≤ x → x < 4*t+s → ¬f x) (hz : z ≤ 4*(t:ℤ)+s) :
    4*z ≤ 48*(t:ℤ)-6*count 0 (8*(t:ℤ)) f+err (8*t) := by
  let r : ℤ := 4*(t:ℤ)+max 0 (s-1)
  have cap := capacity (t := 4*(t:ℤ)) (by positivity) f ind
  rw [show 2*(4*(t:ℤ))=8*t by ring] at cap
  have blank0 := count_nonneg 0 (4*(t:ℤ)) (fun x => Good x ∧ blank f x)
  have full := good_count (N := 8*t) (l := 0) (r := 8*(t:ℤ)) le_rfl (by positivity) (by push_cast; rfl)
  have missing := good_count (N := 8*t) (l := 4*(t:ℤ)) (r := r)
    (by positivity) (by dsimp [r]; omega) (by dsimp [r]; push_cast; omega)
  rw [abs_le] at full missing
  have eqcount : count (4*(t:ℤ)) r Good = count (4*(t:ℤ)) r (gHole f) := by
    apply count_eq
    intro x hx hx'
    have absent := gap x hx.le (by dsimp [r] at hx'; omega)
    exact ⟨fun hg => ⟨hg,absent⟩, And.left⟩
  have sub := count_subinterval (l := 4*(t:ℤ)) (r := r) (L := 4*(t:ℤ)) (R := 8*(t:ℤ))
    le_rfl (by dsimp [r]; omega) (gHole f)
  rw [← eqcount] at sub
  have length : s-1 ≤ r-4*(t:ℤ) := by dsimp [r]; omega
  unfold err
  linarith
def SmallTriangle (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∃ a b c : ℤ, 0 < a ∧ a < b ∧ b < c ∧ (4:ℤ) ∣ a ∧ (4:ℤ) ∣ b ∧ (4:ℤ) ∣ c ∧
    tri p a b c ∧ c ≤ 18*(t:ℤ)-6*lambdaOne t p-6*excessOne t p+err (8*t)
theorem small_triangle_of_rich {t : ℕ} {p : ℤ → Prop} (ind : independent p)
    (rich : 20*(t:ℤ)+24 < 4*count 0 (8*(t:ℤ)) (fun x => p (4*x))) : SmallTriangle t p := by
  have rich' : 20*(t:ℤ)+24 < 4*count 0 (8*t:ℕ) (fun x => p (4*x)) := by simpa using rich
  obtain ⟨s,a,b,z,hs,hs',gap,ha,hab,hbz,hz,tr⟩ := local_triangle rich'
  have upper := centered_gap_bound (independent_four ind) hs hs' gap hz
  have identity := lambda_identity (t := t) ind
  refine ⟨4*a,4*b,4*z,by omega,by omega,by omega,dvd_mul_right _ _,dvd_mul_right _ _,
    dvd_mul_right _ _,?_,?_⟩
  · obtain ⟨pa,pb,pz,ab,az,bz,pab,paz,pbz⟩ := tr
    refine ⟨pa,pb,pz,by omega,by omega,by omega,?_,?_,?_⟩
    · convert pab using 1 <;> ring
    · convert paz using 1 <;> ring
    · convert pbz using 1 <;> ring
  · linarith
end OMA.GSrcLean
end

-- from module GSMixed
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem level_one_six_count {t : ℕ} {p : ℤ → Prop} {e f o o' o'' : ℤ}
    (ht : 1024 ≤ t) (budget : 3*holes t 1 p ≤ t)
    (ep : 0 ≤ e) (fp : 0 ≤ f) (eb : e ≤ 24*(t:ℤ)) (fb : f ≤ 24*(t:ℤ))
    (ef : (4:ℤ) ∣ e) (ff : (4:ℤ) ∣ f)
    (op : 0 ≤ o) (op' : 0 ≤ o') (op'' : 0 ≤ o'')
    (ob : o ≤ 24*(t:ℤ)) (ob' : o' ≤ 24*(t:ℤ)) (ob'' : o'' ≤ 24*(t:ℤ))
    (oo : o%2=1) (oo' : o'%2=1) (oo'' : o''%2=1)
    (blocked : ∀ v, 64*(t:ℤ) < v → v ≤ 96*(t:ℤ) → v%4=0 →
      ¬(p v ∧ p (v+e) ∧ p (v+f) ∧ p (v+o) ∧ p (v+o') ∧ p (v+o''))) : False := by
  have ht0 : (0:ℤ) ≤ t := by positivity
  have ee : 4*(e/4)=e := by omega
  have fe : 4*(f/4)=f := by omega
  have tc := OMA.Six.tcount (p := p) (t := (t:ℤ)) (W := 24*(t:ℤ))
    (g1 := e/4) (g2 := f/4) (o1 := o) (o2 := o') (o3 := o'') (δ := (t:ℤ)/2) 8 ht0
    ⟨by omega,le_rfl⟩ ⟨by omega,by omega,by omega,by omega⟩
    ⟨oo,oo',oo'',op,op',op'',by omega,by omega,by omega⟩
    ⟨by norm_num; omega,by norm_num; omega⟩ (by
      intro w hw hw' _ _ _ hall
      apply blocked (4*w) (by omega) (by omega) (by omega)
      simpa only [add_zero,ee,fe] using hall)
  have parts := hole_parts (l := 64*(t:ℤ)) (r := 128*(t:ℤ)) (by positivity) p
  have he : count (64*(t:ℤ)) (128*(t:ℤ)) (gHole p) = holes t 1 p := by
    unfold holes; congr 1 <;> ring
  rw [he] at parts
  omega
end
end OMA.GSrcLean
end

-- from module GSShortTriangle
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical

 theorem lambda_nonneg (t : ℕ) (p : ℤ → Prop) : 0 ≤ lambdaOne t p := by
  unfold lambdaOne
  exact add_nonneg (add_nonneg (add_nonneg (count_nonneg _ _ _) (count_nonneg _ _ _))
    (count_nonneg _ _ _)) (count_nonneg _ _ _)
end OMA.GSrcLean
end

-- from module GSMixedShapes
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
def TwoOddFour (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ o o' e f : ℤ, IsClique p {o,o',e,f} → ({o,o',e,f} : Finset ℤ).card=4 →
    o%2=1 → o'%2=1 → o%4≠o'%4 → (4:ℤ) ∣ e → (4:ℤ) ∣ f →
    o ≤ 8*(t:ℤ) → o' ≤ 24*(t:ℤ) → e ≤ 24*(t:ℤ) → f ≤ 24*(t:ℤ) → False
def ThreeOddFour (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ o o' y e : ℤ, IsClique p {o,o',y,e} → ({o,o',y,e} : Finset ℤ).card=4 →
    o%2=1 → o'%2=1 → y%2=1 → o%4=o'%4 → o%4≠y%4 → (4:ℤ) ∣ e →
    o ≤ 8*(t:ℤ) → o' ≤ 8*(t:ℤ) → e ≤ 8*(t:ℤ) → y ≤ 24*(t:ℤ) → False
end
end OMA.GSrcLean
end

-- from module GSZero
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
def ZeroShapes (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ K : Finset ℤ, ∀ κ : ℤ, IsClique p K → K.card=4 →
    (∀ d ∈ K, d ≤ 24*(t:ℤ)) → κ%4=2 →
    (∀ d ∈ K, d%2=0 → d%8=κ%8) →
    (K.filter oddZ).Nonempty → (K.filter oddZ).card ≤ 3 →
    (∀ v : ℤ, ((oddOffsets K κ).filter (fun d => (κ+d)%8=v)).card ≤ 2) →
    (fourOffsets K κ).card ≤ 2 → False
end
end OMA.GSrcLean
end

-- from module GSASExclusion
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
def ASBound (η : ℚ) (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ o y a b : ℤ, IsClique p {o,y,a,b} → ({o,y,a,b} : Finset ℤ).card=4 →
    o%2=1 → y%8=(4-o)%8 → a%4=2 → b%2=0 →
    o ≤ 8*(t:ℤ) → a ≤ 8*(t:ℤ) → b ≤ 8*(t:ℤ) → 16*(t:ℤ) < y → y ≤ 24*(t:ℤ) →
    47*(t:ℚ)-52*η*t-2*(err (8*t):ℚ)-40 ≤ (y:ℚ)+3*o
end
end OMA.GSrcLean
end

-- from module GSZeroShapes
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem zero_two_odd {t : ℕ} {p : ℤ → Prop} {o y a b : ℤ}
    (zero : ZeroShapes t p) (cl : IsClique p {o,y,a,b})
    (card : ({o,y,a,b} : Finset ℤ).card=4)
    (oo : o%2=1) (yo : y%2=1) (am : a%4=2) (bm : b%4=2) (same : a%8=b%8)
    (ob : o ≤ 24*(t:ℤ)) (yb : y ≤ 24*(t:ℤ)) (ab : a ≤ 24*(t:ℤ)) (bb : b ≤ 24*(t:ℤ)) : False := by
  let K : Finset ℤ := {o,y,a,b}
  have pairSize : ({o,y} : Finset ℤ).card ≤ 2 := by
    have := card_insert_le o ({y} : Finset ℤ); simpa using this
  have oddSub : K.filter oddZ ⊆ {o,y} := by
    intro d hd
    obtain ⟨hd,hm⟩ := mem_filter.mp hd
    simp only [K,mem_insert,mem_singleton] at hd
    dsimp [oddZ] at hm
    simp only [mem_insert,mem_singleton]
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  apply zero K a cl card
    (by intro d hd; simp only [K,mem_insert,mem_singleton] at hd; rcases hd with rfl | rfl | rfl | rfl <;> assumption)
    am
    (by intro d hd he; simp only [K,mem_insert,mem_singleton] at hd; rcases hd with rfl | rfl | rfl | rfl <;> omega)
    ⟨o,mem_filter.mpr ⟨by simp [K],oo⟩⟩ (by have := (card_le_card oddSub).trans pairSize; omega)
  · intro v
    have sub : (oddOffsets K a).filter (fun d => (a+d)%8=v) ⊆ {o,y} := by
      intro d hd
      obtain ⟨hd,_⟩ := mem_filter.mp hd
      obtain ⟨hd,hm⟩ := mem_filter.mp hd
      apply oddSub
      exact mem_filter.mpr ⟨hd,by dsimp [oddZ]; omega⟩
    exact (card_le_card sub).trans pairSize
  · have sub : fourOffsets K a ⊆ {a,b} := by
      intro d hd
      obtain ⟨hd,hm⟩ := mem_filter.mp hd
      simp only [K,mem_insert,mem_singleton] at hd
      simp only [mem_insert,mem_singleton]
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    have pair : ({a,b} : Finset ℤ).card ≤ 2 := by
      have := card_insert_le a ({b} : Finset ℤ); simpa using this
    exact (card_le_card sub).trans pair
theorem zero_three_odd {t : ℕ} {p : ℤ → Prop} {o o' y a : ℤ}
    (zero : ZeroShapes t p) (cl : IsClique p {o,o',y,a})
    (card : ({o,o',y,a} : Finset ℤ).card=4)
    (oo : o%2=1) (oo' : o'%2=1) (yo : y%2=1) (same : o%4=o'%4) (diff : o%4≠y%4) (am : a%4=2)
    (ob : o ≤ 24*(t:ℤ)) (ob' : o' ≤ 24*(t:ℤ)) (yb : y ≤ 24*(t:ℤ)) (ab : a ≤ 24*(t:ℤ)) : False := by
  let K : Finset ℤ := {o,o',y,a}
  have pairSize : ({o,o'} : Finset ℤ).card ≤ 2 := by
    have := card_insert_le o ({o'} : Finset ℤ); simpa using this
  have oddSub : K.filter oddZ ⊆ {o,o',y} := by
    intro d hd
    obtain ⟨hd,hm⟩ := mem_filter.mp hd
    simp only [K,mem_insert,mem_singleton] at hd
    dsimp [oddZ] at hm
    simp only [mem_insert,mem_singleton]
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  have tripleSize : ({o,o',y} : Finset ℤ).card ≤ 3 := by
    have h1 := card_insert_le o ({o',y} : Finset ℤ)
    have h2 := card_insert_le o' ({y} : Finset ℤ)
    simp only [card_singleton] at h2
    omega
  apply zero K a cl card
    (by intro d hd; simp only [K,mem_insert,mem_singleton] at hd; rcases hd with rfl | rfl | rfl | rfl <;> assumption)
    am
    (by intro d hd he; simp only [K,mem_insert,mem_singleton] at hd; rcases hd with rfl | rfl | rfl | rfl <;> omega)
    ⟨o,mem_filter.mpr ⟨by simp [K],oo⟩⟩ ((card_le_card oddSub).trans tripleSize)
  · intro v
    by_cases hyv : (a+y)%8=v
    · have sub : (oddOffsets K a).filter (fun d => (a+d)%8=v) ⊆ {y} := by
        intro d hd
        obtain ⟨hd,hv⟩ := mem_filter.mp hd
        obtain ⟨hd,hm⟩ := mem_filter.mp hd
        simp only [K,mem_insert,mem_singleton] at hd
        simp only [mem_singleton]
        rcases hd with rfl | rfl | rfl | rfl <;> omega
      have := card_le_card sub
      simp only [card_singleton] at this
      omega
    · have sub : (oddOffsets K a).filter (fun d => (a+d)%8=v) ⊆ {o,o'} := by
        intro d hd
        obtain ⟨hd,hv⟩ := mem_filter.mp hd
        obtain ⟨hd,hm⟩ := mem_filter.mp hd
        simp only [K,mem_insert,mem_singleton] at hd
        simp only [mem_insert,mem_singleton]
        rcases hd with rfl | rfl | rfl | rfl <;> omega
      exact (card_le_card sub).trans pairSize
  · have sub : fourOffsets K a ⊆ {a} := by
      intro d hd
      obtain ⟨hd,hm⟩ := mem_filter.mp hd
      simp only [K,mem_insert,mem_singleton] at hd
      simp only [mem_singleton]
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    have := card_le_card sub
    simp only [card_singleton] at this
    omega
end
end OMA.GSrcLean
end

-- from module GSBottomCounts
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem bottom_completion {t : ℕ} {p : ℤ → Prop} {a b c y : ℤ}
    (tr : BottomTriangle t p a b c) (yl : 16*(t:ℤ) < y) (yb : y ≤ 24*(t:ℤ))
    (hall : p y ∧ p (y+a) ∧ p (y+b) ∧ p (y+c)) :
    IsClique p {y,a,b,c} ∧ ({y,a,b,c} : Finset ℤ).card=4 := by
  have ht0 : (0:ℤ) ≤ t := by positivity
  have yp : 0 < y := by omega
  have yn : y ∉ ({a,b,c} : Finset ℤ) := by
    simp only [mem_insert,mem_singleton,not_or]
    have := tr.ale; have := tr.ble; have := tr.cle
    exact ⟨by omega,by omega,by omega⟩
  constructor
  · apply OMA.TheoremG.clique_insert (OMA.TheoremG.triangle_is_clique tr.apos tr.bpos tr.cpos tr.triangle) yp
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simpa using hall.1
    · exact hall.2.1
    · exact hall.2.2.1
    · exact hall.2.2.2
  · rw [card_insert_of_notMem yn]
    obtain ⟨_,_,_,hab,hac,hbc,_⟩ := tr.triangle
    simp [hab,hac,hbc]
theorem bottom_single_pos_count {t : ℕ} {p : ℤ → Prop} {a b c : ℤ}
    (tr : BottomTriangle t p a b c) (ae : a%2=0) (be : b%2=0) (co : c%2=1)
    (blocked : ∀ y, 16*(t:ℤ) < y → y ≤ 24*(t:ℤ) → PosGood (y+c) →
      ¬(p y ∧ p (y+a) ∧ p (y+b) ∧ p (y+c))) :
    8*(t:ℤ)-err (128*t) ≤ 18*holes t 0 p := by
  obtain ⟨ap,bp,cp,ab,bb,cb,_⟩ := tr
  have ht0 : (0:ℤ) ≤ t := by positivity
  have charged := charge4S (p := p) (S := fun y => PosGood (y+c))
    (P1 := oddZ) (P2 := oddZ) (P3 := oddZ) (P4 := PosGood)
    (i := 0) (j := a) (k := b) (m := c)
    (l := 16*(t:ℤ)) (r := 24*(t:ℤ)) (L := 16*(t:ℤ)) (R := 32*(t:ℤ))
    ⟨by omega,by omega,by omega,by omega⟩ ⟨by omega,by omega,by omega,by omega⟩
    (by intro y yl yr pg hall; apply blocked y yl yr pg; simpa only [add_zero] using hall)
    (by intro y _ _ pg; have := pg.1; refine ⟨?_,?_,?_,pg⟩ <;> dsimp [oddZ] <;> omega)
  have lower := pos_low (n := 128*t) ht0 (by push_cast; rfl) ⟨cp.le,cb⟩
    (r := 24*(t:ℤ)) ⟨by omega,le_rfl⟩
  have parts := hole_parts (l := 16*(t:ℤ)) (r := 32*(t:ℤ)) (by positivity) p
  have nonneg := count_nonneg (16*(t:ℤ)) (32*(t:ℤ)) (posHole p)
  change _ ≤ count _ _ (oddHole p)+count _ _ (oddHole p)+count _ _ (oddHole p)+count _ _ (posHole p) at charged
  simp only [holes,pow_zero,mul_one]
  omega
theorem bottom_pair_pos_count {t : ℕ} {p : ℤ → Prop} {a b c : ℤ}
    (tr : BottomTriangle t p a b c) (ae : a%2=0) (bo : b%2=1) (co : c%2=1) (same : b%4=c%4)
    (blocked : ∀ y, 16*(t:ℤ) < y → y ≤ 24*(t:ℤ) → PosGood (y+b) ∧ PosGood (y+c) →
      ¬(p y ∧ p (y+a) ∧ p (y+b) ∧ p (y+c))) :
    8*(t:ℤ)-4*err (128*t)-9 ≤ 24*holes t 0 p := by
  obtain ⟨ap,bp,cp,ab,bb,cb,_⟩ := tr
  have ht0 : (0:ℤ) ≤ t := by positivity
  have charged := charge4S (p := p) (S := fun y => PosGood (y+b) ∧ PosGood (y+c))
    (P1 := oddZ) (P2 := oddZ) (P3 := PosGood) (P4 := PosGood)
    (i := 0) (j := a) (k := b) (m := c)
    (l := 16*(t:ℤ)) (r := 24*(t:ℤ)) (L := 16*(t:ℤ)) (R := 32*(t:ℤ))
    ⟨by omega,by omega,by omega,by omega⟩ ⟨by omega,by omega,by omega,by omega⟩
    (by intro y yl yr pg hall; apply blocked y yl yr pg; simpa only [add_zero] using hall)
    (by intro y _ _ pg; have := pg.1.1; refine ⟨?_,?_,pg.1,pg.2⟩ <;> dsimp [oddZ] <;> omega)
  have lower := pos_pair (n := 128*t) ht0 (by push_cast; rfl) ⟨bp.le,bb⟩ ⟨cp.le,cb⟩ same
  have parts := hole_parts (l := 16*(t:ℤ)) (r := 32*(t:ℤ)) (by positivity) p
  change _ ≤ count _ _ (oddHole p)+count _ _ (oddHole p)+count _ _ (posHole p)+count _ _ (posHole p) at charged
  simp only [holes,pow_zero,mul_one]
  omega
theorem bottom_even_pair_count {t : ℕ} {p : ℤ → Prop} {a b c : ℤ}
    (tr : BottomTriangle t p a b c) (af : a%4=0) (bo : b%2=1) (co : c%2=1)
    (blocked : ∀ y, 16*(t:ℤ) < y → y ≤ 24*(t:ℤ) → PosGood y ∧ PosGood (y+a) →
      ¬(p y ∧ p (y+a) ∧ p (y+b) ∧ p (y+c))) :
    8*(t:ℤ)-4*err (128*t)-9 ≤ 24*holes t 0 p := by
  obtain ⟨ap,bp,cp,ab,bb,cb,_⟩ := tr
  have ht0 : (0:ℤ) ≤ t := by positivity
  have charged := charge4S (p := p) (S := fun y => PosGood y ∧ PosGood (y+a))
    (P1 := PosGood) (P2 := PosGood) (P3 := oddZ) (P4 := oddZ)
    (i := 0) (j := a) (k := b) (m := c)
    (l := 16*(t:ℤ)) (r := 24*(t:ℤ)) (L := 16*(t:ℤ)) (R := 32*(t:ℤ))
    ⟨by omega,by omega,by omega,by omega⟩ ⟨by omega,by omega,by omega,by omega⟩
    (by intro y yl yr pg hall; apply blocked y yl yr pg; simpa only [add_zero] using hall)
    (by intro y _ _ pg; have := pg.1.1; refine ⟨by simpa using pg.1,pg.2,?_,?_⟩ <;> dsimp [oddZ] <;> omega)
  have lower := pos_pair (n := 128*t) ht0 (by push_cast; rfl)
    ⟨le_refl 0,by omega⟩ ⟨ap.le,ab⟩ (by omega : (0:ℤ)%4=a%4)
  simp only [add_zero] at lower
  have parts := hole_parts (l := 16*(t:ℤ)) (r := 32*(t:ℤ)) (by positivity) p
  change _ ≤ count _ _ (posHole p)+count _ _ (posHole p)+count _ _ (oddHole p)+count _ _ (oddHole p) at charged
  simp only [holes,pow_zero,mul_one]
  omega
end
end OMA.GSrcLean
end

-- from module GSFamilies
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem families_from_shapes {t : ℕ} {p : ℤ → Prop}
    (zero : ZeroShapes t p) (two : TwoOddFour t p) (three : ThreeOddFour t p)
    (marginB : 18*holes t 0 p+err (128*t) < 8*(t:ℤ))
    (marginCD : 24*holes t 0 p+4*err (128*t)+9 < 8*(t:ℤ)) :
    FamilyBi t p ∧ FamilyBii t p ∧ FamilyCi t p ∧ FamilyCii t p ∧ FamilyD t p := by
  have ht0 : (0:ℤ) ≤ t := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b c tr af bf co
    have ap := tr.apos; have bp := tr.bpos; have cp := tr.cpos
    have ab := tr.ale; have bb := tr.ble; have cb := tr.cle
    have countBound := bottom_single_pos_count tr (by omega) (by omega) co (by
      intro y yl yr pg hall
      obtain ⟨cl,card⟩ := bottom_completion tr yl yr hall
      have order : ({y,a,b,c} : Finset ℤ) = {c,y,a,b} := by
        ext d; simp only [mem_insert,mem_singleton]; tauto
      rw [order] at cl card
      have ym := pos_mod pg (by omega)
      exact two c y a b cl card co (by omega) (by omega) (by omega) (by omega)
        cb yr (by omega) (by omega))
    omega
  · intro a b c tr am bm same co
    have ap := tr.apos; have bp := tr.bpos; have cp := tr.cpos
    have ab := tr.ale; have bb := tr.ble; have cb := tr.cle
    have countBound := bottom_single_pos_count tr (by omega) (by omega) co (by
      intro y yl yr pg hall
      obtain ⟨cl,card⟩ := bottom_completion tr yl yr hall
      have order : ({y,a,b,c} : Finset ℤ) = {c,y,a,b} := by
        ext d; simp only [mem_insert,mem_singleton]; tauto
      rw [order] at cl card
      have ym := pos_mod pg (by omega)
      exact zero_two_odd zero cl card co (by omega) am bm same (by omega) yr (by omega) (by omega))
    omega
  · intro a b c tr am bo co same
    have ap := tr.apos; have bp := tr.bpos; have cp := tr.cpos
    have ab := tr.ale; have bb := tr.ble; have cb := tr.cle
    have countBound := bottom_pair_pos_count tr (by omega) bo co same (by
      intro y yl yr pg hall
      obtain ⟨cl,card⟩ := bottom_completion tr yl yr hall
      have order : ({y,a,b,c} : Finset ℤ) = {b,c,y,a} := by
        ext d; simp only [mem_insert,mem_singleton]; tauto
      rw [order] at cl card
      have ym := pos_mod pg.1 (by omega)
      exact zero_three_odd zero cl card bo co (by omega) same (by omega) am
        (by omega) (by omega) yr (by omega))
    omega
  · intro a b c tr af bo co same
    have ap := tr.apos; have bp := tr.bpos; have cp := tr.cpos
    have ab := tr.ale; have bb := tr.ble; have cb := tr.cle
    have countBound := bottom_pair_pos_count tr (by omega) bo co same (by
      intro y yl yr pg hall
      obtain ⟨cl,card⟩ := bottom_completion tr yl yr hall
      have order : ({y,a,b,c} : Finset ℤ) = {b,c,y,a} := by
        ext d; simp only [mem_insert,mem_singleton]; tauto
      rw [order] at cl card
      have ym := pos_mod pg.1 (by omega)
      exact three b c y a cl card bo co (by omega) same (by omega) (by omega) bb cb ab yr)
    omega
  · intro a b c tr af bo co diff
    have ap := tr.apos; have bp := tr.bpos; have cp := tr.cpos
    have ab := tr.ale; have bb := tr.ble; have cb := tr.cle
    have countBound := bottom_even_pair_count tr af bo co (by
      intro y yl yr pg hall
      obtain ⟨cl,card⟩ := bottom_completion tr yl yr hall
      have order : ({y,a,b,c} : Finset ℤ) = {b,c,a,y} := by
        ext d; simp only [mem_insert,mem_singleton]; tauto
      rw [order] at cl card
      have ym := pos_mod pg.1 (by omega)
      exact two b c a y cl card bo co diff (by omega) (by omega) bb (by omega) (by omega) yr)
    omega
end
end OMA.GSrcLean
end

-- from module GSRemainingB
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem remaining_B_of_as {t : ℕ} {p : ℤ → Prop}
    (ht : 128 ≤ t) (asbound : ASBound (1/128) t p)
    (error : (err (8*t):ℚ) ≤ (t:ℚ)/16) (budget : (holes t 0 p:ℚ) ≤ (t:ℚ)/3) :
    FamilyBother t p := by
  intro a b c tr am be _ co
  have ht0 : (0:ℤ) ≤ t := by positivity
  have ap := tr.apos; have bp := tr.bpos; have cp := tr.cpos
  have ab := tr.ale; have bb := tr.ble; have cb := tr.cle
  let κ := 4-c
  have ko : κ%2=1 := by dsimp [κ]; omega
  have kc : (κ+c)%8=4 := by dsimp [κ]; omega
  have blocked : ∀ y, 16*(t:ℤ) < y → y ≤ 22*(t:ℤ) → y%8=κ%8 →
      ¬∀ d ∈ ({0,a,b,c} : Finset ℤ), p (y+d) := by
    intro y yl yr yk hall
    obtain ⟨cl,card⟩ := bottom_completion tr yl (by omega) (by
      refine ⟨?_,?_,?_,?_⟩
      · simpa using hall 0 (by simp)
      · exact hall a (by simp)
      · exact hall b (by simp)
      · exact hall c (by simp))
    have order : ({y,a,b,c} : Finset ℤ) = {c,y,a,b} := by
      ext d; simp only [mem_insert,mem_singleton]; tauto
    rw [order] at cl card
    have low := asbound c y a b cl card co yk am be cb ab bb yl (by omega)
    have yQ : (y:ℚ) ≤ 22*(t:ℚ) := by exact_mod_cast yr
    have cQ : (c:ℚ) ≤ 8*(t:ℚ) := by exact_mod_cast cb
    have tQ : (128:ℚ) ≤ t := by exact_mod_cast ht
    norm_num at low
    linarith
  have good : ∀ d ∈ ({0,a,b,c} : Finset ℤ), (κ+d)%2=1 ∨ (κ+d)%8=4 := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  have mult : ∀ v : ℤ,
      ((oddOffsets {0,a,b,c} κ).filter (fun d => (κ+d)%8=v)).card ≤ 2 := by
    intro v
    by_cases hv : v=κ%8
    · have sub : (oddOffsets {0,a,b,c} κ).filter (fun d => (κ+d)%8=v) ⊆ {0,b} := by
        intro d hd
        obtain ⟨hd,hm⟩ := mem_filter.mp hd
        obtain ⟨hd,ho⟩ := mem_filter.mp hd
        simp only [mem_insert,mem_singleton] at hd
        simp only [mem_insert,mem_singleton]
        rcases hd with rfl | rfl | rfl | rfl <;> omega
      have pairSize : ({0,b} : Finset ℤ).card ≤ 2 := by
        have := card_insert_le (0:ℤ) ({b} : Finset ℤ); simpa using this
      exact (card_le_card sub).trans pairSize
    · have sub : (oddOffsets {0,a,b,c} κ).filter (fun d => (κ+d)%8=v) ⊆ {a,b} := by
        intro d hd
        obtain ⟨hd,hm⟩ := mem_filter.mp hd
        obtain ⟨hd,ho⟩ := mem_filter.mp hd
        simp only [mem_insert,mem_singleton] at hd
        simp only [mem_insert,mem_singleton]
        rcases hd with rfl | rfl | rfl | rfl <;> omega
      have pairSize : ({a,b} : Finset ℤ).card ≤ 2 := by
        have := card_insert_le a ({b} : Finset ℤ); simpa using this
      exact (card_le_card sub).trans pairSize
  have fours : fourOffsets {0,a,b,c} κ = {c} := by
    ext d
    simp only [fourOffsets,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hd,hm⟩
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    · rintro rfl; exact ⟨by simp,kc⟩
  have charge := good_class_count (D := {0,a,b,c}) (κ := κ) (m := 2)
    (L := 16*(t:ℤ)) (R := 32*(t:ℤ)) (by
      intro d hd
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> constructor <;> omega) good mult blocked
  rw [fours,card_singleton] at charge
  have lower := mod_count (t := κ) (show 16*(t:ℤ) ≤ 22*(t:ℤ) by omega) (by decide : (0:ℤ)<8)
  have parts := odd_four_le_holes t 0 p
  have vn : 0 ≤ fourHoles t 0 p := count_nonneg _ _ _
  have counts : 6*(t:ℤ)-7 ≤ 16*holes t 0 p := by
    simp only [oddHoles,fourHoles,pow_zero,mul_one] at parts vn
    norm_num at charge
    omega
  have countsQ : 6*(t:ℚ)-7 ≤ 16*(holes t 0 p:ℚ) := by exact_mod_cast counts
  have tQ : (128:ℚ) ≤ t := by exact_mod_cast ht
  linarith
end
end OMA.GSrcLean
end

-- from module GSSBudget
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
theorem eventual_combined_budgets (m : ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ p, Counterexample m t ε p →
      ∀ h ≤ m, (holes t h p + oddBlanks t h p : ℚ) ≤ (t:ℚ)/3-ε*t := by
  filter_upwards [OMA.TheoremG.scaled_err_small (32*4^m) hε] with t ht
  intro p ctx h hh
  have hb := hole_blank_budget m t h hh ε ctx.ind ctx.dense
  have he : (err (32*t*4^m):ℚ) ≤ ε*t := by convert ht using 1 <;> congr 2 <;> ring
  have hm : (32:ℚ)*t ≤ Nh t m := by
    unfold Nh
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hmul := mul_le_mul_of_nonneg_left hm hε.le
  unfold BudgetBound at hb
  nlinarith [mul_nonneg hε.le (Nat.cast_nonneg t : (0:ℚ) ≤ t)]
theorem level_two_density {m t : ℕ} (hm : 1 ≤ m) {ε : ℚ} {p : ℤ → Prop}
    (ctx : Counterexample m t ε p) :
    (cc 4+ε*4^m)*((32*(t:ℤ):ℤ):ℚ) ≤ (count 0 (32*(t:ℤ)) (fun x => p (4*x)):ℚ) := by
  have den := OMA.TheoremG.density_levels m t 1 hm ε ctx.ind ctx.dense
  have low := lower_budget (t := 16*(t:ℤ)) (by positivity) p ctx.ind
  have nonneg := count_nonneg (4*(16*(t:ℤ))) (8*(16*(t:ℤ))) (oddHole p)
  have low' : count 0 (128*(t:ℤ)) p ≤ 64*t+count 0 (32*(t:ℤ)) (fun x => p (4*x)) := by
    norm_num [← mul_assoc] at low nonneg
    linarith
  have lowQ : (count 0 (128*(t:ℤ)) p:ℚ) ≤ 64*(t:ℚ)+(count 0 (32*(t:ℤ)) (fun x => p (4*x)):ℚ) := by
    exact_mod_cast low'
  norm_num [cc, sum_range_succ] at den ⊢
  push_cast
  have he : 32*(t:ℤ)*4=128*t := by ring
  rw [he] at den
  nlinarith
theorem eventual_low_source (m : ℕ) (hm : 1 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ p, Counterexample m t ε p → LowSource t p := by
  have he : (0:ℚ) < ε*4^m := by positivity
  filter_upwards [OMA.TheoremG.eventual_budgets 0 (ε*4^m) he, eventually_gt_atTop 0]
    with t budget ht
  intro p ctx
  let f : ℤ → Prop := fun x => p (4*x)
  have ind : independent f := independent_four ctx.ind
  have den := level_two_density hm ctx
  have den' : (cc (0+4)+ε*4^m)*((32*(t:ℤ)*4^0:ℤ):ℚ) ≤
      (count 0 (32*(t:ℤ)*4^0) f:ℚ) := by simpa [f] using den
  have tight := (budget f ind den').2
  have dense : 21*(t:ℤ) < count 0 (32*(t:ℤ)) f := by
    have positive : (0:ℚ) < ε*4^m*(32*(t:ℚ)) := by positivity
    norm_num [cc, sum_range_succ] at den
    have dq : 21*(t:ℚ) < (count 0 (32*(t:ℤ)) f:ℚ) := by
      dsimp [f]; push_cast at den; nlinarith
    exact_mod_cast dq
  obtain ⟨a,b,c,v,tr,hv,hv',cl⟩ := ct_completed_triangle ind dense tight
  exact low_source_of_completion tr hv hv' cl
theorem eventual_small_triangle (m : ℕ) (hm : 1 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ p, Counterexample m t ε p → SmallTriangle t p := by
  have large : ∀ᶠ t : ℕ in atTop, (1:ℚ)/ε < t :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [large] with t ht
  intro p ctx
  apply small_triangle_of_rich ctx.ind
  have den := OMA.TheoremG.density_levels m t 1 hm ε ctx.ind ctx.dense
  have identity := lambda_identity (t := t) ctx.ind
  have lnonneg : 0 ≤ lambdaOne t p := by
    unfold lambdaOne
    exact add_nonneg (add_nonneg (add_nonneg (count_nonneg _ _ _) (count_nonneg _ _ _))
      (count_nonneg _ _ _)) (count_nonneg _ _ _)
  have identityQ : (count 0 (8*(t:ℤ)) (fun x => p (4*x)):ℚ) =
      5*(t:ℚ)+(excessOne t p:ℚ)+lambdaOne t p := by exact_mod_cast identity
  have lQ : (0:ℚ) ≤ lambdaOne t p := by exact_mod_cast lnonneg
  have eqZ : (excessOne t p:ℚ) = (count 0 (128*(t:ℤ)) p:ℚ)-85*t := by
    unfold excessOne; push_cast; rfl
  have et := (div_lt_iff₀ hε).mp ht
  have mass : (32:ℚ)*t ≤ 32*t*4^m :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have massε := mul_le_mul_of_nonneg_left mass hε.le
  norm_num at den
  rw [show 32*(t:ℤ)*4=128*t by ring] at den
  have richQ : 20*(t:ℚ)+24 < 4*(count 0 (8*(t:ℤ)) (fun x => p (4*x)):ℚ) := by nlinarith
  exact_mod_cast richQ
theorem excess_one_lower {m t : ℕ} {ε : ℚ} {p : ℤ → Prop} (hm : 1 ≤ m)
    (ctx : Counterexample m t ε p) : ε*(32*(t:ℚ)*4^m) ≤ (excessOne t p:ℚ) := by
  have den := OMA.TheoremG.density_levels m t 1 hm ε ctx.ind ctx.dense
  norm_num at den
  rw [show 32*(t:ℤ)*4=128*t by ring] at den
  unfold excessOne
  push_cast
  nlinarith
def ShortTriangle (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∃ a b c : ℤ, 0 < a ∧ a < b ∧ b < c ∧ (4:ℤ) ∣ a ∧ (4:ℤ) ∣ b ∧ (4:ℤ) ∣ c ∧
    tri p a b c ∧ c ≤ 18*(t:ℤ)
theorem eventual_short_triangle (m : ℕ) (hm : 1 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ p, Counterexample m t ε p → ShortTriangle t p := by
  filter_upwards [eventual_small_triangle m hm ε hε,OMA.TheoremG.scaled_err_small 8 hε]
    with t small error
  intro p ctx
  obtain ⟨a,b,c,ha,hab,hbc,fa,fb,fc,tr,hc⟩ := small p ctx
  refine ⟨a,b,c,ha,hab,hbc,fa,fb,fc,tr,?_⟩
  have Z := excess_one_lower hm ctx
  have mass : (32:ℚ)*t ≤ 32*t*4^m :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have em := mul_le_mul_of_nonneg_left mass hε.le
  have L : (0:ℚ) ≤ lambdaOne t p := by exact_mod_cast lambda_nonneg t p
  have bound : (c:ℚ) ≤ 18*(t:ℚ)-6*lambdaOne t p-6*excessOne t p+err (8*t) := by
    exact_mod_cast hc
  have et : 0 ≤ ε*(t:ℚ) := by positivity
  exact_mod_cast (show (c:ℚ) ≤ 18*(t:ℚ) by linarith)
theorem eventual_bottom_margins (m : ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ p, Counterexample m t ε p →
      18*holes t 0 p+err (128*t) < 8*(t:ℤ) ∧
      24*holes t 0 p+4*err (128*t)+9 < 8*(t:ℤ) := by
  have large : ∀ᶠ t : ℕ in atTop, (9:ℚ)/(4*ε) < t :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [OMA.TheoremG.eventual_budgets m ε hε,OMA.TheoremG.scaled_err_small 128 hε,
    large,eventually_gt_atTop 0] with t budget error big ht
  intro p ctx
  have hb := (budget p ctx.ind ctx.dense).1 0 (by omega)
  change 3*(holes t 0 p:ℚ) ≤ t-ε*t at hb
  have et : 9 < 4*ε*(t:ℚ) := by
    have hb := (div_lt_iff₀ (show (0:ℚ)<4*ε by positivity)).mp big
    nlinarith
  have htQ : (0:ℚ) < t := by exact_mod_cast ht
  constructor
  · exact_mod_cast (show 18*(holes t 0 p:ℚ)+err (128*t) < 8*(t:ℚ) by nlinarith)
  · exact_mod_cast (show 24*(holes t 0 p:ℚ)+4*err (128*t)+9 < 8*(t:ℚ) by linarith)
end OMA.GSrcLean.Shaped
end

-- from module GSSExtension
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem safe_extension {t h : ℕ} {p : ℤ → Prop} {Q S C : Finset ℤ} {κ d0 d1 g q : ℤ}
    {B : ℚ} (ht : 0 < t) (cl : IsClique p Q)
    (bound : ∀ x ∈ Q, x ≤ 8*(t:ℤ)*4^h)
    (safe : SafeClass t h Q S κ d0 d1)
    (src : SourceData p C g q) (card : C.card=h+2) (oo : SourceExclusion t h p C)
    (margin : Nh t h/32+(4/3:ℚ)*((h:ℚ)+2)*((h:ℚ)+3)*t ≤ Lc t h g q)
    (budget : (oddHoles t h p + fourHoles t h p + oddBlanks t h p:ℚ) ≤ B)
    (prev : (count (4*(t:ℤ)*4^h) (8*(t:ℤ)*4^h) (oddHole p):ℚ) ≤ B)
    (saving : 1 < ((h:ℚ)+2)*((h:ℚ)+3)*((t:ℚ)/3-B)) :
    ∃ z : ℤ, z%8=κ%8 ∧ 16*(t:ℤ)*4^h < z ∧
      z ≤ 24*(t:ℤ)*4^h-(d1-d0) ∧ IsClique p (insert z Q) := by
  let l := collisionLeft t h g d0
  let r := collisionRight t h g q d0 d1
  have ha := le_max_left (8*(t:ℤ)*4^h) (4*(t:ℤ)*4^h+g)
  have hb := min_le_left (12*(t:ℤ)*4^h) (8*(t:ℤ)*4^h+g-q)
  change 8*(t:ℤ)*4^h ≤ sourceLeft t h g at ha
  change sourceRight t h g q ≤ 12*(t:ℤ)*4^h at hb
  have ll : 16*(t:ℤ)*4^h ≤ l := le_max_left _ _
  have ll' : 2*sourceLeft t h g-d0 ≤ l := le_max_right _ _
  have rr : r ≤ 24*(t:ℤ)*4^h-(d1-d0) := min_le_left _ _
  have rr' : r ≤ 2*sourceRight t h g q-d1 := min_le_right _ _
  have len := collision_window_length (t := t) (h := h) (g := g) (q := q)
    (d1 := d1) safe.low
  have lenQ : 2*Lc t h g q-(d1:ℚ) ≤ (r:ℚ)-l := by
    rw [source_length]
    exact_mod_cast len
  have smallQ : (d1:ℚ) ≤ Nh t h/16 := by
    have hs : (d1:ℚ) ≤ 2*(t:ℚ)*4^h := by exact_mod_cast safe.small
    unfold Nh
    linarith
  have length : ((h:ℚ)+2)*((h:ℚ)+3)*t/3-1 ≤ ((r:ℚ)-l)/8-1 := by
    nlinarith
  have rlarge : (0:ℚ) < (r:ℚ)-l := by
    have hp : (0:ℚ) < ((h:ℚ)+2)*((h:ℚ)+3)*t := by positivity
    linarith
  have hlr : l ≤ r := by exact_mod_cast (show (l:ℚ) ≤ r by linarith)
  by_contra no
  push Not at no
  have blocked : ∀ z, l < z → z ≤ r → z%8=κ%8 → ¬ ∀ d ∈ insert 0 Q, p (z+d) := by
    intro z hz hz' hk hall
    apply no z hk (lt_of_le_of_lt ll hz) (hz'.trans rr)
    apply OMA.TheoremG.clique_insert cl (lt_of_le_of_lt (by positivity) (lt_of_le_of_lt ll hz)) hall
  have coll := collision_inequality src oo safe.relation hlr
    (m := h+2) (l := l) (r := r) ?_ ?_ safe.oddMultiplicity blocked
  · rw [card] at coll
    have h0 : (0:ℚ) ≤ oddHoles t h p := by exact_mod_cast count_nonneg _ _ _
    have h1 : (0:ℚ) ≤ fourHoles t h p := by exact_mod_cast count_nonneg _ _ _
    have h2 : (0:ℚ) ≤ oddBlanks t h p := by exact_mod_cast count_nonneg _ _ _
    have h3 : (0:ℚ) ≤ count (4*(t:ℤ)*4^h) (8*(t:ℤ)*4^h) (oddHole p) :=
      by exact_mod_cast count_nonneg _ _ _
    have ss : (S.card:ℚ) ≤ (h:ℚ)+2 := by exact_mod_cast safe.size
    have fs : ((fourOffsets (insert 0 Q) κ).card:ℚ) ≤ (h:ℚ)+2 := by exact_mod_cast safe.fourSize
    push_cast at coll
    exact safe_collision_contradiction (t := (t:ℚ)) (by positivity) (by positivity) ss le_rfl fs
      h0 h1 h2 h3 budget prev (by convert saving using 1 <;> ring)
      (ell := ((r:ℚ)-l)/2) (by nlinarith [length]) (by linarith)
  · intro d hd
    have hd0 : 0 ≤ d := by
      rcases mem_insert.mp hd with rfl | hd
      · rfl
      · exact (cl.1 d hd).1.le
    have hd1 : d ≤ 8*(t:ℤ)*4^h := by
      rcases mem_insert.mp hd with rfl | hd
      · positivity
      · exact bound d hd
    have ho := safe.order
    constructor <;> linarith
  · intro d hd
    have hd' := safe.offsets d hd
    constructor <;> linarith
theorem eventual_safe_extension (m : ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ p, Counterexample m t ε p →
      ∀ h : ℕ, 1 ≤ h → h ≤ m →
      ∀ Q S C : Finset ℤ, ∀ κ d0 d1 g q : ℤ,
      IsClique p Q → (∀ x ∈ Q, x ≤ 8*(t:ℤ)*4^h) →
      SafeClass t h Q S κ d0 d1 → SourceData p C g q → C.card=h+2 →
      SourceExclusion t h p C →
      Nh t h/32+(4/3:ℚ)*((h:ℚ)+2)*((h:ℚ)+3)*t ≤ Lc t h g q →
      ∃ z : ℤ, z%8=κ%8 ∧ 16*(t:ℤ)*4^h < z ∧
        z ≤ 24*(t:ℤ)*4^h-(d1-d0) ∧ IsClique p (insert z Q) := by
  have large : ∀ᶠ t : ℕ in atTop, (2:ℚ)/ε ≤ t :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventual_combined_budgets m ε hε, large, eventually_gt_atTop 0]
    with t hb hl ht
  intro p ctx h hh hhm Q S C κ d0 d1 g q cl bound safe src card oo margin
  let B : ℚ := (t:ℚ)/3-ε*t
  have hb0 := hb p ctx h hhm
  have splitQ : (oddHoles t h p:ℚ)+fourHoles t h p ≤ holes t h p := by
    exact_mod_cast odd_four_le_holes t h p
  have bud : (oddHoles t h p+fourHoles t h p+oddBlanks t h p:ℚ) ≤ B := by
    dsimp [B]; linarith
  have hprev := hb p ctx (h-1) (by omega)
  have blank0 : (0:ℚ) ≤ oddBlanks t (h-1) p := by exact_mod_cast count_nonneg _ _ _
  have splitPrev := odd_four_le_holes t (h-1) p
  have four0 : 0 ≤ fourHoles t (h-1) p := count_nonneg _ _ _
  have oddPrev : (oddHoles t (h-1) p:ℚ) ≤ holes t (h-1) p := by
    exact_mod_cast (show oddHoles t (h-1) p ≤ holes t (h-1) p by omega)
  have poweq : (4:ℤ)^h = 4^(h-1)*4 := by
    rw [← pow_succ]
    congr 1
    omega
  have prevEq : count (4*(t:ℤ)*4^h) (8*(t:ℤ)*4^h) (oddHole p) = oddHoles t (h-1) p := by
    unfold oddHoles
    rw [poweq]
    congr 1 <;> ring
  have prev : (count (4*(t:ℤ)*4^h) (8*(t:ℤ)*4^h) (oddHole p):ℚ) ≤ B := by
    rw [prevEq]; dsimp [B]; linarith
  have et : 2 ≤ ε*(t:ℚ) := by
    have := (div_le_iff₀ hε).mp hl
    linarith
  have factor : (1:ℚ) ≤ ((h:ℚ)+2)*((h:ℚ)+3) := by
    nlinarith [(Nat.cast_nonneg h : (0:ℚ) ≤ h)]
  have save : 1 < ((h:ℚ)+2)*((h:ℚ)+3)*((t:ℚ)/3-B) := by
    dsimp [B]
    have prod := mul_le_mul_of_nonneg_right factor (show 0 ≤ ε*(t:ℚ) by positivity)
    nlinarith
  exact safe_extension ht cl bound safe src card oo margin bud prev save
theorem eventual_extension_at (m : ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ p, Counterexample m t ε p →
      ∀ h : ℕ, 1 ≤ h → h ≤ m → GSrc t p h → QOO t p h → ExtensionAt t p h := by
  filter_upwards [eventual_safe_extension m ε hε, eventually_gt_atTop 0] with t ext ht
  intro p ctx h hh hm source oo Q S κ d0 d1 cl bound safe
  obtain ⟨C, g, q, card, data, margin⟩ := gsrc_data source
  have positive := gsrc_positive_length ht data margin
  have excl := source_exclusion_of_qoo oo data card positive
  exact ext p ctx h hh hm Q S C κ d0 d1 g q cl bound safe data card excl margin
end
end OMA.GSrcLean.Shaped
end

-- from module GSSQuarter
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
theorem qoo_from_steps {m t : ℕ} {p : ℤ → Prop}
    (steps : ∀ h, 2 ≤ h → h ≤ m →
      (∀ j, h < j → j ≤ m → QOO t p j) → QOO t p h) :
    ∀ h, 2 ≤ h → h ≤ m → QOO t p h := by
  have aux : ∀ n : ℕ, ∀ h : ℕ, m-h=n → 2 ≤ h → h ≤ m → QOO t p h := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h eqn hh hm
      apply steps h hh hm
      intro j hj hjm
      exact ih (m-j) (by omega) j rfl (by omega) hjm
  intro h hh hm
  exact aux (m-h) h rfl hh hm
theorem eventual_qoo (m : ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ p, Counterexample m t ε p → Sources m t p →
      ∀ h : ℕ, 2 ≤ h → h ≤ m → QOO t p h := by
  filter_upwards [eventual_extension_at m ε hε,
    OMA.TheoremG.eventual_budgets m ε hε,
    OMA.TheoremG.scaled_err_small (32*4^m) hε, eventually_gt_atTop 0]
    with t ext budgets error ht
  intro p ctx sources
  apply qoo_from_steps
  intro h hh hm higher E card clE four ebound x xo xb clx
  have tight := (budgets p ctx.ind ctx.dense).1 h hm
  change 3*(holes t h p:ℚ) ≤ t-ε*t at tight
  have herr : (err (32*t*4^h):ℚ) ≤ ε*t := by
    have hp : (4:ℕ)^h ≤ 4^m := Nat.pow_le_pow_right (by decide) hm
    have er := OMA.TheoremG.err_mono (Nat.mul_le_mul_left (32*t) hp)
    have erQ : (err (32*t*4^h):ℚ) ≤ err (32*t*4^m) := by exact_mod_cast er
    have em : 32*t*4^m=(32*4^m)*t := by ring
    rw [em] at erQ
    exact erQ.trans error
  have growth : 2*((h:ℤ)+3) ≤ 4*4^h := by
    exact_mod_cast one_odd_window_growth h (by omega)
  have growth' := mul_le_mul_of_nonneg_right growth (Nat.cast_nonneg t : (0:ℤ)≤t)
  have hn : (0:ℤ) ≤ (t:ℤ)*4^h := by positivity
  have bound : ∀ e ∈ insert x E, e ≤ 16*(t:ℤ)*4^h-2*((h:ℤ)+3)*t := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · nlinarith
    · have := ebound e he; nlinarith
  apply one_odd_count_contradiction hε ht tight herr
  apply one_odd_count card clx four xo bound
  intro y yl yr pg clNew
  have yo : y%2=1 := by have := pg.1; omega
  have yb : y ≤ 24*(t:ℤ)*4^h := by nlinarith
  by_cases top : h=m
  · apply ctx.free
    subst h
    have xn : x ∉ E := by intro hx; have := four x hx; omega
    refine ⟨insert x E,y,?_,clNew,?_,yl,yb⟩
    · rw [card_insert_of_notMem xn,card]
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact xb
      · exact ebound e he
  · have P := two_odd_persistent card four ebound xo yo (by nlinarith) yl yb clNew
    apply persistent_impossible (m := m) (by omega) ctx.free (P := P)
    intro j hj hjm
    exact ext p ctx j (by omega) hjm (sources j (by omega) hjm) (higher j (by omega) hjm)
theorem eventual_persistent (m : ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ p, Counterexample m t ε p → Sources m t p →
      ∀ j0, 3 ≤ j0 → j0 ≤ m → ∀ Q S : Finset ℤ, ∀ κ d1 : ℤ,
        Persistent t j0 p Q S κ d1 → False := by
  filter_upwards [eventual_extension_at m ε hε,eventual_qoo m ε hε] with t ext oo
  intro p ctx src j0 hj0 hj Q S κ d1 P
  apply persistent_impossible hj ctx.free (P := P)
  intro j hlow hhigh
  exact ext p ctx j (by omega) hhigh (src j (by omega) hhigh) (oo p ctx src j (by omega) hhigh)
theorem eventual_alternating (m : ℕ) (hm : 3 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ p, Counterexample m t ε p → Sources m t p →
      ∀ Q : Finset ℤ, ∀ r s : ℤ, Alternating t 3 p Q r s → False := by
  filter_upwards [eventual_extension_at m ε hε,eventual_qoo m ε hε] with t ext oo
  intro p ctx src Q r s A
  apply alternating_impossible hm ctx.free (A := A)
  intro j hj hjm
  exact ext p ctx j (by omega) hjm (src j hj hjm) (oo p ctx src j (by omega) hjm)
theorem qoo_two {t : ℕ} {p : ℤ → Prop} (oo : QOO t p 2)
    {E : Finset ℤ} (card : E.card=4) (cl : IsClique p E) (four : ∀ e ∈ E, (4:ℤ) ∣ e)
    (small : ∀ e ∈ E, e ≤ 128*(t:ℤ)) {x : ℤ} (odd : x%2=1) (xb : x ≤ 128*(t:ℤ)) :
    ¬IsClique p (insert x E) := by
  apply oo E card cl four
  · intro e he; convert small e he using 1 <;> ring
  · exact odd
  · convert xb using 1 <;> ring
end OMA.GSrcLean.Shaped
end

-- from module GSSDefects
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem Fone_four_free {t : ℕ} {p : ℤ → Prop} (ht : 0 < t)
    (oo : QOO t p 2) (tight : 3*holes t 1 p ≤ t) : NoClique (Fone t p) 4 := by
  intro Q card cl
  let E := Q.image (fun x => 4*x)
  have inj : Function.Injective (fun x : ℤ => 4*x) := by intro x y he; dsimp at he; omega
  have ecard : E.card=4 := by rw [card_image_of_injective _ inj, card]
  have scaled : IsClique (fun x => p (4*x)) Q := by
    constructor
    · intro x hx; exact ⟨(cl.1 x hx).1, (cl.1 x hx).2.2.2⟩
    · intro x hx y hy ne; exact (cl.2 x hx y hy ne).2.2
  have ecl : IsClique p E := clique_four_image scaled
  have four : ∀ e ∈ E, (4:ℤ) ∣ e := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact dvd_mul_right _ _
  have eb : ∀ e ∈ E, e ≤ 32*(t:ℤ) := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    have := (cl.1 x hx).2.2.1
    omega
  have zero : (0:ℤ) ∉ E := by intro he; have := (ecl.1 0 he).1; omega
  have dc : (insert 0 E).card=5 := by rw [card_insert_of_notMem zero, ecard]
  have charge := count_charge_finset (D := insert 0 E) (shift := id) (P := oddZ) (H := oddHole p)
    (l := 64*(t:ℤ)) (r := 96*(t:ℤ)) (L := 64*(t:ℤ)) (R := 128*(t:ℤ))
    (by
      intro d hd
      change 64*(t:ℤ) ≤ 64*t+d ∧ 96*t+d ≤ 128*t
      rcases mem_insert.mp hd with rfl | hd
      · constructor <;> omega
      · have := eb d hd
        have := (ecl.1 d hd).1
        constructor <;> omega)
    (by
      intro x hx hx' odd
      by_contra no
      push Not at no
      have occupied : ∀ d ∈ insert 0 E, p (x+d) := by
        intro d hd
        by_contra hn
        apply no d hd
        refine ⟨?_, hn⟩
        rcases mem_insert.mp hd with rfl | hd
        · simpa using odd
        · have := four d hd; dsimp [oddZ] at *; omega
      apply qoo_two oo ecard ecl four (fun e he => by have := eb e he; omega) odd (by omega)
      exact OMA.TheoremG.clique_insert ecl (by omega) occupied)
  rw [dc] at charge
  have cnt := mod_count (t := 1) (l := 64*(t:ℤ)) (r := 96*(t:ℤ))
    (by omega) (show (0:ℤ)<2 by decide)
  change count (64*(t:ℤ)) (96*(t:ℤ)) oddZ = _ at cnt
  have cp : count (64*(t:ℤ)) (96*(t:ℤ)) oddZ=16*t := by omega
  rw [cp] at charge
  have ho : count (64*(t:ℤ)) (128*(t:ℤ)) (oddHole p) ≤ holes t 1 p := by
    change _ ≤ count (16*(t:ℤ)*4^1) (32*(t:ℤ)*4^1) (gHole p)
    rw [pow_one, show 16*(t:ℤ)*4=64*t by ring, show 32*(t:ℤ)*4=128*t by ring]
    apply count_mono
    intro x hx _ hhole
    exact ⟨goodOdd hhole.1 (by omega), hhole.2⟩
  omega
theorem eventual_Fone_four_free (m : ℕ) (hm : 2 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ p, Counterexample m t ε p → Sources m t p → NoClique (Fone t p) 4 := by
  filter_upwards [eventual_qoo m ε hε, OMA.TheoremG.eventual_budgets m ε hε,
    eventually_gt_atTop 0] with t oo bud ht
  intro p ctx src
  apply Fone_four_free ht (oo p ctx src 2 le_rfl hm)
  have hb := (bud p ctx.ind ctx.dense).1 1 (by omega)
  change 3*(holes t 1 p:ℚ) ≤ t-ε*t at hb
  have et : (0:ℚ) ≤ ε*t := by positivity
  exact_mod_cast (show 3*(holes t 1 p:ℚ) ≤ t by linarith)
theorem eventual_c5 (m : ℕ) (hm : 2 ≤ m) (ε : ℚ) (hε : 0 < ε) (η : ℚ) (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, ∀ p, Counterexample m t ε p → Sources m t p →
      NoClique (Fone t p) 4 ∧ (lambdaOne t p+excessOne t p:ℚ) ≤ (t:ℚ)/4+η*t := by
  filter_upwards [eventual_Fone_four_free m hm ε hε, eventual_c5_of_four_free η hη]
    with t free c5
  intro p ctx src
  exact ⟨free p ctx src, c5 p ctx.ind (free p ctx src)⟩
end
end OMA.GSrcLean.Shaped
end

-- from module GSSLow
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
structure OppositeClass (t : ℕ) (Q S : Finset ℤ) (κ d0 d1 : ℤ) : Prop where
  relation : RelationClass (insert 0 Q) S κ
  low : 0 ≤ d0
  order : d0 ≤ d1
  offsets : ∀ d ∈ S, d0 ≤ d ∧ d ≤ d1
  size : S.card ≤ 1
  small : d1 ≤ 42*(t:ℤ)
  multiplicity : ∀ v : ℤ,
    ((oddOffsets (insert 0 Q) κ).filter (fun d => (κ+d)%8=v)).card ≤ 4
  fours : (fourOffsets (insert 0 Q) κ).card ≤ 1
def OppositeExtension (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ Q S : Finset ℤ, ∀ κ d0 d1 : ℤ,
    IsClique p Q → (∀ x ∈ Q, x ≤ 128*(t:ℤ)) → OppositeClass t Q S κ d0 d1 →
    ∃ z : ℤ, z%8=κ%8 ∧ 256*(t:ℤ) < z ∧
      z ≤ 384*(t:ℤ)-(d1-d0) ∧ IsClique p (insert z Q)
theorem low_extension_of_budgets {t : ℕ} {p : ℤ → Prop}
    (ht : 1 ≤ t) (source : LowSource t p) (oo : QOO t p 2)
    (budget : (oddHoles t 2 p+fourHoles t 2 p+oddBlanks t 2 p:ℚ) ≤ (t:ℚ)/3)
    (prev : (oddHoles t 1 p:ℚ) ≤ (t:ℚ)/3) : LowExtension t p := by
  obtain ⟨C,g,q,card,src,_,_,_,margin⟩ := source
  have pos : 0 < Lc t 2 g q := by
    have htQ : (1:ℚ) ≤ t := by exact_mod_cast ht
    linarith
  have exclude := source_exclusion_of_qoo oo src card pos
  intro Q S κ d0 d1 cl bound lc
  let l := collisionLeft t 2 g d0
  let r := collisionRight t 2 g q d0 d1
  have ll : 256*(t:ℤ) ≤ l := by
    calc 256*(t:ℤ) = 16*(t:ℤ)*4^2 := by ring
         _ ≤ l := le_max_left _ _
  have ll' : 2*sourceLeft t 2 g-d0 ≤ l := le_max_right _ _
  have rr : r ≤ 384*(t:ℤ)-(d1-d0) := by
    calc r ≤ 24*(t:ℤ)*4^2-(d1-d0) := min_le_left _ _
         _ = 384*(t:ℤ)-(d1-d0) := by ring
  have rr' : r ≤ 2*sourceRight t 2 g q-d1 := min_le_right _ _
  have lenQ : 2*Lc t 2 g q-(d1:ℚ) ≤ (r:ℚ)-l := by
    rw [source_length]
    exact_mod_cast collision_window_length (t := t) (h := 2) (g := g) (q := q)
      (d1 := d1) lc.low
  have dsmall : d1 ≤ 24*(t:ℤ) := by
    rcases lc.bounds with hs | hp
    · exact hs.2.1
    · have := hp.2.1; omega
  have dsmallQ : (d1:ℚ) ≤ 24*(t:ℚ) := by exact_mod_cast dsmall
  have htQ : (1:ℚ) ≤ t := by exact_mod_cast ht
  have hlr : l ≤ r := by
    exact_mod_cast (show (l:ℚ) ≤ r by linarith)
  by_contra no
  push Not at no
  have blocked : ∀ z, l < z → z ≤ r → z%8=κ%8 → ¬ ∀ d ∈ insert 0 Q, p (z+d) := by
    intro z hz hz' hk hall
    apply no z hk (lt_of_le_of_lt ll hz) (hz'.trans rr)
    exact OMA.TheoremG.clique_insert cl (lt_of_le_of_lt (by positivity) (lt_of_le_of_lt ll hz)) hall
  have bounds : ∀ d ∈ insert 0 Q, 16*(t:ℤ)*4^2 ≤ l+d ∧ r+d ≤ 32*(t:ℤ)*4^2 := by
    intro d hd
    have hd0 : 0 ≤ d := by
      rcases mem_insert.mp hd with rfl | hd
      · rfl
      · exact (cl.1 d hd).1.le
    have hd1 : d ≤ 128*(t:ℤ) := by
      rcases mem_insert.mp hd with rfl | hd
      · positivity
      · exact bound d hd
    have ho := lc.order
    norm_num
    constructor <;> linarith
  have halfWindow : ∀ d ∈ S, 2*sourceLeft t 2 g ≤ l+d ∧ r+d ≤ 2*sourceRight t 2 g q := by
    intro d hd
    have := lc.offsets d hd
    constructor <;> linarith
  have hO : (0:ℚ) ≤ oddHoles t 2 p := by exact_mod_cast count_nonneg _ _ _
  have hV : (0:ℚ) ≤ fourHoles t 2 p := by exact_mod_cast count_nonneg _ _ _
  have hW : (0:ℚ) ≤ oddBlanks t 2 p := by exact_mod_cast count_nonneg _ _ _
  have hP : (0:ℚ) ≤ oddHoles t 1 p := by exact_mod_cast count_nonneg _ _ _
  have prevEq : count (4*(t:ℤ)*4^2) (8*(t:ℤ)*4^2) (oddHole p) = oddHoles t 1 p := by
    norm_num [oddHoles]
    congr 1 <;> ring
  rcases lc.bounds with hs | hp
  · have coll := collision_inequality src exclude lc.relation hlr bounds halfWindow hs.2.2.1 blocked
    rw [card, prevEq] at coll
    have ss : (S.card:ℚ) ≤ 1 := by exact_mod_cast hs.1
    have fs : ((fourOffsets (insert 0 Q) κ).card:ℚ) ≤ 5 := by exact_mod_cast hs.2.2.2
    push_cast at coll
    have cW := mul_le_mul_of_nonneg_right ss hW
    have cV := mul_le_mul_of_nonneg_right fs hV
    have cP := mul_le_mul_of_nonneg_right ss hP
    nlinarith
  · have coll := collision_inequality src exclude lc.relation hlr bounds halfWindow hp.2.2.1 blocked
    rw [card, prevEq] at coll
    have ss : (S.card:ℚ) ≤ 2 := by exact_mod_cast hp.1
    have fs : ((fourOffsets (insert 0 Q) κ).card:ℚ) ≤ 1 := by exact_mod_cast hp.2.2.2
    have smallQ : (d1:ℚ) ≤ 8*(t:ℚ) := by exact_mod_cast hp.2.1
    push_cast at coll
    have cW := mul_le_mul_of_nonneg_right ss hW
    have cV := mul_le_mul_of_nonneg_right fs hV
    have cP := mul_le_mul_of_nonneg_right ss hP
    nlinarith
theorem eventual_low_extension (m : ℕ) (hm : 2 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    EventuallyFromSources m ε LowExtension := by
  filter_upwards [eventual_low_source m (by omega) ε hε,
    eventual_qoo m ε hε, eventual_combined_budgets m ε hε,
    eventually_ge_atTop 1] with t source regress budget ht
  intro p ctx sources
  apply low_extension_of_budgets ht (source p ctx) (regress p ctx sources 2 (by omega) hm)
  · have hb := budget p ctx 2 hm
    have ho : (oddHoles t 2 p:ℚ)+fourHoles t 2 p ≤ holes t 2 p := by
      exact_mod_cast odd_four_le_holes t 2 p
    have he : 0 ≤ ε*(t:ℚ) := by positivity
    linarith
  · have hb := budget p ctx 1 (by omega)
    have ho : (oddHoles t 1 p:ℚ)+fourHoles t 1 p ≤ holes t 1 p := by
      exact_mod_cast odd_four_le_holes t 1 p
    have hv : (0:ℚ) ≤ fourHoles t 1 p := by exact_mod_cast count_nonneg _ _ _
    have hw : (0:ℚ) ≤ oddBlanks t 1 p := by exact_mod_cast count_nonneg _ _ _
    have he : 0 ≤ ε*(t:ℚ) := by positivity
    linarith
theorem opposite_extension_of_budgets {t : ℕ} {p : ℤ → Prop}
    (ht : 24 ≤ t) (source : LowSource t p) (oo : QOO t p 2)
    (budget : (oddHoles t 2 p+fourHoles t 2 p+oddBlanks t 2 p:ℚ) ≤ (t:ℚ)/3)
    (prev : (oddHoles t 1 p:ℚ) ≤ (t:ℚ)/3) : OppositeExtension t p := by
  obtain ⟨C,g,q,card,src,_,_,_,margin⟩ := source
  have pos : 0 < Lc t 2 g q := by
    have htQ : (24:ℚ) ≤ t := by exact_mod_cast ht
    linarith
  have exclude := source_exclusion_of_qoo oo src card pos
  intro Q S κ d0 d1 cl bound lc
  let l := collisionLeft t 2 g d0
  let r := collisionRight t 2 g q d0 d1
  have ll : 256*(t:ℤ) ≤ l := by
    calc 256*(t:ℤ) = 16*(t:ℤ)*4^2 := by ring
         _ ≤ l := le_max_left _ _
  have ll' : 2*sourceLeft t 2 g-d0 ≤ l := le_max_right _ _
  have rr : r ≤ 384*(t:ℤ)-(d1-d0) := by
    calc r ≤ 24*(t:ℤ)*4^2-(d1-d0) := min_le_left _ _
         _ = 384*(t:ℤ)-(d1-d0) := by ring
  have rr' : r ≤ 2*sourceRight t 2 g q-d1 := min_le_right _ _
  have lenQ : 2*Lc t 2 g q-(d1:ℚ) ≤ (r:ℚ)-l := by
    rw [source_length]
    exact_mod_cast collision_window_length (t := t) (h := 2) (g := g) (q := q)
      (d1 := d1) lc.low
  have dsmallQ : (d1:ℚ) ≤ 42*(t:ℚ) := by exact_mod_cast lc.small
  have htQ : (24:ℚ) ≤ t := by exact_mod_cast ht
  have hlr : l ≤ r := by
    exact_mod_cast (show (l:ℚ) ≤ r by linarith)
  by_contra no
  push Not at no
  have blocked : ∀ z, l < z → z ≤ r → z%8=κ%8 → ¬ ∀ d ∈ insert 0 Q, p (z+d) := by
    intro z hz hz' hk hall
    apply no z hk (lt_of_le_of_lt ll hz) (hz'.trans rr)
    exact OMA.TheoremG.clique_insert cl (lt_of_le_of_lt (by positivity) (lt_of_le_of_lt ll hz)) hall
  have bounds : ∀ d ∈ insert 0 Q, 16*(t:ℤ)*4^2 ≤ l+d ∧ r+d ≤ 32*(t:ℤ)*4^2 := by
    intro d hd
    have hd0 : 0 ≤ d := by
      rcases mem_insert.mp hd with rfl | hd
      · rfl
      · exact (cl.1 d hd).1.le
    have hd1 : d ≤ 128*(t:ℤ) := by
      rcases mem_insert.mp hd with rfl | hd
      · positivity
      · exact bound d hd
    have ho := lc.order
    norm_num
    constructor <;> linarith
  have halfWindow : ∀ d ∈ S, 2*sourceLeft t 2 g ≤ l+d ∧ r+d ≤ 2*sourceRight t 2 g q := by
    intro d hd
    have := lc.offsets d hd
    constructor <;> linarith
  have hO : (0:ℚ) ≤ oddHoles t 2 p := by exact_mod_cast count_nonneg _ _ _
  have hV : (0:ℚ) ≤ fourHoles t 2 p := by exact_mod_cast count_nonneg _ _ _
  have hW : (0:ℚ) ≤ oddBlanks t 2 p := by exact_mod_cast count_nonneg _ _ _
  have hP : (0:ℚ) ≤ oddHoles t 1 p := by exact_mod_cast count_nonneg _ _ _
  have prevEq : count (4*(t:ℤ)*4^2) (8*(t:ℤ)*4^2) (oddHole p) = oddHoles t 1 p := by
    norm_num [oddHoles]
    congr 1 <;> ring
  have coll := collision_inequality src exclude lc.relation hlr bounds halfWindow lc.multiplicity blocked
  rw [card, prevEq] at coll
  have ss : (S.card:ℚ) ≤ 1 := by exact_mod_cast lc.size
  have fs : ((fourOffsets (insert 0 Q) κ).card:ℚ) ≤ 1 := by exact_mod_cast lc.fours
  push_cast at coll
  have cW := mul_le_mul_of_nonneg_right ss hW
  have cV := mul_le_mul_of_nonneg_right fs hV
  have cP := mul_le_mul_of_nonneg_right ss hP
  nlinarith
theorem eventual_opposite_extension (m : ℕ) (hm : 2 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    EventuallyFromSources m ε OppositeExtension := by
  filter_upwards [eventual_low_source m (by omega) ε hε,
    eventual_qoo m ε hε, eventual_combined_budgets m ε hε,
    eventually_ge_atTop 24] with t source regress budget ht
  intro p ctx sources
  apply opposite_extension_of_budgets ht (source p ctx) (regress p ctx sources 2 (by omega) hm)
  · have hb := budget p ctx 2 hm
    have ho : (oddHoles t 2 p:ℚ)+fourHoles t 2 p ≤ holes t 2 p := by
      exact_mod_cast odd_four_le_holes t 2 p
    have he : 0 ≤ ε*(t:ℚ) := by positivity
    linarith
  · have hb := budget p ctx 1 (by omega)
    have ho : (oddHoles t 1 p:ℚ)+fourHoles t 1 p ≤ holes t 1 p := by
      exact_mod_cast odd_four_le_holes t 1 p
    have hv : (0:ℚ) ≤ fourHoles t 1 p := by exact_mod_cast count_nonneg _ _ _
    have hw : (0:ℚ) ≤ oddBlanks t 1 p := by exact_mod_cast count_nonneg _ _ _
    have he : 0 ≤ ε*(t:ℚ) := by positivity
    linarith
end
end OMA.GSrcLean.Shaped
end

-- from module GSSLowKernels
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
structure LowKernels (t : ℕ) (p : ℤ → Prop) : Prop where
  extension : LowExtension t p
  opposite : OppositeExtension t p
  persistent : ∀ Q S : Finset ℤ, ∀ κ d1 z : ℤ,
    Q.card=5 → (∀ q ∈ Q, q ≤ 128*(t:ℤ)) → 256*(t:ℤ)<z → z≤384*(t:ℤ) →
    Persistent t 3 p (insert z Q) S κ d1 → False
  alternating : ∀ Q : Finset ℤ, ∀ r s z : ℤ,
    Q.card=5 → (∀ q ∈ Q, q ≤ 128*(t:ℤ)) → 256*(t:ℤ)<z → z≤384*(t:ℤ) →
    Alternating t 3 p (insert z Q) r s → False
theorem low_terminal {t : ℕ} {p : ℤ → Prop} (free : ¬ OMA.AllK.SH p 2 t)
    {Q : Finset ℤ} {z : ℤ} (card : Q.card=5) (bound : ∀ q ∈ Q, q ≤ 128*(t:ℤ))
    (zl : 256*(t:ℤ)<z) (zr : z≤384*(t:ℤ)) (cl : IsClique p (insert z Q)) : False := by
  apply free
  refine ⟨Q,z,card,cl,?_,?_,?_⟩
  · intro q hq; convert bound q hq using 1 <;> ring
  · convert zl using 1 <;> ring
  · convert zr using 1 <;> ring
theorem eventual_low_kernels (m : ℕ) (hm : 2 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    EventuallyFromSources m ε LowKernels := by
  by_cases hm3 : 3 ≤ m
  · filter_upwards [eventual_low_extension m hm ε hε,
      eventual_opposite_extension m hm ε hε,
      eventual_persistent m ε hε,eventual_alternating m hm3 ε hε]
      with t ext opp persist alt
    intro p ctx src
    refine ⟨ext p ctx src,opp p ctx src,?_,?_⟩
    · intro Q S κ d1 z _ _ _ _ P
      exact persist p ctx src 3 (by omega) hm3 (insert z Q) S κ d1 P
    · intro Q r s z _ _ _ _ A
      exact alt p ctx src (insert z Q) r s A
  · have hm2 : m=2 := by omega
    subst m
    filter_upwards [eventual_low_extension 2 hm ε hε,
      eventual_opposite_extension 2 hm ε hε] with t ext opp
    intro p ctx src
    refine ⟨ext p ctx src,opp p ctx src,?_,?_⟩
    · intro Q S κ d1 z card bound zl zr P
      exact low_terminal ctx.free card bound zl zr P.clique
    · intro Q r s z card bound zl zr A
      exact low_terminal ctx.free card bound zl zr A.clique
end OMA.GSrcLean.Shaped
end

-- from module GSSMixed
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem mixed_five_impossible {t : ℕ} {p : ℤ → Prop} {Q S : Finset ℤ} {κ d0 d1 : ℤ}
    (kernels : LowKernels t p) (cl : IsClique p Q) (card : Q.card=5)
    (bound : ∀ d ∈ Q, d ≤ 128*(t:ℤ))
    (evenFour : ∀ d ∈ Q, d%2=0 → d%4=0)
    (oddMem : ∃ o ∈ Q, o%2=1) (evenMem : ∃ e ∈ Q, e%2=0)
    (ko : κ%2=1) (lc : LowClass t Q S κ d0 d1) : False := by
  obtain ⟨z,hz,zl,zr,zcl⟩ := kernels.extension Q S κ d0 d1 cl bound lc
  have zo : z%2=1 := by omega
  have ht0 : (0:ℤ) ≤ t := by positivity
  have zn : z ∉ Q := by intro h; have := bound z h; omega
  have zcard : (insert z Q).card=6 := by rw [card_insert_of_notMem zn,card]
  obtain ⟨o,om,oo⟩ := oddMem
  obtain ⟨e,em,ee⟩ := evenMem
  have fourSub : (insert z Q).filter (fun d => d%4=0) ⊆ Q.erase o := by
    intro d hd
    obtain ⟨hd,hf⟩ := mem_filter.mp hd
    have dm : d ∈ Q := (mem_insert.mp hd).resolve_left (by intro he; subst d; omega)
    exact mem_erase.mpr ⟨by intro he; subst d; omega,dm⟩
  have fourSize : ((insert z Q).filter (fun d => d%4=0)).card ≤ 4 := by
    have := card_le_card fourSub
    rw [card_erase_of_mem om,card] at this
    exact this
  have oddSub : (insert z Q).filter oddZ ⊆ (insert z Q).erase e := by
    intro d hd
    obtain ⟨hd,ho⟩ := mem_filter.mp hd
    exact mem_erase.mpr ⟨by intro he; subst d; dsimp [oddZ] at ho; omega,hd⟩
  have oddSize : ((insert z Q).filter oddZ).card ≤ 5 := by
    have := card_le_card oddSub
    rw [card_erase_of_mem (mem_insert_of_mem em),zcard] at this
    exact this
  apply kernels.persistent Q (insert 0 ((insert z Q).filter (fun d => d%4=0))) 2 (128*(t:ℤ)) z card bound zl (by have := lc.order; omega)
  apply persistent_initial zcl zcard
    (by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · have := lc.order; omega
      · have := bound d hd; omega) (by norm_num)
    (by
      intro d hd hc
      rcases mem_insert.mp hd with rfl | hd
      · omega
      · have := evenFour d hd (by omega); omega)
    (by
      intro d hd hc
      have dm : d ∈ Q := (mem_insert.mp hd).resolve_left (by intro he; subst d; omega)
      exact bound d dm) fourSize
    ⟨z,mem_filter.mpr ⟨mem_insert_self _ _,zo⟩⟩ oddSize
theorem two_odd_four_of_kernels {t : ℕ} {p : ℤ → Prop}
    (ht : 1024 ≤ t) (kernels : LowKernels t p) (budget : 3*holes t 1 p ≤ t) :
    TwoOddFour t p := by
  intro o o' e f cl card oo oo' diff ef ff ob ob' eb fb
  have ht0 : (0:ℤ) ≤ t := by positivity
  have op := (cl.1 o (by simp)).1
  have op' := (cl.1 o' (by simp)).1
  have ep := (cl.1 e (by simp)).1
  have fp := (cl.1 f (by simp)).1
  apply level_one_six_count (e := e) (f := f) (o := o) (o' := o') (o'' := o')
    ht budget ep.le fp.le eb fb ef ff op.le op'.le op'.le (by omega) ob' ob' oo oo' oo'
  intro v vl vr vf hall
  let K : Finset ℤ := {o,o',e,f}
  let Q := insert v K
  have vn : v ∉ K := by
    intro h
    simp only [K,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega
  have Qcl : IsClique p Q := by
    apply OMA.TheoremG.clique_insert cl (by omega)
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · simpa using hall.1
    · exact hall.2.2.2.1
    · exact hall.2.2.2.2.1
    · exact hall.2.1
    · exact hall.2.2.1
  have Qcard : Q.card=5 := by rw [card_insert_of_notMem vn]; exact congrArg Nat.succ card
  have Qbound : ∀ d ∈ Q, d ≤ 128*(t:ℤ) := by
    intro d hd
    simp only [Q,K,mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  let κ := 4-o'
  have ko : κ%2=1 := by dsimp [κ]; omega
  have kO : (κ+o)%4=2 := by dsimp [κ]; omega
  have kO' : (κ+o')%8=4 := by dsimp [κ]; omega
  have rel : RelationClass (insert 0 Q) {o} κ := by
    constructor
    · intro d hd; simp only [mem_singleton] at hd; subst d
      simp [Q,K]
    · intro d hd
      simp only [Q,K,mem_insert,mem_singleton] at hd
      simp only [mem_singleton]
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro d hd hn
      simp only [Q,K,mem_insert,mem_singleton] at hd
      simp only [mem_singleton] at hn
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  apply mixed_five_impossible kernels Qcl Qcard Qbound
    (by
      intro d hd he
      simp only [Q,K,mem_insert,mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega)
    ⟨o,by simp [Q,K],oo⟩ ⟨e,by simp [Q,K],by omega⟩ ko
  exact low_singleton_class Qcl Qcard rel op.le (by omega)
theorem three_odd_four_of_kernels {t : ℕ} {p : ℤ → Prop}
    (ht : 1024 ≤ t) (kernels : LowKernels t p) (budget : 3*holes t 1 p ≤ t) :
    ThreeOddFour t p := by
  intro o o' y e cl card oo oo' yo same diff ef ob ob' eb yb
  have ht0 : (0:ℤ) ≤ t := by positivity
  have op := (cl.1 o (by simp)).1
  have op' := (cl.1 o' (by simp)).1
  have yp := (cl.1 y (by simp)).1
  have ep := (cl.1 e (by simp)).1
  apply level_one_six_count (e := e) (f := 0) (o := o) (o' := o') (o'' := y)
    ht budget ep.le le_rfl (by omega) (by omega) ef (dvd_zero 4)
    op.le op'.le yp.le (by omega) (by omega) yb oo oo' yo
  intro v vl vr vf hall
  let K : Finset ℤ := {o,o',y,e}
  let Q := insert v K
  have vn : v ∉ K := by
    intro h
    simp only [K,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega
  have Qcl : IsClique p Q := by
    apply OMA.TheoremG.clique_insert cl (by omega)
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · simpa using hall.1
    · exact hall.2.2.2.1
    · exact hall.2.2.2.2.1
    · exact hall.2.2.2.2.2
    · exact hall.2.1
  have Qcard : Q.card=5 := by rw [card_insert_of_notMem vn]; exact congrArg Nat.succ card
  have Qbound : ∀ d ∈ Q, d ≤ 128*(t:ℤ) := by
    intro d hd
    simp only [Q,K,mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  let κ := 4-y
  have ko : κ%2=1 := by dsimp [κ]; omega
  have kO : (κ+o)%4=2 := by dsimp [κ]; omega
  have kO' : (κ+o')%4=2 := by dsimp [κ]; omega
  have ky : (κ+y)%8=4 := by dsimp [κ]; omega
  have rel : RelationClass (insert 0 Q) {o,o'} κ := by
    constructor
    · intro d hd
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl | rfl <;> simp [Q,K]
    · intro d hd
      simp only [Q,K,mem_insert,mem_singleton] at hd
      simp only [mem_insert,mem_singleton]
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro d hd hn
      simp only [Q,K,mem_insert,mem_singleton] at hd
      simp only [mem_insert,mem_singleton,not_or] at hn
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have oddSub : oddOffsets (insert 0 Q) κ ⊆ {0,v,e} := by
    intro d hd
    obtain ⟨hd,hm⟩ := mem_filter.mp hd
    simp only [Q,K,mem_insert,mem_singleton] at hd
    simp only [mem_insert,mem_singleton]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have oddSize : ({0,v,e} : Finset ℤ).card ≤ 3 := by
    have h1 := card_insert_le (0:ℤ) ({v,e} : Finset ℤ)
    have h2 := card_insert_le v ({e} : Finset ℤ)
    simp only [card_singleton] at h2
    omega
  have fourSub : fourOffsets (insert 0 Q) κ ⊆ {y} := by
    intro d hd
    obtain ⟨hd,hm⟩ := mem_filter.mp hd
    simp only [Q,K,mem_insert,mem_singleton] at hd
    simp only [mem_singleton]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have lc : LowClass t Q {o,o'} κ 0 (8*(t:ℤ)) := by
    refine ⟨rel,le_rfl,by positivity,?_,Or.inr ⟨?_,le_rfl,?_,?_⟩⟩
    · intro d hd
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl | rfl <;> omega
    · have := card_insert_le o ({o'} : Finset ℤ)
      simp only [card_singleton] at this
      omega
    · intro v'
      exact (card_filter_le _ _).trans ((card_le_card oddSub).trans oddSize)
    · simpa only [card_singleton] using card_le_card fourSub
  apply mixed_five_impossible kernels Qcl Qcard Qbound
    (by
      intro d hd he
      simp only [Q,K,mem_insert,mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega)
    ⟨o,by simp [Q,K],oo⟩ ⟨v,by simp [Q],by omega⟩ ko lc
theorem eventual_mixed_shapes (m : ℕ) (hm : 2 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    EventuallyFromSources m ε (fun t p => TwoOddFour t p ∧ ThreeOddFour t p) := by
  filter_upwards [eventual_low_kernels m hm ε hε,OMA.TheoremG.eventual_budgets m ε hε,
    eventually_ge_atTop 1024] with t kernels budget ht
  intro p ctx src
  have hb := (budget p ctx.ind ctx.dense).1 1 (by omega)
  change 3*(holes t 1 p:ℚ) ≤ t-ε*t at hb
  have et : 0 ≤ ε*(t:ℚ) := by positivity
  have hInt : 3*holes t 1 p ≤ t := by exact_mod_cast (show 3*(holes t 1 p:ℚ) ≤ t by linarith)
  exact ⟨two_odd_four_of_kernels ht (kernels p ctx src) hInt,
    three_odd_four_of_kernels ht (kernels p ctx src) hInt⟩
end
end OMA.GSrcLean.Shaped
end

-- from module GSSOneOdd
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
def OneOddFour42 (t : ℕ) (p : ℤ → Prop) : Prop :=
  ∀ x a b c : ℤ, 0 < x → 0 < a → 0 < b → 0 < c →
    x ≤ 42*(t:ℤ) → a ≤ 42*(t:ℤ) → b ≤ 42*(t:ℤ) → c ≤ 42*(t:ℤ) →
    x%2=1 → a%2=0 → b%2=0 → c%2=0 → tri p a b c →
    ¬ (p x ∧ p (x+a) ∧ p (x+b) ∧ p (x+c))
theorem one_odd_four_of_kernels {t : ℕ} {p : ℤ → Prop}
    (ht : 24 ≤ t) (kernels : LowKernels t p)
    (budget : (holes t 1 p:ℚ) ≤ (t:ℚ)/3)
    {K : Finset ℤ} {x : ℤ} (cl : IsClique p K) (card : K.card=4)
    (xm : x ∈ K) (xo : x%2=1) (ev : ∀ d ∈ K, d ≠ x → d%2=0)
    (bound : ∀ d ∈ K, d ≤ 42*(t:ℤ)) : False := by
  have ht0 : (0:ℤ) ≤ t := by positivity
  have xp := (cl.1 x xm).1
  have xb := bound x xm
  have zero : (0:ℤ) ∉ K := by intro h; have := (cl.1 0 h).1; omega
  let κ := 4-x
  have ko : κ%2=1 := by dsimp [κ]; omega
  have kx : (κ+x)%8=4 := by dsimp [κ]; omega
  have kxx : κ%8 ≠ x%8 := by omega
  have blocked : ∀ y, 64*(t:ℤ) < y → y ≤ 86*(t:ℤ) → y%8=κ%8 →
      ¬∀ d ∈ insert 0 K, p (y+d) := by
    intro y hy hy' hk hall
    have yp : 0 < y := by omega
    have ky : (κ+y)%4=2 := by omega
    have yn : y ∉ K := by intro h; have := bound y h; omega
    let Q := insert y K
    have Qcl : IsClique p Q := OMA.TheoremG.clique_insert cl yp hall
    have Qcard : Q.card=5 := by rw [card_insert_of_notMem yn,card]
    have Qmx : ∀ d ∈ Q, d ≤ y := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · rfl
      · have := bound d hd; omega
    have Qbound : ∀ d ∈ Q, d ≤ 128*(t:ℤ) := by
      intro d hd; have := Qmx d hd; omega
    have xx : (x+x)%4=2 := by omega
    have rel : RelationClass (insert 0 Q) {x} x := by
      constructor
      · intro d hd
        simp only [mem_singleton] at hd
        subst d
        exact mem_insert_of_mem (mem_insert_of_mem xm)
      · intro d hd
        rcases mem_insert.mp hd with rfl | hd
        · simp only [mem_singleton]; omega
        · rcases mem_insert.mp hd with rfl | hd
          · simp only [mem_singleton]; omega
          · by_cases he : d=x
            · subst d; simp only [mem_singleton]; exact iff_of_true trivial xx
            · have := ev d hd he
              simp only [mem_singleton]; omega
      · intro d hd hn
        have hdx : d ≠ x := by simpa only [mem_singleton] using hn
        rcases mem_insert.mp hd with rfl | hd
        · exact Or.inl (by simpa using xo)
        · rcases mem_insert.mp hd with rfl | hd
          · exact Or.inr (by omega)
          · have := ev d hd hdx; exact Or.inl (by omega)
    have Qzero : (0:ℤ) ∉ Q := by intro h; have := (Qcl.1 0 h).1; omega
    have xy : x ≠ y := by omega
    have dc : (((insert 0 Q).erase x).erase y).card=4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,mem_insert_of_mem (mem_insert_self _ _)⟩),
        card_erase_of_mem (mem_insert_of_mem (mem_insert_of_mem xm)),
        card_insert_of_notMem Qzero,Qcard]
    have oddSub : oddOffsets (insert 0 Q) x ⊆ ((insert 0 Q).erase x).erase y := by
      intro d hd
      obtain ⟨hd,ho⟩ := mem_filter.mp hd
      exact mem_erase.mpr ⟨by intro he; subst d; omega,
        mem_erase.mpr ⟨by intro he; subst d; omega,hd⟩⟩
    have fours : fourOffsets (insert 0 Q) x = {y} := by
      ext d
      simp only [fourOffsets,mem_filter,mem_singleton]
      constructor
      · rintro ⟨hd,hf⟩
        rcases mem_insert.mp hd with rfl | hd
        · omega
        · rcases mem_insert.mp hd with rfl | hd
          · rfl
          · by_cases he : d=x
            · subst d; omega
            · have := ev d hd he; omega
      · rintro rfl; exact ⟨mem_insert_of_mem (mem_insert_self _ _),by omega⟩
    have lc : OppositeClass t Q {x} x x x := by
      refine ⟨rel,le_of_lt xp,le_rfl,?_,by simp,xb,?_,?_⟩
      · intro d hd; simp only [mem_singleton] at hd; subst d; exact ⟨le_rfl,le_rfl⟩
      · intro v
        calc _ ≤ (oddOffsets (insert 0 Q) x).card := card_filter_le _ _
             _ ≤ (((insert 0 Q).erase x).erase y).card := card_le_card oddSub
             _ = 4 := dc
      · rw [fours]; simp
    obtain ⟨z,hzk,hz,hz',zcl⟩ := kernels.opposite Q {x} x x x Qcl Qbound lc
    have zn : z ∉ Q := by intro h; have := Qmx z h; omega
    have six : (insert z Q).card=6 := by rw [card_insert_of_notMem zn,Qcard]
    have sixbound : ∀ d ∈ insert z Q, d ≤ 512*(t:ℤ) := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · omega
      · have := Qmx d hd; omega
    apply kernels.alternating Q κ x z Qcard Qbound hz (by omega)
    apply alternating_initial zcl six sixbound ko xo (by omega)
    · intro d hd odd
      rcases mem_insert.mp hd with rfl | hd
      · exact Or.inr hzk
      · rcases mem_insert.mp hd with rfl | hd
        · exact Or.inl hk
        · by_cases he : d=x
          · exact Or.inr (congrArg (fun u : ℤ => u%8) he)
          · have := ev d hd he; omega
    · exact ⟨y,mem_insert_of_mem (mem_insert_self _ _),hk⟩
    · exact ⟨x,mem_insert_of_mem (mem_insert_of_mem xm),rfl⟩
    · intro d hd hr
      rcases mem_insert.mp hd with rfl | hd
      · omega
      · rcases mem_insert.mp hd with rfl | hd
        · omega
        · by_cases he : d=x
          · subst d; omega
          · have := ev d hd he; omega
  have Dcard : ((insert 0 K).erase x).card=4 := by
    rw [card_erase_of_mem (mem_insert_of_mem xm),card_insert_of_notMem zero,card]
  have oddSub : oddOffsets (insert 0 K) κ ⊆ (insert 0 K).erase x := by
    intro d hd
    obtain ⟨hd,ho⟩ := mem_filter.mp hd
    exact mem_erase.mpr ⟨by intro he; subst d; omega,hd⟩
  have mult : ∀ v : ℤ, ((oddOffsets (insert 0 K) κ).filter (fun d => (κ+d)%8=v)).card ≤ 4 := by
    intro v
    calc _ ≤ (oddOffsets (insert 0 K) κ).card := card_filter_le _ _
         _ ≤ ((insert 0 K).erase x).card := card_le_card oddSub
         _ = 4 := Dcard
  have fours : fourOffsets (insert 0 K) κ = {x} := by
    ext d
    simp only [fourOffsets,mem_filter,mem_singleton]
    constructor
    · rintro ⟨hd,hf⟩
      rcases mem_insert.mp hd with rfl | hd
      · omega
      · by_contra he
        have := ev d hd he
        omega
    · rintro rfl; exact ⟨mem_insert_of_mem xm,kx⟩
  have cnt := good_class_count (D := insert 0 K) (κ := κ) (m := 4)
    (L := 64*(t:ℤ)) (R := 128*(t:ℤ)) (by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · constructor <;> omega
      · have := (cl.1 d hd).1; have := bound d hd; constructor <;> omega)
    (by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact Or.inl (by simpa using ko)
      · by_cases he : d=x
        · subst d; exact Or.inr kx
        · have := ev d hd he; exact Or.inl (by omega)) mult blocked
  rw [fours,card_singleton] at cnt
  have Oeq : count (64*(t:ℤ)) (128*(t:ℤ)) (oddHole p) = oddHoles t 1 p := by
    unfold oddHoles; congr 1 <;> ring
  have Veq : count (64*(t:ℤ)) (128*(t:ℤ)) (fun x => x%8=4 ∧ ¬p x) = fourHoles t 1 p := by
    unfold fourHoles; congr 1 <;> ring
  rw [Oeq,Veq] at cnt
  have lower := mod_count (t := κ) (show 64*(t:ℤ) ≤ 86*(t:ℤ) by omega) (by decide : (0:ℤ)<8)
  have holeParts := odd_four_le_holes t 1 p
  have Vnonneg : 0 ≤ fourHoles t 1 p := count_nonneg _ _ _
  have total : 22*(t:ℤ)-7 ≤ 32*holes t 1 p := by norm_num at cnt; omega
  have totalQ : 22*(t:ℚ)-7 ≤ 32*(holes t 1 p:ℚ) := by exact_mod_cast total
  have htQ : (24:ℚ) ≤ t := by exact_mod_cast ht
  linarith
theorem eventual_one_odd_four (m : ℕ) (hm : 2 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    EventuallyFromSources m ε OneOddFour42 := by
  filter_upwards [eventual_low_kernels m hm ε hε,
    eventual_combined_budgets m ε hε, eventually_ge_atTop 24] with t kernels budget ht
  intro p ctx sources x a b c xp ap bp cp xb ab bb cb xo ae be ce tri hall
  let K : Finset ℤ := insert x {a,b,c}
  have cl : IsClique p K := by
    apply OMA.TheoremG.clique_insert (OMA.TheoremG.triangle_is_clique ap bp cp tri) xp
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simpa using hall.1
    · exact hall.2.1
    · exact hall.2.2.1
    · exact hall.2.2.2
  have card : K.card=4 := by
    obtain ⟨_,_,_,hab,hac,hbc,_⟩ := tri
    have hxa : x ≠ a := by omega
    have hxb : x ≠ b := by omega
    have hxc : x ≠ c := by omega
    simp [K,hxa,hxb,hxc,hab,hac,hbc]
  have hb := budget p ctx 1 (by omega)
  have Wnonneg : (0:ℚ) ≤ oddBlanks t 1 p := by exact_mod_cast count_nonneg _ _ _
  have et : 0 ≤ ε*(t:ℚ) := by positivity
  apply one_odd_four_of_kernels ht (kernels p ctx sources)
    (by linarith) cl card (mem_insert_self _ _) xo
  · intro d hd ne
    simp only [K,mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  · intro d hd
    simp only [K,mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> assumption
theorem family_A_count {t : ℕ} {p : ℤ → Prop} (kill : OneOddFour42 t p)
    {a b c : ℤ} (tr : BottomTriangle t p a b c)
    (ea : a%2=0) (eb : b%2=0) (ec : c%2=0) :
    4*(t:ℤ) ≤ 4*oddHoles t 0 p := by
  have ht : (0:ℤ) ≤ t := by positivity
  obtain ⟨ha, hb, hc, ha', hb', hc', tri⟩ := tr
  have bound := charge4S (l := 16*(t:ℤ)) (r := 24*(t:ℤ)) (L := 16*(t:ℤ)) (R := 32*(t:ℤ))
    (p := p) (S := oddZ) (P1 := oddZ) (P2 := oddZ) (P3 := oddZ) (P4 := oddZ)
    (i := 0) (j := a) (k := b) (m := c)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
    (by
      intro y hy hy' ho hall
      rw [add_zero] at hall
      exact kill y a b c (by omega) ha hb hc (by omega) (by omega) (by omega) (by omega)
        ho ea eb ec tri hall)
    (by intro y _ _ ho; dsimp only [oddZ] at *; omega)
  have exactCount := mod_count (t := 1) (l := 16*(t:ℤ)) (r := 24*(t:ℤ))
    (by omega) (show (0:ℤ)<2 by decide)
  change count (16*(t:ℤ)) (24*(t:ℤ)) oddZ = _ at exactCount
  have hc : count (16*(t:ℤ)) (24*(t:ℤ)) oddZ = 4*t := by omega
  rw [hc] at bound
  simp only [oddHoles, pow_zero, mul_one]
  linarith
theorem family_A_from_one_odd (m : ℕ) (ε : ℚ) (hε : 0 < ε)
    (lemma12b : EventuallyFromSources m ε OneOddFour42) :
    EventuallyFromSources m ε FamilyA := by
  filter_upwards [lemma12b, OMA.TheoremG.eventual_budgets m ε hε, eventually_gt_atTop 0]
    with t kill budget ht
  intro p ctx src a b c tr ea eb ec
  have countBound := family_A_count (kill p ctx src) tr ea eb ec
  have upper := (budget p ctx.ind ctx.dense).1 0 (Nat.zero_le m)
  have op := odd_four_le_holes t 0 p
  have nonneg := count_nonneg (16*(t:ℤ)*4^0) (32*(t:ℤ)*4^0) (fun x => x%8=4 ∧ ¬p x)
  change 0 ≤ fourHoles t 0 p at nonneg
  have oq : (oddHoles t 0 p:ℚ) ≤ holes t 0 p := by exact_mod_cast (show oddHoles t 0 p ≤ holes t 0 p by omega)
  change 3*(holes t 0 p:ℚ) ≤ t-ε*t at upper
  have cq : 4*(t:ℚ) ≤ 4*oddHoles t 0 p := by exact_mod_cast countBound
  have tq : (0:ℚ) < t := by exact_mod_cast ht
  nlinarith [mul_pos hε tq]
theorem eventual_family_A (m : ℕ) (hm : 2 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    EventuallyFromSources m ε FamilyA :=
  family_A_from_one_odd m ε hε (eventual_one_odd_four m hm ε hε)
end
end OMA.GSrcLean.Shaped
end

-- from module GSSAS
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem as_level_one_blocked {t : ℕ} {p : ℤ → Prop} {o y a b : ℤ}
    (kernels : LowKernels t p) (cl : IsClique p {o,y,a,b})
    (card : ({o,y,a,b} : Finset ℤ).card=4) (oo : o%2=1)
    (yk : y%8=(4-o)%8) (ae : a%2=0) (be : b%2=0)
    (ob : o ≤ 8*(t:ℤ)) (ab : a ≤ 8*(t:ℤ)) (bb : b ≤ 8*(t:ℤ))
    (yl : 16*(t:ℤ) < y) (yb : y ≤ 24*(t:ℤ)) :
    ∀ v, 64*(t:ℤ) < v → v ≤ 128*(t:ℤ)-y → v%8=o%8 →
      ¬∀ d ∈ insert 0 ({o,y,a,b} : Finset ℤ), p (v+d) := by
  have ht0 : (0:ℤ) ≤ t := by positivity
  have op := (cl.1 o (by simp)).1
  have yp := (cl.1 y (by simp)).1
  have ap := (cl.1 a (by simp)).1
  have bp := (cl.1 b (by simp)).1
  have yo : y%2=1 := by omega
  intro v vl vr vk hall
  let K : Finset ℤ := {o,y,a,b}
  let Q := insert v K
  have vn : v ∉ K := by
    intro h
    simp only [K,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega
  have Qcl : IsClique p Q := OMA.TheoremG.clique_insert cl (by omega) hall
  have Qcard : Q.card=5 := by rw [card_insert_of_notMem vn]; exact congrArg Nat.succ card
  have Qbound : ∀ d ∈ Q, d ≤ 128*(t:ℤ) := by
    intro d hd
    simp only [Q,K,mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  let κ := 4-o
  have ko : κ%2=1 := by dsimp [κ]; omega
  have ky : (κ+y)%4=2 := by dsimp [κ]; omega
  have kov : (κ+v)%8=4 := by dsimp [κ]; omega
  have koo : (κ+o)%8=4 := by dsimp [κ]; omega
  have rel : RelationClass (insert 0 Q) {y} κ := by
    constructor
    · intro d hd; simp only [mem_singleton] at hd; subst d; simp [Q,K]
    · intro d hd
      simp only [Q,K,mem_insert,mem_singleton] at hd
      simp only [mem_singleton]
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro d hd hn
      simp only [Q,K,mem_insert,mem_singleton] at hd
      simp only [mem_singleton] at hn
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have lc := low_singleton_class Qcl Qcard rel yp.le yb
  obtain ⟨z,zk,zl,zr,zcl⟩ := kernels.extension Q {y} κ y y Qcl Qbound lc
  have zn : z ∉ Q := by intro h; have := Qbound z h; omega
  have zcard : (insert z Q).card=6 := by rw [card_insert_of_notMem zn,Qcard]
  apply kernels.alternating Q o κ z Qcard Qbound zl (by omega)
  apply alternating_initial zcl zcard
    (by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · omega
      · have := Qbound d hd; omega) oo ko (by dsimp [κ]; omega)
  · intro d hd odd
    simp only [Q,K,mem_insert,mem_singleton] at hd
    dsimp [κ] at *
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · exact ⟨o,by simp [Q,K],rfl⟩
  · exact ⟨y,by simp [Q,K],yk⟩
  · intro d hd hr
    simp only [Q,K,mem_insert,mem_singleton] at hd
    dsimp [κ] at *
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem as_bound_of_inputs {t : ℕ} {p : ℤ → Prop} {η : ℚ}
    (ht : 128 ≤ t) (hη : 0 < η) (smallη : η < 1/60) (ind : independent p)
    (kernels : LowKernels t p) (oneOdd : OneOddFour42 t p) (triangle : SmallTriangle t p)
    (c5 : (lambdaOne t p+excessOne t p:ℚ) ≤ (t:ℚ)/4+η*t)
    (Znonneg : 0 ≤ excessOne t p) (error : err (8*t) ≤ t) : ASBound η t p := by
  intro o y a b cl card oo yk am be ob ab bb yl yb
  have ht0 : (0:ℤ) ≤ t := by positivity
  have op := (cl.1 o (by simp)).1
  have yp := (cl.1 y (by simp)).1
  have ap := (cl.1 a (by simp)).1
  have bp := (cl.1 b (by simp)).1
  have yo : y%2=1 := by omega
  have full := as_level_one_blocked kernels cl card oo yk (by omega) be ob ab bb yl yb
  obtain ⟨d,e,g,dp,de,eg,df,ef,gf,tr,gb⟩ := triangle
  have hB := count_nonneg 0 (16*(t:ℤ)) (fun x => oddZ x ∧ blank p x)
  have hW := count_nonneg (32*(t:ℤ)) (64*(t:ℤ)) (blank p)
  have ZQ : (0:ℚ) ≤ excessOne t p := by exact_mod_cast Znonneg
  have bQ : (0:ℚ) ≤ count 0 (16*(t:ℤ)) (fun x => oddZ x ∧ blank p x) := by exact_mod_cast hB
  have WQ : (0:ℚ) ≤ count (32*(t:ℤ)) (64*(t:ℤ)) (blank p) := by exact_mod_cast hW
  have gQ : (g:ℚ) ≤ 18*(t:ℚ)-6*lambdaOne t p-6*excessOne t p+err (8*t) := by exact_mod_cast gb
  have etaT : η*(t:ℚ) ≤ (t:ℚ)/60 := by
    have := mul_le_mul_of_nonneg_right smallη.le (Nat.cast_nonneg t : (0:ℚ) ≤ t)
    linarith
  have smallg : g ≤ 42*(t:ℤ) := by
    have := lambda_nonneg t p
    omega
  let κ := (4-y)%8
  let c := ((κ+o)%8)/2
  let jl := (64*(t:ℤ)+o-1)/2
  let jr := (128*(t:ℤ)-y+o)/2
  let X := min (41*(t:ℤ)) (jr-g)
  have ko : κ%2=1 := by dsimp [κ]; omega
  have kr : 0 ≤ κ ∧ κ<8 := by dsimp [κ]; omega
  have ko' : (κ+y)%8=4 := by dsimp [κ]; omega
  have hc : 2*c=(κ+o)%8 := by dsimp [c,κ]; omega
  have co : c%2=1 := by dsimp [c,κ]; omega
  have cr : 0 ≤ c ∧ c<4 := by dsimp [c]; omega
  have jlEq : 2*jl=64*(t:ℤ)+o-1 := by dsimp [jl]; omega
  have jrLow : 128*(t:ℤ)-y+o-1 ≤ 2*jr := by dsimp [jr]; omega
  have jrHigh : 2*jr ≤ 128*(t:ℤ)-y+o := by dsimp [jr]; omega
  have cap : X ≤ 41*(t:ℤ) := min_le_left _ _
  have fit : X+g ≤ jr := by have := min_le_right (41*(t:ℤ)) (jr-g); dsimp [X]; omega
  have result := OMA.Six.astar6_core (p := p) (t := (t:ℤ)) (o := o) (o' := y) (e1 := a) (e2 := b)
    (R := y) (κ := κ) (c := c) (jl := jl) (jr := jr) (X1 := X)
    (g := g) (a4 := d) (b4 := e) (c4 := g)
    ht0 ind ⟨op,by omega⟩ ⟨by omega,le_rfl⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    (by omega) oo ⟨by omega,by omega⟩ be ko ko' kr hc co cr jlEq jrHigh jrLow
    (by
      intro v vl vr vk hall
      apply full v vl vr (by dsimp [κ] at vk; omega)
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2.1
      · exact hall.2.2.2.1
      · exact hall.2.2.2.2)
    ⟨dp,by omega,by omega⟩ ⟨by omega,by omega,by omega⟩ ⟨by omega,le_rfl,by omega⟩ fit
    (by
      intro x xo xl xr
      exact oneOdd x d e g (by omega) dp (by omega) (by omega)
        (by omega) (by omega) (by omega) smallg xo (by omega) (by omega) (by omega) tr)
  have resultQ : (X:ℚ) ≤ 16*(t:ℚ)+2*o+
      32*((count (16*(t:ℤ)) (32*(t:ℤ)) (oddHole p):ℚ)+count (64*(t:ℤ)) (128*(t:ℤ)) (oddHole p))+
      16*count (32*(t:ℤ)) (64*(t:ℤ)) (blank p)+13 := by exact_mod_cast result
  unfold lambdaOne at c5 gQ
  push_cast at c5 gQ
  have large : 32*η*(t:ℚ)+20 < (t:ℚ) := by
    have tq : (128:ℚ) ≤ t := by exact_mod_cast ht
    linarith
  have noCap : ¬41*(t:ℤ) ≤ jr-g := by
    intro hcap
    have xe : X=41*(t:ℤ) := min_eq_left hcap
    rw [xe] at resultQ
    push_cast at resultQ
    apply as_cutoff_impossible (o := (o:ℚ)) (by exact_mod_cast ob) bQ WQ ZQ c5 large
    linarith
  have xe : X=jr-g := min_eq_right (by omega)
  rw [xe] at resultQ
  push_cast at resultQ
  have floorQ : 128*(t:ℚ)-y+o-1 ≤ 2*(jr:ℚ) := by exact_mod_cast jrLow
  apply as_lower_bound bQ WQ ZQ c5 gQ
  linarith
theorem eventual_as_bound (m : ℕ) (hm : 2 ≤ m) (ε : ℚ) (hε : 0 < ε)
    (η : ℚ) (hη : 0 < η) (smallη : η < 1/60) : EventuallyFromSources m ε (ASBound η) := by
  filter_upwards [eventual_low_kernels m hm ε hε,eventual_one_odd_four m hm ε hε,
    eventual_small_triangle m (by omega) ε hε,eventual_c5 m hm ε hε η hη,
    OMA.TheoremG.scaled_err_small 8 (by norm_num : (0:ℚ)<1),eventually_ge_atTop 128]
    with t kernels oneOdd triangle c5 error ht
  intro p ctx src
  have Z := excess_one_lower (by omega : 1 ≤ m) ctx
  have Znonneg : 0 ≤ excessOne t p := by
    exact_mod_cast (show (0:ℚ) ≤ excessOne t p from le_trans (by positivity) Z)
  apply as_bound_of_inputs ht hη smallη ctx.ind (kernels p ctx src) (oneOdd p ctx src)
    (triangle p ctx) (c5 p ctx src).2 Znonneg
  exact_mod_cast (show (err (8*t):ℚ) ≤ t by simpa using error)
end
end OMA.GSrcLean.Shaped
end

-- from module GSSZero
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
theorem zero_shape_blocked {t : ℕ} {p : ℤ → Prop} {K : Finset ℤ} {κ : ℤ}
    (kernels : LowKernels t p) (cl : IsClique p K) (card : K.card=4)
    (bound : ∀ d ∈ K, d ≤ 24*(t:ℤ)) (kc : κ%4=2)
    (evenClass : ∀ d ∈ K, d%2=0 → d%8=κ%8)
    (oddNonempty : (K.filter oddZ).Nonempty) (oddSize : (K.filter oddZ).card ≤ 3) :
    ∀ y, 64*(t:ℤ) < y → y ≤ 104*(t:ℤ) → y%8=κ%8 →
      ¬∀ d ∈ insert 0 K, p (y+d) := by
  have ht0 : (0:ℤ) ≤ t := by positivity
  intro y hy hy' yk hall
  have yn : y ∉ K := by intro h; have := bound y h; omega
  let Q := insert y K
  have Qcl : IsClique p Q := OMA.TheoremG.clique_insert cl (by omega) hall
  have Qcard : Q.card=5 := by rw [card_insert_of_notMem yn,card]
  have Qbound : ∀ d ∈ Q, d ≤ 128*(t:ℤ) := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · omega
    · have := bound d hd; omega
  have goodQ : ∀ d ∈ Q, (κ+d)%2=1 ∨ (κ+d)%8=4 := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · right; omega
    · by_cases he : d%2=0
      · have := evenClass d hd he; right; omega
      · left; omega
  have rel : RelationClass (insert 0 Q) {0} κ := by
    refine ⟨by simp,?_,?_⟩
    · intro d hd
      simp only [mem_singleton]
      constructor
      · rintro rfl; simpa using kc
      · intro hb
        rcases mem_insert.mp hd with rfl | hd
        · rfl
        · have := goodQ d hd; omega
    · intro d hd hn
      exact goodQ d ((mem_insert.mp hd).resolve_left (by simpa only [mem_singleton] using hn))
  have lc := low_singleton_class Qcl Qcard rel (le_refl 0) (by positivity : (0:ℤ) ≤ 24*t)
  obtain ⟨z,zk,hz,hz',zcl⟩ := kernels.extension Q {0} κ 0 0 Qcl Qbound lc
  have zn : z ∉ Q := by intro h; have := Qbound z h; omega
  have zcard : (insert z Q).card=6 := by rw [card_insert_of_notMem zn,Qcard]
  have allClass : ∀ d ∈ insert z Q, d%2=0 → d%8=κ%8 := by
    intro d hd he
    rcases mem_insert.mp hd with rfl | hd
    · exact zk
    · rcases mem_insert.mp hd with rfl | hd
      · exact yk
      · exact evenClass d hd he
  have noFour : ∀ d ∈ insert z Q, d%4 ≠ 0 := by
    intro d hd hf
    have := allClass d hd (by omega)
    omega
  have fours : ((insert z Q).filter (fun d => d%4=0))=∅ := by
    apply filter_eq_empty_iff.mpr
    exact noFour
  have odds : (insert z Q).filter oddZ = K.filter oddZ := by
    have zo : ¬oddZ z := by dsimp [oddZ]; omega
    have yo : ¬oddZ y := by dsimp [oddZ]; omega
    simp only [Q,filter_insert,zo,yo,if_false]
  apply kernels.persistent Q (insert 0 ((insert z Q).filter (fun d => d%4=0))) κ (128*(t:ℤ)) z Qcard Qbound hz (by omega)
  apply persistent_initial zcl zcard
    (by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · omega
      · have := Qbound d hd; omega) kc
    (fun d hd hc => allClass d hd (by omega))
    (fun d hd hc => (noFour d hd hc).elim)
  · rw [fours]; norm_num
  · rw [odds]; exact oddNonempty
  · rw [odds]; omega
theorem zero_shapes_of_budgets {t : ℕ} {p : ℤ → Prop} (ht : 2 ≤ t)
    (kernels : LowKernels t p) (oneOdd : OneOddFour42 t p) (triangle : ShortTriangle t p)
    (budget0 : (holes t 0 p:ℚ) ≤ (t:ℚ)/3)
    (budget1 : (holes t 1 p+oddBlanks t 1 p:ℚ) ≤ (t:ℚ)/3) : ZeroShapes t p := by
  intro K κ cl card bound kc evenClass oddNonempty oddSize mult fourSize
  have ht0 : (0:ℤ) ≤ t := by positivity
  have blocked := zero_shape_blocked kernels cl card bound kc evenClass oddNonempty oddSize
  have forced := good_class_charge (D := K) (κ := κ) (m := 2)
    (P := fun y => y%8=κ%8 ∧ p y) (l := 64*(t:ℤ)) (r := 104*(t:ℤ))
    (L := 64*(t:ℤ)) (R := 128*(t:ℤ)) (by
      intro d hd; have := (cl.1 d hd).1; have := bound d hd; constructor <;> omega)
    (by
      intro d hd
      by_cases he : d%2=0
      · have := evenClass d hd he; right; omega
      · left; omega) mult (fun _ _ _ h => h.1) (by
      intro y hy hy' ⟨hk,hp⟩ hall
      apply blocked y hy hy' hk
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · simpa using hp
      · exact hall d hd)
  let c := κ/2
  have co : c%2=1 := by dsimp [c]; omega
  have cc : (2*c)%8=(κ+0)%8 := by dsimp [c]; omega
  have doubled := doubled_class_count (p := p) cc
    (show 64*(t:ℤ) ≤ 2*(32*(t:ℤ))-0 by omega)
    (show 2*(52*(t:ℤ))-0 ≤ 104*(t:ℤ) by omega)
  simp only [add_zero] at doubled
  let H := fun q : ℤ => q%4=c%4 ∧ ¬p q
  let N := count (32*(t:ℤ)) (52*(t:ℤ)) H
  have split : N ≤ count (32*(t:ℤ)) (52*(t:ℤ)) (fun q => q%4=c%4 ∧ p (2*q)) +
      count (32*(t:ℤ)) (52*(t:ℤ)) (fun q => oddZ q ∧ blank p q) := by
    apply count_cover2
    intro q _ _ ⟨hq,hn⟩
    by_cases hp : p (2*q)
    · exact Or.inl ⟨hq,hp⟩
    · exact Or.inr ⟨by dsimp [oddZ]; omega,hn,hp⟩
  have wb : count (32*(t:ℤ)) (52*(t:ℤ)) (fun q => oddZ q ∧ blank p q) ≤ oddBlanks t 1 p := by
    unfold oddBlanks; apply count_subinterval <;> norm_num <;> omega
  have Oeq : count (64*(t:ℤ)) (128*(t:ℤ)) (oddHole p)=oddHoles t 1 p := by
    unfold oddHoles; congr 1 <;> ring
  have Veq : count (64*(t:ℤ)) (128*(t:ℤ)) (fun x => x%8=4 ∧ ¬p x)=fourHoles t 1 p := by
    unfold fourHoles; congr 1 <;> ring
  rw [Oeq,Veq] at forced
  have fs : ((fourOffsets K κ).card:ℤ) ≤ 2 := by exact_mod_cast fourSize
  have Vnonneg : 0 ≤ fourHoles t 1 p := count_nonneg _ _ _
  have Nbound : N ≤ 2*holes t 1 p+oddBlanks t 1 p := by
    have := odd_four_le_holes t 1 p
    have := mul_le_mul_of_nonneg_right fs Vnonneg
    norm_num at forced
    nlinarith
  obtain ⟨a,b,c',ap,ab,bc,af,bf,cf,tr,cb⟩ := triangle
  have Dcard : ({0,a,b,c'} : Finset ℤ).card=4 := by
    simp [show (0:ℤ) ≠ a by omega,show (0:ℤ) ≠ b by omega,show (0:ℤ) ≠ c' by omega,
      show a ≠ b by omega,show a ≠ c' by omega,show b ≠ c' by omega]
  have charge := count_charge_finset (D := {0,a,b,c'}) (shift := fun d => d)
    (l := 16*(t:ℤ)) (r := 34*(t:ℤ)) (L := 16*(t:ℤ)) (R := 52*(t:ℤ))
    (P := fun x => x%4=c%4) (H := H) (by
      intro d hd
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> constructor <;> omega) (by
      intro x hx hx' hclass
      have kill := oneOdd x a b c' (by omega) ap (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) tr
      by_contra no
      dsimp [H] at no
      push Not at no
      apply kill
      refine ⟨?_,?_,?_,?_⟩
      · have hh := no 0 (by simp); simpa using hh (by simpa using hclass)
      · exact no a (by simp) (by omega)
      · exact no b (by simp) (by omega)
      · exact no c' (by simp) (by omega))
  rw [Dcard] at charge
  have Hsplit : count (16*(t:ℤ)) (52*(t:ℤ)) H = count (16*(t:ℤ)) (32*(t:ℤ)) H+N :=
    count_split (by omega) (by omega) H
  have Hodd : count (16*(t:ℤ)) (32*(t:ℤ)) H ≤ oddHoles t 0 p := by
    simp only [oddHoles,pow_zero,mul_one]
    apply count_mono
    intro x _ _ ⟨hc,hn⟩; exact ⟨by dsimp [oddZ]; omega,hn⟩
  rw [Hsplit] at charge
  have lower := mod_count (t := c) (show 16*(t:ℤ) ≤ 34*(t:ℤ) by omega) (by decide : (0:ℤ)<4)
  have oddle : oddHoles t 0 p ≤ holes t 0 p := by
    have := odd_four_le_holes t 0 p
    have : 0 ≤ fourHoles t 0 p := count_nonneg _ _ _
    omega
  have total : 18*(t:ℤ)-3 ≤ 16*holes t 0 p+32*holes t 1 p+16*oddBlanks t 1 p := by
    norm_num at charge; omega
  have totalQ : 18*(t:ℚ)-3 ≤ 16*(holes t 0 p:ℚ)+32*(holes t 1 p:ℚ)+16*(oddBlanks t 1 p:ℚ) :=
    by exact_mod_cast total
  have Wnonneg : (0:ℚ) ≤ oddBlanks t 1 p := by exact_mod_cast count_nonneg _ _ _
  have htQ : (2:ℚ) ≤ t := by exact_mod_cast ht
  linarith
theorem eventual_zero_shapes (m : ℕ) (hm : 2 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    EventuallyFromSources m ε ZeroShapes := by
  filter_upwards [eventual_low_kernels m hm ε hε,eventual_one_odd_four m hm ε hε,
    eventual_short_triangle m (by omega) ε hε,eventual_combined_budgets m ε hε,
    eventually_ge_atTop 2] with t kernels oneOdd triangle budget ht
  intro p ctx src
  apply zero_shapes_of_budgets ht (kernels p ctx src) (oneOdd p ctx src) (triangle p ctx)
  · have hb := budget p ctx 0 (by omega)
    have Wnonneg : (0:ℚ) ≤ oddBlanks t 0 p := by exact_mod_cast count_nonneg _ _ _
    have et : 0 ≤ ε*(t:ℚ) := by positivity
    linarith
  · have hb := budget p ctx 1 (by omega)
    have et : 0 ≤ ε*(t:ℚ) := by positivity
    linarith
end
end OMA.GSrcLean.Shaped
end

-- from module GSSBottom
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
theorem eventual_five_families (m : ℕ) (hm : 2 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    EventuallyFromSources m ε (fun t p =>
      FamilyBi t p ∧ FamilyBii t p ∧ FamilyCi t p ∧ FamilyCii t p ∧ FamilyD t p) := by
  filter_upwards [eventual_zero_shapes m hm ε hε,eventual_mixed_shapes m hm ε hε,
    eventual_bottom_margins m ε hε] with t zero mixed margins
  intro p ctx src
  exact families_from_shapes (zero p ctx src) (mixed p ctx src).1 (mixed p ctx src).2
    (margins p ctx).1 (margins p ctx).2
theorem eventual_remaining_B (m : ℕ) (hm : 2 ≤ m) (ε : ℚ) (hε : 0 < ε) :
    EventuallyFromSources m ε FamilyBother := by
  filter_upwards [eventual_as_bound m hm ε hε (1/128) (by norm_num) (by norm_num),
    OMA.TheoremG.scaled_err_small 8 (by norm_num : (0:ℚ)<1/16),
    OMA.TheoremG.eventual_budgets m ε hε,eventually_ge_atTop 128]
    with t asbound error budget ht
  intro p ctx src
  apply remaining_B_of_as ht (asbound p ctx src) (by linarith)
  have hb := (budget p ctx.ind ctx.dense).1 0 (by omega)
  change 3*(holes t 0 p:ℚ) ≤ t-ε*t at hb
  have et : 0 ≤ ε*(t:ℚ) := by positivity
  linarith
theorem paper_family_inputs (m : ℕ) (hm : 2 ≤ m) : PaperFamilyInputs m := by
  refine ⟨eventual_family_A m (by omega),?_,?_,eventual_remaining_B m (by omega),?_,?_,?_⟩
  · intro ε hε
    filter_upwards [eventual_five_families m (by omega) ε hε] with t families
    intro p ctx src
    exact (families p ctx src).1
  · intro ε hε
    filter_upwards [eventual_five_families m (by omega) ε hε] with t families
    intro p ctx src
    exact (families p ctx src).2.1
  · intro ε hε
    filter_upwards [eventual_five_families m (by omega) ε hε] with t families
    intro p ctx src
    exact (families p ctx src).2.2.1
  · intro ε hε
    filter_upwards [eventual_five_families m (by omega) ε hε] with t families
    intro p ctx src
    exact (families p ctx src).2.2.2.1
  · intro ε hε
    filter_upwards [eventual_five_families m (by omega) ε hε] with t families
    intro p ctx src
    exact (families p ctx src).2.2.2.2
end OMA.GSrcLean.Shaped
end

-- from module GSShapedMain
section
namespace OMA.GSrcLean
theorem shaped_resII (m : ℕ) (hm : 2 ≤ m) : OMA.AllK.ShapedResII m := by
  exact Shaped.shaped_resII_from_inputs m (Shaped.paper_family_inputs m hm)
theorem shaped_resII_all : ∀ m : ℕ, 2 ≤ m → OMA.AllK.ShapedResII m := by
  exact shaped_resII
end OMA.GSrcLean
end

-- from module AllKComplete
section
namespace OMA.AllK
theorem erdos_865_sos_all : type_of% @Erdos865.erdos_865.variants.sos :=
  erdos_865_sos_all_of_C OMA.GSrcLean.shaped_resII_all
end OMA.AllK
end

-- Site glue: the official statement for every k >= 2 through the merged reduction R1 (copied above). R1's H1,
-- the k = 3 bound 5/8, is OMA.Cipollini.atThreshold; R1's main supplies k = 2 (the upstream theorem
-- erdos_865.variants.k2) and the lower bounds. R1's H2: k = 4 from S_4, and k >= 5 from RSC(m) for every
-- m >= 1 (the base case, the shaped Theorem G and the shaped type (II) step), each followed by dense doubles.
-- Step proof (proverF2r for @YevhenDiachenko0): a consequence of the copied lemmas.
namespace F2rE865R3H2

theorem csum (j : ℕ) :
    (1 + ∑ r ∈ Finset.Icc 1 (j + 1), (1 / 4 : ℝ) ^ r) = ∑ r ∈ Finset.range (j + 2), (1 / 4 : ℝ) ^ r := by
  induction j with
  | zero => simp [Finset.sum_range_succ]
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ih]
    exact (Finset.sum_range_succ _ _).symm

theorem key (N k : ℕ) : ∀ B ⊆ Finset.Icc 1 N, B.card ≥ Erdos865.f N k →
    ∃ S ⊆ B, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ B := by
  have hne : Set.Nonempty {m | ∀ A ⊆ Finset.Icc 1 N, A.card ≥ m →
      ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A} := by
    refine ⟨N + 1, fun A hA hAc => ?_⟩
    have h := Finset.card_le_card hA
    simp only [Nat.card_Icc] at h
    omega
  exact Nat.sInf_mem hne

end F2rE865R3H2

theorem OMA.solution : OMA.R_Erdos865_erdos_865_variants_sos_R3.H2 := by
  intro j ε hε
  have hasymp := OMA.AllK.erdos_865_sos_all (j + 3) (by omega)
  set c : ℝ := (1 / 2 : ℝ) * (1 + ∑ r ∈ Finset.Icc 1 (j + 3 - 2), (1 / 4 : ℝ) ^ r) with hcdef
  have hc : c = (1 / 2 : ℝ) * (∑ r ∈ Finset.range (j + 2), (1 / 4 : ℝ) ^ r) := by
    rw [hcdef, show j + 3 - 2 = j + 1 by omega, F2rE865R3H2.csum]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hb := hasymp.isLittleO.bound (show 0 < ε / (c + 1) by positivity)
  have h4 : Filter.Tendsto (fun n : ℕ => 4 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  filter_upwards [h4.eventually hb] with n hn
  intro A hA _ hcard _ _ _ _
  have hN : ((4 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  have hNn : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
  simp only [Real.norm_eq_abs, hN] at hn
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c * (4 * (n : ℝ)))] at hn
  have h1 := (abs_sub_le_iff.mp hn).1
  have hηc : ε / (c + 1) * c ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [← hc] at hcard
  have hfle : (Erdos865.f (4 * n) (j + 3) : ℝ) ≤ A.card := by
    nlinarith [mul_le_mul_of_nonneg_right hηc hNn]
  exact F2rE865R3H2.key (4 * n) (j + 3) A hA (by exact_mod_cast hfle)
