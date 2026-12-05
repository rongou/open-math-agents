import OMAStatements.S_mo_434721
import Mathlib

open OMA.S_mo_434721

lemma OMA.c_pow {n r : ℕ} {a : ℕ → ℕ} (h : IsAddChain n r a) :
    ∀ i, i ≤ r → a i ≤ 2 ^ i := by
  obtain ⟨h0, -, hinc, hadd⟩ := h
  have hmono : ∀ i j, i ≤ j → j ≤ r → a i ≤ a j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_refl _
    | succ j hij ih => intro hj; exact (ih (by omega)).trans (hinc j (by omega)).le
  intro i
  induction i with
  | zero => intro _; simp [h0]
  | succ i ih =>
    intro hi
    obtain ⟨j, k, hkj, hji, hsum⟩ := hadd (i + 1) (by omega) hi
    have h1 : a j ≤ a i := hmono j i (by omega) (by omega)
    have h2 : a k ≤ a i := hmono k i (by omega) (by omega)
    have h3 := ih (by omega)
    rw [hsum, pow_succ]
    omega

lemma OMA.c_log {n r : ℕ} {a : ℕ → ℕ} (h : IsAddChain n r a) : Nat.log 2 n ≤ r := by
  have h1 := OMA.c_pow h r le_rfl
  rw [h.2.1] at h1
  calc Nat.log 2 n ≤ Nat.log 2 (2 ^ r) := Nat.log_mono_right h1
    _ = r := Nat.log_pow (by norm_num) r

lemma OMA.c_mem {n : ℕ} (hn : 1 ≤ n) : ∃ a, IsAddChain n (chainLength n) a := by
  have hne : {r | ∃ a, IsAddChain n r a}.Nonempty := by
    refine ⟨n - 1, fun i => i + 1, rfl, ?_, fun i _ => ?_, fun i h1 h2 => ⟨i - 1, 0, ?_, ?_, ?_⟩⟩
    · show n - 1 + 1 = n
      omega
    · show i + 1 < i + 1 + 1
      omega
    · omega
    · omega
    · show i + 1 = (i - 1 + 1) + (0 + 1)
      omega
  exact Nat.sInf_mem hne

lemma OMA.c_two (e : ℕ) : IsAddChain (2 ^ e) e (fun i => 2 ^ i) := by
  refine ⟨by simp, rfl, fun i _ => Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self i),
    fun i h1 h2 => ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩⟩
  show 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

lemma OMA.c_B {n : ℕ} (hn : 1 ≤ n) : chainLength n = Nat.log 2 n ↔ ∃ e, n = 2 ^ e := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := OMA.c_mem hn
    have h1 := OMA.c_pow ha (chainLength n) le_rfl
    rw [ha.2.1, h] at h1
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    exact ⟨Nat.log 2 n, le_antisymm h1 h2⟩
  · rintro ⟨e, rfl⟩
    obtain ⟨a, ha⟩ := OMA.c_mem hn
    have h1 := OMA.c_log ha
    have h2 : chainLength (2 ^ e) ≤ e := Nat.sInf_le ⟨_, OMA.c_two e⟩
    rw [Nat.log_pow (by norm_num)] at h1 ⊢
    omega

theorem OMA.solution : type_of% @OMA.S_mo_434721.main := by
  refine ⟨fun n r a h => OMA.c_log h, fun n hn => OMA.c_B hn, ?_⟩
  intro e f hfe
  have hlt : 2 ^ f < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) hfe
  have hpos : 0 < 2 ^ f := by positivity
  have hN1 : 1 ≤ 2 ^ e + 2 ^ f := by omega
  have hsucc : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
  have hlog : Nat.log 2 (2 ^ e + 2 ^ f) = e := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
    refine ⟨by omega, ?_⟩
    rw [hsucc]
    omega
  rw [hlog]
  have hup : chainLength (2 ^ e + 2 ^ f) ≤ e + 1 := by
    apply Nat.sInf_le
    refine ⟨fun i => if i ≤ e then 2 ^ i else 2 ^ e + 2 ^ f, ?_, ?_, ?_, ?_⟩
    · show (if 0 ≤ e then 2 ^ 0 else 2 ^ e + 2 ^ f) = 1
      rw [if_pos (Nat.zero_le e)]
      rfl
    · show (if e + 1 ≤ e then 2 ^ (e + 1) else 2 ^ e + 2 ^ f) = 2 ^ e + 2 ^ f
      rw [if_neg (by omega)]
    · intro i hi
      show (if i ≤ e then 2 ^ i else 2 ^ e + 2 ^ f)
        < (if i + 1 ≤ e then 2 ^ (i + 1) else 2 ^ e + 2 ^ f)
      by_cases h : i + 1 ≤ e
      · rw [if_pos h, if_pos (by omega)]
        exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self i)
      · have hie : i = e := by omega
        subst hie
        rw [if_neg h, if_pos le_rfl]
        omega
    · intro i h1 h2
      by_cases h : i ≤ e
      · refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
        show (if i ≤ e then 2 ^ i else 2 ^ e + 2 ^ f)
          = (if i - 1 ≤ e then 2 ^ (i - 1) else 2 ^ e + 2 ^ f)
            + (if i - 1 ≤ e then 2 ^ (i - 1) else 2 ^ e + 2 ^ f)
        rw [if_pos h, if_pos (by omega)]
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
      · have hie : i = e + 1 := by omega
        subst hie
        refine ⟨e, f, hfe.le, by omega, ?_⟩
        show (if e + 1 ≤ e then 2 ^ (e + 1) else 2 ^ e + 2 ^ f)
          = (if e ≤ e then 2 ^ e else 2 ^ e + 2 ^ f)
            + (if f ≤ e then 2 ^ f else 2 ^ e + 2 ^ f)
        rw [if_neg h, if_pos le_rfl, if_pos hfe.le]
  obtain ⟨a, ha⟩ := OMA.c_mem hN1
  have hlow := OMA.c_log ha
  rw [hlog] at hlow
  have hne : chainLength (2 ^ e + 2 ^ f) ≠ e := by
    intro h
    obtain ⟨e', he'⟩ := (OMA.c_B hN1).mp (by rw [h, hlog])
    have h3 : 2 ^ e < 2 ^ e' := by omega
    have h4 : 2 ^ e' < 2 ^ (e + 1) := by
      rw [hsucc]
      omega
    have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    have h6 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h4
    omega
  omega
