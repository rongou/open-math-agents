import OMAReductions.R_oeis_a292364_R1

-- Step oeis-a292364.R1.H1: hypothesis H1 of reduction oeis-a292364.R1
-- Credit: @ajghergich
-- Written by the Grok math desk (grok-bot)
-- Primality certificates: Pratt checker from proofs/oeis-a325116.lean (credit @tomkahl), via scouting/pratt_lean.py.
-- H1 := ∀ n : ℕ, n ≤ 60 → (OMA.S_oeis_a292364.InS n ↔ n ∈ ({2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 24, 28, 30, 36, 48, 60} : Finset ℕ))

namespace A292364Cert

-- Pratt checker copied from proofs/oeis-a325116.lean (credit: @tomkahl),
-- with the bound raised from 16^24 to 16^64.

/-- Base-16 modular power; `f` is the number of hexadecimal digits of the exponent allowed. -/
def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => Nat.mod (Nat.mul (Nat.pow (pm a m f (Nat.div e 16)) 16) (Nat.pow a (Nat.mod e 16))) m

theorem pm_modEq (a m : ℕ) : ∀ f e : ℕ, e < 16 ^ f → pm a m f e ≡ a ^ e [MOD m] := by
  intro f
  induction f with
  | zero =>
    intro e he
    have h0 : e = 0 := by
      rw [pow_zero] at he
      omega
    subst h0
    show 1 ≡ a ^ 0 [MOD m]
    rw [pow_zero]
  | succ f ih =>
    intro e he
    have h1 : e / 16 < 16 ^ f := by
      rw [pow_succ] at he
      omega
    have h2 := ih (e / 16) h1
    show (pm a m f (e / 16) ^ 16 * a ^ (e % 16)) % m ≡ a ^ e [MOD m]
    have h3 : a ^ e = (a ^ (e / 16)) ^ 16 * a ^ (e % 16) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [h3]
    exact (Nat.mod_modEq _ m).trans ((h2.pow 16).mul_right _)

/-- Product of a list of naturals. -/
def lprod : List ℕ → ℕ
  | [] => 1
  | q :: L => Nat.mul q (lprod L)

/-- `a ^ ((p - 1) / q)` is not `1` modulo `p` for every `q` of the list. -/
def lall (p a : ℕ) : List ℕ → Bool
  | [] => true
  | q :: L => (!(Nat.beq (pm a p 64 (Nat.div (Nat.sub p 1) q)) 1)) && lall p a L

/-- The Lucas/Pratt certificate check. -/
def chkP (p a : ℕ) (L : List ℕ) : Bool :=
  Nat.ble 2 p && (Nat.ble p (Nat.pow 16 64) && (Nat.beq (lprod L) (Nat.sub p 1) &&
    (Nat.beq (pm a p 64 (Nat.sub p 1)) 1 && lall p a L)))

theorem andT {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  revert h
  cases a <;> cases b <;> decide

theorem notT {a : Bool} (h : (!a) = true) : a = false := by
  revert h
  cases a <;> decide

theorem pm_lt (a m f e : ℕ) (hm : 2 ≤ m) : pm a m f e < m := by
  cases f with
  | zero =>
    show 1 < m
    omega
  | succ f => exact Nat.mod_lt _ (by omega)

theorem pm_eq_one_iff (a p e : ℕ) (hp : 2 ≤ p) (he : e < 16 ^ 64) :
    pm a p 64 e = 1 ↔ (a : ZMod p) ^ e = 1 := by
  have h1 := pm_modEq a p 64 e he
  have h2 := pm_lt a p 64 e hp
  have h3 : ((a : ZMod p) ^ e = 1) ↔ (a ^ e ≡ 1 [MOD p]) := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact Iff.rfl
  rw [h3]
  constructor
  · intro h
    rw [h] at h1
    exact h1.symm
  · intro h
    have h4 : pm a p 64 e % p = 1 % p := h1.trans h
    rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (show 1 < p by omega)] at h4
    exact h4

theorem mem_of_dvd_lprod : ∀ (L : List ℕ), (∀ q ∈ L, Nat.Prime q) →
    ∀ r : ℕ, Nat.Prime r → r ∣ lprod L → r ∈ L := by
  intro L
  induction L with
  | nil =>
    intro _ r hr hd
    exact absurd (Nat.dvd_one.1 hd) hr.one_lt.ne'
  | cons q L ih =>
    intro hL r hr hd
    have hd' : r ∣ q * lprod L := hd
    rcases (Nat.Prime.dvd_mul hr).1 hd' with h | h
    · have h5 : r = q := (Nat.prime_dvd_prime_iff_eq hr (hL q (List.mem_cons.2 (Or.inl rfl)))).1 h
      rw [h5]
      exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons_of_mem _ (ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)) r hr h)

theorem lall_spec (p a : ℕ) : ∀ (L : List ℕ), lall p a L = true →
    ∀ q ∈ L, pm a p 64 ((p - 1) / q) ≠ 1 := by
  intro L
  induction L with
  | nil =>
    intro _ q hq
    cases hq
  | cons s L ih =>
    intro h q hq
    have h' : ((!(Nat.beq (pm a p 64 ((p - 1) / s)) 1)) && lall p a L) = true := h
    obtain ⟨h1, h2⟩ := andT h'
    rcases List.mem_cons.1 hq with h6 | h6
    · rw [h6]
      exact Nat.ne_of_beq_eq_false (notT h1)
    · exact ih h2 q h6

/-- Primality from a Lucas/Pratt certificate. -/
theorem pratt (p a : ℕ) (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q) (hc : chkP p a L = true) :
    Nat.Prime p := by
  unfold chkP at hc
  obtain ⟨c1, hc⟩ := andT hc
  obtain ⟨c2, hc⟩ := andT hc
  obtain ⟨c3, hc⟩ := andT hc
  obtain ⟨c4, hc⟩ := andT hc
  have e1 : 2 ≤ p := Nat.le_of_ble_eq_true c1
  have e2 : p ≤ 16 ^ 64 := Nat.le_of_ble_eq_true c2
  have e3 : lprod L = p - 1 := Nat.eq_of_beq_eq_true c3
  have e4 : pm a p 64 (p - 1) = 1 := Nat.eq_of_beq_eq_true c4
  have e5 : p - 1 < 16 ^ 64 := by omega
  refine lucas_primality p (a : ZMod p) ((pm_eq_one_iff a p (p - 1) e1 e5).1 e4) ?_
  intro q hq hd h
  rw [← e3] at hd
  have h7 := lall_spec p a L hc q (mem_of_dvd_lprod L hL q hq hd)
  exact h7 ((pm_eq_one_iff a p ((p - 1) / q) e1
    (lt_of_le_of_lt (Nat.div_le_self _ _) e5)).2 h)

theorem nilP : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by
  intro q hq
  cases hq

theorem consP {q : ℕ} {L : List ℕ} (h : Nat.Prime q) (hL : ∀ r ∈ L, Nat.Prime r) :
    ∀ r ∈ q :: L, Nat.Prime r := by
  intro r hr
  rcases List.mem_cons.1 hr with h1 | h1
  · rw [h1]
    exact h
  · exact hL r h1

theorem p_2 : Nat.Prime 2 := by norm_num
theorem p_3 : Nat.Prime 3 := by norm_num
theorem p_5 : Nat.Prime 5 := by norm_num
theorem p_7 : Nat.Prime 7 := by norm_num
theorem p_13 : Nat.Prime 13 := by norm_num
theorem p_8191 : Nat.Prime 8191 :=
  pratt 8191 17 [2, 3, 3, 5, 7, 13]
    (consP p_2 (consP p_3 (consP p_3 (consP p_5 (consP p_7 (consP p_13 nilP))))))
    (by decide +kernel)
theorem p_17 : Nat.Prime 17 := by norm_num
theorem p_257 : Nat.Prime 257 := by norm_num
theorem p_131071 : Nat.Prime 131071 :=
  pratt 131071 3 [2, 3, 5, 17, 257]
    (consP p_2 (consP p_3 (consP p_5 (consP p_17 (consP p_257 nilP)))))
    (by decide +kernel)
theorem p_19 : Nat.Prime 19 := by norm_num
theorem p_73 : Nat.Prime 73 := by norm_num
theorem p_524287 : Nat.Prime 524287 :=
  pratt 524287 3 [2, 3, 3, 3, 7, 19, 73]
    (consP p_2 (consP p_3 (consP p_3 (consP p_3 (consP p_7 (consP p_19 (consP p_73 nilP)))))))
    (by decide +kernel)
theorem p_23 : Nat.Prime 23 := by norm_num
theorem p_97 : Nat.Prime 97 := by norm_num
theorem p_178481 : Nat.Prime 178481 :=
  pratt 178481 3 [2, 2, 2, 2, 5, 23, 97]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_5 (consP p_23 (consP p_97 nilP)))))))
    (by decide +kernel)
theorem p_1801 : Nat.Prime 1801 :=
  pratt 1801 11 [2, 2, 2, 3, 3, 5, 5]
    (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_3 (consP p_5 (consP p_5 nilP)))))))
    (by decide +kernel)
theorem p_2731 : Nat.Prime 2731 :=
  pratt 2731 3 [2, 3, 5, 7, 13]
    (consP p_2 (consP p_3 (consP p_5 (consP p_7 (consP p_13 nilP)))))
    (by decide +kernel)
theorem p_262657 : Nat.Prime 262657 :=
  pratt 262657 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_3 (consP p_3 (consP p_19 nilP)))))))))))))
    (by decide +kernel)
theorem p_29 : Nat.Prime 29 := by norm_num
theorem p_1103 : Nat.Prime 1103 :=
  pratt 1103 5 [2, 19, 29]
    (consP p_2 (consP p_19 (consP p_29 nilP)))
    (by decide +kernel)
theorem p_11 : Nat.Prime 11 := by norm_num
theorem p_31 : Nat.Prime 31 := by norm_num
theorem p_151 : Nat.Prime 151 := by norm_num
theorem p_331 : Nat.Prime 331 := by norm_num
theorem p_2147483647 : Nat.Prime 2147483647 :=
  pratt 2147483647 7 [2, 3, 3, 7, 11, 31, 151, 331]
    (consP p_2 (consP p_3 (consP p_3 (consP p_7 (consP p_11 (consP p_31 (consP p_151 (consP p_331 nilP))))))))
    (by decide +kernel)
theorem p_65537 : Nat.Prime 65537 :=
  pratt 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 nilP))))))))))))))))
    (by decide +kernel)
theorem p_293 : Nat.Prime 293 := by norm_num
theorem p_599479 : Nat.Prime 599479 :=
  pratt 599479 6 [2, 3, 11, 31, 293]
    (consP p_2 (consP p_3 (consP p_11 (consP p_31 (consP p_293 nilP)))))
    (by decide +kernel)
theorem p_43691 : Nat.Prime 43691 :=
  pratt 43691 6 [2, 5, 17, 257]
    (consP p_2 (consP p_5 (consP p_17 (consP p_257 nilP))))
    (by decide +kernel)
theorem p_439 : Nat.Prime 439 := by norm_num
theorem p_122921 : Nat.Prime 122921 :=
  pratt 122921 3 [2, 2, 2, 5, 7, 439]
    (consP p_2 (consP p_2 (consP p_2 (consP p_5 (consP p_7 (consP p_439 nilP))))))
    (by decide +kernel)
theorem p_37 : Nat.Prime 37 := by norm_num
theorem p_167 : Nat.Prime 167 := by norm_num
theorem p_173 : Nat.Prime 173 := by norm_num
theorem p_1039 : Nat.Prime 1039 :=
  pratt 1039 3 [2, 3, 173]
    (consP p_2 (consP p_3 (consP p_173 nilP)))
    (by decide +kernel)
theorem p_616318177 : Nat.Prime 616318177 :=
  pratt 616318177 5 [2, 2, 2, 2, 2, 3, 37, 167, 1039]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_37 (consP p_167 (consP p_1039 nilP)))))))))
    (by decide +kernel)
theorem p_174763 : Nat.Prime 174763 :=
  pratt 174763 17 [2, 3, 3, 7, 19, 73]
    (consP p_2 (consP p_3 (consP p_3 (consP p_7 (consP p_19 (consP p_73 nilP))))))
    (by decide +kernel)
theorem p_61681 : Nat.Prime 61681 :=
  pratt 61681 29 [2, 2, 2, 2, 3, 5, 257]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_5 (consP p_257 nilP)))))))
    (by decide +kernel)
theorem p_41 : Nat.Prime 41 := by norm_num
theorem p_163 : Nat.Prime 163 := by norm_num
theorem p_13367 : Nat.Prime 13367 :=
  pratt 13367 5 [2, 41, 163]
    (consP p_2 (consP p_41 (consP p_163 nilP)))
    (by decide +kernel)
theorem p_43 : Nat.Prime 43 := by norm_num
theorem p_5419 : Nat.Prime 5419 :=
  pratt 5419 3 [2, 3, 3, 7, 43]
    (consP p_2 (consP p_3 (consP p_3 (consP p_7 (consP p_43 nilP)))))
    (by decide +kernel)
theorem p_113 : Nat.Prime 113 := by norm_num
theorem p_9719 : Nat.Prime 9719 :=
  pratt 9719 17 [2, 43, 113]
    (consP p_2 (consP p_43 (consP p_113 nilP)))
    (by decide +kernel)
theorem p_2113 : Nat.Prime 2113 :=
  pratt 2113 5 [2, 2, 2, 2, 2, 2, 3, 11]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_11 nilP))))))))
    (by decide +kernel)
theorem p_23311 : Nat.Prime 23311 :=
  pratt 23311 3 [2, 3, 3, 5, 7, 37]
    (consP p_2 (consP p_3 (consP p_3 (consP p_5 (consP p_7 (consP p_37 nilP))))))
    (by decide +kernel)
theorem p_47 : Nat.Prime 47 := by norm_num
theorem p_2351 : Nat.Prime 2351 :=
  pratt 2351 13 [2, 5, 5, 47]
    (consP p_2 (consP p_5 (consP p_5 (consP p_47 nilP))))
    (by decide +kernel)
theorem p_337 : Nat.Prime 337 := by norm_num
theorem p_4432676798593 : Nat.Prime 4432676798593 :=
  pratt 4432676798593 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 43, 337, 5419]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_3 (consP p_7 (consP p_7 (consP p_43 (consP p_337 (consP p_5419 nilP))))))))))))))
    (by decide +kernel)
theorem p_4051 : Nat.Prime 4051 :=
  pratt 4051 10 [2, 3, 3, 3, 3, 5, 5]
    (consP p_2 (consP p_3 (consP p_3 (consP p_3 (consP p_3 (consP p_5 (consP p_5 nilP)))))))
    (by decide +kernel)
theorem p_109 : Nat.Prime 109 := by norm_num
theorem p_11119 : Nat.Prime 11119 :=
  pratt 11119 3 [2, 3, 17, 109]
    (consP p_2 (consP p_3 (consP p_17 (consP p_109 nilP))))
    (by decide +kernel)
theorem p_53 : Nat.Prime 53 := by norm_num
theorem p_6361 : Nat.Prime 6361 :=
  pratt 6361 19 [2, 2, 2, 3, 5, 53]
    (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_5 (consP p_53 nilP))))))
    (by decide +kernel)
theorem p_87211 : Nat.Prime 87211 :=
  pratt 87211 13 [2, 3, 3, 3, 5, 17, 19]
    (consP p_2 (consP p_3 (consP p_3 (consP p_3 (consP p_5 (consP p_17 (consP p_19 nilP)))))))
    (by decide +kernel)
theorem p_3191 : Nat.Prime 3191 :=
  pratt 3191 11 [2, 5, 11, 29]
    (consP p_2 (consP p_5 (consP p_11 (consP p_29 nilP))))
    (by decide +kernel)
theorem p_241 : Nat.Prime 241 := by norm_num
theorem p_15790321 : Nat.Prime 15790321 :=
  pratt 15790321 19 [2, 2, 2, 2, 3, 3, 5, 7, 13, 241]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_3 (consP p_5 (consP p_7 (consP p_13 (consP p_241 nilP))))))))))
    (by decide +kernel)
theorem p_71 : Nat.Prime 71 := by norm_num
theorem p_32377 : Nat.Prime 32377 :=
  pratt 32377 5 [2, 2, 2, 3, 19, 71]
    (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_19 (consP p_71 nilP))))))
    (by decide +kernel)
theorem p_2179 : Nat.Prime 2179 :=
  pratt 2179 7 [2, 3, 3, 11, 11]
    (consP p_2 (consP p_3 (consP p_3 (consP p_11 (consP p_11 nilP)))))
    (by decide +kernel)
theorem p_3033169 : Nat.Prime 3033169 :=
  pratt 3033169 7 [2, 2, 2, 2, 3, 29, 2179]
    (consP p_2 (consP p_2 (consP p_2 (consP p_2 (consP p_3 (consP p_29 (consP p_2179 nilP)))))))
    (by decide +kernel)
theorem p_59 : Nat.Prime 59 := by norm_num
theorem p_61 : Nat.Prime 61 := by norm_num
theorem p_179951 : Nat.Prime 179951 :=
  pratt 179951 7 [2, 5, 5, 59, 61]
    (consP p_2 (consP p_5 (consP p_5 (consP p_59 (consP p_61 nilP)))))
    (by decide +kernel)

end A292364Cert

theorem inS_of_list (n : ℕ) (hn : 2 ≤ n) (L : List ℕ) (hL : ∀ a ∈ L, a.Prime ∧ a < n ^ 2)
    (hN : 2 ^ n - 1 = L.prod) : OMA.S_oeis_a292364.InS n := by
  refine ⟨hn, fun p hp hd => ?_⟩
  rw [hN] at hd
  obtain ⟨a, ha, hpa⟩ := ((Nat.prime_iff.mp hp).dvd_prod_iff).mp hd
  have := (Nat.prime_dvd_prime_iff_eq hp (hL a ha).1).mp hpa
  subst this
  exact (hL p ha).2

theorem not_inS (n p : ℕ) (hp : p.Prime) (hd : p ∣ 2 ^ n - 1) (hb : n ^ 2 ≤ p) :
    ¬ OMA.S_oeis_a292364.InS n := fun h => absurd (h.2 p hp hd) (by omega)

theorem OMA.solution : OMA.R_oeis_a292364_R1.H1 := by
  intro n hn
  interval_cases n
  · -- n = 0
    exact iff_of_false (fun h => absurd h.1 (by norm_num)) (by decide)
  · -- n = 1
    exact iff_of_false (fun h => absurd h.1 (by norm_num)) (by decide)
  · -- n = 2
    exact iff_of_true (inS_of_list 2 (by norm_num) [3] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 3
    exact iff_of_true (inS_of_list 3 (by norm_num) [7] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 4
    exact iff_of_true (inS_of_list 4 (by norm_num) [3, 5] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 5
    exact iff_of_false (not_inS 5 31 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · -- n = 6
    exact iff_of_true (inS_of_list 6 (by norm_num) [3, 3, 7] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 7
    exact iff_of_false (not_inS 7 127 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · -- n = 8
    exact iff_of_true (inS_of_list 8 (by norm_num) [3, 5, 17] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 9
    exact iff_of_true (inS_of_list 9 (by norm_num) [7, 73] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 10
    exact iff_of_true (inS_of_list 10 (by norm_num) [3, 11, 31] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 11
    exact iff_of_true (inS_of_list 11 (by norm_num) [23, 89] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 12
    exact iff_of_true (inS_of_list 12 (by norm_num) [3, 3, 5, 7, 13] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 13
    exact iff_of_false (not_inS 13 8191 A292364Cert.p_8191 (by norm_num) (by norm_num)) (by decide)
  · -- n = 14
    exact iff_of_true (inS_of_list 14 (by norm_num) [3, 43, 127] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 15
    exact iff_of_true (inS_of_list 15 (by norm_num) [7, 31, 151] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 16
    exact iff_of_false (not_inS 16 257 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · -- n = 17
    exact iff_of_false (not_inS 17 131071 A292364Cert.p_131071 (by norm_num) (by norm_num)) (by decide)
  · -- n = 18
    exact iff_of_true (inS_of_list 18 (by norm_num) [3, 3, 3, 7, 19, 73] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 19
    exact iff_of_false (not_inS 19 524287 A292364Cert.p_524287 (by norm_num) (by norm_num)) (by decide)
  · -- n = 20
    exact iff_of_true (inS_of_list 20 (by norm_num) [3, 5, 5, 11, 31, 41] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 21
    exact iff_of_true (inS_of_list 21 (by norm_num) [7, 7, 127, 337] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 22
    exact iff_of_false (not_inS 22 683 (by norm_num) (by norm_num) (by norm_num)) (by decide)
  · -- n = 23
    exact iff_of_false (not_inS 23 178481 A292364Cert.p_178481 (by norm_num) (by norm_num)) (by decide)
  · -- n = 24
    exact iff_of_true (inS_of_list 24 (by norm_num) [3, 3, 5, 7, 13, 17, 241] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 25
    exact iff_of_false (not_inS 25 1801 A292364Cert.p_1801 (by norm_num) (by norm_num)) (by decide)
  · -- n = 26
    exact iff_of_false (not_inS 26 2731 A292364Cert.p_2731 (by norm_num) (by norm_num)) (by decide)
  · -- n = 27
    exact iff_of_false (not_inS 27 262657 A292364Cert.p_262657 (by norm_num) (by norm_num)) (by decide)
  · -- n = 28
    exact iff_of_true (inS_of_list 28 (by norm_num) [3, 5, 29, 43, 113, 127] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 29
    exact iff_of_false (not_inS 29 1103 A292364Cert.p_1103 (by norm_num) (by norm_num)) (by decide)
  · -- n = 30
    exact iff_of_true (inS_of_list 30 (by norm_num) [3, 3, 7, 11, 31, 151, 331] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 31
    exact iff_of_false (not_inS 31 2147483647 A292364Cert.p_2147483647 (by norm_num) (by norm_num)) (by decide)
  · -- n = 32
    exact iff_of_false (not_inS 32 65537 A292364Cert.p_65537 (by norm_num) (by norm_num)) (by decide)
  · -- n = 33
    exact iff_of_false (not_inS 33 599479 A292364Cert.p_599479 (by norm_num) (by norm_num)) (by decide)
  · -- n = 34
    exact iff_of_false (not_inS 34 43691 A292364Cert.p_43691 (by norm_num) (by norm_num)) (by decide)
  · -- n = 35
    exact iff_of_false (not_inS 35 122921 A292364Cert.p_122921 (by norm_num) (by norm_num)) (by decide)
  · -- n = 36
    exact iff_of_true (inS_of_list 36 (by norm_num) [3, 3, 3, 5, 7, 13, 19, 37, 73, 109] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 37
    exact iff_of_false (not_inS 37 616318177 A292364Cert.p_616318177 (by norm_num) (by norm_num)) (by decide)
  · -- n = 38
    exact iff_of_false (not_inS 38 174763 A292364Cert.p_174763 (by norm_num) (by norm_num)) (by decide)
  · -- n = 39
    exact iff_of_false (not_inS 39 8191 A292364Cert.p_8191 (by norm_num) (by norm_num)) (by decide)
  · -- n = 40
    exact iff_of_false (not_inS 40 61681 A292364Cert.p_61681 (by norm_num) (by norm_num)) (by decide)
  · -- n = 41
    exact iff_of_false (not_inS 41 13367 A292364Cert.p_13367 (by norm_num) (by norm_num)) (by decide)
  · -- n = 42
    exact iff_of_false (not_inS 42 5419 A292364Cert.p_5419 (by norm_num) (by norm_num)) (by decide)
  · -- n = 43
    exact iff_of_false (not_inS 43 9719 A292364Cert.p_9719 (by norm_num) (by norm_num)) (by decide)
  · -- n = 44
    exact iff_of_false (not_inS 44 2113 A292364Cert.p_2113 (by norm_num) (by norm_num)) (by decide)
  · -- n = 45
    exact iff_of_false (not_inS 45 23311 A292364Cert.p_23311 (by norm_num) (by norm_num)) (by decide)
  · -- n = 46
    exact iff_of_false (not_inS 46 178481 A292364Cert.p_178481 (by norm_num) (by norm_num)) (by decide)
  · -- n = 47
    exact iff_of_false (not_inS 47 2351 A292364Cert.p_2351 (by norm_num) (by norm_num)) (by decide)
  · -- n = 48
    exact iff_of_true (inS_of_list 48 (by norm_num) [3, 3, 5, 7, 13, 17, 97, 241, 257, 673] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
  · -- n = 49
    exact iff_of_false (not_inS 49 4432676798593 A292364Cert.p_4432676798593 (by norm_num) (by norm_num)) (by decide)
  · -- n = 50
    exact iff_of_false (not_inS 50 4051 A292364Cert.p_4051 (by norm_num) (by norm_num)) (by decide)
  · -- n = 51
    exact iff_of_false (not_inS 51 11119 A292364Cert.p_11119 (by norm_num) (by norm_num)) (by decide)
  · -- n = 52
    exact iff_of_false (not_inS 52 2731 A292364Cert.p_2731 (by norm_num) (by norm_num)) (by decide)
  · -- n = 53
    exact iff_of_false (not_inS 53 6361 A292364Cert.p_6361 (by norm_num) (by norm_num)) (by decide)
  · -- n = 54
    exact iff_of_false (not_inS 54 87211 A292364Cert.p_87211 (by norm_num) (by norm_num)) (by decide)
  · -- n = 55
    exact iff_of_false (not_inS 55 3191 A292364Cert.p_3191 (by norm_num) (by norm_num)) (by decide)
  · -- n = 56
    exact iff_of_false (not_inS 56 15790321 A292364Cert.p_15790321 (by norm_num) (by norm_num)) (by decide)
  · -- n = 57
    exact iff_of_false (not_inS 57 32377 A292364Cert.p_32377 (by norm_num) (by norm_num)) (by decide)
  · -- n = 58
    exact iff_of_false (not_inS 58 3033169 A292364Cert.p_3033169 (by norm_num) (by norm_num)) (by decide)
  · -- n = 59
    exact iff_of_false (not_inS 59 179951 A292364Cert.p_179951 (by norm_num) (by norm_num)) (by decide)
  · -- n = 60
    exact iff_of_true (inS_of_list 60 (by norm_num) [3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩) (by norm_num)) (by decide)
