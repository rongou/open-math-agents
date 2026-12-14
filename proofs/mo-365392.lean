import OMAStatements.S_mo_365392

namespace OMA.Aux365392

open OMA.S_mo_365392

theorem chain_facts {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) :
    p.Prime ∧ s = p + 2 * ks.sum ∧ ∀ k ∈ ks, 0 < k := by
  induction h with
  | single p hp ho => exact ⟨hp, by simp, by simp⟩
  | step hp ho hk he hgap tail ih =>
    obtain ⟨_, h2, h3⟩ := ih
    refine ⟨hp, ?_, ?_⟩
    · rw [h2, he, List.sum_cons]; ring
    · intro k hk'
      rcases List.mem_cons.mp hk' with rfl | h
      · exact hk
      · exact h3 k h

theorem inv2 {p s a b : ℕ} (h : GapChain p s [a, b]) :
    ∃ q, q = p + 2 * a ∧ q.Prime ∧ s = q + 2 * b := by
  cases h with
  | step hp ho hk he hgap tail =>
    exact ⟨_, he, (chain_facts tail).1, by simpa using (chain_facts tail).2.1⟩

theorem nth2 : Nat.nth Nat.Prime 2 = 5 := by
  have h := Nat.nth_count Nat.prime_five
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  rwa [hc] at h

theorem ge3 : ∀ j, 2 ≤ j → j + 3 ≤ Nat.nth Nat.Prime j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rw [nth2]
  | succ j hj ih =>
    have : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
    omega

theorem wge (k : ℕ) (hk : 0 < k) : k + 1 ≤ gapWeight k := by
  have := Nat.add_two_le_nth_prime (k - 1)
  unfold gapWeight
  omega

theorem w1 : gapWeight 1 = 2 := Nat.nth_prime_zero_eq_two

theorem wprime (k : ℕ) : (gapWeight k).Prime := Nat.prime_nth_prime _

theorem weq (b : ℕ) (hb : 0 < b) (h : gapWeight b = b + 1) : b ≤ 2 := by
  by_contra hcon
  have := ge3 (b - 1) (by omega)
  unfold gapWeight at h
  omega

theorem weven (k : ℕ) (hk : 0 < k) (h : gapWeight k = 2 * k) : k = 1 := by
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (wprime k)).mp ⟨k, h⟩
  omega

theorem L3 : ∀ l : List ℕ, (∀ k ∈ l, 0 < k) → l.sum + 1 ≤ (l.map gapWeight).prod := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons k l ih =>
    intro h
    have h1 := wge k (h k (by simp))
    have h2 := ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    rw [List.map_cons, List.prod_cons, List.sum_cons]
    have e : (k + 1) * (l.sum + 1) = k * l.sum + k + l.sum + 1 := by ring
    calc k + l.sum + 1 ≤ (k + 1) * (l.sum + 1) := by omega
      _ ≤ gapWeight k * (l.map gapWeight).prod := Nat.mul_le_mul h1 h2

theorem ineq3 (a b c R W : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hW : (a + 1) * ((b + 1) * ((c + 1) * (R + 1))) ≤ W) : 2 * (a + b + c + R) < W := by
  have h1 : a * 1 ≤ a * b := Nat.mul_le_mul le_rfl hb
  have h2 : b * 1 ≤ b * c := Nat.mul_le_mul le_rfl hc
  have h3 : c * 1 ≤ c * a := Nat.mul_le_mul le_rfl ha
  have hT : 2 * (a + b + c) + 1 ≤ (a + 1) * (b + 1) * (c + 1) := by nlinarith
  have hTR : 2 * R ≤ (a + 1) * (b + 1) * (c + 1) * R := by
    have : 2 ≤ (a + 1) * (b + 1) * (c + 1) := by omega
    exact Nat.mul_le_mul this le_rfl
  have e : (a + 1) * ((b + 1) * ((c + 1) * (R + 1))) =
      (a + 1) * (b + 1) * (c + 1) + (a + 1) * (b + 1) * (c + 1) * R := by ring
  omega

end OMA.Aux365392

open OMA.Aux365392 OMA.S_mo_365392 in
theorem OMA.solution : type_of% @OMA.S_mo_365392.main := by
  constructor
  · intro h N
    obtain ⟨n, hn, h4, hnp, r, ks, hleast, hchain, hprod⟩ := h (N + 3)
    obtain ⟨hr0, hpr1, hpr2⟩ := hleast.1
    have hrn : r < n := by
      by_contra hcon
      have : n - r = 0 := by omega
      rw [this] at hpr1
      exact Nat.not_prime_zero hpr1
    obtain ⟨_, hsum, hkpos⟩ := chain_facts hchain
    have hS : ks.sum = r := by omega
    rcases ks with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp at hprod; omega
    · simp at hprod hS
      have ha : a = 1 := weven a (hkpos a (by simp)) (by rw [hprod, hS])
      refine ⟨n - 1, by omega, ?_, ?_⟩
      · have : n - r = n - 1 := by omega
        rwa [this] at hpr1
      · have : n + r = n - 1 + 2 := by omega
        rwa [this] at hpr2
    · have ha := hkpos a (by simp)
      have hb := hkpos b (by simp)
      simp at hprod hS
      obtain ⟨q, he, hq, hsum2⟩ := inv2 hchain
      · 
        have hle : (a + 1) * (b + 1) ≤ 2 * (a + b) := by
          rw [hS, ← hprod]
          exact Nat.mul_le_mul (wge a ha) (wge b hb)
        have hab : a = 1 ∨ b = 1 := by
          by_contra hcon
          push_neg at hcon
          have h1 : 2 * b ≤ a * b := Nat.mul_le_mul (by omega) le_rfl
          have h2 : a * 2 ≤ a * b := Nat.mul_le_mul le_rfl (by omega)
          nlinarith
        rcases hab with rfl | rfl
        · rw [w1] at hprod
          have hb2 := weq b hb (by omega)
          refine ⟨n - r, by omega, hpr1, ?_⟩
          rw [he] at hq
          exact hq
        · refine ⟨q, by omega, hq, ?_⟩
          have : n + r = q + 2 := by omega
          rwa [this] at hpr2
    · exfalso
      have ha := hkpos a (by simp)
      have hb := hkpos b (by simp)
      have hc := hkpos c (by simp)
      have hrest := L3 rest (fun k hk => hkpos k (by simp [hk]))
      simp only [List.map_cons, List.prod_cons, List.sum_cons] at hprod hS
      have hW : (a + 1) * ((b + 1) * ((c + 1) * (rest.sum + 1))) ≤ 2 * r := by
        rw [← hprod]
        exact Nat.mul_le_mul (wge a ha) (Nat.mul_le_mul (wge b hb)
          (Nat.mul_le_mul (wge c hc) hrest))
      have := ineq3 a b c rest.sum (2 * r) ha hb hc hW
      omega
  · intro h N
    obtain ⟨p, hpN, hp, hp2⟩ := h (N + 3)
    have hp3 : 3 ≤ p := by omega
    refine ⟨p + 1, by omega, by omega, ?_, 1, [1], ?_, ?_, ?_⟩
    · intro hprime
      rcases hprime.eq_two_or_odd' with h2 | hodd
      · omega
      · rcases hp.eq_two_or_odd' with h2 | hodd'
        · omega
        · rcases hodd with ⟨x, hx⟩
          rcases hodd' with ⟨y, hy⟩
          omega
    · constructor
      · exact ⟨Nat.one_pos, by simpa using hp, hp2⟩
      · intro s hs
        exact hs.1
    · have hc : GapChain p (p + 2) [1] :=
        GapChain.step hp hp3 Nat.one_pos rfl
          (fun j h1 h2 => by
            have : j = p + 1 := by omega
            subst this
            intro hprime
            rcases hprime.eq_two_or_odd' with h2 | hodd
            · omega
            · rcases hp.eq_two_or_odd' with h2 | hodd'
              · omega
              · rcases hodd with ⟨x, hx⟩
                rcases hodd' with ⟨y, hy⟩
                omega)
          (GapChain.single (p + 2) hp2 (by omega))
      simpa using hc
    · simp [w1]
