import OMAStatements.S_oeis_a097602

namespace P
open OMA.S_oeis_a097602

def G (j k : ℕ) : ℕ := if k ≤ 3 then (3*j+1)^2 + k*(2*j+1) else (3*j+2)^2 + (k-3)*(2*j+2)

def D (j k : ℕ) : ℕ := if k < 3 then 2*j+1 else 2*j+2

lemma ns (t x : ℕ) (h1 : t^2 < x) (h2 : x < (t+1)^2) : ¬ IsSquare x :=
  fun ⟨r, e⟩ => Nat.not_exists_sq' h1 h2 ⟨r, by rw [e, sq]⟩

lemma G_sq (j k : ℕ) (hk : k < 9) : IsSquare (G j k) ↔ (k = 0 ∨ k = 3) := by
  interval_cases k <;> simp [G] <;> first | (use 3*j+1; ring; done) | (use 3*j+2; ring) |
    (refine ns (3*j+1) _ ?_ ?_ <;> nlinarith) | (refine ns (3*j+2) _ ?_ ?_ <;> nlinarith) |
    (refine ns (3*j+3) _ ?_ ?_ <;> nlinarith)

lemma inv (a : ℕ → ℕ) (h : IsA097602 a) (n : ℕ) (hn : 1 ≤ n) :
    a n = G ((n-1)/9) ((n-1)%9) ∧
    ((Finset.Icc 1 n).filter fun i => IsSquare (a i)).card = D ((n-1)/9) ((n-1)%9) := by
  induction n, hn using Nat.le_induction with
  | base => simp [G, D, h.1, Finset.filter_singleton]
  | succ n hn ih =>
    have hk : (n-1)%9 < 9 := Nat.mod_lt _ (by norm_num)
    have ha : a (n+1) = G ((n-1)/9 + ((n-1)%9 + 1)/9) (((n-1)%9 + 1)%9) := by
      rw [h.2 n hn, ih.1, ih.2]; interval_cases (n-1)%9 <;> simp [G, D] <;> ring
    rw [show (n + 1 - 1) / 9 = (n-1)/9 + ((n-1)%9 + 1)/9 by omega,
      show (n + 1 - 1) % 9 = ((n-1)%9 + 1)%9 by omega, Finset.card_filter,
      Finset.sum_Icc_succ_top (by omega), ← Finset.card_filter, ih.2, ha]
    refine ⟨rfl, ?_⟩
    have := G_sq ((n-1)/9 + ((n-1)%9 + 1)/9) (((n-1)%9 + 1)%9) (Nat.mod_lt _ (by norm_num))
    split_ifs <;> interval_cases (n-1)%9 <;> simp_all [D] <;> omega

end P

theorem OMA.solution : type_of% @OMA.S_oeis_a097602.main := by
  intro a h m
  constructor
  · rintro ⟨n, hn, hm⟩
    obtain ⟨h1, -⟩ := P.inv a h n hn
    have hk := (P.G_sq ((n-1)/9) _ (Nat.mod_lt _ (by norm_num))).1 ⟨m, by rw [← h1, hm, sq]⟩
    rw [hm] at h1
    generalize (n-1)/9 = j at h1
    rcases hk with hk | hk <;> simp [hk, P.G] at h1
    · omega
    · have := Nat.pow_left_injective two_ne_zero (h1.trans (by ring : _ = (3*j+2)^2)); omega
  · intro hm
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, (r = 1 ∨ r = 2) ∧ m = 3*q+r := ⟨m/3, m%3, by omega, by omega⟩
    rcases hr with rfl | rfl
    · exact ⟨9*q+1, by omega, by rw [(P.inv a h _ (by omega)).1, show (9*q+1-1)/9 = q by omega,
        show (9*q+1-1)%9 = 0 by omega]; simp [P.G]⟩
    · exact ⟨9*q+4, by omega, by rw [(P.inv a h _ (by omega)).1, show (9*q+4-1)/9 = q by omega,
        show (9*q+4-1)%9 = 3 by omega]; simp [P.G]; ring⟩
