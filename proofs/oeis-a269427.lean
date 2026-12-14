import OMAStatements.S_oeis_a269427
open Finset

-- Problem: A269427: a(1) = 1, a(n) counts m < n for which n == a(m) (mod m).
-- Upstream: formal-conjectures statements/oeis-a269427.lean:0 (declaration OMA.S_oeis_a269427.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea (R. Israel, in the entry): take the first B+1 primes p_i; by the Chinese remainder
-- theorem some k has k == a(p_i) (mod p_i) for all i; then n = k + 2 * prod p_i exceeds every
-- p_i and has n == a(p_i) (mod p_i), so all p_i are counted in a(n), and a(n) >= B+1.
-- A solution of the recursion exists by well-founded recursion (WellFounded.fix).

namespace X

def F (n : ℕ) (g : ∀ m : ℕ, m < n → ℕ) : ℕ :=
  if n ≤ 1 then 1 else
    ((Ico 1 n).filter (fun m => n % m = (if h : m < n then g m h else 0) % m)).card

noncomputable def f : ℕ → ℕ := WellFounded.fix (C := fun _ => ℕ) wellFounded_lt F

theorem fe (n : ℕ) : f n = F n (fun m _ => f m) := by
  unfold f
  exact WellFounded.fix_eq _ _ _

theorem f1 : f 1 = 1 := by
  rw [fe]
  unfold F
  rw [if_pos (le_refl 1)]

theorem fr (n : ℕ) (hn : 2 ≤ n) :
    f n = ((Ico 1 n).filter (fun m => n % m = f m % m)).card := by
  rw [fe]
  unfold F
  rw [if_neg (show ¬ n ≤ 1 by omega)]
  congr 1
  apply filter_congr
  intro m hm
  rw [mem_Ico] at hm
  rw [dif_pos hm.2]

end X

open OMA.S_oeis_a269427 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269427.main := by
  refine ⟨⟨X.f, ?_⟩, ?_⟩
  · unfold IsA269427
    exact ⟨X.f1, X.fr⟩
  · intro a ha B
    unfold IsA269427 at ha
    obtain ⟨_, hrec⟩ := ha
    set s := Nat.nth Nat.Prime
    have hp : ∀ i, Nat.Prime (s i) := Nat.prime_nth_prime
    have hi : Function.Injective s := Nat.nth_injective Nat.infinite_setOfPred_prime
    have hs0 : ∀ i ∈ range (B + 1), s i ≠ 0 := fun i _ => (hp i).ne_zero
    have pp : Set.Pairwise (↑(range (B + 1)) : Set ℕ) (Function.onFun Nat.Coprime s) := by
      intro i _ j _ hij
      exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hi h))
    obtain ⟨k, hk⟩ :=
      Nat.chineseRemainderOfFinset (fun i => a (s i)) s (range (B + 1)) hs0 pp
    obtain ⟨P, hP⟩ : ∃ P, P = ∏ i ∈ range (B + 1), s i := ⟨_, rfl⟩
    have hPpos : 0 < P := hP ▸ prod_pos fun i _ => (hp i).pos
    have hsP : ∀ i ∈ range (B + 1), s i ∣ P := fun i hi => hP ▸ dvd_prod_of_mem s hi
    have hsn : ∀ i ∈ range (B + 1), s i < k + 2 * P := by
      intro i hi
      have h3 := Nat.le_of_dvd hPpos (hsP i hi)
      omega
    have hmod : ∀ i ∈ range (B + 1), (k + 2 * P) % s i = a (s i) % s i := by
      intro i hi
      obtain ⟨c, hc⟩ := hsP i hi
      rw [hc, show 2 * (s i * c) = s i * (2 * c) by ring, Nat.add_mul_mod_self_left]
      exact hk i hi
    refine ⟨k + 2 * P, by omega, ?_⟩
    rw [hrec (k + 2 * P) (by omega)]
    have hsub : (range (B + 1)).image s ⊆
        (Ico 1 (k + 2 * P)).filter (fun m => (k + 2 * P) % m = a m % m) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      rw [mem_filter, mem_Ico]
      have h2 := (hp i).two_le
      exact ⟨⟨by omega, hsn i hi⟩, hmod i hi⟩
    have c : ((range (B + 1)).image s).card = B + 1 := by
      rw [card_image_of_injective _ hi, card_range]
    have hle := card_le_card hsub
    have hlt : B < ((range (B + 1)).image s).card := by omega
    exact lt_of_lt_of_le hlt hle
