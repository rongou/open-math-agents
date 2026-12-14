import OMAReductions.R_oeis_a000961_R2_H2_R1

/-!
Reinsert the candidate prime and pass to a symmetric equation over the naturals.
The quotient has the parity of the number of primes. Moreover any one deletion
term together with the totient product costs at most the full product. Taking
the exceptional prime to be the least gives a bound using the second least.
The two remaining exclusions separate quotient two from higher quotients.
-/

namespace OMA.R_oeis_a000961_R2_H2_R1_H1_R1
open Finset

private theorem quotient_parity (S : Finset ℕ) (hne : S.Nonempty)
    (ho : ∀ q ∈ S, Odd q) (k : ℕ)
    (he : (∏ q ∈ S, (q - 1)) + (∑ q ∈ S, ∏ r ∈ S.erase q, r) = k * ∏ q ∈ S, q) :
    S.card ≡ k [MOD 2] := by
  have hodd (q : ℕ) (hq : q ∈ S) : q ≡ 1 [MOD 2] := Nat.odd_iff.mp (ho q hq)
  have hn : (∏ q ∈ S, q) ≡ 1 [MOD 2] := Nat.ModEq.prod_one hodd
  have ha : (∏ q ∈ S, (q - 1)) ≡ 0 [MOD 2] := by
    obtain ⟨q, hq⟩ := hne
    apply Nat.modEq_zero_iff_dvd.mpr
    have hq2 : 2 ∣ q - 1 := by
      obtain ⟨j, hj⟩ := ho q hq
      omega
    exact hq2.trans (dvd_prod_of_mem (fun r : ℕ => r - 1) hq)
  have hs : (∑ q ∈ S, ∏ r ∈ S.erase q, r) ≡ (∑ _q ∈ S, 1) [MOD 2] := by
    apply Nat.ModEq.sum
    intro q _
    exact Nat.ModEq.prod_one fun r hr => hodd r (mem_of_mem_erase hr)
  have hh := ha.add hs
  rw [he] at hh
  simpa using hh.symm.trans (hn.mul_left k)

private theorem quotient_bound (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime) (k : ℕ)
    (he : (∏ q ∈ S, (q - 1)) + (∑ q ∈ S, ∏ r ∈ S.erase q, r) = k * ∏ q ∈ S, q)
    (u : ℕ) (hu : u ∈ S) (d : ℕ) (hd : ∀ q ∈ S.erase u, d ≤ q) :
    d * k < d + S.card := by
  let N := ∏ q ∈ S, q
  let D := fun q => ∏ r ∈ S.erase q, r
  have hN : 0 < N := prod_pos fun q hq => (hp q hq).pos
  have hD (q : ℕ) (hq : q ∈ S) : q * D q = N :=
    mul_prod_erase S (fun r => r) hq
  have ha : (∏ q ∈ S, (q - 1)) + D u ≤ N := by
    rw [← mul_prod_erase S (fun q => q - 1) hu]
    have hrest : (∏ q ∈ S.erase u, (q - 1)) ≤ D u :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.sub_le q 1)
    calc
      _ ≤ (u - 1) * D u + D u := Nat.add_le_add_right (Nat.mul_le_mul_left _ hrest) _
      _ = (u - 1 + 1) * D u := by rw [add_mul, one_mul]
      _ = N := by rw [Nat.sub_add_cancel (hp u hu).one_le, hD u hu]
  have hs : d * (∑ q ∈ S.erase u, D q) ≤ (S.erase u).card * N := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _q ∈ S.erase u, N := by
        apply sum_le_sum
        intro q hq
        exact (Nat.mul_le_mul_right (D q) (hd q hq)).trans_eq (hD q (mem_of_mem_erase hq))
      _ = _ := by simp
  change (∏ q ∈ S, (q - 1)) + (∑ q ∈ S, D q) = k * N at he
  rw [← add_sum_erase S D hu, ← add_assoc] at he
  have hb : d * k ≤ d + (S.erase u).card := by
    refine Nat.le_of_mul_le_mul_right ?_ hN
    rw [mul_assoc, ← he, mul_add, add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left d ha) hs
  exact lt_of_le_of_lt hb (Nat.add_lt_add_left (card_erase_lt_of_mem hu) d)

def H1 : Prop := ∀ S : Finset ℕ, 2 ≤ S.card → (∀ q ∈ S, q.Prime ∧ Odd q) →
  (∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ s - 1) → S.card ≡ 2 [MOD 2] →
  (∀ u ∈ S, ∀ d : ℕ, (∀ q ∈ S.erase u, d ≤ q) → d * 2 < d + S.card) →
  (∏ q ∈ S, (q - 1)) + (∑ q ∈ S, ∏ r ∈ S.erase q, r) ≠ 2 * ∏ q ∈ S, q

def H2 : Prop := ∀ S : Finset ℕ, 2 ≤ S.card → (∀ q ∈ S, q.Prime ∧ Odd q) →
  (∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ s - 1) → ∀ k : ℕ, 3 ≤ k → S.card ≡ k [MOD 2] →
  (∀ u ∈ S, ∀ d : ℕ, (∀ q ∈ S.erase u, d ≤ q) → d * k < d + S.card) →
  (∏ q ∈ S, (q - 1)) + (∑ q ∈ S, ∏ r ∈ S.erase q, r) ≠ k * ∏ q ∈ S, q

theorem main : H1 → H2 → OMA.R_oeis_a000961_R2_H2_R1.H1 := by
  intro h1 h2 T hT hall
  let n := ∏ r ∈ T, (r : ℤ)
  let a := ∏ r ∈ T, ((r : ℤ) - 1)
  let s := ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
  let b := a + s
  let K := b / n + 1
  let gap := K * n - b
  let p := ((n - a) / gap).toNat
  dsimp only
  intro hm hg hlt _hjac hp
  change 9 * n ≤ 5 * s + 4 * a at hm
  change gap ∣ n - a at hg
  change ∀ r ∈ T, r < p at hlt
  change p.Prime at hp
  have h3 := OMA.R_oeis_a000961_R2_H2_R1.three_le T hall
  have ha : 0 < a := prod_pos fun r hr => by have := h3 r hr; omega
  have han : a < n := OMA.R_oeis_a000961_R2_H2_R1.a_lt_n T hT h3
  have hn := ha.trans han
  have hk : 2 ≤ K := by
    have hdiv : 1 ≤ b / n := by
      rw [Int.le_ediv_iff_mul_le hn]
      dsimp only [b]
      linarith
    exact show 2 ≤ b / n + 1 by omega
  have hgap : 0 < gap := by
    change 0 < (b / n + 1) * n - b
    linarith [Int.mul_ediv_add_emod b n, Int.emod_lt_of_pos b hn]
  have hpg : (p : ℤ) * gap = n - a := by
    dsimp only [p]
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr han.le) hgap.le),
      Int.ediv_mul_cancel hg]
  have hpt : p ∉ T := fun h => (lt_irrefl p) (hlt p h)
  let S := insert p T
  have hcard : 2 ≤ S.card := by
    rw [show S = insert p T from rfl, card_insert_of_notMem hpt]
    have := card_pos.mpr hT
    omega
  have hs : ∀ q ∈ S, q.Prime ∧ Odd q := by
    intro q hq
    rcases mem_insert.mp hq with heq | ht
    · subst q
      obtain ⟨r, hr⟩ := hT
      exact ⟨hp, hp.odd_of_ne_two (by have := h3 r hr; have := hlt r hr; omega)⟩
    · exact hall q ht
  have he : (∏ q ∈ S, ((q : ℤ) - 1)) + (∑ q ∈ S, ∏ r ∈ S.erase q, (r : ℤ)) =
      K * ∏ q ∈ S, (q : ℤ) := by
    dsimp only [S]
    rw [OMA.R_oeis_a000961_R2.deletion_sum_insert T p hpt]
    simp only [prod_insert hpt]
    change ((p : ℤ) - 1) * a + (n + p * s) = K * (p * n)
    change (p : ℤ) * (K * n - (a + s)) = n - a at hpg
    linear_combination -hpg
  let k := K.toNat
  have hkcast : (k : ℤ) = K := Int.toNat_of_nonneg (by omega)
  have hk2 : 2 ≤ k := by omega
  have hnat : (∏ q ∈ S, (q - 1)) + (∑ q ∈ S, ∏ r ∈ S.erase q, r) = k * ∏ q ∈ S, q := by
    apply Nat.cast_injective (R := ℤ)
    -- Source: reductions/oeis-a000961.R2.lean (exclude, product cast)
    have hcast : ((∏ q ∈ S, (q - 1) : ℕ) : ℤ) = ∏ q ∈ S, ((q : ℤ) - 1) := by
      rw [Nat.cast_prod]
      exact prod_congr rfl fun q hq => Nat.cast_sub (hs q hq).1.one_le
    rw [Nat.cast_add, hcast, Nat.cast_mul, hkcast]
    simp only [Nat.cast_sum, Nat.cast_prod]
    exact he
  have hpr : ∀ q ∈ S, q.Prime := fun q hq => (hs q hq).1
  have hnormal := OMA.R_oeis_a000961_R2.not_dvd_pred S hpr
    ⟨k, hnat.trans (Nat.mul_comm _ _)⟩
  have hpar := quotient_parity S (card_pos.mp (by omega)) (fun q hq => (hs q hq).2) k hnat
  have hbound := quotient_bound S hpr k hnat
  by_cases htwo : k = 2
  · rw [htwo] at hpar hbound hnat
    exact h1 S hcard hs hnormal hpar hbound hnat
  · exact h2 S hcard hs hnormal k (by omega) hpar hbound hnat

end OMA.R_oeis_a000961_R2_H2_R1_H1_R1
