import OMAReductions.R_oeis_a360519_R1
import Mathlib

-- Step oeis-a360519.R1.H2: hypothesis H2 of reduction oeis-a360519.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a360519


namespace OMA.AuxStep
open OMA.S_oeis_a360519

def Inv (l : List ℕ) : Prop :=
  ∃ x y t, l = x :: y :: t ∧ l.Nodup ∧ x ≠ 0 ∧ y ≠ 0 ∧ ∃ p, p.Prime ∧ p ∣ x ∧ ¬ p ∣ y

theorem mem_set (x y : ℕ) (t : List ℕ) (h : Inv (x :: y :: t)) :
    next (x :: y :: t) ∈ {m : ℕ | InC m ∧ m ∉ (x :: y :: t) ∧ 1 < Nat.gcd m x ∧
      Nat.Coprime m y ∧ ¬ (m.primeFactors ⊆ x.primeFactors)} := by
  obtain ⟨x', y', t', he, hnd, hx, hy, p, hp, hpx, hpy⟩ := h
  simp only [List.cons.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes ((x :: y :: t).sum + p + 1)
  have hle : ∀ z ∈ (x :: y :: t), z ≤ (x :: y :: t).sum := fun z hz => List.le_sum_of_mem hz
  have hxq : x < q := by have := hle x (by simp); omega
  have hyq : y < q := by have := hle y (by simp); omega
  have hpq : p ≠ q := by omega
  rw [next]
  apply Nat.sInf_mem
  refine ⟨p * q, ?_, ?_, ?_, ?_, ?_⟩
  · right
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    rw [Finset.card_union_of_disjoint (by simpa using hpq)]
    simp
  · intro hm
    have := hle _ hm
    have : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
    omega
  · have h1 : p ∣ Nat.gcd (p * q) x := Nat.dvd_gcd (dvd_mul_right p q) hpx
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hx)) h1
    have := hp.two_le
    omega
  · exact Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.2 hpy)
      (hq.coprime_iff_not_dvd.2 (fun h => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hy) h; omega))
  · intro hsub
    have hmem : q ∈ (p * q).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hq, dvd_mul_left q p, Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    have h2 := hsub hmem
    rw [Nat.mem_primeFactors] at h2
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) h2.2.1
    omega

theorem inv_step (l : List ℕ) (h : Inv l) : Inv (next l :: l) := by
  obtain ⟨x, y, t, rfl, hnd, hx, hy, _⟩ := id h
  obtain ⟨hC, hnot, _, _, hsub⟩ := mem_set x y t h
  refine ⟨next (x :: y :: t), x, y :: t, rfl, List.nodup_cons.2 ⟨hnot, hnd⟩, ?_, hx, ?_⟩
  · intro h0
    rw [h0] at hC
    rcases hC with h | h <;> simp at h
  · rw [Finset.not_subset] at hsub
    obtain ⟨r, hr, hrx⟩ := hsub
    exact ⟨r, Nat.prime_of_mem_primeFactors hr, Nat.dvd_of_mem_primeFactors hr,
      fun hd => hrx (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hr, hd, hx⟩)⟩

theorem inv_build (n : ℕ) : Inv (build n) := by
  induction n with
  | zero => exact ⟨6, 1, [], rfl, by decide, by norm_num, by norm_num, 2, Nat.prime_two,
      by norm_num, by norm_num⟩
  | succ n ih => rw [build]; exact inv_step _ ih

theorem len (n : ℕ) : (build n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [build, List.length_cons, ih]

theorem rev_succ (n : ℕ) : (build (n + 1)).reverse = (build n).reverse ++ [next (build n)] := by
  rw [build, List.reverse_cons]

theorem stable (n k : ℕ) (hk : k < n + 2) :
    ∀ m, (build (n + m)).reverse.getD k 0 = (build n).reverse.getD k 0 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, rev_succ, List.getD_append _ _ _ _ (by simp [len]; omega), ih]

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a360519_R1.H2 := by
  unfold OMA.R_oeis_a360519_R1.H2
  have key : ∀ i j, 1 ≤ i → i ≤ j →
      OMA.S_oeis_a360519.a i = OMA.S_oeis_a360519.a j → i = j := by
    intro i j hi hij h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    unfold OMA.S_oeis_a360519.a at h
    rw [← OMA.AuxStep.stable i (i - 1) (by omega) m] at h
    obtain ⟨x, y, t, he, hnd, _⟩ := OMA.AuxStep.inv_build (i + m)
    have hlen := OMA.AuxStep.len (i + m)
    rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
      List.getD_eq_getElem _ _ (by simp [hlen]; omega)] at h
    have := (List.Nodup.getElem_inj_iff (List.nodup_reverse.2 hnd)).1 h
    omega
  intro i j hi hj h
  rcases le_total i j with hij | hij
  · exact key i j hi hij h
  · exact (key j i hj hij h.symm).symm
