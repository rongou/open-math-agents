import OMAReductions.R_Erdos388_erdos_388_variants_general_R1

-- Credit: @FransDevelopment
-- Shorter proof. The first solution remains credited to ivillar.
/-! All upper prime factors are at most max a x, so a single Bertrand prime
beyond that maximum bounds the right endpoint in both cases. -/
open Finset

theorem OMA.solution : OMA.R_Erdos388_erdos_388_variants_general_R1.H1 := by
  intro a b m k x l ha _ hk _ hm he
  have bound (p : ℕ) (hp : p.Prime) (hd : p ∣ ∏ j ∈ Icc 1 l, (x+j)) :
      p ≤ max a x := by
    have h := dvd_mul_of_dvd_right hd b
    rw [← he] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact le_max_of_le_left (Nat.le_of_dvd ha h)
    obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
    have := Nat.le_of_dvd (by omega) hpi
    omega
  obtain ⟨p, hp, hmin, hmax⟩ := Nat.exists_prime_lt_and_le_two_mul (max a x) (by omega)
  have hend : x + l < p := by
    by_contra! h
    apply hmin.not_ge (bound p hp ?_)
    have hi : p-x ∈ Icc 1 l := mem_Icc.mpr ⟨by omega, by omega⟩
    simpa [Nat.add_sub_of_le (show x ≤ p by omega)] using dvd_prod_of_mem (fun j => x+j) hi
  constructor
  · intro hx
    have h : a ≤ a^a := le_self_pow ha ha.ne'
    have := Nat.mul_le_mul_left a (show 2 ≤ a^a by omega)
    omega
  · intro hx
    refine ⟨by omega, fun q hq => ?_⟩
    exact (bound q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)).trans
      (max_le hx le_rfl)
