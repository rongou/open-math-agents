import OMAReductions.R_oeis_a254576_R1_H2_R2

-- Reduction oeis-a254576.R1.H2.R2.H1.R1 of step oeis-a254576.R1.H2.R2.H1
-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a254576_R1_H2_R2_H1_R1

/- For primes congruent to 3 mod 4, consecutive factors are separated
by at least four. This makes the fourth power of the Euler ratio
telescope. We use a finite product only through 1023. -/

lemma single (b q : ℕ) (h : b+5 ≤ q) :
    b * q^4 ≤ (b+4) * (q-1)^4 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show b+5+k-1 = b+4+k by omega]
  calc
    _ ≤ b * (b+5+k)^4 + (1024 + 1024*k + 384*k^2 + 64*k^3 + 4*k^4 +
        655*b + 524*b*k + 138*b*k^2 + 12*b*k^3 + 140*b^2 + 84*b^2*k +
        12*b^2*k^2 + 10*b^3 + 4*b^3*k) := Nat.le_add_right _ _
    _ = _ := by ring

lemma spaced (s : Finset ℕ) (b : ℕ)
    (hs : ∀ q ∈ s, b+5 ≤ q ∧ q % 4 = 3) :
    b * (∏ q ∈ s, q)^4 ≤ (b + 4*s.card) * (∏ q ∈ s, (q-1))^4 := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert q s lt ih =>
    have nq : q ∉ s := fun h => (lt_self_iff_false q).mp (lt q h)
    obtain ⟨lo, res⟩ := hs q (Finset.mem_insert_self _ _)
    have tail := ih (b+4) (by
      intro r hr
      have h := lt r hr
      have hr' := hs r (Finset.mem_insert_of_mem hr)
      exact ⟨by omega, hr'.2⟩)
    rw [Finset.prod_insert nq, Finset.prod_insert nq, Finset.card_insert_of_notMem nq,
        mul_pow, mul_pow, ← mul_assoc]
    calc
      _ ≤ ((b+4)*(q-1)^4) * (∏ r ∈ s, r)^4 :=
        Nat.mul_le_mul_right _ (single b q lo)
      _ = (q-1)^4 * ((b+4) * (∏ r ∈ s, r)^4) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ tail
      _ = _ := by ring

lemma subset_bound (s t : Finset ℕ) (sub : s ⊆ t)
    (bound : 25 * (∏ q ∈ t, q) ≤ 51 * ∏ q ∈ t, (q-1))
    (pos : ∀ q ∈ t, 0 < q) :
    25 * (∏ q ∈ s, q) ≤ 51 * ∏ q ∈ s, (q-1) := by
  have hp : 0 < ∏ q ∈ t \ s, q :=
    Finset.prod_pos fun q h => pos q (Finset.mem_sdiff.mp h).1
  have le : (∏ q ∈ t \ s, (q-1)) ≤ ∏ q ∈ t \ s, q :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ 25, mul_left_comm _ 51, Finset.prod_sdiff sub]
  exact bound.trans (Nat.mul_le_mul_left 51 (by
    rw [← Finset.prod_sdiff (f := fun q => q-1) sub]
    exact Nat.mul_le_mul_right _ le))

lemma cutoff (s : Finset ℕ) (hp : ∀ q ∈ s, q.Prime ∧ q % 4 = 3)
    (h3 : 3 ∈ s → ∀ q ∈ s, q % 3 ≠ 1) :
    let u := s.filter (fun q => q < 1024)
    25 * (∏ q ∈ u, q) ≤ 51 * ∏ q ∈ u, (q-1) := by
  let A := (Finset.range 1024).filter (fun q => q % 4 = 3 ∧ q ≠ 3 ∧ Nat.Prime q)
  let B := (Finset.range 1024).filter (fun q => q % 4 = 3 ∧ q % 3 ≠ 1 ∧ Nat.Prime q)
  by_cases h : 3 ∈ s
  · apply subset_bound _ B
    · intro q hq
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,(hp q mem).2,h3 h q mem,(hp q mem).1⟩
    · decide +kernel
    · exact fun q hq => (Finset.mem_filter.mp hq).2.2.2.pos
  · apply subset_bound _ A
    · intro q hq
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,(hp q mem).2,
        (by rintro rfl; exact h mem),(hp q mem).1⟩
    · decide +kernel
    · exact fun q hq => (Finset.mem_filter.mp hq).2.2.2.pos

lemma estimate (s : Finset ℕ) (hp : ∀ q ∈ s, q.Prime ∧ q % 4 = 3)
    (h3 : 3 ∈ s → ∀ q ∈ s, q % 3 ≠ 1) (few : s.card ≤ 8000) :
    25 * (∏ q ∈ s, q) < 123 * ∏ q ∈ s, (q-1) := by
  let u := s.filter (fun q => q < 1024)
  let v := s \ u
  have sub : u ⊆ s := Finset.filter_subset _ _
  have sm : 25 * (∏ q ∈ u, q) ≤ 51 * ∏ q ∈ u, (q-1) := cutoff s hp h3
  have lg := spaced v 1022 (by
    intro q hq
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hq
    have lo : ¬ q < 1024 := fun h => out (Finset.mem_filter.mpr ⟨mem,h⟩)
    have res := (hp q mem).2
    exact ⟨by omega,res⟩)
  have size : v.card ≤ 8000 := (Finset.card_le_card Finset.sdiff_subset).trans few
  have big : (∏ q ∈ v, q)^4 ≤ 33 * (∏ q ∈ v, (q-1))^4 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1022)
    rw [← mul_assoc 1022 33]
    exact lg.trans (Nat.mul_le_mul_right _ (by omega))
  let D := ∏ q ∈ s, (q-1)
  have pos : 0 < D := Finset.prod_pos fun q h => by have := (hp q h).1.two_le; omega
  have splitP : (∏ q ∈ s, q) = (∏ q ∈ v, q) * ∏ q ∈ u, q := (Finset.prod_sdiff sub).symm
  have splitD : D = (∏ q ∈ v, (q-1)) * ∏ q ∈ u, (q-1) := (Finset.prod_sdiff sub).symm
  change _ < 123 * D
  apply lt_of_not_ge
  intro rev
  have hlt : (25 * (∏ q ∈ s, q))^4 < (123 * D)^4 := by
    calc
      _ = (∏ q ∈ v, q)^4 * (25 * ∏ q ∈ u, q)^4 := by rw [splitP]; ring
      _ ≤ _ := Nat.mul_le_mul big (Nat.pow_le_pow_left sm 4)
      _ = (33*51^4)*D^4 := by rw [splitD]; ring
      _ < 123^4 * D^4 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = _ := by ring
  exact (not_le_of_gt hlt) (Nat.pow_le_pow_left rev 4)

def H1 : Prop :=
  ∀ (s : Finset ℕ) (m : ℕ), 8000 < s.card → 3 ∈ s → (∀ q ∈ s, q % 3 ≠ 1) →
    (∀ q ∈ s, q.Prime ∧ q % 4 = 3) →
    (∏ q ∈ s, q) + 1 = 2 ^ s.card * m →
    Nat.Prime ((∏ q ∈ s, q) + 2) → Odd m →
    let d := ∏ q ∈ s, (q - 1) / 2
    d ∣ m → m < 5 * d

def H2 : Prop :=
  ∀ (s : Finset ℕ) (m : ℕ), 8000 < s.card → 3 ∉ s →
    (∀ q ∈ s, q.Prime ∧ q % 4 = 3) →
    (∏ q ∈ s, q) + 1 = 2 ^ s.card * m →
    Nat.Prime ((∏ q ∈ s, q) + 2) → Odd m →
    let d := ∏ q ∈ s, (q - 1) / 2
    d ∣ m → m < 5 * d

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H2_R2.H1 := by
  intro h1 h2 s m size hp eq prime oddM
  let d := ∏ q ∈ s, (q-1)/2
  change d ∣ m → m < 5*d
  intro hd
  have h3 : 3 ∈ s → ∀ q ∈ s, q % 3 ≠ 1 := by
    intro mem q hq h
    have a : 3 ∣ ∏ q ∈ s, q := Finset.dvd_prod_of_mem (fun q : ℕ => q) mem
    have res := (hp q hq).2
    have b : 3 ∣ d := dvd_trans (show 3 ∣ (q-1)/2 by omega)
      (Finset.dvd_prod_of_mem (fun q : ℕ => (q-1)/2) hq)
    have c := dvd_mul_of_dvd_right (dvd_trans b hd) (2^s.card)
    omega
  by_cases few : s.card ≤ 8000
  · have h := estimate s hp h3 few
    have prod : (∏ q ∈ s, (q-1)) = 2^s.card * d := by
      calc
        _ = ∏ q ∈ s, 2 * ((q-1)/2) := by
          refine Finset.prod_congr rfl ?_
          intro q hq
          have := (hp q hq).2
          omega
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    have pow : 16 ≤ 2^s.card := Nat.pow_le_pow_right (by decide : 0 < 2) size
    have pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by obtain ⟨k,hk⟩ := oddM; omega)
    have lo : 16 ≤ 2^s.card*d := by simpa using Nat.mul_le_mul pow pos
    rw [prod] at h
    change m < 5*d
    apply Nat.lt_of_mul_lt_mul_left (a := 2^s.card)
    rw [← eq, mul_left_comm (2^s.card) 5]
    omega
  · by_cases mem : 3 ∈ s
    · exact h1 s m (by omega) mem (h3 mem) hp eq prime oddM hd
    · exact h2 s m (by omega) mem hp eq prime oddM hd

end OMA.R_oeis_a254576_R1_H2_R2_H1_R1
