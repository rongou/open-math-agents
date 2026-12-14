import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2

private lemma mem_of_divides {q b : ℕ} {S : Finset ℕ} (hq : q.Prime)
    (hb : ¬ q ∣ b) (hs : ∀ p ∈ S, Nat.Prime p)
    (hd : q ∣ b * ∏ p ∈ S, p) : q ∈ S := by
  have h := (hq.dvd_mul.mp hd).resolve_left hb
  obtain ⟨p, hp, hdvd⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
  exact ((Nat.prime_dvd_prime_iff_eq hq (hs p hp)).mp hdvd) ▸ hp

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2.H1 := by
  intro b u S hb3 hb5 hu hs E
  obtain ⟨v, rfl⟩ := hu
  have primeS := fun p h => (hs p h).1
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have force (q : ℕ) (hq : q.Prime) (hb : ¬ q ∣ b) (h2 : ¬ q ∣ 2)
      (hd : q ∣ 5 * v * ∏ p ∈ S, (1 + p)) : q ∈ S := by
    rw [E] at hd
    exact mem_of_divides hq (fun h => (hq.dvd_mul.mp h).elim h2 hb) primeS hd
  have m5 := force 5 h5 hb5 (by decide) (by simp [mul_assoc])
  have d3 : 3 ∣ ∏ p ∈ S, (1 + p) :=
    dvd_trans (by decide : 3 ∣ 1 + 5) (Finset.dvd_prod_of_mem _ m5)
  have m3 := force 3 h3 hb3 (by decide) (dvd_mul_of_dvd_right d3 _)
  let T := (S.erase 5).erase 3
  have m3' : 3 ∈ S.erase 5 := Finset.mem_erase.mpr ⟨by decide, m3⟩
  have split (f : ℕ → ℕ) :
      ∏ p ∈ S, f p = f 5 * (f 3 * ∏ p ∈ T, f p) := by
    rw [← Finset.mul_prod_erase _ _ m5, ← Finset.mul_prod_erase _ _ m3']
  rw [split (fun p => 1 + p), split (fun p => p)] at E
  change 5 * v * ((1 + 5) * ((1 + 3) * ∏ p ∈ T, (1 + p))) =
    2 * b * (5 * (3 * ∏ p ∈ T, p)) at E
  have bal : 4 * v * (∏ p ∈ T, (1 + p)) = b * ∏ p ∈ T, p := by linarith only [E]
  have sub : T ⊆ S := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have avoid (q : ℕ) (hq : q.Prime) (hb : ¬ q ∣ b) (hm : q ∉ T)
      (p : ℕ) (hp : p ∈ T) : ¬ q ∣ 1 + p := by
    intro hd
    have d := dvd_mul_of_dvd_right (dvd_trans hd (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) (4 * v)
    rw [bal] at d
    exact hm (mem_of_divides hq hb (fun x hx => primeS x (sub hx)) d)
  have n3 : 3 ∉ T := by simp [T]
  have n5 : 5 ∉ T := by simp [T]
  refine ⟨T, sub, ?_, by linarith only [bal]⟩
  intro p hp
  obtain ⟨pp, lb⟩ := hs p (sub hp)
  have ne3 : p ≠ 3 := fun e => n3 (e ▸ hp)
  have ne5 : p ≠ 5 := fun e => n5 (e ▸ hp)
  have nd3 := avoid 3 h3 hb3 n3 p hp
  have nd5 := avoid 5 h5 hb5 n5 p hp
  have nd : ¬ 3 ∣ p := fun d => ne3 ((Nat.prime_dvd_prime_iff_eq h3 pp).mp d).symm
  have oddp := pp.eq_two_or_odd
  omega
