import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1

-- Apache-2.0. Lucas certificates and the Fermat successor chain come from
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.lean.
-- The squarefree product argument follows the merged Apache-2.0 proof
-- proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H2.lean.

private theorem binPow_eq {M : Type*} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem prime_of_certificate (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : p - 1 = (factors.map fun f => f.1 ^ f.2).prod)
    (hprimes : ∀ f ∈ factors, f.1.Prime)
    (hpow : npowBinRec (p - 1) (a : ZMod p) = 1)
    (hproper : ∀ f ∈ factors, npowBinRec ((p - 1) / f.1) (a : ZMod p) ≠ 1) :
    p.Prime := by
  refine lucas_primality p (a : ZMod p) (by simpa only [binPow_eq] using hpow) ?_
  intro q hq hd
  rw [hprod] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨⟨r, e⟩, hr, rfl⟩ := List.mem_map.mp hx
  have hqr := (Nat.prime_dvd_prime_iff_eq hq (hprimes (r, e) hr)).mp
    (hq.dvd_of_dvd_pow hqx)
  subst q
  simpa only [binPow_eq] using hproper (r, e) hr

private theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine prime_of_certificate 3853149761 6 [(2, 6), (5, 1), (719, 1), (16747, 1)] (by decide)
    ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    norm_num

private theorem prime_611065913 : Nat.Prime 611065913 := by
  refine prime_of_certificate 611065913 3 [(2, 3), (1013, 1), (75403, 1)] (by decide)
    ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    norm_num

private theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  refine prime_of_certificate 1238926361552897 3 [(2, 11), (157, 1), (3853149761, 1)] (by decide)
    ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    first | exact prime_3853149761 | norm_num

private theorem prime_206487726925483 : Nat.Prime 206487726925483 := by
  refine prime_of_certificate 206487726925483 2 [(2, 1), (3, 2), (18773, 1), (611065913, 1)] (by decide)
    ?_ (by decide) (by decide)
  rintro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    first | exact prime_611065913 | norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro P s pr _ hs hm
  have pm {q : ℕ} (hq : q.Prime) (cop : q.Coprime (3^7))
      (hd : q ∣ s * (2^256+1)) : q ∈ P := by
    rw [← hm] at hd
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff (fun p : ℕ ↦ p)).mp
      (cop.dvd_of_dvd_mul_left hd)
    have hpP := Finset.mem_of_mem_erase hp
    rwa [(Nat.prime_dvd_prime_iff_eq hq (pr _ hpP).1).mp hqp]
  have succDiv {p d : ℕ} (hp : p ∈ P) (hd : d ∣ p+1) (cop : d.Coprime 2) : d ∣ s := by
    apply (cop.pow_right 255).dvd_of_dvd_mul_left
    rw [← hs]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ ↦ x+1) hp)
  have child {p q : ℕ} (hp : p ∈ P) (hq : q.Prime) (hd : q ∣ p+1)
      (c₂ : q.Coprime 2) (c₃ : q.Coprime 3) : q ∈ P :=
    pm hq (c₃.pow_right 7) ((succDiv hp hd c₂).trans (dvd_mul_right _ _))
  have h₁ : 1238926361552897 ∈ P :=
    pm prime_1238926361552897 (by decide)
      ((by decide : 1238926361552897 ∣ 2^256+1).trans (dvd_mul_left _ _))
  have h₂ := child h₁ prime_206487726925483 (by decide) (by decide) (by decide)
  have h₃ := child h₂ (by norm_num : Nat.Prime 11621) (by decide) (by decide) (by decide)
  have h₄ := child h₃ (by norm_num : Nat.Prime 149) (by decide) (by decide) (by decide)
  have hd : 25 ∣ 3^7 * ∏ p ∈ P.erase 547, p := by
    rw [hm]
    exact (succDiv h₄ (by decide : 25 ∣ 149+1) (by decide)).trans (dvd_mul_right _ _)
  have sq : Squarefree (∏ p ∈ P.erase 547, p) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq ne ↦ Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (pr p (Finset.mem_of_mem_erase hp)).1
          (pr q (Finset.mem_of_mem_erase hq)).1).mpr ne))
      (fun p hp ↦ (pr p (Finset.mem_of_mem_erase hp)).1.squarefree)
  exact (Nat.squarefree_iff_prime_squarefree.mp sq 5 (by norm_num))
    ((by decide : Nat.Coprime 25 (3^7)).dvd_of_dvd_mul_left hd)
