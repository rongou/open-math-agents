import OMAStatements.S_oeis_a074882

open Finset Nat

namespace OeisA074882Proof

private def block (n t d : ℕ) : Finset ℕ :=
  (Ioc t (t + d)).filter (fun x => x.Coprime n)

private def residues (d : ℕ) : Finset ℕ := (range d).filter (fun x => d.Coprime x)

private theorem split (n t d e : ℕ) :
    (block n t (d + e)).card ≤ (block n t d).card + (block n (t + d) e).card := by
  unfold block
  rw [← add_assoc, ← Ioc_union_Ioc_eq_Ioc (show t ≤ t + d by omega)
    (show t + d ≤ t + d + e by omega), filter_union]
  exact card_union_le _ _

private theorem residue_mem {n d x : ℕ} (hd : d ∣ n) (hdpos : 0 < d)
    (hx : x.Coprime n) : x % d ∈ residues d := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hdpos), ?_⟩
  rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
  exact (hx.coprime_dvd_right hd).symm

private theorem same_residue {t d x y : ℕ} (hx : x ∈ Ioc t (t + d))
    (hy : y ∈ Ioc t (t + d)) (h : x % d = y % d) : x = y := by
  rw [mem_Ioc] at hx hy
  rcases le_total x y with hxy | hxy
  · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hxy).1 h) (by omega)
    omega
  · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hxy).1 h.symm) (by omega)
    omega

private theorem block_injective (n t d : ℕ) :
    Set.InjOn (fun x => x % d) (block n t d : Set ℕ) :=
  fun _ hx _ hy h => same_residue (mem_filter.mp hx).1 (mem_filter.mp hy).1 h

private theorem bound {n d : ℕ} (hd : d ∣ n) (t : ℕ) :
    (block n t d).card ≤ d.totient := by
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · simp [block]
  exact card_le_card_of_injOn (fun x => x % d)
    (fun _ hx => residue_mem hd hpos (mem_filter.mp hx).2) (block_injective n t d)

private theorem strict_block {n p q : ℕ} (hp : p.Prime) (hdp : p ∣ n) (hdq : q ∣ n)
    (hlt : p < q) (hc : p.Coprime q) : (block n n q).card < q.totient := by
  have hpR : p ∈ residues q := mem_filter.mpr ⟨mem_range.mpr hlt, hc.symm⟩
  refine (card_le_card_of_injOn (fun x => x % q) ?_ (block_injective n n q)).trans_lt
    (card_erase_lt_of_mem hpR)
  intro x hx
  have ⟨hxI, hxC⟩ := mem_filter.mp hx
  refine mem_erase.mpr ⟨?_, residue_mem hdq (by omega) hxC⟩
  intro heq
  have hy : n + p ∈ Ioc n (n + q) := mem_Ioc.mpr ⟨by have := hp.pos; omega, by omega⟩
  have hres : (n + p) % q = p := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdq, zero_add, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt hlt]
  have hxp := same_residue hxI hy (heq.trans hres.symm)
  rw [hxp] at hxC
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hxC (dvd_add hdp dvd_rfl) hdp)

private theorem tile {n : ℕ} (R : Finset ℕ) (hR : ∀ d ∈ R, d ∣ n) (t : ℕ) :
    (block n t (∑ d ∈ R, d)).card ≤ ∑ d ∈ R, d.totient := by
  induction R using Finset.induction_on generalizing t with
  | empty => simp [block]
  | insert d R hd ih =>
    rw [sum_insert hd, sum_insert hd]
    exact (split ..).trans (Nat.add_le_add (bound (hR d (mem_insert_self d R)) t)
      (ih (fun e he => hR e (mem_insert_of_mem he)) (t + d)))

end OeisA074882Proof

open OMA.S_oeis_a074882 OeisA074882Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a074882.main := by
  intro n hn hnot
  have hn1 : n ≠ 1 := fun h => hnot (Or.inl h)
  have hn2 : 2 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have htwo : n.primeFactors.Nontrivial := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn2).mp
    (fun h => by
      obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff n).mp h
      exact hnot (Or.inr ⟨p, k, hp, by omega, he.symm⟩))
  have hex : ∃ p q, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q := by
    obtain ⟨p, hp, q, hq, hne⟩ := htwo
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨p, q, hp, hq, h⟩
    · exact ⟨q, p, hq, hp, h⟩
  obtain ⟨p, q, hp, hq, hlt⟩ := hex
  obtain ⟨hpP, hdp, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hqP, hdq, _⟩ := Nat.mem_primeFactors.mp hq
  have hpq := hpP.coprime_iff_not_dvd.mpr fun h =>
    hlt.ne ((hqP.eq_one_or_self_of_dvd p h).resolve_left hpP.ne_one)
  have hqn : q ≠ n := fun h => hpP.coprime_iff_not_dvd.mp hpq (h ▸ hdp)
  let D := n.divisors
  let R := (D.erase n).erase q
  have hnD : n ∈ D := Nat.mem_divisors_self n hn0
  have hqD : q ∈ D.erase n := mem_erase.mpr ⟨hqn, Nat.mem_divisors.mpr ⟨hdq, hn0⟩⟩
  have hRd : ∀ d ∈ R, d ∣ n := fun _ hd => Nat.dvd_of_mem_divisors
    (mem_of_mem_erase (mem_of_mem_erase hd))
  have hsig : ArithmeticFunction.sigma 1 n = n + (q + ∑ d ∈ R, d) := by
    rw [ArithmeticFunction.sigma_one_apply, ← add_sum_erase D (fun d => d) hnD,
      ← add_sum_erase (D.erase n) (fun d => d) hqD]
  have htot : n = n.totient + (q.totient + ∑ d ∈ R, d.totient) := by
    conv_lhs => rw [← Nat.sum_totient n]
    rw [← add_sum_erase D Nat.totient hnD, ← add_sum_erase (D.erase n) Nat.totient hqD]
  have hcount : a n = (block n 0 (ArithmeticFunction.sigma 1 n)).card := by
    unfold a block
    rw [zero_add]
    congr 1
  rw [hcount, hsig]
  have h₁ := split n 0 n (q + ∑ d ∈ R, d)
  have h₂ := split n n q (∑ d ∈ R, d)
  simp only [zero_add] at h₁
  have := bound (dvd_refl n) 0
  have := strict_block hpP hdp hdq hlt hpq
  have := tile R hRd (n + q)
  omega
