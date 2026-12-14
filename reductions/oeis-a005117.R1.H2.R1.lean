import OMAReductions.R_oeis_a005117_R1

/-!
Reduction oeis-a005117.R1.H2.R1 of the bounded-witness subproblem H2 of oeis-a005117.R1.
Computes coeff 0..8 (1, 2, 3, 5, 6, 7, 10, 11, 13), certifies prime witnesses within the
(n + 3) * (n + 4) bound for n = 7 (b = 70), n = 8 (b = 20), and n = 9 (b = 62) via
lucas_primality and binary modular exponentiation, proves that even coefficient sums force
even qualifying bases, and partitions 10 <= n across H1..H4.
-/

namespace OMA.R_oeis_a005117_R1_H2_R1

open OMA.S_oeis_a005117

section Helpers

private lemma not_sqf_of_sq_dvd {x d : ℕ} (hd : 1 < d) (hdvd : d ^ 2 ∣ x) : ¬ Squarefree x := by
  intro h
  have hdvd' : d * d ∣ x := by simpa [sq] using hdvd
  have hu : IsUnit d := h d hdvd'
  have h1 : d = 1 := Nat.isUnit_iff.mp hu
  omega

private theorem coeff_0 : coeff 0 = 1 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 0, coeff j < x}
  change sInf S = 1
  have he : 1 ∈ S := ⟨⟨by decide, squarefree_one⟩, fun j hj => by omega⟩
  have hs := Nat.sInf_mem ⟨1, he⟩
  exact le_antisymm (Nat.sInf_le he) (show 1 ≤ sInf S from hs.1.1)

private theorem coeff_1 : coeff 1 = 2 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 1, coeff j < x}
  change sInf S = 2
  have he : 2 ∈ S := by
    refine ⟨⟨by decide, (show Nat.Prime 2 by decide).squarefree⟩, ?_⟩
    intro j hj
    interval_cases j
    simp [coeff_0]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨2, he⟩
  have hlast := hs.2 0 (by decide)
  rw [coeff_0] at hlast
  omega

private theorem coeff_2 : coeff 2 = 3 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 2, coeff j < x}
  change sInf S = 3
  have he : 3 ∈ S := by
    refine ⟨⟨by decide, (show Nat.Prime 3 by decide).squarefree⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coeff_0, coeff_1]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨3, he⟩
  have hlast := hs.2 1 (by decide)
  rw [coeff_1] at hlast
  omega

private theorem coeff_3 : coeff 3 = 5 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 3, coeff j < x}
  change sInf S = 5
  have he : 5 ∈ S := by
    refine ⟨⟨by decide, (show Nat.Prime 5 by decide).squarefree⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coeff_0, coeff_1, coeff_2]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨5, he⟩
  have hlast := hs.2 2 (by decide)
  rw [coeff_2] at hlast
  by_contra h
  have hb : sInf S = 4 := by omega
  exact not_sqf_of_sq_dvd (d := 2) (by decide) (by decide) (hb ▸ hs.1.2)

private theorem coeff_4 : coeff 4 = 6 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 4, coeff j < x}
  change sInf S = 6
  have he : 6 ∈ S := by
    refine ⟨⟨by decide, ((Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨(show Nat.Prime 2 by decide).squarefree, (show Nat.Prime 3 by decide).squarefree⟩)⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coeff_0, coeff_1, coeff_2, coeff_3]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨6, he⟩
  have hlast := hs.2 3 (by decide)
  rw [coeff_3] at hlast
  omega

private theorem coeff_5 : coeff 5 = 7 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 5, coeff j < x}
  change sInf S = 7
  have he : 7 ∈ S := by
    refine ⟨⟨by decide, (show Nat.Prime 7 by decide).squarefree⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coeff_0, coeff_1, coeff_2, coeff_3, coeff_4]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨7, he⟩
  have hlast := hs.2 4 (by decide)
  rw [coeff_4] at hlast
  omega

private theorem coeff_6 : coeff 6 = 10 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 6, coeff j < x}
  change sInf S = 10
  have he : 10 ∈ S := by
    refine ⟨⟨by decide, ((Nat.squarefree_mul (by decide : Nat.Coprime 2 5)).mpr
      ⟨(show Nat.Prime 2 by decide).squarefree, (show Nat.Prime 5 by decide).squarefree⟩)⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨10, he⟩
  have hlast := hs.2 5 (by decide)
  rw [coeff_5] at hlast
  by_contra h
  have h89 : sInf S = 8 ∨ sInf S = 9 := by omega
  rcases h89 with h8 | h9
  · exact not_sqf_of_sq_dvd (d := 2) (by decide) (by decide) (h8 ▸ hs.1.2)
  · exact not_sqf_of_sq_dvd (d := 3) (by decide) (by decide) (h9 ▸ hs.1.2)

private theorem coeff_7 : coeff 7 = 11 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 7, coeff j < x}
  change sInf S = 11
  have he : 11 ∈ S := by
    refine ⟨⟨by decide, (show Nat.Prime 11 by decide).squarefree⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨11, he⟩
  have hlast := hs.2 6 (by decide)
  rw [coeff_6] at hlast
  omega

private theorem coeff_8 : coeff 8 = 13 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 8, coeff j < x}
  change sInf S = 13
  have he : 13 ∈ S := by
    refine ⟨⟨by decide, (show Nat.Prime 13 by decide).squarefree⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨13, he⟩
  have hlast := hs.2 7 (by decide)
  rw [coeff_7] at hlast
  by_contra h
  have h12 : sInf S = 12 := by omega
  exact not_sqf_of_sq_dvd (d := 2) (by decide) (by decide) (h12 ▸ hs.1.2)

private lemma modPow_iter_eq :
    ∀ (n acc e b m : ℕ), 1 < m → e < 2 ^ n → acc < m →
      ((fun st : ℕ × ℕ × ℕ =>
        (if st.2.1 % 2 = 1 then st.1 * st.2.2 % m else st.1,
         st.2.1 / 2,
         st.2.2 * st.2.2 % m))^[n] (acc, e, b)).1 = (acc * b ^ e) % m
  | 0, acc, e, b, m, _, he, hacc => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simpa using (Nat.mod_eq_of_lt hacc).symm
  | n + 1, acc, e, b, m, hm, he, hacc => by
    rw [Function.iterate_succ_apply]
    have he2 : e / 2 < 2 ^ n := by
      rw [pow_succ] at he
      omega
    have hacc' : (if e % 2 = 1 then acc * b % m else acc) < m := by
      split_ifs
      · exact Nat.mod_lt _ (by omega)
      · exact hacc
    rw [modPow_iter_eq n _ (e / 2) (b * b % m) m hm he2 hacc']
    have hpow : (b * b % m) ^ (e / 2) % m = (b ^ 2) ^ (e / 2) % m := by
      rw [Nat.pow_mod, show b * b = b ^ 2 by ring, Nat.mod_mod, ← Nat.pow_mod]
    split_ifs with hparity
    · calc ((acc * b % m) * (b * b % m) ^ (e / 2)) % m
        _ = ((acc * b % m) * ((b * b % m) ^ (e / 2) % m)) % m := by
          rw [Nat.mul_mod (acc * b % m), Nat.mod_mod]
        _ = ((acc * b % m) * ((b ^ 2) ^ (e / 2) % m)) % m := by rw [hpow]
        _ = ((acc * b) * (b ^ 2) ^ (e / 2)) % m := by rw [← Nat.mul_mod]
        _ = (acc * b ^ (2 * (e / 2) + 1)) % m := by rw [← pow_mul, pow_succ', mul_assoc]
        _ = (acc * b ^ e) % m := by rw [show 2 * (e / 2) + 1 = e by omega]
    · calc (acc * (b * b % m) ^ (e / 2)) % m
        _ = (acc % m * ((b * b % m) ^ (e / 2) % m)) % m := by rw [Nat.mul_mod acc]
        _ = (acc % m * ((b ^ 2) ^ (e / 2) % m)) % m := by rw [hpow]
        _ = (acc * (b ^ 2) ^ (e / 2)) % m := by rw [← Nat.mul_mod]
        _ = (acc * b ^ (2 * (e / 2))) % m := by rw [← pow_mul]
        _ = (acc * b ^ e) % m := by rw [show 2 * (e / 2) = e by omega]

private lemma prime_of_lucas (n a : ℕ) (ps : List ℕ)
    (hn1 : 1 < n) (hn_bound : n < 2 ^ 60)
    (hprod : ps.prod = n - 1)
    (hprimes : ∀ r ∈ ps, r.Prime)
    (hpow1 : ((fun st : ℕ × ℕ × ℕ =>
      (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
       st.2.1 / 2, st.2.2 * st.2.2 % n))^[60] (1, n - 1, a % n)).1 = 1)
    (hpowq : ps.all (fun q => decide (((fun st : ℕ × ℕ × ℕ =>
      (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
       st.2.1 / 2, st.2.2 * st.2.2 % n))^[60] (1, (n - 1) / q, a % n)).1 ≠ 1)) = true) :
    n.Prime := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn1⟩
  have hpow_zmod : ∀ e : ℕ, e < 2 ^ 60 → ((a : ZMod n) ^ e).val =
      ((fun st : ℕ × ℕ × ℕ =>
        (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
         st.2.1 / 2, st.2.2 * st.2.2 % n))^[60] (1, e, a % n)).1 := by
    intro e he
    rw [modPow_iter_eq 60 1 e (a % n) n hn1 he hn1, one_mul, ← Nat.pow_mod]
    rw [← ZMod.val_natCast, Nat.cast_pow]
  have ha1 : (a : ZMod n) ^ (n - 1) = 1 := by
    apply ZMod.val_injective
    rw [hpow_zmod (n - 1) (by omega), hpow1, ZMod.val_one]
  refine lucas_primality n (a : ZMod n) ha1 ?_
  intro q hq hqdvd
  have hqdvd_prod : q ∣ ps.prod := hprod ▸ hqdvd
  have hmem : ∃ r ∈ ps, q ∣ r := by
    clear hprod hpowq ha1 hprimes
    induction ps with
    | nil => simp only [List.prod_nil] at hqdvd_prod; exact absurd (Nat.dvd_one.mp hqdvd_prod) hq.ne_one
    | cons r rs ih =>
      rw [List.prod_cons] at hqdvd_prod
      rcases hq.dvd_mul.mp hqdvd_prod with hr | hrs
      · exact ⟨r, List.mem_cons_self, hr⟩
      · rcases ih hrs with ⟨x, hx, hqx⟩
        exact ⟨x, List.mem_cons_of_mem r hx, hqx⟩
  rcases hmem with ⟨r, hr_mem, hqr⟩
  have hr_prime : r.Prime := hprimes r hr_mem
  have hqr_eq : q = r := ((hr_prime.dvd_iff_eq hq.ne_one).mp hqr).symm
  subst hqr_eq
  have hne1_nat : ((fun st : ℕ × ℕ × ℕ =>
      (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
       st.2.1 / 2, st.2.2 * st.2.2 % n))^[60] (1, (n - 1) / q, a % n)).1 ≠ 1 :=
    of_decide_eq_true (List.all_eq_true.mp hpowq q hr_mem)
  intro heq
  apply hne1_nat
  rw [← hpow_zmod ((n - 1) / q) (by have := Nat.div_le_self (n - 1) q; omega), heq, ZMod.val_one]

private lemma prime_of_lucas_small (n a : ℕ) (ps : List ℕ)
    (hn1 : 1 < n) (hn_bound : n < 2 ^ 60)
    (hprod : ps.prod = n - 1)
    (hprimes : ps.all (fun q => decide (q < 260 ∧ q.Prime)) = true)
    (hpow1 : ((fun st : ℕ × ℕ × ℕ =>
      (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
       st.2.1 / 2, st.2.2 * st.2.2 % n))^[60] (1, n - 1, a % n)).1 = 1)
    (hpowq : ps.all (fun q => decide (((fun st : ℕ × ℕ × ℕ =>
      (if st.2.1 % 2 = 1 then st.1 * st.2.2 % n else st.1,
       st.2.1 / 2, st.2.2 * st.2.2 % n))^[60] (1, (n - 1) / q, a % n)).1 ≠ 1)) = true) :
    n.Prime :=
  prime_of_lucas n a ps hn1 hn_bound hprod
    (fun r hr => (of_decide_eq_true (List.all_eq_true.mp hprimes r hr)).2) hpow1 hpowq

private lemma poly_7 (b : ℕ) : (∑ i ∈ Finset.range 7, coeff i * b ^ i) =
    1 + 2 * b + 3 * b ^ 2 + 5 * b ^ 3 + 6 * b ^ 4 + 7 * b ^ 5 + 10 * b ^ 6 := by
  have h1 : ∀ n, (∑ i ∈ Finset.range (n + 1), coeff i * b ^ i) =
      (∑ i ∈ Finset.range n, coeff i * b ^ i) + coeff n * b ^ n :=
    Finset.sum_range_succ (fun i => coeff i * b ^ i)
  have s0 : (∑ i ∈ Finset.range 0, coeff i * b ^ i) = 0 := Finset.sum_range_zero _
  have s1 : (∑ i ∈ Finset.range 1, coeff i * b ^ i) = 1 := by
    rw [congrArg Finset.range (show (1 : ℕ) = 0 + 1 from rfl), h1 0, s0, zero_add, coeff_0]; ring
  have s2 : (∑ i ∈ Finset.range 2, coeff i * b ^ i) = 1 + 2 * b := by
    rw [congrArg Finset.range (show (2 : ℕ) = 1 + 1 from rfl), h1 1, s1, coeff_1, pow_one]
  have s3 : (∑ i ∈ Finset.range 3, coeff i * b ^ i) = 1 + 2 * b + 3 * b ^ 2 := by
    rw [congrArg Finset.range (show (3 : ℕ) = 2 + 1 from rfl), h1 2, s2, coeff_2]
  have s4 : (∑ i ∈ Finset.range 4, coeff i * b ^ i) = 1 + 2 * b + 3 * b ^ 2 + 5 * b ^ 3 := by
    rw [congrArg Finset.range (show (4 : ℕ) = 3 + 1 from rfl), h1 3, s3, coeff_3]
  have s5 : (∑ i ∈ Finset.range 5, coeff i * b ^ i) = 1 + 2 * b + 3 * b ^ 2 + 5 * b ^ 3 + 6 * b ^ 4 := by
    rw [congrArg Finset.range (show (5 : ℕ) = 4 + 1 from rfl), h1 4, s4, coeff_4]
  have s6 : (∑ i ∈ Finset.range 6, coeff i * b ^ i) = 1 + 2 * b + 3 * b ^ 2 + 5 * b ^ 3 + 6 * b ^ 4 + 7 * b ^ 5 := by
    rw [congrArg Finset.range (show (6 : ℕ) = 5 + 1 from rfl), h1 5, s5, coeff_5]
  rw [congrArg Finset.range (show (7 : ℕ) = 6 + 1 from rfl), h1 6, s6, coeff_6]

private lemma poly_8 (b : ℕ) : (∑ i ∈ Finset.range 8, coeff i * b ^ i) =
    1 + 2 * b + 3 * b ^ 2 + 5 * b ^ 3 + 6 * b ^ 4 + 7 * b ^ 5 + 10 * b ^ 6 + 11 * b ^ 7 := by
  have h1 : ∀ n, (∑ i ∈ Finset.range (n + 1), coeff i * b ^ i) =
      (∑ i ∈ Finset.range n, coeff i * b ^ i) + coeff n * b ^ n :=
    Finset.sum_range_succ (fun i => coeff i * b ^ i)
  rw [congrArg Finset.range (show (8 : ℕ) = 7 + 1 from rfl), h1 7, poly_7 b, coeff_7]

private lemma poly_9 (b : ℕ) : (∑ i ∈ Finset.range 9, coeff i * b ^ i) =
    1 + 2 * b + 3 * b ^ 2 + 5 * b ^ 3 + 6 * b ^ 4 + 7 * b ^ 5 + 10 * b ^ 6 + 11 * b ^ 7 + 13 * b ^ 8 := by
  have h1 : ∀ n, (∑ i ∈ Finset.range (n + 1), coeff i * b ^ i) =
      (∑ i ∈ Finset.range n, coeff i * b ^ i) + coeff n * b ^ n :=
    Finset.sum_range_succ (fun i => coeff i * b ^ i)
  rw [congrArg Finset.range (show (9 : ℕ) = 8 + 1 from rfl), h1 8, poly_8 b, coeff_8]

private lemma small_7 : ∃ b ∈ primeBases 7, b ≤ (7 + 3) * (7 + 4) := by
  have p1451 : (1451 : ℕ).Prime :=
    prime_of_lucas_small 1451 2 [2, 5, 5, 29] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p37501 : (37501 : ℕ).Prime :=
    prime_of_lucas_small 37501 2 [2, 2, 3, 5, 5, 5, 5, 5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨70, ?_, by decide +kernel⟩
  change coeff (7 - 1) < 70 ∧ (∑ i ∈ Finset.range 7, coeff i * 70 ^ i).Prime
  rw [show (7 - 1 : ℕ) = 6 by decide, coeff_6]
  have hval : (∑ i ∈ Finset.range 7, coeff i * 70 ^ i) = 1188400689841 := by
    rw [poly_7 70]
    norm_num
  rw [hval]
  refine ⟨by decide +kernel, prime_of_lucas 1188400689841 22 [2, 2, 2, 2, 3, 5, 7, 13, 1451, 37501]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)⟩
  intro r hr
  have hchk : ([2, 2, 2, 2, 3, 5, 7, 13, 1451, 37501] : List ℕ).all
      (fun x => decide ((x < 20 ∧ x.Prime) ∨ x = 1451 ∨ x = 37501)) = true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp hchk r hr) with ⟨_, hrp⟩ | rfl | rfl
  · exact hrp
  · exact p1451
  · exact p37501

private lemma small_8 : ∃ b ∈ primeBases 8, b ≤ (8 + 3) * (8 + 4) := by
  have p619 : (619 : ℕ).Prime :=
    prime_of_lucas_small 619 2 [2, 3, 103] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2477 : (2477 : ℕ).Prime := by
    refine prime_of_lucas 2477 2 [2, 2, 619] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
      (by decide +kernel) (by decide +kernel)
    intro r hr
    rcases (by simpa using hr : r = 2 ∨ r = 619) with rfl | rfl
    · decide
    · exact p619
  refine ⟨20, ?_, by decide +kernel⟩
  change coeff (8 - 1) < 20 ∧ (∑ i ∈ Finset.range 8, coeff i * 20 ^ i).Prime
  rw [show (8 - 1 : ℕ) = 7 by decide, coeff_7]
  have hval : (∑ i ∈ Finset.range 8, coeff i * 20 ^ i) = 14743401241 := by
    rw [poly_8 20]
    norm_num
  rw [hval]
  refine ⟨by decide +kernel, prime_of_lucas 14743401241 11 [2, 2, 2, 3, 5, 193, 257, 2477]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)⟩
  intro r hr
  have hchk : ([2, 2, 2, 3, 5, 193, 257, 2477] : List ℕ).all
      (fun x => decide ((x < 260 ∧ x.Prime) ∨ x = 2477)) = true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp hchk r hr) with ⟨_, hrp⟩ | rfl
  · exact hrp
  · exact p2477

private lemma small_9 : ∃ b ∈ primeBases 9, b ≤ (9 + 3) * (9 + 4) := by
  have p941 : (941 : ℕ).Prime :=
    prime_of_lucas_small 941 2 [2, 2, 5, 47] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2081 : (2081 : ℕ).Prime :=
    prime_of_lucas_small 2081 3 [2, 2, 2, 2, 2, 5, 13] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2713 : (2713 : ℕ).Prime :=
    prime_of_lucas_small 2713 5 [2, 2, 2, 3, 113] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12487 : (12487 : ℕ).Prime := by
    refine prime_of_lucas 12487 3 [2, 3, 2081] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
      (by decide +kernel) (by decide +kernel)
    intro r hr
    rcases (by simpa using hr : r = 2 ∨ r = 3 ∨ r = 2081) with rfl | rfl | rfl
    · decide
    · decide
    · exact p2081
  refine ⟨62, ?_, by decide +kernel⟩
  change coeff (9 - 1) < 62 ∧ (∑ i ∈ Finset.range 9, coeff i * 62 ^ i).Prime
  rw [show (9 - 1 : ℕ) = 8 by decide, coeff_8]
  have hval : (∑ i ∈ Finset.range 9, coeff i * 62 ^ i) = 2877733638418913 := by
    rw [poly_9 62]
    norm_num
  rw [hval]
  refine ⟨by decide +kernel, prime_of_lucas 2877733638418913 3 [2, 2, 2, 2, 2, 7, 13, 31, 941, 2713, 12487]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)⟩
  intro r hr
  have hchk : ([2, 2, 2, 2, 2, 7, 13, 31, 941, 2713, 12487] : List ℕ).all
      (fun x => decide ((x < 40 ∧ x.Prime) ∨ x = 941 ∨ x = 2713 ∨ x = 12487)) = true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp hchk r hr) with ⟨_, hrp⟩ | rfl | rfl | rfl
  · exact hrp
  · exact p941
  · exact p2713
  · exact p12487

private lemma small_7_to_9 (n : ℕ) (hn7 : 7 ≤ n) (hn9 : n ≤ 9) :
    ∃ b ∈ primeBases n, b ≤ (n + 3) * (n + 4) := by
  interval_cases n
  · exact small_7
  · exact small_8
  · exact small_9

private lemma poly_gt_three {n b : ℕ} (hn : 3 ≤ n) (hb : 1 ≤ b) :
    3 < ∑ i ∈ Finset.range n, coeff i * b ^ i := by
  have h012 : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum3 : (∑ i ∈ ({0, 1, 2} : Finset ℕ), coeff i * b ^ i) ≤
      ∑ i ∈ Finset.range n, coeff i * b ^ i :=
    Finset.sum_le_sum_of_subset h012
  have h012_val : (∑ i ∈ ({0, 1, 2} : Finset ℕ), coeff i * b ^ i) = 1 + 2 * b + 3 * b ^ 2 := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [coeff_0, coeff_1, coeff_2]
    ring
  have hb2 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb
  omega

private lemma even_base_of_even_sum {n b : ℕ} (hn : 3 ≤ n)
    (heven_sum : 2 ∣ ∑ i ∈ Finset.range n, coeff i) (hb : b ∈ primeBases n) :
    2 ∣ b := by
  rcases hb with ⟨hgt, hpr⟩
  have hb1 : 1 ≤ b := by omega
  have hgt3 : 3 < ∑ i ∈ Finset.range n, coeff i * b ^ i := poly_gt_three hn hb1
  by_contra hnb
  have hb_mod : b % 2 = 1 := by omega
  have hbz : (b : ZMod 2) = 1 := by
    have := ZMod.natCast_eq_zero_iff (b - 1) 2
    have hsub : 2 ∣ b - 1 := by omega
    have h0 : ((b - 1 : ℕ) : ZMod 2) = 0 := this.mpr hsub
    have hb1' : 1 ≤ b := hb1
    push_cast [hb1'] at h0
    exact eq_of_sub_eq_zero h0
  have hz_poly : ((∑ i ∈ Finset.range n, coeff i * b ^ i : ℕ) : ZMod 2) = 0 := by
    push_cast
    simp only [hbz, one_pow, mul_one]
    rw [← Nat.cast_sum]
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr heven_sum
  have hdvd2 : 2 ∣ ∑ i ∈ Finset.range n, coeff i * b ^ i :=
    (ZMod.natCast_eq_zero_iff _ 2).mp hz_poly
  have h2 := (hpr.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp hdvd2
  omega

end Helpers

def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 14 → ∃ b ∈ primeBases n, b ≤ (n + 3) * (n + 4)

def H2 : Prop :=
  ∀ n : ℕ, 15 ≤ n → n ≤ 30 → ∃ b ∈ primeBases n, b ≤ (n + 3) * (n + 4)

def H3 : Prop :=
  ∀ n : ℕ, 31 ≤ n → 2 ∣ (∑ i ∈ Finset.range n, coeff i) →
    ∃ b ∈ primeBases n, 2 ∣ b ∧ b ≤ (n + 3) * (n + 4)

def H4 : Prop :=
  ∀ n : ℕ, 31 ≤ n → ¬ 2 ∣ (∑ i ∈ Finset.range n, coeff i) →
    ∃ b ∈ primeBases n, b ≤ (n + 3) * (n + 4)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a005117_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  by_cases hn9 : n ≤ 9
  · exact small_7_to_9 n hn hn9
  · by_cases hn14 : n ≤ 14
    · exact h1 n (by omega) hn14
    · by_cases hn30 : n ≤ 30
      · exact h2 n (by omega) hn30
      · have hn31 : 31 ≤ n := by omega
        by_cases heven : 2 ∣ ∑ i ∈ Finset.range n, coeff i
        · obtain ⟨b, hb, _, hbd⟩ := h3 n hn31 heven
          exact ⟨b, hb, hbd⟩
        · exact h4 n hn31 heven

end OMA.R_oeis_a005117_R1_H2_R1
