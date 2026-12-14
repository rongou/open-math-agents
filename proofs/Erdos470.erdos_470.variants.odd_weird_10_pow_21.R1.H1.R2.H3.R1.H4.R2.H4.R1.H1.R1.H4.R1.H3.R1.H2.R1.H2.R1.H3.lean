import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1


-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3
-- Credit: @jaykobdetar
-- This leaf of Fang’s known finite bound (arXiv:2207.12906) follows by
-- bounding the abundancy index strictly below 2.

open ArithmeticFunction

private theorem sigma_bound (p e a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hap : a ≤ p) :
    sigma 1 (p ^ e) * (a - 1) ≤ p ^ e * a := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hg := geom_sum_mul_of_one_le hp1 (e + 1)
  rw [← sigma_one_apply_prime_pow hp] at hg
  have hx : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
    have hpos : 0 < p ^ (e + 1) := Nat.pow_pos hp.pos
    omega
  have hh : p ^ e ≤ sigma 1 (p ^ e) := by
    rw [sigma_one_apply_prime_pow hp]
    exact Finset.single_le_sum (f := fun k : ℕ => p ^ k) (fun _ _ => Nat.zero_le _) (by simp)
  have hmul := Nat.mul_le_mul_right (p - a) hh
  have hp' : p - 1 = (a - 1) + (p - a) := by omega
  have hpa : p = a + (p - a) := by omega
  rw [hp', Nat.mul_add, pow_succ] at hx
  have hsplit : p ^ e * p = p ^ e * a + p ^ e * (p - a) := by
    calc
      p ^ e * p = p ^ e * (a + (p-a)) := congrArg (p ^ e * ·) hpa
      _ = _ := Nat.mul_add ..
  omega

private theorem sigma_list (l : List (ℕ × ℕ)) (hp : ∀ x ∈ l, x.1.Prime)
    (hs : l.Pairwise (fun x y => x.1 < y.1)) :
    sigma 1 ((l.map fun x => x.1 ^ x.2).prod) = (l.map fun x => sigma 1 (x.1 ^ x.2)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    have hcop : (a.1 ^ a.2).Coprime (l.map fun x => x.1 ^ x.2).prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hab := (List.pairwise_cons.mp hs).1 b hb
      have hcop' : a.1.Coprime b.1 :=
        (Nat.coprime_primes (hp a (by simp)) (hp b (by simp [hb]))).mpr hab.ne
      exact (hcop'.pow_left _).pow_right _
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      ih (fun x hx => hp x (List.mem_cons_of_mem a hx)) (List.pairwise_cons.mp hs).2]

private theorem prime_gap {p : ℕ} (hp : p.Prime) (h : 621 ≤ p) : 631 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem bound_mul {s t a b c d n m : ℕ}
    (h₁ : s * a ≤ n * b) (h₂ : t * c ≤ m * d) :
    (s * t) * (a * c) ≤ (n * m) * (b * d) := by
  calc
    (s * t) * (a * c) = (s * a) * (t * c) := by ac_rfl
    _ ≤ (n * b) * (m * d) := Nat.mul_le_mul h₁ h₂
    _ = (n * m) * (b * d) := by ac_rfl

private theorem odd_core (xs ys : List (ℕ × ℕ))
    (h : List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 2, true), (5, 1, true), (7, 1, true)] xs)
    (ht : ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) 615)
    (hl : ys.length = 6)
    (hp : ∀ x ∈ xs ++ ys, x.1.Prime)
    (hs : (xs ++ ys).Pairwise fun x y => x.1 < y.1) :
    sigma 1 (((xs ++ ys).map fun (p,e) => p^e).prod) <
      2 * (((xs ++ ys).map fun (p,e) => p^e).prod) := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, xs = [a,b,c] := by
    cases h with
    | cons _ h =>
      cases h with
      | cons _ h =>
        cases h with
        | cons _ h =>
          cases h
          exact ⟨_, _, _, rfl⟩
  have habc : a = (3,2) ∧ b = (5,1) ∧ c = (7,1) := by
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true, true_implies] at h
    exact ⟨Prod.ext h.1.2.1.symm h.1.2.2.2.symm,
      Prod.ext h.2.1.2.1.symm h.2.1.2.2.2.symm,
      Prod.ext h.2.2.2.1.symm h.2.2.2.2.2.symm⟩
  rcases habc with ⟨rfl,rfl,rfl⟩
  obtain ⟨a,b,c,d,e,f,rfl⟩ : ∃ a b c d e f, ys = [a,b,c,d,e,f] := by
    rcases ys with _ | ⟨x0,ys⟩
    · simp at hl
    ·
      rcases ys with _ | ⟨x1,ys⟩
      · simp at hl
      ·
        rcases ys with _ | ⟨x2,ys⟩
        · simp at hl
        ·
          rcases ys with _ | ⟨x3,ys⟩
          · simp at hl
          ·
            rcases ys with _ | ⟨x4,ys⟩
            · simp at hl
            ·
              rcases ys with _ | ⟨x5,ys⟩
              · simp at hl
              ·
                rcases ys with _ | ⟨x,ys⟩
                · exact ⟨_,_,_,_,_,_,rfl⟩
                · simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨ha, _, hpa, _, _, hb, _, hpb, _, _, hc, _, hpc, _, _,
      hd, _, hpd, _, _, he, _, hpe, _, _, hf, _, hpf, _, _, _⟩
  have ha' : 617 ≤ a.1 := by
    by_contra! hh
    generalize hz : a.1 = t at *
    interval_cases t <;> norm_num at hpa
  have hc' : 631 ≤ c.1 := prime_gap hpc (by omega)
  have hA := sigma_bound a.1 a.2 615 hpa (by decide) ha
  have hB := sigma_bound b.1 b.2 617 hpb (by decide) (by omega)
  have hC := sigma_bound c.1 c.2 631 hpc (by decide) hc'
  have hD := sigma_bound d.1 d.2 633 hpd (by decide) (by omega)
  have hE := sigma_bound e.1 e.2 635 hpe (by decide) (by omega)
  have hF := sigma_bound f.1 f.2 637 hpf (by decide) (by omega)
  let n := (3 ^ 2 * 5 ^ 1 * 7 ^ 1) * (a.1 ^ a.2 * (b.1 ^ b.2 * (c.1 ^ c.2 *
      (d.1 ^ d.2 * (e.1 ^ e.2 * f.1 ^ f.2)))))
  let S := sigma 1 (3 ^ 2) * sigma 1 (5 ^ 1) * sigma 1 (7 ^ 1) *
    (sigma 1 (a.1 ^ a.2) * (sigma 1 (b.1 ^ b.2) * (sigma 1 (c.1 ^ c.2) *
      (sigma 1 (d.1 ^ d.2) * (sigma 1 (e.1 ^ e.2) * sigma 1 (f.1 ^ f.2))))))
  have hpref : sigma 1 (3 ^ 2) * sigma 1 (5 ^ 1) * sigma 1 (7 ^ 1) * 315 ≤ 315 * 624 := by
    rw [sigma_one_apply_prime_pow (p := 3) (by decide),
      sigma_one_apply_prime_pow (p := 5) (by decide),
      sigma_one_apply_prime_pow (p := 7) (by decide)]
    decide
  have hz := bound_mul hpref (bound_mul hA (bound_mul hB (bound_mul hC
    (bound_mul hD (bound_mul hE hF)))))
  change S * 19127739053151590400 ≤ n * 38255254574671789200 at hz
  have hn : 0 < n := by
    dsimp [n]
    exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos hpa.pos) (Nat.mul_pos
      (Nat.pow_pos hpb.pos) (Nat.mul_pos (Nat.pow_pos hpc.pos) (Nat.mul_pos
      (Nat.pow_pos hpd.pos) (Nat.mul_pos (Nat.pow_pos hpe.pos) (Nat.pow_pos hpf.pos))))))
  have hS : S < 2 * n := by
    by_contra! hh
    have hmul := Nat.mul_le_mul_right 19127739053151590400 hh
    omega
  rw [sigma_list _ hp hs]
  simpa only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, S, n, mul_assoc] using hS

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro xs ys h hpair _n _ hweird _
  have hbound := odd_core xs ys h.1 h.2.1 h.2.2 hpair.1 hpair.2
  have habund := Nat.abundant_iff_sum_divisors.mp hweird.1
  rw [← sigma_one_apply] at habund
  exact (not_lt_of_ge hbound.le) habund
