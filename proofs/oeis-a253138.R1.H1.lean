import OMAReductions.R_oeis_a253138_R1

-- Credit: @Falcury. Trial division certifies primality; thirty triples supply the two products.
namespace SemiCertificate

private def scan (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if Nat.blt p (d*d) then true
    else if Nat.beq (p % d) 0 then false else scan p fuel (d+1)

private theorem scan_spec (p fuel d : ℕ) : scan p fuel d = true ↔
    ∀ m, d ≤ m → m < d + fuel → m*m ≤ p → ¬ m ∣ p := by
  induction fuel generalizing d with
  | zero => simp [scan]; omega
  | succ fuel ih =>
    simp only [scan, Nat.blt_eq, Nat.beq_eq]
    by_cases h : p < d*d
    · simp only [if_pos h, true_iff]
      intro m hdm _ hm
      have := Nat.mul_le_mul hdm hdm
      omega
    · simp only [if_neg h]
      by_cases hd : p % d = 0
      · simp only [if_pos hd, Bool.false_eq_true, false_iff]
        intro hall
        exact hall d le_rfl (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hd)
      · rw [if_neg hd, ih]
        constructor
        · intro tail m hm hb hsq
          rcases eq_or_lt_of_le hm with rfl | hlt
          · exact fun hz => hd (Nat.mod_eq_zero_of_dvd hz)
          · exact tail m hlt (by omega) hsq
        · intro hall m hm hb hsq
          exact hall m (by omega) (by omega) hsq

private def primeB (p : ℕ) : Bool := Nat.ble 2 p && scan p p 2

private theorem primeB_spec (p : ℕ) : primeB p = true ↔ p.Prime := by
  rw [primeB, Bool.and_eq_true, Nat.ble_eq, scan_spec, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp, fun m hm hroot => h m hm ?_ (Nat.le_sqrt.mp hroot)⟩
    have := Nat.sqrt_le_self p
    omega
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun m hm _ hsq => h m hm (Nat.le_sqrt.mpr hsq)⟩

private def triples : List (ℕ × ℕ × ℕ) :=
  [(5,7,3), (5,11,3), (5,5,3), (5,13,3), (5,17,3), (5,19,3), (5,101,3), (5,37,3),
   (5,53,3), (5,31,3), (5,41,3), (5,43,3), (5,47,3), (7,29,3), (5,23,3), (5,61,3),
   (11,11,3), (2,2,2), (5,59,3), (5,67,3), (3,7,5), (3,29,5), (7,31,3), (7,71,3),
   (5,89,3), (13,17,3), (7,43,3), (3,97,7), (3,3,5), (3,29,7)]

private def represents (p : ℕ) (u : ℕ × ℕ × ℕ) : Bool :=
  let s := u.1 * u.2.1
  let t := 2*p - s
  Nat.blt s p && Nat.beq (t % u.2.2) 0 && primeB (t / u.2.2)

private theorem triples_prime : ∀ u ∈ triples,
    primeB u.1 = true ∧ primeB u.2.1 = true ∧ primeB u.2.2 = true := by decide +kernel

private def row (p : ℕ) : Bool :=
  Nat.blt p 13 || !primeB p || triples.any (represents p)


private def countBlock (k : ℕ) : ℕ := Nat.count (fun j => primeB (128*k+j) = true) 128

private theorem represented {p : ℕ} (h : triples.any (represents p) = true) :
    ∃ s t : ℕ, s < t ∧ OMA.S_oeis_a253138.IsSemiprime s ∧
      OMA.S_oeis_a253138.IsSemiprime t ∧ s+t = 2*p := by
  obtain ⟨⟨a,b,c⟩, hmem, h⟩ := List.any_eq_true.mp h
  have ⟨ha,hb,hc⟩ := triples_prime _ hmem
  simp only [represents, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨hlt,hd⟩,hq⟩ := h
  let t := 2*p - a*b
  have hdiv : c ∣ t := Nat.dvd_of_mod_eq_zero hd
  have prod : t / c * c = t := Nat.div_mul_cancel hdiv
  have semi {x y : ℕ} (hx : primeB x = true) (hy : primeB y = true) :
      OMA.S_oeis_a253138.IsSemiprime (x*y) := by
    have px := (primeB_spec _).mp hx
    have py := (primeB_spec _).mp hy
    rw [OMA.S_oeis_a253138.IsSemiprime, ArithmeticFunction.cardFactors_mul px.ne_zero py.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime px, ArithmeticFunction.cardFactors_apply_prime py]
  refine ⟨a*b,t,?_,semi ha hb,?_,?_⟩
  · dsimp [t]; omega
  · rw [← prod]; exact semi hq hc
  · dsimp [t]; omega

private theorem countBlock_spec (k : ℕ) : Nat.count Nat.Prime (128*(k+1)) =
    Nat.count Nat.Prime (128*k) + countBlock k := by
  rw [Nat.mul_add, Nat.mul_one, Nat.count_add]
  congr 1
  unfold countBlock
  congr 1
  ext j
  exact (primeB_spec _).symm

-- Count primes in short blocks to keep each list small during kernel reduction.
private def counted : ℕ → ℕ
  | 0 => 0
  | k+1 => counted k + countBlock k

private theorem counts (k : ℕ) : Nat.count Nat.Prime (128*k) = counted k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [countBlock_spec, ih, counted]

private theorem count_at_bound : counted 215 = 3005 := by decide +kernel

private theorem rows_checked : ∀ k : Fin 215,
    (List.range 128).all (fun j => row (128*k.val+j)) = true := by decide +kernel

end SemiCertificate

open SemiCertificate in
theorem OMA.solution : OMA.R_oeis_a253138_R1.H1 := by
  intro n hn hmax
  let p := Nat.nth Nat.Prime (n-1)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have pmin : 13 ≤ p := by
    have he : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
    exact he ▸ ((Nat.nth_monotone Nat.infinite_setOfPred_prime) (show 5 ≤ n-1 by omega))
  have hc := counts 215
  rw [count_at_bound] at hc
  change Nat.count Nat.Prime 27520 = 3005 at hc
  have pmax : p < 27520 := Nat.nth_lt_of_lt_count (by omega)
  have hb := rows_checked ⟨p/128, by omega⟩
  have hr := List.all_eq_true.mp hb (p%128) (List.mem_range.mpr (by omega))
  have hid : 128*(p/128)+p%128 = p := by omega
  rw [hid] at hr
  have hsmall : Nat.blt p 13 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Nat.blt_eq] at h
    omega
  apply represented (p := p)
  simpa [row, hsmall, (primeB_spec p).mpr hp] using hr
