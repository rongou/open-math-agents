import OMAStatements.S_oeis_a180481

-- Credit: @LudovicTuncay
open Finset Polynomial OMA.S_oeis_a180481

namespace OMA.R_oeis_a180481_R2

/-- For fixed prime `p`, arbitrarily large prime partners simultaneously avoid every prime divisor
at most `B` in all four entries. Dirichlet supplies a prime in the residue class `p` modulo the
product of the small primes other than `p`. -/
theorem sieved_prime_values (p B T : ℕ) (hp : p.Prime) :
    ∃ q : ℕ, T < q ∧ p < q ∧ q.Prime ∧ ∀ r : ℕ, r.Prime → r ≤ B →
      (¬ r ∣ p*(q-p)+q) ∧ (¬ r ∣ p*(q-p)-q) ∧ (¬ r ∣ q*(q-p)+p) ∧ (¬ r ∣ q*(q-p)-p) := by
  classical
  let S := (Finset.range (B+1)).filter (fun r => r.Prime ∧ r ≠ p)
  let M := ∏ r ∈ S, r
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr => (Finset.mem_filter.mp hr).2.1.ne_zero
  have hcop : p.Coprime M := Nat.coprime_prod_right_iff.mpr fun r hr => by
    obtain ⟨_,hr,hrp⟩ := Finset.mem_filter.mp hr
    exact hp.coprime_iff_not_dvd.mpr fun hd => hrp ((Nat.dvd_prime hr).mp hd |>.resolve_left hp.ne_one).symm
  obtain ⟨q,hlarge,hq,hres⟩ := Nat.forall_exists_prime_gt_and_modEq (T+B+2*p) hM hcop
  have hpq : p < q := by omega
  have hlow₁ : q ≤ p*(q-p) := (show q ≤ 2*(q-p) by omega).trans (Nat.mul_le_mul_right _ hp.two_le)
  have hlow₂ : p ≤ q*(q-p) := hpq.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨q, by omega, hpq, hq, ?_⟩
  intro r hr hrB
  let : Fact r.Prime := ⟨hr⟩
  simp only [← ZMod.natCast_eq_zero_iff _ r, Nat.cast_add, Nat.cast_sub hlow₁, Nat.cast_sub hlow₂,
    Nat.cast_mul, Nat.cast_sub hpq.le]
  by_cases he : r=p
  · subst r
    have hqn : (q : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => hpq.ne ((Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one)
    simp [hqn]
  · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr, he⟩
    have hrM : r ∣ M := Finset.dvd_prod_of_mem _ hrS
    have hh : (q : ZMod r) = p := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.of_dvd hrM hres)
    have hpn : (p : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => he ((Nat.dvd_prime hp).mp hd |>.resolve_left hr.ne_one)
    simp [hh,hpn]

open Polynomial

theorem irreducible_first : Irreducible (X : ℤ[X]) := irreducible_X

theorem irreducible_linear_plus (p : ℕ) :
    Irreducible (C ((p:ℤ)+1)*X - C ((p:ℤ)^2)) := by
  rw [sub_eq_add_neg, ← map_neg]
  apply irreducible_C_mul_X_add_C (by positivity)
  exact (show IsCoprime ((p:ℤ)+1) (-((p:ℤ)^2)) from ⟨1-(p:ℤ),-1, by ring⟩).isRelPrime

theorem irreducible_linear_minus (p : ℕ) (hp : p.Prime) :
    Irreducible (C ((p:ℤ)-1)*X - C ((p:ℤ)^2)) := by
  rw [sub_eq_add_neg, ← map_neg]
  apply irreducible_C_mul_X_add_C (by have := hp.two_le; omega)
  exact (show IsCoprime ((p:ℤ)-1) (-((p:ℤ)^2)) from ⟨-(p:ℤ)-1,-1, by ring⟩).isRelPrime

theorem quadratic_eisenstein (p : ℕ) (hp : p.Prime) (d : ℤ)
    (hd : (p:ℤ) ∣ d) (hd2 : ¬(p:ℤ)^2 ∣ d) :
    Irreducible (X^2 - C (p:ℤ)*X + C d : ℤ[X]) := by
  let f : ℤ[X] := X^2 - C (p:ℤ)*X + C d
  have hdeg : f.natDegree = 2 := by
    simpa [f,sub_eq_add_neg] using
      (natDegree_quadratic (a := (1:ℤ)) (b := -(p:ℤ)) (c := d) one_ne_zero)
  have hc : f.Monic := by
    change f.coeff f.natDegree = 1
    rw [hdeg]
    simp only [f, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  have hf : f.IsEisensteinAt I := by
    apply hc.isEisensteinAt_of_mem_of_notMem hI.ne_top
    · intro n hn
      rw [hdeg] at hn
      change f.coeff n ∈ Ideal.span {(p:ℤ)}
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> simp only [f, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num [hd]
    · change f.coeff 0 ∉ Ideal.span {(p:ℤ)} ^ 2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simpa [f] using hd2
  exact hf.irreducible hI hc.isPrimitive (by omega)

theorem irreducible_quadratic_plus (p : ℕ) (hp : p.Prime) :
    Irreducible (X^2 - C (p:ℤ)*X + C (p:ℤ) : ℤ[X]) := by
  apply quadratic_eisenstein p hp _ dvd_rfl
  intro hd
  have h := Int.le_of_dvd (show 0 < (p:ℤ) by exact_mod_cast hp.pos) hd
  have h2 : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  nlinarith

theorem irreducible_quadratic_minus (p : ℕ) (hp : p.Prime) :
    Irreducible (X^2 - C (p:ℤ)*X - C (p:ℤ) : ℤ[X]) := by
  rw [sub_eq_add_neg (X^2 - C (p:ℤ)*X), ← map_neg]
  apply quadratic_eisenstein p hp _ (by simp)
  intro hd
  have hd' : (p:ℤ)^2 ∣ p := by simpa using hd
  have h := Int.le_of_dvd (show 0 < (p:ℤ) by exact_mod_cast hp.pos) hd'
  have h2 : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  nlinarith

/-- For every prime modulus, one residue avoids all five congruences, including the small primes. -/
theorem exists_admissible_residue {r : ℕ} [Fact r.Prime] (p : ZMod r) :
    ∃ x : ZMod r, x * (p*(x-p)+x) * (p*(x-p)-x) * (x*(x-p)+p) * (x*(x-p)-p) ≠ 0 := by
  by_cases hp : p = 0
  · exact ⟨1, by simp [hp]⟩
  · exact ⟨p, by simp [hp]⟩

/-- At most seven residue classes modulo any prime can divide the product of the five candidates. -/
theorem forbidden_residue_count {r : ℕ} [Fact r.Prime] (p : ZMod r) :
    (univ.filter fun x : ZMod r =>
      x * (p*(x-p)+x) * (p*(x-p)-x) * (x*(x-p)+p) * (x*(x-p)-p) = 0).card ≤ 7 := by
  classical
  let F : (ZMod r)[X] := X * (C p*(X-C p)+X) * (C p*(X-C p)-X) *
    (X*(X-C p)+C p) * (X*(X-C p)-C p)
  have he (x : ZMod r) : F.eval x =
      x * (p*(x-p)+x) * (p*(x-p)-x) * (x*(x-p)+p) * (x*(x-p)-p) := by simp [F]
  have hn : F ≠ 0 := by
    obtain ⟨x,hx⟩ := exists_admissible_residue p
    intro hzero
    exact hx (by rw [← he, hzero, eval_zero])
  have hdeg : F.natDegree ≤ 7 := by dsimp [F]; compute_degree
  apply le_trans (Polynomial.card_le_degree_of_subset_roots (p := F) ?_) hdeg
  intro x hx
  rw [mem_roots hn, IsRoot, he]
  exact (mem_filter.mp hx).2

/-- The number of admissible residues is at least `r-7` and is always positive. -/
theorem admissible_residue_count {r : ℕ} [Fact r.Prime] (p : ZMod r) :
    max 1 (r-7) ≤ (univ.filter fun x : ZMod r =>
      x * (p*(x-p)+x) * (p*(x-p)-x) * (x*(x-p)+p) * (x*(x-p)-p) ≠ 0).card := by
  let bad (x : ZMod r) := x * (p*(x-p)+x) * (p*(x-p)-x) * (x*(x-p)+p) * (x*(x-p)-p) = 0
  change max 1 (r-7) ≤ (univ.filter fun x => ¬bad x).card
  have hbound : (univ.filter bad).card ≤ 7 := forbidden_residue_count p
  have hsum := card_filter_add_card_filter_not (s := univ) bad
  rw [card_univ, ZMod.card] at hsum
  obtain ⟨x,hx⟩ := exists_admissible_residue p
  have hpos : 0 < (univ.filter fun x => ¬bad x).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  omega

/-- The least factor exceeds `X`, leaving a cofactor below `4X`. A composite cofactor would
have least prime factor exceeding `X` and hence be at least `X² ≥ 4X`. -/
theorem balanced_factors {X z : ℕ} (hX : 1 < X) (hz : 1 < z) (hmax : z < 4*X^2)
    (hrough : ∀ r : ℕ, r.Prime → r ≤ X → ¬ r ∣ z) (hn : ¬z.Prime) (hlarge : 4 ≤ X) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ X < r ∧ r ≤ s ∧ s < 4*X ∧ z = r*s := by
  let r := z.minFac
  have hr : r.Prime := Nat.minFac_prime hz.ne'
  have hd : r ∣ z := Nat.minFac_dvd z
  have hrX : X < r := by by_contra! h; exact hrough r hr h hd
  obtain ⟨s, he⟩ := hd
  have hs0 : s ≠ 0 := by rintro rfl; simp [he] at hz
  have hs1 : s ≠ 1 := by rintro rfl; apply hn; simpa [he] using hr
  have hs2 : 2 ≤ s := by omega
  have hsz : s ∣ z := he ▸ dvd_mul_left s r
  have hrs : r ≤ s := Nat.minFac_le_of_dvd hs2 hsz
  have hsmall : s < 4*X := by
    by_contra! h
    have hb := Nat.mul_le_mul hrX.le h
    nlinarith only [hb,he,hmax]
  refine ⟨r,s,hr,?_,hrX,hrs,hsmall,he⟩
  by_contra hs
  have hp := Nat.minFac_prime hs1
  have ht : X < s.minFac := by
    by_contra! h
    exact hrough _ hp h ((Nat.minFac_dvd s).trans hsz)
  have hb := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hs0) hs
  have hX2 : 4*X ≤ X*X := (Nat.mul_le_mul_right_iff (Nat.zero_lt_one.trans hX)).mpr hlarge
  nlinarith only [hX,hsmall,hb,hX2,Nat.pow_le_pow_left ht.le 2]

/-- Writing `p = 2a+1`, both companions lie strictly between `(q-p+a)²` and `(q-p+a+1)²`. -/
theorem companion_nonsquare {p q z : ℕ} (hodd : Odd p) (h5 : 5 ≤ p)
    (hq : p^2+2*p+4 ≤ q) (hz : z=q*(q-p)+p ∨ z=q*(q-p)-p) (s : ℕ) : z ≠ s*s := by
  obtain ⟨a, rfl⟩ := hodd
  have hqp : 2*a+1 < q := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hqp.le
  rw [Nat.add_sub_cancel_left] at hz
  have hd : 0 < d := by omega
  have hprod : 2*a+1 ≤ (2*a+1+d)*d :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ hd)
  have hlo : (d+a)^2 < z := by
    rcases hz with rfl | rfl
    · nlinarith only [hq,h5,Nat.zero_le (a^2)]
    · have hsub := Nat.sub_add_cancel hprod
      nlinarith only [hq,h5,hsub,Nat.zero_le (a^2)]
  have hhi : z < (d+a+1)^2 := by
    rcases hz with rfl | rfl
    · nlinarith only [hq,h5,Nat.zero_le (a^2)]
    · have hsub := Nat.sub_add_cancel hprod
      nlinarith only [hq,hsub,Nat.zero_le (a^2)]
  intro he
  by_cases hs : s ≤ d+a
  · have hb := Nat.pow_le_pow_left hs 2
    nlinarith only [hb,hlo,he]
  · have hb := Nat.pow_le_pow_left (by omega : d+a+1 ≤ s) 2
    nlinarith only [hb,hhi,he]

private theorem powResidue_cast (f n a e : ℕ) (he : e < 2^f) :
    ((Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ _ => 1) (fun _ r n a e => let x := r n ((a*a)%n) (e/2); if e%2 = 0 then x else (a*x)%n)) f n a e : ZMod n) = (a : ZMod n)^e := by
  induction f generalizing a e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [this]
  | succ f ih =>
    have he' : e/2 < 2^f := by rw [pow_succ] at he; omega
    have hx := ih ((a*a)%n) (e/2) he'
    rw [ZMod.natCast_mod, Nat.cast_mul, ← pow_two (a : ZMod n), ← pow_mul] at hx
    dsimp only [Nat.rec]
    split_ifs with h
    · rw [hx, show 2*(e/2) = e by omega]
    · rw [ZMod.natCast_mod, Nat.cast_mul, hx, ← pow_succ', show 2*(e/2)+1 = e by omega]

private theorem listed_prime {l : List ℕ} (h : l.foldr (fun q r => q.Prime ∧ r) True) {q : ℕ} (hq : q ∈ l) : q.Prime := by
  induction l with
  | nil => simp at hq
  | cons a r ih =>
    rcases List.mem_cons.mp hq with rfl | hr
    · exact h.1
    · exact ih h.2 hr

private theorem lucasList (n a f : ℕ) (l : List ℕ)
    (hl : l.foldr (fun q r => q.Prime ∧ r) True) (hn : l.prod = n-1) (hf : n-1 < 2^f)
    (h₁ : (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ _ => 1) (fun _ r n a e => let x := r n ((a*a)%n) (e/2); if e%2 = 0 then x else (a*x)%n)) f n a (n-1) = 1)
    (h₂ : l.all (fun q => ((Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ _ => 1) (fun _ r n a e => let x := r n ((a*a)%n) (e/2); if e%2 = 0 then x else (a*x)%n)) f n a ((n-1)/q) % n) != 1 % n) = true) : n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · rw [← powResidue_cast f n a (n-1) hf, h₁, Nat.cast_one]
  · intro q hq hd
    rw [← hn] at hd
    obtain ⟨b,hb,hqb⟩ := hq.prime.dvd_prod_iff.mp hd
    have h := (Nat.dvd_prime (listed_prime hl hb)).mp hqb
    have he : q = b := h.resolve_left hq.ne_one
    subst b
    have htest := List.all_eq_true.mp h₂ q hb
    rw [← powResidue_cast f n a _ ((Nat.div_le_self _ _).trans_lt hf)]
    intro ht
    have hh := congrArg ZMod.val ht
    rw [ZMod.val_natCast, ← Nat.cast_one (R := ZMod n), ZMod.val_natCast] at hh
    simp [hh] at htest



private theorem cert_2 : Nat.Prime 2 := by norm_num

private theorem cert_3 : Nat.Prime 3 := by norm_num

private theorem cert_5 : Nat.Prime 5 := by norm_num

private theorem cert_7 : Nat.Prime 7 := by norm_num

private theorem cert_11 : Nat.Prime 11 := by norm_num

private theorem cert_13 : Nat.Prime 13 := by norm_num

private theorem cert_17 : Nat.Prime 17 := by norm_num

private theorem cert_19 : Nat.Prime 19 := by norm_num

private theorem cert_23 : Nat.Prime 23 := by norm_num

private theorem cert_29 : Nat.Prime 29 := by norm_num

private theorem cert_31 : Nat.Prime 31 := by norm_num

private theorem cert_37 : Nat.Prime 37 := by norm_num

private theorem cert_41 : Nat.Prime 41 := by norm_num

private theorem cert_43 : Nat.Prime 43 := by norm_num

private theorem cert_47 : Nat.Prime 47 := by norm_num

private theorem cert_53 : Nat.Prime 53 := by norm_num

private theorem cert_59 : Nat.Prime 59 := by norm_num

private theorem cert_61 : Nat.Prime 61 := by norm_num

private theorem cert_67 : Nat.Prime 67 := by norm_num

private theorem cert_71 : Nat.Prime 71 := by norm_num

private theorem cert_73 : Nat.Prime 73 := by norm_num

private theorem cert_79 : Nat.Prime 79 := by norm_num

private theorem cert_83 : Nat.Prime 83 := by norm_num

private theorem cert_89 : Nat.Prime 89 := by norm_num

private theorem cert_97 : Nat.Prime 97 := by norm_num

private theorem cert_101 : Nat.Prime 101 := by norm_num

private theorem cert_103 : Nat.Prime 103 := by norm_num

private theorem cert_107 : Nat.Prime 107 := by norm_num

private theorem cert_109 : Nat.Prime 109 := by norm_num

private theorem cert_113 : Nat.Prime 113 := by norm_num

private theorem cert_127 : Nat.Prime 127 := by norm_num

private theorem cert_131 : Nat.Prime 131 := by norm_num

private theorem cert_137 : Nat.Prime 137 := by norm_num

private theorem cert_139 : Nat.Prime 139 := by norm_num

private theorem cert_149 : Nat.Prime 149 := by norm_num

private theorem cert_151 : Nat.Prime 151 := by norm_num

private theorem cert_157 : Nat.Prime 157 := by norm_num

private theorem cert_163 : Nat.Prime 163 := by norm_num

private theorem cert_167 : Nat.Prime 167 := by norm_num

private theorem cert_173 : Nat.Prime 173 := by norm_num

private theorem cert_191 : Nat.Prime 191 := by norm_num

private theorem cert_197 : Nat.Prime 197 := by norm_num

private theorem cert_199 : Nat.Prime 199 := by norm_num

private theorem cert_211 : Nat.Prime 211 := by norm_num

private theorem cert_223 : Nat.Prime 223 := by norm_num

private theorem cert_227 : Nat.Prime 227 := by norm_num

private theorem cert_229 : Nat.Prime 229 := by norm_num

private theorem cert_233 : Nat.Prime 233 := by norm_num

private theorem cert_239 : Nat.Prime 239 := by norm_num

private theorem cert_241 : Nat.Prime 241 := by norm_num

private theorem cert_271 : Nat.Prime 271 := by norm_num

private theorem cert_277 : Nat.Prime 277 := by norm_num

private theorem cert_281 : Nat.Prime 281 := by norm_num

private theorem cert_283 : Nat.Prime 283 := by norm_num

private theorem cert_293 : Nat.Prime 293 := by norm_num

private theorem cert_307 : Nat.Prime 307 := by norm_num

private theorem cert_311 : Nat.Prime 311 := by norm_num

private theorem cert_313 : Nat.Prime 313 := by norm_num

private theorem cert_317 : Nat.Prime 317 := by norm_num

private theorem cert_331 : Nat.Prime 331 := by norm_num

private theorem cert_337 : Nat.Prime 337 := by norm_num

private theorem cert_347 : Nat.Prime 347 := by norm_num

private theorem cert_349 : Nat.Prime 349 := by norm_num

private theorem cert_353 : Nat.Prime 353 := by norm_num

private theorem cert_359 : Nat.Prime 359 := by norm_num

private theorem cert_373 : Nat.Prime 373 := by norm_num

private theorem cert_379 : Nat.Prime 379 := by norm_num

private theorem cert_383 : Nat.Prime 383 := by norm_num

private theorem cert_389 : Nat.Prime 389 := by norm_num

private theorem cert_397 : Nat.Prime 397 := by norm_num

private theorem cert_419 : Nat.Prime 419 := by norm_num

private theorem cert_421 : Nat.Prime 421 := by norm_num

private theorem cert_431 : Nat.Prime 431 := by norm_num

private theorem cert_439 : Nat.Prime 439 := by norm_num

private theorem cert_443 : Nat.Prime 443 := by norm_num

private theorem cert_457 : Nat.Prime 457 := by norm_num

private theorem cert_461 : Nat.Prime 461 := by norm_num

private theorem cert_463 : Nat.Prime 463 := by norm_num

private theorem cert_467 : Nat.Prime 467 := by norm_num

private theorem cert_487 : Nat.Prime 487 := by norm_num

private theorem cert_509 : Nat.Prime 509 := by norm_num

private theorem cert_521 : Nat.Prime 521 := by norm_num

private theorem cert_523 : Nat.Prime 523 := by norm_num

private theorem cert_547 : Nat.Prime 547 := by norm_num

private theorem cert_571 : Nat.Prime 571 := by norm_num

private theorem cert_587 : Nat.Prime 587 := by norm_num

private theorem cert_593 : Nat.Prime 593 := by norm_num

private theorem cert_641 : Nat.Prime 641 := by norm_num

private theorem cert_647 : Nat.Prime 647 := by norm_num

private theorem cert_673 : Nat.Prime 673 := by norm_num

private theorem cert_677 : Nat.Prime 677 := by norm_num

private theorem cert_701 : Nat.Prime 701 := by norm_num

private theorem cert_709 : Nat.Prime 709 := by norm_num

private theorem cert_719 : Nat.Prime 719 := by norm_num

private theorem cert_739 : Nat.Prime 739 := by norm_num

private theorem cert_797 : Nat.Prime 797 := by norm_num

private theorem cert_811 : Nat.Prime 811 := by norm_num

private theorem cert_821 : Nat.Prime 821 := by norm_num

private theorem cert_823 : Nat.Prime 823 := by norm_num

private theorem cert_827 : Nat.Prime 827 := by norm_num

private theorem cert_829 : Nat.Prime 829 := by norm_num

private theorem cert_839 : Nat.Prime 839 := by norm_num

private theorem cert_863 : Nat.Prime 863 := by norm_num

private theorem cert_877 : Nat.Prime 877 := by norm_num

private theorem cert_887 : Nat.Prime 887 := by norm_num

private theorem cert_907 : Nat.Prime 907 := by norm_num

private theorem cert_929 : Nat.Prime 929 := by norm_num

private theorem cert_937 : Nat.Prime 937 := by norm_num

private theorem cert_941 : Nat.Prime 941 := by norm_num

private theorem cert_947 : Nat.Prime 947 := by norm_num

private theorem cert_1019 : Nat.Prime 1019 := by norm_num

private theorem cert_1031 : Nat.Prime 1031 := by norm_num

private theorem cert_1039 : Nat.Prime 1039 := by norm_num

private theorem cert_1049 : Nat.Prime 1049 := by norm_num

private theorem cert_1063 : Nat.Prime 1063 := by norm_num

private theorem cert_1087 : Nat.Prime 1087 := by norm_num

private theorem cert_1091 : Nat.Prime 1091 := by norm_num

private theorem cert_1093 : Nat.Prime 1093 := by norm_num

private theorem cert_1109 : Nat.Prime 1109 := by norm_num

private theorem cert_1123 : Nat.Prime 1123 := by norm_num

private theorem cert_1151 : Nat.Prime 1151 := by norm_num

private theorem cert_1171 : Nat.Prime 1171 := by norm_num

private theorem cert_1181 : Nat.Prime 1181 := by norm_num

private theorem cert_1187 : Nat.Prime 1187 := by norm_num

private theorem cert_1193 : Nat.Prime 1193 := by norm_num

private theorem cert_1229 : Nat.Prime 1229 := by norm_num

private theorem cert_1283 : Nat.Prime 1283 := by norm_num

private theorem cert_1289 : Nat.Prime 1289 := by norm_num

private theorem cert_1297 : Nat.Prime 1297 := by norm_num

private theorem cert_1361 : Nat.Prime 1361 := by norm_num

private theorem cert_1399 : Nat.Prime 1399 := by norm_num

private theorem cert_1409 : Nat.Prime 1409 := by norm_num

private theorem cert_1433 : Nat.Prime 1433 := by norm_num

private theorem cert_1451 : Nat.Prime 1451 := by norm_num

private theorem cert_1483 : Nat.Prime 1483 := by norm_num

private theorem cert_1489 : Nat.Prime 1489 := by norm_num

private theorem cert_1499 : Nat.Prime 1499 := by norm_num

private theorem cert_1559 : Nat.Prime 1559 :=
  lucasList 1559 19 11 [2, 19, 41]
    ⟨cert_2, cert_19, cert_41, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1567 : Nat.Prime 1567 :=
  lucasList 1567 3 11 [2, 3, 3, 3, 29]
    ⟨cert_2, cert_3, cert_3, cert_3, cert_29, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1597 : Nat.Prime 1597 :=
  lucasList 1597 11 11 [2, 2, 3, 7, 19]
    ⟨cert_2, cert_2, cert_3, cert_7, cert_19, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1601 : Nat.Prime 1601 :=
  lucasList 1601 3 11 [2, 2, 2, 2, 2, 2, 5, 5]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_5, cert_5, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1627 : Nat.Prime 1627 :=
  lucasList 1627 3 11 [2, 3, 271]
    ⟨cert_2, cert_3, cert_271, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1699 : Nat.Prime 1699 :=
  lucasList 1699 3 11 [2, 3, 283]
    ⟨cert_2, cert_3, cert_283, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1723 : Nat.Prime 1723 :=
  lucasList 1723 3 11 [2, 3, 7, 41]
    ⟨cert_2, cert_3, cert_7, cert_41, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1777 : Nat.Prime 1777 :=
  lucasList 1777 5 11 [2, 2, 2, 2, 3, 37]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_37, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1831 : Nat.Prime 1831 :=
  lucasList 1831 3 11 [2, 3, 5, 61]
    ⟨cert_2, cert_3, cert_5, cert_61, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1867 : Nat.Prime 1867 :=
  lucasList 1867 2 11 [2, 3, 311]
    ⟨cert_2, cert_3, cert_311, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1889 : Nat.Prime 1889 :=
  lucasList 1889 3 11 [2, 2, 2, 2, 2, 59]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_59, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1913 : Nat.Prime 1913 :=
  lucasList 1913 3 11 [2, 2, 2, 239]
    ⟨cert_2, cert_2, cert_2, cert_239, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1949 : Nat.Prime 1949 :=
  lucasList 1949 2 11 [2, 2, 487]
    ⟨cert_2, cert_2, cert_487, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1973 : Nat.Prime 1973 :=
  lucasList 1973 2 11 [2, 2, 17, 29]
    ⟨cert_2, cert_2, cert_17, cert_29, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2029 : Nat.Prime 2029 :=
  lucasList 2029 2 11 [2, 2, 3, 13, 13]
    ⟨cert_2, cert_2, cert_3, cert_13, cert_13, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2069 : Nat.Prime 2069 :=
  lucasList 2069 2 12 [2, 2, 11, 47]
    ⟨cert_2, cert_2, cert_11, cert_47, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2081 : Nat.Prime 2081 :=
  lucasList 2081 3 12 [2, 2, 2, 2, 2, 5, 13]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_5, cert_13, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2099 : Nat.Prime 2099 :=
  lucasList 2099 2 12 [2, 1049]
    ⟨cert_2, cert_1049, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2141 : Nat.Prime 2141 :=
  lucasList 2141 2 12 [2, 2, 5, 107]
    ⟨cert_2, cert_2, cert_5, cert_107, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2371 : Nat.Prime 2371 :=
  lucasList 2371 2 12 [2, 3, 5, 79]
    ⟨cert_2, cert_3, cert_5, cert_79, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2437 : Nat.Prime 2437 :=
  lucasList 2437 2 12 [2, 2, 3, 7, 29]
    ⟨cert_2, cert_2, cert_3, cert_7, cert_29, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2459 : Nat.Prime 2459 :=
  lucasList 2459 2 12 [2, 1229]
    ⟨cert_2, cert_1229, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2699 : Nat.Prime 2699 :=
  lucasList 2699 2 12 [2, 19, 71]
    ⟨cert_2, cert_19, cert_71, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2707 : Nat.Prime 2707 :=
  lucasList 2707 2 12 [2, 3, 11, 41]
    ⟨cert_2, cert_3, cert_11, cert_41, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2753 : Nat.Prime 2753 :=
  lucasList 2753 3 12 [2, 2, 2, 2, 2, 2, 43]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_43, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2777 : Nat.Prime 2777 :=
  lucasList 2777 3 12 [2, 2, 2, 347]
    ⟨cert_2, cert_2, cert_2, cert_347, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2803 : Nat.Prime 2803 :=
  lucasList 2803 2 12 [2, 3, 467]
    ⟨cert_2, cert_3, cert_467, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2851 : Nat.Prime 2851 :=
  lucasList 2851 2 12 [2, 3, 5, 5, 19]
    ⟨cert_2, cert_3, cert_5, cert_5, cert_19, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2903 : Nat.Prime 2903 :=
  lucasList 2903 5 12 [2, 1451]
    ⟨cert_2, cert_1451, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2969 : Nat.Prime 2969 :=
  lucasList 2969 3 12 [2, 2, 2, 7, 53]
    ⟨cert_2, cert_2, cert_2, cert_7, cert_53, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3037 : Nat.Prime 3037 :=
  lucasList 3037 2 12 [2, 2, 3, 11, 23]
    ⟨cert_2, cert_2, cert_3, cert_11, cert_23, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3049 : Nat.Prime 3049 :=
  lucasList 3049 11 12 [2, 2, 2, 3, 127]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_127, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3109 : Nat.Prime 3109 :=
  lucasList 3109 6 12 [2, 2, 3, 7, 37]
    ⟨cert_2, cert_2, cert_3, cert_7, cert_37, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3119 : Nat.Prime 3119 :=
  lucasList 3119 7 12 [2, 1559]
    ⟨cert_2, cert_1559, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3203 : Nat.Prime 3203 :=
  lucasList 3203 2 12 [2, 1601]
    ⟨cert_2, cert_1601, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3251 : Nat.Prime 3251 :=
  lucasList 3251 6 12 [2, 5, 5, 5, 13]
    ⟨cert_2, cert_5, cert_5, cert_5, cert_13, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3319 : Nat.Prime 3319 :=
  lucasList 3319 6 12 [2, 3, 7, 79]
    ⟨cert_2, cert_3, cert_7, cert_79, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3457 : Nat.Prime 3457 :=
  lucasList 3457 7 12 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_3, cert_3, cert_3, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3499 : Nat.Prime 3499 :=
  lucasList 3499 2 12 [2, 3, 11, 53]
    ⟨cert_2, cert_3, cert_11, cert_53, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3511 : Nat.Prime 3511 :=
  lucasList 3511 7 12 [2, 3, 3, 3, 5, 13]
    ⟨cert_2, cert_3, cert_3, cert_3, cert_5, cert_13, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3539 : Nat.Prime 3539 :=
  lucasList 3539 2 12 [2, 29, 61]
    ⟨cert_2, cert_29, cert_61, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3631 : Nat.Prime 3631 :=
  lucasList 3631 15 12 [2, 3, 5, 11, 11]
    ⟨cert_2, cert_3, cert_5, cert_11, cert_11, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3761 : Nat.Prime 3761 :=
  lucasList 3761 3 12 [2, 2, 2, 2, 5, 47]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_5, cert_47, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3823 : Nat.Prime 3823 :=
  lucasList 3823 3 12 [2, 3, 7, 7, 13]
    ⟨cert_2, cert_3, cert_7, cert_7, cert_13, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3877 : Nat.Prime 3877 :=
  lucasList 3877 2 12 [2, 2, 3, 17, 19]
    ⟨cert_2, cert_2, cert_3, cert_17, cert_19, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_4001 : Nat.Prime 4001 :=
  lucasList 4001 3 12 [2, 2, 2, 2, 2, 5, 5, 5]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_5, cert_5, cert_5, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_4013 : Nat.Prime 4013 :=
  lucasList 4013 2 12 [2, 2, 17, 59]
    ⟨cert_2, cert_2, cert_17, cert_59, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_4027 : Nat.Prime 4027 :=
  lucasList 4027 3 12 [2, 3, 11, 61]
    ⟨cert_2, cert_3, cert_11, cert_61, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_4339 : Nat.Prime 4339 :=
  lucasList 4339 10 13 [2, 3, 3, 241]
    ⟨cert_2, cert_3, cert_3, cert_241, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_4967 : Nat.Prime 4967 :=
  lucasList 4967 5 13 [2, 13, 191]
    ⟨cert_2, cert_13, cert_191, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_5039 : Nat.Prime 5039 :=
  lucasList 5039 11 13 [2, 11, 229]
    ⟨cert_2, cert_11, cert_229, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_5077 : Nat.Prime 5077 :=
  lucasList 5077 2 13 [2, 2, 3, 3, 3, 47]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_3, cert_47, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_5081 : Nat.Prime 5081 :=
  lucasList 5081 3 13 [2, 2, 2, 5, 127]
    ⟨cert_2, cert_2, cert_2, cert_5, cert_127, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_5227 : Nat.Prime 5227 :=
  lucasList 5227 2 13 [2, 3, 13, 67]
    ⟨cert_2, cert_3, cert_13, cert_67, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_5507 : Nat.Prime 5507 :=
  lucasList 5507 2 13 [2, 2753]
    ⟨cert_2, cert_2753, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_5801 : Nat.Prime 5801 :=
  lucasList 5801 3 13 [2, 2, 2, 5, 5, 29]
    ⟨cert_2, cert_2, cert_2, cert_5, cert_5, cert_29, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_6067 : Nat.Prime 6067 :=
  lucasList 6067 2 13 [2, 3, 3, 337]
    ⟨cert_2, cert_3, cert_3, cert_337, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_6229 : Nat.Prime 6229 :=
  lucasList 6229 2 13 [2, 2, 3, 3, 173]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_173, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_6269 : Nat.Prime 6269 :=
  lucasList 6269 2 13 [2, 2, 1567]
    ⟨cert_2, cert_2, cert_1567, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_6271 : Nat.Prime 6271 :=
  lucasList 6271 11 13 [2, 3, 5, 11, 19]
    ⟨cert_2, cert_3, cert_5, cert_11, cert_19, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_6449 : Nat.Prime 6449 :=
  lucasList 6449 3 13 [2, 2, 2, 2, 13, 31]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_13, cert_31, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_6551 : Nat.Prime 6551 :=
  lucasList 6551 17 13 [2, 5, 5, 131]
    ⟨cert_2, cert_5, cert_5, cert_131, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_6577 : Nat.Prime 6577 :=
  lucasList 6577 5 13 [2, 2, 2, 2, 3, 137]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_137, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_6737 : Nat.Prime 6737 :=
  lucasList 6737 3 13 [2, 2, 2, 2, 421]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_421, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_6959 : Nat.Prime 6959 :=
  lucasList 6959 7 13 [2, 7, 7, 71]
    ⟨cert_2, cert_7, cert_7, cert_71, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_7109 : Nat.Prime 7109 :=
  lucasList 7109 2 13 [2, 2, 1777]
    ⟨cert_2, cert_2, cert_1777, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_7873 : Nat.Prime 7873 :=
  lucasList 7873 5 13 [2, 2, 2, 2, 2, 2, 3, 41]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_3, cert_41, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_7937 : Nat.Prime 7937 :=
  lucasList 7937 3 13 [2, 2, 2, 2, 2, 2, 2, 2, 31]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_31, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_8117 : Nat.Prime 8117 :=
  lucasList 8117 2 13 [2, 2, 2029]
    ⟨cert_2, cert_2, cert_2029, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_8171 : Nat.Prime 8171 :=
  lucasList 8171 2 13 [2, 5, 19, 43]
    ⟨cert_2, cert_5, cert_19, cert_43, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_8329 : Nat.Prime 8329 :=
  lucasList 8329 7 14 [2, 2, 2, 3, 347]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_347, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_8377 : Nat.Prime 8377 :=
  lucasList 8377 5 14 [2, 2, 2, 3, 349]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_349, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_8447 : Nat.Prime 8447 :=
  lucasList 8447 5 14 [2, 41, 103]
    ⟨cert_2, cert_41, cert_103, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_8599 : Nat.Prime 8599 :=
  lucasList 8599 3 14 [2, 3, 1433]
    ⟨cert_2, cert_3, cert_1433, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_9461 : Nat.Prime 9461 :=
  lucasList 9461 3 14 [2, 2, 5, 11, 43]
    ⟨cert_2, cert_2, cert_5, cert_11, cert_43, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_9479 : Nat.Prime 9479 :=
  lucasList 9479 7 14 [2, 7, 677]
    ⟨cert_2, cert_7, cert_677, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_9677 : Nat.Prime 9677 :=
  lucasList 9677 2 14 [2, 2, 41, 59]
    ⟨cert_2, cert_2, cert_41, cert_59, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_9923 : Nat.Prime 9923 :=
  lucasList 9923 2 14 [2, 11, 11, 41]
    ⟨cert_2, cert_11, cert_11, cert_41, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_10163 : Nat.Prime 10163 :=
  lucasList 10163 2 14 [2, 5081]
    ⟨cert_2, cert_5081, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_10321 : Nat.Prime 10321 :=
  lucasList 10321 7 14 [2, 2, 2, 2, 3, 5, 43]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_5, cert_43, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_10453 : Nat.Prime 10453 :=
  lucasList 10453 5 14 [2, 2, 3, 13, 67]
    ⟨cert_2, cert_2, cert_3, cert_13, cert_67, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_10529 : Nat.Prime 10529 :=
  lucasList 10529 3 14 [2, 2, 2, 2, 2, 7, 47]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_7, cert_47, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_10631 : Nat.Prime 10631 :=
  lucasList 10631 11 14 [2, 5, 1063]
    ⟨cert_2, cert_5, cert_1063, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_10987 : Nat.Prime 10987 :=
  lucasList 10987 2 14 [2, 3, 1831]
    ⟨cert_2, cert_3, cert_1831, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_11393 : Nat.Prime 11393 :=
  lucasList 11393 3 14 [2, 2, 2, 2, 2, 2, 2, 89]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_89, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_11467 : Nat.Prime 11467 :=
  lucasList 11467 5 14 [2, 3, 3, 7, 7, 13]
    ⟨cert_2, cert_3, cert_3, cert_7, cert_7, cert_13, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_11657 : Nat.Prime 11657 :=
  lucasList 11657 3 14 [2, 2, 2, 31, 47]
    ⟨cert_2, cert_2, cert_2, cert_31, cert_47, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_12277 : Nat.Prime 12277 :=
  lucasList 12277 2 14 [2, 2, 3, 3, 11, 31]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_11, cert_31, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_12941 : Nat.Prime 12941 :=
  lucasList 12941 2 14 [2, 2, 5, 647]
    ⟨cert_2, cert_2, cert_5, cert_647, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_14251 : Nat.Prime 14251 :=
  lucasList 14251 3 14 [2, 3, 5, 5, 5, 19]
    ⟨cert_2, cert_3, cert_5, cert_5, cert_5, cert_19, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_14419 : Nat.Prime 14419 :=
  lucasList 14419 2 14 [2, 3, 3, 3, 3, 89]
    ⟨cert_2, cert_3, cert_3, cert_3, cert_3, cert_89, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_14767 : Nat.Prime 14767 :=
  lucasList 14767 3 14 [2, 3, 23, 107]
    ⟨cert_2, cert_3, cert_23, cert_107, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_14951 : Nat.Prime 14951 :=
  lucasList 14951 19 14 [2, 5, 5, 13, 23]
    ⟨cert_2, cert_5, cert_5, cert_13, cert_23, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_15277 : Nat.Prime 15277 :=
  lucasList 15277 6 14 [2, 2, 3, 19, 67]
    ⟨cert_2, cert_2, cert_3, cert_19, cert_67, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_16421 : Nat.Prime 16421 :=
  lucasList 16421 2 15 [2, 2, 5, 821]
    ⟨cert_2, cert_2, cert_5, cert_821, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_16649 : Nat.Prime 16649 :=
  lucasList 16649 3 15 [2, 2, 2, 2081]
    ⟨cert_2, cert_2, cert_2, cert_2081, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_16657 : Nat.Prime 16657 :=
  lucasList 16657 5 15 [2, 2, 2, 2, 3, 347]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_347, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_16987 : Nat.Prime 16987 :=
  lucasList 16987 3 15 [2, 3, 19, 149]
    ⟨cert_2, cert_3, cert_19, cert_149, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_17209 : Nat.Prime 17209 :=
  lucasList 17209 14 15 [2, 2, 2, 3, 3, 239]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_3, cert_239, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_17419 : Nat.Prime 17419 :=
  lucasList 17419 3 15 [2, 3, 2903]
    ⟨cert_2, cert_3, cert_2903, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_18773 : Nat.Prime 18773 :=
  lucasList 18773 2 15 [2, 2, 13, 19, 19]
    ⟨cert_2, cert_2, cert_13, cert_19, cert_19, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_20327 : Nat.Prime 20327 :=
  lucasList 20327 5 15 [2, 10163]
    ⟨cert_2, cert_10163, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_21503 : Nat.Prime 21503 :=
  lucasList 21503 5 15 [2, 13, 827]
    ⟨cert_2, cert_13, cert_827, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_21821 : Nat.Prime 21821 :=
  lucasList 21821 2 15 [2, 2, 5, 1091]
    ⟨cert_2, cert_2, cert_5, cert_1091, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_22853 : Nat.Prime 22853 :=
  lucasList 22853 2 15 [2, 2, 29, 197]
    ⟨cert_2, cert_2, cert_29, cert_197, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_23599 : Nat.Prime 23599 :=
  lucasList 23599 3 15 [2, 3, 3, 3, 19, 23]
    ⟨cert_2, cert_3, cert_3, cert_3, cert_19, cert_23, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_23873 : Nat.Prime 23873 :=
  lucasList 23873 3 15 [2, 2, 2, 2, 2, 2, 373]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_373, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_24049 : Nat.Prime 24049 :=
  lucasList 24049 19 15 [2, 2, 2, 2, 3, 3, 167]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_3, cert_167, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_24499 : Nat.Prime 24499 :=
  lucasList 24499 2 15 [2, 3, 3, 1361]
    ⟨cert_2, cert_3, cert_3, cert_1361, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_24683 : Nat.Prime 24683 :=
  lucasList 24683 2 15 [2, 7, 41, 43]
    ⟨cert_2, cert_7, cert_41, cert_43, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_25111 : Nat.Prime 25111 :=
  lucasList 25111 3 15 [2, 3, 3, 3, 3, 5, 31]
    ⟨cert_2, cert_3, cert_3, cert_3, cert_3, cert_5, cert_31, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_25169 : Nat.Prime 25169 :=
  lucasList 25169 3 15 [2, 2, 2, 2, 11, 11, 13]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_11, cert_11, cert_13, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_27457 : Nat.Prime 27457 :=
  lucasList 27457 7 15 [2, 2, 2, 2, 2, 2, 3, 11, 13]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_3, cert_11, cert_13, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_27551 : Nat.Prime 27551 :=
  lucasList 27551 17 15 [2, 5, 5, 19, 29]
    ⟨cert_2, cert_5, cert_5, cert_19, cert_29, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_29873 : Nat.Prime 29873 :=
  lucasList 29873 3 15 [2, 2, 2, 2, 1867]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_1867, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_29989 : Nat.Prime 29989 :=
  lucasList 29989 2 15 [2, 2, 3, 3, 7, 7, 17]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_7, cert_7, cert_17, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_30059 : Nat.Prime 30059 :=
  lucasList 30059 2 15 [2, 7, 19, 113]
    ⟨cert_2, cert_7, cert_19, cert_113, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_31069 : Nat.Prime 31069 :=
  lucasList 31069 2 15 [2, 2, 3, 3, 863]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_863, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_32843 : Nat.Prime 32843 :=
  lucasList 32843 2 16 [2, 16421]
    ⟨cert_2, cert_16421, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_33637 : Nat.Prime 33637 :=
  lucasList 33637 2 16 [2, 2, 3, 2803]
    ⟨cert_2, cert_2, cert_3, cert_2803, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_35111 : Nat.Prime 35111 :=
  lucasList 35111 13 16 [2, 5, 3511]
    ⟨cert_2, cert_5, cert_3511, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_35251 : Nat.Prime 35251 :=
  lucasList 35251 3 16 [2, 3, 5, 5, 5, 47]
    ⟨cert_2, cert_3, cert_5, cert_5, cert_5, cert_47, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_35317 : Nat.Prime 35317 :=
  lucasList 35317 5 16 [2, 2, 3, 3, 3, 3, 109]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_3, cert_3, cert_109, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_36433 : Nat.Prime 36433 :=
  lucasList 36433 5 16 [2, 2, 2, 2, 3, 3, 11, 23]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_3, cert_11, cert_23, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_37307 : Nat.Prime 37307 :=
  lucasList 37307 2 16 [2, 23, 811]
    ⟨cert_2, cert_23, cert_811, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_38501 : Nat.Prime 38501 :=
  lucasList 38501 2 16 [2, 2, 5, 5, 5, 7, 11]
    ⟨cert_2, cert_2, cert_5, cert_5, cert_5, cert_7, cert_11, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_38557 : Nat.Prime 38557 :=
  lucasList 38557 2 16 [2, 2, 3, 3, 3, 3, 7, 17]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_3, cert_3, cert_7, cert_17, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_38873 : Nat.Prime 38873 :=
  lucasList 38873 3 16 [2, 2, 2, 43, 113]
    ⟨cert_2, cert_2, cert_2, cert_43, cert_113, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_39409 : Nat.Prime 39409 :=
  lucasList 39409 7 16 [2, 2, 2, 2, 3, 821]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_821, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_45259 : Nat.Prime 45259 :=
  lucasList 45259 3 16 [2, 3, 19, 397]
    ⟨cert_2, cert_3, cert_19, cert_397, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_47363 : Nat.Prime 47363 :=
  lucasList 47363 2 16 [2, 7, 17, 199]
    ⟨cert_2, cert_7, cert_17, cert_199, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_47917 : Nat.Prime 47917 :=
  lucasList 47917 5 16 [2, 2, 3, 3, 11, 11, 11]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_11, cert_11, cert_11, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_49411 : Nat.Prime 49411 :=
  lucasList 49411 2 16 [2, 3, 3, 3, 3, 5, 61]
    ⟨cert_2, cert_3, cert_3, cert_3, cert_3, cert_5, cert_61, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_49739 : Nat.Prime 49739 :=
  lucasList 49739 2 16 [2, 13, 1913]
    ⟨cert_2, cert_13, cert_1913, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_50263 : Nat.Prime 50263 :=
  lucasList 50263 3 16 [2, 3, 8377]
    ⟨cert_2, cert_3, cert_8377, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_52069 : Nat.Prime 52069 :=
  lucasList 52069 2 16 [2, 2, 3, 4339]
    ⟨cert_2, cert_2, cert_3, cert_4339, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_53503 : Nat.Prime 53503 :=
  lucasList 53503 3 16 [2, 3, 37, 241]
    ⟨cert_2, cert_3, cert_37, cert_241, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_53507 : Nat.Prime 53507 :=
  lucasList 53507 2 16 [2, 31, 863]
    ⟨cert_2, cert_31, cert_863, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_54323 : Nat.Prime 54323 :=
  lucasList 54323 2 16 [2, 157, 173]
    ⟨cert_2, cert_157, cert_173, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_54437 : Nat.Prime 54437 :=
  lucasList 54437 2 16 [2, 2, 31, 439]
    ⟨cert_2, cert_2, cert_31, cert_439, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_54601 : Nat.Prime 54601 :=
  lucasList 54601 22 16 [2, 2, 2, 3, 5, 5, 7, 13]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_5, cert_5, cert_7, cert_13, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_55609 : Nat.Prime 55609 :=
  lucasList 55609 13 16 [2, 2, 2, 3, 7, 331]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_7, cert_331, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_56821 : Nat.Prime 56821 :=
  lucasList 56821 6 16 [2, 2, 3, 5, 947]
    ⟨cert_2, cert_2, cert_3, cert_5, cert_947, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_56873 : Nat.Prime 56873 :=
  lucasList 56873 3 16 [2, 2, 2, 7109]
    ⟨cert_2, cert_2, cert_2, cert_7109, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_56909 : Nat.Prime 56909 :=
  lucasList 56909 2 16 [2, 2, 41, 347]
    ⟨cert_2, cert_2, cert_41, cert_347, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_58831 : Nat.Prime 58831 :=
  lucasList 58831 11 16 [2, 3, 5, 37, 53]
    ⟨cert_2, cert_3, cert_5, cert_37, cert_53, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_59093 : Nat.Prime 59093 :=
  lucasList 59093 3 16 [2, 2, 11, 17, 79]
    ⟨cert_2, cert_2, cert_11, cert_17, cert_79, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_59707 : Nat.Prime 59707 :=
  lucasList 59707 3 16 [2, 3, 3, 31, 107]
    ⟨cert_2, cert_3, cert_3, cert_31, cert_107, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_59747 : Nat.Prime 59747 :=
  lucasList 59747 2 16 [2, 29873]
    ⟨cert_2, cert_29873, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_65713 : Nat.Prime 65713 :=
  lucasList 65713 10 17 [2, 2, 2, 2, 3, 37, 37]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_37, cert_37, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_68099 : Nat.Prime 68099 :=
  lucasList 68099 2 17 [2, 79, 431]
    ⟨cert_2, cert_79, cert_431, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_70223 : Nat.Prime 70223 :=
  lucasList 70223 5 17 [2, 35111]
    ⟨cert_2, cert_35111, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_70381 : Nat.Prime 70381 :=
  lucasList 70381 10 17 [2, 2, 3, 3, 5, 17, 23]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_5, cert_17, cert_23, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_75689 : Nat.Prime 75689 :=
  lucasList 75689 3 17 [2, 2, 2, 9461]
    ⟨cert_2, cert_2, cert_2, cert_9461, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_76243 : Nat.Prime 76243 :=
  lucasList 76243 3 17 [2, 3, 97, 131]
    ⟨cert_2, cert_3, cert_97, cert_131, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_77003 : Nat.Prime 77003 :=
  lucasList 77003 2 17 [2, 38501]
    ⟨cert_2, cert_38501, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_77417 : Nat.Prime 77417 :=
  lucasList 77417 3 17 [2, 2, 2, 9677]
    ⟨cert_2, cert_2, cert_2, cert_9677, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_77747 : Nat.Prime 77747 :=
  lucasList 77747 2 17 [2, 38873]
    ⟨cert_2, cert_38873, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_78649 : Nat.Prime 78649 :=
  lucasList 78649 11 17 [2, 2, 2, 3, 29, 113]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_29, cert_113, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_78889 : Nat.Prime 78889 :=
  lucasList 78889 11 17 [2, 2, 2, 3, 19, 173]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_19, cert_173, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_85751 : Nat.Prime 85751 :=
  lucasList 85751 14 17 [2, 5, 5, 5, 7, 7, 7]
    ⟨cert_2, cert_5, cert_5, cert_5, cert_7, cert_7, cert_7, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_92899 : Nat.Prime 92899 :=
  lucasList 92899 7 17 [2, 3, 3, 13, 397]
    ⟨cert_2, cert_3, cert_3, cert_13, cert_397, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_94961 : Nat.Prime 94961 :=
  lucasList 94961 3 17 [2, 2, 2, 2, 5, 1187]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_5, cert_1187, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_97813 : Nat.Prime 97813 :=
  lucasList 97813 2 17 [2, 2, 3, 3, 11, 13, 19]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_11, cert_13, cert_19, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_98327 : Nat.Prime 98327 :=
  lucasList 98327 5 17 [2, 211, 233]
    ⟨cert_2, cert_211, cert_233, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_109583 : Nat.Prime 109583 :=
  lucasList 109583 5 17 [2, 11, 17, 293]
    ⟨cert_2, cert_11, cert_17, cert_293, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_109717 : Nat.Prime 109717 :=
  lucasList 109717 5 17 [2, 2, 3, 41, 223]
    ⟨cert_2, cert_2, cert_3, cert_41, cert_223, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_109741 : Nat.Prime 109741 :=
  lucasList 109741 2 17 [2, 2, 3, 5, 31, 59]
    ⟨cert_2, cert_2, cert_3, cert_5, cert_31, cert_59, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_109987 : Nat.Prime 109987 :=
  lucasList 109987 3 17 [2, 3, 23, 797]
    ⟨cert_2, cert_3, cert_23, cert_797, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_111119 : Nat.Prime 111119 :=
  lucasList 111119 7 17 [2, 7, 7937]
    ⟨cert_2, cert_7, cert_7937, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_119849 : Nat.Prime 119849 :=
  lucasList 119849 3 17 [2, 2, 2, 71, 211]
    ⟨cert_2, cert_2, cert_2, cert_71, cert_211, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_121267 : Nat.Prime 121267 :=
  lucasList 121267 3 17 [2, 3, 3, 6737]
    ⟨cert_2, cert_3, cert_3, cert_6737, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_123553 : Nat.Prime 123553 :=
  lucasList 123553 5 17 [2, 2, 2, 2, 2, 3, 3, 3, 11, 13]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_3, cert_3, cert_3, cert_11, cert_13, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_130927 : Nat.Prime 130927 :=
  lucasList 130927 5 17 [2, 3, 21821]
    ⟨cert_2, cert_3, cert_21821, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_133493 : Nat.Prime 133493 :=
  lucasList 133493 3 18 [2, 2, 23, 1451]
    ⟨cert_2, cert_2, cert_23, cert_1451, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_141269 : Nat.Prime 141269 :=
  lucasList 141269 2 18 [2, 2, 35317]
    ⟨cert_2, cert_2, cert_35317, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_144247 : Nat.Prime 144247 :=
  lucasList 144247 3 18 [2, 3, 29, 829]
    ⟨cert_2, cert_3, cert_29, cert_829, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_149341 : Nat.Prime 149341 :=
  lucasList 149341 2 18 [2, 2, 3, 5, 19, 131]
    ⟨cert_2, cert_2, cert_3, cert_5, cert_19, cert_131, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_151379 : Nat.Prime 151379 :=
  lucasList 151379 2 18 [2, 75689]
    ⟨cert_2, cert_75689, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_154229 : Nat.Prime 154229 :=
  lucasList 154229 2 18 [2, 2, 38557]
    ⟨cert_2, cert_2, cert_38557, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_158923 : Nat.Prime 158923 :=
  lucasList 158923 2 18 [2, 3, 3, 3, 3, 3, 3, 109]
    ⟨cert_2, cert_3, cert_3, cert_3, cert_3, cert_3, cert_3, cert_109, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_160649 : Nat.Prime 160649 :=
  lucasList 160649 3 18 [2, 2, 2, 43, 467]
    ⟨cert_2, cert_2, cert_2, cert_43, cert_467, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_171449 : Nat.Prime 171449 :=
  lucasList 171449 3 18 [2, 2, 2, 29, 739]
    ⟨cert_2, cert_2, cert_2, cert_29, cert_739, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_173263 : Nat.Prime 173263 :=
  lucasList 173263 5 18 [2, 3, 67, 431]
    ⟨cert_2, cert_3, cert_67, cert_431, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_195053 : Nat.Prime 195053 :=
  lucasList 195053 2 18 [2, 2, 11, 11, 13, 31]
    ⟨cert_2, cert_2, cert_11, cert_11, cert_13, cert_31, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_195511 : Nat.Prime 195511 :=
  lucasList 195511 3 18 [2, 3, 5, 7, 7, 7, 19]
    ⟨cert_2, cert_3, cert_5, cert_7, cert_7, cert_7, cert_19, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_212671 : Nat.Prime 212671 :=
  lucasList 212671 3 18 [2, 3, 3, 5, 17, 139]
    ⟨cert_2, cert_3, cert_3, cert_5, cert_17, cert_139, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_218599 : Nat.Prime 218599 :=
  lucasList 218599 15 18 [2, 3, 36433]
    ⟨cert_2, cert_3, cert_36433, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_222437 : Nat.Prime 222437 :=
  lucasList 222437 2 18 [2, 2, 55609]
    ⟨cert_2, cert_2, cert_55609, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_228733 : Nat.Prime 228733 :=
  lucasList 228733 2 18 [2, 2, 3, 7, 7, 389]
    ⟨cert_2, cert_2, cert_3, cert_7, cert_7, cert_389, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_229127 : Nat.Prime 229127 :=
  lucasList 229127 5 18 [2, 17, 23, 293]
    ⟨cert_2, cert_17, cert_23, cert_293, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_229613 : Nat.Prime 229613 :=
  lucasList 229613 2 18 [2, 2, 137, 419]
    ⟨cert_2, cert_2, cert_137, cert_419, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_248351 : Nat.Prime 248351 :=
  lucasList 248351 11 18 [2, 5, 5, 4967]
    ⟨cert_2, cert_5, cert_5, cert_4967, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_301333 : Nat.Prime 301333 :=
  lucasList 301333 6 19 [2, 2, 3, 25111]
    ⟨cert_2, cert_2, cert_3, cert_25111, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_301579 : Nat.Prime 301579 :=
  lucasList 301579 3 19 [2, 3, 50263]
    ⟨cert_2, cert_3, cert_50263, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_301751 : Nat.Prime 301751 :=
  lucasList 301751 13 19 [2, 5, 5, 5, 17, 71]
    ⟨cert_2, cert_5, cert_5, cert_5, cert_17, cert_71, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_302317 : Nat.Prime 302317 :=
  lucasList 302317 15 19 [2, 2, 3, 7, 59, 61]
    ⟨cert_2, cert_2, cert_3, cert_7, cert_59, cert_61, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_323623 : Nat.Prime 323623 :=
  lucasList 323623 3 19 [2, 3, 3, 3, 13, 461]
    ⟨cert_2, cert_3, cert_3, cert_3, cert_13, cert_461, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_324101 : Nat.Prime 324101 :=
  lucasList 324101 2 19 [2, 2, 5, 5, 7, 463]
    ⟨cert_2, cert_2, cert_5, cert_5, cert_7, cert_463, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_332399 : Nat.Prime 332399 :=
  lucasList 332399 7 19 [2, 11, 29, 521]
    ⟨cert_2, cert_11, cert_29, cert_521, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_335653 : Nat.Prime 335653 :=
  lucasList 335653 2 19 [2, 2, 3, 83, 337]
    ⟨cert_2, cert_2, cert_3, cert_83, cert_337, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_347801 : Nat.Prime 347801 :=
  lucasList 347801 3 19 [2, 2, 2, 5, 5, 37, 47]
    ⟨cert_2, cert_2, cert_2, cert_5, cert_5, cert_37, cert_47, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_457201 : Nat.Prime 457201 :=
  lucasList 457201 11 19 [2, 2, 2, 2, 3, 3, 5, 5, 127]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_3, cert_5, cert_5, cert_127, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_457367 : Nat.Prime 457367 :=
  lucasList 457367 5 19 [2, 7, 7, 13, 359]
    ⟨cert_2, cert_7, cert_7, cert_13, cert_359, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_472909 : Nat.Prime 472909 :=
  lucasList 472909 2 19 [2, 2, 3, 39409]
    ⟨cert_2, cert_2, cert_3, cert_39409, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_477047 : Nat.Prime 477047 :=
  lucasList 477047 5 19 [2, 97, 2459]
    ⟨cert_2, cert_97, cert_2459, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_490267 : Nat.Prime 490267 :=
  lucasList 490267 2 19 [2, 3, 3, 3, 7, 1297]
    ⟨cert_2, cert_3, cert_3, cert_3, cert_7, cert_1297, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_491149 : Nat.Prime 491149 :=
  lucasList 491149 2 19 [2, 2, 3, 3, 7, 1949]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_7, cert_1949, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_492431 : Nat.Prime 492431 :=
  lucasList 492431 7 19 [2, 5, 23, 2141]
    ⟨cert_2, cert_5, cert_23, cert_2141, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_494213 : Nat.Prime 494213 :=
  lucasList 494213 2 19 [2, 2, 123553]
    ⟨cert_2, cert_2, cert_123553, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_496703 : Nat.Prime 496703 :=
  lucasList 496703 5 19 [2, 248351]
    ⟨cert_2, cert_248351, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_512353 : Nat.Prime 512353 :=
  lucasList 512353 5 19 [2, 2, 2, 2, 2, 3, 3, 3, 593]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_3, cert_3, cert_3, cert_593, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_512891 : Nat.Prime 512891 :=
  lucasList 512891 6 19 [2, 5, 7, 17, 431]
    ⟨cert_2, cert_5, cert_7, cert_17, cert_431, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_532061 : Nat.Prime 532061 :=
  lucasList 532061 2 20 [2, 2, 5, 37, 719]
    ⟨cert_2, cert_2, cert_5, cert_37, cert_719, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_532099 : Nat.Prime 532099 :=
  lucasList 532099 3 20 [2, 3, 3, 7, 41, 103]
    ⟨cert_2, cert_3, cert_3, cert_7, cert_41, cert_103, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_559243 : Nat.Prime 559243 :=
  lucasList 559243 5 20 [2, 3, 3, 31069]
    ⟨cert_2, cert_3, cert_3, cert_31069, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_576581 : Nat.Prime 576581 :=
  lucasList 576581 3 20 [2, 2, 5, 127, 227]
    ⟨cert_2, cert_2, cert_5, cert_127, cert_227, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_577123 : Nat.Prime 577123 :=
  lucasList 577123 2 20 [2, 3, 7, 7, 13, 151]
    ⟨cert_2, cert_3, cert_7, cert_7, cert_13, cert_151, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_578779 : Nat.Prime 578779 :=
  lucasList 578779 2 20 [2, 3, 19, 5077]
    ⟨cert_2, cert_3, cert_19, cert_5077, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_585857 : Nat.Prime 585857 :=
  lucasList 585857 3 20 [2, 2, 2, 2, 2, 2, 2, 23, 199]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_23, cert_199, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_587513 : Nat.Prime 587513 :=
  lucasList 587513 3 20 [2, 2, 2, 23, 31, 103]
    ⟨cert_2, cert_2, cert_2, cert_23, cert_31, cert_103, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_587731 : Nat.Prime 587731 :=
  lucasList 587731 2 20 [2, 3, 5, 11, 13, 137]
    ⟨cert_2, cert_3, cert_5, cert_11, cert_13, cert_137, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_597059 : Nat.Prime 597059 :=
  lucasList 597059 2 20 [2, 7, 11, 3877]
    ⟨cert_2, cert_7, cert_11, cert_3877, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_604057 : Nat.Prime 604057 :=
  lucasList 604057 5 20 [2, 2, 2, 3, 25169]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_25169, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_634519 : Nat.Prime 634519 :=
  lucasList 634519 13 20 [2, 3, 3, 35251]
    ⟨cert_2, cert_3, cert_3, cert_35251, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_640457 : Nat.Prime 640457 :=
  lucasList 640457 3 20 [2, 2, 2, 223, 359]
    ⟨cert_2, cert_2, cert_2, cert_223, cert_359, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_695603 : Nat.Prime 695603 :=
  lucasList 695603 2 20 [2, 347801]
    ⟨cert_2, cert_347801, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_747287 : Nat.Prime 747287 :=
  lucasList 747287 5 20 [2, 17, 31, 709]
    ⟨cert_2, cert_17, cert_31, cert_709, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_768193 : Nat.Prime 768193 :=
  lucasList 768193 5 20 [2, 2, 2, 2, 2, 2, 3, 4001]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_3, cert_4001, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_855781 : Nat.Prime 855781 :=
  lucasList 855781 6 20 [2, 2, 3, 5, 17, 839]
    ⟨cert_2, cert_2, cert_3, cert_5, cert_17, cert_839, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_856139 : Nat.Prime 856139 :=
  lucasList 856139 2 20 [2, 29, 29, 509]
    ⟨cert_2, cert_29, cert_29, cert_509, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_869467 : Nat.Prime 869467 :=
  lucasList 869467 3 20 [2, 3, 13, 71, 157]
    ⟨cert_2, cert_3, cert_13, cert_71, cert_157, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_869501 : Nat.Prime 869501 :=
  lucasList 869501 10 20 [2, 2, 5, 5, 5, 37, 47]
    ⟨cert_2, cert_2, cert_5, cert_5, cert_5, cert_37, cert_47, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_958729 : Nat.Prime 958729 :=
  lucasList 958729 13 20 [2, 2, 2, 3, 43, 929]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_43, cert_929, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_958931 : Nat.Prime 958931 :=
  lucasList 958931 2 20 [2, 5, 7, 7, 19, 103]
    ⟨cert_2, cert_5, cert_7, cert_7, cert_19, cert_103, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_995699 : Nat.Prime 995699 :=
  lucasList 995699 2 20 [2, 11, 45259]
    ⟨cert_2, cert_11, cert_45259, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1029013 : Nat.Prime 1029013 :=
  lucasList 1029013 6 20 [2, 2, 3, 85751]
    ⟨cert_2, cert_2, cert_3, cert_85751, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1169183 : Nat.Prime 1169183 :=
  lucasList 1169183 5 21 [2, 7, 23, 3631]
    ⟨cert_2, cert_7, cert_23, cert_3631, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1193737 : Nat.Prime 1193737 :=
  lucasList 1193737 7 21 [2, 2, 2, 3, 49739]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_49739, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1263569 : Nat.Prime 1263569 :=
  lucasList 1263569 3 21 [2, 2, 2, 2, 151, 523]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_151, cert_523, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1276027 : Nat.Prime 1276027 :=
  lucasList 1276027 3 21 [2, 3, 212671]
    ⟨cert_2, cert_3, cert_212671, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1352803 : Nat.Prime 1352803 :=
  lucasList 1352803 2 21 [2, 3, 11, 103, 199]
    ⟨cert_2, cert_3, cert_11, cert_103, cert_199, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1352921 : Nat.Prime 1352921 :=
  lucasList 1352921 3 21 [2, 2, 2, 5, 149, 227]
    ⟨cert_2, cert_2, cert_2, cert_5, cert_149, cert_227, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1374313 : Nat.Prime 1374313 :=
  lucasList 1374313 7 21 [2, 2, 2, 3, 173, 331]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_173, cert_331, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1391207 : Nat.Prime 1391207 :=
  lucasList 1391207 5 21 [2, 695603]
    ⟨cert_2, cert_695603, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1427047 : Nat.Prime 1427047 :=
  lucasList 1427047 3 21 [2, 3, 41, 5801]
    ⟨cert_2, cert_3, cert_41, cert_5801, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1448309 : Nat.Prime 1448309 :=
  lucasList 1448309 2 21 [2, 2, 127, 2851]
    ⟨cert_2, cert_2, cert_127, cert_2851, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1500997 : Nat.Prime 1500997 :=
  lucasList 1500997 2 21 [2, 2, 3, 7, 107, 167]
    ⟨cert_2, cert_2, cert_3, cert_7, cert_107, cert_167, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1501223 : Nat.Prime 1501223 :=
  lucasList 1501223 5 21 [2, 641, 1171]
    ⟨cert_2, cert_641, cert_1171, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1624141 : Nat.Prime 1624141 :=
  lucasList 1624141 6 21 [2, 2, 3, 3, 5, 7, 1289]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_5, cert_7, cert_1289, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1644103 : Nat.Prime 1644103 :=
  lucasList 1644103 5 21 [2, 3, 3, 241, 379]
    ⟨cert_2, cert_3, cert_3, cert_241, cert_379, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1681649 : Nat.Prime 1681649 :=
  lucasList 1681649 3 21 [2, 2, 2, 2, 61, 1723]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_61, cert_1723, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1755319 : Nat.Prime 1755319 :=
  lucasList 1755319 3 21 [2, 3, 17, 17209]
    ⟨cert_2, cert_3, cert_17, cert_17209, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1768421 : Nat.Prime 1768421 :=
  lucasList 1768421 2 21 [2, 2, 5, 29, 3049]
    ⟨cert_2, cert_2, cert_5, cert_29, cert_3049, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1779497 : Nat.Prime 1779497 :=
  lucasList 1779497 3 21 [2, 2, 2, 222437]
    ⟨cert_2, cert_2, cert_2, cert_222437, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1807999 : Nat.Prime 1807999 :=
  lucasList 1807999 3 21 [2, 3, 301333]
    ⟨cert_2, cert_3, cert_301333, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1897001 : Nat.Prime 1897001 :=
  lucasList 1897001 6 21 [2, 2, 2, 5, 5, 5, 7, 271]
    ⟨cert_2, cert_2, cert_2, cert_5, cert_5, cert_5, cert_7, cert_271, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_1897087 : Nat.Prime 1897087 :=
  lucasList 1897087 6 21 [2, 3, 23, 59, 233]
    ⟨cert_2, cert_3, cert_23, cert_59, cert_233, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2063651 : Nat.Prime 2063651 :=
  lucasList 2063651 6 21 [2, 5, 5, 149, 277]
    ⟨cert_2, cert_5, cert_5, cert_149, cert_277, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2063857 : Nat.Prime 2063857 :=
  lucasList 2063857 5 21 [2, 2, 2, 2, 3, 19, 31, 73]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_19, cert_31, cert_73, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2099089 : Nat.Prime 2099089 :=
  lucasList 2099089 7 22 [2, 2, 2, 2, 3, 3, 3, 43, 113]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_3, cert_3, cert_43, cert_113, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2159207 : Nat.Prime 2159207 :=
  lucasList 2159207 5 22 [2, 7, 154229]
    ⟨cert_2, cert_7, cert_154229, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2254781 : Nat.Prime 2254781 :=
  lucasList 2254781 2 22 [2, 2, 5, 11, 37, 277]
    ⟨cert_2, cert_2, cert_5, cert_11, cert_37, cert_277, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2255263 : Nat.Prime 2255263 :=
  lucasList 2255263 3 22 [2, 3, 19, 73, 271]
    ⟨cert_2, cert_3, cert_19, cert_73, cert_271, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2525249 : Nat.Prime 2525249 :=
  lucasList 2525249 3 22 [2, 2, 2, 2, 2, 2, 11, 17, 211]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_11, cert_17, cert_211, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2559223 : Nat.Prime 2559223 :=
  lucasList 2559223 5 22 [2, 3, 3, 3, 83, 571]
    ⟨cert_2, cert_3, cert_3, cert_3, cert_83, cert_571, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2582953 : Nat.Prime 2582953 :=
  lucasList 2582953 5 22 [2, 2, 2, 3, 281, 383]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_281, cert_383, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2606267 : Nat.Prime 2606267 :=
  lucasList 2606267 2 22 [2, 13, 59, 1699]
    ⟨cert_2, cert_13, cert_59, cert_1699, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2954587 : Nat.Prime 2954587 :=
  lucasList 2954587 2 22 [2, 3, 492431]
    ⟨cert_2, cert_3, cert_492431, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3068333 : Nat.Prime 3068333 :=
  lucasList 3068333 2 22 [2, 2, 67, 107, 107]
    ⟨cert_2, cert_2, cert_67, cert_107, cert_107, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3256637 : Nat.Prime 3256637 :=
  lucasList 3256637 2 22 [2, 2, 431, 1889]
    ⟨cert_2, cert_2, cert_431, cert_1889, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3314347 : Nat.Prime 3314347 :=
  lucasList 3314347 2 22 [2, 3, 7, 23, 47, 73]
    ⟨cert_2, cert_3, cert_7, cert_23, cert_47, cert_73, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3314933 : Nat.Prime 3314933 :=
  lucasList 3314933 3 22 [2, 2, 17, 29, 41, 41]
    ⟨cert_2, cert_2, cert_17, cert_29, cert_41, cert_41, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3355459 : Nat.Prime 3355459 :=
  lucasList 3355459 2 22 [2, 3, 559243]
    ⟨cert_2, cert_3, cert_559243, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3736351 : Nat.Prime 3736351 :=
  lucasList 3736351 3 22 [2, 3, 3, 5, 5, 19, 19, 23]
    ⟨cert_2, cert_3, cert_3, cert_5, cert_5, cert_19, cert_19, cert_23, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3736877 : Nat.Prime 3736877 :=
  lucasList 3736877 3 22 [2, 2, 11, 13, 47, 139]
    ⟨cert_2, cert_2, cert_11, cert_13, cert_47, cert_139, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_5018749 : Nat.Prime 5018749 :=
  lucasList 5018749 2 23 [2, 2, 3, 7, 59747]
    ⟨cert_2, cert_2, cert_3, cert_7, cert_59747, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_5059403 : Nat.Prime 5059403 :=
  lucasList 5059403 2 23 [2, 23, 109987]
    ⟨cert_2, cert_23, cert_109987, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_7181131 : Nat.Prime 7181131 :=
  lucasList 7181131 2 23 [2, 3, 5, 11, 47, 463]
    ⟨cert_2, cert_3, cert_5, cert_11, cert_47, cert_463, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_7181513 : Nat.Prime 7181513 :=
  lucasList 7181513 3 23 [2, 2, 2, 13, 199, 347]
    ⟨cert_2, cert_2, cert_2, cert_13, cert_199, cert_347, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_8122951 : Nat.Prime 8122951 :=
  lucasList 8122951 3 23 [2, 3, 3, 3, 5, 5, 11, 547]
    ⟨cert_2, cert_3, cert_3, cert_3, cert_5, cert_5, cert_11, cert_547, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_8123417 : Nat.Prime 8123417 :=
  lucasList 8123417 5 23 [2, 2, 2, 7, 7, 17, 23, 53]
    ⟨cert_2, cert_2, cert_2, cert_7, cert_7, cert_17, cert_23, cert_53, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_9693841 : Nat.Prime 9693841 :=
  lucasList 9693841 7 24 [2, 2, 2, 2, 3, 5, 13, 13, 239]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_5, cert_13, cert_13, cert_239, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_9693863 : Nat.Prime 9693863 :=
  lucasList 9693863 5 24 [2, 1559, 3109]
    ⟨cert_2, cert_1559, cert_3109, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_10954787 : Nat.Prime 10954787 :=
  lucasList 10954787 2 24 [2, 1087, 5039]
    ⟨cert_2, cert_1087, cert_5039, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_11095549 : Nat.Prime 11095549 :=
  lucasList 11095549 2 24 [2, 2, 3, 43, 21503]
    ⟨cert_2, cert_2, cert_3, cert_43, cert_21503, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_11609501 : Nat.Prime 11609501 :=
  lucasList 11609501 2 24 [2, 2, 5, 5, 5, 7, 31, 107]
    ⟨cert_2, cert_2, cert_5, cert_5, cert_5, cert_7, cert_31, cert_107, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_11609863 : Nat.Prime 11609863 :=
  lucasList 11609863 3 24 [2, 3, 11, 53, 3319]
    ⟨cert_2, cert_3, cert_11, cert_53, cert_3319, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_11912101 : Nat.Prime 11912101 :=
  lucasList 11912101 13 24 [2, 2, 3, 5, 5, 59, 673]
    ⟨cert_2, cert_2, cert_3, cert_5, cert_5, cert_59, cert_673, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_11912447 : Nat.Prime 11912447 :=
  lucasList 11912447 5 24 [2, 7, 13, 29, 37, 61]
    ⟨cert_2, cert_7, cert_13, cert_29, cert_37, cert_61, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_30101221 : Nat.Prime 30101221 :=
  lucasList 30101221 2 25 [2, 2, 3, 3, 3, 3, 5, 17, 1093]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_3, cert_3, cert_5, cert_17, cert_1093, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_30101303 : Nat.Prime 30101303 :=
  lucasList 30101303 5 25 [2, 7, 11, 71, 2753]
    ⟨cert_2, cert_7, cert_11, cert_71, cert_2753, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_37485911 : Nat.Prime 37485911 :=
  lucasList 37485911 7 26 [2, 5, 7, 11, 89, 547]
    ⟨cert_2, cert_5, cert_7, cert_11, cert_89, cert_547, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_37486333 : Nat.Prime 37486333 :=
  lucasList 37486333 2 26 [2, 2, 3, 3, 13, 173, 463]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_13, cert_173, cert_463, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_41074489 : Nat.Prime 41074489 :=
  lucasList 41074489 34 26 [2, 2, 2, 3, 3, 7, 13, 6269]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_3, cert_7, cert_13, cert_6269, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_41075051 : Nat.Prime 41075051 :=
  lucasList 41075051 10 26 [2, 5, 5, 131, 6271]
    ⟨cert_2, cert_5, cert_5, cert_131, cert_6271, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_57865919 : Nat.Prime 57865919 :=
  lucasList 57865919 11 26 [2, 11, 151, 17419]
    ⟨cert_2, cert_11, cert_151, cert_17419, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_58469077 : Nat.Prime 58469077 :=
  lucasList 58469077 5 26 [2, 2, 3, 3, 1624141]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_1624141, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_69940993 : Nat.Prime 69940993 :=
  lucasList 69940993 7 27 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 17, 487]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_3, cert_11, cert_17, cert_487, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_69941327 : Nat.Prime 69941327 :=
  lucasList 69941327 5 27 [2, 7, 7, 13, 13, 41, 103]
    ⟨cert_2, cert_7, cert_7, cert_13, cert_13, cert_41, cert_103, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_108502067 : Nat.Prime 108502067 :=
  lucasList 108502067 2 27 [2, 97, 107, 5227]
    ⟨cert_2, cert_97, cert_107, cert_5227, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_108502213 : Nat.Prime 108502213 :=
  lucasList 108502213 11 27 [2, 2, 3, 7, 13, 67, 1483]
    ⟨cert_2, cert_2, cert_3, cert_7, cert_13, cert_67, cert_1483, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_111561577 : Nat.Prime 111561577 :=
  lucasList 111561577 5 27 [2, 2, 2, 3, 7, 443, 1499]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_7, cert_443, cert_1499, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_111561851 : Nat.Prime 111561851 :=
  lucasList 111561851 2 27 [2, 5, 5, 1063, 2099]
    ⟨cert_2, cert_5, cert_5, cert_1063, cert_2099, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_133239283 : Nat.Prime 133239283 :=
  lucasList 133239283 5 27 [2, 3, 11, 29, 67, 1039]
    ⟨cert_2, cert_3, cert_11, cert_29, cert_67, cert_1039, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_133239737 : Nat.Prime 133239737 :=
  lucasList 133239737 3 27 [2, 2, 2, 7, 23, 31, 47, 71]
    ⟨cert_2, cert_2, cert_2, cert_7, cert_23, cert_31, cert_47, cert_71, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_149533763 : Nat.Prime 149533763 :=
  lucasList 149533763 2 28 [2, 7, 19, 641, 877]
    ⟨cert_2, cert_7, cert_19, cert_641, cert_877, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_149533957 : Nat.Prime 149533957 :=
  lucasList 149533957 2 28 [2, 2, 3, 3, 11, 13, 31, 937]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_11, cert_13, cert_31, cert_937, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_201280997 : Nat.Prime 201280997 :=
  lucasList 201280997 2 28 [2, 2, 7, 29, 487, 509]
    ⟨cert_2, cert_2, cert_7, cert_29, cert_487, cert_509, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_201281251 : Nat.Prime 201281251 :=
  lucasList 201281251 3 28 [2, 3, 5, 5, 5, 5, 5, 5, 19, 113]
    ⟨cert_2, cert_3, cert_5, cert_5, cert_5, cert_5, cert_5, cert_5, cert_19, cert_113, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_276439511 : Nat.Prime 276439511 :=
  lucasList 276439511 17 29 [2, 5, 3319, 8329]
    ⟨cert_2, cert_5, cert_3319, cert_8329, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_276439633 : Nat.Prime 276439633 :=
  lucasList 276439633 10 29 [2, 2, 2, 2, 3, 7, 347, 2371]
    ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_7, cert_347, cert_2371, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_285992981 : Nat.Prime 285992981 :=
  lucasList 285992981 10 29 [2, 2, 5, 7, 13, 31, 37, 137]
    ⟨cert_2, cert_2, cert_5, cert_7, cert_13, cert_31, cert_37, cert_137, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_285993283 : Nat.Prime 285993283 :=
  lucasList 285993283 2 29 [2, 3, 19, 113, 149, 149]
    ⟨cert_2, cert_3, cert_19, cert_113, cert_149, cert_149, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_350754643 : Nat.Prime 350754643 :=
  lucasList 350754643 2 29 [2, 3, 3, 7, 7, 17, 149, 157]
    ⟨cert_2, cert_3, cert_3, cert_7, cert_7, cert_17, cert_149, cert_157, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_350754821 : Nat.Prime 350754821 :=
  lucasList 350754821 10 29 [2, 2, 5, 13, 19, 19, 37, 101]
    ⟨cert_2, cert_2, cert_5, cert_13, cert_19, cert_19, cert_37, cert_101, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_408084601 : Nat.Prime 408084601 :=
  lucasList 408084601 23 29 [2, 2, 2, 3, 5, 5, 7, 11, 11, 11, 73]
    ⟨cert_2, cert_2, cert_2, cert_3, cert_5, cert_5, cert_7, cert_11, cert_11, cert_11, cert_73, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_408085103 : Nat.Prime 408085103 :=
  lucasList 408085103 5 29 [2, 17, 1181, 10163]
    ⟨cert_2, cert_17, cert_1181, cert_10163, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_901409221 : Nat.Prime 901409221 :=
  lucasList 901409221 18 30 [2, 2, 3, 3, 5, 157, 167, 191]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_5, cert_157, cert_167, cert_191, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_901409363 : Nat.Prime 901409363 :=
  lucasList 901409363 6 30 [2, 7, 19, 113, 29989]
    ⟨cert_2, cert_7, cert_19, cert_113, cert_29989, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2438136317 : Nat.Prime 2438136317 :=
  lucasList 2438136317 3 32 [2, 2, 7, 7, 11, 19, 53, 1123]
    ⟨cert_2, cert_2, cert_7, cert_7, cert_11, cert_19, cert_53, cert_1123, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_2438136451 : Nat.Prime 2438136451 :=
  lucasList 2438136451 2 32 [2, 3, 3, 3, 3, 5, 5, 61, 71, 139]
    ⟨cert_2, cert_3, cert_3, cert_3, cert_3, cert_5, cert_5, cert_61, cert_71, cert_139, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3231523807 : Nat.Prime 3231523807 :=
  lucasList 3231523807 13 32 [2, 3, 7, 8117, 9479]
    ⟨cert_2, cert_3, cert_7, cert_8117, cert_9479, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_3231523913 : Nat.Prime 3231523913 :=
  lucasList 3231523913 3 32 [2, 2, 2, 7109, 56821]
    ⟨cert_2, cert_2, cert_2, cert_7109, cert_56821, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_4942435187 : Nat.Prime 4942435187 :=
  lucasList 4942435187 2 33 [2, 13, 2707, 70223]
    ⟨cert_2, cert_13, cert_2707, cert_70223, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_4942435501 : Nat.Prime 4942435501 :=
  lucasList 4942435501 2 33 [2, 2, 3, 3, 5, 5, 5, 17, 23, 53, 53]
    ⟨cert_2, cert_2, cert_3, cert_3, cert_5, cert_5, cert_5, cert_17, cert_23, cert_53, cert_53, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_90891688301 : Nat.Prime 90891688301 :=
  lucasList 90891688301 2 37 [2, 2, 5, 5, 7, 17, 79, 109, 887]
    ⟨cert_2, cert_2, cert_5, cert_5, cert_7, cert_17, cert_79, cert_109, cert_887, trivial⟩ (by decide) (by decide) (by decide) (by decide)

private theorem cert_90891688687 : Nat.Prime 90891688687 :=
  lucasList 90891688687 3 37 [2, 3, 43, 43, 163, 50263]
    ⟨cert_2, cert_3, cert_43, cert_43, cert_163, cert_50263, trivial⟩ (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem bounded_good {p : ℕ} (hp : p.Prime) (hb : p ≤ 300) : ∃ q, OMA.S_oeis_a180481.goodQ p q := by
  have hc : ∀ i : Fin 301, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19 ∨ i.val = 23 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 37 ∨ i.val = 41 ∨ i.val = 43 ∨ i.val = 47 ∨ i.val = 53 ∨ i.val = 59 ∨ i.val = 61 ∨ i.val = 67 ∨ i.val = 71 ∨ i.val = 73 ∨ i.val = 79 ∨ i.val = 83 ∨ i.val = 89 ∨ i.val = 97 ∨ i.val = 101 ∨ i.val = 103 ∨ i.val = 107 ∨ i.val = 109 ∨ i.val = 113 ∨ i.val = 127 ∨ i.val = 131 ∨ i.val = 137 ∨ i.val = 139 ∨ i.val = 149 ∨ i.val = 151 ∨ i.val = 157 ∨ i.val = 163 ∨ i.val = 167 ∨ i.val = 173 ∨ i.val = 179 ∨ i.val = 181 ∨ i.val = 191 ∨ i.val = 193 ∨ i.val = 197 ∨ i.val = 199 ∨ i.val = 211 ∨ i.val = 223 ∨ i.val = 227 ∨ i.val = 229 ∨ i.val = 233 ∨ i.val = 239 ∨ i.val = 241 ∨ i.val = 251 ∨ i.val = 257 ∨ i.val = 263 ∨ i.val = 269 ∨ i.val = 271 ∨ i.val = 277 ∨ i.val = 281 ∨ i.val = 283 ∨ i.val = 293 := by decide
  have hh := hc ⟨p, by omega⟩ hp
  change p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 ∨ p = 101 ∨ p = 103 ∨ p = 107 ∨ p = 109 ∨ p = 113 ∨ p = 127 ∨ p = 131 ∨ p = 137 ∨ p = 139 ∨ p = 149 ∨ p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 167 ∨ p = 173 ∨ p = 179 ∨ p = 181 ∨ p = 191 ∨ p = 193 ∨ p = 197 ∨ p = 199 ∨ p = 211 ∨ p = 223 ∨ p = 227 ∨ p = 229 ∨ p = 233 ∨ p = 239 ∨ p = 241 ∨ p = 251 ∨ p = 257 ∨ p = 263 ∨ p = 269 ∨ p = 271 ∨ p = 277 ∨ p = 281 ∨ p = 283 ∨ p = 293 at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨11, cert_11, by decide, cert_29, cert_7, cert_101, cert_97⟩
  · exact ⟨23, cert_23, by decide, cert_83, cert_37, cert_463, cert_457⟩
  · exact ⟨11, cert_11, by decide, cert_41, cert_19, cert_71, cert_61⟩
  · exact ⟨67, cert_67, by decide, cert_487, cert_353, cert_4027, cert_4013⟩
  · exact ⟨3119, cert_3119, by decide, cert_37307, cert_31069, cert_9693863, cert_9693841⟩
  · exact ⟨19, cert_19, by decide, cert_97, cert_59, cert_127, cert_101⟩
  · exact ⟨941, cert_941, by decide, cert_16649, cert_14767, cert_869501, cert_869467⟩
  · exact ⟨739, cert_739, by decide, cert_14419, cert_12941, cert_532099, cert_532061⟩
  · exact ⟨29, cert_29, by decide, cert_167, cert_109, cert_197, cert_151⟩
  · exact ⟨41, cert_41, by decide, cert_389, cert_307, cert_521, cert_463⟩
  · exact ⟨79, cert_79, by decide, cert_1567, cert_1409, cert_3823, cert_3761⟩
  · exact ⟨127, cert_127, by decide, cert_3457, cert_3203, cert_11467, cert_11393⟩
  · exact ⟨5507, cert_5507, by decide, cert_229613, cert_218599, cert_30101303, cert_30101221⟩
  · exact ⟨1399, cert_1399, by decide, cert_59707, cert_56909, cert_1897087, cert_1897001⟩
  · exact ⟨191, cert_191, by decide, cert_6959, cert_6577, cert_27551, cert_27457⟩
  · exact ⟨56873, cert_56873, by decide, cert_3068333, cert_2954587, cert_3231523913, cert_3231523807⟩
  · exact ⟨1193, cert_1193, by decide, cert_68099, cert_65713, cert_1352921, cert_1352803⟩
  · exact ⟨16657, cert_16657, by decide, cert_1029013, cert_995699, cert_276439633, cert_276439511⟩
  · exact ⟨49411, cert_49411, by decide, cert_3355459, cert_3256637, cert_2438136451, cert_2438136317⟩
  · exact ⟨30059, cert_30059, by decide, cert_2159207, cert_2099089, cert_901409363, cert_901409221⟩
  · exact ⟨10453, cert_10453, by decide, cert_768193, cert_747287, cert_108502213, cert_108502067⟩
  · exact ⟨373, cert_373, by decide, cert_23599, cert_22853, cert_109741, cert_109583⟩
  · exact ⟨719, cert_719, by decide, cert_53507, cert_52069, cert_457367, cert_457201⟩
  · exact ⟨18773, cert_18773, by decide, cert_1681649, cert_1644103, cert_350754821, cert_350754643⟩
  · exact ⟨12277, cert_12277, by decide, cert_1193737, cert_1169183, cert_149533957, cert_149533763⟩
  · exact ⟨1031, cert_1031, by decide, cert_94961, cert_92899, cert_958931, cert_958729⟩
  · exact ⟨1489, cert_1489, by decide, cert_144247, cert_141269, cert_2063857, cert_2063651⟩
  · exact ⟨131, cert_131, by decide, cert_2699, cert_2437, cert_3251, cert_3037⟩
  · exact ⟨823, cert_823, by decide, cert_78649, cert_77003, cert_587731, cert_587513⟩
  · exact ⟨1283, cert_1283, by decide, cert_133493, cert_130927, cert_1501223, cert_1500997⟩
  · exact ⟨14251, cert_14251, by decide, cert_1807999, cert_1779497, cert_201281251, cert_201280997⟩
  · exact ⟨317, cert_317, by decide, cert_24683, cert_24049, cert_59093, cert_58831⟩
  · exact ⟨10631, cert_10631, by decide, cert_1448309, cert_1427047, cert_111561851, cert_111561577⟩
  · exact ⟨313, cert_313, by decide, cert_24499, cert_23873, cert_54601, cert_54323⟩
  · exact ⟨191, cert_191, by decide, cert_6449, cert_6067, cert_8171, cert_7873⟩
  · exact ⟨16987, cert_16987, by decide, cert_2559223, cert_2525249, cert_285993283, cert_285992981⟩
  · exact ⟨70381, cert_70381, by decide, cert_11095549, cert_10954787, cert_4942435501, cert_4942435187⟩
  · exact ⟨229, cert_229, by decide, cert_10987, cert_10529, cert_15277, cert_14951⟩
  · exact ⟨8447, cert_8447, by decide, cert_1391207, cert_1374313, cert_69941327, cert_69940993⟩
  · exact ⟨3539, cert_3539, by decide, cert_585857, cert_578779, cert_11912447, cert_11912101⟩
  · exact ⟨1019, cert_1019, by decide, cert_151379, cert_149341, cert_856139, cert_855781⟩
  · exact ⟨3499, cert_3499, by decide, cert_604057, cert_597059, cert_11609863, cert_11609501⟩
  · exact ⟨2777, cert_2777, by decide, cert_496703, cert_491149, cert_7181513, cert_7181131⟩
  · exact ⟨301579, cert_301579, by decide, cert_58469077, cert_57865919, cert_90891688687, cert_90891688301⟩
  · exact ⟨587, cert_587, by decide, cert_77417, cert_76243, cert_229127, cert_228733⟩
  · exact ⟨241, cert_241, by decide, cert_8599, cert_8117, cert_10321, cert_9923⟩
  · exact ⟨6229, cert_6229, by decide, cert_1276027, cert_1263569, cert_37486333, cert_37485911⟩
  · exact ⟨229, cert_229, by decide, cert_1567, cert_1109, cert_1597, cert_1151⟩
  · exact ⟨11657, cert_11657, by decide, cert_2606267, cert_2582953, cert_133239737, cert_133239283⟩
  · exact ⟨571, cert_571, by decide, cert_78889, cert_77747, cert_195511, cert_195053⟩
  · exact ⟨2969, cert_2969, by decide, cert_640457, cert_634519, cert_8123417, cert_8122951⟩
  · exact ⟨701, cert_701, by decide, cert_111119, cert_109717, cert_324101, cert_323623⟩
  · exact ⟨1627, cert_1627, by decide, cert_335653, cert_332399, cert_2255263, cert_2254781⟩
  · exact ⟨20327, cert_20327, by decide, cert_5059403, cert_5018749, cert_408085103, cert_408084601⟩
  · exact ⟨467, cert_467, by decide, cert_54437, cert_53503, cert_98327, cert_97813⟩
  · exact ⟨2069, cert_2069, by decide, cert_477047, cert_472909, cert_3736877, cert_3736351⟩
  · exact ⟨863, cert_863, by decide, cert_160649, cert_158923, cert_512891, cert_512353⟩
  · exact ⟨907, cert_907, by decide, cert_173263, cert_171449, cert_577123, cert_576581⟩
  · exact ⟨397, cert_397, by decide, cert_33637, cert_32843, cert_47917, cert_47363⟩
  · exact ⟨6551, cert_6551, by decide, cert_1768421, cert_1755319, cert_41075051, cert_41074489⟩
  · exact ⟨709, cert_709, by decide, cert_121267, cert_119849, cert_302317, cert_301751⟩
  · exact ⟨1973, cert_1973, by decide, cert_494213, cert_490267, cert_3314933, cert_3314347⟩

/-- Lower sieve estimate along arbitrarily late dyadic intervals, with the three linear
forms prime and the two quadratic forms free of prime factors up to the lower endpoint. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 300 < p → ∃ C : ℕ, ∀ N : ℕ, ∃ m ≥ N,
  let X := 2^m
  let S := (Finset.Ico X (2*X)).filter fun q =>
    q.Prime ∧ (p*(q-p)+q).Prime ∧ (p*(q-p)-q).Prime ∧
    ∀ r ∈ Finset.range (X+1), r.Prime → ¬ r ∣ q*(q-p)+p ∧ ¬ r ∣ q*(q-p)-p
  p^2+2*p+4 ≤ X ∧ X ≤ C*(m+1)^5*S.card

/-- Balanced semiprime exceptions among the same candidates have density
little-o of the five-prime scale. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 300 < p → ∀ C : ℕ, ∃ N : ℕ, ∀ m ≥ N,
  let X := 2^m
  let S := (Finset.Ico X (2*X)).filter fun q =>
    q.Prime ∧ (p*(q-p)+q).Prime ∧ (p*(q-p)-q).Prime ∧
    ∀ r ∈ Finset.range (X+1), r.Prime → ¬ r ∣ q*(q-p)+p ∧ ¬ r ∣ q*(q-p)-p
  let E := S.filter fun q => ∃ w ∈ (Finset.Ioo X (4*X)) ×ˢ (Finset.Ioo X (4*X)),
    w.1.Prime ∧ w.2.Prime ∧ w.1 < w.2 ∧ (q*(q-p)+p = w.1*w.2 ∨ q*(q-p)-p = w.1*w.2)
  C*(m+1)^5*E.card < X

theorem large_partner (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) (hp5 : 300 < p) :
    ∃ q, goodQ p q := by
  classical
  obtain ⟨C,hC⟩ := h1 p hp hp5
  obtain ⟨N,hN⟩ := h2 p hp hp5 C
  obtain ⟨m,hm,hsize,hmany⟩ := hC N
  let X := 2^m
  let S := (Finset.Ico X (2*X)).filter fun q =>
    q.Prime ∧ (p*(q-p)+q).Prime ∧ (p*(q-p)-q).Prime ∧
    ∀ r ∈ Finset.range (X+1), r.Prime → ¬ r ∣ q*(q-p)+p ∧ ¬ r ∣ q*(q-p)-p
  let E := S.filter fun q => ∃ w ∈ (Finset.Ioo X (4*X)) ×ˢ (Finset.Ioo X (4*X)),
    w.1.Prime ∧ w.2.Prime ∧ w.1 < w.2 ∧ (q*(q-p)+p = w.1*w.2 ∨ q*(q-p)-p = w.1*w.2)
  have hcard : E.card < S.card := by
    have hu : C*(m+1)^5*E.card < X := hN m hm
    have hl : X ≤ C*(m+1)^5*S.card := hmany
    by_contra! hh
    exact (not_lt_of_ge (Nat.mul_le_mul_left _ hh)) (hu.trans_le hl)
  obtain ⟨q,hq,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hI,hprime,hA,hB,hr⟩ := Finset.mem_filter.mp hq
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hI
  change p^2+2*p+4 ≤ X at hsize
  have hpq : p < q := by omega
  have hqp : q-p+p=q := Nat.sub_add_cancel hpq.le
  have hqmul : q*2 ≤ q*(q-p) := Nat.mul_le_mul_left _ (by omega)
  have hsq : q*q < (2*X)*(2*X) := Nat.mul_self_lt_mul_self hhi
  have hqp' : q*(q-p)+q*p = q*q := by rw [← Nat.mul_add,hqp]
  have hpos : p ≤ q*p := Nat.le_mul_of_pos_left _ (by omega)
  have hplus : q*(q-p)+p < 4*X^2 := by nlinarith
  have hminus : q*(q-p)-p < 4*X^2 := lt_of_le_of_lt (by omega) hplus
  have both (z : ℕ) (hz : z=q*(q-p)+p ∨ z=q*(q-p)-p) : z.Prime := by
    by_contra hn
    obtain ⟨r,s,hpr,hps,hxr,hrs,hsx,he⟩ := balanced_factors (X := X) (z := z) (by omega)
      (by rcases hz with h|h <;> omega) (hz.elim (fun h => h ▸ hplus) (fun h => h ▸ hminus))
      (fun r hpr hrx => by
        have h := hr r (Finset.mem_range.mpr (by omega)) hpr
        exact hz.elim (fun h' => h' ▸ h.1) (fun h' => h' ▸ h.2)) hn (by omega)
    have hne : r ≠ s := by
      rintro rfl
      exact companion_nonsquare (hp.odd_of_ne_two (by omega)) (by omega) (by omega) hz _ he
    apply hnot
    exact Finset.mem_filter.mpr ⟨hq,(r,s),Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨hxr,by omega⟩,
      Finset.mem_Ioo.mpr ⟨by omega,hsx⟩⟩,hpr,hps,lt_of_le_of_ne hrs hne,hz.elim
        (fun h => Or.inl (h.symm.trans he)) (fun h => Or.inr (h.symm.trans he))⟩
  exact ⟨q,hprime,hpq,hA,hB,both _ (Or.inl rfl),both _ (Or.inr rfl)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a180481.main := by
  classical
  intro h1 h2 n _
  let p := nthPrime n
  have hp : p.Prime := Nat.prime_nth_prime _
  have hx : ∃ q, goodQ p q := by
    by_cases h : 300 < p
    · exact large_partner h1 h2 hp h
    exact bounded_good hp (by omega)
  change (if h : ∃ q, goodQ p q then Nat.find h else 0) ≠ 0
  rw [dif_pos hx]
  exact (Nat.find_spec hx).1.ne_zero


end OMA.R_oeis_a180481_R2
