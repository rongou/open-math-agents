import OMAStatements.S_oeis_a351832

-- Credit: @Ethant35
-- Sun A351832. Extend the polynomial families of @Cameron-Lyons.
-- Then fix one sixth power and isolate two one-variable sieve problems.
namespace OMA.R_oeis_a351832_R2

-- In the credited R1 lemmas below the private predicate Rep is expanded.
-- The case split now returns just the eleven previously solved classes.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L12-L21 (via LTS Wiki)
private theorem of_signed (n : ℕ) (x y z m : ℤ)
    (h : (n : ℤ) + z^2 + m^2 = x^6 + y^6) : (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  have hn : n + z.natAbs^2 + m.natAbs^2 = x.natAbs^6 + y.natAbs^6 := by
    apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.natCast_natAbs, (by decide : Even 2).pow_abs,
      (by decide : Even 6).pow_abs] using h
  rcases le_total z.natAbs m.natAbs with hzm | hmz
  · exact ⟨m.natAbs, x.natAbs, y.natAbs, z.natAbs, hzm, hn⟩
  · exact ⟨z.natAbs, x.natAbs, y.natAbs, m.natAbs, hmz, by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L24-L28 (via LTS Wiki)
private theorem shift4 (n : ℕ) (u : ℤ) (hn : ((n : ℤ)-u^6)%8 = 4) : (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  let t := -(((n:ℤ)-u^6+20)/8)
  have h : (n:ℤ) = u^6-8*t-20 := by dsimp [t]; omega
  apply of_signed n t u (2*t^2+2*t-2) (t^3-2*t-4)
  rw [h]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L30-L34 (via LTS Wiki)
private theorem shift7 (n : ℕ) (u : ℤ) (hn : ((n : ℤ)-u^6)%8 = 7) : (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  let t := ((n:ℤ)-u^6+89)/8
  have h : (n:ℤ) = u^6+8*t-89 := by dsimp [t]; omega
  apply of_signed n t u (2*t^2+4*t-5) (t^3-2*t-8)
  rw [h]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L36-L40 (via LTS Wiki)
private theorem shift0 (n : ℕ) (u : ℤ) (hn : ((n : ℤ)-u^6)%256 = 0) : (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  let t := -(((n:ℤ)-u^6+1280)/256)
  have h : (n:ℤ) = u^6-256*t-1280 := by dsimp [t]; omega
  apply of_signed n t u (4*t^2+8*t-16) (t^3-8*t-32)
  rw [h]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L42-L50 (via LTS Wiki)
private theorem one_mod_eight (n : ℕ) (hn : n%8 = 1) : (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  let roots : List ℕ := [1, 5, 57, 35, 49, 11, 23, 51, 31, 27, 25, 61, 17, 43, 55, 45, 63, 59, 7, 29, 15, 53, 41, 13, 33, 37, 39, 3, 47, 21, 9, 19]
  have tab : ∀ i : Fin 32, (roots.getD i.val 0)^6%256 = 8*i.val+1 := by decide
  let i : Fin 32 := ⟨n%256/8, by omega⟩
  let u := roots.getD i.val 0
  have hk : n%256 = 8*i.val+1 := by dsimp [i]; omega
  have hu : u^6%256 = n%256 := (tab i).trans hk.symm
  have hu' : (u:ℤ)^6%256 = (n:ℤ)%256 := by exact_mod_cast hu
  exact shift0 n (u:ℤ) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L52-L56 (via LTS Wiki)
private theorem fourteen_mod_sixteen (n : ℕ) (hn : n%16 = 14) : (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  let t := ((n:ℤ)+178)/16
  have h : (n:ℤ) = 16*t-178 := by dsimp [t]; omega
  apply of_signed n t t (t^3-2*t^2-6*t-3) (t^3+2*t^2+2*t-13)
  rw [h]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a351832.R1.lean#L68-L86 (via LTS Wiki)
lemma other_residues (n : ℕ) (hx : n%8 ≠ 2) (hy : n%8 ≠ 3) (hz : n%16 ≠ 6) :
    (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  by_cases h : n%8 = 1
  · exact one_mod_eight n h
  by_cases h4 : n%8 = 4
  · exact shift4 n 0 (by norm_num; omega)
  by_cases h5 : n%8 = 5
  · exact shift4 n 1 (by norm_num; omega)
  by_cases h7 : n%8 = 7
  · exact shift7 n 0 (by norm_num; omega)
  by_cases h0 : n%8 = 0
  · exact shift7 n 1 (by norm_num; omega)
  exact fourteen_mod_sixteen n (by omega)


/-- Symmetric bases t+h and t-h. Write the two squares as the sum and
difference of t^3 + b*t - a*c and a*t^2 + c*t + e. Matching the fourth
and second coefficients leaves a linear polynomial in t. -/
lemma symmetric_family (n : ℕ) (h a b c e t : ℤ)
    (hb : 2*b = 15*h^2 - a^2) (he : 2*a*e = 15*h^4 - b^2 - c^2)
    (hn : (n:ℤ) = 4*c*(a*b-e)*t + 2*(h^6-a^2*c^2-e^2)) :
    (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  apply of_signed n (t+h) (t-h) ((t^3 + b*t-a*c) - (a*t^2+c*t+e))
    ((t^3 + b*t-a*c) + (a*t^2+c*t+e))
  rw [hn]
  linear_combination 2*t^4 * hb + 2*t^2 * he

-- The instance with step 1608 was also found by @perturbedmuffin.
lemma more_classes (n : ℕ) (hh : n%952 = 934 ∨
    n%1544 = 1158 ∨
    n%1608 = 702 ∨
    n%2856 = 2646 ∨
    n%2952 = 2430 ∨
    n%4824 = 1206) :
    (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  rcases hh with h | h | h | h | h | h
  · let t := (((n:ℤ)+1922)/952)
    apply symmetric_family n 2 4 22 2 (-31) t (by norm_num) (by norm_num)
    norm_num [t]
    omega
  · let t := (((n:ℤ)+37442)/1544)
    apply symmetric_family n 2 2 28 2 (-137) t (by norm_num) (by norm_num)
    norm_num [t]
    omega
  · let t := (((n:ℤ)+2514)/1608)
    apply symmetric_family n 2 6 12 6 5 t (by norm_num) (by norm_num)
    norm_num [t]
    omega
  · let t := -(((n:ℤ)+3490242)/2856)
    apply symmetric_family n 2 12 (-42) 102 (-497) t (by norm_num) (by norm_num)
    norm_num [t]
    omega
  · let t := (((n:ℤ)+3474)/2952)
    apply symmetric_family n 2 4 22 6 (-35) t (by norm_num) (by norm_num)
    norm_num [t]
    omega
  · let t := (((n:ℤ)+42210)/4824)
    apply symmetric_family n 2 2 28 6 (-145) t (by norm_num) (by norm_num)
    norm_num [t]
    omega


open Polynomial IntermediateField AdjoinRoot

/-- The particular positive constant is strictly between consecutive cubes. -/
lemma adjacent_cubes (n : ℕ) (hn : 0 < n) :
    ∃ c k : ℕ, c + n = (n+1)^6 ∧ k^3 < c ∧ c < (k+1)^3 := by
  let k := n^2+2*n
  have hk : (n+1)^6 = (k+1)^3 := by dsimp [k]; ring
  have hkn : n ≤ k := by dsimp [k]; omega
  have hl : k^3 + n < (n+1)^6 := by rw [hk]; nlinarith
  exact ⟨(n+1)^6-n, k, by omega, by omega, by omega⟩

lemma noncube (k c : ℕ) (hl : k^3 < c) (hu : c < (k+1)^3) (q : ℚ) :
    q^3 ≠ (c:ℚ) := by
  intro h
  have hd : q.den ^ 3 = 1 := by rw [← Rat.den_pow, h, Rat.den_natCast]
  have hd1 : q.den = 1 := (pow_eq_one_iff_left (by decide : 3 ≠ 0)).mp hd
  have hi : q.num ^ 3 = (c:ℤ) := by
    rw [← (Rat.den_eq_one_iff q).mp hd1] at h
    exact_mod_cast h
  have ha : q.num.natAbs ^ 3 = c := by
    simpa [Int.natAbs_pow] using congrArg Int.natAbs hi
  rcases le_or_gt q.num.natAbs k with hq | hq
  · have := Nat.pow_le_pow_left hq 3
    omega
  · have := Nat.pow_le_pow_left (show k+1 ≤ q.num.natAbs from hq) 3
    omega

/-- Capelli in degrees three and two. The cubic generator has negative
norm, so it cannot be a square in its own simple extension. -/
lemma neg_cubic_to_sextic {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : K) (ha : a < 0) (hm : Irreducible (X^3 - C a)) :
    Irreducible (X^6 - C a) := by
  apply X_pow_mul_sub_C_irreducible (n:=2) (m:=3) hm
  intro E _ _ x hx
  have hint : IsIntegral K x := not_not.mp fun h ↦ by
    simpa only [degree_zero, degree_X_pow_sub_C (by decide : 0 < 3),
      WithBot.natCast_ne_bot] using congrArg degree (hx.symm.trans (dif_neg h))
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  have hn := sq_nonneg (Algebra.norm K b)
  rw [← map_pow, hb, ← adjoin.powerBasis_gen hint,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly] at hn
  norm_num [minpoly_gen, hx, adjoin.powerBasis_dim] at hn
  linarith

lemma sextic_irreducible (k c : ℕ) (hl : k^3 < c) (hu : c < (k+1)^3) :
    Irreducible (X^6 + C (c:ℚ)) := by
  have hc : (0:ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have hm : Irreducible (X^3 - C (-(c:ℚ))) := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_three
    intro b hb
    apply noncube k c hl hu (-b)
    rw [show (-b)^3 = -(b^3) by ring, hb, neg_neg]
  rw [← sub_neg_eq_add, ← map_neg]
  exact neg_cubic_to_sextic _ (neg_neg_of_pos hc) hm


/-- The 2-part of the shifted sextic is exact, and the odd part is
one modulo four. Only the residue of x modulo 32 needs to be fixed. -/
lemma choose_class (n c : ℕ) (hc : c + n = (n+1)^6)
    (hs : n%8 = 3 ∨ n%8 = 2 ∨ n%16 = 6) :
    ∃ d r : ℕ, ((n%8 = 3 ∧ d = 1 ∧ r = 0) ∨ (n%8 = 2 ∧ d = 8) ∨
      (n%16 = 6 ∧ d = 4)) ∧ r < 32 ∧
      (r^6+c)%(4*d) = d := by
  rcases hs with h | h | h
  · refine ⟨1,0,.inl ⟨h,rfl,rfl⟩,by decide,?_⟩
    have hp := (show n+1 ≡ 4 [MOD 8] from by unfold Nat.ModEq; omega).pow 6
    unfold Nat.ModEq at hp
    norm_num at hp ⊢
    omega
  · have H : n%32 = 2 ∨ n%32 = 10 ∨ n%32 = 18 ∨ n%32 = 26 := by omega
    rcases H with a | a | a | a
    · refine ⟨8,7,.inr (.inl ⟨h,rfl⟩),by decide,?_⟩
      have hp := (show n+1 ≡ 3 [MOD 32] from by unfold Nat.ModEq; omega).pow 6
      unfold Nat.ModEq at hp
      norm_num at hp ⊢
      omega
    · refine ⟨8,5,.inr (.inl ⟨h,rfl⟩),by decide,?_⟩
      have hp := (show n+1 ≡ 11 [MOD 32] from by unfold Nat.ModEq; omega).pow 6
      unfold Nat.ModEq at hp
      norm_num at hp ⊢
      omega
    · refine ⟨8,1,.inr (.inl ⟨h,rfl⟩),by decide,?_⟩
      have hp := (show n+1 ≡ 19 [MOD 32] from by unfold Nat.ModEq; omega).pow 6
      unfold Nat.ModEq at hp
      norm_num at hp ⊢
      omega
    · refine ⟨8,3,.inr (.inl ⟨h,rfl⟩),by decide,?_⟩
      have hp := (show n+1 ≡ 27 [MOD 32] from by unfold Nat.ModEq; omega).pow 6
      unfold Nat.ModEq at hp
      norm_num at hp ⊢
      omega
  · refine ⟨4,3,.inr (.inr ⟨h,rfl⟩),by decide,?_⟩
    have hp := (show n+1 ≡ 7 [MOD 16] from by unfold Nat.ModEq; omega).pow 6
    unfold Nat.ModEq at hp
    norm_num at hp ⊢
    omega

lemma divide_two_part (x c r d : ℕ) (hd : d = 1 ∨ d = 4 ∨ d = 8)
    (hr : (r^6+c)%(4*d) = d) (hx : x ≡ r [MOD 32]) :
    ∃ u : ℕ, x^6+c = d*u ∧ u%4 = 1 := by
  have hdv : 4*d ∣ 32 := by rcases hd with rfl | rfl | rfl <;> decide
  have hx' := ((hx.pow 6).add_right c).of_dvd hdv
  have he := Nat.mod_add_div (x^6+c) (4*d)
  rw [show (x^6+c)%(4*d) = d from Eq.trans hx' hr] at he
  exact ⟨1+4*((x^6+c)/(4*d)), by linear_combination -he, by omega⟩


/-- Avoid all prime divisors of an arbitrary prescribed integer at once.
At an odd p take x = 1 if p divides the constant, and x = 0 otherwise. -/
lemma avoid_finite (c r d M : ℕ) (hd : d = 1 ∨ d = 4 ∨ d = 8)
    (hr : (r^6+c)%(4*d) = d) (hM : 0 < M) :
    ∃ x u : ℕ, x ≡ r [MOD 32] ∧ x^6+c = d*u ∧ u%4 = 1 ∧ u.Coprime (4*M) := by
  let S := insert 2 M.primeFactors
  let A := fun p : ℕ => if p = 2 then r else if p ∣ c then 1 else 0
  let e := fun p : ℕ => if p = 2 then 5 else 1
  have hp : ∀ p ∈ S, Nat.Prime p := by
    intro p h
    rcases Finset.mem_insert.mp h with rfl | hp
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hp
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset A (fun p => p ^ e p) S
    (fun p h => pow_ne_zero _ (hp p h).ne_zero)
    (fun p h q k hne => Nat.coprime_pow_primes _ _ (hp p h) (hp q k) hne)
  have hx2 : x ≡ r [MOD 32] := by
    simpa [A,e] using hx 2 (Finset.mem_insert_self _ _)
  obtain ⟨u,he,hu⟩ := divide_two_part x c r d hd hr hx2
  refine ⟨x,u,hx2,he,hu,Nat.coprime_of_dvd ?_⟩
  intro p hpp hpu hpm
  have hne : p ≠ 2 := by rintro rfl; omega
  have hpm' : p ∣ M := by
    rcases hpp.dvd_mul.mp hpm with hp4 | hpM
    · have hp2 : p ∣ 2 := hpp.dvd_of_dvd_pow (show p ∣ 2^2 from hp4)
      exact (hne ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp hp2)).elim
    · exact hpM
  have hps : p ∈ S :=
    Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hpp,hpm',hM.ne'⟩)
  have hx' : x ≡ (if p ∣ c then 1 else 0) [MOD p] := by
    simpa [A, e, hne] using hx p hps
  have hxdiv : p ∣ x^6+c := by rw [he]; exact dvd_mul_of_dvd_right hpu _
  have hbad := (((hx'.pow 6).add_right c).dvd_iff (dvd_refl p)).mp hxdiv
  by_cases hpc : p ∣ c
  · simp only [if_pos hpc, one_pow] at hbad
    exact hpp.not_dvd_one ((Nat.dvd_add_left hpc).mp hbad)
  · simp [hpc] at hbad


lemma small_norm (d : ℕ) (hd : d = 1 ∨ d = 4 ∨ d = 8) :
    ∃ a b : ℕ, d = a^2+b^2 := by
  rcases hd with rfl | rfl | rfl
  · exact ⟨1,0,rfl⟩
  · exact ⟨2,0,rfl⟩
  · exact ⟨2,2,rfl⟩

/-- Unconditional local solubility for every modulus. For the exceptional
classes we can even fix y = n+1. Use a prime congruent to the sieved
odd part modulo 4M, so that its two squares work modulo M. -/
lemma local_solution (n M : ℕ) (hM : 0 < M) :
    ∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 ≡ x^6 + y^6 [MOD M] := by
  by_cases hs : n%8 = 3 ∨ n%8 = 2 ∨ n%16 = 6
  · obtain ⟨c,k,hc,_,_⟩ := adjacent_cubes n (by omega)
    obtain ⟨d,r,hdr,_,hr⟩ := choose_class n c hc hs
    have hd : d = 1 ∨ d = 4 ∨ d = 8 := by omega
    obtain ⟨x,u,_,he,hu,huM⟩ := avoid_finite c r d M hd hr hM
    obtain ⟨p,_,hp,hpm⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by positivity) huM
    have hp4 : p%4 = 1 :=
      Eq.trans (hpm.of_dvd (show 4 ∣ 4*M from dvd_mul_right _ _)) hu
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
    obtain ⟨j,l,hjl⟩ := small_norm d hd
    obtain ⟨z,m,hzm⟩ := Nat.sq_add_sq_mul hjl hab.symm
    have hm := ((hpm.of_mul_left 4).mul_left d).add_left n
    rw [hzm, ← he, show n+(x^6+c) = x^6+(n+1)^6 by omega] at hm
    rcases le_total z m with h | h
    · exact ⟨m,x,n+1,z,h,by rwa [add_assoc]⟩
    · exact ⟨z,x,n+1,m,h,by rwa [add_assoc,add_comm (m^2)]⟩
  · obtain ⟨m,x,y,z,hzm,he⟩ := other_residues n (by omega) (by omega) (by omega)
    exact ⟨m,x,y,z,hzm,he ▸ Nat.ModEq.refl _⟩


/-- It suffices to test the inert primes only up to the square root,
including multiplicities. A larger inert factor would leave a cofactor
congruent to three mod four, but all its inert valuations are even. -/
lemma sqrt_sieve (u : ℕ) (hu : u%4 = 1)
    (hs : ∀ p : ℕ, p.Prime → p%4 = 3 → p^2 ≤ u → Even (padicValNat p u)) :
    ∃ a b : ℕ, u = a^2+b^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq hq3
  have hqp := Nat.prime_of_mem_primeFactors hq
  by_cases hsmall : q^2 ≤ u
  · exact hs q hqp hq3 hsmall
  exfalso
  obtain ⟨v,hv⟩ := Nat.dvd_of_mem_primeFactors hq
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv; omega
  have hlt : v < q := by
    by_contra! h
    exact hsmall (by rw [hv,sq]; exact Nat.mul_le_mul_left q h)
  have hv3 : v%4 = 3 := by
    rw [hv, Nat.mul_mod, hq3] at hu
    omega
  have hvnorm : ∃ a b : ℕ, v = a^2+b^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hp hp3
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpv := Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) (Nat.dvd_of_mem_primeFactors hp)
    have hps : p^2 ≤ u := by
      rw [hv,sq]
      exact Nat.mul_le_mul (by omega) hpv
    have hne : ¬ p ∣ q := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp h
      omega
    have : Fact p.Prime := ⟨hpp⟩
    have he := hs p hpp hp3 hps
    rwa [hv, padicValNat.mul hqp.ne_zero hv0,
      padicValNat.eq_zero_of_not_dvd hne, zero_add] at he
  obtain ⟨a,b,hab⟩ := hvnorm
  rw [hab,Nat.add_mod,Nat.pow_mod a,Nat.pow_mod b] at hv3
  have ha := Nat.mod_lt a (show 0 < 4 by decide)
  have hb := Nat.mod_lt b (show 0 < 4 by decide)
  interval_cases a%4 <;> interval_cases b%4 <;> norm_num at hv3


/-- The normalization at 2 does not sacrifice irreducibility. -/
lemma normalized_irreducible (c k r d : ℕ) (hl : k^3 < c) (hu : c < (k+1)^3)
    (hd : 0 < d) :
    Irreducible (((C (32:ℚ)*X + C (r:ℚ))^6 + C (c:ℚ)) * C (d:ℚ)⁻¹) := by
  let : Invertible (32:ℚ) := invertibleOfNonzero (by norm_num)
  have hp := (MulEquiv.irreducible_iff (algEquivCMulXAddC (32:ℚ) (r:ℚ))).mpr
    (sextic_irreducible k c hl hu)
  have hd' : IsUnit (C (d:ℚ)⁻¹) :=
    (isUnit_iff_ne_zero.mpr (by positivity : (d:ℚ)⁻¹ ≠ 0)).map C
  apply (irreducible_mul_isUnit hd').mpr
  simpa only [algEquivCMulXAddC_apply, map_add, map_pow, aeval_X, aeval_C, Polynomial.algebraMap_eq] using hp

/-- Pointwise integer values in the progression, with their residue at 2. -/
lemma on_progression (c r d t : ℕ) (hd : d = 1 ∨ d = 4 ∨ d = 8)
    (hr : (r^6+c)%(4*d) = d) :
    ∃ u : ℕ, (32*t+r)^6+c = d*u ∧ u%4 = 1 ∧
      eval (t:ℚ) (((C (32:ℚ)*X+C (r:ℚ))^6+C (c:ℚ))*C (d:ℚ)⁻¹) = (u:ℚ) := by
  obtain ⟨u,he,hu⟩ := divide_two_part (32*t+r) c r d hd hr
    (by unfold Nat.ModEq; omega)
  have hd0 : (d:ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have he' : (32*(t:ℚ)+r)^6+c = d*(u:ℚ) := by exact_mod_cast he
  refine ⟨u,he,hu,?_⟩
  simp only [eval_mul,eval_add,eval_pow,eval_C,eval_X,he']
  field_simp

lemma progression_avoidance (c r d : ℕ) (hd : d = 1 ∨ d = 4 ∨ d = 8)
    (hr : (r^6+c)%(4*d) = d) (hr32 : r < 32) :
    ∀ M : ℕ, 0 < M → ∃ t u : ℕ,
      eval (t:ℚ) (((C (32:ℚ)*X+C (r:ℚ))^6+C (c:ℚ))*C (d:ℚ)⁻¹) = (u:ℚ) ∧
      u.Coprime (4*M) := by
  intro M hM
  obtain ⟨x,u,hx,he,_,hco⟩ := avoid_finite c r d M hd hr hM
  obtain ⟨v,hv,_,heval⟩ := on_progression c r d (x/32) hd hr
  have hx' : 32*(x/32)+r = x := by unfold Nat.ModEq at hx; omega
  rw [hx',he] at hv
  have huv := Nat.eq_of_mul_eq_mul_left (show 0 < d by omega) hv
  exact ⟨x/32,v,heval,huv ▸ hco⟩


/-- A prime value suffices for the moving cutoff condition. No primality
requirement is imposed on either of the two open sieve steps. -/
lemma prime_passes_sieve {u : ℕ} (hu : u.Prime) :
    ∀ p : ℕ, p.Prime → p%4 = 3 → p^2 ≤ u → Even (padicValNat p u) := by
  intro p hp _ hle
  have hnd : ¬p ∣ u := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp hu).mp h
    have := hp.two_le
    nlinarith
  rw [padicValNat.eq_zero_of_not_dvd hnd]
  exact ⟨0,rfl⟩

/-- Given a surviving value, undo the normalization and order the squares. -/
lemma reconstruct (n c r d t u : ℕ) (hc : c+n = (n+1)^6)
    (hd : d = 1 ∨ d = 4 ∨ d = 8) (hr : (r^6+c)%(4*d) = d)
    (hev : eval (t:ℚ) (((C (32:ℚ)*X+C (r:ℚ))^6+C (c:ℚ))*C (d:ℚ)⁻¹) = (u:ℚ))
    (hs : ∀ p : ℕ, p.Prime → p%4 = 3 → p^2 ≤ u → Even (padicValNat p u)) :
    (∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6) := by
  obtain ⟨v,he,hv,hval⟩ := on_progression c r d t hd hr
  have hvu : v = u := by exact_mod_cast (hval.symm.trans hev)
  subst v
  obtain ⟨a,b,hab⟩ := sqrt_sieve u hv hs
  obtain ⟨s,l,hsl⟩ := small_norm d hd
  obtain ⟨z,m,hzm⟩ := Nat.sq_add_sq_mul hsl hab
  rcases le_total z m with h | h
  · exact ⟨m,32*t+r,n+1,z,h,by omega⟩
  · exact ⟨z,32*t+r,n+1,m,h,by omega⟩

/-- Odd inputs. The polynomial is (32t)^6+c without a power of two to
remove. Local avoidance is supplied for every fixed finite prime set.
The remaining task is to handle a cutoff depending on the value. -/
def H1 : Prop :=
  ∀ (n c : ℕ) (P : ℚ[X]), n%8 = 3 → c+n = (n+1)^6 →
    P = (C (32:ℚ)*X)^6 + C (c:ℚ) → Irreducible P →
    (∀ t : ℕ, ∃ u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧ u%4 = 1) →
    (∀ M : ℕ, 0 < M → ∃ t u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧ u.Coprime (4*M)) →
    ∃ t u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧
      ∀ p : ℕ, p.Prime → p%4 = 3 → p^2 ≤ u → Even (padicValNat p u)

/-- Even inputs outside the explicit families. Here remove exactly 4 or
8, then sieve a single arithmetic progression of the remaining base. -/
def H2 : Prop :=
  ∀ (n c r d : ℕ) (P : ℚ[X]),
    ((n%8 = 2 ∧ d = 8) ∨ (n%16 = 6 ∧ d = 4)) →
    ¬ (n%952 = 934 ∨ n%1544 = 1158 ∨ n%1608 = 702 ∨
        n%2856 = 2646 ∨ n%2952 = 2430 ∨ n%4824 = 1206) →
    c+n = (n+1)^6 → r < 32 → (r^6+c)%(4*d) = d →
    P = ((C (32:ℚ)*X+C (r:ℚ))^6+C (c:ℚ))*C (d:ℚ)⁻¹ → Irreducible P →
    (∀ t : ℕ, ∃ u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧ u%4 = 1) →
    (∀ M : ℕ, 0 < M → ∃ t u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧ u.Coprime (4*M)) →
    ∃ t u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧
      ∀ p : ℕ, p.Prime → p%4 = 3 → p^2 ≤ u → Even (padicValNat p u)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351832.main := by
  intro ho he n
  by_cases hcaught : n%952 = 934 ∨ n%1544 = 1158 ∨ n%1608 = 702 ∨
        n%2856 = 2646 ∨ n%2952 = 2430 ∨ n%4824 = 1206
  · exact more_classes n hcaught
  by_cases hs : n%8 = 3 ∨ n%8 = 2 ∨ n%16 = 6
  · obtain ⟨c,k,hc,hl,hu⟩ := adjacent_cubes n (by omega)
    obtain ⟨d,r,hdr,hr32,hr⟩ := choose_class n c hc hs
    have hd : d = 1 ∨ d = 4 ∨ d = 8 := by omega
    let P := ((C (32:ℚ)*X+C (r:ℚ))^6+C (c:ℚ))*C (d:ℚ)⁻¹
    have hir : Irreducible P := normalized_irreducible c k r d hl hu (by omega)
    have hv : ∀ t : ℕ, ∃ u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧ u%4 = 1 := by
      intro t
      obtain ⟨u,_,h₁,h₂⟩ := on_progression c r d t hd hr
      exact ⟨u,h₂,h₁⟩
    have hlocal := progression_avoidance c r d hd hr hr32
    suffices ∃ t u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧
        ∀ p : ℕ, p.Prime → p%4 = 3 → p^2 ≤ u → Even (padicValNat p u) by
      obtain ⟨t,u,hev,hsv⟩ := this
      exact reconstruct n c r d t u hc hd hr hev hsv
    rcases hdr with ⟨h₁,h₂,h₃⟩ | h
    · exact ho n c P h₁ hc (by simp [P,h₂,h₃]) hir hv hlocal
    · exact he n c r d P h hcaught hc hr32 hr rfl hir hv hlocal
  · exact other_residues n (by omega) (by omega) (by omega)

end OMA.R_oeis_a351832_R2
