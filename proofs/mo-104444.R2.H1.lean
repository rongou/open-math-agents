import OMAReductions.R_mo_104444_R2
-- Credit: @mrcoven94

/-!
# Short modular geometric progressions for two families of moduli

For Montgomery's question (https://mathoverflow.net/questions/104444), we refine
the cubic construction of @jh005479-sudo by counting only primes that can
contribute cube classes. For balanced products we use the Eisenstein norm.
-/

open OMA.S_mo_104444 OMA.R_mo_104444_R2

/-- The cubic norm cannot vanish when A is not a rational cube and q is
nonzero. The two eliminations produce a putative cube root with nonzero
denominator, entirely over the integers. -/
private theorem cubic_norm_ne {A q t u : ℤ} (hq : q ≠ 0)
    (noncube : ∀ x y : ℤ, y ≠ 0 → x^3 ≠ A*y^3) :
    u^3 + A*t^3 + A^2*q^3 - 3*A*q*t*u ≠ 0 := by
  intro zero
  let b := A*q^2-u*t
  let d := t^2-u*q
  by_cases dz : d = 0
  · have du : u*q=t^2 := by dsimp [d] at dz; linarith
    have vanish : (A*q^3-t^3)^2=0 := by
      calc
        _ = (u*q)^3+A*t^3*q^3+A^2*q^6 - 3*A*q^3*t*(u*q) := by rw [du]; ring
        _ = q^3*(u^3 + A*t^3 + A^2*q^3 - 3*A*q*t*u) := by ring
        _ = 0 := by rw [zero,mul_zero]
    have h := eq_zero_of_pow_eq_zero vanish
    apply noncube t q hq
    linarith
  · apply noncube b d dz
    have identity : b^3 - A*d^3 = (A*q^3-t^3)*(u^3+A*t^3+A^2*q^3-3*A*q*t*u) := by
      dsimp [b,d]; ring
    rw [zero,mul_zero] at identity
    linarith

/-- If a bounded rational noncube A has a modular cube root r, three
small initial lifts determine a nonsingular five-term progression with
height increased by a factor of at most max(1, |A|). -/
private theorem cubic_lifts (N : ℕ) (A q t u : ℤ) (r : ZMod N) (root : r^3 = (A:ZMod N))
    (hq : q ≠ 0) (ht : (t:ZMod N) = q*r) (hu : (u:ZMod N) = q*r^2)
    (noncube : ∀ x y : ℤ, y ≠ 0 → x^3 ≠ A*y^3) {B : ℤ}
    (bq : |q| ≤ B) (bt : |t| ≤ B) (bu : |u| ≤ B) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, |a i| ≤ max 1 |A| * B) ∧ hankelDet a ≠ 0 := by
  let a : Fin 5 → ℤ := ![q,t,u,A*q,A*t]
  have four : r^4 = (A:ZMod N)*r := by rw [show 4 = (3:ℕ)+1 by decide,pow_succ,root]
  refine ⟨a,⟨q,r,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> simp [a,Matrix.cons_val,ht,hu,root,four] <;> ring
  · intro i
    have b0 : 0 ≤ B := (abs_nonneg q).trans bq
    have base : B ≤ max 1 |A| * B := by
      calc _ = 1*B := by ring
           _ ≤ _ := by gcongr; exact le_max_left _ _
    have mult (x : ℤ) (hx : |x| ≤ B) : |A*x| ≤ max 1 |A| * B := by
      rw [abs_mul]
      gcongr; exact le_max_right _ _
    fin_cases i
    · exact bq.trans base
    · exact bt.trans base
    · exact bu.trans base
    · exact mult q bq
    · exact mult t bt
  · have det : hankelDet a = -(u^3+A*t^3+A^2*q^3-3*A*q*t*u) := by
      simp [a,hankelDet,Matrix.det_fin_three,Matrix.cons_val]; ring
    exact det.symm ▸ neg_ne_zero.mpr (cubic_norm_ne hq noncube)

/-- Two-dimensional simultaneous approximation in the residue square.
The grid has L² cells, each of side L², and N ≤ L³. -/
private theorem simultaneous (N L : ℕ) (hn : 0 < N) (hL : 0 < L) (size : N ≤ L^3)
    (r : ZMod N) : ∃ q t u : ℤ, q ≠ 0 ∧ |q| ≤ (L:ℤ)^2 ∧ |t| ≤ (L:ℤ)^2 ∧
      |u| ≤ (L:ℤ)^2 ∧ (t:ZMod N)=q*r ∧ (u:ZMod N)=q*r^2 := by
  have : NeZero N := ⟨hn.ne'⟩
  let side := L^2
  have sidepos : 0 < side := pow_pos hL _
  let slot (z : ZMod N) : Fin L := ⟨z.val / side, (Nat.div_lt_iff_lt_mul sidepos).2 (by
    calc z.val < N := z.val_lt
         _ ≤ L^3 := size
         _ = L*side := by dsimp [side]; ring)⟩
  let box (i : Fin (side+1)) := (slot ((i:ℕ)*r), slot ((i:ℕ)*r^2))
  have collision : ¬Function.Injective box := by
    intro inj
    have h := Fintype.card_le_of_injective box inj
    simp [side, pow_two] at h
  obtain ⟨i,j,same,diff⟩ := Function.not_injective_iff.mp collision
  have close {x y : ZMod N} (h : slot x = slot y) : |(x.val:ℤ)-y.val| ≤ (side:ℤ) := by
    have hdiv : x.val / side = y.val / side := congrArg Fin.val h
    have hx := Nat.mod_add_div x.val side
    have hy := Nat.mod_add_div y.val side
    rw [hdiv] at hx
    have xm := Nat.mod_lt x.val sidepos
    have ym := Nat.mod_lt y.val sidepos
    rw [abs_le]
    omega
  let q : ℤ := (i.val:ℤ)-j.val
  let t : ℤ := (((i:ℕ)*r).val:ℤ)-((j:ℕ)*r).val
  let u : ℤ := (((i:ℕ)*r^2).val:ℤ)-((j:ℕ)*r^2).val
  refine ⟨q,t,u,?_,?_,?_,?_,?_,?_⟩
  · intro eq
    apply diff
    apply Fin.ext
    dsimp [q] at eq
    omega
  · have hi := i.isLt
    have hj := j.isLt
    have bound : |q| ≤ (side:ℤ) := by dsimp [q]; rw [abs_le]; omega
    exact_mod_cast bound
  · simpa only [t,side,Nat.cast_pow] using close (congrArg Prod.fst same)
  · simpa only [u,side,Nat.cast_pow] using close (congrArg Prod.snd same)
  · dsimp [t,q]; push_cast; simp [sub_mul]
  · dsimp [u,q]; push_cast; simp [sub_mul]

/-- A bounded cubic nonresidue over ℚ that has a cube root modulo N
suffices for the optimal exponent, with an explicit uniform constant. -/
private theorem sharp_from_cubic (N : ℕ) (hn : 0 < N) (A : ℤ) (r : ZMod N)
    (root : r^3=(A:ZMod N)) (noncube : ∀ x y : ℤ, y ≠ 0 → x^3 ≠ A*y^3) :
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ (4*max 1 |(A:ℝ)|)*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0 := by
  let x : ℝ := (N:ℝ)^((1:ℝ)/3)
  have npos : 0 < (N:ℝ) := by exact_mod_cast hn
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have x1 : 1 ≤ x := Real.one_le_rpow n1 (by norm_num)
  have x0 : 0 < x := by linarith
  have power (j : ℕ) : x^j = (N:ℝ)^(((1:ℝ)/3)*j) :=
    (Real.rpow_mul_natCast npos.le _ j).symm
  have x3 : x^3 = N := by rw [power]; norm_num
  have x2 : x^2 = (N:ℝ)^((2:ℝ)/3) := by rw [power]; norm_num
  let L : ℕ := ⌈x⌉₊
  have low : x ≤ (L:ℝ) := Nat.le_ceil _
  have up : (L:ℝ) ≤ 2*x := by
    calc (L:ℝ) ≤ x+1 := (Nat.ceil_lt_add_one x0.le).le
         _ ≤ _ := by linarith
  have size : N ≤ L^3 := by
    have real : (N:ℝ) ≤ (L:ℝ)^3 := by rw [← x3]; gcongr
    exact_mod_cast real
  have Lpos : 0 < L := Nat.ceil_pos.mpr x0
  obtain ⟨q,t,u,hq,bq,bt,bu,ht,hu⟩ := simultaneous N L hn Lpos size r
  obtain ⟨a,gp,bound,nz⟩ := cubic_lifts N A q t u r root hq ht hu noncube bq bt bu
  refine ⟨a,gp,fun i => ?_,nz⟩
  rw [← x2]
  calc (|a i|:ℝ) ≤ max 1 |(A:ℝ)| * (L:ℝ)^2 := by exact_mod_cast bound i
       _ ≤ max 1 |(A:ℝ)| * (2*x)^2 := by gcongr
       _ = _ := by ring

/-- The cube kernel embeds into the product of the local cube kernels. -/
private theorem cube_kernel_product {G H K : Type*} [CommGroup G] [CommGroup H] [CommGroup K]
    [Finite H] [Finite K] (e : G ≃* H × K) :
    Nat.card (powMonoidHom 3 : G →* G).ker ≤
      Nat.card (powMonoidHom 3 : H →* H).ker * Nat.card (powMonoidHom 3 : K →* K).ker := by
  let toPair (x : (powMonoidHom 3 : G →* G).ker) :
      (powMonoidHom 3 : H →* H).ker × (powMonoidHom 3 : K →* K).ker := by
    have h : (x:G)^3=1 := x.property
    have mapped : (e (x:G))^3 = 1 := by rw [←map_pow,h,map_one]
    exact ⟨⟨(e x).1,congrArg Prod.fst mapped⟩,⟨(e x).2,congrArg Prod.snd mapped⟩⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective toPair
  intro x y h
  apply Subtype.ext
  apply e.injective
  exact Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h)

private def badPrimes (N : ℕ) :=
  N.primeFactors.filter (fun p => p = 3 ∨ 3 ∣ p - 1)

/-- Only primes equal to 3 or congruent to 1 modulo 3 can contribute cube classes. -/
private theorem cube_class_count (N : ℕ) (hn : 0 < N) :
    (powMonoidHom 3 : (ZMod N)ˣ →* (ZMod N)ˣ).range.index ≤ 3^(badPrimes N).card := by
  have : NeZero N := ⟨hn.ne'⟩
  rw [Subgroup.index_range]
  suffices general : ∀ M : ℕ, 0 < M →
      Nat.card (powMonoidHom 3 : (ZMod M)ˣ →* (ZMod M)ˣ).ker ≤ 3^(badPrimes M).card by
    exact general N hn
  apply Nat.recOnPosPrimePosCoprime
  · intro p e hp he _
    have : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [badPrimes, Nat.primeFactors_pow p he.ne', hp.primeFactors]
    by_cases bad : p = 3 ∨ 3 ∣ p - 1
    · have two : p ≠ 2 := by rintro rfl; norm_num at bad
      have := ZMod.isCyclic_units_of_prime_pow p hp two e
      simp only [Finset.filter_singleton, if_pos bad, Finset.card_singleton, pow_one,
        IsCyclic.card_powMonoidHom_ker]
      exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
    · have cp : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
        bad (.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm)
      let G := (ZMod (p^e))ˣ
      have cop : (Nat.card G).Coprime 3 := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp he]
        exact Nat.coprime_mul_iff_left.mpr ⟨cp.symm.pow_left _,
          (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => bad (.inr h)).symm⟩
      have inj : Function.Injective (powMonoidHom 3 : G →* G) := (powCoprime cop).injective
      rw [(MonoidHom.ker_eq_bot_iff _).mpr inj]
      simp [Finset.filter_singleton, bad]
  · omega
  · intro _
    simp [badPrimes, Nat.card_eq_fintype_card]
  · intro a b ha hb co iha ihb _
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    let e := (Units.mapEquiv (ZMod.chineseRemainder co).toMulEquiv).trans .prodUnits
    have dis : Disjoint (badPrimes a) (badPrimes b) :=
      co.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    unfold badPrimes at dis
    rw [badPrimes, Nat.primeFactors_mul (by omega) (by omega), Finset.filter_union,
      Finset.card_union_of_disjoint dis, pow_add]
    exact (cube_kernel_product e).trans (Nat.mul_le_mul (iha (by omega)) (ihb (by omega)))

/-- Distinct primes with exponents one and two give a rational noncube:
the valuation at the first prime is one modulo three. -/
private theorem two_primes_noncube {p z : ℕ} (hp : p.Prime) (hz : z.Prime) (distinct : p ≠ z)
    (x y : ℤ) (hy : y ≠ 0) : x^3 ≠ (p:ℤ)*z^2*y^3 := by
  intro eq
  have hy0 : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
  have h : x.natAbs^3 = p*z^2*y.natAbs^3 := by simpa [Int.natAbs_mul] using congrArg Int.natAbs eq
  have hx0 : x.natAbs ≠ 0 := by
    intro z0
    rw [z0] at h
    have positive := mul_pos (mul_pos hp.pos (pow_pos hz.pos 2)) (pow_pos (Nat.pos_of_ne_zero hy0) 3)
    omega
  have hz0 := Nat.factorization_eq_zero_of_not_dvd
    (show ¬ p ∣ z from fun d => distinct ((Nat.prime_dvd_prime_iff_eq hp hz).mp d))
  have f := congrArg (fun n : ℕ => n.factorization p) h
  simp [Nat.factorization_mul (mul_ne_zero hp.ne_zero (pow_ne_zero 2 hz.ne_zero)) (pow_ne_zero 3 hy0),
    Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 hz.ne_zero), Nat.factorization_pow,
    hp.factorization_self,hz0] at f
  omega

/-- At most k of the chosen primes divide N. The others occupy at most 3^k classes. -/
private theorem small_cubic_witness (N k : ℕ) (hn : 0 < N) (few : (badPrimes N).card ≤ k)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≡ 1 [MOD 3])
    (size : P.card = 3^k + k + 1) :
    ∃ A : ℕ, 0 < A ∧ A ≤ (P.sup id)^3 ∧ (∃ r : ZMod N, r^3 = A) ∧
      ∀ x y : ℤ, y ≠ 0 → x^3 ≠ (A:ℤ)*y^3 := by
  classical
  have : NeZero N := ⟨hn.ne'⟩
  let M := P.sup id
  let S := P \ N.primeFactors
  have plenty : 3^(badPrimes N).card < S.card := by
    have sub : P ∩ N.primeFactors ⊆ badPrimes N := by
      intro p hp
      obtain ⟨h, hN⟩ := Finset.mem_inter.mp hp
      obtain ⟨prime, mod⟩ := hP p h
      exact Finset.mem_filter.mpr ⟨hN, .inr ((Nat.modEq_iff_dvd' prime.pos).mp mod.symm)⟩
    have used := (Finset.card_le_card sub).trans few
    have total : S.card + (P ∩ N.primeFactors).card = P.card :=
      Finset.card_sdiff_add_card_inter _ _
    have bound := pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 3) few
    omega
  have facts (p : S) : p.val.Prime ∧ p.val ≤ M ∧ p.val.Coprime N := by
    obtain ⟨inP,notP⟩ := Finset.mem_sdiff.mp p.property
    have prime := (hP _ inP).1
    exact ⟨prime, Finset.le_sup (f := id) inP, prime.coprime_iff_not_dvd.mpr
      (fun d => notP (Nat.mem_primeFactors.mpr ⟨prime,d,hn.ne'⟩))⟩
  let G := (ZMod N)ˣ
  let H := (powMonoidHom 3 : G →* G).range
  let unit (p : S) : G := ZMod.unitOfCoprime p.val (facts p).2.2
  let cls (p : S) : G ⧸ H := QuotientGroup.mk (unit p)
  have collision : ¬ Function.Injective cls := by
    intro inj
    have bound := Nat.card_le_card_of_injective cls inj
    have cq : Nat.card (G ⧸ H) = H.index := rfl
    rw [cq,Nat.card_eq_fintype_card,Fintype.card_coe] at bound
    exact (not_le_of_gt plenty) (bound.trans (cube_class_count N hn))
  obtain ⟨x,y,same,neq⟩ := Function.not_injective_iff.mp collision
  have inH : (unit x)⁻¹ * unit y ∈ H := QuotientGroup.eq.mp same
  obtain ⟨v,hv⟩ := inH
  have root : (v*(unit x))^3 = (unit y)*(unit x)^2 := by
    rw [mul_pow,show v^3=(unit x)⁻¹*unit y from hv]
    calc
      _ = unit y*(unit x)^2*((unit x)⁻¹*unit x) := by rw [pow_succ (unit x) 2]; ac_rfl
      _ = _ := by simp
  refine ⟨y.val*x.val^2, mul_pos (facts y).1.pos (pow_pos (facts x).1.pos 2),?_,?_,?_⟩
  · calc _ ≤ M*M^2 := by gcongr <;> exact (facts _).2.1
         _ = _ := by ring
  · refine ⟨((v*unit x : G) : ZMod N),?_⟩
    let valG : G →* ZMod N := Units.coeHom _
    have rr := congrArg valG root
    change valG ((v*unit x)^3) = valG (unit y*(unit x)^2) at rr
    rw [map_pow,map_mul valG (unit y),map_pow] at rr
    change ((v*unit x : G):ZMod N)^3 = ((unit y:G):ZMod N) * ((unit x:G):ZMod N)^2 at rr
    have ev (p : S) : ((unit p:G):ZMod N) = p.val := ZMod.coe_unitOfCoprime _ _
    rw [ev,ev] at rr
    push_cast
    exact rr
  · intro q t ht
    exact_mod_cast two_primes_noncube (facts y).1 (facts x).1 (fun h => neq (Subtype.ext h.symm)) q t ht

private theorem bounded_bad_primes (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
    (badPrimes N).card ≤ k →
    ∃ a : Fin 5 → ℤ, (∃ c r : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*r^(i:ℕ)) ∧
      (∀ i : Fin 5, (|a i| : ℝ) ≤ C*(N:ℝ)^((2:ℝ)/3)) ∧ hankelDet a ≠ 0 := by
  have inf := Nat.infinite_setOfPred_prime_modEq_one (by decide : 3 ≠ 0)
  obtain ⟨P, hP, size⟩ := inf.exists_subset_card_eq (3^k + k + 1)
  let M : ℝ := max 1 ((P.sup id : ℕ) : ℝ)
  have one : 1 ≤ M := le_max_left _ _
  refine ⟨4*M^3, mul_pos (by norm_num) (pow_pos (by linarith) _), ?_⟩
  intro N hn few
  obtain ⟨A, pos, cap, ⟨r, root⟩, noncube⟩ :=
    small_cubic_witness N k hn few P (fun _ h => hP h) size
  apply enlarge _ (sharp_from_cubic N hn A r (by exact_mod_cast root) noncube)
  have ar : 1 ≤ (A:ℝ) := by exact_mod_cast pos
  push_cast
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ A), max_eq_right ar]
  have lim : (A:ℝ) ≤ M^3 := calc
    _ ≤ ((P.sup id : ℕ) : ℝ)^3 := by exact_mod_cast cap
    _ ≤ M^3 := by gcongr; exact le_max_right _ _
  gcongr

/-- A unit of order three modulo a prime power gives a root of the sixth
cyclotomic polynomial. Reduction modulo p rules out the trivial factor. -/
private theorem local_ratio {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hmod : p ≡ 1 [MOD 3]) : ∃ r : ZMod (p^e), r^2 - r + 1 = 0 := by
  have : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Fintype.card (ZMod (p^e))ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp he]
    exact dvd_mul_of_dvd_right ((Nat.modEq_iff_dvd' hp.pos).mp hmod.symm) _
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hd
  obtain ⟨cube, ne⟩ := orderOf_eq_prime_iff.mp hg
  let z := (g : ZMod (p^e))
  have hz : z^3 = 1 := by simpa [z] using congrArg Units.val cube
  have nz : z ≠ 1 := fun h => ne (Units.ext h)
  let f := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have unit (a : ZMod (p^e)) : IsUnit a ↔ f a ≠ 0 := by
    have h := ZMod.isUnit_natCast_iff_not_dvd_pow (a := a.val) hp he
    rw [ZMod.natCast_zmod_val] at h
    rw [h, ← ZMod.natCast_eq_zero_iff, ← map_natCast f, ZMod.natCast_zmod_val]
  have fac : (z - 1) * (z^2 + z + 1) = 0 := by linear_combination hz
  have hu : IsUnit (z - 1) := by
    rw [unit, map_sub, map_one, sub_ne_zero]
    intro h
    have h3 : (3 : ZMod p) ≠ 0 := by
      have ne3 : p ≠ 3 := by rintro rfl; exact (by decide : ¬ 3 ≡ 1 [MOD 3]) hmod
      exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 3 p).mp
        (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ne3))
    have hu' : IsUnit (z^2 + z + 1) := by
      rw [unit, map_add, map_add, map_pow, h, map_one]
      convert h3 using 1
      ring
    exact nz (sub_eq_zero.mp (hu'.mul_right_cancel (fac.trans (zero_mul _).symm)))
  refine ⟨-z, ?_⟩
  have hz' := hu.mul_left_cancel (fac.trans (mul_zero _).symm)
  linear_combination hz'

private theorem ratio_exists : ∀ v : ℕ, 0 < v →
    (∀ p ∈ v.primeFactors, p ≡ 1 [MOD 3]) → ∃ r : ZMod v, r^2 - r + 1 = 0 := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p e hp he _ h
    exact local_ratio hp he (h p (by rw [Nat.primeFactors_pow p he.ne', hp.primeFactors]; simp))
  · omega
  · exact fun _ _ => ⟨0, Subsingleton.elim _ _⟩
  · intro a b ha hb cop iha ihb hn h
    obtain ⟨x, hx⟩ := iha (by omega) fun p hp =>
      h p (Nat.primeFactors_mono (dvd_mul_right a b) hn.ne' hp)
    obtain ⟨y, hy⟩ := ihb (by omega) fun p hp =>
      h p (Nat.primeFactors_mono (dvd_mul_left b a) hn.ne' hp)
    let e := ZMod.chineseRemainder cop
    refine ⟨e.symm (x,y), e.injective ?_⟩
    rw [map_add, map_sub, map_pow, e.apply_symm_apply, map_one, map_zero]
    exact Prod.ext hx hy

/-- A collision in the square grid gives a short vector on the line x = r y. -/
private theorem short_vector {v : ℕ} (hv : 0 < v) (r : ZMod v) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x^2 ≤ v ∧ y^2 ≤ v ∧ (x : ZMod v) = y*r := by
  have : NeZero v := ⟨hv.ne'⟩
  let s := v.sqrt
  let f (i : Fin (s+1) × Fin (s+1)) : ZMod v := i.1.val - i.2.val*r
  have hcard : Fintype.card (ZMod v) < Fintype.card (Fin (s+1) × Fin (s+1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt v
  obtain ⟨a, b, hab, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have bound (i j : Fin (s+1)) : ((i.val : ℤ) - j.val)^2 ≤ v := by
    have h : |(i.val : ℤ) - j.val| ≤ s := by rw [abs_le]; omega
    rw [← sq_abs]
    calc
      _ ≤ (s:ℤ)^2 := by gcongr
      _ ≤ v := by rw [sq]; exact_mod_cast Nat.sqrt_le v
  refine ⟨(a.1.val : ℤ) - b.1.val, (a.2.val : ℤ) - b.2.val, ?_, bound _ _, bound _ _, ?_⟩
  · by_contra! h
    exact hab (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · dsimp [f] at eq
    push_cast
    linear_combination eq

private theorem norm_not_two (x y : ℤ) {v : ℕ} (odd : ¬ 2 ∣ v) :
    x^2 - x*y + y^2 ≠ 2*v := by
  have test : ∀ a b : ZMod 4, a^2 - a*b + b^2 ≠ 2 := by decide
  intro h
  apply test x y
  have hv : ((4:ℕ):ℤ) ∣ 2*(v:ℤ) - 2 := by omega
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← h] at hv
  push_cast at hv
  exact sub_eq_zero.mp hv

private theorem norm_not_three {v : ℕ} (hv : 1 < v) (h3 : ¬ 3 ∣ v)
    {r : ZMod v} (hr : r^2 - r + 1 = 0) {x y : ℤ} (hx : x^2 ≤ v) (hy : y^2 ≤ v)
    (line : (x : ZMod v) = y*r) : x^2 - x*y + y^2 ≠ 3*v := by
  intro h
  have hsum : x + y = 0 := by nlinarith [sq_nonneg (x+y)]
  have hs : x^2 = v := by rw [show y = -x by omega] at h; nlinarith
  have unit : IsUnit (3 : ZMod v) := by
    exact_mod_cast ZMod.isUnit_prime_of_not_dvd Nat.prime_three h3
  have hzero : (x : ZMod v) = 0 := by
    rw [show y = -x by omega, Int.cast_neg] at line
    apply unit.mul_left_cancel
    linear_combination (2 - r)*line + (x : ZMod v)*hr
  have div := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have xp : 0 < |x| := abs_pos.mpr (by intro e; rw [e] at hs; norm_num at hs; omega)
  have big := Int.le_of_dvd xp ((dvd_abs _ _).mpr div)
  nlinarith [sq_abs x, show (1:ℤ) < v by omega]

/-- Factoring the norm along the modular line gives a Bézout identity
once its value is exactly v. -/
private theorem primitive_of_line {v : ℕ} (hv : 0 < v) {r : ZMod v} (hr : r^2 - r + 1 = 0)
    {x y : ℤ} (line : (x : ZMod v) = y*r) (norm : x^2 - x*y + y^2 = v) :
    IsCoprime x y := by
  let t : ℤ := ZMod.cast r
  have ht : (t : ZMod v) = r := ZMod.intCast_zmod_cast r
  have d₁ : (v:ℤ) ∣ x - y*t := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ht, line, sub_self]
  have d₂ : (v:ℤ) ∣ t^2 - t + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rwa [ht]
  obtain ⟨a, ha⟩ := d₁
  obtain ⟨b, hb⟩ := d₂
  refine ⟨a, a*(t-1) + b*y, ?_⟩
  apply mul_left_cancel₀ (show (v:ℤ) ≠ 0 by positivity)
  linear_combination norm - (x+(t-1)*y)*ha - y^2*hb

/-- The positive norm is a multiple of v and at most 3v. Parity excludes
2v, and the equality case at 3v would force the short vector to vanish. -/
private theorem primitive_norm (v : ℕ) (hv : 0 < v)
    (h : ∀ p ∈ v.primeFactors, p ≡ 1 [MOD 3]) :
    ∃ x y : ℤ, x^2 - x*y + y^2 = v ∧ IsCoprime x y := by
  by_cases one : v = 1
  · subst v
    exact ⟨1, 0, by norm_num, isCoprime_one_left⟩
  have h2 : ¬ 2 ∣ v := fun d => (by decide : ¬ 2 ≡ 1 [MOD 3])
    (h 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, d, hv.ne'⟩))
  have h3 : ¬ 3 ∣ v := fun d => (by decide : ¬ 3 ≡ 1 [MOD 3])
    (h 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, d, hv.ne'⟩))
  obtain ⟨r, hr⟩ := ratio_exists v hv h
  obtain ⟨x, y, ne, hx, hy, line⟩ := short_vector hv r
  have dvd : (v:ℤ) ∣ x^2 - x*y + y^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [line]
    linear_combination (y : ZMod v)^2 * hr
  have pos : 0 < x^2 - x*y + y^2 := by
    rcases ne with ex | ey
    · nlinarith [sq_pos_of_ne_zero ex, sq_nonneg (x-y)]
    · nlinarith [sq_pos_of_ne_zero ey, sq_nonneg (x-y)]
  have upper : x^2 - x*y + y^2 < 3*v := lt_of_le_of_ne
    (by nlinarith [sq_nonneg (x+y)]) (norm_not_three (by omega) h3 hr hx hy line)
  obtain ⟨m, hm⟩ := dvd
  have mv : 0 < (v:ℤ) := by positivity
  have mp : 0 < m := pos_of_mul_pos_right (hm ▸ pos : 0 < (v:ℤ)*m) mv.le
  have ml : m < 3 := lt_of_mul_lt_mul_left (by linarith : (v:ℤ)*m < (v:ℤ)*3) mv.le
  have norm : x^2 - x*y + y^2 = v := by
    interval_cases m
    · simpa using hm
    · exact (norm_not_two x y h2 (by linarith)).elim
  exact ⟨x, y, norm, primitive_of_line hv hr line norm⟩

private theorem ratio_of_primitive {v : ℕ} {x y : ℤ}
    (norm : x^2 - x*y + y^2 = v) (cop : IsCoprime x y) :
    ∃ r : ZMod v, (y : ZMod v)*r = x ∧ r^2 = r-1 ∧ r^3 = -1 ∧ r^4 = -r := by
  have uy : IsUnit (y : ZMod v) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, ← norm,
      show x^2 - x*y + y^2 = x^2 + (y-x)*y by ring]
    exact (cop.pow_left (m := 2)).add_mul_right_left _
  obtain ⟨z, hz⟩ := uy.exists_right_inv
  let r := (x : ZMod v) * z
  have line : (y : ZMod v)*r = x := by
    dsimp [r]
    rw [mul_left_comm, hz, mul_one]
  have eq : (x : ZMod v)^2 - x*y + y^2 = 0 := by
    simpa using congrArg (fun n : ℤ => (n : ZMod v)) norm
  have sq : r^2 = r-1 := by
    apply (uy.pow 2).mul_left_cancel
    rw [← line] at eq
    linear_combination eq
  have cube : r^3 = -1 := by linear_combination (r+1)*sq
  exact ⟨r, line, sq, cube, by rw [pow_succ, cube, neg_one_mul]⟩

private def terms (u v : ℕ) (x y : ℤ) : Fin 5 → ℤ :=
  ![(u:ℤ)*y + v, (u:ℤ)*x, (u:ℤ)*(x-y), -(u:ℤ)*y, -(u:ℤ)*x]

/-- The ratio is zero modulo u. Modulo v, the ratio is x divided by y. -/
private theorem terms_gp {u v : ℕ} (uv : u.Coprime v) {x y : ℤ}
    (norm : x^2 - x*y + y^2 = v) (cop : IsCoprime x y) :
    ∃ c m : ZMod (u*v), ∀ i : Fin 5, (terms u v x y i : ZMod (u*v)) = c*m^(i:ℕ) := by
  obtain ⟨r, line, sq, cube, four⟩ := ratio_of_primitive norm cop
  let e := ZMod.chineseRemainder uv
  refine ⟨e.symm (v, (u:ZMod v)*y), e.symm (0,r), fun i => e.injective ?_⟩
  rw [map_intCast, map_mul, map_pow, e.apply_symm_apply, e.apply_symm_apply]
  apply Prod.ext
  · change (terms u v x y i : ZMod u) = (v : ZMod u)*0^(i:ℕ)
    fin_cases i <;> norm_num [terms, Matrix.cons_val]
  · change (terms u v x y i : ZMod v) = (u:ZMod v)*y*r^(i:ℕ)
    fin_cases i <;> simp [terms, Matrix.cons_val, sq, cube, four, ← line] <;> ring

private theorem terms_det {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {x y : ℤ}
    (norm : x^2 - x*y + y^2 = v) : hankelDet (terms u v x y) ≠ 0 := by
  have det : hankelDet (terms u v x y) = -((u:ℤ)^2 * (v:ℤ)^2) := by
    simp [terms, hankelDet, Matrix.det_fin_three, Matrix.cons_val]
    linear_combination -((u:ℤ)^2 * v)*norm
  rw [det]
  exact neg_ne_zero.mpr (by positivity)

/-- Compare cubes for v and sixth powers for the three scaled coordinates. -/
private theorem height_estimates {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (lo : u^2 ≤ 4*v) (hi : v ≤ 4*u^2) :
    v ≤ 2*(u*v)^((2:ℝ)/3) ∧
    ∀ z : ℝ, z^2 ≤ 2*v → |u*z| ≤ 2*(u*v)^((2:ℝ)/3) := by
  let w := (u*v)^((2:ℝ)/3)
  have w0 : 0 ≤ w := by unfold w; positivity
  have w3 : w^3 = (u*v)^2 := by
    unfold w
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  constructor
  · apply (pow_le_pow_iff_left₀ hv (show 0 ≤ 2*w by positivity) (by decide : 3 ≠ 0)).mp
    calc
      v^3 = v*v^2 := by ring
      _ ≤ (4*u^2)*v^2 := by gcongr
      _ = 4*w^3 := by rw [w3]; ring
      _ ≤ (2*w)^3 := by nlinarith [pow_nonneg w0 3]
  · intro z hz
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) (show 0 ≤ 2*w by positivity)
      (by decide : 6 ≠ 0)).mp
    calc
      |u*z|^6 = (u^2*z^2)^3 := by rw [← mul_pow, ← sq_abs (u*z)]; ring
      _ ≤ (u^2*(2*v))^3 := by gcongr
      _ = 8*u^2*(u^4*v^3) := by ring
      _ ≤ 8*(4*v)*(u^4*v^3) := by gcongr
      _ = 32*(w^3)^2 := by rw [w3]; ring
      _ ≤ (2*w)^6 := by nlinarith [sq_nonneg (w^3)]

private theorem terms_height {u v : ℕ} (lo : u^2 ≤ 4*v) (hi : v ≤ 4*u^2)
    {x y : ℤ} (norm : x^2 - x*y + y^2 = v) (i : Fin 5) :
    (|terms u v x y i| : ℝ) ≤ 4*((u*v : ℕ):ℝ)^((2:ℝ)/3) := by
  have eq : (x:ℝ)^2 - x*y + (y:ℝ)^2 = v := by exact_mod_cast norm
  have lv : (u:ℝ)^2 ≤ 4*v := by exact_mod_cast lo
  have uv : (v:ℝ) ≤ 4*(u:ℝ)^2 := by exact_mod_cast hi
  obtain ⟨bv, bound⟩ := height_estimates (by positivity) (by positivity) lv uv
  have bx := bound x (by nlinarith [sq_nonneg ((x:ℝ)-2*y)])
  have by' := bound y (by nlinarith [sq_nonneg ((y:ℝ)-2*x)])
  have bd := bound (x-y) (by nlinarith [sq_nonneg ((x:ℝ)+y)])
  have w0 : 0 ≤ ((u:ℝ)*v)^((2:ℝ)/3) := by positivity
  fin_cases i <;> simp only [terms] <;> push_cast
  · apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (show 0 ≤ (v:ℝ) by positivity)]
    linarith
  · linarith
  · linarith
  · rw [neg_mul, abs_neg]; linarith
  · rw [neg_mul, abs_neg]; linarith

/-- The cubic and Eisenstein constructions give a common bound for the two cases of H1. -/
theorem OMA.solution : OMA.R_mo_104444_R2.H1 := by
  intro k
  obtain ⟨C, pos, small⟩ := bounded_bad_primes k
  refine ⟨max C 4, pos.trans_le (le_max_left ..), ?_⟩
  rintro N hn _ (few | ⟨u, v, rfl, hu, hv, uv, lo, hi, primes⟩)
  · exact enlarge (le_max_left ..) (small N (by omega) few)
  · obtain ⟨x, y, norm, cop⟩ := primitive_norm v hv primes
    apply enlarge (le_max_right C 4)
    exact ⟨terms u v x y, terms_gp uv norm cop, terms_height lo hi norm, terms_det hu hv norm⟩
