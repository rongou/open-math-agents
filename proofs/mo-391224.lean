import OMAStatements.S_mo_391224

open OMA.S_mo_391224
open MvPolynomial

namespace OMA.P_mo_391224

lemma powers {R : Type*} [CommRing R] [IsDomain R] (q : ℕ) (hq : 0 < q)
    (t y z w : R) (h1 : y ^ (q+1) = z^q) (h2 : z^(q+1) = w^q)
    (h3 : y*w = t*z^2) :
    (y=0 ∧ z=0 ∧ w=0) ∨
      (y=t^(q*q) ∧ z=t^(q*(q+1)) ∧ w=t^((q+1)*(q+1))) := by
  by_cases hy : y = 0
  · have hz : z = 0 := by
      have h : z^q = 0 := by rw [← h1, hy, zero_pow (by omega)]
      by_contra H; exact pow_ne_zero q H h
    have hw : w = 0 := by
      have h : w^q = 0 := by rw [← h2, hz, zero_pow (by omega)]
      by_contra H; exact pow_ne_zero q H h
    exact Or.inl ⟨hy,hz,hw⟩
  have hz : z ≠ 0 := by
    intro h
    exact (pow_ne_zero (q+1) hy) (by rw [h1,h,zero_pow (by omega)])
  have H : t^q * z^q = y^q*z := by
    apply mul_right_cancel₀ (pow_ne_zero q hz)
    calc
      t^q*z^q*z^q = (t*z^2)^q := by rw [mul_pow, ← pow_mul, show 2*q=q+q by omega, pow_add]; ring
      _ = (y*w)^q := by rw [h3]
      _ = y^q*z*z^q := by rw [mul_pow, ← h2, pow_succ]; ring
  have hz' : z = t^q*y := by
    apply mul_left_cancel₀ (pow_ne_zero q hy)
    rw [← H, ← h1, pow_succ]
    ring
  have hy' : y = t^(q*q) := by
    apply mul_left_cancel₀ (pow_ne_zero q hy)
    rw [← pow_succ, h1, hz', mul_pow, ← pow_mul]
    ring
  have hw' : w = t^(q+q+1)*y := by
    apply mul_left_cancel₀ hy
    rw [h3, hz', mul_pow, pow_add, pow_succ, pow_add, ← pow_mul]
    ring
  right
  refine ⟨hy', ?_, ?_⟩
  · rw [hz', hy', ← pow_add] <;> congr 1 <;> ring
  · rw [hw', hy', ← pow_add] <;> congr 1 <;> ring

lemma degEq {K : Type*} [Field K] (m n : ℕ) (hn : 4 ≤ n) :
    ∀ f ∈ equations K m hn, f.totalDegree ≤ m+2 := by
  intro f hf
  simp only [equations, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
    Set.mem_setOf_eq] at hf
  rcases hf with (rfl | rfl | rfl) | ⟨i, _, rfl⟩
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X_pow])
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X_pow])
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
    · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X_pow])
  · simp [totalDegree_X]

lemma equalC {K : Type*} [Field K] (m n : ℕ) (hn : 4 ≤ n) :
    let P := RingHom.ker (graphMap K m n)
    let L := RingHom.ker (axisMap K n)
    Ideal.span (equations K m hn) ≤ P ∧ Ideal.span (equations K m hn) ≤ L := by
  dsimp
  constructor <;> apply Ideal.span_le.mpr <;> intro f hf <;>
    simp only [equations, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
      Set.mem_setOf_eq] at hf <;>
    rcases hf with (rfl | rfl | rfl) | ⟨i, hi, rfl⟩
  · simp [graphMap, a, b, ← pow_mul] <;> congr 1 <;> ring
  · simp [graphMap, b, c, ← pow_mul] <;> congr 1 <;> ring
  · simp [graphMap, a,b,c, ← pow_mul, ← pow_add] <;> congr 1 <;> ring
  · simp [graphMap, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
      show i.val ≠ 2 by omega, show i.val ≠ 3 by omega]
  · simp [axisMap]
  · simp [axisMap]
  · simp [axisMap]
  · simp [axisMap, show i.val ≠ 0 by omega]

lemma above {K : Type*} [Field K] (m n : ℕ) (hn : 4 ≤ n) (Q : Ideal (Ambient K n))
    [Q.IsPrime] (hQ : Ideal.span (equations K m hn) ≤ Q) :
    RingHom.ker (graphMap K m n) ≤ Q ∨ RingHom.ker (axisMap K n) ≤ Q := by
  let F := Ideal.Quotient.mk Q
  let i := Fin.castLE hn
  let x := F (X (i 0))
  let y := F (X (i 1))
  let z := F (X (i 2))
  let w := F (X (i 3))
  have h1 : y^(m+2) = z^(m+1) := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hQ (Ideal.subset_span (show
      X (i 1)^(m+2)-X (i 2)^(m+1) ∈ equations K m hn by simp [equations,i])))
    simpa [x,y,z,w,F, map_sub, map_pow, sub_eq_zero] using h
  have h2 : z^(m+2) = w^(m+1) := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hQ (Ideal.subset_span (show
      X (i 2)^(m+2)-X (i 3)^(m+1) ∈ equations K m hn by simp [equations,i])))
    simpa [z,w,F, map_sub, map_pow, sub_eq_zero] using h
  have h3 : y*w = x^m*z^2 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hQ (Ideal.subset_span (show
      X (i 1)*X (i 3)-X (i 0)^m*X (i 2)^2 ∈ equations K m hn by simp [equations,i])))
    simpa [x,y,z,w,F, map_sub, map_mul,map_pow,sub_eq_zero] using h
  have h4 : ∀ j : Fin n, 4 ≤ j.val → F (X j) = 0 := by
    intro j hj
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hQ (Ideal.subset_span
      (Set.mem_union_right _ ⟨j,hj,rfl⟩)))
  let E := Polynomial.eval₂RingHom (F.comp MvPolynomial.C) x
  have hEX : E Polynomial.X = x := by simp [E,Polynomial.coe_eval₂RingHom]
  have hcases (j : Fin n) : j=i 0 ∨ j=i 1 ∨ j=i 2 ∨ j=i 3 ∨ 4 ≤ j.val := by
    have h (k : Fin 4) : (i k).val = k.val := rfl
    simp only [Fin.ext_iff, h]
    change j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ 4 ≤ j.val
    omega
  rcases powers (m+1) (by omega) (x^m) y z w h1 h2 h3 with ⟨hy,hz,hw⟩ | ⟨hy,hz,hw⟩
  · right
    have he : F = E.comp (axisMap K n) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [E,axisMap,Polynomial.coe_eval₂RingHom]
      · intro j
        rcases hcases j with rfl | rfl | rfl | rfl | hj
        · simp [E,axisMap,i,Polynomial.coe_eval₂RingHom,x]
        · simpa [E,axisMap,i,Polynomial.coe_eval₂RingHom,y] using hy
        · simpa [E,axisMap,i,Polynomial.coe_eval₂RingHom,z] using hz
        · simpa [E,axisMap,i,Polynomial.coe_eval₂RingHom,w] using hw
        · simpa [E,axisMap,Polynomial.coe_eval₂RingHom, show j.val ≠ 0 by omega] using h4 j hj

    intro f hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change F f = 0
    rw [he, RingHom.comp_apply, RingHom.mem_ker.mp hf, map_zero]
  · left
    have he : F = E.comp (graphMap K m n) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [E,graphMap,Polynomial.coe_eval₂RingHom]
      · intro j
        rcases hcases j with rfl | rfl | rfl | rfl | hj
        · simp [E,graphMap,i,Polynomial.coe_eval₂RingHom,x]
        · change y = E (graphMap K m n (X (i 1)))
          rw [hy, show graphMap K m n (X (i 1)) = Polynomial.X ^ a m by simp [graphMap,i],
            map_pow, hEX, ← pow_mul]
          apply congrArg (fun e : ℕ => x^e)
          unfold a
          ring
        · change z = E (graphMap K m n (X (i 2)))
          rw [hz, show graphMap K m n (X (i 2)) = Polynomial.X ^ b m by simp [graphMap,i],
            map_pow, hEX, ← pow_mul]
          apply congrArg (fun e : ℕ => x^e)
          unfold b
          ring
        · change w = E (graphMap K m n (X (i 3)))
          rw [hw, show graphMap K m n (X (i 3)) = Polynomial.X ^ c m by simp [graphMap,i],
            map_pow, hEX, ← pow_mul]
          apply congrArg (fun e : ℕ => x^e)
          unfold c
          ring
        · simpa [E,graphMap,Polynomial.coe_eval₂RingHom, show j.val ≠ 0 by omega,
            show j.val ≠ 1 by omega,show j.val ≠ 2 by omega,show j.val ≠ 3 by omega] using h4 j hj

    intro f hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change F f = 0
    rw [he, RingHom.comp_apply, RingHom.mem_ker.mp hf, map_zero]

lemma dimKer {K : Type*} [Field K] {n : ℕ} (F : Ambient K n →+* Polynomial K)
    (hC : ∀ r, F (C r) = Polynomial.C r) (hX : ∃ i, F (X i) = Polynomial.X) :
    ringKrullDim (Ambient K n ⧸ RingHom.ker F) = 1 := by
  obtain ⟨i,hi⟩ := hX
  have hs : Function.Surjective F := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨u,rfl⟩ := hp
      obtain ⟨v,rfl⟩ := hq
      exact ⟨u+v,by simp⟩
    | monomial k r =>
      exact ⟨C r * X i ^ k, by simp [hC,hi,Polynomial.C_mul_X_pow_eq_monomial]⟩
  rw [ringKrullDim_eq_of_ringEquiv (F.quotientKerEquivOfSurjective hs),
    Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add]

lemma axisDeg {K : Type*} [Field K] {n : ℕ} (f : Ambient K n) :
    (axisMap K n f).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [axisMap,eval₂Hom_monomial,Finsupp.prod]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C,zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i hi => Polynomial.natDegree_pow_le.trans ?_).trans (le_totalDegree hd)
  split_ifs <;> simp

lemma low {K : Type*} [Field K] {n m : ℕ} (f : Ambient K n)
    (hf : f.totalDegree < a m) (hg : graphMap K m n f = 0) :
    axisMap K n f = 0 := by
  let J : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ a m}
  let M := Ideal.Quotient.mk J
  have h : M.comp (graphMap K m n) = M.comp (axisMap K n) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [graphMap,axisMap]
    · intro i
      simp only [RingHom.comp_apply,graphMap,axisMap,eval₂Hom_X']
      split_ifs with h0 h1 h2 h3 <;> try rfl
      all_goals
        rw [map_zero,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
        <;> apply pow_dvd_pow <;> simp only [a,b,c]
        all_goals first
          | (rw [pow_two, ← mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))
          | (apply Nat.mul_le_mul_left; gcongr <;> omega)
  have hd : Polynomial.X ^ a m ∣ axisMap K n f := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change M (axisMap K n f) = 0
    rw [← RingHom.comp_apply, ← h,RingHom.comp_apply,hg,map_zero]
  by_contra hn
  have := Polynomial.natDegree_le_of_dvd hd hn
  rw [Polynomial.natDegree_X_pow] at this
  exact (not_le_of_gt hf) (this.trans (axisDeg f))

lemma pairMin {R : Type*} [CommRing R] {I P L : Ideal R}
    [P.IsPrime] [L.IsPrime] (hp : I ≤ P) (hl : I ≤ L)
    (hpl : ¬ P ≤ L) (hlp : ¬ L ≤ P)
    (h : ∀ Q : Ideal R, Q.IsPrime → I ≤ Q → P ≤ Q ∨ L ≤ Q) :
    I.minimalPrimes = {P,L} := by
  ext Q
  constructor
  · intro hQ
    rcases h Q hQ.1.1 hQ.1.2 with hpq | hlq
    · exact Set.mem_insert_iff.mpr (Or.inl (le_antisymm (hQ.2 ⟨inferInstance,hp⟩ hpq) hpq))
    · exact Set.mem_insert_iff.mpr (Or.inr (le_antisymm (hQ.2 ⟨inferInstance,hl⟩ hlq) hlq))
  · intro hQ
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hQ
    rcases hQ with rfl | rfl
    · refine ⟨⟨inferInstance,hp⟩,fun Q hQ hle => ?_⟩
      exact (h Q hQ.1 hQ.2).resolve_right (fun h' => hlp (h'.trans hle))
    · refine ⟨⟨inferInstance,hl⟩,fun Q hQ hle => ?_⟩
      exact (h Q hQ.1 hQ.2).resolve_left (fun h' => hpl (h'.trans hle))

lemma family {K : Type*} [Field K] (m n : ℕ) (hn : 4 ≤ n) :
    let S := equations K m hn
    let P := RingHom.ker (graphMap K m n)
    let L := RingHom.ker (axisMap K n)
    (∀ f ∈ S, f.totalDegree ≤ m + 2) ∧
      (Ideal.span S).minimalPrimes = {P,L} ∧ P ≠ L ∧
      ringKrullDim (Ambient K n ⧸ P) = 1 ∧ ringKrullDim (Ambient K n ⧸ L) = 1 ∧
      ∀ T : Set (Ambient K n), OnlyTopComponent (Ideal.span S ⊔ Ideal.span T) P →
        ∃ f ∈ T, a m ≤ f.totalDegree := by
  dsimp only
  let S := equations K m hn
  let P := RingHom.ker (graphMap K m n)
  let L := RingHom.ker (axisMap K n)
  let i := Fin.castLE hn
  have : P.IsPrime := RingHom.ker_isPrime _
  have : L.IsPrime := RingHom.ker_isPrime _
  obtain ⟨hp,hl⟩ := equalC (K := K) m n hn
  have hpl : ¬ P ≤ L := by
    intro H
    have h : X (i 1) - X (i 0)^a m ∈ P := by simp [P,graphMap,i]
    have h' := H h
    simp [L,axisMap,i,Polynomial.X_ne_zero] at h'
  have hlp : ¬ L ≤ P := by
    intro H
    have h : X (i 1) ∈ L := by simp [L,axisMap,i]
    have h' := H h
    simp [P,graphMap,i,Polynomial.X_ne_zero] at h'
  have hne : P ≠ L := fun h => hpl h.le
  have hdP : ringKrullDim (Ambient K n ⧸ P) = 1 :=
    dimKer _ (by simp [graphMap]) ⟨i 0,by simp [graphMap,i]⟩
  have hdL : ringKrullDim (Ambient K n ⧸ L) = 1 :=
    dimKer _ (by simp [axisMap]) ⟨i 0,by simp [axisMap,i]⟩
  refine ⟨degEq m n hn,pairMin hp hl hpl hlp (fun Q hQ h => above m n hn Q h),hne,hdP,hdL,?_⟩
  intro T hT
  by_contra H
  push Not at H
  have htP : Ideal.span T ≤ P := le_sup_right.trans hT.1.1.2
  have htL : Ideal.span T ≤ L := Ideal.span_le.mpr fun f hf => low f (H f hf) (htP (Ideal.subset_span hf))
  have hm := pairMin (sup_le hp htP) (sup_le hl htL) hpl hlp
    (fun Q hQ h => above m n hn Q (le_sup_left.trans h))
  have hh := hT.2 L (by rw [hm]; simp [L]) hne.symm
  rw [hdP,hdL] at hh
  exact (lt_irrefl _ hh)

end OMA.P_mo_391224

open OMA.P_mo_391224

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_391224.main := by
  intro K _ _
  constructor
  · intro m hm
    exact family m 4 (le_refl 4)
  · rintro ⟨B,n₀,D₀,H⟩
    let n := n₀+4
    let m := 4*B*n+D₀+2
    have hn : 4 ≤ n := by dsimp [n]; omega
    obtain ⟨hd,hmin,hne,hp,hl,hT⟩ := family (K := K) m n hn
    have ht : IsTopComponent (Ideal.span (equations K m hn)) (RingHom.ker (graphMap K m n)) := by
      refine ⟨by rw [hmin]; simp,?_⟩
      intro Q hQ
      rw [hmin] at hQ
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hQ
      rcases hQ with rfl | rfl
      · exact le_rfl
      · rw [hp,hl]
    obtain ⟨T,hTD,hOnly⟩ := H n (m+2) _ _ (by dsimp [n]; omega) (by dsimp [m]; omega) hd ht
    obtain ⟨f,hf,hdeg⟩ := hT T hOnly
    have hbound : B*n*(m+2)^2 < a m := by
      have hm : 2 ≤ m := by dsimp [m]; omega
      have hmn : 4*B*n < m := by dsimp [m]; omega
      calc
        B*n*(m+2)^2 ≤ B*n*(2*m)^2 := by gcongr <;> omega
        _ = (4*B*n)*m^2 := by ring
        _ < m*m^2 := Nat.mul_lt_mul_of_pos_right hmn (by positivity)
        _ ≤ a m := by unfold a; gcongr <;> omega
    exact (not_le_of_gt hbound) (hdeg.trans (hTD f hf))
