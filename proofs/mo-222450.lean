import OMAStatements.S_mo_222450

open OMA.S_mo_222450

namespace OMA.P_mo_222450

/-! ### Part 1 helpers: CRing and Ideal arithmetic -/

lemma cring_add_zero (R : CRing) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma cring_add_right_neg (R : CRing) (a : R.carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

lemma cring_mul_one (R : CRing) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

lemma cring_right_distrib (R : CRing) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

lemma cring_mul_zero (R : CRing) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have hEq : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have hAdd := congrArg (R.add (R.neg (R.mul a R.zero))) hEq
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at hAdd
  exact hAdd

lemma cring_zero_mul (R : CRing) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, cring_mul_zero]

lemma cring_eq_neg_of_add_eq_zero (R : CRing) {x y : R.carrier}
    (h : R.add x y = R.zero) : x = R.neg y := by
  calc
    x = R.add x R.zero := (cring_add_zero R x).symm
    _ = R.add x (R.add y (R.neg y)) := by rw [cring_add_right_neg]
    _ = R.add (R.add x y) (R.neg y) := by rw [R.add_assoc]
    _ = R.add R.zero (R.neg y) := by rw [h]
    _ = R.neg y := R.zero_add (R.neg y)

lemma cring_neg_eq_mul_neg_one (R : CRing) (a : R.carrier) :
    R.neg a = R.mul (R.neg R.one) a := by
  apply Eq.symm
  apply cring_eq_neg_of_add_eq_zero
  calc
    R.add (R.mul (R.neg R.one) a) a
        = R.add (R.mul (R.neg R.one) a) (R.mul R.one a) := by rw [R.one_mul]
    _ = R.mul (R.add (R.neg R.one) R.one) a := (cring_right_distrib R (R.neg R.one) R.one a).symm
    _ = R.mul R.zero a := by rw [R.add_left_neg]
    _ = R.zero := cring_zero_mul R a

lemma cring_ideal_neg_mem (R : CRing) (I : Ideal R) {a : R.carrier}
    (ha : I.mem a) : I.mem (R.neg a) := by
  rw [cring_neg_eq_mul_neg_one]
  exact I.mul_mem (R.neg R.one) ha

lemma cring_ideal_mul_right (R : CRing) (I : Ideal R) {a : R.carrier} (r : R.carrier)
    (ha : I.mem a) : I.mem (R.mul a r) := by
  rw [R.mul_comm]
  exact I.mul_mem r ha

lemma cring_pow_add (R : CRing) (x : R.carrier) (m n : Nat) :
    ringPow R x (m + n) = R.mul (ringPow R x m) (ringPow R x n) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    change ringPow R x n = R.mul R.one (ringPow R x n)
    rw [R.one_mul]
  | succ m ih =>
    rw [Nat.succ_add]
    change R.mul x (ringPow R x (m + n)) = R.mul (R.mul x (ringPow R x m)) (ringPow R x n)
    rw [ih, R.mul_assoc]

lemma cring_pow_mul (R : CRing) (x : R.carrier) (m n : Nat) :
    ringPow R (ringPow R x m) n = ringPow R x (m * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.mul (ringPow R x m) (ringPow R (ringPow R x m) n) = ringPow R x (m * (n + 1))
    rw [ih, ← cring_pow_add, Nat.mul_succ, Nat.add_comm]

lemma cring_ringSumFin_mem (R : CRing) (I : Ideal R) (n : Nat) (g : Fin n → R.carrier)
    (hg : ∀ i : Fin n, I.mem (g i)) : I.mem (ringSumFin R n g) := by
  induction n with
  | zero => exact I.zero_mem
  | succ n ih =>
    change I.mem (R.add (ringSumFin R n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (g ⟨n, Nat.lt_succ_self n⟩))
    exact I.add_mem (ih _ (fun i => hg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (hg ⟨n, Nat.lt_succ_self n⟩)

lemma cring_maximal_is_prime (R : CRing) (m : Ideal R) (hm : IsMaximalIdeal R m) :
    IsPrimeIdeal R m where
  proper := hm.proper
  mul_or := fun {a b} hab => by
    by_cases ha : m.mem a
    · exact Or.inl ha
    · let ⟨s, m0, hm0, h1⟩ := hm.comaximal a ha
      have hb : b = R.add (R.mul (R.mul a b) s) (R.mul m0 b) := by
        calc
          b = R.mul R.one b := (R.one_mul b).symm
          _ = R.mul (R.add (R.mul a s) m0) b := by rw [h1]
          _ = R.add (R.mul (R.mul a s) b) (R.mul m0 b) := cring_right_distrib R (R.mul a s) m0 b
          _ = R.add (R.mul (R.mul a b) s) (R.mul m0 b) := by
            rw [R.mul_assoc a s b, R.mul_comm s b, ← R.mul_assoc a b s]
      rw [hb]
      exact Or.inr (m.add_mem (cring_ideal_mul_right R m s hab) (cring_ideal_mul_right R m b hm0))

lemma cring_prime_pow_mem (R : CRing) (p : Ideal R) (hp : IsPrimeIdeal R p)
    {r : R.carrier} {k : Nat} (hk : 0 < k) (hr : p.mem (ringPow R r k)) : p.mem r := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero 0 hk)
  | succ k ih =>
    cases k with
    | zero =>
      change p.mem (R.mul r R.one) at hr
      rwa [cring_mul_one] at hr
    | succ k' =>
      change p.mem (R.mul r (ringPow R r (k' + 1))) at hr
      cases hp.mul_or hr with
      | inl h => exact h
      | inr h => exact ih (Nat.zero_lt_succ k') h

lemma cring_not_prime_pow_mem (R : CRing) (p : Ideal R) (hp : IsPrimeIdeal R p)
    {t : R.carrier} (ht : ¬ p.mem t) (k : Nat) : ¬ p.mem (ringPow R t k) := by
  induction k with
  | zero => exact hp.proper
  | succ k ih =>
    intro h
    change p.mem (R.mul t (ringPow R t k)) at h
    cases hp.mul_or h with
    | inl h1 => exact ht h1
    | inr h2 => exact ih h2

lemma cring_comaximal_pow (R : CRing) (v s m0 : R.carrier)
    (h1 : R.add (R.mul v s) m0 = R.one) (k : Nat) :
    ∃ t : R.carrier, R.add (R.mul v t) (ringPow R m0 k) = R.one := by
  induction k with
  | zero =>
    refine ⟨R.zero, ?_⟩
    change R.add (R.mul v R.zero) R.one = R.one
    rw [cring_mul_zero, R.zero_add]
  | succ k ih =>
    let ⟨t, ht⟩ := ih
    refine ⟨R.add t (R.mul (ringPow R m0 k) s), ?_⟩
    change R.add (R.mul v (R.add t (R.mul (ringPow R m0 k) s))) (R.mul m0 (ringPow R m0 k)) = R.one
    calc
      R.add (R.mul v (R.add t (R.mul (ringPow R m0 k) s))) (R.mul m0 (ringPow R m0 k))
          = R.add (R.add (R.mul v t) (R.mul v (R.mul (ringPow R m0 k) s)))
              (R.mul (ringPow R m0 k) m0) := by rw [R.left_distrib, R.mul_comm m0]
      _ = R.add (R.mul v t)
            (R.add (R.mul (ringPow R m0 k) (R.mul v s)) (R.mul (ringPow R m0 k) m0)) := by
          rw [R.add_assoc, ← R.mul_assoc v (ringPow R m0 k) s, R.mul_comm v (ringPow R m0 k),
              R.mul_assoc (ringPow R m0 k) v s]
      _ = R.add (R.mul v t) (R.mul (ringPow R m0 k) (R.add (R.mul v s) m0)) := by
          rw [← R.left_distrib]
      _ = R.add (R.mul v t) (ringPow R m0 k) := by rw [h1, cring_mul_one]
      _ = R.one := ht

lemma part1a (R : CRing) (m I : Ideal R) (a : Nat)
    (hm : IsMaximalIdeal R m) (ha : 0 < a)
    (hma : ∀ r, m.mem r → I.mem (ringPow R r a))
    (hIm : ∀ r, I.mem r → m.mem r) :
    IsPrimaryIdeal R I m ∧
    (∀ (p : Ideal R), IsPrimeIdeal R p → (∃ t, m.mem t ∧ ¬ p.mem t) → ∃ s, I.mem s ∧ ¬ p.mem s) := by
  refine ⟨⟨fun h1 => hm.proper (hIm R.one h1), ?_, ?_⟩, ?_⟩
  · intro r
    constructor
    · intro ⟨k, hk⟩
      cases k with
      | zero => exact False.elim (hm.proper (hIm R.one hk))
      | succ k' =>
        exact cring_prime_pow_mem R m (cring_maximal_is_prime R m hm)
          (Nat.zero_lt_succ k') (hIm _ hk)
    · intro hr
      exact ⟨a, hma r hr⟩
  · intro u v huv hu
    by_cases hv : m.mem v
    · exact ⟨a, hma v hv⟩
    · let ⟨s, m0, hm0, h1⟩ := hm.comaximal v hv
      let ⟨t, ht⟩ := cring_comaximal_pow R v s m0 h1 a
      have huMem : I.mem u := by
        have hEq : u = R.add (R.mul (R.mul u v) t) (R.mul u (ringPow R m0 a)) := by
          calc
            u = R.mul u R.one := (cring_mul_one R u).symm
            _ = R.mul u (R.add (R.mul v t) (ringPow R m0 a)) := by rw [ht]
            _ = R.add (R.mul u (R.mul v t)) (R.mul u (ringPow R m0 a)) := R.left_distrib _ _ _
            _ = R.add (R.mul (R.mul u v) t) (R.mul u (ringPow R m0 a)) := by rw [R.mul_assoc]
        rw [hEq]
        exact I.add_mem (cring_ideal_mul_right R I t huv) (I.mul_mem u (hma m0 hm0))
      exact False.elim (hu huMem)
  · intro p hp ⟨t, htm, htp⟩
    exact ⟨ringPow R t a, hma t htm, cring_not_prime_pow_mem R p hp htp a⟩

lemma idealPow_pow_mem (R : CRing) (m : Ideal R) (r : R.carrier) (hm : m.mem r) :
    ∀ k : Nat, IdealPowMem R m k (ringPow R r k)
  | 0 => IdealPowMem.zero_pow R.one
  | k + 1 => IdealPowMem.mul_step hm (idealPow_pow_mem R m r hm k)

lemma idealPow_mem_of_pos (R : CRing) (J : Ideal R) {k : Nat} (hk : 0 < k) {x : R.carrier}
    (hx : IdealPowMem R J k x) : J.mem x := by
  induction hx with
  | zero_pow _ => exact False.elim (Nat.not_lt_zero 0 hk)
  | zero_mem _ => exact J.zero_mem
  | add_mem _ _ iha ihb => exact J.add_mem (iha hk) (ihb hk)
  | mul_step ha _ _ => exact cring_ideal_mul_right R J _ ha

lemma part1b (R : CRing) (m : Ideal R) (a : Nat)
    (hm : IsMaximalIdeal R m) (ha : 0 < a) :
    (∀ r, IdealPowMem R m a r → IsIntegralOverIdeal R (idealPowIdeal R m a) r) ∧
    (∀ r, IsIntegralOverIdeal R (idealPowIdeal R m a) r → m.mem r) ∧
    (∀ I : Ideal R,
      (∀ r, IdealPowMem R m a r → I.mem r) →
      (∀ r, I.mem r → IsIntegralOverIdeal R (idealPowIdeal R m a) r) →
      IsPrimaryIdeal R I m) := by
  have h1 : ∀ r, IdealPowMem R m a r → IsIntegralOverIdeal R (idealPowIdeal R m a) r := by
    intro r hr
    refine ⟨1, (fun _ => R.neg r), Nat.zero_lt_one, ?_, ?_⟩
    · intro i
      have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      rw [hi]
      have hNeg : (idealPowIdeal R m a).mem (R.neg r) :=
        cring_ideal_neg_mem R (idealPowIdeal R m a) hr
      have hMul : IdealPowMem R (idealPowIdeal R m a) 1 (R.mul (R.neg r) R.one) :=
        IdealPowMem.mul_step hNeg (IdealPowMem.zero_pow R.one)
      rwa [cring_mul_one] at hMul
    · change R.add (R.mul r R.one)
        (R.add R.zero (R.mul (R.neg r) (ringPow R r (1 - (0 + 1))))) = R.zero
      have hSub : 1 - (0 + 1) = 0 := rfl
      rw [hSub]
      change R.add (R.mul r R.one) (R.add R.zero (R.mul (R.neg r) R.one)) = R.zero
      rw [cring_mul_one, cring_mul_one, R.zero_add, cring_add_right_neg]
  have h2 : ∀ r, IsIntegralOverIdeal R (idealPowIdeal R m a) r → m.mem r := by
    intro r ⟨d, c, hd, hc, heq⟩
    have hmSum : m.mem
        (ringSumFin R d (fun i => R.mul (c i) (ringPow R r (d - (i.val + 1))))) := by
      apply cring_ringSumFin_mem
      intro i
      have hci1 : (idealPowIdeal R m a).mem (c i) :=
        idealPow_mem_of_pos R (idealPowIdeal R m a) (Nat.zero_lt_succ i.val) (hc i)
      have hci : m.mem (c i) := idealPow_mem_of_pos R m ha hci1
      exact cring_ideal_mul_right R m (ringPow R r (d - (i.val + 1))) hci
    have hPowEq : ringPow R r d =
        R.neg (ringSumFin R d (fun i => R.mul (c i) (ringPow R r (d - (i.val + 1))))) :=
      cring_eq_neg_of_add_eq_zero R heq
    have hPowMem : m.mem (ringPow R r d) := by
      rw [hPowEq]
      exact cring_ideal_neg_mem R m hmSum
    exact cring_prime_pow_mem R m (cring_maximal_is_prime R m hm) hd hPowMem
  refine ⟨h1, h2, ?_⟩
  intro I hI1 hI2
  exact (part1a R m I a hm ha
    (fun r hr => hI1 _ (idealPow_pow_mem R m r hr a))
    (fun r hr => h2 r (hI2 r hr))).1

/-! ### Part 2 helpers: GradedSubring, Veronese, HomogLocIso -/

lemma graded_pow_mem {A : CRing} (S : GradedSubring A) {d : Nat} {g : A.carrier}
    (hg : S.mem d g) : ∀ k : Nat, S.mem (k * d) (ringPow A g k)
  | 0 => by
    rw [Nat.zero_mul]
    exact S.one_mem
  | k + 1 => by
    have hEq : d + k * d = (k + 1) * d := by rw [Nat.succ_mul, Nat.add_comm]
    rw [← hEq]
    exact S.mul_mem hg (graded_pow_mem S hg k)

lemma mul_pow_eq (A : CRing) (g x : A.carrier) (p q r s t : Nat)
    (h : p + q + r = s + t) :
    A.mul (ringPow A g p) (A.mul (A.mul x (ringPow A g q)) (ringPow A g r)) =
      A.mul (ringPow A g s) (A.mul x (ringPow A g t)) := by
  have h1 : A.mul (ringPow A g p) (A.mul (A.mul x (ringPow A g q)) (ringPow A g r)) =
      A.mul x (ringPow A g (p + q + r)) := by
    calc
      A.mul (ringPow A g p) (A.mul (A.mul x (ringPow A g q)) (ringPow A g r))
          = A.mul (ringPow A g p) (A.mul x (A.mul (ringPow A g q) (ringPow A g r))) := by
            rw [A.mul_assoc x]
      _ = A.mul x (A.mul (ringPow A g p) (A.mul (ringPow A g q) (ringPow A g r))) := by
          rw [← A.mul_assoc (ringPow A g p) x, A.mul_comm (ringPow A g p) x, A.mul_assoc x]
      _ = A.mul x (ringPow A g (p + (q + r))) := by rw [cring_pow_add, cring_pow_add]
      _ = A.mul x (ringPow A g (p + q + r)) := by rw [Nat.add_assoc]
  have h2 : A.mul (ringPow A g s) (A.mul x (ringPow A g t)) =
      A.mul x (ringPow A g (s + t)) := by
    calc
      A.mul (ringPow A g s) (A.mul x (ringPow A g t))
          = A.mul x (A.mul (ringPow A g s) (ringPow A g t)) := by
            rw [← A.mul_assoc (ringPow A g s) x, A.mul_comm (ringPow A g s) x, A.mul_assoc x]
      _ = A.mul x (ringPow A g (s + t)) := by rw [cring_pow_add]
  rw [h1, h2, h]

lemma part2a (A : CRing) (S : GradedSubring A) (a d : Nat) (g : A.carrier)
    (ha : 0 < a) (hg : S.mem d g) :
    ∃ hga : (veronese S a).mem d (ringPow A g a), Nonempty (HomogLocIso hg hga) := by
  have hga : (veronese S a).mem d (ringPow A g a) := by
    change S.mem (d * a) (ringPow A g a)
    rw [Nat.mul_comm d a]
    exact graded_pow_mem S hg a
  refine ⟨hga, ⟨?_⟩⟩
  have hAddA : 1 + (a - 1) = a := by omega
  let toFun : HomogFrac S d g → HomogFrac (veronese S a) d (ringPow A g a) := fun u =>
    { exp := u.exp
      num := A.mul u.num (ringPow A g (u.exp * (a - 1)))
      num_mem := by
        change S.mem (u.exp * d * a) (A.mul u.num (ringPow A g (u.exp * (a - 1))))
        have hdeg : u.exp * d + u.exp * (a - 1) * d = u.exp * d * a := by
          calc
            u.exp * d + u.exp * (a - 1) * d
                = (u.exp + u.exp * (a - 1)) * d := (Nat.add_mul u.exp (u.exp * (a - 1)) d).symm
            _ = (u.exp * 1 + u.exp * (a - 1)) * d := by rw [Nat.mul_one]
            _ = (u.exp * (1 + (a - 1))) * d := by rw [← Nat.mul_add]
            _ = u.exp * a * d := by rw [hAddA]
            _ = u.exp * d * a := Nat.mul_right_comm u.exp a d
        rw [← hdeg]
        exact S.mul_mem u.num_mem (graded_pow_mem S hg (u.exp * (a - 1))) }
  let invFun : HomogFrac (veronese S a) d (ringPow A g a) → HomogFrac S d g := fun v =>
    { exp := v.exp * a
      num := v.num
      num_mem := by
        have hv : S.mem (v.exp * d * a) v.num := v.num_mem
        rwa [Nat.mul_right_comm v.exp d a] at hv }
  refine
    { toFun := toFun
      invFun := invFun
      toFun_congr := ?_
      invFun_congr := ?_
      map_zero := ?_
      map_one := ?_
      map_add := ?_
      map_mul := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro u v ⟨m, hm⟩
    refine ⟨m, ?_⟩
    dsimp [toFun]
    rw [cring_pow_mul, cring_pow_mul, cring_pow_mul]
    let E := m * (a - 1) + u.exp * (a - 1) + v.exp * (a - 1)
    have hL : A.mul (ringPow A g (a * m))
        (A.mul (A.mul u.num (ringPow A g (u.exp * (a - 1)))) (ringPow A g (a * v.exp))) =
        A.mul (ringPow A g E) (A.mul (ringPow A g m) (A.mul u.num (ringPow A g v.exp))) := by
      rw [← A.mul_assoc (ringPow A g E), ← cring_pow_add]
      apply mul_pow_eq
      dsimp [E]
      have hAm : a * m = m + m * (a - 1) := by
        calc
          a * m = m * a := Nat.mul_comm a m
          _ = m * (1 + (a - 1)) := by rw [hAddA]
          _ = m + m * (a - 1) := by rw [Nat.mul_add, Nat.mul_one]
      have hAv : a * v.exp = v.exp + v.exp * (a - 1) := by
        calc
          a * v.exp = v.exp * a := Nat.mul_comm a v.exp
          _ = v.exp * (1 + (a - 1)) := by rw [hAddA]
          _ = v.exp + v.exp * (a - 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have hR : A.mul (ringPow A g (a * m))
        (A.mul (A.mul v.num (ringPow A g (v.exp * (a - 1)))) (ringPow A g (a * u.exp))) =
        A.mul (ringPow A g E) (A.mul (ringPow A g m) (A.mul v.num (ringPow A g u.exp))) := by
      rw [← A.mul_assoc (ringPow A g E), ← cring_pow_add]
      apply mul_pow_eq
      dsimp [E]
      have hAm : a * m = m + m * (a - 1) := by
        calc
          a * m = m * a := Nat.mul_comm a m
          _ = m * (1 + (a - 1)) := by rw [hAddA]
          _ = m + m * (a - 1) := by rw [Nat.mul_add, Nat.mul_one]
      have hAu : a * u.exp = u.exp + u.exp * (a - 1) := by
        calc
          a * u.exp = u.exp * a := Nat.mul_comm a u.exp
          _ = u.exp * (1 + (a - 1)) := by rw [hAddA]
          _ = u.exp + u.exp * (a - 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hL, hR, hm]
  · intro u v ⟨m, hm⟩
    refine ⟨a * m, ?_⟩
    dsimp [invFun]
    rw [cring_pow_mul, cring_pow_mul, cring_pow_mul] at hm
    rw [Nat.mul_comm u.exp a, Nat.mul_comm v.exp a]
    exact hm
  · refine ⟨0, ?_⟩
    dsimp [toFun, hfracZero]
    rw [Nat.zero_mul]
    change A.mul A.one (A.mul (A.mul A.zero A.one) A.one) = A.mul A.one (A.mul A.zero A.one)
    rw [cring_mul_one, cring_mul_one]
  · refine ⟨0, ?_⟩
    dsimp [toFun, hfracOne]
    rw [Nat.zero_mul]
    change A.mul A.one (A.mul (A.mul A.one A.one) A.one) = A.mul A.one (A.mul A.one A.one)
    rw [cring_mul_one, cring_mul_one]
  · intro u v
    refine ⟨0, ?_⟩
    dsimp [toFun, hfracAdd]
    rw [cring_pow_mul, cring_pow_mul, cring_pow_mul, cring_pow_mul, Nat.mul_zero]
    change A.mul A.one _ = A.mul A.one _
    rw [A.one_mul, A.one_mul]
    rw [cring_right_distrib, cring_right_distrib, cring_right_distrib]
    have h1 : A.mul (A.mul (A.mul u.num (ringPow A g v.exp)) (ringPow A g ((u.exp + v.exp) * (a - 1))))
        (ringPow A g (a * (u.exp + v.exp))) =
        A.mul (A.mul (A.mul u.num (ringPow A g (u.exp * (a - 1)))) (ringPow A g (a * v.exp)))
          (ringPow A g (a * (u.exp + v.exp))) := by
      have hL := mul_pow_eq A g u.num 0 (v.exp + (u.exp + v.exp) * (a - 1)) (a * (u.exp + v.exp))
        0 (u.exp * (a - 1) + a * v.exp + a * (u.exp + v.exp))
      have hExp : 0 + (v.exp + (u.exp + v.exp) * (a - 1)) + a * (u.exp + v.exp) =
          0 + (u.exp * (a - 1) + a * v.exp + a * (u.exp + v.exp)) := by
        have hAv : a * v.exp = v.exp + v.exp * (a - 1) := by
          calc
            a * v.exp = v.exp * a := Nat.mul_comm a v.exp
            _ = v.exp * (1 + (a - 1)) := by rw [hAddA]
            _ = v.exp + v.exp * (a - 1) := by rw [Nat.mul_add, Nat.mul_one]
        rw [Nat.add_mul, hAv]
        omega
      have hEq := hL hExp
      simp only [ringPow, A.one_mul] at hEq
      rw [cring_pow_add, ← A.mul_assoc u.num] at hEq
      rw [cring_pow_add, ← A.mul_assoc u.num] at hEq
      rw [cring_pow_add, ← A.mul_assoc u.num] at hEq
      exact hEq
    have h2 : A.mul (A.mul (A.mul v.num (ringPow A g u.exp)) (ringPow A g ((u.exp + v.exp) * (a - 1))))
        (ringPow A g (a * (u.exp + v.exp))) =
        A.mul (A.mul (A.mul v.num (ringPow A g (v.exp * (a - 1)))) (ringPow A g (a * u.exp)))
          (ringPow A g (a * (u.exp + v.exp))) := by
      have hL := mul_pow_eq A g v.num 0 (u.exp + (u.exp + v.exp) * (a - 1)) (a * (u.exp + v.exp))
        0 (v.exp * (a - 1) + a * u.exp + a * (u.exp + v.exp))
      have hExp : 0 + (u.exp + (u.exp + v.exp) * (a - 1)) + a * (u.exp + v.exp) =
          0 + (v.exp * (a - 1) + a * u.exp + a * (u.exp + v.exp)) := by
        have hAu : a * u.exp = u.exp + u.exp * (a - 1) := by
          calc
            a * u.exp = u.exp * a := Nat.mul_comm a u.exp
            _ = u.exp * (1 + (a - 1)) := by rw [hAddA]
            _ = u.exp + u.exp * (a - 1) := by rw [Nat.mul_add, Nat.mul_one]
        rw [Nat.add_mul, hAu]
        omega
      have hEq := hL hExp
      simp only [ringPow, A.one_mul] at hEq
      rw [cring_pow_add, ← A.mul_assoc v.num] at hEq
      rw [cring_pow_add, ← A.mul_assoc v.num] at hEq
      rw [cring_pow_add, ← A.mul_assoc v.num] at hEq
      exact hEq
    rw [h1, h2]
  · intro u v
    refine ⟨0, ?_⟩
    dsimp [toFun, hfracMul]
    change A.mul A.one (A.mul (A.mul (A.mul u.num v.num) (ringPow A g ((u.exp + v.exp) * (a - 1))))
        (ringPow A (ringPow A g a) (u.exp + v.exp))) =
      A.mul A.one (A.mul (A.mul (A.mul u.num (ringPow A g (u.exp * (a - 1))))
        (A.mul v.num (ringPow A g (v.exp * (a - 1))))) (ringPow A (ringPow A g a) (u.exp + v.exp)))
    rw [Nat.add_mul, cring_pow_add]
    have hRearr : A.mul (A.mul u.num v.num)
        (A.mul (ringPow A g (u.exp * (a - 1))) (ringPow A g (v.exp * (a - 1)))) =
        A.mul (A.mul u.num (ringPow A g (u.exp * (a - 1))))
          (A.mul v.num (ringPow A g (v.exp * (a - 1)))) := by
      rw [A.mul_assoc u.num v.num, ← A.mul_assoc v.num (ringPow A g (u.exp * (a - 1))),
          A.mul_comm v.num (ringPow A g (u.exp * (a - 1))), A.mul_assoc (ringPow A g (u.exp * (a - 1))) v.num,
          ← A.mul_assoc u.num]
    rw [hRearr]
  · intro u
    refine ⟨0, ?_⟩
    dsimp [toFun, invFun]
    change A.mul (ringPow A g 0) (A.mul (A.mul u.num (ringPow A g (u.exp * (a - 1)))) (ringPow A g u.exp)) =
      A.mul (ringPow A g 0) (A.mul u.num (ringPow A g (u.exp * a)))
    apply mul_pow_eq
    have hUa : u.exp * a = u.exp + u.exp * (a - 1) := by
      calc
        u.exp * a = u.exp * (1 + (a - 1)) := by rw [hAddA]
        _ = u.exp + u.exp * (a - 1) := by rw [Nat.mul_add, Nat.mul_one]
    omega
  · intro v
    refine ⟨0, ?_⟩
    dsimp [toFun, invFun]
    change A.mul A.one (A.mul (A.mul v.num (ringPow A g (v.exp * a * (a - 1))))
        (ringPow A (ringPow A g a) v.exp)) =
      A.mul A.one (A.mul v.num (ringPow A (ringPow A g a) (v.exp * a)))
    rw [cring_pow_mul, cring_pow_mul]
    change A.mul (ringPow A g 0) (A.mul (A.mul v.num (ringPow A g (v.exp * a * (a - 1)))) (ringPow A g (a * v.exp))) =
      A.mul (ringPow A g 0) (A.mul v.num (ringPow A g (a * (v.exp * a))))
    apply mul_pow_eq
    have hVa : a * (v.exp * a) = v.exp * a * (a - 1) + a * v.exp := by
      calc
        a * (v.exp * a) = v.exp * a * a := Nat.mul_comm a (v.exp * a)
        _ = v.exp * a * (1 + (a - 1)) := by rw [hAddA]
        _ = v.exp * a + v.exp * a * (a - 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = v.exp * a * (a - 1) + a * v.exp := by rw [Nat.add_comm, Nat.mul_comm v.exp a]
    omega

lemma part2b (A : CRing) (S T : GradedSubring A) (a d : Nat) (g : A.carrier)
    (ha : 0 < a) (hg : S.mem d g) (hV : VeroneseGeneratedInDegOne S T a) :
    ∃ hga : T.mem d (ringPow A g a), Nonempty (HomogLocIso hg hga) := by
  let ⟨hga0, ⟨iso0⟩⟩ := part2a A S a d g ha hg
  have hga : T.mem d (ringPow A g a) := (hV d (ringPow A g a)).mp hga0
  refine ⟨hga, ⟨?_⟩⟩
  let lift : HomogFrac (veronese S a) d (ringPow A g a) → HomogFrac T d (ringPow A g a) :=
    fun v => ⟨v.exp, v.num, (hV _ _).mp v.num_mem⟩
  let unlift : HomogFrac T d (ringPow A g a) → HomogFrac (veronese S a) d (ringPow A g a) :=
    fun v => ⟨v.exp, v.num, (hV _ _).mpr v.num_mem⟩
  refine
    { toFun := fun u => lift (iso0.toFun u)
      invFun := fun v => iso0.invFun (unlift v)
      toFun_congr := fun {u v} h => iso0.toFun_congr h
      invFun_congr := fun {u v} h => iso0.invFun_congr h
      map_zero := iso0.map_zero
      map_one := iso0.map_one
      map_add := fun u v => iso0.map_add u v
      map_mul := fun u v => iso0.map_mul u v
      left_inv := fun u => iso0.left_inv u
      right_inv := fun v => iso0.right_inv (unlift v) }

/-! ### Part 3 helpers: F3, Poly2, QuadExt, and chartMap -/

lemma f3Add_assoc (a b c : F3) : f3Add (f3Add a b) c = f3Add a (f3Add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma f3Add_comm (a b : F3) : f3Add a b = f3Add b a := by
  cases a <;> cases b <;> rfl

lemma f3Zero_add (a : F3) : f3Add .z0 a = a := by
  cases a <;> rfl

lemma f3Add_zero (a : F3) : f3Add a .z0 = a := by
  cases a <;> rfl

lemma f3Mul_assoc (a b c : F3) : f3Mul (f3Mul a b) c = f3Mul a (f3Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma f3Mul_comm (a b : F3) : f3Mul a b = f3Mul b a := by
  cases a <;> cases b <;> rfl

lemma f3One_mul (a : F3) : f3Mul .z1 a = a := by
  cases a <;> rfl

lemma f3Mul_one (a : F3) : f3Mul a .z1 = a := by
  cases a <;> rfl

lemma f3Zero_mul (a : F3) : f3Mul .z0 a = .z0 := by
  cases a <;> rfl

lemma f3Mul_zero (a : F3) : f3Mul a .z0 = .z0 := by
  cases a <;> rfl

lemma f3Left_distrib (a b c : F3) : f3Mul a (f3Add b c) = f3Add (f3Mul a b) (f3Mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma f3Right_distrib (a b c : F3) : f3Mul (f3Add a b) c = f3Add (f3Mul a c) (f3Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma f3SumNat_ext (N : Nat) (f g : Nat → F3) (h : ∀ r, r < N → f r = g r) :
    f3SumNat N f = f3SumNat N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change f3Add (f3SumNat n f) (f n) = f3Add (f3SumNat n g) (g n)
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)), h n (Nat.lt_succ_self n)]

lemma f3SumNat_zero (N : Nat) (f : Nat → F3) (h : ∀ r, r < N → f r = .z0) :
    f3SumNat N f = .z0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change f3Add (f3SumNat n f) (f n) = .z0
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)), h n (Nat.lt_succ_self n)]
    rfl

lemma f3SumNat_add (N : Nat) (f g : Nat → F3) :
    f3SumNat N (fun r => f3Add (f r) (g r)) = f3Add (f3SumNat N f) (f3SumNat N g) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change f3Add (f3SumNat n (fun r => f3Add (f r) (g r))) (f3Add (f n) (g n)) =
      f3Add (f3Add (f3SumNat n f) (f n)) (f3Add (f3SumNat n g) (g n))
    rw [ih]
    rw [f3Add_assoc, f3Add_assoc, ← f3Add_assoc (f3SumNat n g) (f n) (g n),
        f3Add_comm (f3SumNat n g) (f n), f3Add_assoc (f n) (f3SumNat n g) (g n)]

lemma f3SumNat_mul_left (N : Nat) (c : F3) (f : Nat → F3) :
    f3SumNat N (fun r => f3Mul c (f r)) = f3Mul c (f3SumNat N f) := by
  induction N with
  | zero => exact (f3Mul_zero c).symm
  | succ n ih =>
    change f3Add (f3SumNat n (fun r => f3Mul c (f r))) (f3Mul c (f n)) =
      f3Mul c (f3Add (f3SumNat n f) (f n))
    rw [ih, ← f3Left_distrib]

lemma f3SumNat_mul_right (N : Nat) (f : Nat → F3) (c : F3) :
    f3SumNat N (fun r => f3Mul (f r) c) = f3Mul (f3SumNat N f) c := by
  induction N with
  | zero => exact (f3Zero_mul c).symm
  | succ n ih =>
    change f3Add (f3SumNat n (fun r => f3Mul (f r) c)) (f3Mul (f n) c) =
      f3Mul (f3Add (f3SumNat n f) (f n)) c
    rw [ih, ← f3Right_distrib]

lemma f3SumNat_swap (M N : Nat) (f : Nat → Nat → F3) :
    f3SumNat M (fun a => f3SumNat N (f a)) = f3SumNat N (fun b => f3SumNat M (fun a => f a b)) := by
  induction M with
  | zero =>
    change .z0 = f3SumNat N (fun _ => .z0)
    exact (f3SumNat_zero N _ (fun _ _ => rfl)).symm
  | succ m ih =>
    change f3Add (f3SumNat m (fun a => f3SumNat N (f a))) (f3SumNat N (f m)) =
      f3SumNat N (fun b => f3Add (f3SumNat m (fun a => f a b)) (f m b))
    rw [ih, f3SumNat_add]

lemma f3SumNat_weaken (M N : Nat) (hMN : M ≤ N) (f : Nat → F3)
    (hf : ∀ r, M ≤ r → r < N → f r = .z0) :
    f3SumNat M f = f3SumNat N f := by
  induction N with
  | zero =>
    have hM : M = 0 := Nat.le_zero.mp hMN
    subst hM
    rfl
  | succ n ih =>
    by_cases hMn : M ≤ n
    · have h1 := ih hMn (fun r hr1 hr2 => hf r hr1 (Nat.lt_succ_of_lt hr2))
      change f3SumNat M f = f3Add (f3SumNat n f) (f n)
      rw [← h1, hf n hMn (Nat.lt_succ_self n), f3Add_zero]
    · have hM : M = n + 1 := by omega
      subst hM
      rfl

lemma f3SumNat_succ_front (N : Nat) (f : Nat → F3) :
    f3SumNat (N + 1) f = f3Add (f 0) (f3SumNat N (fun r => f (r + 1))) := by
  induction N with
  | zero =>
    change f3Add .z0 (f 0) = f3Add (f 0) .z0
    rw [f3Zero_add, f3Add_zero]
  | succ n ih =>
    change f3Add (f3SumNat (n + 1) f) (f (n + 1)) =
      f3Add (f 0) (f3Add (f3SumNat n (fun r => f (r + 1))) (f (n + 1)))
    rw [ih, f3Add_assoc]

lemma f3SumNat_rev (N : Nat) (f : Nat → F3) :
    f3SumNat (N + 1) (fun k => f (N - k)) = f3SumNat (N + 1) f := by
  induction N generalizing f with
  | zero => rfl
  | succ n ih =>
    change f3Add (f3SumNat (n + 1) (fun k => f (n + 1 - k))) (f (n + 1 - (n + 1))) = f3SumNat (n + 2) f
    rw [Nat.sub_self]
    have hEq : f3SumNat (n + 1) (fun k => f (n + 1 - k)) =
        f3SumNat (n + 1) (fun k => f ((n - k) + 1)) := by
      apply f3SumNat_ext
      intro k hk
      congr 1
      omega
    rw [hEq, ih (fun t => f (t + 1)), f3SumNat_succ_front (n + 1) f, f3Add_comm]

lemma f3SumNat_shift (a1 i : Nat) (h : a1 ≤ i) (G : Nat → F3) :
    f3SumNat (i + 1) (fun a => if a1 ≤ a then G (a - a1) else .z0) =
      f3SumNat (i - a1 + 1) G := by
  induction a1 generalizing i with
  | zero =>
    have hEq : (fun a => if 0 ≤ a then G (a - 0) else .z0) = G := by
      funext a
      simp
    rw [hEq, Nat.sub_zero]
  | succ a1 ih =>
    cases i with
    | zero => exact False.elim (Nat.not_succ_le_zero a1 h)
    | succ i' =>
      rw [f3SumNat_succ_front]
      have h0 : ¬ (a1 + 1 ≤ 0) := Nat.not_succ_le_zero a1
      rw [if_neg h0, f3Zero_add]
      have hStep : (fun r => if a1 + 1 ≤ r + 1 then G (r + 1 - (a1 + 1)) else .z0) =
          (fun r => if a1 ≤ r then G (r - a1) else .z0) := by
        funext r
        have hiff : a1 + 1 ≤ r + 1 ↔ a1 ≤ r := Nat.succ_le_succ_iff
        by_cases hr : a1 ≤ r
        · rw [if_pos (hiff.mpr hr), if_pos hr]
          congr 1
          omega
        · rw [if_neg (fun h' => hr (hiff.mp h')), if_neg hr]
      rw [hStep, ih i' (Nat.le_of_succ_le_succ h)]
      congr 1
      omega

lemma f3SumNat_tri (i : Nat) (F : Nat → Nat → Nat → F3) :
    f3SumNat (i + 1) (fun a => f3SumNat (a + 1) (fun a1 => F a1 (a - a1) (i - a))) =
      f3SumNat (i + 1) (fun a1 => f3SumNat (i - a1 + 1) (fun a2 => F a1 a2 (i - a1 - a2))) := by
  have h1 : f3SumNat (i + 1) (fun a => f3SumNat (a + 1) (fun a1 => F a1 (a - a1) (i - a))) =
      f3SumNat (i + 1) (fun a => f3SumNat (i + 1) (fun a1 =>
        if a1 ≤ a then F a1 (a - a1) (i - a) else .z0)) := by
    apply f3SumNat_ext
    intro a ha
    have ha1 : a + 1 ≤ i + 1 := ha
    calc
      f3SumNat (a + 1) (fun a1 => F a1 (a - a1) (i - a))
          = f3SumNat (a + 1) (fun a1 => if a1 ≤ a then F a1 (a - a1) (i - a) else .z0) := by
            apply f3SumNat_ext
            intro a1 ha1'
            exact (if_pos (Nat.le_of_lt_succ ha1')).symm
      _ = f3SumNat (i + 1) (fun a1 => if a1 ≤ a then F a1 (a - a1) (i - a) else .z0) := by
            apply f3SumNat_weaken (a + 1) (i + 1) ha1
            intro r hr1 _
            exact if_neg (Nat.not_le_of_gt hr1)
  rw [h1, f3SumNat_swap]
  apply f3SumNat_ext
  intro a1 ha1
  have hShift := f3SumNat_shift a1 i (Nat.le_of_lt_succ ha1) (fun a2 => F a1 a2 (i - a1 - a2))
  have hEq : f3SumNat (i + 1) (fun a => if a1 ≤ a then F a1 (a - a1) (i - a) else .z0) =
      f3SumNat (i + 1) (fun a => if a1 ≤ a then F a1 (a - a1) (i - a1 - (a - a1)) else .z0) := by
    apply f3SumNat_ext
    intro a _
    by_cases hle : a1 ≤ a
    · rw [if_pos hle, if_pos hle]
      congr 1
      omega
    · rw [if_neg hle, if_neg hle]
  rw [hEq, hShift]

lemma poly2Eq_refl (p : Poly2) : Poly2Eq p p := fun _ _ => rfl

lemma poly2Eq_symm {p q : Poly2} (h : Poly2Eq p q) : Poly2Eq q p := fun i j => (h i j).symm

lemma poly2Eq_trans {p q r : Poly2} (h1 : Poly2Eq p q) (h2 : Poly2Eq q r) : Poly2Eq p r :=
  fun i j => (h1 i j).trans (h2 i j)

lemma p2Add_congr {p1 p2 q1 q2 : Poly2} (hp : Poly2Eq p1 p2) (hq : Poly2Eq q1 q2) :
    Poly2Eq (p2Add p1 q1) (p2Add p2 q2) := by
  intro i j
  change f3Add (p1.coeff i j) (q1.coeff i j) = f3Add (p2.coeff i j) (q2.coeff i j)
  rw [hp i j, hq i j]

lemma p2Add_comm (p q : Poly2) : Poly2Eq (p2Add p q) (p2Add q p) := by
  intro i j
  exact f3Add_comm (p.coeff i j) (q.coeff i j)

lemma p2Add_assoc (p q r : Poly2) : Poly2Eq (p2Add (p2Add p q) r) (p2Add p (p2Add q r)) := by
  intro i j
  exact f3Add_assoc (p.coeff i j) (q.coeff i j) (r.coeff i j)

lemma p2Zero_add (p : Poly2) : Poly2Eq (p2Add p2Zero p) p := by
  intro i j
  exact f3Zero_add (p.coeff i j)

lemma p2Add_zero (p : Poly2) : Poly2Eq (p2Add p p2Zero) p := by
  intro i j
  exact f3Add_zero (p.coeff i j)

lemma p2Mul_coeff (p q : Poly2) (i j : Nat) :
    (p2Mul p q).coeff i j =
      f3SumNat (i + 1) (fun a => f3SumNat (j + 1) (fun b =>
        f3Mul (p.coeff a b) (q.coeff (i - a) (j - b)))) := by
  let B1 := max (p.bound + 1) (i + 1)
  let B2 := max (p.bound + 1) (j + 1)
  have hB1p : p.bound + 1 ≤ B1 := Nat.le_max_left _ _
  have hB1i : i + 1 ≤ B1 := Nat.le_max_right _ _
  have hB2p : p.bound + 1 ≤ B2 := Nat.le_max_left _ _
  have hB2j : j + 1 ≤ B2 := Nat.le_max_right _ _
  let term : Nat → Nat → F3 := fun a b =>
    if a ≤ i ∧ b ≤ j then f3Mul (p.coeff a b) (q.coeff (i - a) (j - b)) else .z0
  have hInner : ∀ a, f3SumNat (p.bound + 1) (term a) = f3SumNat B2 (term a) := by
    intro a
    apply f3SumNat_weaken (p.bound + 1) B2 hB2p
    intro b hb _
    by_cases hle : a ≤ i ∧ b ≤ j
    · dsimp [term]
      rw [if_pos hle, p.vanish a b (Or.inr (Nat.lt_of_succ_le hb)), f3Zero_mul]
    · dsimp [term]
      rw [if_neg hle]
  have hOuter1 : f3SumNat (p.bound + 1) (fun a => f3SumNat (p.bound + 1) (term a)) =
      f3SumNat B1 (fun a => f3SumNat B2 (term a)) := by
    rw [f3SumNat_ext (p.bound + 1) _ (fun a => f3SumNat B2 (term a)) (fun a _ => hInner a)]
    apply f3SumNat_weaken (p.bound + 1) B1 hB1p
    intro a ha _
    apply f3SumNat_zero
    intro b _
    by_cases hle : a ≤ i ∧ b ≤ j
    · dsimp [term]
      rw [if_pos hle, p.vanish a b (Or.inl (Nat.lt_of_succ_le ha)), f3Zero_mul]
    · dsimp [term]
      rw [if_neg hle]
  have hOuter2 : f3SumNat (i + 1) (fun a => f3SumNat (j + 1) (term a)) =
      f3SumNat B1 (fun a => f3SumNat B2 (term a)) := by
    have hIn : ∀ a, f3SumNat (j + 1) (term a) = f3SumNat B2 (term a) := by
      intro a
      apply f3SumNat_weaken (j + 1) B2 hB2j
      intro b hb _
      dsimp [term]
      rw [if_neg (fun h => Nat.not_le_of_gt (Nat.lt_of_succ_le hb) h.2)]
    rw [f3SumNat_ext (i + 1) _ (fun a => f3SumNat B2 (term a)) (fun a _ => hIn a)]
    apply f3SumNat_weaken (i + 1) B1 hB1i
    intro a ha _
    apply f3SumNat_zero
    intro b _
    dsimp [term]
    rw [if_neg (fun h => Nat.not_le_of_gt (Nat.lt_of_succ_le ha) h.1)]
  change f3SumNat (p.bound + 1) (fun a => f3SumNat (p.bound + 1) (term a)) = _
  rw [hOuter1, ← hOuter2]
  apply f3SumNat_ext
  intro a ha
  apply f3SumNat_ext
  intro b hb
  dsimp [term]
  rw [if_pos ⟨Nat.le_of_lt_succ ha, Nat.le_of_lt_succ hb⟩]

lemma p2Mul_congr {p1 p2 q1 q2 : Poly2} (hp : Poly2Eq p1 p2) (hq : Poly2Eq q1 q2) :
    Poly2Eq (p2Mul p1 q1) (p2Mul p2 q2) := by
  intro i j
  rw [p2Mul_coeff, p2Mul_coeff]
  apply f3SumNat_ext
  intro a _
  apply f3SumNat_ext
  intro b _
  rw [hp a b, hq (i - a) (j - b)]

lemma p2Mul_comm (p q : Poly2) : Poly2Eq (p2Mul p q) (p2Mul q p) := by
  intro i j
  rw [p2Mul_coeff, p2Mul_coeff]
  rw [← f3SumNat_rev i (fun a => f3SumNat (j + 1) (fun b =>
    f3Mul (p.coeff a b) (q.coeff (i - a) (j - b))))]
  apply f3SumNat_ext
  intro a ha
  rw [← f3SumNat_rev j (fun b => f3Mul (p.coeff (i - a) b) (q.coeff (i - (i - a)) (j - b)))]
  apply f3SumNat_ext
  intro b hb
  have ha' : i - (i - a) = a := by omega
  have hb' : j - (j - b) = b := by omega
  rw [ha', hb', f3Mul_comm]

lemma p2Left_distrib (p q r : Poly2) :
    Poly2Eq (p2Mul p (p2Add q r)) (p2Add (p2Mul p q) (p2Mul p r)) := by
  intro i j
  change (p2Mul p (p2Add q r)).coeff i j =
    f3Add ((p2Mul p q).coeff i j) ((p2Mul p r).coeff i j)
  rw [p2Mul_coeff, p2Mul_coeff, p2Mul_coeff, ← f3SumNat_add]
  apply f3SumNat_ext
  intro a _
  rw [← f3SumNat_add]
  apply f3SumNat_ext
  intro b _
  exact f3Left_distrib (p.coeff a b) (q.coeff (i - a) (j - b)) (r.coeff (i - a) (j - b))

lemma p2Right_distrib (p q r : Poly2) :
    Poly2Eq (p2Mul (p2Add p q) r) (p2Add (p2Mul p r) (p2Mul q r)) :=
  poly2Eq_trans (p2Mul_comm (p2Add p q) r)
    (poly2Eq_trans (p2Left_distrib r p q)
      (p2Add_congr (p2Mul_comm r p) (p2Mul_comm r q)))

lemma p2Mul_assoc (p q r : Poly2) :
    Poly2Eq (p2Mul (p2Mul p q) r) (p2Mul p (p2Mul q r)) := by
  intro i j
  rw [p2Mul_coeff, p2Mul_coeff]
  have hL : f3SumNat (i + 1) (fun a => f3SumNat (j + 1) (fun b =>
      f3Mul ((p2Mul p q).coeff a b) (r.coeff (i - a) (j - b)))) =
      f3SumNat (i + 1) (fun a => f3SumNat (a + 1) (fun a1 =>
        f3SumNat (j + 1) (fun b => f3SumNat (b + 1) (fun b1 =>
          f3Mul (f3Mul (p.coeff a1 b1) (q.coeff (a - a1) (b - b1))) (r.coeff (i - a) (j - b)))))) := by
    apply f3SumNat_ext
    intro a _
    have h1 : f3SumNat (j + 1) (fun b =>
        f3Mul ((p2Mul p q).coeff a b) (r.coeff (i - a) (j - b))) =
        f3SumNat (j + 1) (fun b => f3SumNat (a + 1) (fun a1 => f3SumNat (b + 1) (fun b1 =>
          f3Mul (f3Mul (p.coeff a1 b1) (q.coeff (a - a1) (b - b1))) (r.coeff (i - a) (j - b))))) := by
      apply f3SumNat_ext
      intro b _
      rw [p2Mul_coeff, ← f3SumNat_mul_right]
      apply f3SumNat_ext
      intro a1 _
      rw [← f3SumNat_mul_right]
    rw [h1, f3SumNat_swap]
  have hL2 : f3SumNat (i + 1) (fun a => f3SumNat (a + 1) (fun a1 =>
      f3SumNat (j + 1) (fun b => f3SumNat (b + 1) (fun b1 =>
        f3Mul (f3Mul (p.coeff a1 b1) (q.coeff (a - a1) (b - b1))) (r.coeff (i - a) (j - b)))))) =
      f3SumNat (i + 1) (fun a1 => f3SumNat (i - a1 + 1) (fun a2 =>
        f3SumNat (j + 1) (fun b1 => f3SumNat (j - b1 + 1) (fun b2 =>
          f3Mul (p.coeff a1 b1) (f3Mul (q.coeff a2 b2) (r.coeff (i - a1 - a2) (j - b1 - b2))))))) := by
    let F : Nat → Nat → Nat → F3 := fun a1 a2 a3 =>
      f3SumNat (j + 1) (fun b => f3SumNat (b + 1) (fun b1 =>
        f3Mul (f3Mul (p.coeff a1 b1) (q.coeff a2 (b - b1))) (r.coeff a3 (j - b))))
    change f3SumNat (i + 1) (fun a => f3SumNat (a + 1) (fun a1 => F a1 (a - a1) (i - a))) = _
    rw [f3SumNat_tri i F]
    apply f3SumNat_ext
    intro a1 _
    apply f3SumNat_ext
    intro a2 _
    dsimp [F]
    let G : Nat → Nat → Nat → F3 := fun b1 b2 b3 =>
      f3Mul (p.coeff a1 b1) (f3Mul (q.coeff a2 b2) (r.coeff (i - a1 - a2) b3))
    have hG : f3SumNat (j + 1) (fun b => f3SumNat (b + 1) (fun b1 =>
        f3Mul (f3Mul (p.coeff a1 b1) (q.coeff a2 (b - b1))) (r.coeff (i - a1 - a2) (j - b)))) =
        f3SumNat (j + 1) (fun b => f3SumNat (b + 1) (fun b1 => G b1 (b - b1) (j - b))) := by
      apply f3SumNat_ext
      intro b _
      apply f3SumNat_ext
      intro b1 _
      exact f3Mul_assoc _ _ _
    rw [hG, f3SumNat_tri j G]
  have hR : f3SumNat (i + 1) (fun a1 => f3SumNat (j + 1) (fun b1 =>
      f3Mul (p.coeff a1 b1) ((p2Mul q r).coeff (i - a1) (j - b1)))) =
      f3SumNat (i + 1) (fun a1 => f3SumNat (i - a1 + 1) (fun a2 =>
        f3SumNat (j + 1) (fun b1 => f3SumNat (j - b1 + 1) (fun b2 =>
          f3Mul (p.coeff a1 b1) (f3Mul (q.coeff a2 b2) (r.coeff (i - a1 - a2) (j - b1 - b2))))))) := by
    apply f3SumNat_ext
    intro a1 _
    have h1 : f3SumNat (j + 1) (fun b1 =>
        f3Mul (p.coeff a1 b1) ((p2Mul q r).coeff (i - a1) (j - b1))) =
        f3SumNat (j + 1) (fun b1 => f3SumNat (i - a1 + 1) (fun a2 => f3SumNat (j - b1 + 1) (fun b2 =>
          f3Mul (p.coeff a1 b1) (f3Mul (q.coeff a2 b2) (r.coeff (i - a1 - a2) (j - b1 - b2)))))) := by
      apply f3SumNat_ext
      intro b1 _
      rw [p2Mul_coeff, ← f3SumNat_mul_left]
      apply f3SumNat_ext
      intro a2 _
      rw [← f3SumNat_mul_left]
    rw [h1, f3SumNat_swap]
  rw [hL, hL2, ← hR]

lemma p2Zero_mul (p : Poly2) : Poly2Eq (p2Mul p2Zero p) p2Zero := by
  intro i j
  rw [p2Mul_coeff]
  apply f3SumNat_zero
  intro a _
  apply f3SumNat_zero
  intro b _
  exact f3Zero_mul _

lemma p2One_mul (p : Poly2) : Poly2Eq (p2Mul (p2Const .z1) p) p := by
  intro i j
  rw [p2Mul_coeff, f3SumNat_succ_front, f3SumNat_succ_front]
  have h1 : f3SumNat j (fun b => f3Mul ((p2Const .z1).coeff 0 (b + 1)) (p.coeff (i - 0) (j - (b + 1)))) = .z0 := by
    apply f3SumNat_zero
    intro b _
    change f3Mul (if 0 = 0 ∧ b + 1 = 0 then .z1 else .z0) _ = .z0
    simp [f3Zero_mul]
  have h2 : f3SumNat i (fun a => f3SumNat (j + 1) (fun b =>
      f3Mul ((p2Const .z1).coeff (a + 1) b) (p.coeff (i - (a + 1)) (j - b)))) = .z0 := by
    apply f3SumNat_zero
    intro a _
    apply f3SumNat_zero
    intro b _
    change f3Mul (if a + 1 = 0 ∧ b = 0 then .z1 else .z0) _ = .z0
    simp [f3Zero_mul]
  rw [h1, h2, f3Add_zero, f3Add_zero]
  change f3Mul .z1 (p.coeff (i - 0) (j - 0)) = p.coeff i j
  rw [Nat.sub_zero, Nat.sub_zero, f3One_mul]

lemma p2Mul_one (p : Poly2) : Poly2Eq (p2Mul p (p2Const .z1)) p :=
  poly2Eq_trans (p2Mul_comm p (p2Const .z1)) (p2One_mul p)

lemma poly2Eq_of_bound (p q : Poly2) (B : Nat) (hp : p.bound ≤ B) (hq : q.bound ≤ B)
    (h : ∀ i : Fin (B + 1), ∀ j : Fin (B + 1), p.coeff i.val j.val = q.coeff i.val j.val) :
    Poly2Eq p q := by
  intro i j
  by_cases hi : i < B + 1
  · by_cases hj : j < B + 1
    · exact h ⟨i, hi⟩ ⟨j, hj⟩
    · have hBj : B < j := by omega
      rw [p.vanish i j (Or.inr (Nat.lt_of_le_of_lt hp hBj)),
          q.vanish i j (Or.inr (Nat.lt_of_le_of_lt hq hBj))]
  · have hBi : B < i := by omega
    rw [p.vanish i j (Or.inl (Nat.lt_of_le_of_lt hp hBi)),
        q.vanish i j (Or.inl (Nat.lt_of_le_of_lt hq hBi))]

lemma coeff_mul_x (p : Poly2) (i j : Nat) :
    (p2Mul (p2Mono 1 0) p).coeff i j = if i = 0 then .z0 else p.coeff (i - 1) j := by
  change f3Add (f3Add .z0 (f3Add (f3Add .z0 (if 0 ≤ i ∧ 0 ≤ j then f3Mul ((p2Mono 1 0).coeff 0 0) (p.coeff (i - 0) (j - 0)) else .z0))
      (if 0 ≤ i ∧ 1 ≤ j then f3Mul ((p2Mono 1 0).coeff 0 1) (p.coeff (i - 0) (j - 1)) else .z0)))
    (f3Add (f3Add .z0 (if 1 ≤ i ∧ 0 ≤ j then f3Mul ((p2Mono 1 0).coeff 1 0) (p.coeff (i - 1) (j - 0)) else .z0))
      (if 1 ≤ i ∧ 1 ≤ j then f3Mul ((p2Mono 1 0).coeff 1 1) (p.coeff (i - 1) (j - 1)) else .z0)) = _
  have c00 : (p2Mono 1 0).coeff 0 0 = .z0 := rfl
  have c01 : (p2Mono 1 0).coeff 0 1 = .z0 := rfl
  have c10 : (p2Mono 1 0).coeff 1 0 = .z1 := rfl
  have c11 : (p2Mono 1 0).coeff 1 1 = .z0 := rfl
  rw [c00, c01, c10, c11]
  simp only [f3Zero_mul, f3One_mul, ite_self, f3Zero_add, f3Add_zero]
  cases i with
  | zero => simp
  | succ n =>
    have h1 : 1 ≤ n + 1 ∧ 0 ≤ j := ⟨Nat.succ_le_succ (Nat.zero_le n), Nat.zero_le j⟩
    rw [if_pos h1, Nat.sub_zero]
    simp

lemma part3 :
    (inMaxIdealX elemZ ∧ ¬ inMaxIdealXSq elemZ ∧ inMaxIdealX4 (qeMul elemZ elemZ)) ∧
     QuadExtEq (chartMap (qeZero discBlowupChart)) (qeZero discNormChart) ∧
     QuadExtEq (chartMap (qeOne discBlowupChart)) (qeOne discNormChart) ∧
     (∀ a b, QuadExtEq (chartMap (qeAdd a b)) (qeAdd (chartMap a) (chartMap b))) ∧
     (∀ a b, QuadExtEq (chartMap (qeMul a b)) (qeMul (chartMap a) (chartMap b))) ∧
     (∀ a b, QuadExtEq (chartMap a) (chartMap b) → QuadExtEq a b) ∧
     QuadExtEq (qeMul (chartMap chartX) normU) (chartMap chartZ1) ∧
     QuadExtEq (qeMul normU normU) (chartMap chartOnePlusY4) ∧
     (¬ ∃ a : QuadExt discBlowupChart, QuadExtEq (chartMap a) normU) := by
  have hZ_max : inMaxIdealX elemZ := rfl
  have hZ_notSq : ¬ inMaxIdealXSq elemZ := by
    intro ⟨_, _, _, hq⟩
    have h1 : elemZ.q.coeff 0 0 = .z1 := rfl
    rw [h1] at hq
    cases hq
  have hZ_sq4 : inMaxIdealX4 (qeMul elemZ elemZ) := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hi : i < 4 := by omega
      have hj : j < 4 := by omega
      have hFin : ∀ i' : Fin 4, ∀ j' : Fin 4,
          i'.val + j'.val < 4 → (qeMul elemZ elemZ).p.coeff i'.val j'.val = .z0 := by
        decide
      exact hFin ⟨i, hi⟩ ⟨j, hj⟩ hij
    · intro i j hij
      have hi : i < 3 := by omega
      have hj : j < 3 := by omega
      have hFin : ∀ i' : Fin 3, ∀ j' : Fin 3,
          i'.val + j'.val < 3 → (qeMul elemZ elemZ).q.coeff i'.val j'.val = .z0 := by
        decide
      exact hFin ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hMapZero : QuadExtEq (chartMap (qeZero discBlowupChart)) (qeZero discNormChart) := by
    refine ⟨poly2Eq_refl _, ?_⟩
    intro i j
    change (p2Mul (p2Mono 1 0) p2Zero).coeff i j = p2Zero.coeff i j
    rw [coeff_mul_x]
    cases i <;> rfl
  have hMapOne : QuadExtEq (chartMap (qeOne discBlowupChart)) (qeOne discNormChart) := by
    refine ⟨poly2Eq_refl _, ?_⟩
    intro i j
    change (p2Mul (p2Mono 1 0) p2Zero).coeff i j = p2Zero.coeff i j
    rw [coeff_mul_x]
    cases i <;> rfl
  have hMapAdd : ∀ a b, QuadExtEq (chartMap (qeAdd a b)) (qeAdd (chartMap a) (chartMap b)) := by
    intro a b
    refine ⟨poly2Eq_refl _, ?_⟩
    intro i j
    change (p2Mul (p2Mono 1 0) (p2Add a.q b.q)).coeff i j =
      f3Add ((p2Mul (p2Mono 1 0) a.q).coeff i j) ((p2Mul (p2Mono 1 0) b.q).coeff i j)
    rw [coeff_mul_x, coeff_mul_x, coeff_mul_x]
    cases i with
    | zero => rfl
    | succ n => rfl
  have hX2 : Poly2Eq (p2Mul (p2Mono 1 0) (p2Mono 1 0)) (p2Mono 2 0) := by
    apply poly2Eq_of_bound _ _ 2 (by decide) (by decide)
    decide
  have hDisc : Poly2Eq (p2Mul (p2Mono 2 0) discNormChart) discBlowupChart := by
    apply poly2Eq_of_bound _ _ 8 (by decide) (by decide)
    decide
  have hMapMul : ∀ a b, QuadExtEq (chartMap (qeMul a b)) (qeMul (chartMap a) (chartMap b)) := by
    intro a b
    let x := p2Mono 1 0
    have hp : Poly2Eq
        (p2Add (p2Mul a.p b.p) (p2Mul (p2Mul a.q b.q) discBlowupChart))
        (p2Add (p2Mul a.p b.p) (p2Mul (p2Mul (p2Mul x a.q) (p2Mul x b.q)) discNormChart)) := by
      apply p2Add_congr (poly2Eq_refl _)
      have hLHS : Poly2Eq (p2Mul (p2Mul a.q b.q) discBlowupChart)
          (p2Mul (p2Mul (p2Mul a.q b.q) (p2Mul x x)) discNormChart) :=
        poly2Eq_trans
          (p2Mul_congr (poly2Eq_refl _) (poly2Eq_symm hDisc))
          (poly2Eq_trans
            (poly2Eq_symm (p2Mul_assoc (p2Mul a.q b.q) (p2Mono 2 0) discNormChart))
            (p2Mul_congr (p2Mul_congr (poly2Eq_refl _) (poly2Eq_symm hX2)) (poly2Eq_refl _)))
      have hMid : Poly2Eq (p2Mul (p2Mul a.q b.q) (p2Mul x x))
          (p2Mul (p2Mul x a.q) (p2Mul x b.q)) :=
        poly2Eq_trans (p2Mul_assoc a.q b.q (p2Mul x x))
          (poly2Eq_trans
            (p2Mul_congr (poly2Eq_refl _)
              (poly2Eq_trans (poly2Eq_symm (p2Mul_assoc b.q x x))
                (poly2Eq_trans (p2Mul_congr (p2Mul_comm b.q x) (poly2Eq_refl _))
                  (p2Mul_comm (p2Mul x b.q) x))))
            (poly2Eq_trans
              (poly2Eq_symm (p2Mul_assoc a.q x (p2Mul x b.q)))
              (p2Mul_congr (p2Mul_comm a.q x) (poly2Eq_refl _))))
      exact poly2Eq_trans hLHS (p2Mul_congr hMid (poly2Eq_refl _))
    have hq : Poly2Eq
        (p2Mul x (p2Add (p2Mul a.p b.q) (p2Mul a.q b.p)))
        (p2Add (p2Mul a.p (p2Mul x b.q)) (p2Mul (p2Mul x a.q) b.p)) := by
      refine poly2Eq_trans (p2Left_distrib x (p2Mul a.p b.q) (p2Mul a.q b.p)) ?_
      apply p2Add_congr
      · exact poly2Eq_trans (poly2Eq_symm (p2Mul_assoc x a.p b.q))
          (poly2Eq_trans (p2Mul_congr (p2Mul_comm x a.p) (poly2Eq_refl b.q))
            (p2Mul_assoc a.p x b.q))
      · exact poly2Eq_symm (p2Mul_assoc x a.q b.p)
    exact ⟨hp, hq⟩
  have hMapInj : ∀ a b, QuadExtEq (chartMap a) (chartMap b) → QuadExtEq a b := by
    intro a b ⟨hp, hq⟩
    refine ⟨hp, ?_⟩
    intro i j
    have h1 := hq (i + 1) j
    change (p2Mul (p2Mono 1 0) a.q).coeff (i + 1) j = (p2Mul (p2Mono 1 0) b.q).coeff (i + 1) j at h1
    rw [coeff_mul_x, coeff_mul_x] at h1
    simpa using h1
  have hXU : QuadExtEq (qeMul (chartMap chartX) normU) (chartMap chartZ1) := by
    refine ⟨poly2Eq_of_bound _ _ 10 (by decide) (by decide) (by decide),
            poly2Eq_of_bound _ _ 10 (by decide) (by decide) (by decide)⟩
  have hU2 : QuadExtEq (qeMul normU normU) (chartMap chartOnePlusY4) := by
    refine ⟨poly2Eq_of_bound _ _ 8 (by decide) (by decide) (by decide),
            poly2Eq_of_bound _ _ 8 (by decide) (by decide) (by decide)⟩
  have hNotIm : ¬ ∃ a : QuadExt discBlowupChart, QuadExtEq (chartMap a) normU := by
    intro ⟨a, _, hq⟩
    have h0 := hq 0 0
    change (p2Mul (p2Mono 1 0) a.q).coeff 0 0 = normU.q.coeff 0 0 at h0
    rw [coeff_mul_x] at h0
    have h1 : normU.q.coeff 0 0 = .z1 := rfl
    rw [if_pos rfl, h1] at h0
    cases h0
  exact ⟨⟨hZ_max, hZ_notSq, hZ_sq4⟩, hMapZero, hMapOne, hMapAdd, hMapMul, hMapInj, hXU, hU2, hNotIm⟩

end OMA.P_mo_222450

theorem OMA.solution : type_of% @OMA.S_mo_222450.main := by
  exact ⟨OMA.P_mo_222450.part1a, OMA.P_mo_222450.part1b, OMA.P_mo_222450.part2a,
    OMA.P_mo_222450.part2b, OMA.P_mo_222450.part3⟩
