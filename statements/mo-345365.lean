import Mathlib.Logic.Basic

/-
MathOverflow 345365: Fiber of normalisation morphism
(https://mathoverflow.net/questions/345365)

Question: For an integral excellent scheme X with normalization eta : X~ -> X and a
closed point x in X, the fiber eta^{-1}(x) is in bijection with the maximal ideals of
the normalization of Spec(O^hat_{X,x}), where O^hat_{X,x} is the completed local ring
at x (EGA IV, 7.8.3(vii)). Although normalization also commutes with passage to the
completion of the strict Henselization O^{sh,hat}_{X,x} (Stacks Tag 0CBM), does the
bijection with eta^{-1}(x) remain true for O^{sh,hat}_{X,x}?

Answer: No in general. Passing from O^hat_{X,x} to O^{sh,hat}_{X,x} extends the
residue field k(x) to a separable closure, so each point q in eta^{-1}(x) splits into
[k(q) : k(x)]_sep maximal ideals in the normalization of O^{sh,hat}_{X,x}.

We formalize the exact affine counterexample over any field K of characteristic != 2
in which -1 is not a square (instantiated concretely by K = F_3 = Fin 3, and equally
valid for K = Q or R), namely the nodal curve A = K + t*L[t] ~= K[x,y]/(y^2 + x^2)
inside its normalization A~ = L[t], where L = K[i] = K[T]/(T^2 + 1):
1. Normalization of A = K + t*L[t]: A~ = L[t] is an integral domain, integral over A
   (every element satisfies a monic quadratic over A), contained in Frac(A) (via t),
   m = t*L[t] is a maximal ideal of A, and (t) is the UNIQUE prime ideal of A~ lying
   over m (so |eta^{-1}(m)| = 1 with separable residue field extension L/K of degree 2).
2. Completion O^hat = K + t*L[[t]] inside O^hat~ = L[[t]]: O^hat is a local ring with
   maximal ideal m^hat = t*L[[t]], O^hat~ is integral over O^hat and lies in Frac(O^hat),
   and (t) is still the UNIQUE prime ideal of O^hat~ lying over m^hat (bijection holds).
3. Completed strict Henselization O^{sh,hat} = {(f, g) in L[[t]] x L[[t]] : f(0) = g(0)}
   inside O^{sh,hat}~ = L[[t]] x L[[t]]: the separable splitting L[T]/(T^2 + 1) ~= L x L
   is realized explicitly, O^{sh,hat} is a local ring with maximal ideal m^{sh},
   O^{sh,hat}~ is integral over O^{sh,hat} (monic quadratic) and lies in its total ring
   of fractions (via the non-zerodivisor (t, t)), and the fiber over m^{sh} in
   O^{sh,hat}~ consists of EXACTLY TWO distinct maximal ideals M_1 != M_2, so no
   surjection (hence no bijection) exists from eta^{-1}(m) onto the strict-Henselian
   normalization fiber.
4. Concrete instantiation: F_3 = Fin 3 satisfies all field hypotheses of Parts 1-3.
-/

namespace OMA.S_mo_345365

theorem main :
    (∀ (K : Type) (zero one : K) (add mul : K → K → K) (neg inv : K → K),
      (∀ x y z, add (add x y) z = add x (add y z)) →
      (∀ x y, add x y = add y x) →
      (∀ x, add zero x = x) →
      (∀ x, add (neg x) x = zero) →
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) →
      (∀ x y, mul x y = mul y x) →
      (∀ x, mul one x = x) →
      (∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) →
      (∀ x, x ≠ zero → mul (inv x) x = one) →
      add one one ≠ zero →
      (∀ c : K, add (mul c c) one ≠ zero) →
      -- Quadratic field extension L = K[i] = K x K
      let zeroL : K × K := (zero, zero)
      let oneL : K × K := (one, zero)
      let iL : K × K := (zero, one)
      let addL : K × K → K × K → K × K := fun u v => (add u.1 v.1, add u.2 v.2)
      let negL : K × K → K × K := fun u => (neg u.1, neg u.2)
      let mulL : K × K → K × K → K × K := fun u v =>
        (add (mul u.1 v.1) (neg (mul u.2 v.2)), add (mul u.1 v.2) (mul u.2 v.1))
      -- Formal power series L[[t]] = Nat -> K x K and polynomial subring L[t]
      let sumL : Nat → (Nat → K × K) → K × K := fun n f =>
        Nat.rec zeroL (fun k acc => addL acc (f k)) n
      let zeroPS : Nat → K × K := fun _ => zeroL
      let onePS : Nat → K × K := fun n => if n = 0 then oneL else zeroL
      let tPS : Nat → K × K := fun n => if n = 1 then oneL else zeroL
      let addPS : (Nat → K × K) → (Nat → K × K) → (Nat → K × K) := fun f g n =>
        addL (f n) (g n)
      let mulPS : (Nat → K × K) → (Nat → K × K) → (Nat → K × K) := fun f g n =>
        sumL (n + 1) (fun k => mulL (f k) (g (n - k)))
      let isPoly : (Nat → K × K) → Prop := fun f => ∃ N : Nat, ∀ n, N ≤ n → f n = zeroL
      -- Curve A = K + t*L[t] and its maximal ideal m = t*L[t]
      let inA : (Nat → K × K) → Prop := fun f => isPoly f ∧ (f 0).2 = zero
      let inM : (Nat → K × K) → Prop := fun f => isPoly f ∧ f 0 = zeroL
      -- Completed local ring A_hat = K + t*L[[t]] and its maximal ideal m_hat = t*L[[t]]
      let inAhat : (Nat → K × K) → Prop := fun f => (f 0).2 = zero
      let inMhat : (Nat → K × K) → Prop := fun f => f 0 = zeroL
      -- Completed strict Henselization A_sh_hat = {(f, g) in L[[t]] x L[[t]] : f 0 = g 0}
      let zeroP : (Nat → K × K) × (Nat → K × K) := (zeroPS, zeroPS)
      let oneP : (Nat → K × K) × (Nat → K × K) := (onePS, onePS)
      let addP : ((Nat → K × K) × (Nat → K × K)) →
          ((Nat → K × K) × (Nat → K × K)) → ((Nat → K × K) × (Nat → K × K)) :=
        fun p q => (addPS p.1 q.1, addPS p.2 q.2)
      let mulP : ((Nat → K × K) × (Nat → K × K)) →
          ((Nat → K × K) × (Nat → K × K)) → ((Nat → K × K) × (Nat → K × K)) :=
        fun p q => (mulPS p.1 q.1, mulPS p.2 q.2)
      let inAsh : ((Nat → K × K) × (Nat → K × K)) → Prop := fun p => p.1 0 = p.2 0
      let inMsh : ((Nat → K × K) × (Nat → K × K)) → Prop := fun p =>
        p.1 0 = zeroL ∧ p.2 0 = zeroL
      let inM1 : ((Nat → K × K) × (Nat → K × K)) → Prop := fun p => p.1 0 = zeroL
      let inM2 : ((Nat → K × K) × (Nat → K × K)) → Prop := fun p => p.2 0 = zeroL
      -- Part 1: Normalization A~ = L[t] of A = K + t*L[t] has unique prime (t) over m
      ((∀ f g, isPoly f → isPoly g → mulPS f g = zeroPS → f = zeroPS ∨ g = zeroPS) ∧
       (∀ f, isPoly f → ∃ a1 a0, inA a1 ∧ inA a0 ∧
          addPS (mulPS f f) (addPS (mulPS a1 f) a0) = zeroPS) ∧
       (inA tPS ∧ tPS ≠ zeroPS ∧ ∀ f, isPoly f → inA (mulPS tPS f)) ∧
       (∀ f, inA f → ¬ inM f → ∃ g h, inA g ∧ inM h ∧ addPS (mulPS f g) h = onePS) ∧
       (∀ P : (Nat → K × K) → Prop,
          (∀ f g, isPoly f → isPoly g → P f → P g → P (addPS f g)) →
          (∀ f g, isPoly f → isPoly g → P g → P (mulPS f g)) →
          (∀ f, inA f → (P f ↔ inM f)) →
          ∀ f, isPoly f → (P f ↔ inM f))) ∧
      -- Part 2: Completion A_hat = K + t*L[[t]] inside A_hat~ = L[[t]] preserves bijection
      ((∀ f, inAhat f → ¬ inMhat f → ∃ g, inAhat g ∧ mulPS f g = onePS) ∧
       (∀ f, ∃ a1 a0, inAhat a1 ∧ inAhat a0 ∧
          addPS (mulPS f f) (addPS (mulPS a1 f) a0) = zeroPS) ∧
       (inAhat tPS ∧ (∀ f, mulPS tPS f = zeroPS → f = zeroPS) ∧
          ∀ f, inAhat (mulPS tPS f)) ∧
       (∀ P : (Nat → K × K) → Prop,
          (∀ f g, P f → P g → P (addPS f g)) →
          (∀ f g, P g → P (mulPS f g)) →
          (∀ f, inAhat f → (P f ↔ inMhat f)) →
          ∀ f, P f ↔ inMhat f)) ∧
      -- Part 3: Strict Henselization completion A_sh_hat inside L[[t]] x L[[t]] breaks bijection
      -- (a) Separable splitting L[T]/(T^2 + 1) ~= L x L via (a, b) |-> (a + b*i, a - b*i)
      ((∃ invSplit : (K × K) × (K × K) → (K × K) × (K × K),
          let split : (K × K) × (K × K) → (K × K) × (K × K) := fun z =>
            (addL z.1 (mulL z.2 iL), addL z.1 (negL (mulL z.2 iL)))
          (∀ z, invSplit (split z) = z) ∧
          (∀ w, split (invSplit w) = w) ∧
          (∀ z1 z2,
            let mulLT : (K × K) × (K × K) → (K × K) × (K × K) → (K × K) × (K × K) :=
              fun u v => (addL (mulL u.1 v.1) (negL (mulL u.2 v.2)),
                          addL (mulL u.1 v.2) (mulL u.2 v.1))
            split (mulLT z1 z2) =
              (mulL (split z1).1 (split z2).1, mulL (split z1).2 (split z2).2))) ∧
       -- (b) A_sh_hat is local, L[[t]] x L[[t]] is integral over A_sh_hat and in Frac(A_sh_hat)
       (∀ p, inAsh p → ¬ inMsh p → ∃ q, inAsh q ∧ mulP p q = oneP) ∧
       (∀ p, ∃ a1 a0, inAsh a1 ∧ inAsh a0 ∧
          addP (mulP p p) (addP (mulP a1 p) a0) = zeroP) ∧
       (inAsh (tPS, tPS) ∧ (∀ p, mulP (tPS, tPS) p = zeroP → p = zeroP) ∧
          ∀ p, inAsh (mulP (tPS, tPS) p)) ∧
       -- (c) M_1 and M_2 are two distinct maximal ideals lying over m_sh
       (∀ p, inAsh p → (inM1 p ↔ inMsh p)) ∧
       (∀ p, ¬ inM1 p → ∃ q r, inM1 r ∧ addP (mulP p q) r = oneP) ∧
       (∀ p, inAsh p → (inM2 p ↔ inMsh p)) ∧
       (∀ p, ¬ inM2 p → ∃ q r, inM2 r ∧ addP (mulP p q) r = oneP) ∧
       (∃ p, inM1 p ∧ ¬ inM2 p) ∧
       -- (d) Every prime ideal of L[[t]] x L[[t]] lying over m_sh is M_1 or M_2
       (∀ P : ((Nat → K × K) × (Nat → K × K)) → Prop,
          (∀ p q, P p → P q → P (addP p q)) →
          (∀ p q, P q → P (mulP p q)) →
          (∀ p q, P (mulP p q) → P p ∨ P q) →
          (∀ p, inAsh p → (P p ↔ inMsh p)) →
          (∀ p, P p ↔ inM1 p) ∨ (∀ p, P p ↔ inM2 p)) ∧
       -- (e) No surjection (hence no bijection) from the 1-point fiber eta^{-1}(m)
       --     onto the 2-point strict-Henselian fiber {M_1, M_2}
       (¬ ∃ φ : ((Nat → K × K) → Prop) → (((Nat → K × K) × (Nat → K × K)) → Prop),
          (∀ Q : ((Nat → K × K) × (Nat → K × K)) → Prop,
            ((∀ p, Q p ↔ inM1 p) ∨ (∀ p, Q p ↔ inM2 p)) →
            ∃ P : (Nat → K × K) → Prop,
              (∀ f, isPoly f → (P f ↔ inM f)) ∧
              (∀ f, P f → isPoly f) ∧
              (∀ p, φ P p ↔ Q p))))) ∧
    -- Part 4: Concrete field witness K = F_3 = Fin 3 satisfying all hypotheses of Parts 1-3
    (∃ (K : Type) (zero one : K) (add mul : K → K → K) (neg inv : K → K),
      (∀ x y z, add (add x y) z = add x (add y z)) ∧
      (∀ x y, add x y = add y x) ∧
      (∀ x, add zero x = x) ∧
      (∀ x, add (neg x) x = zero) ∧
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x y, mul x y = mul y x) ∧
      (∀ x, mul one x = x) ∧
      (∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) ∧
      (∀ x, x ≠ zero → mul (inv x) x = one) ∧
      add one one ≠ zero ∧
      (∀ c : K, add (mul c c) one ≠ zero)) := by
  sorry

end OMA.S_mo_345365
