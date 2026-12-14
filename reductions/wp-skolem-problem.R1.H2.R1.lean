import OMAReductions.R_wp_skolem_problem_R1

/-!
For a normalized recurrence of order two with two integer characteristic roots,
a zero must occur within an explicit bound in the input magnitudes. The finite
search for zeros within that bound is primitive recursive. The remaining cases
are nonsplit recurrences of order two and recurrences of larger order.

Credit to @Oceanswave for the normalization and computability reference in
`wp-skolem-problem.R1.H1`.
-/

open OMA.S_wp_skolem_problem

namespace OMA.R_wp_skolem_problem_R1_H2_R1

private theorem seq_init (p : List ℤ × List ℤ) {i : ℕ} (hi : i < p.1.length) :
    seqOf p i = p.2.getD i 0 :=
  (recurrenceOf p.1).mkSol_eq_init (fun j => p.2.getD j 0) ⟨i,hi⟩

private theorem seq_step (p : List ℤ × List ℤ) (order : p.1.length = 2) (n : ℕ) :
    seqOf p (n+2) = p.1.getD 0 0 * seqOf p n + p.1.getD 1 0 * seqOf p (n+1) := by
  rcases p with ⟨c,x⟩
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp order
  have h := (recurrenceOf [a,b]).is_sol_mkSol (fun i => x.getD i 0) n
  change seqOf ([a,b],x) (n+2) =
    ∑ j : Fin 2, ([a,b] : List ℤ).get j * seqOf ([a,b],x) (n+j.val) at h
  rw [Fin.sum_univ_two] at h
  simpa using h

private theorem twoStep {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (step : ∀ n, P n → P (n+1) → P (n+2)) : ∀ n, P n := by
  have pair (n : ℕ) : P n ∧ P (n+1) := by
    induction n with
    | zero => exact ⟨h0,h1⟩
    | succ n ih => exact ⟨ih.2, step n ih.1 ih.2⟩
  exact fun n => (pair n).1

private theorem unique2 {a b : ℤ} {u v : ℕ → ℤ}
    (hu : ∀ n, u (n+2) = a*u n + b*u (n+1))
    (hv : ∀ n, v (n+2) = a*v n + b*v (n+1))
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : ∀ n, u n = v n := by
  refine twoStep (P := fun n => u n = v n) h0 h1 ?_
  intro n h hn
  rw [hu n, hv n, h, hn]

private theorem geometric {a b z : ℤ} (hz : z^2 = a + b*z) (n : ℕ) :
    z^(n+2) = a*z^n + b*z^(n+1) := by
  rw [pow_add z n 2, hz, pow_succ z n]
  ring

private theorem distinct_formula {u : ℕ → ℤ} {a b r s : ℤ}
    (rec : ∀ n, u (n+2) = a*u n + b*u (n+1))
    (hr : r+s=b) (hs : -(r*s)=a) (n : ℕ) :
    (r-s)*u n = (u 1-s*u 0)*r^n + (r*u 0-u 1)*s^n := by
  have rootR : r^2 = a+b*r := by rw [← hr, ← hs]; ring
  have rootS : s^2 = a+b*s := by rw [← hr, ← hs]; ring
  refine unique2 (a := a) (b := b) (u := fun j => (r-s)*u j)
    (v := fun j => (u 1-s*u 0)*r^j + (r*u 0-u 1)*s^j) ?_ ?_ ?_ ?_ n
  · intro j
    rw [rec j]
    ring
  · intro j
    rw [geometric rootR j, geometric rootS j]
    ring
  · simp
    ring
  · simp
    ring

private theorem repeated_formula {u : ℕ → ℤ} {a b r : ℤ}
    (rec : ∀ n, u (n+2) = a*u n + b*u (n+1))
    (hr : r+r=b) (hs : -(r*r)=a) (n : ℕ) :
    r*u n = r^n*(r*u 0+(n:ℤ)*(u 1-r*u 0)) := by
  refine unique2 (a := a) (b := b) (u := fun j => r*u j)
    (v := fun j => r^j*(r*u 0+(j:ℤ)*(u 1-r*u 0))) ?_ ?_ ?_ ?_ n
  · intro j
    rw [rec j]
    ring
  · intro j
    rw [← hr, ← hs, show j+2=(j+1)+1 by omega, pow_succ r (j+1), pow_succ r j]
    push_cast
    ring
  · simp
  · simp

/-- For unequal natural moduli, the ratio of the powers grows at least linearly. -/
private theorem exponential_growth {s r : ℕ} (h : s < r) (n : ℕ) :
    (s+n)*s^n ≤ s*r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have main : (s+n+1)*s ≤ (s+n)*r := calc
      _ ≤ (s+n)*(s+1) := by nlinarith only [Nat.zero_le n]
      _ ≤ _ := Nat.mul_le_mul_left _ h
    calc
      (s+(n+1))*s^(n+1) = ((s+n+1)*s)*s^n := by rw [pow_succ]; ring
      _ ≤ ((s+n)*r)*s^n := Nat.mul_le_mul_right _ main
      _ = ((s+n)*s^n)*r := by ring
      _ ≤ (s*r^n)*r := Nat.mul_le_mul_right _ ih
      _ = s*r^(n+1) := by rw [pow_succ, ← mul_assoc]

private theorem root_sizes {a r s : ℤ} (ha : a ≠ 0) (hp : -(r*s) = a) :
    r ≠ 0 ∧ s ≠ 0 ∧ r.natAbs ≤ a.natAbs ∧ s.natAbs ≤ a.natAbs := by
  have hr : r ≠ 0 := by intro hz; exact ha (by simpa [hz] using hp.symm)
  have hs : s ≠ 0 := by intro hz; exact ha (by simpa [hz] using hp.symm)
  have h : r.natAbs*s.natAbs = a.natAbs := by
    simpa only [Int.natAbs_neg, Int.natAbs_mul] using congrArg Int.natAbs hp
  have hrp : 1 ≤ r.natAbs := Int.natAbs_pos.mpr hr
  have hsp : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs
  refine ⟨hr,hs,?_,?_⟩
  · simpa only [mul_one,h] using Nat.mul_le_mul_left r.natAbs hsp
  · simpa only [one_mul,h] using Nat.mul_le_mul_right s.natAbs hrp

private theorem dominated_zero {u : ℕ → ℤ} {a b r s : ℤ}
    (rec : ∀ n, u (n+2) = a*u n + b*u (n+1))
    (ha : a ≠ 0) (hu : u 0 ≠ 0) (hr : r+s=b) (hs : -(r*s)=a)
    (dom : s.natAbs < r.natAbs) {n : ℕ} (zero : u n = 0) :
    n ≤ a.natAbs * ((u 1).natAbs + a.natAbs * (u 0).natAbs + (u 0).natAbs) + 1 := by
  obtain ⟨_,hs0,hrB,hsB⟩ := root_sizes ha hs
  have equation := distinct_formula rec hr hs n
  rw [zero,mul_zero] at equation
  have leading : u 1-s*u 0 ≠ 0 := by
    intro h
    rw [h,zero_mul,zero_add] at equation
    have trailing : r*u 0-u 1 = 0 :=
      (mul_eq_zero.mp equation.symm).resolve_right (pow_ne_zero _ hs0)
    have balance : (r-s)*u 0 = (u 1-s*u 0)+(r*u 0-u 1) := by ring
    rw [h,trailing,zero_add] at balance
    have same : r = s := sub_eq_zero.mp ((mul_eq_zero.mp balance).resolve_right hu)
    rw [same] at dom
    exact (lt_irrefl _ dom)
  have eqNeg : (u 1-s*u 0)*r^n = -((r*u 0-u 1)*s^n) := by
    linarith only [equation]
  have magnitudes :
      (u 1-s*u 0).natAbs * r.natAbs^n = (r*u 0-u 1).natAbs * s.natAbs^n := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg] using congrArg Int.natAbs eqNeg
  have lower : r.natAbs^n ≤ (r*u 0-u 1).natAbs * s.natAbs^n := calc
    _ = 1 * r.natAbs^n := by simp
    _ ≤ (u 1-s*u 0).natAbs * r.natAbs^n :=
      Nat.mul_le_mul_right _ (Int.natAbs_pos.mpr leading)
    _ = _ := magnitudes
  have middle : (s.natAbs+n)*s.natAbs^n ≤
      (s.natAbs*(r*u 0-u 1).natAbs)*s.natAbs^n := calc
    _ ≤ s.natAbs*r.natAbs^n := exponential_growth dom n
    _ ≤ s.natAbs*((r*u 0-u 1).natAbs*s.natAbs^n) := Nat.mul_le_mul_left _ lower
    _ = _ := by ring
  have canceled : s.natAbs+n ≤ s.natAbs*(r*u 0-u 1).natAbs :=
    Nat.le_of_mul_le_mul_right middle (pow_pos (Int.natAbs_pos.mpr hs0) _)
  have trailingBound : (r*u 0-u 1).natAbs ≤ (u 1).natAbs + a.natAbs*(u 0).natAbs := calc
    _ ≤ (r*u 0).natAbs + (u 1).natAbs := Int.natAbs_sub_le _ _
    _ = (u 1).natAbs + r.natAbs*(u 0).natAbs := by rw [Int.natAbs_mul, add_comm]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hrB) _
  have bound := Nat.mul_le_mul hsB trailingBound
  calc
    n ≤ s.natAbs*(r*u 0-u 1).natAbs := by omega
    _ ≤ a.natAbs * ((u 1).natAbs + a.natAbs * (u 0).natAbs) := bound
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_succ _)

private theorem repeated_zero {u : ℕ → ℤ} {a b r : ℤ}
    (rec : ∀ n, u (n+2) = a*u n + b*u (n+1))
    (ha : a ≠ 0) (hu : u 0 ≠ 0) (hr : r+r=b) (hs : -(r*r)=a)
    {n : ℕ} (zero : u n = 0) :
    n ≤ a.natAbs * ((u 1).natAbs + a.natAbs * (u 0).natAbs + (u 0).natAbs) + 1 := by
  obtain ⟨hr0,_,hrB,_⟩ := root_sizes ha hs
  have eq := repeated_formula rec hr hs n
  rw [zero,mul_zero] at eq
  have cancel : r*u 0+(n:ℤ)*(u 1-r*u 0) = 0 :=
    (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ hr0)
  have nonzero : u 1-r*u 0 ≠ 0 := by
    intro hz
    rw [hz,mul_zero,add_zero] at cancel
    exact mul_ne_zero hr0 hu cancel
  have eqNeg : (n:ℤ)*(u 1-r*u 0) = -(r*u 0) := by linarith only [cancel]
  have magnitude : n*(u 1-r*u 0).natAbs = r.natAbs*(u 0).natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast] using congrArg Int.natAbs eqNeg
  calc
    n = n * 1 := by simp
    _ ≤ n * (u 1-r*u 0).natAbs := Nat.mul_le_mul_left _ (Int.natAbs_pos.mpr nonzero)
    _ = r.natAbs*(u 0).natAbs := magnitude
    _ ≤ a.natAbs*(u 0).natAbs := Nat.mul_le_mul_right _ hrB
    _ ≤ a.natAbs*((u 1).natAbs + a.natAbs*(u 0).natAbs + (u 0).natAbs) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ _ := Nat.le_succ _

/-- In the equal-modulus distinct-root case the two parity subsequences stay nonzero. -/
private theorem zero_le_cutoff {u : ℕ → ℤ} {a b r s : ℤ}
    (rec : ∀ n, u (n+2) = a*u n + b*u (n+1))
    (ha : a ≠ 0) (h0 : u 0 ≠ 0) (h1 : u 1 ≠ 0)
    (hr : r+s=b) (hs : -(r*s)=a) {n : ℕ} (zero : u n = 0) :
    n ≤ a.natAbs * ((u 1).natAbs + a.natAbs * (u 0).natAbs + (u 0).natAbs) + 1 := by
  by_cases same : r = s
  · subst s
    exact repeated_zero rec ha h0 hr hs zero
  · rcases lt_trichotomy s.natAbs r.natAbs with h | h | h
    · exact dominated_zero rec ha h0 hr hs h zero
    · have opposite : s = -r := (Int.natAbs_eq_natAbs_iff.mp h).resolve_left (Ne.symm same)
      have hb : b = 0 := by rw [← hr, opposite]; ring
      have allNonzero : ∀ j, u j ≠ 0 := by
        refine twoStep (P := fun j => u j ≠ 0) h0 h1 ?_
        intro j hj _
        rw [rec j, hb, zero_mul, add_zero]
        exact mul_ne_zero ha hj
      exact (allNonzero n zero).elim
    · exact dominated_zero rec ha h0 (by rwa [add_comm]) (by rwa [mul_comm s r]) h zero

private theorem integral_zero_le {p : List ℤ × List ℤ} (horder : p.1.length = 2)
    (hn : p.2.length = p.1.length ∧ p.1.getD 0 0 ≠ 0 ∧ ∀ x ∈ p.2, x ≠ 0)
    (hr : ∃ r s : ℤ, r + s = p.1.getD 1 0 ∧ -(r * s) = p.1.getD 0 0) {n : ℕ} (zero : seqOf p n = 0) :
    n ≤ (p.1.getD 0 0).natAbs * ((p.2.getD 1 0).natAbs +
      (p.1.getD 0 0).natAbs * (p.2.getD 0 0).natAbs + (p.2.getD 0 0).natAbs) + 1 := by
  obtain ⟨hlen, hc, hi⟩ := hn
  obtain ⟨r,s,hsum,hprod⟩ := hr
  have initNZ (i : ℕ) (h : i < 2) : seqOf p i ≠ 0 := by
    rw [seq_init p (by omega)]
    apply hi
    have hil : i < p.2.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    exact List.getElem_mem _
  simpa only [seq_init p (by omega : 0 < p.1.length),
    seq_init p (by omega : 1 < p.1.length)] using
    zero_le_cutoff (seq_step p horder) hc (initNZ 0 (by decide)) (initNZ 1 (by decide)) hsum hprod zero


private theorem code_pos (n : ℕ) : Encodable.encode (Int.ofNat n) = 2*n := by
  change Equiv.natSumNatEquivNat (Sum.inl n) = _
  simp [Equiv.natSumNatEquivNat_apply]

private theorem code_neg (n : ℕ) : Encodable.encode (Int.negSucc n) = 2*n+1 := by
  change Equiv.natSumNatEquivNat (Sum.inr n) = _
  simp [Equiv.natSumNatEquivNat_apply]

/-- Represent an integer as a difference of naturals, computably from its code. -/
private theorem signed_repr :
    ∃ signed : ℤ → ℕ × ℕ, Primrec signed ∧
      (∀ z, ((signed z).1 : ℤ) - (signed z).2 = z) ∧
      ∀ z, (signed z).1 + (signed z).2 = z.natAbs := by
  let signed (z : ℤ) : ℕ × ℕ :=
    let e := Encodable.encode z
    if e % 2 = 0 then (e / 2, 0) else (0, e / 2 + 1)
  have signed_pos (n : ℕ) : signed (Int.ofNat n) = (n,0) := by
    simp only [signed, code_pos, show (2*n)%2=0 by omega, if_true,
      show (2*n)/2=n by omega]
  have signed_neg (n : ℕ) : signed (Int.negSucc n) = (0,n+1) := by
    simp [signed, code_neg, show (2*n+1)%2=1 by omega, show (2*n+1)/2=n by omega]
  refine ⟨signed, ?_, ?_, ?_⟩
  · have e : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
    have half := Primrec.nat_div.comp e (Primrec.const (2:ℕ))
    have parity := Primrec.nat_mod.comp e (Primrec.const (2:ℕ))
    exact Primrec.ite (Primrec.eq.comp parity (Primrec.const (0:ℕ)))
      (half.pair (Primrec.const (0:ℕ)))
      ((Primrec.const (0:ℕ)).pair (Primrec.nat_add.comp half (Primrec.const (1:ℕ))))
  · intro z
    cases z with
    | ofNat n => rw [signed_pos]; simp
    | negSucc n => rw [signed_neg]; simp [Int.negSucc_eq]
  · intro z
    cases z with
    | ofNat n => rw [signed_pos]; simp
    | negSucc n => rw [signed_neg]; simp

/-- Bounded zero search for normalized quadratic recurrences. -/
private theorem handled_comp :
    ComputablePred (fun p : List ℤ × List ℤ =>
      p.1.length = 2 ∧
      (p.2.length = p.1.length ∧ p.1.getD 0 0 ≠ 0 ∧ ∀ x ∈ p.2, x ≠ 0) ∧
      ∃ n ≤ (let m := (p.1.getD 0 0).natAbs
             m * ((p.2.getD 1 0).natAbs + m * (p.2.getD 0 0).natAbs +
               (p.2.getD 0 0).natAbs) + 1), seqOf p n = 0) := by
  let Input := List ℤ × List ℤ
  let Signed := ℕ × ℕ
  let State := Signed × Signed
  obtain ⟨signed, signed_prim, value_signed, abs_signed⟩ := signed_repr
  let value (s : Signed) : ℤ := (s.1 : ℤ) - (s.2 : ℤ)
  let add (x y : Signed) : Signed := (x.1 + y.1, x.2 + y.2)
  let mul (x y : Signed) : Signed := (x.1*y.1 + x.2*y.2, x.1*y.2 + x.2*y.1)
  have value_add (x y : Signed) : value (add x y) = value x + value y := by
    simp [value,add]
    ring
  have value_mul (x y : Signed) : value (mul x y) = value x * value y := by
    simp [value,mul]
    ring
  have value_zero (s : Signed) : value s = 0 ↔ s.1 = s.2 := by
    dsimp only [value]
    omega

  have p11 : Primrec (fun p : Signed × Signed => p.1.1) := Primrec.fst.comp Primrec.fst
  have p12 : Primrec (fun p : Signed × Signed => p.1.2) := Primrec.snd.comp Primrec.fst
  have p21 : Primrec (fun p : Signed × Signed => p.2.1) := Primrec.fst.comp Primrec.snd
  have p22 : Primrec (fun p : Signed × Signed => p.2.2) := Primrec.snd.comp Primrec.snd
  have add_prim : Primrec₂ add :=
    (Primrec.nat_add.comp p11 p21).pair (Primrec.nat_add.comp p12 p22)
  have mul_prim : Primrec₂ mul :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp p11 p21) (Primrec.nat_mul.comp p12 p22)).pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp p11 p22) (Primrec.nat_mul.comp p12 p21))
  have coeff_prim (i : ℕ) : Primrec (fun p : Input => p.1.getD i 0) :=
    (Primrec.list_getD (0:ℤ)).comp Primrec.fst (Primrec.const i)
  have init_prim (i : ℕ) : Primrec (fun p : Input => p.2.getD i 0) :=
    (Primrec.list_getD (0:ℤ)).comp Primrec.snd (Primrec.const i)

  let cutoff (p : Input) : ℕ :=
    let m := (p.1.getD 0 0).natAbs
    m * ((p.2.getD 1 0).natAbs + m * (p.2.getD 0 0).natAbs +
      (p.2.getD 0 0).natAbs) + 1
  have abs_prim : Primrec Int.natAbs :=
    (Primrec.nat_add.comp (Primrec.fst.comp signed_prim) (Primrec.snd.comp signed_prim)).of_eq
      abs_signed
  have cutoff_prim : Primrec cutoff := by
    have hm := abs_prim.comp (coeff_prim 0)
    have hx := abs_prim.comp (init_prim 0)
    have hy := abs_prim.comp (init_prim 1)
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp hm
      (Primrec.nat_add.comp (Primrec.nat_add.comp hy (Primrec.nat_mul.comp hm hx)) hx))
      (Primrec.const 1)

  let pairStep (p : Input) (w : State) : State :=
    (w.2, add (mul (signed (p.1.getD 0 0)) w.1) (mul (signed (p.1.getD 1 0)) w.2))
  let evaluate (p : Input) (n : ℕ) : State :=
    n.rec (signed (p.2.getD 0 0), signed (p.2.getD 1 0)) (fun _ w => pairStep p w)
  have evaluate_value (p : Input) (order : p.1.length = 2) (n : ℕ) :
      value (evaluate p n).1 = seqOf p n ∧
      value (evaluate p n).2 = seqOf p (n+1) := by
    induction n with
    | zero =>
      exact ⟨(value_signed _).trans (seq_init p (by omega : 0 < p.1.length)).symm,
        (value_signed _).trans (seq_init p (by omega : 1 < p.1.length)).symm⟩
    | succ n ih =>
      change value (pairStep p (evaluate p n)).1 = seqOf p (n+1) ∧
        value (pairStep p (evaluate p n)).2 = seqOf p (n+2)
      refine ⟨ih.2, ?_⟩
      change value (add (mul (signed (p.1.getD 0 0)) (evaluate p n).1)
        (mul (signed (p.1.getD 1 0)) (evaluate p n).2)) = seqOf p (n+2)
      have value_signed' (z : ℤ) : value (signed z) = z := value_signed z
      simp only [value_add, value_mul, value_signed', ih.1, ih.2, seq_step p order n]
  have pairStep_prim : Primrec₂ pairStep := by
    have u0 := signed_prim.comp ((coeff_prim 0).comp (Primrec.fst (β := State)))
    have u1 := signed_prim.comp ((coeff_prim 1).comp (Primrec.fst (β := State)))
    have v0 : Primrec (fun t : Input × State => t.2.1) := Primrec.fst.comp Primrec.snd
    have v1 : Primrec (fun t : Input × State => t.2.2) := Primrec.snd.comp Primrec.snd
    exact v1.pair (add_prim.comp (mul_prim.comp u0 v0) (mul_prim.comp u1 v1))
  have evaluate_prim : Primrec₂ evaluate :=
    Primrec.nat_rec (g := fun p (w : ℕ × State) => pairStep p w.2)
      ((signed_prim.comp (init_prim 0)).pair (signed_prim.comp (init_prim 1)))
      (pairStep_prim.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂

  let trial (i : ℕ) (p : Input) : Prop := (evaluate p i).1.1 = (evaluate p i).1.2
  have trial_iff (p : Input) (order : p.1.length = 2) (i : ℕ) :
      trial i p ↔ seqOf p i = 0 := by
    change (evaluate p i).1.1 = (evaluate p i).1.2 ↔ seqOf p i = 0
    rw [← value_zero, (evaluate_value p order i).1]
  have trial_prim : PrimrecRel trial := by
    have ev : Primrec (fun t : ℕ × Input => (evaluate t.2 t.1).1) :=
      Primrec.fst.comp (evaluate_prim.comp Primrec.snd Primrec.fst)
    exact Primrec.eq.comp (Primrec.fst.comp ev) (Primrec.snd.comp ev)
  have bounded_prim : PrimrecPred (fun p => ∃ n ≤ cutoff p, trial n p) :=
    ((PrimrecRel.exists_mem_list trial_prim).comp
      (Primrec.list_range.comp (Primrec.nat_add.comp cutoff_prim (Primrec.const 1)))
      Primrec.id).of_eq (by intro p; simp)
  have lenL : Primrec (fun p : Input => p.1.length) := Primrec.list_length.comp Primrec.fst
  have lenR : Primrec (fun p : Input => p.2.length) := Primrec.list_length.comp Primrec.snd
  have nz : PrimrecPred (fun z : ℤ => z ≠ 0) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).not
  have norm_prim :=
    (Primrec.eq.comp lenR lenL).and
      ((nz.comp (coeff_prim 0)).and (nz.forall_mem_list.comp Primrec.snd))
  apply ComputablePred.of_eq
    (((Primrec.eq.comp lenL (Primrec.const 2)).and (norm_prim.and bounded_prim)).computablePred)
  intro p
  constructor
  · rintro ⟨order,norm,n,hn,ht⟩
    exact ⟨order,norm,n,hn,(trial_iff p order n).mp ht⟩
  · rintro ⟨order,norm,n,hn,hz⟩
    exact ⟨order,norm,n,hn,(trial_iff p order n).mpr hz⟩

private theorem comp_or {f g : (List ℤ × List ℤ) → Prop} (hf : ComputablePred f) (hg : ComputablePred g) :
    ComputablePred (fun p => f p ∨ g p) := by
  obtain ⟨b,hb,he⟩ := ComputablePred.computable_iff.mp hf
  obtain ⟨c,hc,hcEq⟩ := ComputablePred.computable_iff.mp hg
  refine ComputablePred.computable_iff.mpr ⟨fun p => b p || c p, Primrec.or.to_comp.comp hb hc, ?_⟩
  rw [he,hcEq]
  funext p
  exact propext (by change (b p=true ∨ c p=true) ↔ (b p || c p)=true; rw [Bool.or_eq_true])

/-- Decidability for normalized quadratic recurrences without integral splitting. -/
def H1 : Prop :=
  ComputablePred fun p : List ℤ × List ℤ =>
    p.1.length = 2 ∧
    (p.2.length = p.1.length ∧ p.1.getD 0 0 ≠ 0 ∧ ∀ x ∈ p.2, x ≠ 0) ∧
    (¬ ∃ r s : ℤ, r + s = p.1.getD 1 0 ∧ -(r * s) = p.1.getD 0 0) ∧
    ∃ n, seqOf p n = 0

/-- Decidability for normalized recurrences of order at least three. -/
def H2 : Prop :=
  ComputablePred fun p : List ℤ × List ℤ =>
    3 ≤ p.1.length ∧
    (p.2.length = p.1.length ∧ p.1.getD 0 0 ≠ 0 ∧ ∀ x ∈ p.2, x ≠ 0) ∧
    ∃ n, seqOf p n = 0

theorem main : H1 → H2 → OMA.R_wp_skolem_problem_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_wp_skolem_problem_R1.H2
  apply ComputablePred.of_eq (comp_or (comp_or h1 h2) handled_comp)
  intro p
  constructor
  · rintro ((⟨hOrd,⟨hlen,hc,hv⟩,_,hex⟩ | ⟨hOrd,⟨hlen,hc,hv⟩,hex⟩) |
      ⟨hOrd,⟨hlen,hc,hv⟩,n,_,hz⟩)
    · exact ⟨by omega,hlen,hc,hv,hex⟩
    · exact ⟨by omega,hlen,hc,hv,hex⟩
    · exact ⟨by omega,hlen,hc,hv,n,hz⟩
  · rintro ⟨hOrd,hlen,hc,hv,n,zero⟩
    have norm : p.2.length = p.1.length ∧ p.1.getD 0 0 ≠ 0 ∧ ∀ x ∈ p.2, x ≠ 0 :=
      ⟨hlen,hc,hv⟩
    by_cases order : p.1.length = 2
    · by_cases split : ∃ r s : ℤ, r + s = p.1.getD 1 0 ∧ -(r * s) = p.1.getD 0 0
      · exact Or.inr ⟨order,norm,n,integral_zero_le order norm split zero,zero⟩
      · exact Or.inl (Or.inl ⟨order,norm,split,n,zero⟩)
    · exact Or.inl (Or.inr ⟨by omega,norm,n,zero⟩)

end OMA.R_wp_skolem_problem_R1_H2_R1
