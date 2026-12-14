import OMAReductions.R_oeis_a401670_R1

/-! A two-sheet projection for the finite-size correction of the toroidal king graph.
A projected matching gives doubled edges and cycles. On a directed cycle the sheet
of the outgoing edge changes by one plus the seam crossing at each step. Thus the
length and seam count must have the same parity. The two choices of starting sheet
give distinct lifts on a simple cycle and give the same matching on a doubled edge.
The two successive doublings are horizontal and vertical.
For the double-cover projection see Lemma 14 of Csikvári and Imolay,
https://www.combinatorics.org/ojs/index.php/eljc/article/view/v27i3p25 .
The finite-size conjecture is https://oeis.org/A401670 . -/

namespace KingSeams
open Finset Filter
open scoped Topology

/-- The actual wrapped coordinate in the assigned king graph is the signed
two-sheet cover for periods at least four, including at the cyclic seam. -/
theorem coordinate_cover (n : ℕ) (hn : 2≤n) (x y : Fin (2*n)) (i j : Bool) :
    let lift (u : Fin (2*n)) (sheet : Bool) : Fin (2*(2*n)) :=
      ⟨u.val+(if sheet then 2*n else 0),by split <;> omega⟩
    OMA.S_oeis_a401670.Near true (2*n) (lift x i) (lift y j) ↔
      OMA.S_oeis_a401670.Near true n x y ∧
        ((i≠j) ↔ Nat.dist x.val y.val+1=2*n) := by
  cases i <;> cases j <;> simp [OMA.S_oeis_a401670.Near,Nat.dist] <;> omega

/-- Finite closed cycle: prescribing one sheet gives a unique compatible assignment
if the sum of the increments vanishes, and gives none otherwise. -/
theorem cycle_sheets (m : ℕ) (seam : ℕ → ZMod 2) (start : ZMod 2) :
    (∃! b : Fin (m+1) → ZMod 2, b 0=start ∧ b (Fin.last m)=start ∧
      ∀ i : Fin m,b i.succ=b i.castSucc+(1+seam i.val)) ↔
      (m : ZMod 2) + ∑ i∈range m,seam i = 0 := by
  let v (k : ℕ) := start + ∑ i∈range k,(1+seam i)
  have succ (k) : v (k+1)=v k+(1+seam k) := by simp [v,sum_range_succ,add_assoc]
  have zero : v 0=start := by simp [v]
  have formula {b : Fin (m+1) → ZMod 2} (h0 : b 0=start)
      (hs : ∀ i : Fin m,b i.succ=b i.castSucc+(1+seam i.val)) :
      ∀ j : Fin (m+1), b j=v j.val := by
    intro j
    induction j using Fin.induction with
    | zero => exact h0.trans zero.symm
    | succ i ih => rw [hs,ih];exact (succ i.val).symm
  have terminal : v m = start + ((m:ZMod 2) + ∑ i∈range m,seam i) := by
    simp [v,sum_add_distrib]
  constructor
  · rintro ⟨b,⟨h0,hend,hs⟩,_⟩
    have e := (formula h0 hs (Fin.last m)).symm.trans hend
    change v m=start at e
    simpa [terminal] using e
  · intro parity
    refine ⟨fun j => v j.val, ⟨zero,?_,fun i => succ i.val⟩,?_⟩
    · simp [terminal,parity]
    · rintro b ⟨h0,_,hs⟩
      exact funext (formula h0 hs)

/-- For each directed cycle cover with consistent sheets, explicitly pair the two
lifts of every vertex. The matched base edge always has the prescribed seam. -/
theorem matching_of_sheets {V : Type*} (p : Equiv.Perm V) (b : V→ZMod 2)
    (s : V→V→ZMod 2) (sym : ∀ u v,s u v=s v u)
    (valid : ∀ v,b (p v)=b v+(1+s v (p v))) (nofix : ∀ v,p v≠v) :
    ∃ M : V × ZMod 2 → V × ZMod 2, Function.Involutive M ∧ (∀ z,M z≠z) ∧
      (∀ z,(M z).2=z.2+s z.1 (M z).1) ∧
      (∀ v,M (v,b v)=(p v,b (p v)+1)) ∧ ∀ v,M (v,b v+1)=(p.symm v,b (p.symm v)) := by
  classical
  have one : (1:ZMod 2)≠0 := by decide
  have twice : (1:ZMod 2)+1=0 := by decide
  have alt (x y : ZMod 2) : x=y ∨ x=y+1 := by revert x y;decide
  let M (z : V × ZMod 2) := if z.2=b z.1 then (p z.1,b (p z.1)+1) else
    (p.symm z.1,b (p.symm z.1))
  have forward (v) : M (v,b v)=(p v,b (p v)+1) := by simp [M]
  have back (v) : M (v,b v+1)=(p.symm v,b (p.symm v)) := by simp [M,one]
  refine ⟨M,?_,?_,?_,forward,back⟩
  · rintro ⟨v,i⟩
    rcases alt i (b v) with e|e <;> subst i
    · rw [forward,back,p.symm_apply_apply]
    · rw [back,forward,p.apply_symm_apply]
  · rintro ⟨v,i⟩ eq
    have h := congrArg Prod.fst eq
    rcases alt i (b v) with e|e <;> subst i
    · rw [forward] at h;exact nofix v h
    · rw [back] at h;exact nofix v (p.symm_apply_eq.mp h).symm
  · rintro ⟨v,i⟩
    rcases alt i (b v) with e|e <;> subst i
    · rw [forward];dsimp
      rw [valid v];linear_combination twice
    · rw [back];dsimp
      have e := valid (p.symm v)
      rw [p.apply_symm_apply,sym (p.symm v) v] at e
      have canc (t : ZMod 2) : t+t=0 := by revert t;decide
      linear_combination -e - twice - canc (s v (p.symm v))

/-- The two sheet choices on one directed cycle produce different mates exactly
when the forward and backward base neighbor differ. -/
theorem complemented_mates {V : Type*} (p : Equiv.Perm V) (b : V→ZMod 2) (v : V)
    (M N : V × ZMod 2 → V × ZMod 2)
    (f : M (v,b v)=(p v,b (p v)+1))
    (g : N (v,(b v+1)+1)=(p.symm v,b (p.symm v)+1)) :
    M (v,b v)≠N (v,b v) ↔ p v≠p.symm v := by
  have e : (1:ZMod 2)+1=0 := by decide
  rw [add_assoc,e,add_zero] at g
  rw [f,g]
  constructor
  · intro h eq;exact h (eq ▸ rfl)
  · intro h eq;exact h (congrArg Prod.fst eq)
/-- The sheet flip and the mate involution alternate on an even doubled
component. The oriented two-step orbit is disjoint from its reverse. The
two-step reflection induction follows the argument of @UlteriorAI in
reductions/mo-223642.R1.lean, here with two possibly different conjugacy classes. -/
theorem separate_reverse {V : Type*} [Finite V] (a m : Equiv.Perm V)
    (aa : a*a=1) (mm : m*m=1) (af : ∀ x,a x≠x) (mf : ∀ x,m x≠x) (x : V) :
    ¬ (a*m).SameCycle x (a x) := by
  let r := a*m
  have ainv : a⁻¹=a := inv_eq_of_mul_eq_one_left aa
  have minv : m⁻¹=m := inv_eq_of_mul_eq_one_left mm
  have rev : a*r⁻¹=r*a := by simp [r,mul_inv_rev,ainv,minv,mul_assoc]
  have no (k : ℕ) : ∀ v,(r^k*a) v≠v := by
    induction k using Nat.twoStepInduction with
    | zero => simpa using af
    | one =>
      intro v eq
      have e : a (m (a v))=v := by simpa [r] using eq
      have h := congrArg a e
      have h2 (z : V) : a (a z)=z := Equiv.congr_fun aa z
      exact mf (a v) (by rwa [h2] at h)
    | more k ih _ =>
      intro v eq
      have id : r^(k+2)*a = r*(r^k*a)*r⁻¹ := by
        calc
          _ = r*(r^k*(r*a)) := by rw [pow_succ,pow_succ' r k];group
          _ = _ := by rw [←rev];group
      rw [id] at eq
      exact ih (r.symm v) (r.eq_symm_apply.mpr eq)
  intro h
  obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
  exact no k (a x) (by change (r^k) (a (a x))=a x;rw [show a (a x)=x from Equiv.congr_fun aa x];exact hk)

/-- Only covers in exactly one of the two parity sectors contribute to their
cardinality difference. Ordinary-only covers contain an even cycle crossing the
seam oddly; twist-only covers contain an odd cycle crossing the seam oddly. -/
theorem sector_difference {V : Type*} [Fintype V] (U : Finset V) (E T : V → Prop)
    [DecidablePred E] [DecidablePred T] :
    ((U.filter T).card : ℤ) - (U.filter E).card =
      (U.filter (fun v => T v ∧ ¬ E v)).card - (U.filter (fun v => E v ∧ ¬ T v)).card := by
  classical
  have h (A B : V → Prop) [DecidablePred A] [DecidablePred B] :
      (U.filter A).card = (U.filter (fun v => A v ∧ B v)).card +
        (U.filter (fun v => A v ∧ ¬ B v)).card := by
    simpa only [Finset.filter_filter] using (Finset.card_filter_add_card_filter_not (s:=U.filter A) B).symm
  have e := h E T
  have t := h T E
  have inter : U.filter (fun v => T v ∧ E v)=U.filter (fun v => E v ∧ T v) := by
    ext v;simp [and_comm]
  rw [inter] at t
  omega
end KingSeams

namespace OMA.R_oeis_a401670_R1_H3_R1
open OMA.S_oeis_a401670 Filter
open scoped Topology

/-- Finite double-cover count, first at width 2n and then at width 4n.
Twisted counts use the parity of the number of seam crossings on each
cycle; untwisted counts require every cycle to be even. -/
def H1 : Prop :=
  let count (n : ℕ) (vertical twisted : Bool) :=
    let w := if vertical then 2*n else n
    Nat.card {p : Equiv.Perm (Fin (2*w) × Fin (2*n)) //
      (∀ z, p z ≠ z ∧ Near true w z.1 (p z).1 ∧ Near true n z.2 (p z).2) ∧
      ∀ z, Even (Nat.card {x // p.SameCycle z x} + (if twisted then
        Nat.card {x // p.SameCycle z x ∧ (if vertical then
          Nat.dist x.2.val (p x).2.val+1=2*n else Nat.dist x.1.val (p x).1.val+1=2*w)}
        else 0))}
  ∀ n, 2≤n → count n false false=(tilingCount true n)^2 ∧
    0<count n false true ∧ count n true false=(count n false true)^2 ∧ count n true true=tilingCount true (2*n)

/-- Combined winding-sector bias on two independent horizontal covers and
one vertical cover. The signed difference on a single cover is supported on
the two exceptional sectors by KingSeams.sector_difference. -/
def H2 : Prop :=
  let count (n : ℕ) (vertical twisted : Bool) :=
    let w := if vertical then 2*n else n
    Nat.card {p : Equiv.Perm (Fin (2*w) × Fin (2*n)) //
      (∀ z, p z ≠ z ∧ Near true w z.1 (p z).1 ∧ Near true n z.2 (p z).2) ∧
      ∀ z, Even (Nat.card {x // p.SameCycle z x} + (if twisted then
        Nat.card {x // p.SameCycle z x ∧ (if vertical then
          Nat.dist x.2.val (p x).2.val+1=2*n else Nat.dist x.1.val (p x).1.val+1=2*w)}
        else 0))}
  let factor (n : ℕ) (axis : Bool) := 1 +
    ((count n axis true : ℝ) - count n axis false) / count n axis false
  Tendsto (fun n => 8 * (factor n false)^2 * factor n true) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_oeis_a401670_R1.H3 := by
  intro finite bias
  let count (n : ℕ) (vertical twisted : Bool) :=
    let w := if vertical then 2*n else n
    Nat.card {p : Equiv.Perm (Fin (2*w) × Fin (2*n)) //
      (∀ z, p z ≠ z ∧ Near true w z.1 (p z).1 ∧ Near true n z.2 (p z).2) ∧
      ∀ z, Even (Nat.card {x // p.SameCycle z x} + (if twisted then
        Nat.card {x // p.SameCycle z x ∧ (if vertical then
          Nat.dist x.2.val (p x).2.val+1=2*n else Nat.dist x.1.val (p x).1.val+1=2*w)}
        else 0))}
  change ∀ n, 2≤n → count n false false=(tilingCount true n)^2 ∧
    0<count n false true ∧ count n true false=(count n false true)^2 ∧ count n true true=tilingCount true (2*n) at finite
  let factor (n : ℕ) (axis : Bool) := 1 +
    ((count n axis true : ℝ) - count n axis false) / count n axis false
  change Tendsto (fun n => 8*(factor n false)^2*factor n true) atTop (𝓝 1) at bias
  have pos (n) : (0:ℝ)<tilingCount true n := by exact_mod_cast OMA.R_oeis_a401670_R1.torus_pos n
  have hcount (n : ℕ) (hn : 2≤n) :
      8*(factor n false)^2*factor n true =
        8*(tilingCount true (2*n):ℝ)/(tilingCount true n:ℝ)^4 := by
    obtain ⟨a,hpos,b,c⟩ := finite n hn
    dsimp only [factor]
    rw [a,b,c]
    push_cast
    have nz : (count n false true:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpos
    field_simp [nz,(pos n).ne']
    ring
  have raw : Tendsto (fun n => 8*(tilingCount true (2*n):ℝ)/(tilingCount true n:ℝ)^4)
      atTop (𝓝 1) := bias.congr' (by filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn using hcount n hn)
  have lim := ((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp raw).sub_const (3*Real.log 2)
  rw [Real.log_one,zero_sub,←neg_mul] at lim
  apply lim.congr'
  filter_upwards with n
  simp only [Function.comp_apply,Real.log_div (mul_ne_zero (by norm_num : (8:ℝ)≠0) (pos (2*n)).ne') (pow_ne_zero 4 (pos n).ne'),
    Real.log_mul (by norm_num : (8:ℝ)≠0) (pos (2*n)).ne',Real.log_pow]
  rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
  push_cast
  ring

end OMA.R_oeis_a401670_R1_H3_R1
