import OMAStatements.S_mo_127913

open OMA.S_mo_127913
open Equiv Finset

private theorem exponent_spec {n : ℕ} (D : Perm (Fin n)) (x : Fin n) :
    (D ^ (exponent D x).val) (representative D x) = x := by
  have h : exponent D x ∈ exponents D x := by
    unfold exponent
    exact min'_mem _ _
  exact (mem_filter.mp h).2

private theorem extend_rep {n : ℕ} (D : Perm (Fin n))
    (g : Representatives D → Fin n) (r : Representatives D) :
    extend D g r.val = g r := by
  have hr : representative D r.val = r.val := r.property
  let j : Fin n := ⟨0, Nat.zero_lt_of_lt r.val.isLt⟩
  have hj : j ∈ exponents D r.val :=
    mem_filter.mpr ⟨mem_univ _, by simp [j, hr]⟩
  have hle : exponent D r.val ≤ j := by
    unfold exponent
    exact min'_le _ _ hj
  have hzero : (exponent D r.val).val = 0 :=
    Nat.eq_zero_of_le_zero (show (exponent D r.val).val ≤ 0 from hle)
  have hrep : chosenRep D r.val = r := Subtype.ext hr
  change (D ^ (exponent D r.val).val) (g (chosenRep D r.val)) = g r
  rw [hrep, hzero, pow_zero]
  rfl

private theorem commute_pow_apply {n : ℕ} (D : Perm (Fin n)) (f : Fin n → Fin n)
    (h : Function.Commute f D) (k : ℕ) (x : Fin n) :
    f ((D ^ k) x) = (D ^ k) (f x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change f (D ((D ^ k) x)) = D ((D ^ k) (f x))
    rw [h, ih]

private theorem extend_restrict {n : ℕ} (D : Perm (Fin n)) (f : Fin n → Fin n)
    (h : Function.Commute f D) :
    extend D (fun r => f r.val) = f := by
  funext x
  have hx := exponent_spec D x
  have hc := commute_pow_apply D f h (exponent D x).val (representative D x)
  change (D ^ (exponent D x).val) (f (representative D x)) = f x
  rw [← hc, hx]

private theorem square_commute {n : ℕ} {D C : Perm (Fin n)}
    (h : C * C = D) : Function.Commute C D := by
  have hc : C * D = D * C := by rw [← h, mul_assoc]
  intro x
  exact congrArg (fun p : Perm (Fin n) => p x) hc

private theorem square_extend {n : ℕ} (D : Perm (Fin n)) (g : Representatives D → Fin n)
    (h : Function.Commute (extend D g) D)
    (hs : ∀ r : Representatives D, extend D g (extend D g r.val) = D r.val) :
    ∀ x, extend D g (extend D g x) = D x := by
  intro x
  let r := chosenRep D x
  let k := (exponent D x).val
  have hx : (D ^ k) r.val = x := exponent_spec D x
  have hcomm : Function.Commute (fun y => D y) D := fun _ => rfl
  calc
    extend D g (extend D g x) =
        extend D g (extend D g ((D ^ k) r.val)) := by rw [hx]
    _ = (D ^ k) (extend D g (extend D g r.val)) := by
      rw [commute_pow_apply D _ h, commute_pow_apply D _ h]
    _ = (D ^ k) (D r.val) := by rw [hs r]
    _ = D x := by rw [← commute_pow_apply D _ hcomm, hx]

theorem OMA.solution : type_of% @OMA.S_mo_127913.main := by
  classical
  intro n A B
  let D := A * B
  let F : Perm (Fin n) → (Representatives D → Fin n) := fun X r => (A * X) r.val
  have hF : ∀ X, Solutions A B X →
      extend D (F X) = (A * X : Perm (Fin n)) := by
    intro X hX
    have hD : (A * X) * (A * X) = D := by
      calc
        _ = A * (X * A * X) := by simp [mul_assoc]
        _ = D := by rw [hX.1]
    exact extend_restrict D (↑(A * X : Perm (Fin n))) (square_commute hD)
  refine card_bij (fun X _ => F X) ?_ ?_ ?_
  · intro X hX
    have hsol : Solutions A B X := (mem_filter.mp hX).2
    have hD : (A * X) * (A * X) = D := by
      calc
        _ = A * (X * A * X) := by simp [mul_assoc]
        _ = D := by rw [hsol.1]
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change Function.Commute (extend D (F X)) D ∧
      (∀ r : Representatives D, extend D (F X) (extend D (F X) r.val) = D r.val) ∧
      EvenToOdd (fun x => A.symm (extend D (F X) x)) ∧
      FullCycle (fun x => A.symm (extend D (F X) x))
    rw [hF X hsol]
    have hAX : (fun x => A.symm ((A * X) x)) = (X : Fin n → Fin n) := by
      funext x
      change A.symm (A (X x)) = X x
      simp
    rw [hAX]
    exact ⟨square_commute hD,
      fun r => congrArg (fun p : Perm (Fin n) => p r.val) hD, hsol.2⟩
  · intro X hX Y hY he
    have hx := hF X (mem_filter.mp hX).2
    have hy := hF Y (mem_filter.mp hY).2
    rw [he, hy] at hx
    apply Equiv.ext
    intro x
    apply A.injective
    exact congrFun hx.symm x
  · intro g hg
    have ha : Accepted A B g := (mem_filter.mp hg).2
    let C := extend D g
    have hs : ∀ x, C (C x) = D x := square_extend D g ha.1 ha.2.1
    have hb : Function.Bijective C := by
      constructor
      · intro x y h
        apply D.injective
        rw [← hs x, ← hs y, h]
      · intro y
        exact ⟨C (D.symm y), (hs (D.symm y)).trans (D.apply_symm_apply y)⟩
    let P : Perm (Fin n) := Equiv.ofBijective C hb
    let X : Perm (Fin n) := A⁻¹ * P
    have hP : P * P = D := Equiv.ext hs
    have hAX : A * X = P := by simp [X]
    have hX : X * A * X = B := by
      calc
        _ = A⁻¹ * (P * P) := by simp [X, mul_assoc]
        _ = B := by simp [hP, D]
    refine ⟨X, mem_filter.mpr ⟨mem_univ _, ⟨hX, ha.2.2⟩⟩, ?_⟩
    funext r
    change (A * X) r.val = g r
    rw [hAX]
    exact extend_rep D g r
