import OMAStatements.S_oeis_a371916

-- Credit: @Aranduil
-- Consecutive additions that erase a zero define a return map.
namespace OMA.R_oeis_a371916_R1
open OMA.S_oeis_a371916

/-- Above some threshold, the raw sum does not grow from one zero-erasing
    addition to the next within the 32-step return window. -/
def H1 : Prop :=
  let R := fun n => a n + a (n+1) + a (n+2) + a (n+3)
  let E := fun n => 0 ∈ Nat.digits 10 (R n)
  ∃ B : ℕ, ∀ n j : ℕ, 0 < j → j≤32 → B < R n → E n → E (n+j) →
    (∀ i : ℕ, 0 < i → i < j → ¬ E (n+i)) → R (n+j) ≤ R n

/-- Every block of 32 additions has a sum that loses a decimal zero. -/
def H2 : Prop := ∀ n : ℕ, ∃ j : ℕ, j<32 ∧
  0 ∈ Nat.digits 10 (a (n+j)+a (n+j+1)+a (n+j+2)+a (n+j+3))

lemma compressed_le (xs : List ℕ) :
    Nat.ofDigits 10 (xs.filter (·≠0)) ≤ Nat.ofDigits 10 xs := by
  induction xs with
  | nil => simp
  | cons d t ih =>
    by_cases h : d=0
    · subst d
      have e : (0::t).filter (· ≠ 0) = t.filter (· ≠ 0) := by simp
      rw [e,Nat.ofDigits_cons]
      omega
    · have e : (d::t).filter (· ≠ 0) = d::t.filter (· ≠ 0) := by simp [h]
      rw [e,Nat.ofDigits_cons,Nat.ofDigits_cons]
      omega

private lemma event_bounds (R : ℕ → ℕ) (E : ℕ → Prop) (B : ℕ)
    (gap : ∀ n, ∃ j<32, E (n+j))
    (grow : ∀ n d, R (n+d) ≤ 2^d*R n)
    (drift : ∀ n j : ℕ, 0 < j → j≤32 → B < R n → E n → E (n+j) →
      (∀ i : ℕ, 0 < i → i < j → ¬ E (n+i)) → R (n+j) ≤ R n) :
    ∀ n, E n → R n ≤ 2^32*max B (R 0) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro he
    by_cases early : n≤32
    · have h := grow 0 n
      simp only [Nat.zero_add] at h
      exact h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) early) (le_max_right _ _))
    obtain ⟨j,hj,hE⟩ := gap (n-32)
    let p := Nat.findGreatest E (n-1)
    have hjp : n-32+j ≤ p := Nat.le_findGreatest (by omega) hE
    have ep : E p := Nat.findGreatest_spec (by omega : n-32+j ≤ n-1) hE
    have pn : p≤n-1 := Nat.findGreatest_le _
    have eq : p+(n-p)=n := by omega
    have sized : n-p≤32 := by omega
    by_cases small : R p≤B
    · have g := grow p (n-p)
      rw [eq] at g
      exact g.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) sized)
        (small.trans (le_max_left _ _)))
    · have de := drift p (n-p) (by omega) sized (by omega) ep (by rwa [eq]) (by
        intro i pos lt
        exact Nat.findGreatest_is_greatest (P:=E) (n:=n-1) (k:=p+i)
          (show p<p+i by omega) (by omega))
      rw [eq] at de
      exact de.trans (ih p (by omega) ep)

/-- An equal window at two indices propagates forever. -/
lemma return_implies_period {i j : ℕ} (lt : i < j)
    (same : ∀ k : Fin 4, a (i+k.val) = a (j+k.val)) :
    ∃ N P : ℕ, 0 < P ∧ ∀ m : ℕ, N ≤ m → a (m+P)=a m := by
  have forward (d : ℕ) : ∀ k : Fin 4, a (i+d+k.val)=a (j+d+k.val) := by
    induction d with
    | zero => simpa using same
    | succ d ih =>
      intro k
      fin_cases k
      · simpa [Nat.add_assoc] using ih 1
      · simpa [Nat.add_assoc] using ih 2
      · simpa [Nat.add_assoc] using ih 3
      · change a (i+(d+1)+3)=a (j+(d+1)+3)
        rw [show i+(d+1)+3=(i+d)+4 by omega,show j+(d+1)+3=(j+d)+4 by omega]
        change zeroless (a (i+d) + a (i+d+1) + a (i+d+2) + a (i+d+3)) =
          zeroless (a (j+d) + a (j+d+1) + a (j+d+2) + a (j+d+3))
        congr 1
        have h0 := ih 0
        have h1 := ih 1
        have h2 := ih 2
        have h3 := ih 3
        simpa using congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) h0 h1) h2) h3
  refine ⟨i,j-i,by omega,?_⟩
  intro m hm
  have h := forward (m-i) 0
  simpa only [Fin.val_zero,Nat.add_zero,show j+(m-i)=m+(j-i) by omega,
    show i+(m-i)=m by omega] using h.symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a371916.main := by
  let R := fun n => a n+a (n+1)+a (n+2)+a (n+3)
  let E := fun n => 0 ∈ Nat.digits 10 (R n)
  intro drift gap
  obtain ⟨B,hB⟩ := drift
  have grow (n d : ℕ) : R (n+d) ≤ 2^d*R n := by
    induction d with
    | zero => simp
    | succ d ih =>
      have small : a (n+d+4) ≤ R (n+d) := by
        change Nat.ofDigits 10 ((Nat.digits 10 (R (n+d))).filter (·≠0)) ≤ R (n+d)
        simpa only [Nat.ofDigits_digits] using compressed_le (Nat.digits 10 (R (n+d)))
      have step : R (n+(d+1)) ≤ 2*R (n+d) := by
        dsimp only [R] at small ⊢
        simp only [Nat.add_assoc, Nat.reduceAdd] at small ⊢
        omega
      exact step.trans (by simpa only [pow_succ',Nat.mul_assoc] using Nat.mul_le_mul_left 2 ih)
  have bounded := event_bounds R E B gap grow hB
  let S : Set ℕ := {n | E n}
  have inf : S.Infinite := Set.infinite_iff_exists_gt.mpr (fun N => by
    obtain ⟨j,_,he⟩ := gap (N+1)
    exact ⟨N+1+j,he,by omega⟩)
  let _ : Infinite S := inf.to_subtype
  let M := 2^32*max B (R 0)+1
  let state (n : S) (k : Fin 4) : Fin M := ⟨a (n+k.val),by
    have bound := bounded n n.property
    change a n+a (n+1)+a (n+2)+a (n+3) ≤ 2^32*max B (R 0) at bound
    dsimp only [M]
    fin_cases k <;> simp only [Nat.add_zero] <;> omega⟩
  obtain ⟨i,j,ne,equal⟩ := Finite.exists_ne_map_eq_of_infinite state
  have same (k : Fin 4) : a (i.val+k.val) = a (j.val+k.val) :=
    congrArg Fin.val (congrFun equal k)
  have nneq : i.val ≠ j.val := fun h => ne (Subtype.ext h)
  rcases Nat.lt_or_gt_of_ne nneq with lt|lt
  · exact return_implies_period lt same
  · exact return_implies_period lt (fun k => (same k).symm)

end OMA.R_oeis_a371916_R1
