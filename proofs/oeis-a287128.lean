import OMAStatements.S_oeis_a287128
import Mathlib

open OMA.S_oeis_a287128

private inductive a where
  | zeroZero
  | zeroOne
  | one
  deriving DecidableEq

private def o : a → List Bool
  | .zeroZero => [false,false]
  | .zeroOne => [false,true]
  | .one => [true]

private def T : a → List Bool
  | .zeroZero => [false,false,true]
  | .zeroOne => [false,true,true,false]
  | .one => [true,true,false]

private def l : a → Bool
  | .zeroZero => false
  | _ => true

private def d (b : Bool) : List Bool := if b then [false] else []

private def e (bs : List a) : List Bool := bs.flatMap o

private theorem K (bs : List a) (q : Bool) :
    rewrite (e bs ++ d q) = bs.flatMap T ++ d q := by
  induction bs with
  | nil => cases q <;> rfl
  | cons b bs ih =>
    cases b <;>
      simp only [e,List.flatMap_cons,o,T,List.cons_append,List.nil_append,rewrite] at ih ⊢ <;>
      rw [ih]

/-- A d zero is read just before the next emitted block. -/
private def s : Bool → a → List a
  | false, .zeroZero => [.zeroZero,.one]
  | true, .zeroZero => [.zeroZero,.zeroOne]
  | false, .zeroOne => [.zeroOne,.one]
  | true, .zeroOne => [.zeroZero,.one,.one]
  | false, .one => [.one,.one]
  | true, .one => [.zeroOne,.one]

private def c (p : Bool) : List a → Bool
  | [] => p
  | b::bs => c (l b) bs

private def m (p : Bool) : List a → List a
  | [] => []
  | b::bs => s p b ++ m (l b) bs

private theorem a0 (p : Bool) (b : a) :
    d p ++ T b = e (s p b) ++ d (l b) := by
  cases p <;> cases b <;> rfl

private theorem a8 (p : Bool) (bs : List a) :
    d p ++ bs.flatMap T = e (m p bs) ++ d (c p bs) := by
  induction bs generalizing p with
  | nil => simp [m,e,c]
  | cons b bs ih =>
    rw [List.flatMap_cons, ← List.append_assoc, a0, List.append_assoc, ih]
    simp [m,e,List.flatMap_append,List.append_assoc,c]

private theorem I (p : Bool) (xs ys : List a) :
    c p (xs++ys) = c (c p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,c,ih]

private theorem O (q p : Bool) (b : a) :
    c q (s p b) = true := by cases p <;> cases b <;> rfl

private theorem L (p : Bool) (bs : List a) :
    c true (m p bs) = true := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => rw [m,I,O,ih]

private def r (q : Bool) : List a := if q then [.zeroZero] else []

private def k : ℕ → List a
  | 0 => []
  | n+1 => .one :: (m false (k n) ++ r (decide (n%3 = 2)))

private theorem u (n : ℕ) : ((n+1)%3 = 0) ↔ n%3 = 2 := by omega

private theorem a2 (n : ℕ) : c false (k n) = decide (n%3 ≠ 0) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [k,c,I]
    change c (c true (m false (k n))) (r (decide (n%3=2))) = _
    rw [L]
    by_cases h : n%3=2
    · have ht : (n+1)%3=0 := (u n).mpr h
      simp [h,ht,r,c,l]
    · have ht : (n+1)%3≠0 := fun h' => h ((u n).mp h')
      simp [h,ht,r,c]

private theorem R (n : ℕ) :
    d (decide (n%3 ≠ 0)) ++ d (decide (n%3 = 2)) =
      e (r (decide (n%3 = 2))) ++ d (decide ((n+1)%3 = 2)) := by
  have hh : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
  rcases hh with h | h | h
  · have ht : (n+1)%3≠2 := by omega
    simp [d,r,e,h,ht]
  · have ht : (n+1)%3=2 := by omega
    simp [d,r,e,h,ht]
  · have ht : (n+1)%3≠2 := by omega
    simp [d,r,e,o,h,ht]

private theorem a3 (n : ℕ) :
    word n = e (.zeroZero::k n) ++ d (decide (n%3 = 2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word,ih,K]
    change [false,false,true] ++ (d false ++ (k n).flatMap T) ++
        d (decide (n%3=2)) = _
    rw [a8,a2]
    simp only [List.append_assoc]
    rw [R,k]
    simp [e,o,List.flatMap_append,List.append_assoc]

private def g (p : Bool) : List a → List (Bool × a)
  | [] => []
  | b::bs => (p,b) :: g (l b) bs

private theorem M (p : Bool) (xs ys : List a) :
    g p (xs++ys) = g p xs ++ g (c p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,g,c,ih]

private def f (t : Bool × a) : List (Bool × a) :=
  g true (s t.1 t.2)

private theorem a4 (p : Bool) (bs : List a) :
    g true (m p bs) = (g p bs).flatMap f := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => rw [m,M,O,ih,g,List.flatMap_cons,f]

private theorem a5 (n : ℕ) :
    g false (k (n+1)) = (false,a.one) ::
      ((g false (k n)).flatMap f ++
        if n%3=2 then [(true,a.zeroZero)] else []) := by
  rw [k,g]
  change (false,a.one) :: g true (m false (k n) ++ r (decide (n%3=2))) = _
  rw [M,L,a4]
  by_cases h : n%3=2 <;> simp [h,r,g]

private def i (target : Bool × a) : List (Bool × a) → ℤ
  | [] => 0
  | t::ts => (if t=target then 1 else 0) + i target ts

private theorem S (t : Bool × a) (xs ys : List (Bool × a)) :
    i t (xs++ys) = i t xs+i t ys := by
  induction xs with
  | nil => simp [i]
  | cons x xs ih => simp [i,ih,add_assoc]

private def V (ts : List (Bool × a)) : ℤ := i (false,.zeroZero) ts
private def U (n : ℕ) : ℤ := V (g false (k n))
private def Y (ts : List (Bool × a)) : ℤ := i (true,.zeroZero) ts
private def A (n : ℕ) : ℤ := Y (g false (k n))
private def Z (ts : List (Bool × a)) : ℤ := i (false,.zeroOne) ts
private def B (n : ℕ) : ℤ := Z (g false (k n))
private def W (ts : List (Bool × a)) : ℤ := i (true,.zeroOne) ts
private def C (n : ℕ) : ℤ := W (g false (k n))
private def tD (ts : List (Bool × a)) : ℤ := i (false,.one) ts
private def D (n : ℕ) : ℤ := tD (g false (k n))
private def tE (ts : List (Bool × a)) : ℤ := i (true,.one) ts
private def E (n : ℕ) : ℤ := tE (g false (k n))

private def Q (n : ℕ) : ℤ := if n%3=2 then 1 else 0
private def P (n : ℕ) : ℤ := if n%3=0 then 0 else 1

private theorem w (ts : List (Bool × a)) :
    V (ts.flatMap f) = 0 ∧
    Y (ts.flatMap f) = V ts+Y ts+W ts ∧
    Z (ts.flatMap f) = Y ts ∧
    W (ts.flatMap f) = Z ts+tE ts ∧
    tD (ts.flatMap f) = V ts+W ts ∧
    tE (ts.flatMap f) = Z ts+W ts+2*tD ts+tE ts := by
  induction ts with
  | nil => decide +kernel
  | cons t ts ih =>
    rcases t with ⟨p,b⟩
    simp only [V,Y,Z,W,tD,tE] at ih
    cases p <;> cases b <;>
      simp [V,Y,Z,W,tD,tE,f,s,g,l,i] <;> omega

private theorem N (n : ℕ) :
    U (n+1)=0 ∧ A (n+1)=U n+A n+C n+Q n ∧
    B (n+1)=A n ∧ C (n+1)=B n+E n ∧
    D (n+1)=1+U n+C n ∧ E (n+1)=B n+C n+2*D n+E n := by
  have h := w (g false (k n))
  unfold U A B C D E Q
  rw [a5]
  simp only [V,Y,Z,W,tD,tE] at h ⊢
  by_cases q : n%3=2 <;> simp [q,i,S] <;> omega

private theorem a7 (n : ℕ) : U n=0 := by
  cases n with
  | zero => rfl
  | succ n => exact (N n).1

private theorem v (n : ℕ) :
    A (n+1)=A n+C n+Q n ∧ B (n+1)=A n ∧ C (n+1)=B n+E n ∧
    D (n+1)=1+C n ∧ E (n+1)=B n+C n+2*D n+E n := by
  have h := (N n).2
  simpa [a7] using h

private theorem a6 (n : ℕ) : A n-B n-D n = -P n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := v n
    unfold Q P at *
    by_cases q : n%3=2
    · have hp := (u n).mpr q
      simp [q,hp] at *
      omega
    · have hp : (n+1)%3≠0 := fun he => q ((u n).mp he)
      simp [q,hp] at *
      omega

private theorem a1 (p : Bool) (bs : List a) :
    ((e bs).length : ℤ) =
      2*(V (g p bs)+Y (g p bs)+Z (g p bs)+W (g p bs))+
        tD (g p bs)+tE (g p bs) := by
  induction bs generalizing p with
  | nil => cases p <;> decide +kernel
  | cons b bs ih =>
    have a9 : (e (b::bs)).length = (o b).length + (e bs).length := by
      change (o b ++ e bs).length = _
      rw [List.length_append]
    rw [a9,Nat.cast_add,ih (l b)]
    cases p <;> cases b <;>
      simp [o,V,Y,Z,W,tD,tE,g,l,i] <;> omega

private theorem X (n : ℕ) :
    ((word n).length : ℤ) = 2+2*(A n+B n+C n)+D n+E n+Q n := by
  rw [a3,List.length_append,Nat.cast_add,a1 false]
  have hU := a7 n
  unfold U V at hU
  unfold A B C D E Q
  by_cases q : n%3=2 <;>
    simp [d,q,V,Y,Z,W,tD,tE,g,l,i] <;> omega

private theorem y (n : ℕ) :
    ((word (n+5)).length : ℤ) =
      3*((word (n+4)).length : ℤ) - 2*((word (n+3)).length : ℤ) +
      2*((word (n+2)).length : ℤ) - 4*((word (n+1)).length : ℤ) + 2*((word n).length : ℤ) := by
  have J := v n
  have z := v (n+1)
  have F := v (n+2)
  have G := v (n+3)
  have H := v (n+4)
  simp only [Nat.add_assoc, show (1:ℕ)+1=2 by decide, show (2:ℕ)+1=3 by decide,
    show (3:ℕ)+1=4 by decide, show (4:ℕ)+1=5 by decide] at z F G H
  have hi := a6 n
  simp only [X]
  have b0 : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases b0 with h | h | h
  · have q1 : (n+1)%3 = 1 := by omega
    have q2 : (n+2)%3 = 2 := by omega
    have q3 : (n+3)%3 = 0 := by omega
    have q4 : (n+4)%3 = 1 := by omega
    have q5 : (n+5)%3 = 2 := by omega
    simp [Q,P,h,q1,q2,q3,q4,q5] at *
    linarith only [hi,J.1,J.2.1,J.2.2.1,J.2.2.2.1,J.2.2.2.2,z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,F.1,F.2.1,F.2.2.1,F.2.2.2.1,F.2.2.2.2,G.1,G.2.1,G.2.2.1,G.2.2.2.1,G.2.2.2.2,H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2]
  · have q1 : (n+1)%3 = 2 := by omega
    have q2 : (n+2)%3 = 0 := by omega
    have q3 : (n+3)%3 = 1 := by omega
    have q4 : (n+4)%3 = 2 := by omega
    have q5 : (n+5)%3 = 0 := by omega
    simp [Q,P,h,q1,q2,q3,q4,q5] at *
    linarith only [hi,J.1,J.2.1,J.2.2.1,J.2.2.2.1,J.2.2.2.2,z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,F.1,F.2.1,F.2.2.1,F.2.2.2.1,F.2.2.2.2,G.1,G.2.1,G.2.2.1,G.2.2.2.1,G.2.2.2.2,H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2]
  · have q1 : (n+1)%3 = 0 := by omega
    have q2 : (n+2)%3 = 1 := by omega
    have q3 : (n+3)%3 = 2 := by omega
    have q4 : (n+4)%3 = 0 := by omega
    have q5 : (n+5)%3 = 1 := by omega
    simp [Q,P,h,q1,q2,q3,q4,q5] at *
    linarith only [hi,J.1,J.2.1,J.2.2.1,J.2.2.2.1,J.2.2.2.2,z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,F.1,F.2.1,F.2.2.1,F.2.2.2.1,F.2.2.2.2,G.1,G.2.1,G.2.2.1,G.2.2.2.1,G.2.2.2.2,H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2]

theorem OMA.solution : type_of% @OMA.S_oeis_a287128.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<5
    · interval_cases n <;> decide +kernel
    · obtain ⟨j,rfl⟩ : ∃ j, n=j+5 := ⟨n-5,by omega⟩
      rw [y,ih (j+4) (by omega),ih (j+3) (by omega),ih (j+2) (by omega),
        ih (j+1) (by omega),ih j (by omega),reference]