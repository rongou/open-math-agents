import OMAReductions.R_oeis_a178253_R1_H1_R3

namespace OMA.R_oeis_a178253_R1_H1_R3_H1_R1

/-- The largest negative oriented primitive coordinate has magnitude at most eight. -/
def H1 : Prop :=
  let Mono := ℕ × ℕ × ℕ
  let Group := Mono × List (Mono × ℕ)
  let degree (u : Mono) := u.1 + u.2.1 + u.2.2
  let diff (u v : Mono) := ((u.1 : ℤ)-v.1, (u.2.1 : ℤ)-v.2.1, (u.2.2 : ℤ)-v.2.2)
  let collinear (p q : ℤ × ℤ × ℤ) :=
    ∃ l k : ℤ, l ≠ 0 ∧ l*q.1 = k*p.1 ∧ l*q.2.1 = k*p.2.1 ∧ l*q.2.2 = k*p.2.2
  let terms (n : ℕ) := (List.range (n+1)).flatMap fun k =>
    (List.range (n-k+1)).flatMap fun j => (List.range (n-k-j+1)).map fun i => (i,j,k)
  let groupVal (n : ℕ) (g : Group) := (g.2.map fun t => 2^t.2 *
    (n.choose t.1.2.2 * (n-t.1.2.2).choose t.1.2.1 * (n-t.1.2.2-t.1.2.1).choose t.1.1)).sum
  ∀ (u v : Mono), degree u ≤ 24 → degree v ≤ 24 → u ≠ v →
    let q := diff u v
    let g : ℤ := Int.gcd (Int.gcd q.1 q.2.1 : ℤ) q.2.2
    ∀ d : ℤ, -42 < d → d < 42 →
    let e : ℤ := if d < 0 then 1 else -1
    let a := max (max (e*q.1) (e*q.2.1)) (max (e*q.2.2) (-e*(q.1+q.2.1+q.2.2)))
    a ≤ 8*g →
    (∃ X Y Z : ℤ, (diff u v).1*X + (diff u v).2.1*Y + (diff u v).2.2*Z = d) →
    ∃ (n : ℕ) (gs : List Group),
      0 < n ∧ n ≤ 36 ∧
      (gs.flatMap fun g => g.2.map Prod.fst).Perm (terms n) ∧
      gs.Pairwise (fun g h => ¬ collinear (diff u v) (diff g.1 h.1)) ∧
      (∀ g ∈ gs, degree g.1 ≤ n ∧ groupVal n g < 2^1024 ∧
        ∀ t ∈ g.2, t.2 ≤ 1476 ∧ ∃ l k : ℤ, 0 < l ∧ l ≤ 24 ∧ -36 ≤ k ∧ k ≤ 36 ∧
          l*(diff t.1 g.1).1 = k*(diff u v).1 ∧
          l*(diff t.1 g.1).2.1 = k*(diff u v).2.1 ∧
          l*(diff t.1 g.1).2.2 = k*(diff u v).2.2 ∧ l*(t.2:ℤ) = k*d) ∧
      Odd (gs.map fun g => (Nat.digits 2 (groupVal n g)).sum).sum

/-- The largest negative oriented primitive coordinate has magnitude nine or ten. -/
def H2 : Prop :=
  let Mono := ℕ × ℕ × ℕ
  let Group := Mono × List (Mono × ℕ)
  let degree (u : Mono) := u.1 + u.2.1 + u.2.2
  let diff (u v : Mono) := ((u.1 : ℤ)-v.1, (u.2.1 : ℤ)-v.2.1, (u.2.2 : ℤ)-v.2.2)
  let collinear (p q : ℤ × ℤ × ℤ) :=
    ∃ l k : ℤ, l ≠ 0 ∧ l*q.1 = k*p.1 ∧ l*q.2.1 = k*p.2.1 ∧ l*q.2.2 = k*p.2.2
  let terms (n : ℕ) := (List.range (n+1)).flatMap fun k =>
    (List.range (n-k+1)).flatMap fun j => (List.range (n-k-j+1)).map fun i => (i,j,k)
  let groupVal (n : ℕ) (g : Group) := (g.2.map fun t => 2^t.2 *
    (n.choose t.1.2.2 * (n-t.1.2.2).choose t.1.2.1 * (n-t.1.2.2-t.1.2.1).choose t.1.1)).sum
  ∀ (u v : Mono), degree u ≤ 24 → degree v ≤ 24 → u ≠ v →
    let q := diff u v
    let g : ℤ := Int.gcd (Int.gcd q.1 q.2.1 : ℤ) q.2.2
    ∀ d : ℤ, -42 < d → d < 42 →
    let e : ℤ := if d < 0 then 1 else -1
    let a := max (max (e*q.1) (e*q.2.1)) (max (e*q.2.2) (-e*(q.1+q.2.1+q.2.2)))
    8*g < a → a ≤ 10*g →
    (∃ X Y Z : ℤ, (diff u v).1*X + (diff u v).2.1*Y + (diff u v).2.2*Z = d) →
    ∃ (n : ℕ) (gs : List Group),
      0 < n ∧ n ≤ 36 ∧
      (gs.flatMap fun g => g.2.map Prod.fst).Perm (terms n) ∧
      gs.Pairwise (fun g h => ¬ collinear (diff u v) (diff g.1 h.1)) ∧
      (∀ g ∈ gs, degree g.1 ≤ n ∧ groupVal n g < 2^1024 ∧
        ∀ t ∈ g.2, t.2 ≤ 1476 ∧ ∃ l k : ℤ, 0 < l ∧ l ≤ 24 ∧ -36 ≤ k ∧ k ≤ 36 ∧
          l*(diff t.1 g.1).1 = k*(diff u v).1 ∧
          l*(diff t.1 g.1).2.1 = k*(diff u v).2.1 ∧
          l*(diff t.1 g.1).2.2 = k*(diff u v).2.2 ∧ l*(t.2:ℤ) = k*d) ∧
      Odd (gs.map fun g => (Nat.digits 2 (groupVal n g)).sum).sum

/-- The largest negative oriented primitive coordinate has magnitude eleven to thirteen. -/
def H3 : Prop :=
  let Mono := ℕ × ℕ × ℕ
  let Group := Mono × List (Mono × ℕ)
  let degree (u : Mono) := u.1 + u.2.1 + u.2.2
  let diff (u v : Mono) := ((u.1 : ℤ)-v.1, (u.2.1 : ℤ)-v.2.1, (u.2.2 : ℤ)-v.2.2)
  let collinear (p q : ℤ × ℤ × ℤ) :=
    ∃ l k : ℤ, l ≠ 0 ∧ l*q.1 = k*p.1 ∧ l*q.2.1 = k*p.2.1 ∧ l*q.2.2 = k*p.2.2
  let terms (n : ℕ) := (List.range (n+1)).flatMap fun k =>
    (List.range (n-k+1)).flatMap fun j => (List.range (n-k-j+1)).map fun i => (i,j,k)
  let groupVal (n : ℕ) (g : Group) := (g.2.map fun t => 2^t.2 *
    (n.choose t.1.2.2 * (n-t.1.2.2).choose t.1.2.1 * (n-t.1.2.2-t.1.2.1).choose t.1.1)).sum
  ∀ (u v : Mono), degree u ≤ 24 → degree v ≤ 24 → u ≠ v →
    let q := diff u v
    let g : ℤ := Int.gcd (Int.gcd q.1 q.2.1 : ℤ) q.2.2
    ∀ d : ℤ, -42 < d → d < 42 →
    let e : ℤ := if d < 0 then 1 else -1
    let a := max (max (e*q.1) (e*q.2.1)) (max (e*q.2.2) (-e*(q.1+q.2.1+q.2.2)))
    10*g < a → a ≤ 13*g →
    (∃ X Y Z : ℤ, (diff u v).1*X + (diff u v).2.1*Y + (diff u v).2.2*Z = d) →
    ∃ (n : ℕ) (gs : List Group),
      0 < n ∧ n ≤ 36 ∧
      (gs.flatMap fun g => g.2.map Prod.fst).Perm (terms n) ∧
      gs.Pairwise (fun g h => ¬ collinear (diff u v) (diff g.1 h.1)) ∧
      (∀ g ∈ gs, degree g.1 ≤ n ∧ groupVal n g < 2^1024 ∧
        ∀ t ∈ g.2, t.2 ≤ 1476 ∧ ∃ l k : ℤ, 0 < l ∧ l ≤ 24 ∧ -36 ≤ k ∧ k ≤ 36 ∧
          l*(diff t.1 g.1).1 = k*(diff u v).1 ∧
          l*(diff t.1 g.1).2.1 = k*(diff u v).2.1 ∧
          l*(diff t.1 g.1).2.2 = k*(diff u v).2.2 ∧ l*(t.2:ℤ) = k*d) ∧
      Odd (gs.map fun g => (Nat.digits 2 (groupVal n g)).sum).sum

/-- The largest negative oriented primitive coordinate has magnitude at least fourteen. -/
def H4 : Prop :=
  let Mono := ℕ × ℕ × ℕ
  let Group := Mono × List (Mono × ℕ)
  let degree (u : Mono) := u.1 + u.2.1 + u.2.2
  let diff (u v : Mono) := ((u.1 : ℤ)-v.1, (u.2.1 : ℤ)-v.2.1, (u.2.2 : ℤ)-v.2.2)
  let collinear (p q : ℤ × ℤ × ℤ) :=
    ∃ l k : ℤ, l ≠ 0 ∧ l*q.1 = k*p.1 ∧ l*q.2.1 = k*p.2.1 ∧ l*q.2.2 = k*p.2.2
  let terms (n : ℕ) := (List.range (n+1)).flatMap fun k =>
    (List.range (n-k+1)).flatMap fun j => (List.range (n-k-j+1)).map fun i => (i,j,k)
  let groupVal (n : ℕ) (g : Group) := (g.2.map fun t => 2^t.2 *
    (n.choose t.1.2.2 * (n-t.1.2.2).choose t.1.2.1 * (n-t.1.2.2-t.1.2.1).choose t.1.1)).sum
  ∀ (u v : Mono), degree u ≤ 24 → degree v ≤ 24 → u ≠ v →
    let q := diff u v
    let g : ℤ := Int.gcd (Int.gcd q.1 q.2.1 : ℤ) q.2.2
    ∀ d : ℤ, -42 < d → d < 42 →
    let e : ℤ := if d < 0 then 1 else -1
    let a := max (max (e*q.1) (e*q.2.1)) (max (e*q.2.2) (-e*(q.1+q.2.1+q.2.2)))
    13*g < a →
    (∃ X Y Z : ℤ, (diff u v).1*X + (diff u v).2.1*Y + (diff u v).2.2*Z = d) →
    ∃ (n : ℕ) (gs : List Group),
      0 < n ∧ n ≤ 36 ∧
      (gs.flatMap fun g => g.2.map Prod.fst).Perm (terms n) ∧
      gs.Pairwise (fun g h => ¬ collinear (diff u v) (diff g.1 h.1)) ∧
      (∀ g ∈ gs, degree g.1 ≤ n ∧ groupVal n g < 2^1024 ∧
        ∀ t ∈ g.2, t.2 ≤ 1476 ∧ ∃ l k : ℤ, 0 < l ∧ l ≤ 24 ∧ -36 ≤ k ∧ k ≤ 36 ∧
          l*(diff t.1 g.1).1 = k*(diff u v).1 ∧
          l*(diff t.1 g.1).2.1 = k*(diff u v).2.1 ∧
          l*(diff t.1 g.1).2.2 = k*(diff u v).2.2 ∧ l*(t.2:ℤ) = k*d) ∧
      Odd (gs.map fun g => (Nat.digits 2 (groupVal n g)).sum).sum


theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a178253_R1_H1_R3.H1 := by
  intro h₁ h₂ h₃ h₄
  unfold H1 at h₁
  unfold H2 at h₂
  unfold H3 at h₃
  unfold H4 at h₄
  unfold OMA.R_oeis_a178253_R1_H1_R3.H1
  dsimp only at *
  intro u v hu hv huv d hlo hhi heq
  let q : ℤ × ℤ × ℤ := ((u.1 : ℤ)-v.1,(u.2.1 : ℤ)-v.2.1,(u.2.2 : ℤ)-v.2.2)
  let g : ℤ := Int.gcd (Int.gcd q.1 q.2.1 : ℤ) q.2.2
  let e : ℤ := if d < 0 then 1 else -1
  let a := max (max (e*q.1) (e*q.2.1)) (max (e*q.2.2) (-e*(q.1+q.2.1+q.2.2)))
  by_cases h8 : a ≤ 8*g
  · exact h₁ u v hu hv huv d hlo hhi h8 heq
  by_cases h10 : a ≤ 10*g
  · exact h₂ u v hu hv huv d hlo hhi (lt_of_not_ge h8) h10 heq
  by_cases h13 : a ≤ 13*g
  · exact h₃ u v hu hv huv d hlo hhi (lt_of_not_ge h10) h13 heq
  · exact h₄ u v hu hv huv d hlo hhi (lt_of_not_ge h13) heq

end OMA.R_oeis_a178253_R1_H1_R3_H1_R1
