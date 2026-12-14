import OMAStatements.S_mo_358245

namespace OMA.P_mo_358245

open OMA.S_mo_358245

/-! ### Part 1: Cuspidal cubic strict inequality witness -/

private theorem cuspidal_cubic_witness :
    (∀ t : Int, (t * t * t) * (t * t * t) = (t * t) * (t * t) * (t * t)) ∧
    (∀ a b c e h t : Int,
      quadCurve a b c e h (t * t) (t * t * t) =
        cuspCoeffs a b c e h 0 +
        cuspCoeffs a b c e h 1 * t +
        cuspCoeffs a b c e h 2 * (t * t) +
        cuspCoeffs a b c e h 3 * (t * t * t) +
        cuspCoeffs a b c e h 4 * (t * t * t * t) +
        cuspCoeffs a b c e h 5 * (t * t * t * t * t) +
        cuspCoeffs a b c e h 6 * (t * t * t * t * t * t)) ∧
    (∀ a b c e h : Int,
      cuspCoeffs a b c e h 0 = 0 ∧ cuspCoeffs a b c e h 1 = 0) ∧
    (cuspCoeffs 0 1 0 0 0 0 = 0 ∧ cuspCoeffs 0 1 0 0 0 1 = 0 ∧
     cuspCoeffs 0 1 0 0 0 2 = 0 ∧ cuspCoeffs 0 1 0 0 0 3 = 1) := by
  refine ⟨fun t => ?_, fun a b c e h t => ?_, fun a b c e h => ⟨rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩⟩
  · simp only [← Int.mul_assoc]
  · unfold quadCurve cuspCoeffs
    dsimp only
    simp only [Int.zero_mul, Int.zero_add, ← Int.mul_assoc]

/-! ### Part 2: Nodal cubic strict inequality witness -/

private theorem sq_factor_eq (a b : Int) :
    (a * b) * (a * b) = (a * a) * (b * b) := by
  rw [Int.mul_assoc a b (a * b), ← Int.mul_assoc b a b, Int.mul_comm b a,
    Int.mul_assoc a b b, ← Int.mul_assoc a a (b * b)]

private theorem nodal_cubic_witness :
    (∀ u : Int,
      let p := nodeBranch1 u
      p.2 * p.2 = p.1 * p.1 * (p.1 + 1)) ∧
    (∀ v : Int,
      let p := nodeBranch2 v
      p.2 * p.2 = p.1 * p.1 * (p.1 + 1)) ∧
    (∀ a b u : Int,
      let p := nodeBranch1 u
      a * p.1 + b * p.2 =
        2 * (a + b) * u + (a + 3 * b) * (u * u) + b * (u * u * u)) ∧
    (∀ a b v : Int,
      let p := nodeBranch2 v
      a * p.1 + b * p.2 =
        2 * (b - a) * v + (a - 3 * b) * (v * v) + b * (v * v * v)) ∧
    (∀ u v : Int,
      (-1) * (nodeBranch1 u).1 + 1 * (nodeBranch1 u).2 = 2 * (u * u) + u * u * u ∧
      (-1) * (nodeBranch2 v).1 + 1 * (nodeBranch2 v).2 = 4 * v - 4 * (v * v) + v * v * v) := by
  refine ⟨fun u => ?_, fun v => ?_, fun a b u => ?_, fun a b v => ?_, fun u v => ?_⟩
  · dsimp only [nodeBranch1]
    have hx : 2 * u + u * u = u * (u + 2) := by
      rw [Int.mul_add, Int.mul_comm u 2]
      omega
    have hx1 : 2 * u + u * u + 1 = (u + 1) * (u + 1) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    have hy : 2 * u + 3 * (u * u) + u * u * u = (u * (u + 2)) * (u + 1) := by
      rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_one, Int.mul_comm u 2,
        Int.mul_assoc 2 u u]
      omega
    rw [hy, hx1, hx]
    exact sq_factor_eq (u * (u + 2)) (u + 1)
  · dsimp only [nodeBranch2]
    have hx : -2 * v + v * v = v * (v - 2) := by
      rw [Int.mul_sub, Int.mul_comm v 2]
      omega
    have hx1 : -2 * v + v * v + 1 = (v - 1) * (v - 1) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    have hy : 2 * v - 3 * (v * v) + v * v * v = (v * (v - 2)) * (v - 1) := by
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_comm v 2]
      have h2 : 2 * v * v = 2 * (v * v) := Int.mul_assoc 2 v v
      rw [h2]
      omega
    rw [hy, hx1, hx]
    exact sq_factor_eq (v * (v - 2)) (v - 1)
  · dsimp only [nodeBranch1]
    have ha2 : a * (2 * u) = 2 * (a * u) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
    have hb2 : b * (2 * u) = 2 * (b * u) := by
      rw [← Int.mul_assoc, Int.mul_comm b 2, Int.mul_assoc]
    have hb3 : b * (3 * (u * u)) = 3 * (b * (u * u)) := by
      rw [← Int.mul_assoc, Int.mul_comm b 3, Int.mul_assoc]
    simp only [Int.mul_add, Int.add_mul]
    rw [ha2, hb2, hb3, Int.mul_assoc 2 a u, Int.mul_assoc 2 b u, Int.mul_assoc 3 b (u * u)]
    omega
  · dsimp only [nodeBranch2]
    have ha2 : a * (-2 * v) = -(2 * (a * v)) := by
      rw [← Int.mul_assoc, Int.mul_comm a (-2), Int.neg_mul, Int.neg_mul, Int.mul_assoc]
    have hb2 : b * (2 * v) = 2 * (b * v) := by
      rw [← Int.mul_assoc, Int.mul_comm b 2, Int.mul_assoc]
    have hb3 : b * (3 * (v * v)) = 3 * (b * (v * v)) := by
      rw [← Int.mul_assoc, Int.mul_comm b 3, Int.mul_assoc]
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    rw [ha2, hb2, hb3, Int.mul_assoc 2 b v, Int.mul_assoc 2 a v, Int.mul_assoc 3 b (v * v)]
    omega
  · dsimp only [nodeBranch1, nodeBranch2]
    constructor
    · omega
    · omega

/-! ### Part 3: Combinatorial and Riemann-Roch arithmetic identities -/

private theorem two_mul_choose2 (n : Nat) : 2 * choose2 n = n * (n - 1) := by
  unfold choose2
  have heven : ∀ k : Nat, ∃ q : Nat, k * (k - 1) = 2 * q := by
    intro k
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      rcases ih with ⟨q, hq⟩
      cases m with
      | zero => exact ⟨0, rfl⟩
      | succ j =>
        refine ⟨q + j + 1, ?_⟩
        simp only [Nat.succ_sub_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hq ⊢
        omega
  rcases heven n with ⟨q, hq⟩
  rw [hq]
  omega

private theorem monomial_and_rr_identities :
    (∀ d : Nat, 1 ≤ d → monomialCount (d - 1) = choose2 (d + 1)) ∧
    (∀ d : Nat, 2 ≤ d → choose2 (d - 1) + 2 * d - 1 = choose2 (d + 1)) := by
  constructor
  · intro d hd
    cases d with
    | zero => omega
    | succ k =>
      simp only [Nat.succ_sub_one]
      induction k with
      | zero => rfl
      | succ j ih =>
        dsimp only [monomialCount]
        have hih : monomialCount j = choose2 (j + 2) := ih (Nat.succ_le_succ (Nat.zero_le _))
        change monomialCount j + (j + 2) = choose2 (j + 3)
        rw [hih]
        have h1 := two_mul_choose2 (j + 2)
        have h2 := two_mul_choose2 (j + 3)
        simp only [Nat.succ_sub_one, Nat.add_mul, Nat.mul_add, Nat.mul_one] at h1 h2
        omega
  · intro d hd
    cases d with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ k =>
        change choose2 (k + 1) + 2 * (k + 2) - 1 = choose2 (k + 3)
        have h1 := two_mul_choose2 (k + 1)
        have h2 := two_mul_choose2 (k + 3)
        simp only [Nat.succ_sub_one, Nat.add_mul, Nat.mul_add, Nat.one_mul] at h1 h2
        omega

/-! ### Part 4: Exact dimension sandwich for `|R|` and `|L|` -/

private theorem dimension_sandwich :
    (∀ d : Nat, ∀ ms : List Nat, ∀ h0L h0R : Nat,
      2 ≤ d →
      sumChoose2 ms ≤ choose2 (d - 1) →
      choose2 (d + 1) ≤ h0L + sumChoose2 ms →
      h0L ≤ h0R →
      h0R ≤ (choose2 (d - 1) - sumChoose2 ms) + 2 * d - 1 →
      h0L = choose2 (d + 1) - sumChoose2 ms ∧
      h0R = h0L ∧
      h0R - 1 = choose2 (d + 1) - 1 - sumChoose2 ms) ∧
    choose2 (3 + 1) - 1 - sumChoose2 [2] = 4 := by
  refine ⟨fun d ms h0L h0R hd hgen hlow hinj hrr => ?_, rfl⟩
  have hid := monomial_and_rr_identities.2 d hd
  omega

end OMA.P_mo_358245

open OMA.S_mo_358245 OMA.P_mo_358245 in
theorem OMA.solution : type_of% @OMA.S_mo_358245.main :=
  ⟨cuspidal_cubic_witness,
   nodal_cubic_witness,
   monomial_and_rr_identities,
   dimension_sandwich⟩
