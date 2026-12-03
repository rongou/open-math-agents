import OMAStatements.S_mo_514678

/-!
# Full signed permutations via unsigned magnitudes and parity constraints

The two occurrences of any positive magnitude must receive opposite signs.
At a turn centered on position `i+1`, the sign of the middle entry has no
influence on its squared discriminant. A failed minus test forces the end
signs to differ, and a failed plus test forces them to agree. Propagating
these constraints on two copies of each position tests consistency even for
asymmetric permutations. The finite witnesses include asymmetric examples.

The general signed-graph observation is due to the contributor of note #489689.
The search used the paths in note #567076 as seeds.
-/

-- uses note #489689
-- uses note #567076
namespace OMA.R_mo_514678_R2

private theorem opposite_values (d : ℕ) (nz : d ≠ 0) (p q : Bool) (opp : q = xor p true) :
    (if p then -(d:ℤ) else d) ≠ (if q then -(d:ℤ) else d) := by
  cases p <;> cases q <;> simp_all

private theorem same_sign_false (p q : Bool) (same : p = q) : q ≠ xor p true := by
  subst q
  cases p <;> decide

private theorem minus_or_plus (u v w : ℤ) (p q r : Bool)
    (minus : p = r → IsSquare (v^2 - 4*u*w))
    (plus : p ≠ r → IsSquare (v^2 + 4*u*w)) :
    IsSquare ((if q then -v else v)^2 - 4*(if p then -u else u)*(if r then -w else w)) := by
  cases p <;> cases q <;> cases r <;> simp_all

private theorem forced_parity (u v w : ℤ) (p q r k : Bool)
    (ok : IsSquare ((if q then -v else v)^2 - 4*(if p then -u else u)*(if r then -w else w)))
    (bad : ¬ IsSquare (if k then v^2 - 4*u*w else v^2 + 4*u*w)) : r = xor p k := by
  cases p <;> cases q <;> cases r <;> cases k <;> simp_all

private theorem compatible_graph (R : ℕ → ℕ → Bool → Prop) (s : ℕ → Bool)
    (obey : ∀ i j k, R i j k → s j = xor (s i) k) (i : ℕ) :
    ¬ Relation.EqvGen (fun u v : ℕ × Bool => R u.1 v.1 (xor u.2 v.2)) (i,false) (i,true) := by
  have transport {u v : ℕ × Bool} (h : Relation.EqvGen
      (fun a b : ℕ × Bool => R a.1 b.1 (xor a.2 b.2)) u v) : xor (s u.1) u.2 = xor (s v.1) v.2 := by
    induction h with
    | rel a b h => rw [obey _ _ _ h]; simp
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ha hb => exact ha.trans hb
  intro h
  have impossible := transport h
  cases b : s i <;> simp [b] at impossible

/-- Construct an ordering of bounded magnitudes whose forced parity constraints
never connect the two signs at any one position. -/
def H1 : Prop := ∀ n : ℕ, 105 < n → ∃ b : ℕ → ℕ,
  (∀ i ≤ 2*n, b i ≤ n) ∧
  (∀ i ≤ 2*n, ∀ j ≤ 2*n, b i = 0 → b j = 0 → i = j) ∧
  let R := fun (i j : ℕ) (flip : Bool) => i ≤ 2*n ∧ j ≤ 2*n ∧
    ((i ≠ j ∧ b i = b j ∧ flip = true) ∨ (j = i+2 ∧
      ¬ IsSquare (if flip then (b (i+1) : ℤ)^2 - 4*b i*b j
                          else (b (i+1) : ℤ)^2 + 4*b i*b j)))
  ∀ i, ¬ Relation.EqvGen (fun u v : ℕ × Bool => R u.1 v.1 (xor u.2 v.2)) (i,false) (i,true)

/-- A consistent constraint graph admits a choice of one sign per vertex. -/
def H2 : Prop := ∀ R : ℕ → ℕ → Bool → Prop,
  (∀ i, ¬ Relation.EqvGen (fun u v : ℕ × Bool => R u.1 v.1 (xor u.2 v.2)) (i,false) (i,true)) →
  ∃ sign : ℕ → Bool, ∀ i j k, R i j k → sign j = xor (sign i) k

/-- Taking absolute values of any solution gives a word passing the consistency test. -/
theorem order_necessary (sol : type_of% @OMA.S_mo_514678.main) : H1 := by
  intro n _
  obtain ⟨a, bij, squares⟩ := sol n
  let b := fun i => (a i).natAbs
  let s := fun i => decide (a i < 0)
  have recover (i : ℕ) : (if s i then -(b i : ℤ) else b i) = a i := by
    simp only [s, b, decide_eq_true_eq, Int.natCast_natAbs]
    split_ifs with h
    · rw [abs_of_neg h, neg_neg]
    · exact abs_of_nonneg (le_of_not_gt h)
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i hi
    have bound := abs_le.mpr (bij.mapsTo (show i ∈ Set.Icc 0 (2*n) from ⟨Nat.zero_le _,hi⟩))
    exact_mod_cast (show (b i : ℤ) ≤ n by simpa [b] using bound)
  · intro i hi j hj iz jz
    exact bij.injOn ⟨Nat.zero_le _,hi⟩ ⟨Nat.zero_le _,hj⟩
      ((Int.natAbs_eq_zero.mp iz).trans (Int.natAbs_eq_zero.mp jz).symm)
  · let R := fun (i j : ℕ) (flip : Bool) => i ≤ 2*n ∧ j ≤ 2*n ∧
      ((i ≠ j ∧ b i = b j ∧ flip = true) ∨ (j = i+2 ∧
        ¬ IsSquare (if flip then (b (i+1) : ℤ)^2 - 4*b i*b j
                            else (b (i+1) : ℤ)^2 + 4*b i*b j)))
    apply compatible_graph R s
    rintro i j k ⟨hi,hj,(⟨ne,eq,rfl⟩ | ⟨rfl,bad⟩)⟩
    · by_contra opposite
      have same : s i = s j := by
        revert opposite
        generalize s i = p, s j = q
        cases p <;> cases q <;> decide
      apply ne
      apply bij.injOn ⟨Nat.zero_le _,hi⟩ ⟨Nat.zero_le _,hj⟩
      rw [← recover i, ← recover j, same, eq]
    · apply forced_parity (b i) (b (i+1)) (b (i+2)) (s i) (s (i+1)) (s (i+2)) k _ bad
      simp only [recover]
      simpa only [Nat.add_one_sub_one] using squares (i+1) (by omega) (by omega)

theorem large_case (order : H1) (liftSigns : H2) (n : ℕ) (hn : 105 < n) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  obtain ⟨b, bounded, uniqueZero, consistent⟩ := order n hn
  let R := fun (i j : ℕ) (flip : Bool) => i ≤ 2*n ∧ j ≤ 2*n ∧
    ((i ≠ j ∧ b i = b j ∧ flip = true) ∨ (j = i+2 ∧
      ¬ IsSquare (if flip then (b (i+1) : ℤ)^2 - 4*b i*b j
                          else (b (i+1) : ℤ)^2 + 4*b i*b j)))
  obtain ⟨s, obey⟩ := liftSigns R consistent
  let a := fun i : ℕ => if s i then -(b i : ℤ) else (b i : ℤ)
  have ab (i : ℕ) : |a i| = (b i : ℤ) := by cases h : s i <;> simp [a, h]
  have maps : Set.MapsTo a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) := by
    intro i hi
    apply abs_le.mp
    rw [ab]
    exact_mod_cast bounded i hi.2
  have inj : Set.InjOn a (Set.Icc 0 (2*n)) := by
    intro i hi j hj eq
    have e : b i = b j := by exact_mod_cast (ab i).symm.trans ((congrArg abs eq).trans (ab j))
    by_contra ne
    have nz : b i ≠ 0 := fun h => ne (uniqueZero i hi.2 j hj.2 h (e ▸ h))
    have opp := obey i j true ⟨hi.2,hj.2,Or.inl ⟨ne,e,rfl⟩⟩
    exact (opposite_values (b j) (e ▸ nz) (s i) (s j) opp) (by simpa only [a, e] using eq)
  have image : (Finset.range (2*n+1)).image a = Finset.Icc (-(n:ℤ)) n := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_Icc.mpr (maps ⟨Nat.zero_le _, by have := Finset.mem_range.mp hi; omega⟩)
    · rw [Finset.card_image_of_injOn (f := a), Finset.card_range, Int.card_Icc]
      · omega
      · exact inj.mono (by intro i hi; exact ⟨Nat.zero_le _, by have := Finset.mem_range.mp hi; omega⟩)
  have surj : Set.SurjOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) := by
    intro z hz
    obtain ⟨i,hi,h⟩ := Finset.mem_image.mp (image.symm ▸ (Finset.mem_Icc.mpr hz))
    exact ⟨i, ⟨Nat.zero_le _, by have := Finset.mem_range.mp hi; omega⟩, h⟩
  refine ⟨a, ⟨maps,inj,surj⟩, ?_⟩
  intro i hi bound
  let l := i-1
  let r := i+1
  have step : r = l+2 := by dsimp [l,r]; omega
  have mid : l+1 = i := by dsimp [l]; omega
  have hl : l ≤ 2*n := by dsimp [l]; omega
  have hr : r ≤ 2*n := by dsimp [r]; omega
  change IsSquare (a i ^ 2 - 4 * a l * a r)
  apply minus_or_plus (b l) (b i) (b r) (s l) (s i) (s r)
  · intro same
    by_contra bad
    have wrong := obey l r true ⟨hl,hr,Or.inr ⟨step, by simpa [mid] using bad⟩⟩
    exact same_sign_false _ _ same wrong
  · intro different
    by_contra bad
    have wrong := obey l r false ⟨hl,hr,Or.inr ⟨step, by simpa [mid] using bad⟩⟩
    exact different (by simpa using wrong.symm)

/-- A permutation certificate checks coverage and length. Zipping three consecutive
suffixes checks each discriminant once. -/
private theorem certified_word (n : ℕ) (xs : List ℤ)
    (perm : xs.Perm ((List.range (2*n+1)).map (fun i : ℕ => (i : ℤ)-n)))
    (turns : ∀ t ∈ xs.zip (xs.tail.zip xs.tail.tail),
      IsSquare (t.2.1 ^ 2 - 4*t.1*t.2.2)) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  let a := fun i : ℕ => xs.getD i 0
  have len : xs.length = 2*n+1 := by simpa using perm.length_eq
  have at_i (i : ℕ) (hi : i < xs.length) : xs[i]? = some (a i) := by
    simp [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have allInts (z : ℤ) : z ∈ xs ↔ -(n:ℤ) ≤ z ∧ z ≤ n := by
    rw [perm.mem_iff, List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have := List.mem_range.mp hi
      omega
    · rintro ⟨lo,hi⟩
      exact ⟨(z+n).toNat, List.mem_range.mpr (by omega), by omega⟩
  have maps : Set.MapsTo a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) := by
    intro i hi
    exact (allInts _).mp (List.mem_iff_getElem?.mpr ⟨i,at_i i (by have := hi.2; omega)⟩)
  have surj : Set.SurjOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) := by
    intro z hz
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ((allInts z).mpr hz)
    exact ⟨i, ⟨Nat.zero_le _, by omega⟩, by simpa [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using eq⟩
  have inj : Set.InjOn a (Set.Icc 0 (2*n)) := by
    refine Set.injOn_of_ncard_image_eq ?_ (Set.finite_Icc _ _)
    rw [Set.Subset.antisymm maps.image_subset surj, Set.ncard_Icc_nat,
        ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  refine ⟨a, ⟨maps,inj,surj⟩, ?_⟩
  intro i hi hn
  apply turns (a (i-1), a i, a (i+1))
  apply List.mem_iff_getElem?.mpr
  refine ⟨i-1, List.getElem?_zip_eq_some.mpr ⟨at_i _ (by omega), List.getElem?_zip_eq_some.mpr ⟨?_, ?_⟩⟩⟩
  · simpa only [List.getElem?_tail, show i-1+1=i by omega] using at_i i (by omega)
  · simpa only [List.getElem?_tail, show i-1+1=i by omega] using at_i (i+1) (by omega)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- The range includes full asymmetric witnesses. For sizes 3 through 32 the
words come from the Python search linked in MathOverflow question 514678,
run with random seed 1. Each row is checked against the signed statement. -/
theorem finite_cases (n : ℕ) (hn : n ≤ 105) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact certified_word 0
        [0]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 1
        [1, 0, -1]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 2
        [2, 1, 0, -1, -2]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 3
        [2, 3, 1, 0, -1, -3, -2]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 4
        [4, 1, -3, 2, 0, -2, 3, -1, -4]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 5
        [2, 3, 1, -4, -5, 0, 5, 4, -1, -3, -2]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 6
        [2, -3, 1, 4, -5, -6, 0, 6, 5, -4, -1, 3, -2]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 7
        [2, -7, 3, 4, 1, -5, 6, 0, -6, 5, -1, -4, -3, 7, -2]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 8
        [2, -7, 3, 4, 1, -5, 6, 8, 0, -8, -6, 5, -1, -4, -3, 7, -2]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 9
        [9, -2, -7, -3, 4, -1, -5, 6, 8, 0, -8, -6, 5, 1, -4, 3, 7, 2, -9]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 10
        [4, -5, 1, 6, 9, 3, -2, -8, 10, 7, 0, -7, -10, 8, 2, -3, -9, -6, -1, 5,
        -4]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 11
        [8, -10, 3, 7, -6, -1, 5, -4, -9, -2, 11, 0, -11, 2, 9, 4, -5, 1, 6, -7,
        -3, 10, -8]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 12
        [7, -10, -8, 2, 3, -9, -12, -4, 1, 5, 6, -11, 0, 11, -6, -5, -1, 4, 12, 9,
        -3, -2, 8, 10, -7]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 13
        [9, -11, 2, 13, 6, -7, -5, 12, -4, -1, 3, 10, 8, 0, -8, -10, -3, 1, 4, -12,
        5, 7, -6, -13, -2, 11, -9]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 14
        [2, 11, 12, 1, -6, 8, 14, 5, -9, 4, 13, 3, -10, 7, 0, -7, 10, -3, -13, -4,
        9, -5, -14, -8, 6, -1, -12, -11, -2]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 15
        [8, 10, -7, -6, 1, 12, -13, -4, 9, -2, -11, -15, 14, -3, -5, 0, 5, 3, -14, 15,
        11, 2, -9, 4, 13, -12, -1, 6, 7, -10, -8]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 16
        [3, -10, 7, 12, -4, -16, -15, 1, 6, 8, -14, 5, 9, -2, -11, 13, 0, -13, 11, 2,
        -9, -5, 14, -8, -6, -1, 15, 16, 4, -12, -7, 10, -3]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 17
        [13, 2, -15, 7, 4, -11, 6, 17, 12, -5, -3, 8, 16, -10, 1, 9, 14, 0, -14, -9,
        -1, 10, -16, -8, 3, 5, -12, -17, -6, 11, -4, -7, 15, -2, -13]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 18
        [10, 17, 3, -14, 11, -2, -9, 18, -5, -13, 6, 7, 1, -8, 12, -4, -16, -15, 0, 15,
        16, 4, -12, 8, -1, -7, -6, 13, 5, -18, 9, 2, -11, 14, -3, -17, -10]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 19
        [16, 4, -12, 8, -1, -7, -10, 17, -3, -14, -11, -2, 9, 18, 5, -13, 6, 19, 15, 0,
        -15, -19, -6, 13, -5, -18, -9, 2, 11, 14, 3, -17, 10, 7, 1, -8, 12, -4, -16]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 20
        [19, -12, -7, 10, 17, 3, -14, 8, 6, 1, -15, -16, -4, 20, -9, -11, -2, 13, -18, 5,
        0, -5, 18, -13, 2, 11, 9, -20, 4, 16, 15, -1, -6, -8, 14, -3, -17, -10, 7, 12,
        -19]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 21
        [16, -18, -9, 2, 11, 15, -14, 3, 17, 10, -7, -12, 4, 8, -5, -13, 6, 19, -20, 1,
        21, 0, -21, -1, 20, -19, -6, 13, 5, -8, -4, 12, 7, -10, -17, -3, 14, -15, -11, -2,
        9, 18, -16]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 22
        [22, 17, -5, -12, -7, 19, 6, -13, -8, 21, -10, 1, 9, 20, 11, -4, -15, -14, -3, 2,
        16, -18, 0, 18, -16, -2, 3, 14, 15, 4, -11, -20, -9, -1, 10, -21, 8, 13, -6, -19,
        7, 12, 5, -17, -22]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 23
        [16, 12, -10, -8, 18, -9, -20, 21, -1, -22, 23, -6, -17, 3, 14, -5, -19, 4, 15, 11,
        2, -13, -7, 0, 7, 13, -2, -11, -15, -4, 19, 5, -14, -3, 17, 6, -23, 22, 1, -21,
        20, 9, -18, 8, 10, -12, -16]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 24
        [2, 13, -15, -22, 9, 1, -8, 12, -4, -16, -7, 23, 20, -3, -17, 6, 11, -21, 10, 24,
        14, -5, -19, -18, 0, 18, 19, 5, -14, -24, -10, 21, -11, -6, 17, 3, -20, -23, 7, 16,
        4, -12, 8, -1, -9, 22, 15, -13, -2]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 25
        [22, 1, -21, 20, 9, -18, 5, 7, -12, -19, -4, 23, 6, -17, -3, 14, -16, -24, -8, 10,
        25, -15, 2, 13, 11, 0, -11, -13, -2, 15, -25, -10, 8, 24, 16, -14, 3, 17, -6, -23,
        4, 19, 12, -7, -5, 18, -9, -20, 21, -1, -22]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 26
        [9, 10, -19, 6, 13, 7, -20, 12, 11, -26, 15, 14, -1, -4, 21, -17, -8, 25, -3, -22,
        -24, -2, 5, 18, -23, -16, 0, 16, 23, -18, -5, 2, 24, 22, 3, -25, 8, 17, -21, 4,
        1, -14, -15, 26, -11, -12, 20, -7, -13, -6, 19, -10, -9]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 27
        [16, 10, 1, -9, 18, -5, -23, -12, 11, -2, -13, 7, 20, -27, -8, 19, -6, -25, -4, 21,
        -26, -15, 14, -3, -17, -22, 24, 0, -24, 22, 17, 3, -14, 15, 26, -21, 4, 25, 6, -19,
        8, 27, -20, -7, 13, 2, -11, 12, 23, 5, -18, 9, -1, -10, -16]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 28
        [20, -28, -24, 19, 5, -14, 9, 23, 10, -13, 4, 17, -21, -26, 11, 1, -12, 27, -6, -16,
        22, 3, -25, -18, 7, 8, -15, -2, 0, 2, 15, -8, -7, 18, 25, -3, -22, 16, 6, -27,
        12, -1, -11, 26, 21, -17, -4, 13, -10, -23, -9, 14, -5, -19, 24, 28, -20]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 29
        [29, -11, -18, -7, 25, -12, -13, 22, -9, -10, 16, 26, -17, 2, 19, 24, -28, -20, -3, 23,
        8, -15, -27, 6, 5, -21, 4, 1, -14, 0, 14, -1, -4, 21, -5, -6, 27, 15, -8, -23,
        3, 20, 28, -24, -19, -2, 17, -26, -16, 10, 9, -22, 13, 12, -25, 7, 18, 11, -29]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 30
        [6, 25, 4, -29, 7, 22, 15, -27, 12, 20, 3, -23, 14, 9, 1, -8, 16, 10, -21, -13,
        18, -5, -2, 24, 26, -19, -30, -11, 28, -17, 0, 17, -28, 11, 30, 19, -26, -24, 2, 5,
        -18, 13, 21, -10, -16, 8, -1, -9, -14, 23, -3, -20, -12, 27, -15, -22, -7, 29, -4, -25,
        -6]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 31
        [25, 7, -18, -9, 20, 29, 6, -23, -4, 19, 5, -24, 27, -3, -14, -8, 22, 13, -12, -1,
        11, -28, -15, -2, 17, -26, -16, 10, 21, -31, -30, 0, 30, 31, -21, -10, 16, 26, -17, 2,
        15, 28, -11, 1, 12, -13, -22, 8, 14, 3, -27, 24, -5, -19, 4, 23, -6, -29, -20, 9,
        18, -7, -25]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 32
        [3, -26, 23, -5, -28, -32, -4, 21, -17, 2, 15, -27, -6, 16, -8, -24, 14, -1, -13, -22,
        -9, 31, -12, -19, 10, 29, 18, -11, -7, 30, 25, -20, 0, 20, -25, -30, 7, 11, -18, -29,
        -10, 19, 12, -31, 9, 22, 13, 1, -14, 24, 8, -16, 6, 27, -15, -2, 17, -21, 4, 32,
        28, 5, -23, 26, -3]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 33
        [15, 19, -10, -29, 17, 12, -5, -28, -32, 23, 9, -14, -8, 22, 21, -16, -20, -4, 24, -11,
        -13, 18, 31, 6, -25, 26, -1, -7, 30, -27, -3, 2, 33, 0, -33, -2, 3, 27, -30, 7,
        1, -26, 25, -6, -31, -18, 13, 11, -24, 4, 20, 16, -21, -22, 8, 14, -9, -23, 32, 28,
        5, -12, -17, 29, 10, -19, -15]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 34
        [-27, -33, 34, 15, -19, -10, 29, 17, -12, -5, 3, 14, 11, 2, -13, 18, 31, 6, -25, 26,
        -1, -7, 30, -8, -22, 21, 16, -20, -24, -4, 28, 32, 9, -23, 0, 23, -9, -32, -28, 4,
        24, 20, -16, -21, 22, 8, -30, 7, 1, -26, 25, -6, -31, -18, 13, -2, -11, -14, -3, 5,
        12, -17, -29, 10, 19, -15, -34, 33, 27]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 35
        [33, -31, 6, 25, 26, 1, -7, -18, 9, 35, 24, 4, -20, 16, 21, -22, -8, 30, 27, -3,
        -14, -11, -2, 13, 34, -15, -19, 10, 29, -17, -12, 5, 28, 32, -23, 0, 23, -32, -28, -5,
        12, 17, -29, -10, 19, 15, -34, -13, 2, 11, 14, 3, -27, -30, 8, 22, -21, -16, 20, -4,
        -24, -35, -9, 18, 7, -1, -26, -25, -6, 31, -33]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 36
        [33, 34, -15, -19, 10, 29, -17, -12, 5, 2, -3, -27, 30, -7, -1, 26, -25, 6, 31, 18,
        -13, -11, 24, -4, -28, 32, 23, -9, -14, 8, 22, -21, -16, 20, 36, -35, 0, 35, -36, -20,
        16, 21, -22, -8, 14, 9, -23, -32, 28, 4, -24, 11, 13, -18, -31, -6, 25, -26, 1, 7,
        -30, 27, 3, -2, -5, 12, 17, -29, -10, 19, 15, -34, -33]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 37
        [-26, -33, 23, 28, 5, -12, -17, 29, 10, -19, -15, 34, 16, -18, -9, 20, -4, -7, 2, 32,
        30, -27, -3, 14, -8, -22, 21, 1, -36, 35, 11, -24, 13, 37, -6, -31, -25, 0, 25, 31,
        6, -37, -13, 24, -11, -35, 36, -1, -21, 22, 8, -14, 3, 27, -30, -32, -2, 7, 4, -20,
        9, 18, -16, -34, 15, 19, -10, -29, 17, 12, -5, -28, -23, 33, 26]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 38
        [22, 35, 3, -2, -16, 18, 9, -20, -21, 27, 30, -13, -14, 24, 38, 15, -23, -28, -5, 12,
        17, -29, -10, 19, -7, -26, 8, 34, 33, -1, -4, 32, 36, -11, -25, -6, 31, 37, 0, -37,
        -31, 6, 25, 11, -36, -32, 4, 1, -33, -34, -8, 26, 7, -19, 10, 29, -17, -12, 5, 28,
        23, -15, -38, -24, 14, 13, -30, -27, 21, 20, -9, -18, 16, 2, -3, -35, -22]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 39
        [-37, -31, 6, 25, 11, -36, 28, 23, -15, -38, -24, 14, 13, -30, -27, 21, 20, 4, -3, -22,
        -39, 10, 29, -17, -12, 5, 2, -16, 32, 33, 1, -34, -35, -9, 18, -8, -26, 7, 19, 0,
        -19, -7, 26, 8, -18, 9, 35, 34, -1, -33, -32, 16, -2, -5, 12, 17, -29, -10, 39, 22,
        3, -4, -20, -21, 27, 30, -13, -14, 24, 38, 15, -23, -28, 36, -11, -25, -6, 31, 37]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 40
        [-37, 35, 2, -33, 31, -6, -25, -11, 36, 32, -4, -3, 22, -39, -40, 16, 18, -9, -20, 21,
        27, -30, -13, 1, 14, 24, -38, 15, 23, -28, 5, 12, -17, -29, 10, 19, 7, -26, -8, 34,
        0, -34, 8, 26, -7, -19, -10, 29, 17, -12, -5, 28, -23, -15, 38, -24, -14, -1, 13, 30,
        -27, -21, 20, 9, -18, -16, 40, 39, -22, 3, 4, -32, -36, 11, 25, 6, -31, 33, -2, -35,
        37]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 41
        [-37, -31, 6, 25, 11, -36, -32, 33, -1, -4, -3, 22, -39, -40, 16, 18, -9, -35, -34, -8,
        26, 7, -19, 10, 29, -17, -12, 5, 28, 23, -15, -38, -24, 14, 13, -30, -27, 21, 20, -41,
        2, 0, -2, 41, -20, -21, 27, 30, -13, -14, 24, 38, 15, -23, -28, -5, 12, 17, -29, -10,
        19, -7, -26, 8, 34, 35, 9, -18, -16, 40, 39, -22, 3, 4, 1, -33, 32, 36, -11, -25,
        -6, 31, 37]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 42
        [37, 31, -6, -25, -11, 36, -28, -23, 15, 38, 24, -14, -13, 30, 27, -21, -20, 1, 19, 34,
        -8, -26, 7, 33, -40, -17, 12, 29, 10, -39, -4, 3, 22, 35, -18, -5, 2, 16, 32, -9,
        -41, -42, 0, 42, 41, 9, -32, -16, -2, 5, 18, -35, -22, -3, 4, 39, -10, -29, -12, 17,
        40, -33, -7, 26, 8, -34, -19, -1, 20, 21, -27, -30, 13, 14, -24, -38, -15, 23, 28, -36,
        11, 25, 6, -31, -37]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 43
        [25, -7, -32, -25, 7, 32, 36, 4, -40, 19, 3, -22, 39, 10, -29, -17, 12, 5, -28, 23,
        15, -38, 24, 14, -13, -30, 27, 21, -20, -41, 42, -1, -11, 26, -8, -34, -35, -9, 18, 16,
        -2, -33, -31, -6, 37, 43, 0, -43, -37, 6, 31, 33, 2, -16, -18, 9, 35, 34, 8, -26,
        11, 1, -42, 41, 20, -21, -27, 30, 13, -14, -24, 38, -15, -23, 28, -5, -12, 17, 29, -10,
        -39, 22, -3, -19, 40, -4, -36]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 44
        [-9, 34, 43, 9, -34, -43, -13, 30, 27, -27, -30, 13, 22, -35, -18, 8, 26, -7, -19, -10,
        29, 17, -12, -44, -40, 31, -6, -25, -11, 36, -28, -23, 15, 38, 24, -14, -3, 5, 42, 37,
        -39, 2, 41, 20, -21, 4, 1, -33, 32, 16, 0, -16, -32, 33, -1, -4, 21, -20, -41, -2,
        39, -37, -42, -5, 3, 14, -24, -38, -15, 23, 28, -36, 11, 25, 6, -31, 40, 44, 12, -17,
        -29, 10, 19, 7, -26, -8, 18, 35, -22]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 45
        [9, -41, 20, 21, -38, -15, 23, 28, -36, 11, 25, 6, -31, 40, 44, 12, -17, -29, 10, 39,
        -4, -43, -30, 13, 22, -35, -18, 5, 2, -16, 32, 33, 1, -14, 24, 8, -42, 19, 45, 26,
        -7, -3, 34, 37, -27, 0, 27, -37, -34, 3, 7, -26, -45, -19, 42, -8, -24, 14, -1, -33,
        -32, 16, -2, -5, 18, 35, -22, -13, 30, 43, 4, -39, -10, 29, 17, -12, -44, -40, 31, -6,
        -25, -11, 36, -28, -23, 15, 38, -21, -20, 41, -9]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 46
        [42, 41, -46, 5, 14, -24, -38, -15, 23, 28, -36, -40, 21, 27, -30, -13, 43, -34, -9, 25,
        44, -12, -17, 29, 10, -19, 7, 26, -8, -18, 35, 22, 3, -4, 1, 33, 32, -16, 2, 39,
        -20, -11, 31, 6, -37, 45, 0, -45, 37, -6, -31, 11, 20, -39, -2, 16, -32, -33, -1, 4,
        -3, -22, -35, 18, 8, -26, -7, 19, -10, -29, 17, 12, -44, -25, 9, 34, -43, 13, 30, -27,
        -21, 40, 36, -28, -23, 15, 38, 24, -14, -5, 46, -41, -42]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 47
        [41, 27, -14, -13, 30, 43, 4, -39, -10, 29, 17, -46, 24, 22, 3, -7, -40, 47, 11, -36,
        28, 23, -15, -38, 21, 20, -25, 5, 42, 37, 6, -31, 33, -2, -16, -32, -12, 44, -19, -45,
        -26, 8, 18, 9, -35, 34, 1, 0, -1, -34, 35, -9, -18, -8, 26, 45, 19, -44, 12, 32,
        16, 2, -33, 31, -6, -37, -42, -5, 25, -20, -21, 38, 15, -23, -28, 36, -11, -47, 40, 7,
        -3, -22, -24, 46, -17, -29, 10, 39, -4, -43, -30, 13, 14, -27, -41]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 48
        [-41, -14, 27, 41, 14, -27, 9, 18, 8, -26, -45, -19, 44, -12, -32, -16, -2, 33, -31, 6,
        37, 42, 5, -25, 20, 21, -38, -15, 23, 28, -36, 11, 47, -40, -7, 3, 22, 24, -46, 17,
        29, -10, -39, 4, 43, 30, -13, -48, 0, 48, 13, -30, -43, -4, 39, 10, -29, -17, 46, -24,
        -22, -3, 7, 40, -47, -11, 36, -28, -23, 15, 38, -21, -20, 25, -5, -42, -37, -6, 31, -33,
        2, 16, 32, 12, -44, 19, 45, 26, -8, -18, -9, -1, 34, 35, 1, -34, -35]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 49
        [16, 32, -9, -41, 20, 21, -38, -15, 23, 28, -36, 11, 47, -40, -7, 3, 22, 24, -46, -29,
        17, 12, -44, 19, 45, 14, 1, -13, 30, 43, 4, -39, -10, 49, -18, -31, -6, 37, -42, 5,
        8, -48, -26, 35, 34, -33, -25, -2, 27, 0, -27, 2, 25, 33, -34, -35, 26, 48, -8, -5,
        42, -37, 6, 31, 18, -49, 10, 39, -4, -43, -30, 13, -1, -14, -45, -19, 44, -12, -17, 29,
        46, -24, -22, -3, 7, 40, -47, -11, 36, -28, -23, 15, 38, -21, -20, 41, 9, -32, -16]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 50
        [35, 37, 6, -31, 18, 49, 10, -39, -4, 43, -30, -13, 1, 14, 48, -32, -16, -2, 3, 27,
        42, -5, -22, -24, 46, 29, -17, -12, 44, -19, -45, -26, 8, 34, 33, -25, -50, -9, 41, 20,
        -21, -38, 15, 23, -28, -36, -11, 47, 40, -7, 0, 7, -40, -47, 11, 36, 28, -23, -15, 38,
        21, -20, -41, 9, 50, 25, -33, -34, -8, 26, 45, 19, -44, 12, 17, -29, -46, 24, 22, 5,
        -42, -27, -3, 2, 16, 32, -48, -14, -1, 13, 30, -43, 4, 39, -10, -49, -18, 31, -6, -37,
        -35]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 51
        [-27, 51, -14, -1, 33, 34, 8, -26, -45, -19, 44, -12, -17, 29, 46, -24, -22, 35, -3, -2,
        5, 42, 37, 6, -31, 18, 49, 10, -39, -4, 43, -30, -13, 48, 16, -32, 7, 25, -50, 9,
        41, 20, -21, -38, 15, 23, -28, -36, -11, 47, 40, 0, -40, -47, 11, 36, 28, -23, -15, 38,
        21, -20, -41, -9, 50, -25, -7, 32, -16, -48, 13, 30, -43, 4, 39, -10, -49, -18, 31, -6,
        -37, -42, -5, 2, 3, -35, 22, 24, -46, -29, 17, 12, -44, 19, 45, 26, -8, -34, -33, 1,
        14, -51, 27]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 52
        [52, 22, -24, -46, 29, 17, -12, -44, -19, 45, 36, -32, 7, 25, -50, 9, 41, 20, -21, -38,
        15, 23, -28, -51, -11, 40, 16, -2, -3, 27, 30, -13, -14, -1, 33, 34, -35, -26, 48, 8,
        -5, -42, -37, -6, 31, -18, -49, -10, 39, 4, -43, -47, 0, 47, 43, -4, -39, 10, 49, 18,
        -31, 6, 37, 42, 5, -8, -48, 26, 35, -34, -33, 1, 14, 13, -30, -27, 3, 2, -16, -40,
        11, 51, 28, -23, -15, 38, 21, -20, -41, -9, 50, -25, -7, 32, -36, -45, 19, 44, 12, -17,
        -29, 46, 24, -22, -52]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 53
        [-46, -22, 24, 46, 22, -24, 2, 35, -37, 6, 31, 14, -45, -44, 12, 32, 16, -48, -13, 30,
        43, 4, -39, -10, 1, 21, 20, -41, 9, 50, 25, -33, -34, -8, 26, 7, -19, -36, -17, 53,
        -38, -15, 23, 28, -51, 11, 40, 29, -18, -47, -5, 42, 27, 3, -52, 49, 0, -49, 52, -3,
        -27, -42, 5, 47, 18, -29, -40, -11, 51, -28, -23, 15, 38, -53, 17, 36, 19, -7, -26, 8,
        34, 33, -25, -50, -9, 41, -20, -21, -1, 10, 39, -4, -43, -30, 13, 48, -16, -32, -12, 44,
        45, -14, -31, -6, 37, -35, -2]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 54
        [-20, 49, 52, 3, -4, -39, 10, 1, -21, -22, 43, 30, -13, -48, 16, 32, 12, -44, -45, 14,
        31, 6, -37, 35, 2, -24, 54, -27, -42, 5, 47, 18, -29, -40, -11, 51, -28, -23, 15, 38,
        -53, 17, 36, 19, -7, -26, 8, 34, 33, -25, -50, -9, 41, -46, 0, 46, -41, 9, 50, 25,
        -33, -34, -8, 26, 7, -19, -36, -17, 53, -38, -15, 23, 28, -51, 11, 40, 29, -18, -47, -5,
        42, 27, -54, 24, -2, -35, 37, -6, -31, -14, 45, 44, -12, -32, -16, 48, 13, -30, -43, 22,
        21, -1, -10, 39, 4, -3, -52, -49, 20]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 55
        [46, 41, 9, -50, 25, 33, -34, 8, 26, -7, -19, 36, -17, -53, -38, 15, 23, -28, -51, -11,
        40, -29, -18, 47, -5, -42, 27, 54, 24, 2, -35, -37, 6, 31, 14, -45, -44, 12, 32, 16,
        -48, -13, 30, 43, -22, -21, 1, 10, -39, -55, -4, 3, 52, 49, -20, 0, 20, -49, -52, -3,
        4, 55, 39, -10, -1, 21, 22, -43, -30, 13, 48, -16, -32, -12, 44, 45, -14, -31, -6, 37,
        35, -2, -24, -54, -27, 42, 5, -47, 18, 29, -40, 11, 51, 28, -23, -15, 38, 53, 17, -36,
        19, 7, -26, -8, 34, -33, -25, 50, -9, -41, -46]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 56
        [49, 56, 12, -44, -45, 14, 31, 6, -37, 35, 2, -24, 54, -27, 3, 4, -55, 39, 10, -1,
        -42, -41, -9, 50, -25, -33, 34, -8, -26, 7, 19, -36, 17, 53, 38, -15, -23, 28, 51, 11,
        -40, 29, 18, -47, 5, 52, 20, -32, -16, 48, 13, -30, -43, 22, 21, -46, 0, 46, -21, -22,
        43, 30, -13, -48, 16, 32, -20, -52, -5, 47, -18, -29, 40, -11, -51, -28, 23, 15, -38, -53,
        -17, 36, -19, -7, 26, 8, -34, 33, 25, -50, 9, 41, 42, 1, -10, -39, 55, -4, -3, 27,
        -54, 24, -2, -35, 37, -6, -31, -14, 45, 44, -12, -56, -49]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 57
        [49, 42, -27, -54, 21, 55, 16, -48, -13, 30, 43, 4, -39, -10, 1, 2, -35, 33, 8, -25,
        3, 22, -56, 34, 57, -37, 6, 31, 14, -45, -44, 12, 32, 20, -52, 5, 47, 18, -29, -40,
        -11, 51, -28, -23, 15, 38, -53, 17, 36, 19, -7, -26, -24, 50, 9, -41, 46, 0, -46, 41,
        -9, -50, 24, 26, 7, -19, -36, -17, 53, -38, -15, 23, 28, -51, 11, 40, 29, -18, -47, -5,
        52, -20, -32, -12, 44, 45, -14, -31, -6, 37, -57, -34, 56, -22, -3, 25, -8, -33, 35, -2,
        -1, 10, 39, -4, -43, -30, 13, 48, -16, -55, -21, 54, 27, -42, -49]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 58
        [4, 23, 15, -38, -53, 36, 17, 2, -19, -46, -27, 25, 58, -51, 11, 40, 29, -18, -47, -5,
        52, -20, -32, -12, 44, 45, -14, -31, -6, 37, -57, -34, 56, -22, -3, 7, 26, 24, -50, -9,
        41, -42, 1, 10, -39, -55, -16, 48, 13, -30, -43, 8, 35, 33, -54, 21, 49, 28, 0, -28,
        -49, -21, 54, -33, -35, -8, 43, 30, -13, -48, 16, 55, 39, -10, -1, 42, -41, 9, 50, -24,
        -26, -7, 3, 22, -56, 34, 57, -37, 6, 31, 14, -45, -44, 12, 32, 20, -52, 5, 47, 18,
        -29, -40, -11, 51, -58, -25, 27, 46, 19, -2, -17, -36, 53, 38, -15, -23, -4]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 59
        [53, 49, -4, -45, 36, 17, 2, -19, -46, -27, 25, 58, -51, 11, 40, 29, -18, -47, -5, 52,
        -20, -23, 34, 57, -37, 6, 31, 28, -59, -9, 50, 24, -26, 7, 3, -22, 39, 10, -1, -42,
        43, 30, -13, -48, 16, 32, 12, -44, -56, 15, 41, 14, -55, 21, 54, 33, -35, -38, -8, 0,
        8, 38, 35, -33, -54, -21, 55, -14, -41, -15, 56, 44, -12, -32, -16, 48, 13, -30, -43, 42,
        1, -10, -39, 22, -3, -7, 26, -24, -50, 9, 59, -28, -31, -6, 37, -57, -34, 23, 20, -52,
        5, 47, 18, -29, -40, -11, 51, -58, -25, 27, 46, 19, -2, -17, -36, 45, 4, -49, -53]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 60
        [50, 7, -9, -46, 55, 39, -4, -43, -30, 13, 48, 35, -17, -36, 53, 38, -15, -2, 1, 28,
        -60, 27, 54, -21, -49, 42, 16, -58, 51, 40, -11, -29, -18, 47, -5, -52, -20, 3, 23, 34,
        -57, -37, -6, 31, -25, -56, -12, 44, 45, -14, -59, -26, 33, -10, -8, 24, 32, -22, -19, 41,
        0, -41, 19, 22, -32, -24, 8, 10, -33, 26, 59, 14, -45, -44, 12, 56, 25, -31, 6, 37,
        57, -34, -23, -3, 20, 52, 5, -47, 18, 29, 11, -40, -51, 58, -16, -42, 49, 21, -54, -27,
        60, -28, -1, 2, 15, -38, -53, 36, 17, -35, -48, -13, 30, 43, 4, -39, -55, 46, 9, -7,
        -50]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 61
        [-50, -41, 9, 32, 28, -60, 27, 54, -21, -49, 42, 16, -58, 7, 51, -40, -11, 29, -18, -47,
        -5, 52, -20, -23, 34, 57, -37, 6, 31, 25, -56, 12, 44, 19, -45, 14, 59, 26, -33, -38,
        8, 30, 13, -48, -61, -15, 46, -24, -22, -3, 4, 39, -43, 10, 53, 36, -17, -35, -2, 1,
        55, 0, -55, -1, 2, 35, 17, -36, -53, -10, 43, -39, -4, 3, 22, 24, -46, 15, 61, 48,
        -13, -30, -8, 38, 33, -26, -59, -14, 45, -19, -44, -12, 56, -25, -31, -6, 37, -57, -34, 23,
        20, -52, 5, 47, 18, -29, 11, 40, -51, -7, 58, -16, -42, 49, 21, -54, -27, 60, -28, -32,
        -9, 41, 50]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 62
        [41, 60, 19, -2, -17, -36, 53, -10, -43, -39, 4, 3, -27, 54, 21, -49, -42, 16, 58, 7,
        -51, -40, 11, 29, 18, -47, 5, 52, 20, -23, -34, 57, 37, 6, -31, 25, 56, 12, -44, -45,
        14, 59, 26, -33, -38, 8, 30, 13, -48, -61, 62, -1, -15, -50, -35, 22, 24, -46, -55, -9,
        28, 32, 0, -32, -28, 9, 55, 46, -24, -22, 35, 50, 15, 1, -62, 61, 48, -13, -30, -8,
        38, 33, -26, -59, -14, 45, 44, -12, -56, -25, 31, -6, -37, -57, 34, 23, -20, -52, -5, 47,
        -18, -29, -11, 40, 51, -7, -58, -16, 42, 49, -21, -54, 27, -3, -4, 39, 43, 10, -53, 36,
        17, 2, -19, -60, -41]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 63
        [16, 58, 51, -7, -44, -12, 56, -25, -31, -6, 37, -57, -34, 23, 20, -52, -63, -11, 40, -29,
        -18, 47, -5, -42, -49, 35, 50, 15, 1, -62, 61, 48, -13, -30, -8, 38, 33, -26, -59, -14,
        45, -19, 2, 17, 36, -53, 10, 43, 39, -4, -3, 22, -24, -46, 55, 21, -54, -27, 60, -28,
        -32, -9, 41, 0, -41, 9, 32, 28, -60, 27, 54, -21, -55, 46, 24, -22, 3, 4, -39, -43,
        -10, 53, -36, -17, -2, 19, -45, 14, 59, 26, -33, -38, 8, 30, 13, -48, -61, 62, -1, -15,
        -50, -35, 49, 42, 5, -47, 18, 29, -40, 11, 63, 52, -20, -23, 34, 57, -37, 6, 31, 25,
        -56, 12, 44, 7, -51, -58, -16]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 64
        [41, 9, -32, 28, 60, 27, -54, -21, 55, 46, -24, -22, -3, 4, 39, -43, 10, 53, 36, -17,
        2, 15, -50, 35, 49, -42, -16, 58, -7, -51, 40, 11, -29, 18, 47, 5, -52, 20, 23, -34,
        -57, 37, -6, -31, -25, 56, -12, -44, -19, 45, -14, -59, -26, 33, 38, -8, -30, -13, 48, 61,
        -62, 1, 63, -64, 0, 64, -63, -1, 62, -61, -48, 13, 30, 8, -38, -33, 26, 59, 14, -45,
        19, 44, 12, -56, 25, 31, 6, -37, 57, 34, -23, -20, 52, -5, -47, -18, 29, -11, -40, 51,
        7, -58, 16, 42, -49, -35, 50, -15, -2, 17, -36, -53, -10, 43, -39, -4, 3, 22, 24, -46,
        -55, 21, 54, -27, -60, -28, 32, -9, -41]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 65
        [41, -24, -65, 50, 15, -27, -54, 21, 49, -42, -16, 58, -51, 11, 40, 29, -18, -47, -5, 52,
        -20, -23, 34, 57, -37, 6, 31, 25, -56, 12, 44, 7, -60, 32, 28, -9, -55, 64, 63, -1,
        -62, -61, 48, 13, -35, 22, -3, -4, 39, 43, 10, -53, 36, 17, 2, -19, 45, -14, -59, -26,
        33, 38, -8, -46, -30, 0, 30, 46, 8, -38, -33, 26, 59, 14, -45, 19, -2, -17, -36, 53,
        -10, -43, -39, 4, 3, -22, 35, -13, -48, 61, 62, 1, -63, -64, 55, 9, -28, -32, 60, -7,
        -44, -12, 56, -25, -31, -6, 37, -57, -34, 23, 20, -52, 5, 47, 18, -29, -40, -11, 51, -58,
        16, 42, -49, -21, 54, 27, -15, -50, 65, 24, -41]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 66
        [-64, 55, 9, -28, -32, 60, -7, -22, -3, 54, -51, 11, 40, 29, -18, -47, -5, 52, -20, -23,
        34, 57, -37, 6, 31, 25, -56, 12, 44, -45, -14, 59, -26, -33, 38, 8, -46, 63, 58, -16,
        -42, 49, 21, 2, -19, 17, 36, -53, 10, 43, 39, -4, -35, -66, -27, 30, 13, -48, -61, 62,
        -1, -15, -50, 65, 24, -41, 0, 41, -24, -65, 50, 15, 1, -62, 61, 48, -13, -30, 27, 66,
        35, 4, -39, -43, -10, 53, -36, -17, 19, -2, -21, -49, 42, 16, -58, -63, 46, -8, -38, 33,
        26, -59, 14, 45, -44, -12, 56, -25, -31, -6, 37, -57, -34, 23, 20, -52, 5, 47, 18, -29,
        -40, -11, 51, -54, 3, 22, 7, -60, 32, 28, -9, -55, 64]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 67
        [-41, 24, 65, 41, -24, -65, 50, 15, -2, -17, -36, 53, -10, -43, -39, 4, 3, -22, 7, 60,
        32, -28, -9, 55, 64, -63, -1, 62, -61, -48, 13, 30, -27, -66, -35, 49, 42, -16, -58, -51,
        40, 11, -29, 18, 47, 5, -52, 20, 23, -34, -57, 37, -6, -31, -25, 56, -12, -44, -19, 45,
        -14, -59, -26, 33, 38, -8, -46, -21, 67, 54, 0, -54, -67, 21, 46, 8, -38, -33, 26, 59,
        14, -45, 19, 44, 12, -56, 25, 31, 6, -37, 57, 34, -23, -20, 52, -5, -47, -18, 29, -11,
        -40, 51, 58, 16, -42, -49, 35, 66, 27, -30, -13, 48, 61, -62, 1, 63, -64, -55, 9, 28,
        -32, -60, -7, 22, -3, -4, 39, 43, 10, -53, 36, 17, 2, -15, -50]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 68
        [41, 63, 22, -41, -63, -22, 21, 46, 8, -38, -33, 26, 59, 14, -45, -44, 12, 56, -55, -9,
        28, 32, -60, 27, -3, -4, 64, 68, 13, -48, -61, 62, -1, -15, 54, -39, -50, 25, 42, -16,
        -58, -7, 51, 40, -11, -29, -18, 47, -5, -52, -20, 23, 34, -57, -37, -6, 31, -35, -66, 65,
        49, -30, -19, -2, 17, -36, -53, -10, 43, 24, -67, 0, 67, -24, -43, 10, 53, 36, -17, 2,
        19, 30, -49, -65, 66, 35, -31, 6, 37, 57, -34, -23, 20, 52, 5, -47, 18, 29, 11, -40,
        -51, 7, 58, 16, -42, -25, 50, 39, -54, 15, 1, -62, 61, 48, -13, -68, -64, 4, 3, -27,
        60, -32, -28, 9, 55, -56, -12, 44, 45, -14, -59, -26, 33, 38, -8, -46, -21]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 69
        [39, 4, -64, -68, -13, 48, 61, -62, 1, 15, 50, -65, 18, 47, 22, -69, 29, 40, 11, -63,
        52, 20, -23, -34, 57, 37, 6, -31, 35, 66, 27, -30, 8, 38, -60, -32, 28, 49, 21, 2,
        -19, 17, 36, -53, 10, 43, -24, -67, 25, 42, -16, -58, -51, 54, -3, -7, 26, 33, -59, -14,
        45, 44, -12, -56, 55, 9, -46, 5, 41, 0, -41, -5, 46, -9, -55, 56, 12, -44, -45, 14,
        59, -33, -26, 7, 3, -54, 51, 58, 16, -42, -25, 67, 24, -43, -10, 53, -36, -17, 19, -2,
        -21, -49, -28, 32, 60, -38, -8, 30, -27, -66, -35, 31, -6, -37, -57, 34, 23, -20, -52, 63,
        -11, -40, -29, 69, -22, -47, -18, 65, -50, -15, -1, 62, -61, -48, 13, 68, 64, -4, -39]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 70
        [41, 44, 3, -65, -68, 12, 56, -31, -36, 67, -7, -60, -53, 17, 70, 57, -22, -35, 50, -15,
        -54, -39, 19, -2, -21, -49, 42, 16, -58, 51, -11, -40, -29, 18, 47, 5, -52, 20, 23, -43,
        -6, 37, 69, -10, -24, 34, 45, 14, -59, 26, 33, -38, -8, 46, 25, -66, -27, 30, 13, -48,
        -61, 62, -1, -63, 64, 55, -9, -28, 32, -4, 0, 4, -32, 28, 9, -55, -64, 63, 1, -62,
        61, 48, -13, -30, 27, 66, -25, -46, 8, 38, -33, -26, 59, -14, -45, -34, 24, 10, -69, -37,
        6, 43, -23, -20, 52, -5, -47, -18, 29, 40, 11, -51, 58, -16, -42, 49, 21, 2, -19, 39,
        54, 15, -50, 35, 22, -57, -70, -17, 53, 60, 7, -67, 36, 31, -56, -12, 68, 65, -3, -44,
        -41]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 71
        [68, 3, -71, 46, 25, -66, -27, 30, 8, -38, -33, 26, 59, 14, -45, 19, 44, 12, -56, -31,
        36, 67, 7, -60, 53, 17, -70, 57, 22, -35, 13, 48, -61, -62, -1, 63, 64, -55, -9, 28,
        32, 4, -21, -49, 42, 16, -58, 51, -11, -40, -29, 18, 47, 5, -52, 20, 23, -43, -6, 37,
        69, -10, -24, 34, 65, -50, -15, 54, -39, 2, 41, 0, -41, -2, 39, -54, 15, 50, -65, -34,
        24, 10, -69, -37, 6, 43, -23, -20, 52, -5, -47, -18, 29, 40, 11, -51, 58, -16, -42, 49,
        21, -4, -32, -28, 9, 55, -64, -63, 1, 62, 61, -48, -13, 35, -22, -57, 70, -17, -53, 60,
        -7, -67, -36, 31, 56, -12, -44, -19, 45, -14, -59, -26, 33, 38, -8, -30, 27, 66, -25, -46,
        71, -3, -68]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 72
        [72, 70, 17, -53, -60, -7, 67, -36, -31, 56, 12, -44, 19, 45, 14, -59, 26, 33, -38, -8,
        30, 27, -57, -22, 35, -13, -48, 61, 62, 1, -63, -64, 55, 9, -28, -32, -4, 21, 49, -42,
        -16, 58, -51, -40, 11, 29, 18, -47, 5, 52, 20, -23, -43, 6, 37, -69, -10, 24, 34, -65,
        -50, 15, 54, 39, 2, -41, -66, -25, 46, 71, 3, -68, 0, 68, -3, -71, -46, 25, 66, 41,
        -2, -39, -54, -15, 50, 65, -34, -24, 10, 69, -37, -6, 43, 23, -20, -52, -5, 47, -18, -29,
        -11, 40, 51, -58, 16, 42, -49, -21, 4, 32, 28, -9, -55, 64, 63, -1, -62, -61, 48, 13,
        -35, 22, 57, -27, -30, 8, 38, -33, -26, 59, -14, -45, -19, 44, -12, -56, 31, 36, -67, 7,
        60, 53, -17, -70, -72]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 73
        [34, 13, -47, 24, 71, 46, -25, -66, -41, 2, 39, 19, -44, 12, 56, -31, -36, 67, -7, -60,
        -53, 17, 70, 72, 18, -65, 50, 15, -54, -69, 29, 40, 11, -51, 58, 45, -37, 6, 43, -23,
        -20, 52, -32, 3, 35, 22, -57, -27, 30, 8, -38, -33, 26, 59, 14, -73, 68, 5, -42, 16,
        10, -21, -49, -28, -4, 9, 55, -64, -63, 1, 62, 61, -48, 0, 48, -61, -62, -1, 63, 64,
        -55, -9, 4, 28, 49, 21, -10, -16, 42, -5, -68, 73, -14, -59, -26, 33, 38, -8, -30, 27,
        57, -22, -35, -3, 32, -52, 20, 23, -43, -6, 37, -45, -58, 51, -11, -40, -29, 69, 54, -15,
        -50, 65, -18, -72, -70, -17, 53, 60, 7, -67, 36, 31, -56, -12, 44, -19, -39, -2, 41, 66,
        25, -46, -71, -24, 47, -13, -34]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 74
        [-67, 21, 46, 8, -38, -33, 26, 59, 14, -73, 68, 5, -42, 49, 70, 24, -72, 54, 35, -31,
        6, 25, -66, -27, 30, 13, -48, -61, 62, -1, -15, -50, 65, -18, -47, -22, 69, -29, -40, -11,
        63, 74, 16, -58, 7, 51, 44, -52, -37, 57, 34, -23, 3, 20, 12, -56, -55, 9, 64, 60,
        -19, -2, 17, -36, -53, -10, 43, -28, -71, 39, 32, 4, -45, 41, 0, -41, 45, -4, -32, -39,
        71, 28, -43, 10, 53, 36, -17, 2, 19, -60, -64, -9, 55, 56, -12, -20, -3, 23, -34, -57,
        37, 52, -44, -51, -7, 58, -16, -74, -63, 11, 40, 29, -69, 22, 47, 18, -65, 50, 15, 1,
        -62, 61, 48, -13, -30, 27, 66, -25, -6, 31, -35, -54, 72, -24, -70, -49, 42, -5, -68, 73,
        -14, -59, -26, 33, 38, -8, -46, -21, 67]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 75
        [-74, 65, 69, 4, -9, -55, 64, -16, 1, 62, 61, -48, -13, 30, -8, -38, 33, 26, -59, 14,
        73, 68, -5, -42, 47, 24, -71, 46, 25, -66, 41, 2, -39, 54, -15, -50, -35, 22, 57, -34,
        -23, -3, 20, 52, -63, -19, 44, -12, -32, 75, -43, 6, 37, 45, -58, -51, -11, 40, -29, -56,
        -27, 18, 72, 70, 17, -53, -60, -7, 67, -36, -31, 10, 21, -49, 28, 0, -28, 49, -21, -10,
        31, 36, -67, 7, 60, 53, -17, -70, -72, -18, 27, 56, 29, -40, 11, 51, 58, -45, -37, -6,
        43, -75, 32, 12, -44, 19, 63, -52, -20, 3, 23, 34, -57, -22, 35, 50, 15, -54, 39, -2,
        -41, 66, -25, -46, 71, -24, -47, 42, 5, -68, -73, -14, 59, -26, -33, 38, 8, -30, 13, 48,
        -61, -62, -1, 16, -64, 55, 9, -4, -69, -65, 74]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 76
        [-71, 25, 46, -8, -38, 33, 26, -59, 14, 73, 68, -5, -42, -49, 21, 10, -31, -36, 67, -7,
        -60, -53, 17, 70, 72, 2, -39, -41, 74, 16, -58, 45, 37, 6, -43, 75, -32, -12, 35, -22,
        -57, 34, 23, -20, -52, 24, 76, -44, 3, 27, -30, -13, 48, 61, -62, 1, 63, -64, -55, 9,
        4, -28, -51, -11, 40, -29, -69, 54, 15, -50, -65, -18, 47, -19, -66, -56, 0, 56, 66, 19,
        -47, 18, 65, 50, -15, -54, 69, 29, -40, 11, 51, 28, -4, -9, 55, 64, -63, -1, 62, -61,
        -48, 13, 30, -27, -3, 44, -76, -24, 52, 20, -23, -34, 57, 22, -35, 12, 32, -75, 43, -6,
        -37, -45, 58, -16, -74, 41, 39, -2, -72, -70, -17, 53, 60, 7, -67, 36, 31, -10, -21, 49,
        42, 5, -68, -73, -14, 59, -26, -33, 38, 8, -46, -25, 71]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 77
        [-17, 50, 67, 21, -46, 25, 66, -27, -30, 8, 38, -33, -26, 59, -14, -73, -68, 5, 42, 49,
        -70, -75, 45, 54, -72, 18, 35, 13, -48, -61, 62, -1, -15, 76, -77, -24, 53, -10, -43, -28,
        71, 39, -32, 4, 36, -40, 11, 63, -74, 16, 58, 7, -51, 44, 52, -37, -57, 34, 23, 3,
        -20, 12, 56, -55, -9, 64, -60, -19, 41, -6, -47, -22, 69, -29, 2, 31, 65, 0, -65, -31,
        -2, 29, -69, 22, 47, 6, -41, 19, 60, -64, 9, 55, -56, -12, 20, -3, -23, -34, 57, 37,
        -52, -44, 51, -7, -58, -16, 74, -63, -11, 40, -36, -4, 32, -39, -71, 28, 43, 10, -53, 24,
        77, -76, 15, 1, -62, 61, 48, -13, -35, -18, 72, -54, -45, 75, 70, -49, -42, -5, 68, 73,
        14, -59, 26, 33, -38, -8, 30, 27, -66, -25, 46, -21, -67, -50, 17]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 78
        [-67, 56, 11, -12, -20, -3, 23, -34, -57, 37, 52, -44, -51, 74, -8, -66, -31, 35, 54, -45,
        -36, -7, 65, -18, -72, -40, 38, 33, -26, -59, -14, 73, -68, -5, 63, -58, -16, 42, 49, -70,
        24, 46, -55, 9, 64, 60, -19, -41, -6, 47, -22, -69, -29, -2, 27, -76, -15, 1, 62, 61,
        -48, -13, 30, -17, -21, -4, 32, -39, -71, 28, 43, 10, -53, -78, -25, 75, -50, -77, 0, 77,
        50, -75, 25, 78, 53, -10, -43, -28, 71, 39, -32, 4, 21, 17, -30, 13, 48, -61, -62, -1,
        15, 76, -27, 2, 29, 69, 22, -47, 6, 41, 19, -60, -64, -9, 55, -46, -24, 70, -49, -42,
        16, 58, -63, 5, 68, -73, 14, 59, 26, -33, -38, 40, 72, 18, -65, 7, 36, 45, -54, -35,
        31, 66, 8, -74, 51, 44, -52, -37, 57, 34, -23, 3, 20, 12, -11, -56, 67]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 79
        [-67, 12, 79, 19, -60, -64, -9, 55, -46, -24, 70, -11, -23, -2, 21, -49, -42, 27, -3, -4,
        32, -39, -71, 28, 43, 10, -53, -78, -25, 75, 76, 17, -30, 13, 48, -61, -62, -1, 15, -56,
        41, 6, -47, 22, 69, 29, -50, -16, 34, 77, -20, -57, -37, 52, 44, -51, -74, -8, 66, -31,
        -35, 54, 45, -36, 7, 65, 18, -72, 40, 38, -33, -26, 59, -14, -73, -68, 5, 63, 58, 0,
        -58, -63, -5, 68, 73, 14, -59, 26, 33, -38, -40, 72, -18, -65, -7, 36, -45, -54, 35, 31,
        -66, 8, 74, 51, -44, -52, 37, 57, 20, -77, -34, 16, 50, -29, -69, -22, 47, -6, -41, 56,
        -15, 1, 62, 61, -48, -13, 30, -17, -76, -75, 25, 78, 53, -10, -43, -28, 71, 39, -32, 4,
        3, -27, 42, 49, -21, 2, 23, 11, -70, 24, 46, -55, 9, 64, 60, -19, -79, -12, 67]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 80
        [76, -56, -20, 24, 65, 41, 6, -47, 22, 69, 29, 2, -27, -80, 3, 77, 50, -75, 25, 78,
        53, -10, -43, -28, 71, 39, -32, 4, 36, 45, -54, -35, 31, 66, 8, -74, 51, -7, -58, -63,
        -5, 68, 73, 14, -59, 26, 33, -38, -40, 72, -18, -9, 44, -52, -37, 57, 34, -23, -11, 70,
        49, -42, -55, -17, 30, -13, -48, 61, 62, 1, -15, -16, 64, -60, -19, 79, -12, -67, -21, 46,
        0, -46, 21, 67, 12, -79, 19, 60, -64, 16, 15, -1, -62, -61, 48, 13, -30, 17, 55, 42,
        -49, -70, 11, 23, -34, -57, 37, 52, -44, 9, 18, -72, 40, 38, -33, -26, 59, -14, -73, -68,
        5, 63, 58, 7, -51, 74, -8, -66, -31, 35, 54, -45, -36, -4, 32, -39, -71, 28, 43, 10,
        -53, -78, -25, 75, -50, -77, -3, 80, 27, -2, -29, -69, -22, 47, -6, -41, -65, -24, 20, 56,
        -76]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 81
        [64, 23, -41, 18, 59, 15, -74, 39, 35, -16, -51, 67, 70, 3, -73, 24, 49, -19, -68, 32,
        36, -56, 20, 76, 69, -7, -62, -55, 57, 28, -44, -72, 47, 14, -61, 65, -4, -12, 40, -17,
        -78, -81, 60, -11, -71, 42, 29, -25, -66, 27, 30, 8, -38, -33, 26, 80, 54, -77, -52, 9,
        1, -10, 21, 13, 2, -48, -50, 37, -6, -43, -75, 22, 53, -5, -58, 63, 46, -45, -34, 79,
        -31, 0, 31, -79, 34, 45, -46, -63, 58, 5, -53, -22, 75, 43, 6, -37, 50, 48, -2, -13,
        -21, 10, -1, -9, 52, 77, -54, -80, -26, 33, 38, -8, -30, -27, 66, 25, -29, -42, 71, 11,
        -60, 81, 78, 17, -40, 12, 4, -65, 61, -14, -47, 72, 44, -28, -57, 55, 62, 7, -69, -76,
        -20, 56, -36, -32, 68, 19, -49, -24, 73, -3, -70, -67, 51, 16, -35, -39, 74, -15, -59, -18,
        41, -23, -64]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 82
        [49, -56, 12, 8, -64, -72, 36, -4, -40, 69, -29, -50, -21, 2, 23, 65, 42, -11, -70, -24,
        46, 35, -51, -38, -7, 31, 66, -81, -27, 54, -15, 1, 62, 61, -48, -13, 30, -17, -76, -75,
        25, 78, 53, -10, -43, -28, 71, 39, -32, -55, 18, 9, -44, 52, 37, -57, 20, 77, 74, -16,
        -58, 63, -5, -68, 73, -14, -59, -26, 33, 80, 47, 6, -41, 19, 60, -79, -82, -3, 22, 45,
        -67, -34, 0, 34, 67, -45, -22, 3, 82, 79, -60, -19, 41, -6, -47, -80, -33, 26, 59, 14,
        -73, 68, 5, -63, 58, 16, -74, -77, -20, 57, -37, -52, 44, -9, -18, 55, 32, -39, -71, 28,
        43, 10, -53, -78, -25, 75, 76, 17, -30, 13, 48, -61, -62, -1, 15, -54, 27, 81, -66, -31,
        7, 38, 51, -35, -46, 24, 70, 11, -42, -65, -23, -2, 21, 50, 29, -69, 40, 4, -36, 72,
        64, -8, -12, 56, -49]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 83
        [71, 14, -57, -27, 30, 77, 38, -39, -74, 29, 4, -25, 34, 59, -18, -41, -23, 64, 15, -79,
        42, 37, 6, -31, 35, 66, -8, -10, 33, -26, -80, -54, 47, 7, -40, -12, 52, -51, -16, 67,
        -70, 3, 73, 24, -49, -19, 68, 32, -36, 9, 45, 56, -13, -69, -20, 1, 82, -83, 21, 62,
        -55, -43, 72, 28, -44, -65, 46, 63, -58, -5, 53, 22, -75, 50, 48, -2, -11, 76, -60, -81,
        78, -17, -61, 0, 61, 17, -78, 81, 60, -76, 11, 2, -48, -50, 75, -22, -53, 5, 58, -63,
        -46, 65, 44, -28, -72, 43, 55, -62, -21, 83, -82, -1, 20, 69, 13, -56, -45, -9, 36, -32,
        -68, 19, 49, -24, -73, -3, 70, -67, 16, 51, -52, 12, 40, -7, -47, 54, 80, 26, -33, 10,
        8, -66, -35, 31, -6, -37, -42, 79, -15, -64, 23, 41, 18, -59, -34, 25, -4, -29, 74, 39,
        -38, -77, -30, 27, 57, -14, -71]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 84
        [68, 32, -36, -45, 46, 63, -58, -5, 53, 22, -31, 10, 41, -23, -64, 15, 79, 42, -37, 6,
        43, 55, -62, -21, 83, -82, -1, 20, 69, 49, -24, -73, -3, 70, -67, -51, 16, 35, -39, -74,
        29, 4, -25, 34, 59, -18, -77, -75, 50, 48, -2, -13, 84, -71, -33, 38, 8, -30, 27, 57,
        28, -44, -72, 47, 14, -61, -9, 52, 12, -40, 17, 78, 81, -60, -76, -11, 65, -54, -80, -26,
        7, 19, -66, 56, 0, -56, 66, -19, -7, 26, 80, 54, -65, 11, 76, 60, -81, -78, -17, 40,
        -12, -52, 9, 61, -14, -47, 72, 44, -28, -57, -27, 30, -8, -38, 33, 71, -84, 13, 2, -48,
        -50, 75, 77, 18, -59, -34, 25, -4, -29, 74, 39, -35, -16, 51, 67, -70, 3, 73, 24, -49,
        -69, -20, 1, 82, -83, 21, 62, -55, -43, -6, 37, -42, -79, -15, 64, 23, -41, -10, 31, -22,
        -53, 5, 58, -63, -46, 45, 36, -32, -68]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 85
        [65, 61, 14, -47, -72, 44, 28, -57, 27, 30, -13, -56, 45, -9, -54, -80, -26, 7, 19, -66,
        -85, 4, 33, 29, -74, -39, 38, -8, -46, -63, 58, 5, -53, -22, 31, -10, -41, 23, 64, -15,
        -79, -42, 37, -6, -43, -55, 62, 21, -83, 82, 1, -20, -69, -49, 24, 73, 3, -70, 67, -16,
        -51, 52, -12, -40, -17, 78, -81, -60, 76, -11, -2, 48, 50, -75, -77, -18, 59, -25, -84, -68,
        32, 36, -35, -71, 34, 0, -34, 71, 35, -36, -32, 68, 84, 25, -59, 18, 77, 75, -50, -48,
        2, 11, -76, 60, 81, -78, 17, 40, 12, -52, 51, 16, -67, 70, -3, -73, -24, 49, 69, 20,
        -1, -82, 83, -21, -62, 55, 43, 6, -37, 42, 79, 15, -64, -23, 41, 10, -31, 22, 53, -5,
        -58, 63, 46, 8, -38, 39, 74, -29, -33, -4, 85, 66, -19, -7, 26, 80, 54, 9, -45, 56,
        13, -30, -27, 57, -28, -44, 72, 47, -14, -61, -65]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 86
        [82, 71, -11, -82, -71, 11, 60, 81, -78, 17, 5, -58, 80, -22, -31, -10, 41, 23, -64, -15,
        49, -24, -73, -3, 70, -67, 16, 51, -52, 12, 7, -34, 27, 61, 14, -47, -72, 44, 28, -57,
        -55, 62, 21, -83, -30, 53, 26, -79, -42, 37, -6, -43, -77, 18, 59, 25, -84, 68, -9, -45,
        -56, 13, 69, 20, -1, -19, 66, 85, -4, -33, -29, 74, 39, -35, -86, -32, 54, 65, -46, 8,
        38, -75, -50, 48, 2, -63, 0, 63, -2, -48, 50, 75, -38, -8, 46, -65, -54, 32, 86, 35,
        -39, -74, 29, 33, 4, -85, -66, 19, 1, -20, -69, -13, 56, 45, 9, -68, 84, -25, -59, -18,
        77, 43, 6, -37, 42, 79, -26, -53, 30, 83, -21, -62, 55, 57, -28, -44, 72, 47, -14, -61,
        -27, 34, -7, -12, 52, -51, -16, 67, -70, 3, 73, 24, -49, 15, 64, -23, -41, 10, 31, 22,
        -80, 58, -5, -17, 78, -81, -60, 76, 40, -36, -76, -40, 36]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 87
        [47, 11, -36, 9, 52, -61, -86, -25, 34, 32, -72, -44, 28, 57, 27, -30, -77, 8, 4, -12,
        -55, -62, 21, 83, 82, -1, -20, 69, -49, -24, 73, -3, -70, -67, 51, 16, -35, -39, 74, 29,
        -33, -50, 48, 2, -13, -7, 38, -40, -78, 81, 60, -76, -53, 18, 71, -45, -26, 19, 66, -85,
        -59, 84, 68, -87, -56, 80, 54, -65, -46, 63, 58, -5, -17, -14, 31, 10, -41, -23, 64, 15,
        -79, 42, 37, 6, -43, 75, 22, 0, -22, -75, 43, -6, -37, -42, 79, -15, -64, 23, 41, -10,
        -31, 14, 17, 5, -58, -63, 46, 65, -54, -80, 56, 87, -68, -84, 59, 85, -66, -19, 26, 45,
        -71, -18, 53, 76, -60, -81, 78, 40, -38, 7, 13, -2, -48, 50, 33, -29, -74, 39, 35, -16,
        -51, 67, 70, 3, -73, 24, 49, -69, 20, 1, -82, -83, -21, 62, 55, 12, -4, -8, 77, 30,
        -27, -57, -28, 44, 72, -32, -34, 25, 86, 61, -52, -9, 36, -11, -47]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 88
        [-26, -40, 66, 19, -85, 36, 9, -45, 56, 68, -88, -61, 14, 47, -72, -44, 28, 57, 27, -30,
        8, 38, -33, -71, 84, -13, -2, 48, 50, -75, -77, -18, 59, 34, -25, 4, 29, -74, -39, 35,
        86, 32, -54, -65, -11, 76, -60, -81, 78, -17, -46, 63, 58, -5, -53, 22, 31, 10, -41, -23,
        64, 15, -79, 42, 37, 6, -43, 55, 62, -21, -83, -82, 1, 20, -69, 49, 24, -73, 3, 70,
        67, 16, -51, -52, -12, 7, 87, 80, 0, -80, -87, -7, 12, 52, 51, -16, -67, -70, -3, 73,
        -24, -49, 69, -20, -1, 82, 83, 21, -62, -55, 43, -6, -37, -42, 79, -15, -64, 23, 41, -10,
        -31, -22, 53, 5, -58, -63, 46, 17, -78, 81, 60, -76, 11, 65, 54, -32, -86, -35, 39, 74,
        -29, -4, 25, -34, -59, 18, 77, 75, -50, -48, 2, 13, -84, 71, 33, -38, -8, 30, -27, -57,
        -28, 44, 72, -47, -14, 61, 88, -68, -56, 45, -9, -36, 85, -19, -66, 40, 26]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 89
        [72, 89, 10, -79, -8, 87, 11, -76, 60, 81, -78, 17, 5, -58, -63, 46, 65, -54, -80, 56,
        55, -9, -4, 13, 42, 32, -74, 29, 45, -26, -71, -15, 86, 57, 7, -50, 48, 2, -35, -37,
        6, 43, 75, -22, -53, 84, 44, -40, -31, 33, 64, 28, -36, -85, -19, 66, -27, -39, 38, 77,
        30, -47, 14, 61, -88, -68, -12, 23, 52, -51, -16, 67, -70, 3, 73, 24, -49, -69, -20, 1,
        82, -83, -62, 21, 41, 18, -59, 25, 34, 0, -34, -25, 59, -18, -41, -21, 62, 83, -82, -1,
        20, 69, 49, -24, -73, -3, 70, -67, 16, 51, -52, -23, 12, 68, 88, -61, -14, 47, -30, -77,
        -38, 39, 27, -66, 19, 85, 36, -28, -64, -33, 31, 40, -44, -84, 53, 22, -75, -43, -6, 37,
        35, -2, -48, 50, -7, -57, -86, 15, 71, 26, -45, -29, 74, -32, -42, -13, 4, 9, -55, -56,
        80, 54, -65, -46, 63, 58, -5, -17, 78, -81, -60, 76, -11, -87, 8, 79, -10, -89, -72]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 90
        [11, 67, -70, 3, 73, 24, -49, -69, -20, 1, 82, -83, -62, 21, 41, 10, -31, 22, 53, 18,
        -71, -45, 26, 19, -66, -85, 59, 84, -68, -87, 56, 80, -54, -47, 7, 40, 57, -27, -30, 13,
        14, -75, -89, 38, 51, 16, -35, -39, 74, 29, -33, -50, 48, 2, -88, -90, -23, 76, -60, -81,
        78, -17, -5, 58, 63, -46, -65, 44, 28, -72, 32, 34, -25, -86, -61, 52, 9, -36, -64, -15,
        79, -42, -37, -6, 43, -55, 12, 4, -8, -77, 0, 77, 8, -4, -12, 55, -43, 6, 37, 42,
        -79, 15, 64, 36, -9, -52, 61, 86, 25, -34, -32, 72, -28, -44, 65, 46, -63, -58, 5, 17,
        -78, 81, 60, -76, 23, 90, 88, -2, -48, 50, 33, -29, -74, 39, 35, -16, -51, -38, 89, 75,
        -14, -13, 30, 27, -57, -40, -7, 47, 54, -80, -56, 87, 68, -84, -59, 85, 66, -19, -26, 45,
        71, -18, -53, -22, 31, -10, -41, -21, 62, 83, -82, -1, 20, 69, 49, -24, -73, -3, 70, -67,
        -11]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 91
        [11, 67, -70, 3, 73, 24, -49, -69, -20, 1, 82, -83, -62, 21, 41, 10, -31, 22, 53, 18,
        -71, -45, 26, 19, -66, -85, 59, 84, -68, -87, 56, 80, -54, -47, 7, 40, 57, -27, -30, 77,
        8, -4, -12, 55, -43, 6, 37, 42, -79, 15, 64, 36, -9, -52, 61, 86, 25, -34, -32, 72,
        -28, -44, 65, 46, -63, -58, 5, 17, -78, 81, 60, -76, 23, 90, 88, -2, -48, 50, 33, -29,
        -74, 39, 35, -16, -91, -75, -14, 13, 51, 38, -89, 0, 89, -38, -51, -13, 14, 75, 91, 16,
        -35, -39, 74, 29, -33, -50, 48, 2, -88, -90, -23, 76, -60, -81, 78, -17, -5, 58, 63, -46,
        -65, 44, 28, -72, 32, 34, -25, -86, -61, 52, 9, -36, -64, -15, 79, -42, -37, -6, 43, -55,
        12, 4, -8, -77, 30, 27, -57, -40, -7, 47, 54, -80, -56, 87, 68, -84, -59, 85, 66, -19,
        -26, 45, 71, -18, -53, -22, 31, -10, -41, -21, 62, 83, -82, -1, 20, 69, 49, -24, -73, -3,
        70, -67, -11]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 92
        [46, 65, -44, -28, 72, -32, -34, 25, 86, 61, -52, -9, 36, 64, 15, -79, 42, 37, 8, -45,
        -77, -30, 27, 57, -40, 7, 47, -54, -80, 56, 87, -68, -84, 59, 85, -66, -19, 92, -73, -24,
        49, 69, 20, -1, -82, 83, -21, -62, 55, 43, -12, -31, 91, -58, -5, 17, -6, -11, 2, 48,
        -50, -33, 29, 74, -39, -35, 16, 51, 38, -89, 26, 63, 22, -41, -75, 14, 13, -10, -3, 70,
        -88, -78, 81, 60, -76, 23, 90, 67, -4, -71, 18, 53, 0, -53, -18, 71, 4, -67, -90, -23,
        76, -60, -81, 78, 88, -70, 3, 10, -13, -14, 75, 41, -22, -63, -26, 89, -38, -51, -16, 35,
        39, -74, -29, 33, 50, -48, -2, 11, 6, -17, 5, 58, -91, 31, 12, -43, -55, 62, 21, -83,
        82, 1, -20, -69, -49, 24, 73, -92, 19, 66, -85, -59, 84, 68, -87, -56, 80, 54, -47, -7,
        40, -57, -27, 30, 77, 45, -8, -37, -42, 79, -15, -64, -36, 9, 52, -61, -86, -25, 34, 32,
        -72, 28, 44, -65, -46]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 93
        [65, 79, -42, -37, -6, 43, -55, 12, 91, -75, 14, 13, -27, -36, 63, 58, -5, -53, 22, 31,
        10, -41, 21, 62, -83, -82, 1, 20, -69, 49, 24, -73, 3, 70, 67, -51, -16, 35, 39, -74,
        -29, 33, 50, -48, -2, 88, 90, 23, -76, 60, 81, -78, 17, 11, -46, -57, 40, -7, -47, 54,
        80, -56, -87, 68, 84, -59, -85, 66, 19, -26, -45, 71, 18, -89, 93, -4, -44, -72, 32, 34,
        -25, -86, -61, -9, 52, 77, 15, -92, 64, 28, -30, 8, 38, 0, -38, -8, 30, -28, -64, 92,
        -15, -77, -52, 9, 61, 86, 25, -34, -32, 72, 44, 4, -93, 89, -18, -71, 45, 26, -19, -66,
        85, 59, -84, -68, 87, 56, -80, -54, 47, 7, -40, 57, 46, -11, -17, 78, -81, -60, 76, -23,
        -90, -88, 2, 48, -50, -33, 29, 74, -39, -35, 16, 51, -67, -70, -3, 73, -24, -49, 69, -20,
        -1, 82, 83, -62, -21, 41, -10, -31, -22, 53, 5, -58, -63, 36, 27, -13, -14, 75, -91, -12,
        55, -43, 6, 37, 42, -79, -65]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 94
        [-69, 49, 24, -73, 3, 70, 67, -51, -16, 12, 88, 76, -60, -81, -27, 28, -1, -2, 35, 78,
        -17, -11, 90, -79, 15, 64, 36, -9, -52, 61, 86, 25, -34, -32, 72, 20, -92, -40, 43, 6,
        -37, 57, 94, -91, -75, -14, 13, 55, 48, -7, -26, 45, 71, -18, -89, -93, -4, 44, 23, -42,
        -8, 50, -33, -29, 74, 39, -38, -77, -30, 47, 19, -66, -85, 59, 84, -68, -87, 56, 80, -54,
        -65, 46, 63, -58, -5, 53, 22, -31, 10, 41, 21, -62, -83, 82, 0, -82, 83, 62, -21, -41,
        -10, 31, -22, -53, 5, 58, -63, -46, 65, 54, -80, -56, 87, 68, -84, -59, 85, 66, -19, -47,
        30, 77, 38, -39, -74, 29, 33, -50, 8, 42, -23, -44, 4, 93, 89, 18, -71, -45, 26, 7,
        -48, -55, -13, 14, 75, 91, -94, -57, 37, -6, -43, 40, 92, -20, -72, 32, 34, -25, -86, -61,
        52, 9, -36, -64, -15, 79, -90, 11, 17, -78, -35, 2, 1, -28, 27, 81, 60, -76, -88, -12,
        16, 51, -67, -70, -3, 73, -24, -49, 69]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 95
        [59, 26, -85, 36, 9, -52, -61, 86, -25, -34, 32, 72, -44, 4, 93, 89, 18, -71, -95, 94,
        -15, -79, -42, 37, -6, -43, -55, -12, 91, 75, 14, -13, -30, -8, 38, -45, -62, -21, 83, -82,
        -1, 20, 69, 49, -24, -73, -3, 70, -67, -51, 16, 35, -39, -74, 29, 33, -50, -48, 2, 88,
        -90, 23, 76, 60, -81, -78, -17, 11, 28, -64, -92, -19, 66, -47, 7, 40, 57, -27, -84, 68,
        87, -56, -80, 54, 65, -46, -63, 58, 5, -53, -22, 31, -10, -41, 77, 0, -77, 41, 10, -31,
        22, 53, -5, -58, 63, 46, -65, -54, 80, 56, -87, -68, 84, 27, -57, -40, -7, 47, -66, 19,
        92, 64, -28, -11, 17, 78, 81, -60, -76, -23, 90, -88, -2, 48, 50, -33, -29, 74, 39, -35,
        -16, 51, 67, -70, 3, 73, 24, -49, -69, -20, 1, 82, -83, 21, 62, 45, -38, 8, 30, 13,
        -14, -75, -91, 12, 55, 43, 6, -37, 42, 79, 15, -94, 95, 71, -18, -89, -93, -4, 44, -72,
        -32, 34, 25, -86, 61, 52, -9, -36, 85, -26, -59]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 96
        [86, 85, -66, -19, 92, -73, -24, 49, 69, 20, -1, -82, 83, 62, -21, -41, -10, 51, 91, 38,
        -8, -30, 27, 57, -50, -75, -22, 53, 5, -58, -63, 46, 17, -78, 81, 60, -76, 11, 65, 96,
        28, -3, -40, -13, 36, 64, -16, -35, 39, 74, -29, -45, 26, 7, -48, 80, -33, -47, -14, 61,
        9, -52, -77, 54, 23, -2, -88, 90, 67, 12, -55, 43, -6, -37, -42, 79, -15, -94, -95, 71,
        18, -89, 93, -4, -44, -72, 32, 34, -25, -59, 84, 68, -87, -56, 31, 70, 0, -70, -31, 56,
        87, -68, -84, 59, 25, -34, -32, 72, 44, 4, -93, 89, -18, -71, 95, 94, 15, -79, 42, 37,
        6, -43, 55, -12, -67, -90, 88, 2, -23, -54, 77, 52, -9, -61, 14, 47, 33, -80, 48, -7,
        -26, 45, 29, -74, -39, 35, 16, -64, -36, 13, 40, 3, -28, -96, -65, -11, 76, -60, -81, 78,
        -17, -46, 63, 58, -5, -53, 22, 75, 50, -57, -27, 30, 8, -38, -91, -51, 10, 41, 21, -62,
        -83, 82, 1, -20, -69, -49, 24, 73, -92, 19, 66, -85, -86]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 97
        [80, 79, 12, -67, 90, -23, -34, 57, 70, -8, -30, 63, -27, 2, 25, 77, 52, -9, -61, 14,
        47, -72, -44, 40, 96, -58, 5, 53, -22, -75, 97, 4, -93, 89, -18, -71, 95, 94, 15, -16,
        -48, 13, 68, 84, -59, -85, 66, 19, -92, 73, 24, -49, -69, -20, 1, 82, -83, -62, 21, 41,
        10, -51, -91, -38, 33, -7, -26, 45, 29, -74, -39, 35, 86, 32, -54, -65, -11, 76, -60, -81,
        78, -17, -46, 88, -42, -43, -6, 37, -50, -87, 56, 31, 3, -28, 64, -36, -55, 0, 55, 36,
        -64, 28, -3, -31, -56, 87, 50, -37, 6, 43, 42, -88, 46, 17, -78, 81, 60, -76, 11, 65,
        54, -32, -86, -35, 39, 74, -29, -45, 26, 7, -33, 38, 91, 51, -10, -41, -21, 62, 83, -82,
        -1, 20, 69, 49, -24, -73, 92, -19, -66, 85, 59, -84, -68, -13, 48, 16, -15, -94, -95, 71,
        18, -89, 93, -4, -97, 75, 22, -53, -5, 58, -96, -40, 44, 72, -47, -14, 61, 9, -52, -77,
        -25, -2, 27, -63, 30, 8, -70, -57, 34, 23, -90, 67, -12, -79, -80]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 98
        [40, -94, 37, 42, -79, 15, 64, 36, -13, -30, -8, 38, 91, 51, -10, -41, -21, 62, 83, -82,
        -1, 20, 69, 16, -85, -66, 19, 92, 73, -24, -97, 70, 27, -81, 60, 76, 11, -65, 96, -28,
        -3, 31, -56, -87, 68, 84, -59, -25, 34, 32, -72, -44, -4, 93, -89, 18, 71, -45, -26, 7,
        48, 80, 33, -47, 14, 61, -9, -52, 77, 54, -23, -2, 88, 90, -67, 12, 55, 43, 6, -49,
        98, 95, -78, -17, 46, 63, -58, -5, 53, 22, -75, 50, 57, -86, -35, 39, 74, -29, 0, 29,
        -74, -39, 35, 86, -57, -50, 75, -22, -53, 5, 58, -63, -46, 17, 78, -95, -98, 49, -6, -43,
        -55, -12, 67, -90, -88, 2, 23, -54, -77, 52, 9, -61, -14, 47, -33, -80, -48, -7, 26, 45,
        -71, -18, 89, -93, 4, 44, 72, -32, -34, 25, 59, -84, -68, 87, 56, -31, 3, 28, -96, 65,
        -11, -76, -60, 81, -27, -70, 97, 24, -73, -92, -19, 66, 85, -16, -69, -20, 1, 82, -83, -62,
        21, 41, 10, -51, -91, -38, 8, 30, 13, -36, -64, -15, 79, -42, -37, 94, -40]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 99
        [-98, 97, 75, -22, -53, 5, 58, -63, -46, 17, 78, 81, -60, -76, -11, 65, -54, -32, 86, -35,
        -39, 74, 29, -45, -26, 7, 33, 38, -91, 51, 10, -41, 21, 62, -83, -82, 1, 20, -69, 49,
        24, -73, -92, -19, 66, 85, -59, -84, 68, 87, -56, -31, -3, 28, 96, 80, -50, -30, 8, 70,
        -57, -34, 23, 90, 67, 12, -55, 43, -6, -37, -42, 79, -15, -94, -95, 71, 18, -89, 93, -4,
        -44, -72, 47, 14, -61, -88, -27, -2, 25, -77, 52, 9, -36, -13, 40, 48, -64, 16, 99, 0,
        -99, -16, 64, -48, -40, 13, 36, -9, -52, 77, -25, 2, 27, 88, 61, -14, -47, 72, 44, 4,
        -93, 89, -18, -71, 95, 94, 15, -79, 42, 37, 6, -43, 55, -12, -67, -90, -23, 34, 57, -70,
        -8, 30, 50, -80, -96, -28, 3, 31, 56, -87, -68, 84, 59, -85, -66, 19, 92, 73, -24, -49,
        69, -20, -1, 82, 83, -62, -21, 41, -10, -51, 91, -38, -33, -7, 26, 45, -29, -74, 39, 35,
        -86, 32, 54, -65, 11, 76, 60, -81, -78, -17, 46, 63, -58, -5, 53, 22, -75, -97, 98]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 100
        [-98, 97, -24, -73, 92, -19, -66, -27, 93, 34, -59, 25, 84, 68, -87, -56, 31, 70, -69, -100,
        -36, 64, 16, -3, -13, 30, -8, -38, 91, -51, -10, 41, -21, -62, 83, 82, -1, -20, -99, 26,
        45, -29, -74, 39, 35, -86, -57, -7, 50, -75, 22, 53, -5, -58, 63, 46, -17, -78, -81, 60,
        76, 11, -65, 96, -28, -33, 85, 32, -80, 48, -4, -44, -72, 47, 14, -61, -9, 52, 77, -54,
        -23, 2, 88, -90, -67, -12, 55, -43, 6, 37, 42, -79, 15, 94, 95, -71, -18, 89, 49, -40,
        0, 40, -49, -89, 18, 71, -95, -94, -15, 79, -42, -37, -6, 43, -55, 12, 67, 90, -88, -2,
        23, 54, -77, -52, 9, 61, -14, -47, 72, 44, 4, -48, 80, -32, -85, 33, 28, -96, 65, -11,
        -76, -60, 81, 78, 17, -46, -63, 58, 5, -53, -22, 75, -50, 7, 57, 86, -35, -39, 74, 29,
        -45, -26, 99, 20, 1, -82, -83, 62, 21, -41, 10, 51, -91, 38, 8, -30, 13, 3, -16, -64,
        36, 100, 69, -70, -31, 56, 87, -68, -84, -25, 59, -34, -93, 27, 66, 19, -92, 73, 24, -97,
        98]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 101
        [40, 13, -36, 23, 98, 87, -68, -84, 59, 85, -66, -19, 92, -73, -24, 49, 69, 20, -1, -82,
        83, 62, -21, -41, -10, 51, -44, -52, 72, 9, -38, -96, -58, 63, 46, -17, -78, -81, 60, 76,
        11, -65, 54, 32, -86, -91, 67, -12, -55, -57, 28, 64, 16, -35, -39, 74, 29, -45, -26, 99,
        -90, -56, 34, -3, -31, 22, 53, -5, -48, 77, -30, -8, 70, 100, -80, -33, 47, -14, -61, 88,
        -27, 2, 25, 75, 50, 7, -43, 6, 37, 42, -79, 15, 94, 95, -71, -18, 89, -93, 4, 97,
        -101, 0, 101, -97, -4, 93, -89, 18, 71, -95, -94, -15, 79, -42, -37, -6, 43, -7, -50, -75,
        -25, -2, 27, -88, 61, 14, -47, 33, 80, -100, -70, 8, 30, -77, 48, 5, -53, -22, 31, 3,
        -34, 56, 90, -99, 26, 45, -29, -74, 39, 35, -16, -64, -28, 57, 55, 12, -67, 91, 86, -32,
        -54, 65, -11, -76, -60, 81, 78, 17, -46, -63, 58, 96, 38, -9, -72, 52, 44, -51, 10, 41,
        21, -62, -83, 82, 1, -20, -69, -49, 24, 73, -92, 19, 66, -85, -59, 84, 68, -87, -98, -23,
        36, -13, -40]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 102
        [35, -101, 48, 53, 5, -58, -63, 46, 17, -78, 81, 60, -76, 11, 65, 96, 28, -3, -31, -70,
        69, 100, 36, -64, -16, 15, 94, 95, -71, -18, 89, -40, -49, 24, 73, -92, 19, 66, -85, -59,
        84, 68, -87, -56, 80, 54, -77, -52, 9, 61, 86, 25, -34, -32, 72, 44, 4, -93, -97, -22,
        75, -50, -57, 27, 30, 8, -38, 39, 74, -29, -45, 26, 99, 43, -6, -37, -42, 79, -12, -67,
        -90, 88, 2, -23, 51, -10, -41, -21, 62, 83, -82, -1, 20, -91, 98, -7, -55, -102, -47, 14,
        33, 13, 0, -13, -33, -14, 47, 102, 55, 7, -98, 91, -20, 1, 82, -83, -62, 21, 41, 10,
        -51, 23, -2, -88, 90, 67, 12, -79, 42, 37, 6, -43, -99, -26, 45, 29, -74, -39, 38, -8,
        -30, -27, 57, 50, -75, 22, 97, 93, -4, -44, -72, 32, 34, -25, -86, -61, -9, 52, 77, -54,
        -80, 56, 87, -68, -84, 59, 85, -66, -19, 92, -73, -24, 49, 40, -89, 18, 71, -95, -94, -15,
        16, 64, -36, -100, -69, 70, 31, 3, -28, -96, -65, -11, 76, -60, -81, 78, -17, -46, 63, 58,
        -5, -53, -48, 101, -35]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 103
        [62, 83, -82, -1, 20, -99, -26, 45, 29, -74, -103, 90, 13, -68, 84, 59, -85, -66, 19, 92,
        73, -24, -49, 40, 89, -93, 4, 44, 72, 9, -11, -48, -16, 32, 65, -97, -22, 75, -50, -25,
        52, 77, -87, -14, 101, -47, -54, 80, 56, -96, 34, 91, -98, 7, 36, -100, 69, 70, -31, 3,
        28, 57, 27, -30, -88, -64, 102, -35, -67, -12, 55, -43, 6, 37, 42, -79, 15, 94, 95, -71,
        -18, 53, 76, -60, -81, -21, 2, 23, 51, 10, -41, 39, 86, -33, -38, 8, 46, 63, -58, -5,
        17, 78, 61, 0, -61, -78, -17, 5, 58, -63, -46, -8, 38, 33, -86, -39, 41, -10, -51, -23,
        -2, 21, 81, 60, -76, -53, 18, 71, -95, -94, -15, 79, -42, -37, -6, 43, -55, 12, 67, 35,
        -102, 64, 88, 30, -27, -57, -28, -3, 31, -70, -69, 100, -36, -7, 98, -91, -34, 96, -56, -80,
        54, 47, -101, 14, 87, -77, -52, 25, 50, -75, 22, 97, -65, -32, 16, 48, 11, -9, -72, -44,
        -4, 93, -89, -40, 49, 24, -73, -92, -19, 66, 85, -59, -84, 68, -13, -90, 103, 74, -29, -45,
        26, 99, -20, 1, 82, -83, -62]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 104
        [-81, 57, 28, 3, -31, 10, 41, 39, -86, -33, 38, 8, -46, 63, 9, -72, 44, -4, -93, -89,
        -18, 71, 95, -94, 15, 79, 42, -37, 6, 43, 75, -22, -97, 65, 32, -16, -70, -69, 100, -36,
        -7, 98, -91, -34, 96, -62, -55, -12, 67, -35, -102, -64, 88, -30, -27, 21, 76, 23, -60, -83,
        82, 1, -20, 99, 26, -45, -29, 74, 103, -90, -13, 68, -84, -59, 85, 66, -19, -92, -73, 24,
        49, 2, -51, -53, 58, -5, -17, 78, -61, 11, 50, -25, -52, 77, 87, -14, -101, -47, 54, 80,
        -56, -48, 104, 40, 0, -40, -104, 48, 56, -80, -54, 47, 101, 14, -87, -77, 52, 25, -50, -11,
        61, -78, 17, 5, -58, 53, 51, -2, -49, -24, 73, 92, 19, -66, -85, 59, 84, -68, 13, 90,
        -103, -74, 29, 45, -26, -99, 20, -1, -82, 83, 60, -23, -76, -21, 27, 30, -88, 64, 102, 35,
        -67, 12, 55, 62, -96, 34, 91, -98, 7, 36, -100, 69, 70, 16, -32, -65, 97, 22, -75, -43,
        -6, 37, -42, -79, -15, 94, -95, -71, 18, 89, 93, 4, -44, 72, -9, -63, 46, -8, -38, 33,
        86, -39, -41, -10, 31, -3, -28, -57, 81]
        (by decide +kernel) (by decide +kernel)
  · exact certified_word 105
        [8, 51, -104, 48, 56, -80, -54, 47, 101, 14, -87, -77, 52, 25, -50, -75, -22, 97, 65, -32,
        -16, 30, 81, -27, -28, 55, -12, -67, 57, 10, -88, 64, 102, 35, -23, -72, -9, 38, 96, 58,
        -63, -46, 17, 78, 61, -105, 44, -4, -93, -89, 40, 49, -24, -73, 92, -19, -66, 85, 59, -84,
        -68, -13, 90, 103, -74, -29, 45, 26, -99, 43, 6, -37, 42, 79, 15, -94, 95, 71, -18, -53,
        76, 60, 11, -34, 3, 31, 70, -69, -100, -36, 7, 98, 91, 20, 1, -82, -83, 62, 21, -41,
        -2, 39, 86, -33, -5, 0, 5, 33, -86, -39, 2, 41, -21, -62, 83, 82, -1, -20, -91, -98,
        -7, 36, 100, 69, -70, -31, -3, 34, -11, -60, -76, 53, 18, -71, -95, 94, -15, -79, -42, 37,
        -6, -43, 99, -26, -45, 29, 74, -103, -90, 13, 68, 84, -59, -85, 66, 19, -92, 73, 24, -49,
        -40, 89, 93, 4, -44, 105, -61, -78, -17, 46, 63, -58, -96, -38, 9, 72, 23, -35, -102, -64,
        88, -10, -57, 67, 12, -55, 28, 27, -81, -30, 16, 32, -65, -97, 22, 75, 50, -25, -52, 77,
        87, -14, -101, -47, 54, 80, -56, -48, 104, -51, -8]
        (by decide +kernel) (by decide +kernel)

theorem main : H1 → H2 → type_of% @OMA.S_mo_514678.main := by
  intro order liftSigns n
  by_cases small : n ≤ 105
  · exact finite_cases n small
  · exact large_case order liftSigns n (by omega)

end OMA.R_mo_514678_R2
