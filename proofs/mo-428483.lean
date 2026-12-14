import OMAStatements.S_mo_428483

namespace OMA.S_mo_428483.Proof

open OMA.S_mo_428483

/-! ## Basic Ring, Algebra, and Finite Sum Lemmas -/

private theorem add_zero {K : Type} (R : CommRingWithHalf K) (a : K) :
    R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem neg_add {K : Type} (R : CommRingWithHalf K) (a : K) :
    R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem mul_one {K : Type} (R : CommRingWithHalf K) (a : K) :
    R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem right_distrib {K : Type} (R : CommRingWithHalf K) (a b c : K) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem add_left_cancel {K : Type} (R : CommRingWithHalf K) {a b c : K}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, neg_add R, R.zero_add, R.zero_add] at h1
  exact h1

private theorem mul_zero {K : Type} (R : CommRingWithHalf K) (a : K) :
    R.mul a R.zero = R.zero := by
  apply add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, add_zero R]

private theorem zero_mul {K : Type} (R : CommRingWithHalf K) (a : K) :
    R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero R]

private theorem neg_eq_of_add_eq_zero {K : Type} (R : CommRingWithHalf K) {a b : K}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply add_left_cancel R (a := a)
  rw [h, R.add_neg]

private theorem neg_neg {K : Type} (R : CommRingWithHalf K) (a : K) :
    R.neg (R.neg a) = a :=
  (neg_eq_of_add_eq_zero R (neg_add R a)).symm

private theorem neg_zero {K : Type} (R : CommRingWithHalf K) :
    R.neg R.zero = R.zero :=
  (neg_eq_of_add_eq_zero R (R.zero_add R.zero)).symm

private theorem neg_add_rev {K : Type} (R : CommRingWithHalf K) (a b : K) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply neg_eq_of_add_eq_zero R
  rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc (R.neg a),
    R.add_neg, add_zero R, R.add_neg]

private theorem mul_neg {K : Type} (R : CommRingWithHalf K) (a b : K) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply neg_eq_of_add_eq_zero R
  rw [← R.left_distrib, R.add_neg, mul_zero R]

private theorem neg_mul {K : Type} (R : CommRingWithHalf K) (a b : K) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, mul_neg R, R.mul_comm]

private theorem half_add_half_mul {K : Type} (R : CommRingWithHalf K) (a : K) :
    R.add (R.mul R.half a) (R.mul R.half a) = a := by
  have h1 : R.add (R.mul R.half a) (R.mul R.half a) =
      R.mul (R.mul (R.add R.one R.one) R.half) a := by
    rw [right_distrib R, R.one_mul, right_distrib R]
  rw [h1, R.two_mul_half, R.one_mul]

private theorem eq_of_add_neg_eq_zero {K : Type} (R : CommRingWithHalf K) {a b : K}
    (h : R.add a (R.neg b) = R.zero) : a = b := by
  have h1 := congrArg (fun z => R.add z b) h
  rw [R.add_assoc, neg_add R, add_zero R, R.zero_add] at h1
  exact h1

private theorem finSum_congr {K : Type} (R : CommRingWithHalf K) {n : Nat}
    {f g : Fin n → K} (h : ∀ i, f i = g i) : finSum R f = finSum R g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSum_zero {K : Type} (R : CommRingWithHalf K) (n : Nat) :
    finSum R (fun _ : Fin n => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, R.zero_add]

private theorem finSum_add {K : Type} (R : CommRingWithHalf K) {n : Nat}
    (f g : Fin n → K) :
    finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g) := by
  induction n with
  | zero => simp only [finSum, R.zero_add]
  | succ n ih =>
    simp only [finSum, ih]
    rw [R.add_assoc, R.add_assoc]
    apply congrArg (R.add _)
    rw [← R.add_assoc, R.add_comm (finSum R _) (f (Fin.last n)), R.add_assoc]

private theorem finSum_neg {K : Type} (R : CommRingWithHalf K) {n : Nat}
    (f : Fin n → K) :
    finSum R (fun i => R.neg (f i)) = R.neg (finSum R f) := by
  induction n with
  | zero => simp only [finSum, neg_zero R]
  | succ n ih => simp only [finSum, ih, neg_add_rev R]

private theorem finSum_smul {K : Type} (R : CommRingWithHalf K) {n : Nat}
    (c : K) (f : Fin n → K) :
    finSum R (fun i => R.mul c (f i)) = R.mul c (finSum R f) := by
  induction n with
  | zero => simp only [finSum, mul_zero R]
  | succ n ih => simp only [finSum, ih, R.left_distrib]

private theorem finSum_ite_eq {K : Type} (R : CommRingWithHalf K) {n : Nat}
    (a : Fin n) (c : K) :
    finSum R (fun i : Fin n => if i = a then c else R.zero) = c := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    simp only [finSum]
    by_cases hlast : Fin.last n = a
    · subst hlast
      have hcast : ∀ i : Fin n, i.castSucc ≠ Fin.last n := by
        intro i h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        exact Nat.ne_of_lt i.isLt hv
      rw [finSum_congr R (g := fun _ => R.zero) (fun i => if_neg (hcast i)),
          finSum_zero R, R.zero_add, if_pos rfl]
    · have ha : a.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) (fun h => hlast (Fin.ext h.symm))
      let a' : Fin n := ⟨a.val, ha⟩
      have ha' : a'.castSucc = a := Fin.ext rfl
      have hcast : ∀ i : Fin n, (if i.castSucc = a then c else R.zero) = (if i = a' then c else R.zero) := by
        intro i
        by_cases hi : i = a'
        · subst hi; rw [if_pos ha', if_pos rfl]
        · rw [if_neg (fun h => hi (Fin.ext (by have := congrArg Fin.val h; exact this))), if_neg hi]
      rw [finSum_congr R hcast, ih a', if_neg hlast, add_zero R]

private theorem finSum_comm {K : Type} (R : CommRingWithHalf K) {m n : Nat}
    (f : Fin m → Fin n → K) :
    finSum R (fun i => finSum R (fun j => f i j)) =
      finSum R (fun j => finSum R (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero R n
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add R]

private theorem finSum_split_bool {K : Type} (R : CommRingWithHalf K) {n : Nat}
    (p : Fin n → Bool) (f : Fin n → K) :
    finSum R f =
      R.add (finSum R (fun i => if p i = false then f i else R.zero))
            (finSum R (fun i => if p i = true then f i else R.zero)) := by
  rw [← finSum_add R]
  apply finSum_congr R
  intro i
  cases p i
  · simp [add_zero R]
  · simp [R.zero_add]

/-! ## Part 1: Universal Priddy Duality and Automatic Degree-3 Centrality -/

private theorem tensorPair_zero_left {K : Type} (R : CommRingWithHalf K) {d : Nat}
    (N : Fin d → Fin d → K) : tensorPair R (matZero R d) N = R.zero := by
  unfold tensorPair matZero
  rw [finSum_congr R (g := fun _ => R.zero)]
  · exact finSum_zero R d
  · intro i
    rw [finSum_congr R (g := fun _ => R.zero) (fun j => zero_mul R (N i j))]
    exact finSum_zero R d

private theorem tensorPair_add_left {K : Type} (R : CommRingWithHalf K) {d : Nat}
    (M1 M2 N : Fin d → Fin d → K) :
    tensorPair R (matAdd R M1 M2) N = R.add (tensorPair R M1 N) (tensorPair R M2 N) := by
  unfold tensorPair matAdd
  rw [← finSum_add R]
  apply finSum_congr R
  intro i
  rw [← finSum_add R]
  apply finSum_congr R
  intro j
  exact right_distrib R (M1 i j) (M2 i j) (N i j)

private theorem tensorPair_smul_left {K : Type} (R : CommRingWithHalf K) {d : Nat}
    (c : K) (M N : Fin d → Fin d → K) :
    tensorPair R (matSmul R c M) N = R.mul c (tensorPair R M N) := by
  unfold tensorPair matSmul
  rw [← finSum_smul R]
  apply finSum_congr R
  intro i
  rw [← finSum_smul R]
  apply finSum_congr R
  intro j
  exact R.mul_assoc c (M i j) (N i j)

private theorem tensorPair_elemMat {K : Type} (R : CommRingWithHalf K) {d : Nat}
    (a b : Fin d) (N : Fin d → Fin d → K) :
    tensorPair R (elemMat R a b) N = N a b := by
  unfold tensorPair elemMat
  have h1 : ∀ i : Fin d,
      finSum R (fun j => R.mul (if i = a ∧ j = b then R.one else R.zero) (N i j)) =
      if i = a then N a b else R.zero := by
    intro i
    by_cases hi : i = a
    · subst hi
      rw [if_pos rfl]
      rw [finSum_congr R (g := fun j => if j = b then N i b else R.zero)]
      · exact finSum_ite_eq R b (N i b)
      · intro j
        by_cases hj : j = b
        · subst hj; simp [R.one_mul]
        · simp [hj, zero_mul R]
    · rw [if_neg hi]
      rw [finSum_congr R (g := fun _ => R.zero)]
      · exact finSum_zero R d
      · intro j; simp [hi, zero_mul R]
  rw [finSum_congr R h1, finSum_ite_eq R a (N a b)]

private theorem tensorPair_commGen {K : Type} (R : CommRingWithHalf K) {d : Nat}
    (a b : Fin d) (N : Fin d → Fin d → K) :
    tensorPair R (commGen R a b) N = R.add (N a b) (R.neg (N b a)) := by
  have h : commGen R a b = matAdd R (elemMat R a b) (matSmul R (R.neg R.one) (elemMat R b a)) := by
    funext i j
    simp only [commGen, matAdd, matSmul, neg_mul R, R.one_mul]
  rw [h, tensorPair_add_left, tensorPair_smul_left, tensorPair_elemMat, tensorPair_elemMat,
      neg_mul R, R.one_mul]

private theorem tensorPair_quadGen {K : Type} (R : CommRingWithHalf K) {d : Nat}
    (N : Fin d → Fin d → K) :
    tensorPair R (quadGen R d) N = finSum R (fun i => N i i) := by
  unfold tensorPair quadGen
  apply finSum_congr R
  intro i
  rw [finSum_congr R (g := fun j => if j = i then N i i else R.zero)]
  · exact finSum_ite_eq R i (N i i)
  · intro j
    by_cases h : j = i
    · subst h; simp [R.one_mul]
    · have h' : i ≠ j := fun heq => h heq.symm
      simp [h, h', zero_mul R]

private theorem tensorPair_antiCommGen {K : Type} (R : CommRingWithHalf K) {d : Nat}
    (a b : Fin d) (N : Fin d → Fin d → K) :
    tensorPair R (antiCommGen R a b) N = R.add (N a b) (N b a) := by
  have h : antiCommGen R a b = matAdd R (elemMat R a b) (elemMat R b a) := rfl
  rw [h, tensorPair_add_left, tensorPair_elemMat, tensorPair_elemMat]

private theorem tensorPair_eqSqGen {K : Type} (R : CommRingWithHalf K) {d : Nat}
    (a b : Fin d) (N : Fin d → Fin d → K) :
    tensorPair R (eqSqGen R a b) N = R.add (N a a) (R.neg (N b b)) := by
  have h : eqSqGen R a b = matAdd R (elemMat R a a) (matSmul R (R.neg R.one) (elemMat R b b)) := by
    funext i j
    simp only [eqSqGen, matAdd, matSmul, neg_mul R, R.one_mul]
  rw [h, tensorPair_add_left, tensorPair_smul_left, tensorPair_elemMat, tensorPair_elemMat,
      neg_mul R, R.one_mul]

private def finMatSum {K : Type} (R : CommRingWithHalf K) {d : Nat} :
    {n : Nat} → (Fin n → Fin d → Fin d → K) → Fin d → Fin d → K
  | 0, _ => matZero R d
  | n + 1, f => matAdd R (finMatSum R (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

private theorem finMatSum_apply {K : Type} (R : CommRingWithHalf K) {d n : Nat}
    (f : Fin n → Fin d → Fin d → K) (a b : Fin d) :
    finMatSum R f a b = finSum R (fun i => f i a b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finMatSum, matAdd, finSum]
    rw [ih (fun i => f i.castSucc)]

private theorem cliffordRelSpan_finMatSum {K : Type} (R : CommRingWithHalf K) {d n : Nat}
    (f : Fin n → Fin d → Fin d → K) (hf : ∀ i, CliffordRelSpan R d (f i)) :
    CliffordRelSpan R d (finMatSum R f) := by
  induction n with
  | zero => exact CliffordRelSpan.zero
  | succ n ih => exact CliffordRelSpan.add (ih _ (fun i => hf i.castSucc)) (hf (Fin.last n))

private theorem quadricRelSpan_finMatSum {K : Type} (R : CommRingWithHalf K) {d n : Nat}
    (f : Fin n → Fin d → Fin d → K) (hf : ∀ i, QuadricRelSpan R d (f i)) :
    QuadricRelSpan R d (finMatSum R f) := by
  induction n with
  | zero => exact QuadricRelSpan.zero
  | succ n ih => exact QuadricRelSpan.add (ih _ (fun i => hf i.castSucc)) (hf (Fin.last n))

private theorem cliffordRelSpan_props {K : Type} (R : CommRingWithHalf K) {d : Nat}
    {N : Fin d → Fin d → K} (hN : CliffordRelSpan R d N) :
    (∀ a b : Fin d, N a b = N b a) ∧ finSum R (fun i => N i i) = R.zero := by
  induction hN with
  | zero =>
    exact ⟨fun _ _ => rfl, finSum_zero R d⟩
  | antiComm a b _ =>
    refine ⟨fun i j => ?_, ?_⟩
    · simp only [antiCommGen, elemMat]
      rw [R.add_comm]
      have e1 : (i = b ∧ j = a) ↔ (j = a ∧ i = b) := and_comm
      have e2 : (i = a ∧ j = b) ↔ (j = b ∧ i = a) := and_comm
      simp only [e1, e2]
    · have hzero : ∀ i : Fin d, antiCommGen R a b i i = R.zero := by
        intro i
        simp only [antiCommGen, elemMat]
        have h1 : ¬ (i = a ∧ i = b) := fun ⟨ha, hb⟩ => ‹a ≠ b› (ha.symm.trans hb)
        have h2 : ¬ (i = b ∧ i = a) := fun ⟨hb, ha⟩ => ‹a ≠ b› (ha.symm.trans hb)
        simp [h1, h2, R.zero_add]
      rw [finSum_congr R hzero, finSum_zero R]
  | eqSq a b =>
    refine ⟨fun i j => ?_, ?_⟩
    · simp only [eqSqGen, elemMat]
      by_cases hij : i = j
      · subst hij; rfl
      · have h1 : ¬ (i = a ∧ j = a) := fun ⟨ha, hb⟩ => hij (ha.trans hb.symm)
        have h2 : ¬ (i = b ∧ j = b) := fun ⟨ha, hb⟩ => hij (ha.trans hb.symm)
        have h3 : ¬ (j = a ∧ i = a) := fun ⟨ha, hb⟩ => hij (hb.trans ha.symm)
        have h4 : ¬ (j = b ∧ i = b) := fun ⟨ha, hb⟩ => hij (hb.trans ha.symm)
        simp [h1, h2, h3, h4]
    · simp only [eqSqGen]
      rw [finSum_add R, finSum_neg R]
      have hsum : ∀ x : Fin d, finSum R (fun i => elemMat R x x i i) = R.one := by
        intro x
        rw [finSum_congr R (g := fun i => if i = x then R.one else R.zero)]
        · exact finSum_ite_eq R x R.one
        · intro i; simp [elemMat]
      rw [hsum a, hsum b, R.add_neg]
  | add _ _ ih1 ih2 =>
    exact ⟨fun a b => by simp only [matAdd, ih1.1 a b, ih2.1 a b],
           by simp only [matAdd, finSum_add R, ih1.2, ih2.2, R.zero_add]⟩
  | smul c _ ih =>
    exact ⟨fun a b => by simp only [matSmul, ih.1 a b],
           by simp only [matSmul, finSum_smul R, ih.2, mul_zero R]⟩

private theorem quadricRelSpan_props {K : Type} (R : CommRingWithHalf K) {d : Nat}
    {M : Fin d → Fin d → K} (hM : QuadricRelSpan R d M) :
    (∀ a b : Fin d, a ≠ b → R.add (M a b) (M b a) = R.zero) ∧
    (∀ a b : Fin d, M a a = M b b) := by
  induction hM with
  | zero =>
    exact ⟨fun _ _ _ => R.zero_add R.zero, fun _ _ => rfl⟩
  | comm a b =>
    refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · simp only [commGen, elemMat]
      have e1 : (j = a ∧ i = b) ↔ (i = b ∧ j = a) := and_comm
      have e2 : (j = b ∧ i = a) ↔ (i = a ∧ j = b) := and_comm
      simp only [e1, e2]
      rw [R.add_assoc, ← R.add_assoc (R.neg _), neg_add R, R.zero_add, R.add_neg]
    · have hdiag : ∀ x : Fin d, commGen R a b x x = R.zero := by
        intro x
        simp only [commGen, elemMat]
        by_cases hx : x = a ∧ x = b
        · simp [hx, R.add_neg]
        · have hx' : ¬ (x = b ∧ x = a) := fun ⟨h1, h2⟩ => hx ⟨h2, h1⟩
          simp [hx, hx', neg_zero R, R.zero_add]
      rw [hdiag i, hdiag j]
  | quad =>
    exact ⟨fun a b hab => by simp [quadGen, hab, hab.symm, R.zero_add],
           fun a b => by simp [quadGen]⟩
  | @add M1 M2 _ _ ih1 ih2 =>
    refine ⟨fun a b hab => ?_, fun a b => by simp only [matAdd, ih1.2 a b, ih2.2 a b]⟩
    simp only [matAdd]
    rw [R.add_assoc, ← R.add_assoc (M2 a b) (M1 b a), R.add_comm (M2 a b) (M1 b a),
        R.add_assoc (M1 b a), ← R.add_assoc (M1 a b), ih1.1 a b hab, R.zero_add, ih2.1 a b hab]
  | smul c _ ih =>
    refine ⟨fun a b hab => ?_, fun a b => by simp only [matSmul, ih.2 a b]⟩
    simp only [matSmul, ← R.left_distrib, ih.1 a b hab, mul_zero R]

private theorem priddyDual_quadric_iff_clifford {K : Type} (R : CommRingWithHalf K) {d : Nat}
    (hd : 2 ≤ d) (N : Fin d → Fin d → K) :
    PriddyDual R (QuadricRelSpan R d) N ↔ CliffordRelSpan R d N := by
  constructor
  · intro hdual
    have hsym : ∀ a b : Fin d, N a b = N b a := by
      intro a b
      have h0 := hdual (commGen R a b) (QuadricRelSpan.comm a b)
      rw [tensorPair_commGen] at h0
      exact eq_of_add_neg_eq_zero R h0
    have htr : finSum R (fun i => N i i) = R.zero := by
      have h0 := hdual (quadGen R d) QuadricRelSpan.quad
      rwa [tensorPair_quadGen] at h0
    let z0 : Fin d := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hd⟩
    let diagPart : Fin d → Fin d → K :=
      finMatSum R (fun a : Fin d => matSmul R (N a a) (eqSqGen R a z0))
    let offPart : Fin d → Fin d → K :=
      finMatSum R (fun a : Fin d =>
        finMatSum R (fun b : Fin d =>
          if h : a ≠ b then matSmul R (R.mul R.half (N a b)) (antiCommGen R a b)
          else matZero R d))
    have hdiag_mem : CliffordRelSpan R d diagPart :=
      cliffordRelSpan_finMatSum R _ (fun a => CliffordRelSpan.smul _ (CliffordRelSpan.eqSq a z0))
    have hoff_mem : CliffordRelSpan R d offPart :=
      cliffordRelSpan_finMatSum R _ (fun a =>
        cliffordRelSpan_finMatSum R _ (fun b => by
          by_cases h : a ≠ b
          · simp only [dif_pos h]
            exact CliffordRelSpan.smul _ (CliffordRelSpan.antiComm a b h)
          · simp only [dif_neg h]
            exact CliffordRelSpan.zero))
    have hEq : N = matAdd R diagPart offPart := by
      funext i j
      simp only [matAdd, diagPart, offPart, finMatSum_apply]
      by_cases hij : i = j
      · subst hij
        have hoff0 : finSum R (fun a => finSum R (fun b =>
            (if h : a ≠ b then matSmul R (R.mul R.half (N a b)) (antiCommGen R a b)
             else matZero R d) i i)) = R.zero := by
          rw [finSum_congr R (g := fun _ => R.zero)]
          · exact finSum_zero R d
          · intro a
            rw [finSum_congr R (g := fun _ => R.zero)]
            · exact finSum_zero R d
            · intro b
              by_cases hab : a ≠ b
              · simp only [dif_pos hab, matSmul, antiCommGen, elemMat]
                have h1 : ¬ (i = a ∧ i = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
                have h2 : ¬ (i = b ∧ i = a) := fun ⟨h1, h2⟩ => hab (h2.symm.trans h1)
                simp [h1, h2, R.zero_add, mul_zero R]
              · simp [dif_neg hab, matZero]
        rw [hoff0, add_zero R]
        simp only [matSmul, eqSqGen, elemMat]
        rw [finSum_congr R (g := fun a =>
            R.add (if a = i then N i i else R.zero)
                  (if i = z0 then R.neg (N a a) else R.zero))]
        · rw [finSum_add R, finSum_ite_eq R i (N i i)]
          by_cases hiz : i = z0
          · rw [finSum_congr R (g := fun a => R.neg (N a a)) (fun a => if_pos hiz), finSum_neg R, htr, neg_zero R, add_zero R]
          · rw [finSum_congr R (g := fun _ => R.zero) (fun a => if_neg hiz),
                finSum_zero R, add_zero R]
        · intro a
          rw [R.left_distrib, mul_neg R]
          by_cases hai : a = i
          · subst hai
            by_cases hiz : a = z0
            · simp [hiz, mul_one R]
            · simp [hiz, mul_one R, mul_zero R, neg_zero R]
          · have hia : i ≠ a := fun h => hai h.symm
            by_cases hiz : i = z0
            · subst hiz; simp [hia, hai, mul_one R, mul_zero R]
            · simp [hia, hai, hiz, mul_zero R, neg_zero R]
      · have hdiag0 : finSum R (fun a => matSmul R (N a a) (eqSqGen R a z0) i j) = R.zero := by
          rw [finSum_congr R (g := fun _ => R.zero)]
          · exact finSum_zero R d
          · intro a
            simp only [matSmul, eqSqGen, elemMat]
            have h1 : ¬ (i = a ∧ j = a) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
            have h2 : ¬ (i = z0 ∧ j = z0) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
            simp [h1, h2, neg_zero R, R.zero_add, mul_zero R]
        rw [hdiag0, R.zero_add]
        have hinner : ∀ a : Fin d,
            finSum R (fun b =>
              (if h : a ≠ b then matSmul R (R.mul R.half (N a b)) (antiCommGen R a b)
               else matZero R d) i j) =
            R.add (if a = i then R.mul R.half (N i j) else R.zero)
                  (if a = j then R.mul R.half (N j i) else R.zero) := by
          intro a
          by_cases hai : a = i
          · subst hai
            rw [if_pos rfl, if_neg hij, add_zero R]
            rw [finSum_congr R (g := fun b => if b = j then R.mul R.half (N a j) else R.zero)]
            · exact finSum_ite_eq R j (R.mul R.half (N a j))
            · intro b
              by_cases hbj : b = j
              · subst hbj
                simp only [dif_pos hij, matSmul, antiCommGen, elemMat]
                have h2 : ¬ (a = b ∧ b = a) := fun ⟨h1, _⟩ => hij h1
                rw [if_neg h2, add_zero R]; simp [mul_one R]
              · by_cases hab : a ≠ b
                · simp only [dif_pos hab, matSmul, antiCommGen, elemMat]
                  have h1 : j ≠ b := fun h => hbj h.symm
                  have h2 : ¬ (a = b ∧ j = a) := fun ⟨h, _⟩ => hab h
                  simp only [h1, and_false, ↓reduceIte, h2, hbj, R.zero_add, mul_zero R]
                · simp [dif_neg hab, matZero, hbj]
          · by_cases haj : a = j
            · subst haj
              rw [if_neg hai, if_pos rfl, R.zero_add]
              rw [finSum_congr R (g := fun b => if b = i then R.mul R.half (N a i) else R.zero)]
              · exact finSum_ite_eq R i (R.mul R.half (N a i))
              · intro b
                by_cases hbi : b = i
                · subst hbi
                  have hne : a ≠ b := fun h => hij h.symm
                  simp only [dif_pos hne, matSmul, antiCommGen, elemMat]
                  have h1 : ¬ (b = a ∧ a = b) := fun ⟨h1, _⟩ => hij h1
                  rw [if_neg h1, R.zero_add]; simp [mul_one R]
                · by_cases hab : a ≠ b
                  · simp only [dif_pos hab, matSmul, antiCommGen, elemMat]
                    have h1 : ¬ (i = a ∧ a = b) := fun ⟨_, h⟩ => hab h
                    have h2 : i ≠ b := fun h => hbi h.symm
                    simp only [h1, h2, false_and, ↓reduceIte, hbi, R.zero_add, mul_zero R]
                  · simp [dif_neg hab, matZero, hbi]
            · rw [if_neg hai, if_neg haj, R.zero_add]
              rw [finSum_congr R (g := fun _ => R.zero)]
              · exact finSum_zero R d
              · intro b
                by_cases hab : a ≠ b
                · simp only [dif_pos hab, matSmul, antiCommGen, elemMat]
                  have h1 : ¬ (i = a ∧ j = b) := fun ⟨h, _⟩ => hai h.symm
                  have h2 : ¬ (i = b ∧ j = a) := fun ⟨_, h⟩ => haj h.symm
                  simp [h1, h2, R.zero_add, mul_zero R]
                · simp [dif_neg hab, matZero]
        rw [finSum_congr R hinner, finSum_add R, finSum_ite_eq R i, finSum_ite_eq R j,
            hsym j i, half_add_half_mul R]
    rw [hEq]
    exact CliffordRelSpan.add hdiag_mem hoff_mem
  · intro hN M hM
    rcases cliffordRelSpan_props R hN with ⟨hsym, htr⟩
    induction hM with
    | zero => exact tensorPair_zero_left R N
    | comm a b => rw [tensorPair_commGen, hsym a b, R.add_neg]
    | quad => rw [tensorPair_quadGen, htr]
    | add _ _ ih1 ih2 => rw [tensorPair_add_left, ih1, ih2, R.zero_add]
    | smul c _ ih => rw [tensorPair_smul_left, ih, mul_zero R]

private theorem priddyDual_clifford_iff_quadric {K : Type} (R : CommRingWithHalf K) {d : Nat}
    (hd : 2 ≤ d) (M : Fin d → Fin d → K) :
    PriddyDual R (CliffordRelSpan R d) M ↔ QuadricRelSpan R d M := by
  constructor
  · intro hdual
    have hskew : ∀ a b : Fin d, a ≠ b → R.add (M a b) (M b a) = R.zero := by
      intro a b hab
      have h0 := hdual (antiCommGen R a b) (CliffordRelSpan.antiComm a b hab)
      rwa [tensorPair_antiCommGen] at h0
    have hdiag : ∀ a b : Fin d, M a a = M b b := by
      intro a b
      have h0 := hdual (eqSqGen R a b) (CliffordRelSpan.eqSq a b)
      rw [tensorPair_eqSqGen] at h0
      exact eq_of_add_neg_eq_zero R h0
    let z0 : Fin d := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hd⟩
    let c : K := M z0 z0
    let diagPart : Fin d → Fin d → K := matSmul R c (quadGen R d)
    let offPart : Fin d → Fin d → K :=
      finMatSum R (fun a : Fin d =>
        finMatSum R (fun b : Fin d => matSmul R (R.mul R.half (M a b)) (commGen R a b)))
    have hdiag_mem : QuadricRelSpan R d diagPart :=
      QuadricRelSpan.smul c QuadricRelSpan.quad
    have hoff_mem : QuadricRelSpan R d offPart :=
      quadricRelSpan_finMatSum R _ (fun a =>
        quadricRelSpan_finMatSum R _ (fun b =>
          QuadricRelSpan.smul _ (QuadricRelSpan.comm a b)))
    have hEq : M = matAdd R diagPart offPart := by
      funext i j
      simp only [matAdd, diagPart, offPart, finMatSum_apply]
      by_cases hij : i = j
      · subst hij
        have hoff0 : finSum R (fun a => finSum R (fun b =>
            matSmul R (R.mul R.half (M a b)) (commGen R a b) i i)) = R.zero := by
          rw [finSum_congr R (g := fun _ => R.zero)]
          · exact finSum_zero R d
          · intro a
            rw [finSum_congr R (g := fun _ => R.zero)]
            · exact finSum_zero R d
            · intro b
              simp only [matSmul, commGen, elemMat]
              by_cases h1 : i = a ∧ i = b
              · simp [h1, R.add_neg, mul_zero R]
              · have h2 : ¬ (i = b ∧ i = a) := fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩
                simp [h1, h2, neg_zero R, R.zero_add, mul_zero R]
        rw [hoff0, add_zero R]
        simp only [matSmul, quadGen, ↓reduceIte, mul_one R, c]
        exact hdiag i z0
      · have hdiag0 : matSmul R c (quadGen R d) i j = R.zero := by
          simp [matSmul, quadGen, hij, mul_zero R]
        rw [hdiag0, R.zero_add]
        have hinner : ∀ a : Fin d,
            finSum R (fun b => matSmul R (R.mul R.half (M a b)) (commGen R a b) i j) =
            R.add (if a = i then R.mul R.half (M i j) else R.zero)
                  (if a = j then R.neg (R.mul R.half (M j i)) else R.zero) := by
          intro a
          by_cases hai : a = i
          · subst hai
            rw [if_pos rfl, if_neg hij, add_zero R]
            rw [finSum_congr R (g := fun b => if b = j then R.mul R.half (M a j) else R.zero)]
            · exact finSum_ite_eq R j (R.mul R.half (M a j))
            · intro b
              by_cases hbj : b = j
              · subst hbj
                simp only [matSmul, commGen, elemMat]
                have h2 : ¬ (a = b ∧ b = a) := fun ⟨h, _⟩ => hij h
                rw [if_neg h2, neg_zero R, add_zero R]; simp [mul_one R]
              · simp only [matSmul, commGen, elemMat]
                have h1 : j ≠ b := fun h => hbj h.symm
                have h2 : ¬ (a = b ∧ j = a) := fun ⟨_, h⟩ => hij h.symm
                simp only [h1, and_false, ↓reduceIte, h2, hbj, neg_zero R, R.zero_add, mul_zero R]
          · by_cases haj : a = j
            · subst haj
              rw [if_neg hai, if_pos rfl, R.zero_add]
              rw [finSum_congr R (g := fun b => if b = i then R.neg (R.mul R.half (M a i)) else R.zero)]
              · exact finSum_ite_eq R i (R.neg (R.mul R.half (M a i)))
              · intro b
                by_cases hbi : b = i
                · subst hbi
                  simp only [matSmul, commGen, elemMat]
                  have h1 : ¬ (b = a ∧ a = b) := fun ⟨h, _⟩ => hij h
                  rw [if_neg h1, R.zero_add, mul_neg R]; simp [mul_one R]
                · simp only [matSmul, commGen, elemMat]
                  have h1 : ¬ (i = a ∧ a = b) := fun ⟨h, _⟩ => hij h
                  have h2 : i ≠ b := fun h => hbi h.symm
                  simp only [h1, h2, false_and, ↓reduceIte, hbi, neg_zero R, R.zero_add, mul_zero R]
            · rw [if_neg hai, if_neg haj, R.zero_add]
              rw [finSum_congr R (g := fun _ => R.zero)]
              · exact finSum_zero R d
              · intro b
                simp only [matSmul, commGen, elemMat]
                have h1 : ¬ (i = a ∧ j = b) := fun ⟨h, _⟩ => hai h.symm
                have h2 : ¬ (i = b ∧ j = a) := fun ⟨_, h⟩ => haj h.symm
                simp [h1, h2, neg_zero R, R.zero_add, mul_zero R]
        have hMji : M j i = R.neg (M i j) := neg_eq_of_add_eq_zero R (hskew i j hij)
        rw [finSum_congr R hinner, finSum_add R, finSum_ite_eq R i, finSum_ite_eq R j,
            hMji, mul_neg R, neg_neg R, half_add_half_mul R]
    rw [hEq]
    exact QuadricRelSpan.add hdiag_mem hoff_mem
  · intro hM N hN
    rcases quadricRelSpan_props R hM with ⟨hskew, hdiag⟩
    induction hN with
    | zero => exact tensorPair_zero_left R M
    | antiComm a b hab =>
      rw [tensorPair_antiCommGen, hskew a b hab]
    | eqSq a b =>
      rw [tensorPair_eqSqGen, hdiag a b, R.add_neg]
    | add _ _ ih1 ih2 =>
      rw [tensorPair_add_left, ih1, ih2, R.zero_add]
    | smul c _ ih =>
      rw [tensorPair_smul_left, ih, mul_zero R]

private theorem alg_add_zero {K A : Type} {R : CommRingWithHalf K} (Alg : AssocAlgOver R A) (a : A) :
    Alg.add a Alg.zero = a := by
  rw [Alg.add_comm, Alg.zero_add]

private theorem alg_neg_add {K A : Type} {R : CommRingWithHalf K} (Alg : AssocAlgOver R A) (a : A) :
    Alg.add (Alg.neg a) a = Alg.zero := by
  rw [Alg.add_comm, Alg.add_neg]

private theorem alg_add_left_cancel {K A : Type} {R : CommRingWithHalf K} (Alg : AssocAlgOver R A)
    {a b c : A} (h : Alg.add a b = Alg.add a c) : b = c := by
  have h1 := congrArg (Alg.add (Alg.neg a)) h
  rw [← Alg.add_assoc, ← Alg.add_assoc, alg_neg_add Alg, Alg.zero_add, Alg.zero_add] at h1
  exact h1

private theorem alg_neg_eq_of_add_eq_zero {K A : Type} {R : CommRingWithHalf K} (Alg : AssocAlgOver R A)
    {a b : A} (h : Alg.add a b = Alg.zero) : b = Alg.neg a := by
  apply alg_add_left_cancel Alg (a := a)
  rw [h, Alg.add_neg]

private theorem alg_mul_zero {K A : Type} {R : CommRingWithHalf K} (Alg : AssocAlgOver R A) (a : A) :
    Alg.mul a Alg.zero = Alg.zero := by
  apply alg_add_left_cancel Alg (a := Alg.mul a Alg.zero)
  rw [← Alg.left_distrib, Alg.zero_add, alg_add_zero Alg]

private theorem alg_zero_mul {K A : Type} {R : CommRingWithHalf K} (Alg : AssocAlgOver R A) (a : A) :
    Alg.mul Alg.zero a = Alg.zero := by
  apply alg_add_left_cancel Alg (a := Alg.mul Alg.zero a)
  rw [← Alg.right_distrib, Alg.zero_add, alg_add_zero Alg]

private theorem alg_mul_neg {K A : Type} {R : CommRingWithHalf K} (Alg : AssocAlgOver R A) (a b : A) :
    Alg.mul a (Alg.neg b) = Alg.neg (Alg.mul a b) := by
  apply alg_neg_eq_of_add_eq_zero Alg
  rw [← Alg.left_distrib, Alg.add_neg, alg_mul_zero Alg]

private theorem alg_neg_mul {K A : Type} {R : CommRingWithHalf K} (Alg : AssocAlgOver R A) (a b : A) :
    Alg.mul (Alg.neg a) b = Alg.neg (Alg.mul a b) := by
  apply alg_neg_eq_of_add_eq_zero Alg
  rw [← Alg.right_distrib, Alg.add_neg, alg_zero_mul Alg]

private theorem alg_neg_neg {K A : Type} {R : CommRingWithHalf K} (Alg : AssocAlgOver R A) (a : A) :
    Alg.neg (Alg.neg a) = a :=
  (alg_neg_eq_of_add_eq_zero Alg (alg_neg_add Alg a)).symm

private theorem clifford_h_central {K A : Type} (R : CommRingWithHalf K) (Alg : AssocAlgOver R A)
    {d : Nat} (hd : 2 ≤ d) (e : Fin d → A) (h : A)
    (hrel : ∀ i j : Fin d, Alg.add (Alg.mul (e i) (e j)) (Alg.mul (e j) (e i)) =
      if i = j then Alg.smul (R.add R.one R.one) h else Alg.zero) :
    ∀ i : Fin d, Alg.mul (e i) h = Alg.mul h (e i) := by
  intro i
  have hex : ∃ j : Fin d, j ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, hd⟩, fun heq => by have hv := congrArg Fin.val heq; dsimp at hv; omega⟩
    · exact ⟨⟨0, by omega⟩, fun heq => by have hv := congrArg Fin.val heq; dsimp at hv; omega⟩
  rcases hex with ⟨j, hji⟩
  have hsq : Alg.mul (e j) (e j) = h := by
    have hjj := hrel j j
    rw [if_pos rfl] at hjj
    have h2 : Alg.smul (R.add R.one R.one) (Alg.mul (e j) (e j)) =
              Alg.smul (R.add R.one R.one) h := by
      rw [Alg.add_smul, Alg.smul_one, hjj]
    have h3 := congrArg (Alg.smul R.half) h2
    rw [← Alg.smul_mul_assoc, ← Alg.smul_mul_assoc, R.mul_comm R.half, R.two_mul_half,
        Alg.smul_one, Alg.smul_one] at h3
    exact h3
  have hanti : Alg.mul (e i) (e j) = Alg.neg (Alg.mul (e j) (e i)) := by
    have hij := hrel j i
    rw [if_neg hji] at hij
    exact alg_neg_eq_of_add_eq_zero Alg hij
  rw [← hsq, ← Alg.mul_assoc, hanti, alg_neg_mul Alg, Alg.mul_assoc, hanti,
      alg_mul_neg Alg, alg_neg_neg Alg, ← Alg.mul_assoc]

/-! ## Part 2: Universal Koszul Hilbert-Poincare Duality H_A(t) * H_B(-t) = 1 -/

private def signInt (n : Nat) : Int :=
  if n % 2 = 0 then 1 else -1

private theorem signInt_succ (n : Nat) : signInt (n + 1) = - signInt n := by
  unfold signInt
  have h : (n + 1) % 2 = 0 ↔ n % 2 ≠ 0 := by omega
  by_cases hn : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [hn, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [hn, h1]

private theorem signInt_add_two (n : Nat) : signInt (n + 2) = signInt n := by
  rw [signInt_succ, signInt_succ, Int.neg_neg]

private def posBinom (d q : Nat) : Nat :=
  binom (d + q - 1) q

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : binom n (n + 1) = 0 := by
      clear ih
      induction n with
      | zero => rfl
      | succ k ihk =>
        simp only [binom]
        have hgt : ∀ a b, a < b → binom a b = 0 := by
          intro a
          induction a with
          | zero => intro b hb; cases b with | zero => omega | succ b => rfl
          | succ a iha =>
            intro b hb
            cases b with
            | zero => omega
            | succ b =>
              simp only [binom]
              rw [iha b (by omega), iha (b + 1) (by omega)]
        rw [hgt k (k + 1) (by omega), hgt k (k + 2) (by omega)]
    simp [binom, ih, h0]

private theorem binom_gt_zero {a b : Nat} (h : a < b) : binom a b = 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b => rfl
  | succ a iha =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [binom]
      rw [iha (by omega), iha (by omega)]

private theorem posBinom_one (q : Nat) : posBinom 1 q = 1 := by
  unfold posBinom
  have h : 1 + q - 1 = q := by omega
  rw [h, binom_self]

private theorem posBinom_pascal (d q : Nat) (hd : 1 ≤ d) :
    posBinom (d + 1) (q + 1) = posBinom d (q + 1) + posBinom (d + 1) q := by
  unfold posBinom
  have h1 : d + 1 + (q + 1) - 1 = (d + q) + 1 := by omega
  have h2 : d + (q + 1) - 1 = d + q := by omega
  have h3 : d + 1 + q - 1 = d + q := by omega
  rw [h1, h2, h3, binom, Nat.add_comm]

private theorem posBinom_ge_two (d q : Nat) (hd : 2 ≤ d) :
    posBinom d q ≤ posBinom d (q + 2) := by
  have hmono : ∀ a b, binom a b ≤ binom (a + 1) (b + 1) := by
    intro a b; simp [binom]
  have h1 : posBinom d q ≤ posBinom d (q + 1) := by
    unfold posBinom
    have eq1 : d + (q + 1) - 1 = (d + q - 1) + 1 := by omega
    rw [eq1]; exact hmono _ _
  have h2 : posBinom d (q + 1) ≤ posBinom d (q + 2) := by
    unfold posBinom
    have eq2 : d + (q + 2) - 1 = (d + (q + 1) - 1) + 1 := by omega
    rw [eq2]; exact hmono _ _
  exact Nat.le_trans h1 h2

private theorem quadricDim_eq_posBinom_sub (d q : Nat) (hd : 2 ≤ d) :
    Int.ofNat (quadricDim d (q + 2)) =
      Int.ofNat (posBinom d (q + 2)) - Int.ofNat (posBinom d q) := by
  have hle : posBinom d q ≤ posBinom d (q + 2) := posBinom_ge_two d q hd
  have h1 : quadricDim d (q + 2) = posBinom d (q + 2) - posBinom d q := by
    unfold quadricDim posBinom
    have e1 : d + (q + 2) - 1 = d + q + 1 := by omega
    have e2 : d + q - 1 = d + q - 1 := rfl
    rw [e1]
  rw [h1]; exact Int.ofNat_sub hle

private theorem quadricDim_zero (d : Nat) : quadricDim d 0 = posBinom d 0 := by
  unfold quadricDim posBinom binom
  rfl

private theorem quadricDim_one (d : Nat) (hd : 1 ≤ d) : quadricDim d 1 = posBinom d 1 := by
  unfold quadricDim posBinom
  have h : d + 1 - 1 = d := by omega
  rw [h]
  have hbin : ∀ n, binom n 1 = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [binom, ih]; omega
  exact (hbin d).symm

private theorem cliffordDimAux_step (d p k : Nat) (h : 2 * k ≤ p) :
    cliffordDimAux d (p + 2) (k + 1) =
      binom d (p + 2) + cliffordDimAux d p k := by
  induction k with
  | zero =>
    simp only [cliffordDimAux]
    have hle : 2 * 1 ≤ p + 2 := by omega
    have hsub : p + 2 - 2 * 1 = p := by omega
    rw [if_pos hle, hsub, Nat.add_comm]
  | succ k ih =>
    have hle1 : 2 * (k + 2) ≤ p + 2 := by omega
    have hle2 : 2 * (k + 1) ≤ p := by omega
    have hsub : p + 2 - 2 * (k + 2) = p - 2 * (k + 1) := by omega
    calc cliffordDimAux d (p + 2) (k + 2)
        = (if 2 * (k + 2) ≤ p + 2 then binom d (p + 2 - 2 * (k + 2)) else 0) +
          cliffordDimAux d (p + 2) (k + 1) := rfl
      _ = binom d (p - 2 * (k + 1)) + (binom d (p + 2) + cliffordDimAux d p k) := by
          rw [if_pos hle1, hsub, ih (by omega)]
      _ = binom d (p + 2) + (binom d (p - 2 * (k + 1)) + cliffordDimAux d p k) := by omega
      _ = binom d (p + 2) + cliffordDimAux d p (k + 1) := by
          rw [cliffordDimAux, if_pos hle2]

private theorem cliffordDim_add_two (d p : Nat) :
    cliffordDim d (p + 2) = binom d (p + 2) + cliffordDim d p := by
  unfold cliffordDim
  have hdiv : (p + 2) / 2 = p / 2 + 1 := by omega
  rw [hdiv]
  exact cliffordDimAux_step d p (p / 2) (by omega)

private theorem cliffordDim_zero (d : Nat) : cliffordDim d 0 = 1 := by simp [cliffordDim, cliffordDimAux, binom]

private theorem cliffordDim_one (d : Nat) : cliffordDim d 1 = binom d 1 := rfl

private theorem signedCauchyAux_congr (f1 f2 g1 g2 : Nat → Nat) (N k : Nat)
    (hf : ∀ p ≤ k, f1 p = f2 p) (hg : ∀ q ≤ N, g1 q = g2 q) :
    signedCauchyAux f1 g1 N k = signedCauchyAux f2 g2 N k := by
  induction k with
  | zero =>
    simp only [signedCauchyAux, hf 0 (Nat.le_refl 0), hg N (Nat.le_refl N)]
  | succ k ih =>
    simp only [signedCauchyAux]
    rw [ih (fun p hp => hf p (Nat.le_succ_of_le hp)),
        hf (k + 1) (Nat.le_refl _), hg (N - (k + 1)) (Nat.sub_le _ _)]

private def intConvAux (f g : Nat → Int) (N : Nat) : Nat → Int
  | 0 => f 0 * g N
  | p + 1 => intConvAux f g N p + f (p + 1) * g (N - (p + 1))

private def intConv (f g : Nat → Int) (N : Nat) : Int :=
  intConvAux f g N N

private theorem signedCauchy_eq_intConv (f g : Nat → Nat) (N : Nat) :
    signedCauchy f g N =
      intConv (fun p => Int.ofNat (f p)) (fun q => signInt q * Int.ofNat (g q)) N := by
  unfold signedCauchy intConv
  have haux : ∀ k, signedCauchyAux f g N k =
      intConvAux (fun p => Int.ofNat (f p)) (fun q => signInt q * Int.ofNat (g q)) N k := by
    intro k
    induction k with
    | zero =>
      simp only [signedCauchyAux, intConvAux, signInt]
      rw [Int.mul_comm (if N % 2 = 0 then (1 : Int) else -1), Int.mul_assoc]
    | succ k ih =>
      simp only [signedCauchyAux, intConvAux, signInt, ih]
      apply congrArg (fun z => _ + z)
      rw [Int.mul_comm (if (N - (k + 1)) % 2 = 0 then (1 : Int) else -1), Int.mul_assoc]
  exact haux N

private theorem intConvAux_add_left (f1 f2 g : Nat → Int) (N k : Nat) :
    intConvAux (fun p => f1 p + f2 p) g N k =
      intConvAux f1 g N k + intConvAux f2 g N k := by
  induction k with
  | zero => simp only [intConvAux, Int.add_mul]
  | succ k ih =>
    simp only [intConvAux, ih, Int.add_mul]
    omega

private theorem intConvAux_add_right (f g1 g2 : Nat → Int) (N k : Nat) :
    intConvAux f (fun q => g1 q + g2 q) N k =
      intConvAux f g1 N k + intConvAux f g2 N k := by
  induction k with
  | zero => simp only [intConvAux, Int.mul_add]
  | succ k ih =>
    simp only [intConvAux, ih, Int.mul_add]
    omega

private theorem intConv_shift_left (f g : Nat → Int) (N : Nat) :
    intConv (fun p => if p = 0 then 0 else f (p - 1)) g (N + 1) = intConv f g N := by
  unfold intConv
  have haux : ∀ k, k ≤ N →
      intConvAux (fun p => if p = 0 then 0 else f (p - 1)) g (N + 1) (k + 1) =
      intConvAux f g N k := by
    intro k hk
    induction k with
    | zero =>
      simp only [intConvAux, ↓reduceIte, Int.zero_mul, Int.zero_add]
      have h1 : (1 : Nat) ≠ 0 := by decide
      have h2 : N + 1 - 1 = N := by omega
      simp [h1, h2]
    | succ k ih =>
      change intConvAux (fun p => if p = 0 then 0 else f (p - 1)) g (N + 1) (k + 1) +
        (if k + 2 = 0 then 0 else f (k + 2 - 1)) * g (N + 1 - (k + 2)) =
        intConvAux f g N k + f (k + 1) * g (N - (k + 1))
      rw [ih (by omega)]
      have h1 : k + 2 ≠ 0 := by omega
      have h2 : k + 2 - 1 = k + 1 := by omega
      have h3 : N + 1 - (k + 2) = N - (k + 1) := by omega
      rw [if_neg h1, h2, h3]
  exact haux N (Nat.le_refl N)

private theorem intConv_shift_right (f g : Nat → Int) (N : Nat) :
    intConv f (fun q => if q = 0 then 0 else g (q - 1)) (N + 1) = intConv f g N := by
  unfold intConv
  simp only [intConvAux]
  have h0 : N + 1 - (N + 1) = 0 := by omega
  rw [h0, if_pos rfl, Int.mul_zero, Int.add_zero]
  have haux : ∀ k, k ≤ N →
      intConvAux f (fun q => if q = 0 then 0 else g (q - 1)) (N + 1) k =
      intConvAux f g N k := by
    intro k hk
    induction k with
    | zero =>
      simp only [intConvAux]
      have h2 : N + 1 - 1 = N := by omega
      simp [h2]
    | succ k ih =>
      simp only [intConvAux]
      rw [ih (by omega)]
      have h1 : N + 1 - (k + 1) ≠ 0 := by omega
      have h2 : N + 1 - (k + 1) - 1 = N - (k + 1) := by omega
      rw [if_neg h1, h2]
  exact haux N (Nat.le_refl N)

private theorem intConv_shift2_left (f g : Nat → Int) (N : Nat) :
    intConv (fun p => if p < 2 then 0 else f (p - 2)) g (N + 2) = intConv f g N := by
  have h1 := intConv_shift_left (fun p => if p = 0 then 0 else f (p - 1)) g (N + 1)
  have h2 := intConv_shift_left f g N
  rw [h2] at h1
  rw [← h1]
  unfold intConv
  have hcongr : ∀ k, intConvAux (fun p => if p < 2 then 0 else f (p - 2)) g (N + 2) k =
      intConvAux (fun p => if p = 0 then 0 else if p - 1 = 0 then 0 else f (p - 1 - 1)) g (N + 2) k := by
    intro k
    induction k with
    | zero => simp [intConvAux]
    | succ k ih =>
      simp only [intConvAux, ih]
      by_cases hk : k + 1 < 2
      · have h0 : k + 1 = 1 := by omega
        simp [h0]
      · have h0 : k + 1 ≠ 0 := by omega
        have h1' : k + 1 - 1 ≠ 0 := by omega
        have hsub : k + 1 - 1 - 1 = k + 1 - 2 := by omega
        rw [if_neg hk, if_neg h0, if_neg h1', hsub]
  exact hcongr (N + 2)

private theorem intConv_shift2_right (f g : Nat → Int) (N : Nat) :
    intConv f (fun q => if q < 2 then 0 else g (q - 2)) (N + 2) = intConv f g N := by
  have h1 := intConv_shift_right f (fun q => if q = 0 then 0 else g (q - 1)) (N + 1)
  have h2 := intConv_shift_right f g N
  rw [h2] at h1
  rw [← h1]
  unfold intConv
  have hcongr : ∀ k, intConvAux f (fun q => if q < 2 then 0 else g (q - 2)) (N + 2) k =
      intConvAux f (fun q => if q = 0 then 0 else if q - 1 = 0 then 0 else g (q - 1 - 1)) (N + 2) k := by
    intro k
    induction k with
    | zero =>
      simp only [intConvAux]
      have h1' : ¬ (N + 2 < 2) := by omega
      simp [h1']
    | succ k ih =>
      simp only [intConvAux, ih]
      generalize N + 2 - (k + 1) = q
      by_cases hq : q < 2
      · cases q with
        | zero => simp
        | succ q' =>
          have hq0 : q' = 0 := by omega
          subst hq0; simp
      · have h0 : q ≠ 0 := by omega
        have h1' : q - 1 ≠ 0 := by omega
        have hsub : q - 1 - 1 = q - 2 := by omega
        simp [hq, h0, h1', hsub]
  exact hcongr (N + 2)

private theorem binom_posBinom_conv (d : Nat) (hd : 1 ≤ d) :
    ∀ N : Nat,
      intConv (fun p => Int.ofNat (binom d p))
              (fun q => signInt q * Int.ofNat (posBinom d q)) N =
      if N = 0 then 1 else 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      intro N
      cases N with
      | zero => rfl
      | succ N =>
        unfold intConv
        have haux : ∀ k, k ≤ N + 1 →
            intConvAux (fun p => Int.ofNat (binom 1 p))
                       (fun q => signInt q * Int.ofNat (posBinom 1 q)) (N + 1) k =
            if k = 0 then signInt (N + 1) else 0 := by
          intro k hk
          induction k with
          | zero =>
            simp only [intConvAux, binom, posBinom_one]
            simp
          | succ k ihk =>
            simp only [intConvAux, ihk (by omega)]
            cases k with
            | zero =>
              simp only [↓reduceIte, binom, posBinom_one]
              have hsub : N + 1 - 1 = N := by omega
              rw [hsub, signInt_succ]
              simp [Int.add_left_neg]
            | succ k =>
              have hb0 : binom 1 (k + 2) = 0 := binom_gt_zero (by omega)
              simp [hb0]
        rw [haux (N + 1) (Nat.le_refl _)]
        simp
    | succ d =>
      have ihd := ih (by omega)
      intro N
      induction N with
      | zero =>
        simp [intConv, intConvAux, binom, posBinom, signInt]
      | succ N ihN =>
        have hstep :
            intConv (fun p => Int.ofNat (binom (d + 2) p))
                    (fun q => signInt q * Int.ofNat (posBinom (d + 2) q)) (N + 1) +
            intConv (fun p => Int.ofNat (binom (d + 2) p))
                    (fun q => signInt q * Int.ofNat (posBinom (d + 2) q)) N =
            intConv (fun p => Int.ofNat (binom (d + 1) p))
                    (fun q => signInt q * Int.ofNat (posBinom (d + 1) q)) (N + 1) +
            intConv (fun p => Int.ofNat (binom (d + 1) p))
                    (fun q => signInt q * Int.ofNat (posBinom (d + 1) q)) N := by
          rw [← intConv_shift_right (fun p => Int.ofNat (binom (d + 2) p))
                (fun q => signInt q * Int.ofNat (posBinom (d + 2) q)) N]
          rw [← intConv_shift_left (fun p => Int.ofNat (binom (d + 1) p))
                (fun q => signInt q * Int.ofNat (posBinom (d + 1) q)) N]
          unfold intConv
          rw [← intConvAux_add_right, ← intConvAux_add_left]
          have hright : ∀ q,
              signInt q * Int.ofNat (posBinom (d + 2) q) +
                (if q = 0 then 0 else signInt (q - 1) * Int.ofNat (posBinom (d + 2) (q - 1))) =
              signInt q * Int.ofNat (posBinom (d + 1) q) := by
            intro q
            cases q with
            | zero => simp [posBinom, binom]
            | succ q =>
              simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel]
              rw [posBinom_pascal (d + 1) q (by omega), signInt_succ]
              have hcast : Int.ofNat (posBinom (d + 1) (q + 1) + posBinom (d + 2) q) =
                  Int.ofNat (posBinom (d + 1) (q + 1)) + Int.ofNat (posBinom (d + 2) q) := rfl
              rw [hcast, Int.mul_add, Int.neg_mul, Int.neg_mul, Int.add_assoc,
                Int.add_left_neg, Int.add_zero]
          have hleft : ∀ p,
              Int.ofNat (binom (d + 1) p) + (if p = 0 then 0 else Int.ofNat (binom (d + 1) (p - 1))) =
              Int.ofNat (binom (d + 2) p) := by
            intro p
            cases p with
            | zero => simp [binom]
            | succ p =>
              simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel, binom]
              change Int.ofNat (binom (d + 1) (p + 1)) + Int.ofNat (binom (d + 1) p) =
                Int.ofNat (binom (d + 1) p) + Int.ofNat (binom (d + 1) (p + 1))
              omega
          have hcongr : ∀ k,
              intConvAux (fun p => Int.ofNat (binom (d + 2) p))
                (fun q => signInt q * Int.ofNat (posBinom (d + 2) q) +
                  if q = 0 then 0 else signInt (q - 1) * Int.ofNat (posBinom (d + 2) (q - 1))) (N + 1) k =
              intConvAux (fun p => Int.ofNat (binom (d + 1) p) +
                  if p = 0 then 0 else Int.ofNat (binom (d + 1) (p - 1)))
                (fun q => signInt q * Int.ofNat (posBinom (d + 1) q)) (N + 1) k := by
            intro k
            induction k with
            | zero =>
              simp only [intConvAux]
              rw [hright (N + 1)]
              simp [binom]
            | succ k ihk =>
              simp only [intConvAux, ihk]
              rw [hright (N + 1 - (k + 1)), hleft (k + 1)]
          exact hcongr (N + 1)
        have h1 := ihd (N + 1)
        have h2 := ihd N
        rw [h1, h2, ihN] at hstep
        have hcancel : ∀ a b c : Int, a + c = b + c → a = b := by
          intro a b c h
          have h' := congrArg (fun t => t + (-c)) h
          simp only [Int.add_assoc, Int.add_right_neg, Int.add_zero] at h'
          exact h'
        exact hcancel _ _ _ hstep

private theorem hilbert_koszul_duality (d : Nat) (hd : 2 ≤ d) (N : Nat) :
    signedCauchy (cliffordDim d) (quadricDim d) N = if N = 0 then 1 else 0 := by
  rw [signedCauchy_eq_intConv]
  have hQ : ∀ q, signInt q * Int.ofNat (quadricDim d q) =
      signInt q * Int.ofNat (posBinom d q) +
      (- (if q < 2 then 0 else signInt (q - 2) * Int.ofNat (posBinom d (q - 2)))) := by
    intro q
    match q with
    | 0 => simp [quadricDim_zero]
    | 1 => simp [quadricDim_one d (by omega)]
    | r + 2 =>
      have hlt : ¬ (r + 2 < 2) := by omega
      have hsub : r + 2 - 2 = r := by omega
      rw [if_neg hlt, hsub, signInt_add_two, quadricDim_eq_posBinom_sub d r hd, Int.mul_sub]
      omega
  have hA : ∀ p, Int.ofNat (cliffordDim d p) =
      Int.ofNat (binom d p) +
      (if p < 2 then 0 else Int.ofNat (cliffordDim d (p - 2))) := by
    intro p
    match p with
    | 0 => simp [cliffordDim_zero, binom]
    | 1 => simp [cliffordDim_one]
    | r + 2 =>
      have hlt : ¬ (r + 2 < 2) := by omega
      have hsub : r + 2 - 2 = r := by omega
      rw [if_neg hlt, hsub, cliffordDim_add_two]
      rfl
  have hstep1 :
      intConv (fun p => Int.ofNat (cliffordDim d p))
              (fun q => signInt q * Int.ofNat (quadricDim d q)) N =
      intConv (fun p => Int.ofNat (cliffordDim d p))
              (fun q => signInt q * Int.ofNat (posBinom d q)) N -
      (if N < 2 then 0 else
        intConv (fun p => Int.ofNat (cliffordDim d p))
                (fun q => signInt q * Int.ofNat (posBinom d q)) (N - 2)) := by
    have heq :
        intConv (fun p => Int.ofNat (cliffordDim d p))
                (fun q => signInt q * Int.ofNat (quadricDim d q)) N =
        intConv (fun p => Int.ofNat (cliffordDim d p))
                (fun q => signInt q * Int.ofNat (posBinom d q)) N +
        intConv (fun p => Int.ofNat (cliffordDim d p))
                (fun q => -(if q < 2 then 0 else signInt (q - 2) * Int.ofNat (posBinom d (q - 2)))) N := by
      unfold intConv
      rw [← intConvAux_add_right]
      have hcongr : ∀ k,
          intConvAux (fun p => Int.ofNat (cliffordDim d p))
            (fun q => signInt q * Int.ofNat (quadricDim d q)) N k =
          intConvAux (fun p => Int.ofNat (cliffordDim d p))
            (fun q => signInt q * Int.ofNat (posBinom d q) +
              -(if q < 2 then 0 else signInt (q - 2) * Int.ofNat (posBinom d (q - 2)))) N k := by
        intro k
        induction k with
        | zero => simp only [intConvAux, hQ]
        | succ k ihk => rw [intConvAux, intConvAux, ihk, hQ]
      exact hcongr N
    rw [heq]
    have hneg : ∀ (f g : Nat → Int) (M k : Nat),
        intConvAux f (fun q => - g q) M k = - intConvAux f g M k := by
      intro f g M k
      induction k with
      | zero => simp [intConvAux, Int.mul_neg]
      | succ k ihk => simp [intConvAux, ihk, Int.mul_neg]; omega
    unfold intConv
    rw [hneg]
    match N with
    | 0 =>
      have hlt : (0 : Nat) < 2 := by decide
      simp only [hlt, ↓reduceIte, intConvAux, Int.mul_zero, Int.neg_zero, Int.add_zero, Int.sub_zero]
    | 1 =>
      have hlt : (1 : Nat) < 2 := by decide
      have h0 : (0 : Nat) < 2 := by decide
      simp only [hlt, h0, ↓reduceIte, intConvAux, Int.mul_zero, Int.add_zero, Int.neg_zero, Int.sub_zero]
    | r + 2 =>
      have hlt : ¬ (r + 2 < 2) := by omega
      have hsub : r + 2 - 2 = r := by omega
      rw [if_neg hlt, hsub]
      have hsh := intConv_shift2_right (fun p => Int.ofNat (cliffordDim d p))
                    (fun q => signInt q * Int.ofNat (posBinom d q)) r
      unfold intConv at hsh
      rw [hsh]
      omega
  have hstep2 :
      intConv (fun p => Int.ofNat (cliffordDim d p))
              (fun q => signInt q * Int.ofNat (posBinom d q)) N =
      intConv (fun p => Int.ofNat (binom d p))
              (fun q => signInt q * Int.ofNat (posBinom d q)) N +
      (if N < 2 then 0 else
        intConv (fun p => Int.ofNat (cliffordDim d p))
                (fun q => signInt q * Int.ofNat (posBinom d q)) (N - 2)) := by
    have heq :
        intConv (fun p => Int.ofNat (cliffordDim d p))
                (fun q => signInt q * Int.ofNat (posBinom d q)) N =
        intConv (fun p => Int.ofNat (binom d p))
                (fun q => signInt q * Int.ofNat (posBinom d q)) N +
        intConv (fun p => if p < 2 then 0 else Int.ofNat (cliffordDim d (p - 2)))
                (fun q => signInt q * Int.ofNat (posBinom d q)) N := by
      unfold intConv
      rw [← intConvAux_add_left]
      have hcongr : ∀ k,
          intConvAux (fun p => Int.ofNat (cliffordDim d p))
            (fun q => signInt q * Int.ofNat (posBinom d q)) N k =
          intConvAux (fun p => Int.ofNat (binom d p) +
              if p < 2 then 0 else Int.ofNat (cliffordDim d (p - 2)))
            (fun q => signInt q * Int.ofNat (posBinom d q)) N k := by
        intro k
        induction k with
        | zero =>
          rw [intConvAux, intConvAux]
          exact congrArg (fun t => t * (signInt (N - 0) * Int.ofNat (posBinom d (N - 0)))) (hA 0)
        | succ k ihk =>
          rw [intConvAux, intConvAux, ihk]
          exact congrArg (fun t => _ + t * (signInt (N - (k + 1)) * Int.ofNat (posBinom d (N - (k + 1))))) (hA (k + 1))
      exact hcongr N
    rw [heq]
    match N with
    | 0 =>
      have h0 : (0 : Nat) < 2 := by decide
      have hzero : intConv (fun p => if p < 2 then 0 else Int.ofNat (cliffordDim d (p - 2)))
          (fun q => signInt q * Int.ofNat (posBinom d q)) 0 = 0 := by
        show (if 0 < 2 then 0 else Int.ofNat (cliffordDim d (0 - 2))) *
          (signInt (0 - 0) * Int.ofNat (posBinom d (0 - 0))) = 0
        rw [if_pos h0, Int.zero_mul]
      rw [hzero, if_pos h0]
    | 1 =>
      have h0 : (0 : Nat) < 2 := by decide
      have h1 : (1 : Nat) < 2 := by decide
      have hzero : intConv (fun p => if p < 2 then 0 else Int.ofNat (cliffordDim d (p - 2)))
          (fun q => signInt q * Int.ofNat (posBinom d q)) 1 = 0 := by
        show (if 0 < 2 then 0 else Int.ofNat (cliffordDim d (0 - 2))) *
            (signInt (1 - 0) * Int.ofNat (posBinom d (1 - 0))) +
          (if 1 < 2 then 0 else Int.ofNat (cliffordDim d (1 - 2))) *
            (signInt (1 - 1) * Int.ofNat (posBinom d (1 - 1))) = 0
        rw [if_pos h0, if_pos h1, Int.zero_mul, Int.zero_mul, Int.add_zero]
      rw [hzero, if_pos h1]
    | r + 2 =>
      have hlt : ¬ (r + 2 < 2) := by omega
      have hsub : r + 2 - 2 = r := by omega
      rw [if_neg hlt, hsub]
      rw [intConv_shift2_left (fun p => Int.ofNat (cliffordDim d p))
            (fun q => signInt q * Int.ofNat (posBinom d q)) r]
  rw [hstep1, hstep2]
  have hconv := binom_posBinom_conv d (by omega) N
  omega

/-! ## Part 3: Generalized Koszul Complex = Tate Resolution and d^2 = 0 -/

private theorem boolCount_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    boolCount f = boolCount g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [boolCount]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem boolCount_flipAt {d : Nat} (I : Fin d → Bool) (i : Fin d) :
    boolCount (flipAt I i) + (if I i then 1 else 0) =
      boolCount I + (if I i then 0 else 1) := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    simp only [boolCount]
    by_cases hlast : i = Fin.last d
    · subst hlast
      have hcast : ∀ j : Fin d, flipAt I (Fin.last d) j.castSucc = I j.castSucc := by
        intro j
        simp only [flipAt]
        have hne : j.castSucc ≠ Fin.last d := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        rw [if_neg hne]
      rw [boolCount_congr hcast]
      simp only [flipAt]
      cases I (Fin.last d) <;> rfl
    · have hi : i.val < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hlast (Fin.ext h))
      let i' : Fin d := ⟨i.val, hi⟩
      have hi' : i'.castSucc = i := Fin.ext rfl
      have hcast : ∀ j : Fin d, flipAt I i j.castSucc = flipAt (fun k : Fin d => I k.castSucc) i' j := by
        intro j
        simp only [flipAt]
        by_cases hj : j = i'
        · subst hj; rw [if_pos hi', if_pos rfl]
        · rw [if_neg (fun h => hj (Fin.ext (by have := congrArg Fin.val h; exact this))), if_neg hj]
      have hlast' : flipAt I i (Fin.last d) = I (Fin.last d) := by
        have hne : Fin.last d ≠ i := fun h => hlast h.symm
        simp only [flipAt, if_neg hne]
      rw [boolCount_congr hcast, hlast']
      have hsub := ih (fun k : Fin d => I k.castSucc) i'
      have hIi : I i'.castSucc = I i := by rw [hi']
      rw [hIi] at hsub
      omega

private theorem clifford_step_deg {d p : Nat} (i : Fin d) (b : CliffordBasis d p) :
    boolCount (cliffordStepSubset b.subset i) + 2 * cliffordStepPow b.subset b.hPow i = p + 1 := by
  unfold cliffordStepSubset cliffordStepPow
  have hflip := boolCount_flipAt b.subset i
  have hdeg := b.degEq
  cases h : b.subset i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hflip ⊢ <;> omega

private theorem flipAt_self {d : Nat} (I : Fin d → Bool) (i : Fin d) :
    flipAt (flipAt I i) i = I := by
  funext j
  simp only [flipAt]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private theorem flipAt_comm {d : Nat} (I : Fin d → Bool) (i j : Fin d) :
    flipAt (flipAt I i) j = flipAt (flipAt I j) i := by
  funext k
  simp only [flipAt]
  by_cases hkj : k = j <;> by_cases hki : k = i
  · subst hkj; subst hki; simp
  · subst hkj; simp [hki]
  · subst hki; simp [hkj]
  · simp [hkj, hki]

private theorem countBefore_flipAt_self {d : Nat} (I : Fin d → Bool) (i : Fin d) :
    countBefore (flipAt I i) i = countBefore I i := by
  unfold countBefore
  apply boolCount_congr
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · simp [flipAt, hji]

private theorem countBefore_flipAt_gt {d : Nat} (I : Fin d → Bool) {i j : Fin d} (hij : j.val < i.val) :
    countBefore (flipAt I i) j = countBefore I j := by
  unfold countBefore
  apply boolCount_congr
  intro k
  by_cases hki : k = i
  · subst hki
    have hlt : ¬ (k.val < j.val) := by omega
    simp [hlt]
  · simp [flipAt, hki]

private theorem countBefore_flipAt_lt {d : Nat} (I : Fin d → Bool) {i j : Fin d} (hij : i.val < j.val) :
    countBefore (flipAt I i) j + (if I i then 1 else 0) =
      countBefore I j + (if I i then 0 else 1) := by
  unfold countBefore
  have hstep : (fun k : Fin d => decide (k.val < j.val) && flipAt I i k) =
      flipAt (fun k : Fin d => decide (k.val < j.val) && I k) i := by
    funext k
    simp only [flipAt]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]
  rw [hstep]
  have hflip := boolCount_flipAt (fun k : Fin d => decide (k.val < j.val) && I k) i
  simp only [hij, decide_true, Bool.true_and] at hflip
  exact hflip

private theorem paritySign_flip_parity {a b : Nat} (h : a + 1 = b ∨ b + 1 = a) :
    paritySign a = - paritySign b := by
  unfold paritySign
  rcases h with rfl | rfl
  · by_cases ha : a % 2 = 0
    · have h1 : (a + 1) % 2 ≠ 0 := by omega
      simp [ha, h1]
    · have h1 : (a + 1) % 2 = 0 := by omega
      simp [ha, h1]
  · by_cases hb : b % 2 = 0
    · have h1 : (b + 1) % 2 ≠ 0 := by omega
      simp [hb, h1]
    · have h1 : (b + 1) % 2 = 0 := by omega
      simp [hb, h1]

private theorem intSmul_neg_sign {K : Type} (R : CommRingWithHalf K) (n : Nat) (x : K) :
    intSmul R (- paritySign n) x = R.neg (intSmul R (paritySign n) x) := by
  unfold intSmul paritySign
  by_cases h : n % 2 = 0
  · simp [h]
  · simp [h, neg_neg R]

private theorem intSmul_mul_parity {K : Type} (R : CommRingWithHalf K) (a b : Nat) (x : K) :
    intSmul R (paritySign a) (intSmul R (paritySign b) x) =
      intSmul R (paritySign (a + b)) x := by
  unfold intSmul paritySign
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab, neg_neg R]

private theorem intSmul_mul_right {K : Type} (R : CommRingWithHalf K) (s : Int) (x y : K) :
    intSmul R s (R.mul x y) = R.mul x (intSmul R s y) := by
  unfold intSmul
  by_cases h1 : s = 1
  · simp [h1]
  · by_cases h2 : s = -1
    · simp [h2, mul_neg R]
    · simp [h1, h2, mul_zero R]

private theorem intSmul_finSum {K : Type} (R : CommRingWithHalf K) {n : Nat}
    (s : Int) (f : Fin n → K) :
    intSmul R s (finSum R f) = finSum R (fun i => intSmul R s (f i)) := by
  unfold intSmul
  by_cases h1 : s = 1
  · simp [h1]
  · by_cases h2 : s = -1
    · simp [h2, finSum_neg R]
    · simp [h1, h2, finSum_zero R]

private theorem finSum_skew_zero {K : Type} (R : CommRingWithHalf K) {d : Nat}
    (f : Fin d → Fin d → K)
    (hdiag : ∀ i, f i i = R.zero)
    (hskew : ∀ i j, i ≠ j → f j i = R.neg (f i j)) :
    finSum R (fun i => finSum R (fun j => f i j)) = R.zero := by
  let S := finSum R (fun i => finSum R (fun j => f i j))
  have hS : R.add S S = R.zero := by
    have hcomm : S = finSum R (fun i => finSum R (fun j => f j i)) := finSum_comm R f
    calc R.add S S
        = R.add (finSum R (fun i => finSum R (fun j => f i j)))
                (finSum R (fun i => finSum R (fun j => f j i))) := by rw [← hcomm]
      _ = finSum R (fun i => finSum R (fun j => R.add (f i j) (f j i))) := by
            rw [← finSum_add R]
            apply finSum_congr R; intro i; rw [← finSum_add R]
      _ = finSum R (fun _ => R.zero) := by
            apply finSum_congr R; intro i
            rw [finSum_congr R (g := fun _ => R.zero)]
            · exact finSum_zero R d
            · intro j
              by_cases hij : i = j
              · subst hij; rw [hdiag i, R.zero_add]
              · rw [hskew i j hij, R.add_neg]
      _ = R.zero := finSum_zero R d
  have h2 : R.mul (R.add R.one R.one) S = R.zero := by
    rw [right_distrib R, R.one_mul, hS]
  have h3 := congrArg (R.mul R.half) h2
  rw [← R.mul_assoc, R.mul_comm R.half, R.two_mul_half, R.one_mul, mul_zero R] at h3
  exact h3

private theorem cliffordBasis_ext {d p : Nat} {b1 b2 : CliffordBasis d p}
    (hs : b1.subset = b2.subset) (hk : b1.hPow = b2.hPow) : b1 = b2 := by
  cases b1; cases b2; cases hs; cases hk; rfl

private theorem koszulDiff_sq_zero {B : Type} (RB : CommRingWithHalf B) {d : Nat}
    (x : Fin d → B) (hq : finSum RB (fun i => RB.mul (x i) (x i)) = RB.zero)
    (p : Nat) (α : CliffordBasis d (p + 2) → B) (b : CliffordBasis d p) :
    koszulDiff RB x (clifford_step_deg (d := d) (p := p))
      (koszulDiff RB x (clifford_step_deg (d := d) (p := p + 1)) α) b = RB.zero := by
  unfold koszulDiff
  have hexp : ∀ i : Fin d,
      intSmul RB (cliffordStepSign b.subset i)
        (RB.mul (x i)
          (finSum RB (fun j : Fin d =>
            intSmul RB (cliffordStepSign (cliffordMulIndex i b (clifford_step_deg i b)).subset j)
              (RB.mul (x j) (α (cliffordMulIndex j (cliffordMulIndex i b (clifford_step_deg i b))
                (clifford_step_deg j _))))))) =
      finSum RB (fun j : Fin d =>
        intSmul RB (paritySign (countBefore b.subset i + countBefore (flipAt b.subset i) j))
          (RB.mul (RB.mul (x i) (x j))
            (α (cliffordMulIndex j (cliffordMulIndex i b (clifford_step_deg i b))
              (clifford_step_deg j _))))) := by
    intro i
    rw [← finSum_smul RB, intSmul_finSum RB]
    apply finSum_congr RB
    intro j
    unfold cliffordStepSign
    rw [← intSmul_mul_right RB, intSmul_mul_parity RB, ← RB.mul_assoc]
    rfl
  rw [finSum_congr RB hexp]
  let term : Fin d → Fin d → B := fun i j =>
    intSmul RB (paritySign (countBefore b.subset i + countBefore (flipAt b.subset i) j))
      (RB.mul (RB.mul (x i) (x j))
        (α (cliffordMulIndex j (cliffordMulIndex i b (clifford_step_deg i b))
          (clifford_step_deg j _))))
  have hsplit : finSum RB (fun i => finSum RB (fun j => term i j)) =
      RB.add
        (finSum RB (fun i => term i i))
        (finSum RB (fun i => finSum RB (fun j => if i = j then RB.zero else term i j))) := by
    rw [← finSum_add RB]
    apply finSum_congr RB
    intro i
    have hrow : finSum RB (fun j => term i j) =
        RB.add (term i i) (finSum RB (fun j => if i = j then RB.zero else term i j)) := by
      have h1 : finSum RB (fun j => term i j) =
          RB.add (finSum RB (fun j => if j = i then term i i else RB.zero))
                 (finSum RB (fun j => if i = j then RB.zero else term i j)) := by
        rw [← finSum_add RB]
        apply finSum_congr RB
        intro j
        by_cases hji : j = i
        · subst hji; simp [add_zero RB]
        · have hij : i ≠ j := fun h => hji h.symm
          simp [hji, hij, RB.zero_add]
      rw [h1, finSum_ite_eq RB i (term i i)]
    exact hrow
  rw [hsplit]
  have hdiag : finSum RB (fun i => term i i) = RB.zero := by
    have hb_deg : boolCount b.subset + 2 * (b.hPow + 1) = p + 2 := by
      have := b.degEq; omega
    let bTop : CliffordBasis d (p + 2) := ⟨b.subset, b.hPow + 1, hb_deg⟩
    have hdiag_eq : ∀ i : Fin d, term i i = RB.mul (α bTop) (RB.mul (x i) (x i)) := by
      intro i
      dsimp only [term]
      rw [countBefore_flipAt_self]
      have heven : (countBefore b.subset i + countBefore b.subset i) % 2 = 0 := by omega
      have hsign : paritySign (countBefore b.subset i + countBefore b.subset i) = 1 := by
        simp [paritySign, heven]
      have hidx : cliffordMulIndex i (cliffordMulIndex i b (clifford_step_deg i b))
          (clifford_step_deg i _) = bTop := by
        apply cliffordBasis_ext
        · exact flipAt_self b.subset i
        · simp only [cliffordMulIndex, cliffordStepPow, cliffordStepSubset, flipAt]
          cases b.subset i <;> rfl
      rw [hsign, hidx]
      simp only [intSmul, ↓reduceIte, RB.mul_comm]
    rw [finSum_congr RB hdiag_eq, finSum_smul RB, hq, mul_zero RB]
  have hoff : finSum RB (fun i => finSum RB (fun j => if i = j then RB.zero else term i j)) = RB.zero := by
    apply finSum_skew_zero RB
    · intro i; simp
    · intro i j hij
      have hji : j ≠ i := fun h => hij h.symm
      simp only [if_neg hij, if_neg hji]
      dsimp only [term]
      have hidx : cliffordMulIndex i (cliffordMulIndex j b (clifford_step_deg j b))
          (clifford_step_deg i _) =
          cliffordMulIndex j (cliffordMulIndex i b (clifford_step_deg i b))
          (clifford_step_deg j _) := by
        apply cliffordBasis_ext
        · exact flipAt_comm b.subset j i
        · simp only [cliffordMulIndex, cliffordStepPow, cliffordStepSubset, flipAt,
            if_neg hij, if_neg hji]
          cases b.subset i <;> cases b.subset j <;> rfl
      have hpar : paritySign (countBefore b.subset j + countBefore (flipAt b.subset j) i) =
          - paritySign (countBefore b.subset i + countBefore (flipAt b.subset i) j) := by
        apply paritySign_flip_parity
        have hlt_or : i.val < j.val ∨ j.val < i.val := by
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        rcases hlt_or with hlt | hgt
        · have h1 := countBefore_flipAt_gt b.subset hlt
          have h2 := countBefore_flipAt_lt b.subset hlt
          rw [h1]
          cases hb : b.subset i <;> simp [hb] at h2 <;> omega
        · have h1 := countBefore_flipAt_gt b.subset hgt
          have h2 := countBefore_flipAt_lt b.subset hgt
          rw [h1]
          cases hb : b.subset j <;> simp [hb] at h2 <;> omega
      rw [hidx, RB.mul_comm (x j) (x i), hpar, intSmul_neg_sign RB]
  rw [hdiag, hoff, RB.zero_add]

private theorem koszulDiff_eq_tateDiff {B : Type} (RB : CommRingWithHalf B) {d p : Nat}
    (x : Fin d → B) (α : CliffordBasis d (p + 1) → B) (b : CliffordBasis d p) :
    koszulDiff RB x (clifford_step_deg (d := d) (p := p)) α b =
      tateDiff RB x (clifford_step_deg (d := d) (p := p)) α b := by
  unfold koszulDiff tateDiff cliffordStepSign
  exact finSum_split_bool RB b.subset _

/-! ## Part 4: Concrete Exactness for d = 2 and Negative Contrast -/

private theorem q2_quadric_rel {K : Type} (R : CommRingWithHalf K) (r : Nat) (u : Quadric2Piece K r) :
    q2Add R (r + 2) (q2MulX0 R (r + 1) (q2MulX0 R r u)) (q2MulX1 R (r + 1) (q2MulX1 R r u)) =
      q2Zero R (r + 2) := by
  cases r with
  | zero =>
    dsimp only [q2MulX0, q2MulX1, q2Add, q2Zero]
    exact Prod.ext (R.add_neg u) (R.zero_add R.zero)
  | succ r =>
    rcases u with ⟨a, b⟩
    dsimp only [q2MulX0, q2MulX1, q2Add, q2Zero]
    exact Prod.ext (R.add_neg a) (R.add_neg b)

private def k2Homotopy {K : Type} (R : CommRingWithHalf K) :
    (p r : Nat) → Koszul2Term K p (r + 1) → Koszul2Term K (p + 1) r
  | 0, 0, (a, b) => (a, b)
  | 0, r + 1, u => (u, q2Zero R (r + 1))
  | p + 1, 0, ((a0, b0), (a1, b1)) =>
      if (p + 1) % 2 = 1 then (b1, a1) else (a0, b0)
  | p + 1, r + 1, (u0, u1) =>
      if (p + 1) % 2 = 1 then (q2Zero R (r + 1), u1) else (u0, q2Zero R (r + 1))

private theorem k2_exact_p0 {K : Type} (R : CommRingWithHalf K) (r : Nat)
    (x : Koszul2Term K 0 (r + 1)) :
    k2Diff R 0 r (k2Homotopy R 0 r x) = x := by
  cases r with
  | zero =>
    rcases x with ⟨a, b⟩
    dsimp only [k2Homotopy, k2Diff, q2MulX0, q2MulX1, q2Add]
    exact Prod.ext (add_zero R a) (R.zero_add b)
  | succ r =>
    rcases x with ⟨a, b⟩
    dsimp only [k2Homotopy, k2Diff, q2MulX0, q2MulX1, q2Add, q2Zero]
    exact Prod.ext (by rw [neg_zero R, add_zero R]) (add_zero R b)

private theorem k2Diff_succ {K : Type} (R : CommRingWithHalf K) (p r : Nat)
    (u1 u2 : Quadric2Piece K r) :
    k2Diff R (p + 1) r (u1, u2) =
      if (p + 2) % 2 = 0 then
        (q2Add R (r + 1) (q2MulX0 R r u1) (q2Neg R (r + 1) (q2MulX1 R r u2)),
         q2Add R (r + 1) (q2MulX1 R r u1) (q2MulX0 R r u2))
      else
        (q2Add R (r + 1) (q2MulX0 R r u1) (q2MulX1 R r u2),
         q2Add R (r + 1) (q2Neg R (r + 1) (q2MulX1 R r u1)) (q2MulX0 R r u2)) := rfl

private theorem k2Homotopy_succ_zero {K : Type} (R : CommRingWithHalf K) (p : Nat)
    (a0 b0 a1 b1 : K) :
    k2Homotopy R (p + 1) 0 ((a0, b0), (a1, b1)) =
      if (p + 1) % 2 = 1 then (b1, a1) else (a0, b0) := rfl

private theorem k2_exact_top {K : Type} (R : CommRingWithHalf K) (p : Nat)
    (x : Koszul2Term K (p + 1) 0) :
    k2Homotopy R p 0 (k2Diff R p 0 x) = x := by
  cases p with
  | zero =>
    rcases x with ⟨a, b⟩
    dsimp only [k2Diff, k2Homotopy, q2MulX0, q2MulX1, q2Add]
    exact Prod.ext (add_zero R a) (R.zero_add b)
  | succ p =>
    rcases x with ⟨a, b⟩
    by_cases hp : (p + 1) % 2 = 1
    · have hp2 : (p + 2) % 2 = 0 := by omega
      rw [k2Diff_succ, if_pos hp2]
      dsimp only [q2MulX0, q2MulX1, q2Add, q2Neg]
      rw [k2Homotopy_succ_zero, if_pos hp]
      exact Prod.ext (add_zero R a) (R.zero_add b)
    · have hp2 : (p + 2) % 2 ≠ 0 := by omega
      rw [k2Diff_succ, if_neg hp2]
      dsimp only [q2MulX0, q2MulX1, q2Add, q2Neg]
      rw [k2Homotopy_succ_zero, if_neg hp]
      exact Prod.ext (add_zero R a) (R.zero_add b)

private theorem k2_exact_mid {K : Type} (R : CommRingWithHalf K) (p r : Nat)
    (x : Koszul2Term K (p + 1) (r + 1)) :
    k2Add R (p + 1) (r + 1)
      (k2Diff R (p + 1) r (k2Homotopy R (p + 1) r x))
      (k2Homotopy R p (r + 1) (k2Diff R p (r + 1) x)) = x := by
  rcases x with ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩
  cases p with
  | zero =>
    cases r with
    | zero =>
      dsimp only [k2Homotopy, k2Diff, k2Add, q2MulX0, q2MulX1, q2Add, q2Neg, q2Zero]
      simp only [↓reduceIte, add_zero R, R.zero_add, neg_zero R]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl rfl)
      · rw [R.add_comm b1 (R.add a0 (R.neg b1)), R.add_assoc, neg_add R, add_zero R]
      · rw [R.add_comm (R.neg a1) (R.add b0 a1), R.add_assoc, R.add_neg, add_zero R]
    | succ r =>
      dsimp only [k2Homotopy, k2Diff, k2Add, q2MulX0, q2MulX1, q2Add, q2Neg, q2Zero]
      simp only [↓reduceIte, add_zero R, R.zero_add, neg_zero R, neg_neg R]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl rfl)
      · rw [R.add_comm b1 (R.add a0 (R.neg b1)), R.add_assoc, neg_add R, add_zero R]
      · rw [R.add_comm (R.neg a1) (R.add b0 a1), R.add_assoc, R.add_neg, add_zero R]
  | succ p =>
    by_cases hp : (p + 1) % 2 = 1
    · have hp2 : (p + 2) % 2 = 0 := by omega
      have hp2_ne1 : (p + 2) % 2 ≠ 1 := by omega
      have hp3 : (p + 3) % 2 ≠ 0 := by omega
      cases r with
      | zero =>
        have h1 : k2Diff R (p + 2) 0 (k2Homotopy R (p + 2) 0 ((a0, b0), (a1, b1))) =
            ((R.add a0 R.zero, R.add R.zero b0),
             (R.add (R.neg R.zero) b0, R.add (R.neg a0) R.zero)) := by
          have hs : k2Homotopy R (p + 2) 0 ((a0, b0), (a1, b1)) = (a0, b0) := if_neg hp2_ne1
          rw [hs]
          exact if_neg hp3
        have h2 : k2Homotopy R (p + 1) 1 (k2Diff R (p + 1) 1 ((a0, b0), (a1, b1))) =
            ((R.zero, R.zero), (R.add (R.neg b0) a1, R.add a0 b1)) := by
          have hd : k2Diff R (p + 1) 1 ((a0, b0), (a1, b1)) =
              ((R.add a0 (R.neg (R.neg b1)), R.add b0 (R.neg a1)),
               (R.add (R.neg b0) a1, R.add a0 b1)) := if_pos hp2
          rw [hd]
          exact if_pos hp
        refine Eq.trans (congrArg₂ (k2Add R (p + 2) 1) h1 h2) ?_
        dsimp only [k2Add, q2Add]
        simp only [add_zero R, R.zero_add, neg_zero R]
        refine Prod.ext (Prod.ext rfl rfl) (Prod.ext ?_ ?_)
        · dsimp only
          rw [← R.add_assoc, R.add_neg, R.zero_add]
        · dsimp only
          rw [← R.add_assoc, neg_add R, R.zero_add]
      | succ r =>
        have h1 : k2Diff R (p + 2) (r + 1) (k2Homotopy R (p + 2) (r + 1) ((a0, b0), (a1, b1))) =
            ((R.add a0 (R.neg R.zero), R.add b0 R.zero),
             (R.add (R.neg (R.neg b0)) R.zero, R.add (R.neg a0) R.zero)) := by
          have hs : k2Homotopy R (p + 2) (r + 1) ((a0, b0), (a1, b1)) = ((a0, b0), (R.zero, R.zero)) := if_neg hp2_ne1
          rw [hs]
          exact if_neg hp3
        have h2 : k2Homotopy R (p + 1) (r + 2) (k2Diff R (p + 1) (r + 2) ((a0, b0), (a1, b1))) =
            ((R.zero, R.zero), (R.add (R.neg b0) a1, R.add a0 b1)) := by
          have hd : k2Diff R (p + 1) (r + 2) ((a0, b0), (a1, b1)) =
              ((R.add a0 (R.neg (R.neg b1)), R.add b0 (R.neg a1)),
               (R.add (R.neg b0) a1, R.add a0 b1)) := if_pos hp2
          rw [hd]
          exact if_pos hp
        refine Eq.trans (congrArg₂ (k2Add R (p + 2) (r + 2)) h1 h2) ?_
        dsimp only [k2Add, q2Add]
        simp only [add_zero R, neg_zero R, neg_neg R]
        refine Prod.ext (Prod.ext rfl rfl) (Prod.ext ?_ ?_)
        · dsimp only
          rw [← R.add_assoc, R.add_neg, R.zero_add]
        · dsimp only
          rw [← R.add_assoc, neg_add R, R.zero_add]
    · have hp2 : (p + 2) % 2 = 1 := by omega
      have hp2_ne0 : (p + 2) % 2 ≠ 0 := by omega
      have hp3 : (p + 3) % 2 = 0 := by omega
      cases r with
      | zero =>
        have h1 : k2Diff R (p + 2) 0 (k2Homotopy R (p + 2) 0 ((a0, b0), (a1, b1))) =
            ((R.add b1 (R.neg R.zero), R.add R.zero (R.neg a1)),
             (R.add R.zero a1, R.add b1 R.zero)) := by
          have hs : k2Homotopy R (p + 2) 0 ((a0, b0), (a1, b1)) = (b1, a1) := if_pos hp2
          rw [hs]
          exact if_pos hp3
        have h2 : k2Homotopy R (p + 1) 1 (k2Diff R (p + 1) 1 ((a0, b0), (a1, b1))) =
            ((R.add a0 (R.neg b1), R.add b0 a1), (R.zero, R.zero)) := by
          have hd : k2Diff R (p + 1) 1 ((a0, b0), (a1, b1)) =
              ((R.add a0 (R.neg b1), R.add b0 a1),
               (R.add (R.neg (R.neg b0)) a1, R.add (R.neg a0) b1)) := if_neg hp2_ne0
          rw [hd]
          exact if_neg hp
        refine Eq.trans (congrArg₂ (k2Add R (p + 2) 1) h1 h2) ?_
        dsimp only [k2Add, q2Add]
        simp only [add_zero R, R.zero_add, neg_zero R]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl rfl)
        · dsimp only
          rw [R.add_comm b1, R.add_assoc, neg_add R, add_zero R]
        · dsimp only
          rw [R.add_comm (R.neg a1), R.add_assoc, R.add_neg, add_zero R]
      | succ r =>
        have h1 : k2Diff R (p + 2) (r + 1) (k2Homotopy R (p + 2) (r + 1) ((a0, b0), (a1, b1))) =
            ((R.add R.zero (R.neg (R.neg b1)), R.add R.zero (R.neg a1)),
             (R.add (R.neg R.zero) a1, R.add R.zero b1)) := by
          have hs : k2Homotopy R (p + 2) (r + 1) ((a0, b0), (a1, b1)) = ((R.zero, R.zero), (a1, b1)) := if_pos hp2
          rw [hs]
          exact if_pos hp3
        have h2 : k2Homotopy R (p + 1) (r + 2) (k2Diff R (p + 1) (r + 2) ((a0, b0), (a1, b1))) =
            ((R.add a0 (R.neg b1), R.add b0 a1), (R.zero, R.zero)) := by
          have hd : k2Diff R (p + 1) (r + 2) ((a0, b0), (a1, b1)) =
              ((R.add a0 (R.neg b1), R.add b0 a1),
               (R.add (R.neg (R.neg b0)) a1, R.add (R.neg a0) b1)) := if_neg hp2_ne0
          rw [hd]
          exact if_neg hp
        refine Eq.trans (congrArg₂ (k2Add R (p + 2) (r + 2)) h1 h2) ?_
        dsimp only [k2Add, q2Add]
        simp only [add_zero R, R.zero_add, neg_zero R, neg_neg R]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl rfl)
        · dsimp only
          rw [R.add_comm b1, R.add_assoc, neg_add R, add_zero R]
        · dsimp only
          rw [R.add_comm (R.neg a1), R.add_assoc, R.add_neg, add_zero R]

private def f3Ring : CommRingWithHalf (Fin 3) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  half := ⟨2, by decide⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  two_mul_half := by decide

private theorem negative_contrast :
    ∃ (B : Type) (RB : CommRingWithHalf B) (x : Fin 2 → B)
      (hstep : ∀ (p : Nat) (i : Fin 2) (b : CliffordBasis 2 p),
        boolCount (cliffordStepSubset b.subset i) + 2 * cliffordStepPow b.subset b.hPow i = p + 1)
      (α : CliffordBasis 2 2 → B) (b : CliffordBasis 2 0),
      finSum RB (fun i => RB.mul (x i) (x i)) ≠ RB.zero ∧
      koszulDiff RB x (hstep 0) (koszulDiff RB x (hstep 1) α) b ≠ RB.zero := by
  let x : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let α : CliffordBasis 2 2 → Fin 3 := fun _ => ⟨1, by decide⟩
  let b : CliffordBasis 2 0 := ⟨fun _ => false, 0, rfl⟩
  refine ⟨Fin 3, f3Ring, x, fun _p => clifford_step_deg (d := 2), α, b, ?_, ?_⟩
  · decide
  · decide

end OMA.S_mo_428483.Proof

theorem OMA.solution : type_of% @OMA.S_mo_428483.main :=
  ⟨fun _ R _ hd =>
    ⟨fun N => OMA.S_mo_428483.Proof.priddyDual_quadric_iff_clifford R hd N,
     fun M => OMA.S_mo_428483.Proof.priddyDual_clifford_iff_quadric R hd M,
     fun _ Alg e h hrel => OMA.S_mo_428483.Proof.clifford_h_central R Alg hd e h hrel⟩,
   fun d hd N => OMA.S_mo_428483.Proof.hilbert_koszul_duality d hd N,
   fun _ RB d x _ hq =>
    ⟨fun _ => OMA.S_mo_428483.Proof.clifford_step_deg (d := d),
     fun p α b => OMA.S_mo_428483.Proof.koszulDiff_sq_zero RB x hq p α b,
     fun _p α b => OMA.S_mo_428483.Proof.koszulDiff_eq_tateDiff RB x α b⟩,
   ⟨fun _ R =>
      ⟨fun r u => OMA.S_mo_428483.Proof.q2_quadric_rel R r u,
       ⟨OMA.S_mo_428483.Proof.k2Homotopy R,
        fun r x => OMA.S_mo_428483.Proof.k2_exact_p0 R r x,
        fun p r x => OMA.S_mo_428483.Proof.k2_exact_mid R p r x,
        fun p x => OMA.S_mo_428483.Proof.k2_exact_top R p x⟩⟩,
    OMA.S_mo_428483.Proof.negative_contrast⟩⟩
