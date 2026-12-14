import OMAStatements.S_mo_322498
import Mathlib

-- Problem: mo-322498
-- Upstream: https://mathoverflow.net/questions/322498
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_322498 in
theorem OMA.solution : type_of% @OMA.S_mo_322498.main := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsVeryAmpleF2 adjValF2 interF2 K_F2 divC divF div2C5F divC2F
    decide
  all_goals
    intro K F h2 h3 h5
    have mz : ∀ a, F.mul a F.zero = F.zero := by
      intro a
      have h1 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
        rw [← F.left_distrib, F.zero_add]
      calc F.mul a F.zero = F.add F.zero (F.mul a F.zero) := (F.zero_add _).symm
        _ = F.add (F.add (F.neg (F.mul a F.zero)) (F.mul a F.zero)) (F.mul a F.zero) := by
            rw [F.add_left_neg]
        _ = F.add (F.neg (F.mul a F.zero)) (F.mul a F.zero) := by rw [F.add_assoc, ← h1]
        _ = F.zero := F.add_left_neg _
    have zm : ∀ a, F.mul F.zero a = F.zero := fun a => by rw [F.mul_comm]; exact mz a
    have rd : ∀ a b c, F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
      intro a b c
      rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
    have uniq : ∀ a b, F.add a b = F.zero → b = F.neg a := by
      intro a b h
      calc b = F.add F.zero b := (F.zero_add b).symm
        _ = F.add (F.add (F.neg a) a) b := by rw [F.add_left_neg]
        _ = F.add (F.neg a) (F.add a b) := F.add_assoc _ _ _
        _ = F.neg a := by rw [h, F.add_zero]
    have negneg : ∀ a, F.neg (F.neg a) = a := fun a =>
      (uniq _ _ (F.add_left_neg a)).symm
    have negzero : F.neg F.zero = F.zero := (uniq _ _ (F.zero_add F.zero)).symm
    have negmul : ∀ a b, F.mul (F.neg a) b = F.neg (F.mul a b) := by
      intro a b
      apply uniq
      rw [← rd, F.add_comm, F.add_left_neg, zm]
    let icast : Int → K := fun i =>
      Int.casesOn (motive := fun _ => K) i (fun n => ofNatF F n)
        (fun n => F.neg (ofNatF F (n + 1)))
    have icast_neg : ∀ i, icast (-i) = F.neg (icast i) := by
      intro i
      cases i with
      | ofNat n =>
        cases n with
        | zero => exact negzero.symm
        | succ n => rfl
      | negSucc n => exact (negneg _).symm
    letI R : Lean.Grind.CommRing K :=
      { add := F.add, mul := F.mul, neg := F.neg, sub := fun a b => F.add a (F.neg b),
        natCast := ⟨ofNatF F⟩, ofNat := fun n => ⟨ofNatF F n⟩,
        nsmul := ⟨fun n a => F.mul (ofNatF F n) a⟩, npow := ⟨fun a n => powF F a n⟩,
        intCast := ⟨icast⟩, zsmul := ⟨fun i a => F.mul (icast i) a⟩,
        add_zero := F.add_zero, add_comm := F.add_comm, add_assoc := F.add_assoc,
        mul_assoc := F.mul_assoc,
        mul_one := fun a => by
          show F.mul a (F.add F.zero F.one) = a
          rw [F.zero_add, F.mul_one],
        one_mul := fun a => by
          show F.mul (F.add F.zero F.one) a = a
          rw [F.zero_add, F.one_mul],
        left_distrib := F.left_distrib, right_distrib := rd, zero_mul := zm, mul_zero := mz,
        pow_zero := fun a => by
          show F.one = F.add F.zero F.one
          rw [F.zero_add],
        pow_succ := fun a n => rfl,
        ofNat_succ := fun a => by
          show F.add (ofNatF F a) F.one = F.add (ofNatF F a) (F.add F.zero F.one)
          rw [F.zero_add],
        neg_add_cancel := F.add_left_neg, sub_eq_add_neg := fun a b => rfl,
        neg_zsmul := fun i a => by
          show F.mul (icast (-i)) a = F.neg (F.mul (icast i) a)
          rw [icast_neg, negmul],
        intCast_neg := icast_neg,
        mul_comm := F.mul_comm }
    have hadd : ∀ a b : K, F.add a b = a + b := fun _ _ => rfl
    have hmul : ∀ a b : K, F.mul a b = a * b := fun _ _ => rfl
    have hpow : ∀ (a : K) (n : Nat), powF F a n = a ^ n := fun _ _ => rfl
    have hzero : F.zero = (0 : K) := rfl
    have hone : F.one = (1 : K) := by
      show F.one = F.add F.zero F.one
      rw [F.zero_add]
    have e2 : ofNatF F 2 = (2 : K) := rfl
    have e3 : ofNatF F 3 = (3 : K) := rfl
    have e5 : ofNatF F 5 = (5 : K) := rfl
    have h1 : (1 : K) ≠ 0 := by
      rw [← hone, ← hzero]
      exact fun h => F.zero_ne_one h.symm
    have hnz : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0 := by
      intro a b h
      by_cases ha : a = 0
      · exact Or.inl ha
      · right
        have hi := F.mul_inv_cancel a ha
        have h' : F.mul a b = F.zero := h
        calc b = F.mul F.one b := (F.one_mul b).symm
          _ = F.mul (F.mul (F.inv a) a) b := by rw [F.mul_comm (F.inv a), hi]
          _ = F.mul (F.inv a) (F.mul a b) := F.mul_assoc _ _ _
          _ = 0 := by rw [h', mz]; rfl
    have hpz : ∀ (x : K) (n : Nat), x ^ (n + 1) = 0 → x = 0 := by
      intro x n
      induction n with
      | zero =>
        intro h
        have h' : F.mul F.one x = F.zero := h
        rw [F.one_mul] at h'
        exact h'
      | succ n ih =>
        intro h
        rcases hnz (x ^ (n + 1)) x h with h | h
        · exact ih h
        · exact h
    have hz : ∀ n : Nat, (0 : K) ^ (n + 1) = 0 := fun n => mz _
    have hz2 : (0 : K) ^ 2 = 0 := hz 1
    have hz3 : (0 : K) ^ 3 = 0 := hz 2
    have hz4 : (0 : K) ^ 4 = 0 := hz 3
    have hz5 : (0 : K) ^ 5 = 0 := hz 4
    have hmz' : ∀ a : K, a * 0 = 0 := mz
    have hzm' : ∀ a : K, 0 * a = 0 := zm
    have ha0 : ∀ a : K, a + 0 = a := F.add_zero
    have h0a : ∀ a : K, 0 + a = a := F.zero_add
    simp only [e2, e3, e5, hzero] at h2 h3 h5
    simp only [IsSmoothChart, p1_U10, p1_U10_dx, p1_U10_dy, p1_U00, p1_U00_du, p1_U00_dv,
      p1_U11, p1_U11_dx, p1_U11_dw, p1_U01, p1_U01_du, p1_U01_dw,
      p2_U11, p2_U11_dx, p2_U11_dw, p2_U10, p2_U10_dx, p2_U10_dy, p2_U01, p2_U01_du, p2_U01_dw,
      p2_U00, p2_U00_du, p2_U00_dv, hpow, e2, e3, e5, hadd, hmul, hzero, hone]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hf hdx hdy
      apply h3
      grind
    · intro u v hf hdu hdv
      rcases hnz _ _ hdu with h | h
      · exact h3 h
      rcases hnz _ _ h with h | h
      · have hu : u = 0 := hpz u 1 h
        subst hu
        have hv : 2 * v = 0 := by grind
        rcases hnz _ _ hv with h | h
        · exact h2 h
        subst h
        exact h1 (by simp only [hz2, hz3, hz4, hz5, hmz', hzm', ha0, h0a] at hf; exact hf)
      · subst h
        exact h1 (by simp only [hz2, hz3, hz4, hz5, hmz', hzm', ha0, h0a] at hf; exact hf)
    · intro x w hf hdx hdw
      have h6 : 2 * (3 * w) = 0 := by grind
      rcases hnz _ _ h6 with h | h
      · exact h2 h
      rcases hnz _ _ h with h | h
      · exact h3 h
      subst h
      exact h1 (by simp only [hz2, hz3, hz4, hz5, hmz', hzm', ha0, h0a] at hdw; exact hdw)
    · intro u w hf hdu hdw
      rcases hnz _ _ hdu with h | h
      · exact h3 h
      rcases hnz _ _ h with h | h
      · have hu : u = 0 := hpz u 1 h
        subst hu
        have hv : 2 * w = 0 := by grind
        rcases hnz _ _ hv with h | h
        · exact h2 h
        subst h
        exact h1 (by simp only [hz2, hz3, hz4, hz5, hmz', hzm', ha0, h0a] at hf; exact hf)
      · subst h
        exact h1 (by simp only [hz2, hz3, hz4, hz5, hmz', hzm', ha0, h0a] at hf; exact hf)
    · intro x; grind
    · intro u; grind
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x w hf hdx hdw
      rcases hnz _ _ hdw with h | h
      · exact h2 h
      rcases hnz _ _ h with h | h
      · have hx : x = 0 := by grind
        subst hx
        exact h1 (by simp only [hz2, hz3, hz4, hz5, hmz', hzm', ha0, h0a] at h; exact h)
      · subst h
        exact h1 (by simp only [hz2, hz3, hz4, hz5, hmz', hzm', ha0, h0a] at hdx; exact hdx)
    · intro x y hf hdx hdy
      rcases hnz _ _ hdy with h | h
      · exact h2 h
      rcases hnz _ _ h with h | h
      · subst h
        exact h1 (by simp only [hz2, hz3, hz4, hz5, hmz', hzm', ha0, h0a] at hf; exact hf)
      · subst h
        have h4 : 5 * x ^ 4 = 0 := by grind
        rcases hnz _ _ h4 with h | h
        · exact h5 h
        have hx : x = 0 := hpz x 3 h
        subst hx
        exact h1 (by simp only [hz2, hz3, hz4, hz5, hmz', hzm', ha0, h0a] at hf; exact hf)
    · intro u w hf hdu hdw
      rcases hnz _ _ hdw with h | h
      · exact h2 h
      rcases hnz _ _ h with h | h
      · rw [h] at hf
        exact h1 (by simp only [hz2, hz3, hz4, hz5, hmz', hzm', ha0, h0a] at hf; exact hf)
      · subst h
        exact h1 (by simp only [hz2, hz3, hz4, hz5, hmz', hzm', ha0, h0a] at hf; exact hf)
    · intro u v hf hdu hdv
      rcases hnz _ _ hdu with h | h
      · exact h5 h
      have hu : u = 0 := hpz u 3 h
      rcases hnz _ _ hdv with hv | hv
      · exact h2 hv
      subst hu
      subst hv
      exact h1 (by simp only [hz2, hz3, hz4, hz5, hmz', hzm', ha0, h0a] at hf; exact hf)
    · intro x; grind
    · intro u; grind
    · intro w; grind
    · intro y; grind
