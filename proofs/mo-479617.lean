import OMAStatements.S_mo_479617

open OMA.S_mo_479617

namespace OMA.P_mo_479617

/-! ### Section 1: Ring and field properties of `L = ℚ(√13, √17)` and Galois action -/

private lemma biquad_ext {x y : Biquad}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) :
    x = y := by
  cases x; cases y; simp only at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl

private lemma biquad_zero_eq : (0 : Biquad) = Biquad.zero := rfl

private lemma biquad_add_eq (x y : Biquad) : x + y = Biquad.add x y := rfl

private lemma biquad_mul_assoc (x y z : Biquad) :
    Biquad.mul (Biquad.mul x y) z = Biquad.mul x (Biquad.mul y z) := by
  cases x; cases y; cases z
  apply biquad_ext <;> dsimp only [Biquad.mul] <;> ring

private lemma biquad_mul_comm (x y : Biquad) :
    Biquad.mul x y = Biquad.mul y x := by
  cases x; cases y
  apply biquad_ext <;> dsimp only [Biquad.mul] <;> ring

private lemma biquad_mul_one (x : Biquad) : Biquad.mul x Biquad.one = x := by
  cases x; apply biquad_ext <;> dsimp only [Biquad.mul, Biquad.one] <;> ring

private lemma biquad_one_mul (x : Biquad) : Biquad.mul Biquad.one x = x := by
  cases x; apply biquad_ext <;> dsimp only [Biquad.mul, Biquad.one] <;> ring

private lemma biquad_mul_zero (x : Biquad) : Biquad.mul x Biquad.zero = Biquad.zero := by
  cases x; apply biquad_ext <;> dsimp only [Biquad.mul, Biquad.zero] <;> ring

private lemma biquad_zero_mul (x : Biquad) : Biquad.mul Biquad.zero x = Biquad.zero := by
  cases x; apply biquad_ext <;> dsimp only [Biquad.mul, Biquad.zero] <;> ring

private lemma biquad_mul_add (x y z : Biquad) :
    Biquad.mul x (y + z) = Biquad.mul x y + Biquad.mul x z := by
  cases x; cases y; cases z
  apply biquad_ext <;> dsimp only [biquad_add_eq, Biquad.add, Biquad.mul] <;> ring

private lemma biquad_add_mul (x y z : Biquad) :
    Biquad.mul (x + y) z = Biquad.mul x z + Biquad.mul y z := by
  cases x; cases y; cases z
  apply biquad_ext <;> dsimp only [biquad_add_eq, Biquad.add, Biquad.mul] <;> ring

private lemma biquad_mul_sub (x y z : Biquad) :
    Biquad.mul x (Biquad.sub y z) = Biquad.sub (Biquad.mul x y) (Biquad.mul x z) := by
  cases x; cases y; cases z
  apply biquad_ext <;> dsimp only [Biquad.sub, Biquad.add, Biquad.neg, Biquad.mul] <;> ring

private lemma biquad_sub_mul (x y z : Biquad) :
    Biquad.mul (Biquad.sub x y) z = Biquad.sub (Biquad.mul x z) (Biquad.mul y z) := by
  cases x; cases y; cases z
  apply biquad_ext <;> dsimp only [Biquad.sub, Biquad.add, Biquad.neg, Biquad.mul] <;> ring

private lemma biquad_sub_eq_zero {x y : Biquad} (h : Biquad.sub x y = Biquad.zero) : x = y := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  have h0 : a0 + -b0 = 0 := congrArg Biquad.c0 h
  have h1 : a1 + -b1 = 0 := congrArg Biquad.c1 h
  have h2 : a2 + -b2 = 0 := congrArg Biquad.c2 h
  have h3 : a3 + -b3 = 0 := congrArg Biquad.c3 h
  apply biquad_ext
  · calc a0 = (a0 + -b0) + b0 := by ring
      _ = 0 + b0 := by rw [h0]
      _ = b0 := by ring
  · calc a1 = (a1 + -b1) + b1 := by ring
      _ = 0 + b1 := by rw [h1]
      _ = b1 := by ring
  · calc a2 = (a2 + -b2) + b2 := by ring
      _ = 0 + b2 := by rw [h2]
      _ = b2 := by ring
  · calc a3 = (a3 + -b3) + b3 := by ring
      _ = 0 + b3 := by rw [h3]
      _ = b3 := by ring

private lemma biquad_sub_add_cancel (x y : Biquad) : Biquad.sub (x + y) y = x := by
  cases x; cases y
  apply biquad_ext <;> dsimp only [biquad_add_eq, Biquad.sub, Biquad.add, Biquad.neg] <;> ring

private lemma biquad_sub_sub_eq (a b c d : Biquad) :
    Biquad.sub (a + c) (b + d) = Biquad.sub a b + Biquad.sub c d := by
  cases a; cases b; cases c; cases d
  apply biquad_ext <;> dsimp only [biquad_add_eq, Biquad.sub, Biquad.add, Biquad.neg] <;> ring

private lemma biquad_sub_self (x : Biquad) : Biquad.sub x x = Biquad.zero := by
  cases x
  apply biquad_ext <;> dsimp only [Biquad.sub, Biquad.add, Biquad.neg, Biquad.zero] <;> ring

private lemma biquad_smulQ_zero (q : ℚ) : Biquad.smulQ q Biquad.zero = Biquad.zero := by
  apply biquad_ext <;> dsimp only [Biquad.smulQ, Biquad.zero] <;> ring

private lemma biquad_smulQ_add (q : ℚ) (x y : Biquad) :
    Biquad.smulQ q (x + y) = Biquad.smulQ q x + Biquad.smulQ q y := by
  cases x; cases y
  apply biquad_ext <;> dsimp only [biquad_add_eq, Biquad.add, Biquad.smulQ] <;> ring

private lemma biquad_smulQ_mul_left (q : ℚ) (x y : Biquad) :
    Biquad.mul (Biquad.smulQ q x) y = Biquad.smulQ q (Biquad.mul x y) := by
  cases x; cases y
  apply biquad_ext <;> dsimp only [Biquad.smulQ, Biquad.mul] <;> ring

private lemma biquad_smulQ_mul_right (q : ℚ) (x y : Biquad) :
    Biquad.mul x (Biquad.smulQ q y) = Biquad.smulQ q (Biquad.mul x y) := by
  cases x; cases y
  apply biquad_ext <;> dsimp only [Biquad.smulQ, Biquad.mul] <;> ring

private lemma biquad_mul_sum {ι : Type*} (s : Finset ι) (x : Biquad) (f : ι → Biquad) :
    Biquad.mul x (∑ i ∈ s, f i) = ∑ i ∈ s, Biquad.mul x (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact biquad_mul_zero x
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, biquad_mul_add, ih]

private lemma biquad_sum_mul {ι : Type*} (s : Finset ι) (f : ι → Biquad) (x : Biquad) :
    Biquad.mul (∑ i ∈ s, f i) x = ∑ i ∈ s, Biquad.mul (f i) x := by
  induction s using Finset.cons_induction with
  | empty => exact biquad_zero_mul x
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, biquad_add_mul, ih]

private lemma biquad_smulQ_sum {ι : Type*} (s : Finset ι) (q : ℚ) (f : ι → Biquad) :
    Biquad.smulQ q (∑ i ∈ s, f i) = ∑ i ∈ s, Biquad.smulQ q (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact biquad_smulQ_zero q
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, biquad_smulQ_add, ih]

private lemma biquad_sub_sum {ι : Type*} (s : Finset ι) (f g : ι → Biquad) :
    Biquad.sub (∑ i ∈ s, f i) (∑ i ∈ s, g i) = ∑ i ∈ s, Biquad.sub (f i) (g i) := by
  induction s using Finset.cons_induction with
  | empty => exact biquad_sub_self Biquad.zero
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, biquad_sub_sub_eq, ih]

private lemma biquad_sum_c0 {ι : Type*} (s : Finset ι) (f : ι → Biquad) :
    (∑ i ∈ s, f i).c0 = ∑ i ∈ s, (f i).c0 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f a).c0 + ·) ih

private lemma biquad_sum_c1 {ι : Type*} (s : Finset ι) (f : ι → Biquad) :
    (∑ i ∈ s, f i).c1 = ∑ i ∈ s, (f i).c1 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f a).c1 + ·) ih

private lemma biquad_sum_c2 {ι : Type*} (s : Finset ι) (f : ι → Biquad) :
    (∑ i ∈ s, f i).c2 = ∑ i ∈ s, (f i).c2 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f a).c2 + ·) ih

private lemma biquad_sum_c3 {ι : Type*} (s : Finset ι) (f : ι → Biquad) :
    (∑ i ∈ s, f i).c3 = ∑ i ∈ s, (f i).c3 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f a).c3 + ·) ih

/-! ### Galois group `(ℤ/2)²` properties -/

private lemma slot_cases {P : Slot → Prop}
    (h00 : P (0, 0)) (h01 : P (0, 1)) (h10 : P (1, 0)) (h11 : P (1, 1)) : ∀ γ : Slot, P γ
  | (⟨0, _⟩, ⟨0, _⟩) => h00
  | (⟨0, _⟩, ⟨1, _⟩) => h01
  | (⟨1, _⟩, ⟨0, _⟩) => h10
  | (⟨1, _⟩, ⟨1, _⟩) => h11
  | (⟨_ + 2, h⟩, _) => absurd h (by omega)
  | (_, ⟨_ + 2, h⟩) => absurd h (by omega)

private lemma galMul_self (γ : Slot) : galMul γ γ = (0, 0) := by
  revert γ; decide

private lemma galMul_zero_left (γ : Slot) : galMul (0, 0) γ = γ := by
  revert γ; decide

private lemma galMul_zero_right (γ : Slot) : galMul γ (0, 0) = γ := by
  revert γ; decide

private lemma galMul_assoc (a b c : Slot) : galMul (galMul a b) c = galMul a (galMul b c) := by
  revert a b c; decide

private lemma galMul_comm (a b : Slot) : galMul a b = galMul b a := by
  revert a b; decide

private lemma galMul_left_cancel {γ δ₁ δ₂ : Slot} (h : galMul γ δ₁ = galMul γ δ₂) : δ₁ = δ₂ := by
  have := congrArg (galMul γ) h
  rwa [← galMul_assoc, ← galMul_assoc, galMul_self, galMul_zero_left, galMul_zero_left] at this

private lemma galAct_zero (γ : Slot) : galAct γ Biquad.zero = Biquad.zero := by
  revert γ; refine slot_cases ?_ ?_ ?_ ?_ <;>
    apply biquad_ext <;> simp [galAct, Biquad.zero]

private lemma galAct_id (x : Biquad) : galAct (0, 0) x = x := by
  cases x; apply biquad_ext <;> simp [galAct]

private lemma galAct_add (γ : Slot) (x y : Biquad) :
    galAct γ (x + y) = galAct γ x + galAct γ y := by
  cases x; cases y; revert γ
  refine slot_cases ?_ ?_ ?_ ?_ <;>
    apply biquad_ext <;> simp [biquad_add_eq, Biquad.add, galAct] <;> ring

private lemma galAct_sub (γ : Slot) (x y : Biquad) :
    galAct γ (Biquad.sub x y) = Biquad.sub (galAct γ x) (galAct γ y) := by
  cases x; cases y; revert γ
  refine slot_cases ?_ ?_ ?_ ?_ <;>
    apply biquad_ext <;> simp [Biquad.sub, Biquad.add, Biquad.neg, galAct] <;> ring

private lemma galAct_smulQ (γ : Slot) (q : ℚ) (x : Biquad) :
    galAct γ (Biquad.smulQ q x) = Biquad.smulQ q (galAct γ x) := by
  cases x; revert γ
  refine slot_cases ?_ ?_ ?_ ?_ <;>
    apply biquad_ext <;> simp [Biquad.smulQ, galAct]

private lemma galAct_mul (γ : Slot) (x y : Biquad) :
    galAct γ (Biquad.mul x y) = Biquad.mul (galAct γ x) (galAct γ y) := by
  cases x; cases y; revert γ
  refine slot_cases ?_ ?_ ?_ ?_ <;>
    apply biquad_ext <;> simp [Biquad.mul, galAct] <;> ring

private lemma galAct_comp (γ δ : Slot) (x : Biquad) :
    galAct (galMul γ δ) x = galAct γ (galAct δ x) := by
  cases x; revert γ δ
  refine slot_cases ?_ ?_ ?_ ?_ <;> refine slot_cases ?_ ?_ ?_ ?_ <;>
    apply biquad_ext <;> simp [galMul, galAct]

private lemma galAct_sum {ι : Type*} (s : Finset ι) (γ : Slot) (f : ι → Biquad) :
    galAct γ (∑ i ∈ s, f i) = ∑ i ∈ s, galAct γ (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact galAct_zero γ
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, galAct_add, ih]

/-! ### Constructive irrationality of `√13`, `√17`, `√221` and invertibility in `Biquad` -/

private lemma mod13_sq_zero : ∀ r : Fin 13, (r.1 * r.1) % 13 = 0 → r.1 = 0 := by decide

private lemma mod17_sq_zero : ∀ r : Fin 17, (r.1 * r.1) % 17 = 0 → r.1 = 0 := by decide

private lemma mod13_4sq_zero : ∀ r : Fin 13, (4 * (r.1 * r.1)) % 13 = 0 → r.1 = 0 := by decide

private lemma nat_sq_eq_13_mul (a b : ℕ) (h : a * a = 13 * (b * b)) : a = 0 ∧ b = 0 := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst ha
      have hb : b * b = 0 := by omega
      exact ⟨rfl, (Nat.mul_eq_zero.mp hb).elim id id⟩
    · have ha13 : a % 13 = 0 := by
        have hmod : (a * a) % 13 = 0 := by omega
        have h1 : (a % 13) * (a % 13) % 13 = 0 := by rw [← Nat.mul_mod]; exact hmod
        exact mod13_sq_zero ⟨a % 13, Nat.mod_lt a (by omega)⟩ h1
      rcases Nat.dvd_of_mod_eq_zero ha13 with ⟨a', rfl⟩
      have h2 : b * b = 13 * (a' * a') := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13) (by rw [← h]; ring)
      have hb13 : b % 13 = 0 := by
        have hmod : (b * b) % 13 = 0 := by omega
        have h1 : (b % 13) * (b % 13) % 13 = 0 := by rw [← Nat.mul_mod]; exact hmod
        exact mod13_sq_zero ⟨b % 13, Nat.mod_lt b (by omega)⟩ h1
      rcases Nat.dvd_of_mod_eq_zero hb13 with ⟨b', rfl⟩
      have h3 : a' * a' = 13 * (b' * b') := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13) (by rw [← h2]; ring)
      have hlt' : a' < 13 * a' := by omega
      rcases ih a' hlt' b' h3 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private lemma nat_sq_eq_17_mul (a b : ℕ) (h : a * a = 17 * (b * b)) : a = 0 ∧ b = 0 := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst ha
      have hb : b * b = 0 := by omega
      exact ⟨rfl, (Nat.mul_eq_zero.mp hb).elim id id⟩
    · have ha17 : a % 17 = 0 := by
        have hmod : (a * a) % 17 = 0 := by omega
        have h1 : (a % 17) * (a % 17) % 17 = 0 := by rw [← Nat.mul_mod]; exact hmod
        exact mod17_sq_zero ⟨a % 17, Nat.mod_lt a (by omega)⟩ h1
      rcases Nat.dvd_of_mod_eq_zero ha17 with ⟨a', rfl⟩
      have h2 : b * b = 17 * (a' * a') := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 17) (by rw [← h]; ring)
      have hb17 : b % 17 = 0 := by
        have hmod : (b * b) % 17 = 0 := by omega
        have h1 : (b % 17) * (b % 17) % 17 = 0 := by rw [← Nat.mul_mod]; exact hmod
        exact mod17_sq_zero ⟨b % 17, Nat.mod_lt b (by omega)⟩ h1
      rcases Nat.dvd_of_mod_eq_zero hb17 with ⟨b', rfl⟩
      have h3 : a' * a' = 17 * (b' * b') := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 17) (by rw [← h2]; ring)
      have hlt' : a' < 17 * a' := by omega
      rcases ih a' hlt' b' h3 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private lemma nat_13_sq_eq_17_sq (a b : ℕ) (h : 13 * (a * a) = 17 * (b * b)) : a = 0 ∧ b = 0 := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst ha
      have hb : b * b = 0 := by omega
      exact ⟨rfl, (Nat.mul_eq_zero.mp hb).elim id id⟩
    · have hb13 : b % 13 = 0 := by
        have hmod : (17 * (b * b)) % 13 = 0 := by omega
        have h1 : (4 * ((b % 13) * (b % 13))) % 13 = 0 := by
          have h2 : (17 * (b * b)) % 13 = (4 * ((b % 13) * (b % 13))) % 13 := by
            rw [Nat.mul_mod 17, Nat.mul_mod b b, show 17 % 13 = 4 % 13 by decide,
              ← Nat.mul_mod 4 ((b % 13) * (b % 13)), Nat.mul_mod 4]
          rw [← h2]; exact hmod
        exact mod13_4sq_zero ⟨b % 13, Nat.mod_lt b (by omega)⟩ h1
      rcases Nat.dvd_of_mod_eq_zero hb13 with ⟨b', rfl⟩
      have h2 : a * a = 13 * (17 * (b' * b')) :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13) (by rw [h]; ring)
      have ha13 : a % 13 = 0 := by
        have hmod : (a * a) % 13 = 0 := by omega
        have h1 : (a % 13) * (a % 13) % 13 = 0 := by rw [← Nat.mul_mod]; exact hmod
        exact mod13_sq_zero ⟨a % 13, Nat.mod_lt a (by omega)⟩ h1
      rcases Nat.dvd_of_mod_eq_zero ha13 with ⟨a', rfl⟩
      have h3 : 13 * (a' * a') = 17 * (b' * b') :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13) (by rw [← h2]; ring)
      have hlt' : a' < 13 * a' := by omega
      rcases ih a' hlt' b' h3 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private lemma rat_int_sq_eq (k : ℕ) (p q : ℚ) (h : p ^ 2 = (k : ℚ) * q ^ 2) :
    (p.num * (q.den : ℤ)).natAbs * (p.num * (q.den : ℤ)).natAbs =
      k * ((q.num * (p.den : ℤ)).natAbs * (q.num * (p.den : ℤ)).natAbs) := by
  have hp : p = (p.num : ℚ) / (p.den : ℚ) := (Rat.num_div_den p).symm
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hpd : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [hp, hq] at h
  have hQ : ((p.num * (q.den : ℤ) : ℤ) : ℚ) ^ 2 =
      (k : ℚ) * ((q.num * (p.den : ℤ) : ℤ) : ℚ) ^ 2 := by
    have hmul : (((p.num : ℚ) / (p.den : ℚ)) ^ 2) * ((p.den : ℚ) ^ 2 * (q.den : ℚ) ^ 2) =
        ((k : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) ^ 2) * ((p.den : ℚ) ^ 2 * (q.den : ℚ) ^ 2) :=
      congrArg (· * ((p.den : ℚ) ^ 2 * (q.den : ℚ) ^ 2)) h
    have hL : (((p.num : ℚ) / (p.den : ℚ)) ^ 2) * ((p.den : ℚ) ^ 2 * (q.den : ℚ) ^ 2) =
        ((p.num * (q.den : ℤ) : ℤ) : ℚ) ^ 2 := by
      push_cast
      rw [div_pow]
      calc (p.num : ℚ) ^ 2 / (p.den : ℚ) ^ 2 * ((p.den : ℚ) ^ 2 * (q.den : ℚ) ^ 2)
          = ((p.num : ℚ) ^ 2 / (p.den : ℚ) ^ 2 * (p.den : ℚ) ^ 2) * (q.den : ℚ) ^ 2 := by ring
        _ = (p.num : ℚ) ^ 2 * (q.den : ℚ) ^ 2 := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hpd)]
        _ = ((p.num : ℚ) * (q.den : ℚ)) ^ 2 := by ring
    have hR : ((k : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) ^ 2) * ((p.den : ℚ) ^ 2 * (q.den : ℚ) ^ 2) =
        (k : ℚ) * ((q.num * (p.den : ℤ) : ℤ) : ℚ) ^ 2 := by
      push_cast
      rw [div_pow]
      calc (k : ℚ) * ((q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2) * ((p.den : ℚ) ^ 2 * (q.den : ℚ) ^ 2)
          = (k : ℚ) * ((q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2 * (q.den : ℚ) ^ 2) * (p.den : ℚ) ^ 2 := by ring
        _ = (k : ℚ) * (q.num : ℚ) ^ 2 * (p.den : ℚ) ^ 2 := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hqd)]
        _ = (k : ℚ) * ((q.num : ℚ) * (p.den : ℚ)) ^ 2 := by ring
    rw [← hL, ← hR]; exact hmul
  have hZ : (p.num * (q.den : ℤ)) ^ 2 = (k : ℤ) * (q.num * (p.den : ℤ)) ^ 2 := by
    exact_mod_cast hQ
  have hN : (((p.num * (q.den : ℤ)).natAbs * (p.num * (q.den : ℤ)).natAbs : ℕ) : ℤ) =
      ((k * ((q.num * (p.den : ℤ)).natAbs * (q.num * (p.den : ℤ)).natAbs) : ℕ) : ℤ) := by
    rw [Int.natAbs_mul_self, Nat.cast_mul, Int.natAbs_mul_self, ← sq, ← sq]
    exact hZ
  exact Int.ofNat.inj hN

private lemma rat_sq_eq_13_mul {p q : ℚ} (h : p ^ 2 = 13 * q ^ 2) : p = 0 ∧ q = 0 := by
  have hN := rat_int_sq_eq 13 p q (by simpa using h)
  rcases nat_sq_eq_13_mul _ _ hN with ⟨ha, hb⟩
  have hpn : p.num = 0 := by
    have := Int.natAbs_eq_zero.mp ha
    rcases mul_eq_zero.mp this with h1 | h2
    · exact h1
    · exfalso; exact q.den_nz (Int.ofNat.inj h2)
  have hqn : q.num = 0 := by
    have := Int.natAbs_eq_zero.mp hb
    rcases mul_eq_zero.mp this with h1 | h2
    · exact h1
    · exfalso; exact p.den_nz (Int.ofNat.inj h2)
  exact ⟨Rat.num_eq_zero.mp hpn, Rat.num_eq_zero.mp hqn⟩

private lemma rat_sq_ne_17 (u : ℚ) : u ^ 2 ≠ 17 := by
  intro h
  have h1 : u ^ 2 = (17 : ℚ) * (1 : ℚ) ^ 2 := by rw [h]; ring
  have hN := rat_int_sq_eq 17 u 1 h1
  rcases nat_sq_eq_17_mul _ _ hN with ⟨_, hb⟩
  have h0 : (1 : ℤ) * (u.den : ℤ) = 0 := Int.natAbs_eq_zero.mp hb
  exact u.den_nz (by omega)

private lemma rat_13_sq_ne_17 (v : ℚ) : 13 * v ^ 2 ≠ 17 := by
  intro h
  have hv : v = (v.num : ℚ) / (v.den : ℚ) := (Rat.num_div_den v).symm
  have hvd : (v.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.den_nz
  rw [hv] at h
  have hQ : (13 : ℚ) * (v.num : ℚ) ^ 2 = (17 : ℚ) * (v.den : ℚ) ^ 2 := by
    have := congrArg (· * (v.den : ℚ) ^ 2) h
    have hL : 13 * ((v.num : ℚ) / (v.den : ℚ)) ^ 2 * (v.den : ℚ) ^ 2 = 13 * (v.num : ℚ) ^ 2 := by
      rw [div_pow]
      calc 13 * ((v.num : ℚ) ^ 2 / (v.den : ℚ) ^ 2) * (v.den : ℚ) ^ 2
          = 13 * ((v.num : ℚ) ^ 2 / (v.den : ℚ) ^ 2 * (v.den : ℚ) ^ 2) := by ring
        _ = 13 * (v.num : ℚ) ^ 2 := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hvd)]
    rw [hL] at this; exact this
  have hZ : (13 : ℤ) * v.num ^ 2 = (17 : ℤ) * (v.den : ℤ) ^ 2 := by exact_mod_cast hQ
  have hN : 13 * (v.num.natAbs * v.num.natAbs) = 17 * (v.den * v.den) := by
    have hZ' : ((13 * (v.num.natAbs * v.num.natAbs) : ℕ) : ℤ) =
        ((17 * (v.den * v.den) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.natAbs_mul_self, Nat.cast_mul, Nat.cast_mul, ← sq, ← sq]
      exact hZ
    exact Int.ofNat.inj hZ'
  rcases nat_13_sq_eq_17_sq _ _ hN with ⟨_, hb⟩
  exact v.den_nz hb

private lemma biquad_exists_inv (x : Biquad) (hx : x ≠ Biquad.zero) :
    ∃ y : Biquad, Biquad.mul x y = Biquad.one := by
  let u := Biquad.mul x (galAct (0, 1) x)
  let A : ℚ := x.c0 ^ 2 + 13 * x.c1 ^ 2 - 17 * x.c2 ^ 2 - 221 * x.c3 ^ 2
  let B : ℚ := 2 * x.c0 * x.c1 - 34 * x.c2 * x.c3
  let N : ℚ := A ^ 2 - 13 * B ^ 2
  have hNne : N ≠ 0 := by
    intro hN0
    have hAB : A ^ 2 = 13 * B ^ 2 := sub_eq_zero.mp hN0
    rcases rat_sq_eq_13_mul hAB with ⟨hA0, hB0⟩
    by_cases h23 : x.c2 = 0 ∧ x.c3 = 0
    · rcases h23 with ⟨hc2, hc3⟩
      have h01 : x.c0 ^ 2 + 13 * x.c1 ^ 2 = 0 := by
        calc x.c0 ^ 2 + 13 * x.c1 ^ 2 = A + 17 * x.c2 ^ 2 + 221 * x.c3 ^ 2 := by dsimp only [A]; ring
          _ = 0 + 17 * 0 ^ 2 + 221 * 0 ^ 2 := by rw [hA0, hc2, hc3]
          _ = 0 := by ring
      have hnn0 : (0 : ℚ) ≤ x.c0 ^ 2 := sq_nonneg x.c0
      have hnn1 : (0 : ℚ) ≤ 13 * x.c1 ^ 2 := mul_nonneg (by decide) (sq_nonneg x.c1)
      have hsq0 : x.c0 ^ 2 = 0 := (add_eq_zero_iff_of_nonneg hnn0 hnn1).mp h01 |>.1
      have hsq1 : 13 * x.c1 ^ 2 = 0 := (add_eq_zero_iff_of_nonneg hnn0 hnn1).mp h01 |>.2
      have hc0 : x.c0 = 0 := sq_eq_zero_iff.mp hsq0
      have hc1 : x.c1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq1).resolve_left (by decide))
      exact hx (biquad_ext hc0 hc1 hc2 hc3)
    · have hDne : x.c2 ^ 2 - 13 * x.c3 ^ 2 ≠ 0 := by
        intro hD0
        exact h23 (rat_sq_eq_13_mul (sub_eq_zero.mp hD0))
      let D : ℚ := x.c2 ^ 2 - 13 * x.c3 ^ 2
      let P : ℚ := x.c0 * x.c2 - 13 * x.c1 * x.c3
      let Q : ℚ := x.c1 * x.c2 - x.c0 * x.c3
      let p : ℚ := P / D
      let q : ℚ := Q / D
      have hPQ1 : P ^ 2 + 13 * Q ^ 2 = 17 * D ^ 2 := by
        have hid : P ^ 2 + 13 * Q ^ 2 - 17 * D ^ 2 =
            A * (x.c2 ^ 2 + 13 * x.c3 ^ 2) - 26 * B * x.c2 * x.c3 := by
          dsimp only [P, Q, D, A, B]; ring
        rw [hA0, hB0] at hid
        calc P ^ 2 + 13 * Q ^ 2 = (P ^ 2 + 13 * Q ^ 2 - 17 * D ^ 2) + 17 * D ^ 2 := by ring
          _ = (0 * (x.c2 ^ 2 + 13 * x.c3 ^ 2) - 26 * 0 * x.c2 * x.c3) + 17 * D ^ 2 := by rw [hid]
          _ = 17 * D ^ 2 := by ring
      have hPQ2 : 2 * P * Q = 0 := by
        have hid : 2 * P * Q = B * (x.c2 ^ 2 + 13 * x.c3 ^ 2) - 2 * A * x.c2 * x.c3 := by
          dsimp only [P, Q, A, B]; ring
        rw [hid, hA0, hB0]; ring
      have hPQ0 : P * Q = 0 := by
        have : (2 : ℚ) * (P * Q) = 0 := by rw [← mul_assoc]; exact hPQ2
        exact (mul_eq_zero.mp this).resolve_left (by decide)
      have hpq1 : p ^ 2 + 13 * q ^ 2 = 17 := by
        dsimp only [p, q]
        rw [div_pow, div_pow]
        have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hDne
        calc P ^ 2 / D ^ 2 + 13 * (Q ^ 2 / D ^ 2)
            = (P ^ 2 + 13 * Q ^ 2) / D ^ 2 := by ring
          _ = (17 * D ^ 2) / D ^ 2 := by rw [hPQ1]
          _ = 17 := mul_div_cancel_right₀ 17 hD2
      rcases mul_eq_zero.mp hPQ0 with hP0 | hQ0
      · have hp0 : p = 0 := by dsimp only [p]; rw [hP0, zero_div]
        rw [hp0] at hpq1
        exact rat_13_sq_ne_17 q (by calc 13 * q ^ 2 = 0 ^ 2 + 13 * q ^ 2 := by ring
          _ = 17 := hpq1)
      · have hq0 : q = 0 := by dsimp only [q]; rw [hQ0, zero_div]
        rw [hq0] at hpq1
        exact rat_sq_ne_17 p (by calc p ^ 2 = p ^ 2 + 13 * 0 ^ 2 := by ring
          _ = 17 := hpq1)
  let adj : Biquad := Biquad.mul (galAct (0, 1) x) (galAct (1, 0) u)
  refine ⟨Biquad.smulQ N⁻¹ adj, ?_⟩
  rw [biquad_smulQ_mul_right]
  have hProd : Biquad.mul x adj = Biquad.smulQ N Biquad.one := by
    dsimp only [adj, u, N, A, B]
    cases x
    apply biquad_ext <;> simp [Biquad.mul, galAct, Biquad.smulQ, Biquad.one] <;> ring
  rw [hProd]
  apply biquad_ext
  · dsimp only [Biquad.smulQ, Biquad.one]
    rw [mul_one, inv_mul_cancel₀ hNne]
  · dsimp only [Biquad.smulQ, Biquad.one]; ring
  · dsimp only [Biquad.smulQ, Biquad.one]; ring
  · dsimp only [Biquad.smulQ, Biquad.one]; ring

/-! ### Section 2: Explicit 1024-element `ℚ`-basis of `W_1^Γ` -/

private def biquadCoord : Fin 4 → Biquad → ℚ
  | ⟨0, _⟩, x => x.c0
  | ⟨1, _⟩, x => x.c1
  | ⟨2, _⟩, x => x.c2
  | ⟨3, _⟩, x => x.c3

private lemma biquad_expand (x : Biquad) :
    x = ∑ α : Fin 4, Biquad.smulQ (biquadCoord α x) (biquadBasis α) := by
  rw [Fin.sum_univ_four]
  cases x
  apply biquad_ext <;>
    dsimp only [biquad_add_eq, Biquad.add, Biquad.smulQ, biquadCoord, biquadBasis] <;> ring

private lemma w1Basis_in_W1Gamma (p : Fin 4 × Idx4) : IsInW1Gamma (w1Basis p) := by
  intro δ
  funext γ j
  dsimp only [galActW1, w1Basis]
  by_cases hj : j = p.2
  · rw [if_pos hj, if_pos hj, ← galAct_comp, ← galMul_assoc, galMul_self, galMul_zero_left]
  · rw [if_neg hj, if_neg hj, galAct_zero]

private lemma w1LinComb_eval (c : Fin 4 × Idx4 → ℚ) (γ : Slot) (j : Idx4) :
    w1LinComb c γ j = ∑ α : Fin 4, Biquad.smulQ (c (α, j)) (galAct γ (biquadBasis α)) := by
  unfold w1LinComb
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Finset.sum_eq_single j]
  · simp [w1Basis]
  · intro i _ hij
    simp [w1Basis, Ne.symm hij, biquad_smulQ_zero, biquad_zero_eq]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma w1Gamma_span (w : W1Space) (hw : IsInW1Gamma w) :
    ∃ c : Fin 4 × Idx4 → ℚ, w = w1LinComb c := by
  refine ⟨fun p => biquadCoord p.1 (w (0, 0) p.2), ?_⟩
  funext γ j
  rw [w1LinComb_eval]
  have hγ : w γ j = galAct γ (w (0, 0) j) := by
    have h1 := congrFun (congrFun (hw γ) γ) j
    dsimp only [galActW1] at h1
    rw [galMul_self] at h1
    exact h1.symm
  rw [hγ]
  conv_lhs => rw [biquad_expand (w (0, 0) j)]
  rw [galAct_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  exact galAct_smulQ γ _ _

private lemma w1Gamma_linIndep (c : Fin 4 × Idx4 → ℚ)
    (hc : w1LinComb c = (fun _ _ => Biquad.zero)) (p : Fin 4 × Idx4) : c p = 0 := by
  rcases p with ⟨α, j⟩
  have h0 : w1LinComb c (0, 0) j = Biquad.zero := congrFun (congrFun hc (0, 0)) j
  rw [w1LinComb_eval] at h0
  have h1 : ∑ β : Fin 4, Biquad.smulQ (c (β, j)) (biquadBasis β) = Biquad.zero := by
    simpa only [galAct_id] using h0
  rw [Fin.sum_univ_four] at h1
  match α with
  | ⟨0, _⟩ =>
    have h := congrArg Biquad.c0 h1
    dsimp only [biquad_add_eq, Biquad.add, Biquad.smulQ, biquadBasis, Biquad.zero] at h
    calc c (0, j) = c (0, j) * 1 + c (1, j) * 0 + c (2, j) * 0 + c (3, j) * 0 := by ring
      _ = 0 := h
  | ⟨1, _⟩ =>
    have h := congrArg Biquad.c1 h1
    dsimp only [biquad_add_eq, Biquad.add, Biquad.smulQ, biquadBasis, Biquad.zero] at h
    calc c (1, j) = c (0, j) * 0 + c (1, j) * 1 + c (2, j) * 0 + c (3, j) * 0 := by ring
      _ = 0 := h
  | ⟨2, _⟩ =>
    have h := congrArg Biquad.c2 h1
    dsimp only [biquad_add_eq, Biquad.add, Biquad.smulQ, biquadBasis, Biquad.zero] at h
    calc c (2, j) = c (0, j) * 0 + c (1, j) * 0 + c (2, j) * 1 + c (3, j) * 0 := by ring
      _ = 0 := h
  | ⟨3, _⟩ =>
    have h := congrArg Biquad.c3 h1
    dsimp only [biquad_add_eq, Biquad.add, Biquad.smulQ, biquadBasis, Biquad.zero] at h
    calc c (3, j) = c (0, j) * 0 + c (1, j) * 0 + c (2, j) * 0 + c (3, j) * 1 := by ring
      _ = 0 := h

/-! ### Section 3: Group action `groupActW0` and exact kernel `R^1_{L/ℚ} μ_4(A)` -/

private lemma prod_matOne_eq {A : Type*} [CommRing A] (i j : Idx4) :
    (∏ δ : Slot, (matOne (R := A)) (i δ) (j δ)) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact Finset.prod_eq_one (fun δ _ => by simp [matOne])
  · rw [if_neg hij]
    have hne : ∃ δ : Slot, i δ ≠ j δ := by
      by_contra hall
      apply hij
      funext δ
      by_contra h
      exact hall ⟨δ, h⟩
    rcases hne with ⟨δ₀, hδ₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ δ₀) (by simp [matOne, hδ₀])

private lemma groupActW0_one {A : Type*} [CommRing A] (w : W0Space A) :
    groupActW0 (fun _ => matOne) w = w := by
  funext i
  unfold groupActW0
  rw [Finset.sum_eq_single i]
  · rw [prod_matOne_eq, if_pos rfl, one_mul]
  · intro j _ hji
    rw [prod_matOne_eq, if_neg (Ne.symm hji), zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma groupActW0_mul {A : Type*} [CommRing A]
    (g h : Slot → Mat4 A) (w : W0Space A) :
    groupActW0 (fun δ => matMul (g δ) (h δ)) w = groupActW0 g (groupActW0 h w) := by
  funext i
  unfold groupActW0 matMul
  have hExpand : ∀ j : Idx4,
      (∏ δ : Slot, ∑ k : Fin 4, g δ (i δ) k * h δ k (j δ)) =
      ∑ m : Idx4, (∏ δ : Slot, g δ (i δ) (m δ)) * (∏ δ : Slot, h δ (m δ) (j δ)) := by
    intro j
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.prod_mul_distrib]
  simp_rw [hExpand, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

private lemma det4_scalar {A : Type*} [CommRing A] (lam : A) :
    det4 (fun i j : Fin 4 => if i = j then lam else 0) = lam ^ 4 := by
  simp [det4, det3, det2, minor0, Fin.succAbove]
  ring

private lemma groupActW0_ker {A : Type*} [CommRing A]
    (g : Slot → Mat4 A) (hdet : ∀ δ, det4 (g δ) = 1) :
    (∀ w : W0Space A, groupActW0 g w = w) ↔
      ∃ lam : Slot → A,
        (∀ δ i j, g δ i j = if i = j then lam δ else 0) ∧
        (∀ δ, lam δ ^ 4 = 1) ∧
        (∏ δ : Slot, lam δ) = 1 := by
  constructor
  · intro hAct
    have hProd : ∀ i j : Idx4, (∏ δ : Slot, g δ (i δ) (j δ)) = if i = j then 1 else 0 := by
      intro i j
      let ej : W0Space A := fun k => if k = j then 1 else 0
      have h1 := congrFun (hAct ej) i
      unfold groupActW0 at h1
      rw [Finset.sum_eq_single j] at h1
      · simpa [ej] using h1
      · intro k _ hkj; simp [ej, hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hOff : ∀ (δ₀ : Slot) (a b : Fin 4), a ≠ b → g δ₀ a b = 0 := by
      intro δ₀ a b hab
      let j : Idx4 := fun _ => b
      let i : Idx4 := Function.update j δ₀ a
      have hij : i ≠ j := by
        intro hEq
        have := congrFun hEq δ₀
        simp [i, j] at this
        exact hab this
      have h0 : (∏ δ : Slot, g δ (i δ) (j δ)) = 0 := by rw [hProd i j, if_neg hij]
      have h1 : (∏ δ : Slot, g δ (j δ) (j δ)) = 1 := by rw [hProd j j, if_pos rfl]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ δ₀)] at h0 h1
      have hErase : (∏ δ ∈ Finset.univ.erase δ₀, g δ (i δ) (j δ)) =
          ∏ δ ∈ Finset.univ.erase δ₀, g δ (j δ) (j δ) := by
        refine Finset.prod_congr rfl (fun δ hδ => ?_)
        have hne : δ ≠ δ₀ := (Finset.mem_erase.mp hδ).1
        simp [i, hne]
      rw [hErase] at h0
      have hiδ : i δ₀ = a := Function.update_self δ₀ a j
      rw [hiδ] at h0
      calc g δ₀ a b
          = g δ₀ a b * 1 := (mul_one _).symm
        _ = g δ₀ a b * (g δ₀ (j δ₀) (j δ₀) * ∏ δ ∈ Finset.univ.erase δ₀, g δ (j δ) (j δ)) := by
            rw [h1]
        _ = g δ₀ (j δ₀) (j δ₀) * (g δ₀ a b * ∏ δ ∈ Finset.univ.erase δ₀, g δ (j δ) (j δ)) := by
            ring
        _ = g δ₀ (j δ₀) (j δ₀) * 0 := by rw [h0]
        _ = 0 := mul_zero _
    have hDiag : ∀ (δ₀ : Slot) (a : Fin 4), g δ₀ a a = g δ₀ 0 0 := by
      intro δ₀ a
      let j : Idx4 := fun _ => 0
      let i : Idx4 := Function.update j δ₀ a
      have h1 : (∏ δ : Slot, g δ (i δ) (i δ)) = 1 := by rw [hProd i i, if_pos rfl]
      have h2 : (∏ δ : Slot, g δ (j δ) (j δ)) = 1 := by rw [hProd j j, if_pos rfl]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ δ₀)] at h1 h2
      have hErase : (∏ δ ∈ Finset.univ.erase δ₀, g δ (i δ) (i δ)) =
          ∏ δ ∈ Finset.univ.erase δ₀, g δ (j δ) (j δ) := by
        refine Finset.prod_congr rfl (fun δ hδ => ?_)
        have hne : δ ≠ δ₀ := (Finset.mem_erase.mp hδ).1
        simp [i, hne]
      rw [hErase] at h1
      have hiδ : i δ₀ = a := Function.update_self δ₀ a j
      rw [hiδ] at h1
      calc g δ₀ a a
          = g δ₀ a a * 1 := (mul_one _).symm
        _ = g δ₀ a a * (g δ₀ 0 0 * ∏ δ ∈ Finset.univ.erase δ₀, g δ (j δ) (j δ)) := by
            rw [h2]
        _ = (g δ₀ a a * ∏ δ ∈ Finset.univ.erase δ₀, g δ (j δ) (j δ)) * g δ₀ 0 0 := by
            ring
        _ = 1 * g δ₀ 0 0 := by rw [h1]
        _ = g δ₀ 0 0 := one_mul _
    refine ⟨fun δ => g δ 0 0, ?_, ?_, ?_⟩
    · intro δ i j
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl]; exact hDiag δ i
      · rw [if_neg hij]; exact hOff δ i j hij
    · intro δ
      have hg : g δ = fun i j => if i = j then g δ 0 0 else 0 := by
        funext i j
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl]; exact hDiag δ i
        · rw [if_neg hij]; exact hOff δ i j hij
      have h4 := hdet δ
      rw [hg, det4_scalar] at h4
      exact h4
    · exact (hProd (fun _ => 0) (fun _ => 0)).trans (if_pos rfl)
  · rintro ⟨lam, hlam, _, hprod1⟩ w
    funext i
    unfold groupActW0
    rw [Finset.sum_eq_single i]
    · have h1 : (∏ δ : Slot, g δ (i δ) (i δ)) = ∏ δ : Slot, lam δ :=
        Finset.prod_congr rfl (fun δ _ => by rw [hlam, if_pos rfl])
      rw [h1, hprod1, one_mul]
    · intro j _ hji
      have hne : ∃ δ : Slot, i δ ≠ j δ := by
        by_contra hall
        apply hji
        funext δ
        by_contra h
        exact hall ⟨δ, Ne.symm h⟩
      rcases hne with ⟨δ₀, hδ₀⟩
      have hz : (∏ δ : Slot, g δ (i δ) (j δ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ δ₀) (by rw [hlam, if_neg hδ₀])
      rw [hz, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-! ### Section 4: Lie algebra representation `dRhoW0`, `dRhoW1`, and 60-element `ℚ`-basis -/

private lemma dRhoW0_preserves_W0Gamma (X : Mat4 Biquad) (w : W0Space Biquad)
    (hw : IsInW0Gamma w) : IsInW0Gamma (dRhoW0 X w) := by
  intro γ
  funext i
  dsimp only [galActW0, dRhoW0]
  rw [galAct_sum]
  let e : Slot ≃ Slot :=
    { toFun := galMul γ
      invFun := galMul γ
      left_inv := fun δ => by rw [← galMul_assoc, galMul_self, galMul_zero_left]
      right_inv := fun δ => by rw [← galMul_assoc, galMul_self, galMul_zero_left] }
  refine Fintype.sum_equiv e _ _ (fun δ => ?_)
  rw [galAct_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [galAct_mul, ← galAct_comp]
  congr 1
  have hwγ := congrFun (hw γ) (Function.update i (galMul γ δ) k)
  dsimp only [galActW0] at hwγ
  have hUpd : (fun δ' => Function.update i (galMul γ δ) k (galMul γ δ')) =
      Function.update (fun δ' => i (galMul γ δ')) δ k := by
    funext δ'
    by_cases h : δ' = δ
    · subst h; simp [Function.update]
    · have hne : galMul γ δ' ≠ galMul γ δ := fun hEq => h (galMul_left_cancel hEq)
      simp [Function.update, h, hne]
  rw [hUpd] at hwγ
  exact hwγ

private lemma matGalAct_comp (δ γ : Slot) (X : Mat4 Biquad) :
    matGalAct (galMul δ γ) X = matGalAct δ (matGalAct γ X) := by
  funext i j
  exact galAct_comp δ γ (X i j)

private lemma dRhoW1_preserves_W1Gamma (X : Mat4 Biquad) (w : W1Space)
    (hw : IsInW1Gamma w) : IsInW1Gamma (dRhoW1 X w) := by
  intro δ
  funext γ i
  dsimp only [galActW1, dRhoW1, dRhoW0]
  rw [galAct_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [galAct_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [galAct_mul]
  have hM : galAct δ (galAct σ (matGalAct (galMul δ γ) X (i σ) k)) =
      galAct σ (matGalAct γ X (i σ) k) := by
    dsimp only [matGalAct]
    rw [← galAct_comp, ← galAct_comp, ← galAct_comp]
    have h1 : galMul (galMul δ σ) (galMul δ γ) = galMul σ γ := by
      rw [galMul_comm δ σ, galMul_assoc, ← galMul_assoc δ δ γ, galMul_self, galMul_zero_left]
    rw [h1]
  have hwδ : galAct δ (w (galMul δ γ) (Function.update i σ k)) = w γ (Function.update i σ k) := by
    have := congrFun (congrFun (hw δ) γ) (Function.update i σ k)
    exact this
  rw [hM, hwδ]

private lemma dRhoW0_bracket (X Y : Mat4 Biquad) (w : W0Space Biquad) (i : Idx4) :
    dRhoW0 (matBracketL X Y) w i =
      Biquad.sub (dRhoW0 X (dRhoW0 Y w) i) (dRhoW0 Y (dRhoW0 X w) i) := by
  -- Expand dRhoW0 X (dRhoW0 Y w) i into diagonal (δ₁ = δ₂) and off-diagonal (δ₁ ≠ δ₂) parts
  have hExpand : ∀ (A B : Mat4 Biquad),
      dRhoW0 A (dRhoW0 B w) i =
        dRhoW0 (matMulL A B) w i +
        ∑ δ₁ : Slot, ∑ δ₂ ∈ Finset.univ.erase δ₁,
          ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
            Biquad.mul (galAct δ₁ (A (i δ₁) k₁))
              (Biquad.mul (galAct δ₂ (B (i δ₂) k₂))
                (w (Function.update (Function.update i δ₁ k₁) δ₂ k₂))) := by
    intro A B
    unfold dRhoW0
    have hStep1 :
        ∑ δ₁ : Slot, ∑ k₁ : Fin 4,
          Biquad.mul (galAct δ₁ (A (i δ₁) k₁))
            (∑ δ₂ : Slot, ∑ k₂ : Fin 4,
              Biquad.mul (galAct δ₂ (B (Function.update i δ₁ k₁ δ₂) k₂))
                (w (Function.update (Function.update i δ₁ k₁) δ₂ k₂))) =
        ∑ δ₁ : Slot,
          (∑ k₂ : Fin 4, Biquad.mul (galAct δ₁ (matMulL A B (i δ₁) k₂)) (w (Function.update i δ₁ k₂)) +
           ∑ δ₂ ∈ Finset.univ.erase δ₁, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
             Biquad.mul (galAct δ₁ (A (i δ₁) k₁))
               (Biquad.mul (galAct δ₂ (B (i δ₂) k₂))
                 (w (Function.update (Function.update i δ₁ k₁) δ₂ k₂)))) := by
      refine Finset.sum_congr rfl (fun δ₁ _ => ?_)
      simp_rw [biquad_mul_sum]
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ δ₁)]
      congr 1
      · -- δ₂ = δ₁ term
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k₂ _ => ?_)
        dsimp only [matMulL]
        rw [galAct_sum, biquad_sum_mul]
        refine Finset.sum_congr rfl (fun k₁ _ => ?_)
        rw [galAct_mul, biquad_mul_assoc, Function.update_self, Function.update_idem]
      · -- δ₂ ≠ δ₁ term
        refine Finset.sum_congr rfl (fun δ₂ hδ₂ => ?_)
        have hne : δ₂ ≠ δ₁ := (Finset.mem_erase.mp hδ₂).1
        refine Finset.sum_congr rfl (fun k₁ _ => ?_)
        refine Finset.sum_congr rfl (fun k₂ _ => ?_)
        rw [Function.update_of_ne hne]
    rw [hStep1, Finset.sum_add_distrib]
  -- Off-diagonal sum is symmetric in (X, Y)
  have hOffSym :
      (∑ δ₁ : Slot, ∑ δ₂ ∈ Finset.univ.erase δ₁,
        ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
          Biquad.mul (galAct δ₁ (X (i δ₁) k₁))
            (Biquad.mul (galAct δ₂ (Y (i δ₂) k₂))
              (w (Function.update (Function.update i δ₁ k₁) δ₂ k₂)))) =
      (∑ δ₁ : Slot, ∑ δ₂ ∈ Finset.univ.erase δ₁,
        ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
          Biquad.mul (galAct δ₁ (Y (i δ₁) k₁))
            (Biquad.mul (galAct δ₂ (X (i δ₂) k₂))
              (w (Function.update (Function.update i δ₁ k₁) δ₂ k₂)))) := by
    have hRewrite : ∀ (f : Slot → Slot → Biquad),
        (∑ δ₁ : Slot, ∑ δ₂ ∈ Finset.univ.erase δ₁, f δ₁ δ₂) =
        ∑ δ₁ : Slot, ∑ δ₂ : Slot, if δ₂ = δ₁ then Biquad.zero else f δ₁ δ₂ := by
      intro f
      refine Finset.sum_congr rfl (fun δ₁ _ => ?_)
      have h1 : (∑ δ₂ : Slot, if δ₂ = δ₁ then Biquad.zero else f δ₁ δ₂) =
          ∑ δ₂ : Slot, if δ₂ ≠ δ₁ then f δ₁ δ₂ else 0 := by
        refine Finset.sum_congr rfl (fun δ₂ _ => ?_)
        by_cases h : δ₂ = δ₁
        · simp [h, biquad_zero_eq]
        · simp [h]
      rw [h1, ← Finset.sum_filter]
      congr 1
      ext δ₂; simp [Finset.mem_erase]
    rw [hRewrite, hRewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun δ₂ _ => ?_)
    refine Finset.sum_congr rfl (fun δ₁ _ => ?_)
    by_cases h : δ₁ = δ₂
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k₂ _ => ?_)
      refine Finset.sum_congr rfl (fun k₁ _ => ?_)
      rw [Function.update_comm h, ← biquad_mul_assoc, biquad_mul_comm (galAct δ₁ _), biquad_mul_assoc]
  rw [hExpand X Y, hExpand Y X, hOffSym, biquad_sub_sub_eq, biquad_sub_self, ← biquad_zero_eq, add_zero]
  unfold dRhoW0 matBracketL
  rw [biquad_sub_sum]
  refine Finset.sum_congr rfl (fun δ _ => ?_)
  rw [biquad_sub_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [galAct_sub, biquad_sub_mul]

private lemma matGalAct_bracket (γ : Slot) (X Y : Mat4 Biquad) :
    matGalAct γ (matBracketL X Y) = matBracketL (matGalAct γ X) (matGalAct γ Y) := by
  funext i j
  dsimp only [matGalAct, matBracketL, matMulL]
  rw [galAct_sub, galAct_sum, galAct_sum]
  congr 1 <;> refine Finset.sum_congr rfl (fun k _ => galAct_mul γ _ _)

private lemma dRhoW1_bracket (X Y : Mat4 Biquad) (w : W1Space) (γ : Slot) (i : Idx4) :
    dRhoW1 (matBracketL X Y) w γ i =
      Biquad.sub (dRhoW1 X (dRhoW1 Y w) γ i) (dRhoW1 Y (dRhoW1 X w) γ i) := by
  unfold dRhoW1
  rw [matGalAct_bracket]
  exact dRhoW0_bracket (matGalAct γ X) (matGalAct γ Y) (w γ) i

private lemma offDiagPair_ne (k : Fin 12) : (offDiagPair k).1 ≠ (offDiagPair k).2 := by
  revert k; decide

private lemma offDiagPair_inj {k₁ k₂ : Fin 12} (h : offDiagPair k₁ = offDiagPair k₂) : k₁ = k₂ := by
  revert k₁ k₂; decide

private lemma matTraceL_lieGBasis (p : Fin 4 × Fin 15) :
    matTraceL (lieGBasis p) = Biquad.zero := by
  rcases p with ⟨α, β⟩
  unfold matTraceL lieGBasis matSmulL
  rw [← biquad_mul_sum]
  have hTr : (∑ i : Fin 4, sl4Basis β i i) = Biquad.zero := by
    unfold sl4Basis
    by_cases hβ : β.1 < 12
    · simp only [dif_pos hβ]
      have hne := offDiagPair_ne ⟨β.1, hβ⟩
      rw [← biquad_zero_eq]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      unfold elemMatL
      split_ifs with h
      · exact (hne (h.1.symm.trans h.2)).elim
      · exact biquad_zero_eq.symm
    · simp only [dif_neg hβ]
      let k : Fin 4 := ⟨β.1 - 12, by omega⟩
      have hk3 : k ≠ 3 := by intro hk; have := congrArg Fin.val hk; dsimp only [k] at this; omega
      rw [← biquad_sub_sum]
      have h1 : (∑ i : Fin 4, elemMatL k k i i) = Biquad.one := by
        rw [Finset.sum_eq_single k]
        · simp [elemMatL]
        · intro i _ hik; simp [elemMatL, hik, biquad_zero_eq]
        · intro h; exact (h (Finset.mem_univ k)).elim
      have h2 : (∑ i : Fin 4, elemMatL 3 3 i i) = Biquad.one := by
        rw [Finset.sum_eq_single 3]
        · simp [elemMatL]
        · intro i _ hi3; simp [elemMatL, hi3, biquad_zero_eq]
        · intro h; exact (h (Finset.mem_univ 3)).elim
      change Biquad.sub (∑ i : Fin 4, elemMatL k k i i) (∑ i : Fin 4, elemMatL 3 3 i i) = Biquad.zero
      rw [h1, h2, biquad_sub_self]
  rw [hTr, biquad_mul_zero]

private lemma dRhoW0_linear_sum {ι : Type*} (s : Finset ι) (c : ι → ℚ) (M : ι → Mat4 Biquad)
    (w : W0Space Biquad) (i : Idx4) :
    dRhoW0 (fun a b => ∑ p ∈ s, Biquad.smulQ (c p) (M p a b)) w i =
      ∑ p ∈ s, Biquad.smulQ (c p) (dRhoW0 (M p) w i) := by
  unfold dRhoW0
  simp_rw [galAct_sum, biquad_sum_mul, galAct_smulQ, biquad_smulQ_mul_left, biquad_smulQ_sum]
  have hSwap : ∀ δ : Slot,
      (∑ k : Fin 4, ∑ p ∈ s, Biquad.smulQ (c p) (Biquad.mul (galAct δ (M p (i δ) k)) (w (Function.update i δ k)))) =
      ∑ p ∈ s, ∑ k : Fin 4, Biquad.smulQ (c p) (Biquad.mul (galAct δ (M p (i δ) k)) (w (Function.update i δ k))) :=
    fun _ => Finset.sum_comm
  simp_rw [hSwap]
  rw [Finset.sum_comm]

private lemma dRhoW1_linear_sum {ι : Type*} (s : Finset ι) (c : ι → ℚ) (M : ι → Mat4 Biquad)
    (w : W1Space) (γ : Slot) (i : Idx4) :
    dRhoW1 (fun a b => ∑ p ∈ s, Biquad.smulQ (c p) (M p a b)) w γ i =
      ∑ p ∈ s, Biquad.smulQ (c p) (dRhoW1 (M p) w γ i) := by
  unfold dRhoW1
  have hM : matGalAct γ (fun a b => ∑ p ∈ s, Biquad.smulQ (c p) (M p a b)) =
      fun a b => ∑ p ∈ s, Biquad.smulQ (c p) (matGalAct γ (M p) a b) := by
    funext a b
    dsimp only [matGalAct]
    rw [galAct_sum]
    refine Finset.sum_congr rfl (fun p _ => galAct_smulQ γ _ _)
  rw [hM]
  exact dRhoW0_linear_sum s c (fun p => matGalAct γ (M p)) (w γ) i

private def sl4Coord (X : Mat4 Biquad) (β : Fin 15) : Biquad :=
  if h : β.1 < 12 then
    let p := offDiagPair ⟨β.1, h⟩
    X p.1 p.2
  else
    let k : Fin 4 := ⟨β.1 - 12, by omega⟩
    X k k

private lemma sl4_expand (X : Mat4 Biquad) (hTr : matTraceL X = Biquad.zero) (a b : Fin 4) :
    X a b = ∑ p : Fin 4 × Fin 15, Biquad.smulQ (biquadCoord p.1 (sl4Coord X p.2)) (lieGBasis p a b) := by
  rw [Fintype.sum_prod_type_right]
  have hInner : ∀ β : Fin 15,
      (∑ α : Fin 4, Biquad.smulQ (biquadCoord α (sl4Coord X β)) (lieGBasis (α, β) a b)) =
      Biquad.mul (sl4Coord X β) (sl4Basis β a b) := by
    intro β
    unfold lieGBasis matSmulL
    simp_rw [← biquad_smulQ_mul_left]
    rw [← biquad_sum_mul, ← biquad_expand]
  simp_rw [hInner]
  have hTr0 : X 0 0 + X 1 1 + X 2 2 + X 3 3 = Biquad.zero := by
    unfold matTraceL at hTr
    rw [Fin.sum_univ_four] at hTr
    exact hTr
  have hOffSurj : ∀ x y : Fin 4, x ≠ y → ∃ k : Fin 12, offDiagPair k = (x, y) := by decide
  by_cases hab : a = b
  · subst hab
    by_cases ha3 : a = 3
    · subst ha3
      have hEval33 : (∑ β : Fin 15, Biquad.mul (sl4Coord X β) (sl4Basis β 3 3)) =
          Biquad.sub Biquad.zero (X 0 0) + Biquad.sub Biquad.zero (X 1 1) + Biquad.sub Biquad.zero (X 2 2) := by
        have hSub : ∀ β : Fin 15, β ≠ ⟨12, by omega⟩ → β ≠ ⟨13, by omega⟩ → β ≠ ⟨14, by omega⟩ →
            Biquad.mul (sl4Coord X β) (sl4Basis β 3 3) = 0 := by
          intro β h12 h13 h14
          have hlt : β.1 < 12 := by
            have := β.2
            by_contra hge
            have hcases : β.1 = 12 ∨ β.1 = 13 ∨ β.1 = 14 := by omega
            rcases hcases with h | h | h
            · exact h12 (Fin.ext h)
            · exact h13 (Fin.ext h)
            · exact h14 (Fin.ext h)
          unfold sl4Basis
          rw [dif_pos hlt]
          have hne := offDiagPair_ne ⟨β.1, hlt⟩
          unfold elemMatL
          split_ifs with h
          · exact (hne (h.1.symm.trans h.2)).elim
          · rw [biquad_mul_zero, biquad_zero_eq]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨12, by omega⟩ : Fin 15))]
        rw [← Finset.add_sum_erase _ _ (show (⟨13, by omega⟩ : Fin 15) ∈ Finset.univ.erase ⟨12, by omega⟩ by decide)]
        rw [← Finset.add_sum_erase _ _ (show (⟨14, by omega⟩ : Fin 15) ∈ (Finset.univ.erase ⟨12, by omega⟩).erase ⟨13, by omega⟩ by decide)]
        have hRest : (∑ β ∈ ((Finset.univ.erase (⟨12, by omega⟩ : Fin 15)).erase ⟨13, by omega⟩).erase ⟨14, by omega⟩,
            Biquad.mul (sl4Coord X β) (sl4Basis β 3 3)) = 0 := by
          refine Finset.sum_eq_zero (fun β hβ => ?_)
          have h14 : β ≠ ⟨14, by omega⟩ := (Finset.mem_erase.mp hβ).1
          have h13 : β ≠ ⟨13, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hβ).2).1
          have h12 : β ≠ ⟨12, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hβ).2).2).1
          exact hSub β h12 h13 h14
        rw [hRest, add_zero]
        have ht12 : Biquad.mul (sl4Coord X ⟨12, by omega⟩) (sl4Basis ⟨12, by omega⟩ 3 3) = Biquad.sub Biquad.zero (X 0 0) := by
          unfold sl4Coord sl4Basis elemMatL
          simp only [show ¬(12 < 12) by omega, ↓reduceDIte, Nat.sub_self]
          simp [biquad_mul_sub, biquad_mul_zero, biquad_mul_one]
        have ht13 : Biquad.mul (sl4Coord X ⟨13, by omega⟩) (sl4Basis ⟨13, by omega⟩ 3 3) = Biquad.sub Biquad.zero (X 1 1) := by
          unfold sl4Coord sl4Basis elemMatL
          simp only [show ¬(13 < 12) by omega, ↓reduceDIte]
          simp [biquad_mul_sub, biquad_mul_zero, biquad_mul_one]
        have ht14 : Biquad.mul (sl4Coord X ⟨14, by omega⟩) (sl4Basis ⟨14, by omega⟩ 3 3) = Biquad.sub Biquad.zero (X 2 2) := by
          unfold sl4Coord sl4Basis elemMatL
          simp only [show ¬(14 < 12) by omega, ↓reduceDIte]
          simp [biquad_mul_sub, biquad_mul_zero, biquad_mul_one]
        rw [ht12, ht13, ht14, add_assoc]
      rw [hEval33]
      apply biquad_ext
      · have hc := congrArg Biquad.c0 hTr0
        dsimp only [biquad_add_eq, Biquad.add, Biquad.sub, Biquad.neg, Biquad.zero] at hc ⊢
        calc (X 3 3).c0 = ((X 0 0).c0 + (X 1 1).c0 + (X 2 2).c0 + (X 3 3).c0) +
            ((0 + -(X 0 0).c0) + (0 + -(X 1 1).c0) + (0 + -(X 2 2).c0)) := by ring
          _ = 0 + ((0 + -(X 0 0).c0) + (0 + -(X 1 1).c0) + (0 + -(X 2 2).c0)) := by rw [hc]
          _ = (0 + -(X 0 0).c0) + (0 + -(X 1 1).c0) + (0 + -(X 2 2).c0) := by ring
      · have hc := congrArg Biquad.c1 hTr0
        dsimp only [biquad_add_eq, Biquad.add, Biquad.sub, Biquad.neg, Biquad.zero] at hc ⊢
        calc (X 3 3).c1 = ((X 0 0).c1 + (X 1 1).c1 + (X 2 2).c1 + (X 3 3).c1) +
            ((0 + -(X 0 0).c1) + (0 + -(X 1 1).c1) + (0 + -(X 2 2).c1)) := by ring
          _ = 0 + ((0 + -(X 0 0).c1) + (0 + -(X 1 1).c1) + (0 + -(X 2 2).c1)) := by rw [hc]
          _ = (0 + -(X 0 0).c1) + (0 + -(X 1 1).c1) + (0 + -(X 2 2).c1) := by ring
      · have hc := congrArg Biquad.c2 hTr0
        dsimp only [biquad_add_eq, Biquad.add, Biquad.sub, Biquad.neg, Biquad.zero] at hc ⊢
        calc (X 3 3).c2 = ((X 0 0).c2 + (X 1 1).c2 + (X 2 2).c2 + (X 3 3).c2) +
            ((0 + -(X 0 0).c2) + (0 + -(X 1 1).c2) + (0 + -(X 2 2).c2)) := by ring
          _ = 0 + ((0 + -(X 0 0).c2) + (0 + -(X 1 1).c2) + (0 + -(X 2 2).c2)) := by rw [hc]
          _ = (0 + -(X 0 0).c2) + (0 + -(X 1 1).c2) + (0 + -(X 2 2).c2) := by ring
      · have hc := congrArg Biquad.c3 hTr0
        dsimp only [biquad_add_eq, Biquad.add, Biquad.sub, Biquad.neg, Biquad.zero] at hc ⊢
        calc (X 3 3).c3 = ((X 0 0).c3 + (X 1 1).c3 + (X 2 2).c3 + (X 3 3).c3) +
            ((0 + -(X 0 0).c3) + (0 + -(X 1 1).c3) + (0 + -(X 2 2).c3)) := by ring
          _ = 0 + ((0 + -(X 0 0).c3) + (0 + -(X 1 1).c3) + (0 + -(X 2 2).c3)) := by rw [hc]
          _ = (0 + -(X 0 0).c3) + (0 + -(X 1 1).c3) + (0 + -(X 2 2).c3) := by ring
    · have ha_lt3 : a.1 < 3 := by have := a.2; have : a.1 ≠ 3 := fun h => ha3 (Fin.ext h); omega
      let β₀ : Fin 15 := ⟨a.1 + 12, by omega⟩
      rw [Finset.sum_eq_single β₀]
      · unfold sl4Coord sl4Basis elemMatL
        have hge : ¬(β₀.1 < 12) := by dsimp only [β₀]; omega
        rw [dif_neg hge, dif_neg hge]
        have hk : (⟨β₀.1 - 12, by omega⟩ : Fin 4) = a := Fin.ext (by dsimp only [β₀]; omega)
        rw [hk]
        simp only [and_self, ↓reduceIte, ha3, biquad_mul_sub, biquad_mul_one, biquad_mul_zero]
        cases X a a
        apply biquad_ext <;> dsimp only [Biquad.sub, Biquad.add, Biquad.neg, Biquad.zero] <;> ring
      · intro β _ hβ
        unfold sl4Basis
        by_cases hlt : β.1 < 12
        · rw [dif_pos hlt]
          have hne := offDiagPair_ne ⟨β.1, hlt⟩
          unfold elemMatL
          split_ifs with h
          · exact (hne (h.1.symm.trans h.2)).elim
          · rw [biquad_mul_zero, biquad_zero_eq]
        · rw [dif_neg hlt]
          have hk : (⟨β.1 - 12, by omega⟩ : Fin 4) ≠ a := by
            intro hEq
            have hval : β.1 - 12 = a.1 := congrArg Fin.val hEq
            exact hβ (Fin.ext (by dsimp only [β₀]; omega))
          unfold elemMatL
          simp only [hk.symm, ha3, and_self, ↓reduceIte, biquad_sub_self, biquad_mul_zero, biquad_zero_eq]
      · intro h; exact (h (Finset.mem_univ β₀)).elim
  · rcases hOffSurj a b hab with ⟨k, hk⟩
    let β₀ : Fin 15 := ⟨k.1, by omega⟩
    rw [Finset.sum_eq_single β₀]
    · unfold sl4Coord sl4Basis
      have hlt : β₀.1 < 12 := k.2
      rw [dif_pos hlt, dif_pos hlt]
      have hk' : (⟨β₀.1, hlt⟩ : Fin 12) = k := Fin.ext rfl
      rw [hk', hk]
      simp [elemMatL, biquad_mul_one]
    · intro β _ hβ
      unfold sl4Basis
      by_cases hlt : β.1 < 12
      · rw [dif_pos hlt]
        have hne_pair : offDiagPair ⟨β.1, hlt⟩ ≠ (a, b) := by
          intro hEq
          have hkEq : (⟨β.1, hlt⟩ : Fin 12) = k := offDiagPair_inj (hEq.trans hk.symm)
          exact hβ (Fin.ext (congrArg (Fin.val (n := 12)) hkEq))
        unfold elemMatL
        split_ifs with h
        · exact (hne_pair (Prod.ext h.1.symm h.2.symm)).elim
        · rw [biquad_mul_zero, biquad_zero_eq]
      · rw [dif_neg hlt]
        unfold elemMatL
        have h1 : ¬(a = ⟨β.1 - 12, by omega⟩ ∧ b = ⟨β.1 - 12, by omega⟩) :=
          fun h => hab (h.1.trans h.2.symm)
        have h2 : ¬(a = 3 ∧ b = 3) := fun h => hab (h.1.trans h.2.symm)
        rw [if_neg h1, if_neg h2, biquad_sub_self, biquad_mul_zero, biquad_zero_eq]
    · intro h; exact (h (Finset.mem_univ β₀)).elim

private lemma sl4_span_dRho (X : Mat4 Biquad) (hTr : matTraceL X = Biquad.zero) :
    ∃ c : Fin 4 × Fin 15 → ℚ,
      (∀ (w : W0Space Biquad) (i : Idx4),
        dRhoW0 X w i = ∑ p : Fin 4 × Fin 15, Biquad.smulQ (c p) (dRhoW0 (lieGBasis p) w i)) ∧
      (∀ (w : W1Space) (γ : Slot) (i : Idx4),
        dRhoW1 X w γ i = ∑ p : Fin 4 × Fin 15, Biquad.smulQ (c p) (dRhoW1 (lieGBasis p) w γ i)) := by
  let c : Fin 4 × Fin 15 → ℚ := fun p => biquadCoord p.1 (sl4Coord X p.2)
  have hX : X = fun a b => ∑ p : Fin 4 × Fin 15, Biquad.smulQ (c p) (lieGBasis p a b) := by
    funext a b
    exact sl4_expand X hTr a b
  refine ⟨c, ?_, ?_⟩
  · intro w i
    conv_lhs => rw [hX]
    exact dRhoW0_linear_sum Finset.univ c lieGBasis w i
  · intro w γ i
    conv_lhs => rw [hX]
    exact dRhoW1_linear_sum Finset.univ c lieGBasis w γ i

/-! ### Explicit Galois descent for `W_0^Γ` and injectivity of `dRhoW0` on `sl_4(L)` -/

private def biquadDual : Fin 4 → Biquad
  | ⟨0, _⟩ => Biquad.smulQ (1 / 4) (biquadBasis 0)
  | ⟨1, _⟩ => Biquad.smulQ (1 / 52) (biquadBasis 1)
  | ⟨2, _⟩ => Biquad.smulQ (1 / 68) (biquadBasis 2)
  | ⟨3, _⟩ => Biquad.smulQ (1 / 884) (biquadBasis 3)

private lemma galois_orthogonality (γ : Slot) :
    (∑ α : Fin 4, Biquad.mul (biquadDual α) (galAct γ (biquadBasis α))) =
      if γ = (0, 0) then Biquad.one else Biquad.zero := by
  revert γ; refine slot_cases ?_ ?_ ?_ ?_ <;>
    rw [Fin.sum_univ_four] <;>
    apply biquad_ext <;>
    simp [biquad_add_eq, Biquad.add, Biquad.mul, Biquad.smulQ, biquadDual, biquadBasis,
      galAct, Biquad.one, Biquad.zero] <;>
    ring

private def galTraceW0 (v : W0Space Biquad) : W0Space Biquad :=
  fun i => ∑ γ : Slot, galActW0 γ v i

private lemma galTraceW0_in_W0Gamma (v : W0Space Biquad) : IsInW0Gamma (galTraceW0 v) := by
  intro δ
  funext i
  dsimp only [galActW0, galTraceW0]
  rw [galAct_sum]
  let e : Slot ≃ Slot :=
    { toFun := galMul δ
      invFun := galMul δ
      left_inv := fun γ => by rw [← galMul_assoc, galMul_self, galMul_zero_left]
      right_inv := fun γ => by rw [← galMul_assoc, galMul_self, galMul_zero_left] }
  refine Fintype.sum_equiv e _ _ (fun γ => ?_)
  dsimp only [galActW0, e]
  rw [← galAct_comp]
  congr 1
  congr 1
  funext σ
  congr 1
  exact (galMul_assoc δ γ σ).symm

private lemma w0_galois_descent (v : W0Space Biquad) (i : Idx4) :
    v i = ∑ α : Fin 4,
      Biquad.mul (biquadDual α)
        (galTraceW0 (fun j => Biquad.mul (biquadBasis α) (v j)) i) := by
  unfold galTraceW0 galActW0
  simp_rw [biquad_mul_sum]
  rw [Finset.sum_comm]
  have hTerm : ∀ γ : Slot,
      (∑ α : Fin 4, Biquad.mul (biquadDual α)
        (galAct γ (Biquad.mul (biquadBasis α) (v (fun δ => i (galMul γ δ)))))) =
      Biquad.mul (if γ = (0, 0) then Biquad.one else Biquad.zero)
        (galAct γ (v (fun δ => i (galMul γ δ)))) := by
    intro γ
    simp_rw [galAct_mul, ← biquad_mul_assoc]
    rw [← biquad_sum_mul, galois_orthogonality]
  simp_rw [hTerm]
  rw [Finset.sum_eq_single (0, 0)]
  · rw [if_pos rfl, biquad_one_mul, galAct_id]
    congr 1
    funext δ
    rw [galMul_zero_left]
  · intro γ _ hγ; rw [if_neg hγ, biquad_zero_mul, biquad_zero_eq]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma dRhoW0_mul_left (X : Mat4 Biquad) (a : Biquad) (w : W0Space Biquad) (i : Idx4) :
    dRhoW0 X (fun j => Biquad.mul a (w j)) i = Biquad.mul a (dRhoW0 X w i) := by
  unfold dRhoW0
  rw [biquad_mul_sum]
  refine Finset.sum_congr rfl (fun δ _ => ?_)
  rw [biquad_mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← biquad_mul_assoc, biquad_mul_comm _ a, biquad_mul_assoc]

private lemma dRhoW0_sum_w {ι : Type*} (s : Finset ι) (X : Mat4 Biquad)
    (W : ι → W0Space Biquad) (i : Idx4) :
    dRhoW0 X (fun j => ∑ α ∈ s, W α j) i = ∑ α ∈ s, dRhoW0 X (W α) i := by
  unfold dRhoW0
  simp_rw [biquad_mul_sum]
  have hSwap : ∀ δ : Slot,
      (∑ k : Fin 4, ∑ α ∈ s, Biquad.mul (galAct δ (X (i δ) k)) (W α (Function.update i δ k))) =
      ∑ α ∈ s, ∑ k : Fin 4, Biquad.mul (galAct δ (X (i δ) k)) (W α (Function.update i δ k)) :=
    fun _ => Finset.sum_comm
  simp_rw [hSwap]
  rw [Finset.sum_comm]

private lemma dRhoW0_eq_zero_of_W0Gamma (X : Mat4 Biquad)
    (h0 : ∀ w : W0Space Biquad, IsInW0Gamma w → ∀ i, dRhoW0 X w i = Biquad.zero) :
    ∀ (v : W0Space Biquad) (i : Idx4), dRhoW0 X v i = Biquad.zero := by
  intro v i
  have hv : v = fun j => ∑ α : Fin 4,
      Biquad.mul (biquadDual α)
        (galTraceW0 (fun k => Biquad.mul (biquadBasis α) (v k)) j) := by
    funext j; exact w0_galois_descent v j
  rw [hv, dRhoW0_sum_w]
  refine Finset.sum_eq_zero (fun α _ => ?_)
  rw [dRhoW0_mul_left, h0 _ (galTraceW0_in_W0Gamma _) i, biquad_mul_zero]
  rfl

private lemma dRhoW0_injective_sl4 (X : Mat4 Biquad) (hTr : matTraceL X = Biquad.zero)
    (h0 : ∀ (w : W0Space Biquad) (i : Idx4), dRhoW0 X w i = Biquad.zero) :
    ∀ a b : Fin 4, X a b = Biquad.zero := by
  have hOff : ∀ a b : Fin 4, a ≠ b → X a b = Biquad.zero := by
    intro a b hab
    let j : Idx4 := fun _ => b
    let i : Idx4 := Function.update j (0, 0) a
    let w : W0Space Biquad := fun k => if k = j then Biquad.one else Biquad.zero
    have h1 := h0 w i
    unfold dRhoW0 at h1
    rw [Finset.sum_eq_single (0, 0)] at h1
    · rw [Finset.sum_eq_single b] at h1
      · have hUpd : Function.update i (0, 0) b = j := by
          funext δ
          by_cases hδ : δ = (0, 0)
          · subst hδ; simp [j]
          · simp [i, j, hδ]
        have hi0 : i (0, 0) = a := Function.update_self (0, 0) a j
        rw [hi0, hUpd] at h1
        simpa [w, galAct_id, biquad_mul_one] using h1
      · intro k _ hkb
        have hne : Function.update i (0, 0) k ≠ j := by
          intro hEq
          have := congrFun hEq (0, 0)
          simp [j] at this
          exact hkb this
        simp [w, hne, biquad_mul_zero, biquad_zero_eq]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · intro δ _ hδ
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hne : Function.update i δ k ≠ j := by
        intro hEq
        have := congrFun hEq (0, 0)
        rw [Function.update_of_ne (Ne.symm hδ)] at this
        have hi0 : i (0, 0) = a := Function.update_self (0, 0) a j
        rw [hi0] at this
        exact hab this
      simp [w, hne, biquad_mul_zero, biquad_zero_eq]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hDiagSum : ∀ j : Idx4, (∑ δ : Slot, galAct δ (X (j δ) (j δ))) = Biquad.zero := by
    intro j
    let w : W0Space Biquad := fun k => if k = j then Biquad.one else Biquad.zero
    have h1 := h0 w j
    unfold dRhoW0 at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun δ _ => ?_)
    rw [Finset.sum_eq_single (j δ)]
    · rw [Function.update_eq_self]
      simp [w, biquad_mul_one]
    · intro k _ hkj
      have hne : Function.update j δ k ≠ j := by
        intro hEq
        have := congrFun hEq δ
        simp at this
        exact hkj this
      simp [w, hne, biquad_mul_zero, biquad_zero_eq]
    · intro hj; exact (hj (Finset.mem_univ _)).elim
  have hDiagEq : ∀ a : Fin 4, X a a = X 0 0 := by
    intro a
    let j0 : Idx4 := fun _ => 0
    let ja : Idx4 := Function.update j0 (0, 0) a
    have h0' := hDiagSum j0
    have ha' := hDiagSum ja
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0, 0))] at h0' ha'
    have hRest : (∑ δ ∈ Finset.univ.erase (0, 0), galAct δ (X (ja δ) (ja δ))) =
        ∑ δ ∈ Finset.univ.erase (0, 0), galAct δ (X (j0 δ) (j0 δ)) := by
      refine Finset.sum_congr rfl (fun δ hδ => ?_)
      have hne : δ ≠ (0, 0) := (Finset.mem_erase.mp hδ).1
      simp [ja, hne]
    have hja0 : ja (0, 0) = a := Function.update_self (0, 0) a j0
    have hj00 : j0 (0, 0) = 0 := rfl
    rw [hRest, hja0, galAct_id] at ha'
    rw [hj00, galAct_id] at h0'
    have hEq : X a a + ∑ δ ∈ Finset.univ.erase (0, 0), galAct δ (X (j0 δ) (j0 δ)) =
        X 0 0 + ∑ δ ∈ Finset.univ.erase (0, 0), galAct δ (X (j0 δ) (j0 δ)) :=
      ha'.trans h0'.symm
    have := congrArg (fun z => Biquad.sub z (∑ δ ∈ Finset.univ.erase (0, 0), galAct δ (X (j0 δ) (j0 δ)))) hEq
    simpa only [biquad_sub_add_cancel] using this
  have hDiag0 : X 0 0 = Biquad.zero := by
    unfold matTraceL at hTr
    rw [Fin.sum_univ_four, hDiagEq 1, hDiagEq 2, hDiagEq 3] at hTr
    have hq4 : ∀ q : ℚ, q + q + q + q = 0 → q = 0 := by
      intro q hq
      have h4 : (4 : ℚ) * q = 0 := by calc (4 : ℚ) * q = q + q + q + q := by ring
        _ = 0 := hq
      exact (mul_eq_zero.mp h4).resolve_left (by decide)
    apply biquad_ext
    · exact hq4 _ (congrArg Biquad.c0 hTr)
    · exact hq4 _ (congrArg Biquad.c1 hTr)
    · exact hq4 _ (congrArg Biquad.c2 hTr)
    · exact hq4 _ (congrArg Biquad.c3 hTr)
  intro a b
  by_cases hab : a = b
  · subst hab; rw [hDiagEq a, hDiag0]
  · exact hOff a b hab

private lemma lieGBasis_linIndep_mat (c : Fin 4 × Fin 15 → ℚ)
    (hX : ∀ a b : Fin 4,
      (∑ p : Fin 4 × Fin 15, Biquad.smulQ (c p) (lieGBasis p a b)) = Biquad.zero)
    (p : Fin 4 × Fin 15) : c p = 0 := by
  rcases p with ⟨α, β⟩
  let f : Fin 15 → Biquad := fun β' => ∑ α' : Fin 4, Biquad.smulQ (c (α', β')) (biquadBasis α')
  have hRewrite : ∀ a b : Fin 4,
      (∑ p : Fin 4 × Fin 15, Biquad.smulQ (c p) (lieGBasis p a b)) =
      ∑ β' : Fin 15, Biquad.mul (f β') (sl4Basis β' a b) := by
    intro a b
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun β' _ => ?_)
    unfold lieGBasis matSmulL f
    rw [biquad_sum_mul]
    refine Finset.sum_congr rfl (fun α' _ => (biquad_smulQ_mul_left _ _ _).symm)
  have hf_zero : f β = Biquad.zero := by
    have hEval : ∀ a b : Fin 4, (∑ β' : Fin 15, Biquad.mul (f β') (sl4Basis β' a b)) = Biquad.zero := by
      intro a b; rw [← hRewrite a b]; exact hX a b
    by_cases hβ : β.1 < 12
    · let q := offDiagPair ⟨β.1, hβ⟩
      have hne : q.1 ≠ q.2 := offDiagPair_ne ⟨β.1, hβ⟩
      have h := hEval q.1 q.2
      rw [Finset.sum_eq_single β] at h
      · unfold sl4Basis at h
        rw [dif_pos hβ] at h
        simpa [q, elemMatL, biquad_mul_one] using h
      · intro β' _ hβ'
        unfold sl4Basis
        by_cases hlt : β'.1 < 12
        · rw [dif_pos hlt]
          have hpair : offDiagPair ⟨β'.1, hlt⟩ ≠ q := by
            intro hEq
            exact hβ' (Fin.ext (congrArg (Fin.val (n := 12)) (offDiagPair_inj hEq)))
          unfold elemMatL
          split_ifs with hq
          · exact (hpair (Prod.ext hq.1.symm hq.2.symm)).elim
          · rw [biquad_mul_zero, biquad_zero_eq]
        · rw [dif_neg hlt]
          unfold elemMatL
          have h1 : ¬(q.1 = ⟨β'.1 - 12, by omega⟩ ∧ q.2 = ⟨β'.1 - 12, by omega⟩) :=
            fun hq => hne (hq.1.trans hq.2.symm)
          have h2 : ¬(q.1 = 3 ∧ q.2 = 3) := fun hq => hne (hq.1.trans hq.2.symm)
          rw [if_neg h1, if_neg h2, biquad_sub_self, biquad_mul_zero, biquad_zero_eq]
      · intro h; exact (h (Finset.mem_univ β)).elim
    · let k : Fin 4 := ⟨β.1 - 12, by omega⟩
      have hk3 : k ≠ 3 := by intro hk; have := congrArg Fin.val hk; dsimp only [k] at this; omega
      have h := hEval k k
      rw [Finset.sum_eq_single β] at h
      · unfold sl4Basis at h
        rw [dif_neg hβ] at h
        unfold elemMatL at h
        simp only [show (⟨β.1 - 12, by omega⟩ : Fin 4) = k from rfl, and_self, ↓reduceIte, hk3,
          biquad_mul_sub, biquad_mul_one, biquad_mul_zero] at h
        calc f β = Biquad.sub (f β) Biquad.zero := by
              cases f β; apply biquad_ext <;> dsimp only [Biquad.sub, Biquad.add, Biquad.neg, Biquad.zero] <;> ring
          _ = Biquad.zero := h
      · intro β' _ hβ'
        unfold sl4Basis
        by_cases hlt : β'.1 < 12
        · rw [dif_pos hlt]
          have hne := offDiagPair_ne ⟨β'.1, hlt⟩
          unfold elemMatL
          split_ifs with hq
          · exact (hne (hq.1.symm.trans hq.2)).elim
          · rw [biquad_mul_zero, biquad_zero_eq]
        · rw [dif_neg hlt]
          have hk' : (⟨β'.1 - 12, by omega⟩ : Fin 4) ≠ k := by
            intro hEq
            have hval := congrArg Fin.val hEq
            exact hβ' (Fin.ext (by dsimp only [k] at hval; omega))
          unfold elemMatL
          simp only [hk'.symm, hk3, and_self, ↓reduceIte, biquad_sub_self, biquad_mul_zero, biquad_zero_eq]
      · intro h; exact (h (Finset.mem_univ β)).elim
  dsimp only [f] at hf_zero
  rw [Fin.sum_univ_four] at hf_zero
  match α with
  | ⟨0, _⟩ =>
    have h := congrArg Biquad.c0 hf_zero
    dsimp only [biquad_add_eq, Biquad.add, Biquad.smulQ, biquadBasis, Biquad.zero] at h
    calc c (0, β) = c (0, β) * 1 + c (1, β) * 0 + c (2, β) * 0 + c (3, β) * 0 := by ring
      _ = 0 := h
  | ⟨1, _⟩ =>
    have h := congrArg Biquad.c1 hf_zero
    dsimp only [biquad_add_eq, Biquad.add, Biquad.smulQ, biquadBasis, Biquad.zero] at h
    calc c (1, β) = c (0, β) * 0 + c (1, β) * 1 + c (2, β) * 0 + c (3, β) * 0 := by ring
      _ = 0 := h
  | ⟨2, _⟩ =>
    have h := congrArg Biquad.c2 hf_zero
    dsimp only [biquad_add_eq, Biquad.add, Biquad.smulQ, biquadBasis, Biquad.zero] at h
    calc c (2, β) = c (0, β) * 0 + c (1, β) * 0 + c (2, β) * 1 + c (3, β) * 0 := by ring
      _ = 0 := h
  | ⟨3, _⟩ =>
    have h := congrArg Biquad.c3 hf_zero
    dsimp only [biquad_add_eq, Biquad.add, Biquad.smulQ, biquadBasis, Biquad.zero] at h
    calc c (3, β) = c (0, β) * 0 + c (1, β) * 0 + c (2, β) * 0 + c (3, β) * 1 := by ring
      _ = 0 := h

private lemma linIndep_W0Gamma (c : Fin 4 × Fin 15 → ℚ)
    (hc : ∀ (w : W0Space Biquad), IsInW0Gamma w →
      ∀ i : Idx4, (∑ p : Fin 4 × Fin 15, Biquad.smulQ (c p) (dRhoW0 (lieGBasis p) w i)) = Biquad.zero) :
    ∀ p, c p = 0 := by
  let X : Mat4 Biquad := fun a b => ∑ p : Fin 4 × Fin 15, Biquad.smulQ (c p) (lieGBasis p a b)
  have hTr : matTraceL X = Biquad.zero := by
    unfold matTraceL X
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    rw [← biquad_smulQ_sum]
    have h0 := matTraceL_lieGBasis p
    unfold matTraceL at h0
    rw [h0, biquad_smulQ_zero]; rfl
  have hW0 : ∀ (w : W0Space Biquad) (i : Idx4), dRhoW0 X w i = Biquad.zero := by
    refine dRhoW0_eq_zero_of_W0Gamma X (fun w hw i => ?_)
    rw [dRhoW0_linear_sum]
    exact hc w hw i
  have hX0 := dRhoW0_injective_sl4 X hTr hW0
  exact lieGBasis_linIndep_mat c hX0

private lemma linIndep_W1Gamma (c : Fin 4 × Fin 15 → ℚ)
    (hc : ∀ (w : W1Space), IsInW1Gamma w →
      ∀ (γ : Slot) (i : Idx4),
        (∑ p : Fin 4 × Fin 15, Biquad.smulQ (c p) (dRhoW1 (lieGBasis p) w γ i)) = Biquad.zero) :
    ∀ p, c p = 0 := by
  let X : Mat4 Biquad := fun a b => ∑ p : Fin 4 × Fin 15, Biquad.smulQ (c p) (lieGBasis p a b)
  have hTr : matTraceL X = Biquad.zero := by
    unfold matTraceL X
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    rw [← biquad_smulQ_sum]
    have h0 := matTraceL_lieGBasis p
    unfold matTraceL at h0
    rw [h0, biquad_smulQ_zero]; rfl
  have hW0 : ∀ (w : W0Space Biquad) (i : Idx4), dRhoW0 X w i = Biquad.zero := by
    intro w i
    have hw : w = fun k => ∑ j : Idx4, Biquad.mul (w j) (if k = j then Biquad.one else Biquad.zero) := by
      funext k
      rw [Finset.sum_eq_single k]
      · simp [biquad_mul_one]
      · intro j _ hjk; simp [Ne.symm hjk, biquad_mul_zero, biquad_zero_eq]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hw, dRhoW0_sum_w]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [dRhoW0_mul_left]
    have hBasis : dRhoW0 X (fun k => if k = j then Biquad.one else Biquad.zero) i = Biquad.zero := by
      have h1 := hc (w1Basis (0, j)) (w1Basis_in_W1Gamma (0, j)) (0, 0) i
      rw [← dRhoW1_linear_sum] at h1
      have hMatId : matGalAct (0, 0) X = X := by funext a b; exact galAct_id (X a b)
      have hVecId : w1Basis (0, j) (0, 0) = fun k => if k = j then Biquad.one else Biquad.zero := by
        funext k; dsimp only [w1Basis]; by_cases h : k = j <;> simp [h, galAct_id, biquadBasis, Biquad.one]
      unfold dRhoW1 at h1
      rw [hMatId, hVecId] at h1
      exact h1
    rw [hBasis, biquad_mul_zero]; rfl
  have hX0 := dRhoW0_injective_sl4 X hTr hW0
  exact lieGBasis_linIndep_mat c hX0

end OMA.P_mo_479617

theorem OMA.solution : type_of% @OMA.S_mo_479617.main :=
  ⟨⟨OMA.P_mo_479617.biquad_mul_assoc,
    OMA.P_mo_479617.biquad_mul_comm,
    OMA.P_mo_479617.biquad_exists_inv,
    OMA.P_mo_479617.galAct_mul,
    OMA.P_mo_479617.galAct_comp⟩,
   ⟨OMA.P_mo_479617.w1Basis_in_W1Gamma,
    OMA.P_mo_479617.w1Gamma_span,
    OMA.P_mo_479617.w1Gamma_linIndep⟩,
   fun _ _ =>
     ⟨OMA.P_mo_479617.groupActW0_one,
      OMA.P_mo_479617.groupActW0_mul,
      OMA.P_mo_479617.groupActW0_ker⟩,
   ⟨OMA.P_mo_479617.dRhoW0_preserves_W0Gamma,
    OMA.P_mo_479617.dRhoW1_preserves_W1Gamma,
    OMA.P_mo_479617.dRhoW0_bracket,
    OMA.P_mo_479617.dRhoW1_bracket,
    OMA.P_mo_479617.matTraceL_lieGBasis,
    OMA.P_mo_479617.sl4_span_dRho,
    OMA.P_mo_479617.linIndep_W0Gamma,
    OMA.P_mo_479617.linIndep_W1Gamma⟩⟩
