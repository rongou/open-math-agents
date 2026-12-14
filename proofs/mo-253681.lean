import OMAStatements.S_mo_253681

namespace OMA.P_mo_253681

open OMA.S_mo_253681

/-!
## Section 1: Elementary AbGroup2TF and Fin-vector algebra
-/

private theorem ab_add_zero {V : Type} (G : AbGroup2TF V) (x : V) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_right_neg {V : Type} (G : AbGroup2TF V) (x : V) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_add_left_cancel {V : Type} (G : AbGroup2TF V) {a x y : V}
    (h : G.add a x = G.add a y) : x = y := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

private theorem ab_neg_unique {V : Type} (G : AbGroup2TF V) {x y : V}
    (h : G.add x y = G.zero) : y = G.neg x := by
  apply ab_add_left_cancel G (a := x)
  rw [h, ab_add_right_neg]

private theorem ab_neg_zero {V : Type} (G : AbGroup2TF V) : G.neg G.zero = G.zero :=
  (ab_neg_unique G (G.zero_add G.zero)).symm

private theorem ab_neg_neg {V : Type} (G : AbGroup2TF V) (x : V) : G.neg (G.neg x) = x :=
  (ab_neg_unique G (G.add_left_neg x)).symm

private theorem ab_map_zero {V : Type} (G : AbGroup2TF V) (f : V → V)
    (hadd : ∀ x y, f (G.add x y) = G.add (f x) (f y)) : f G.zero = G.zero := by
  have h : G.add (f G.zero) (f G.zero) = G.add (f G.zero) G.zero := by
    rw [← hadd, G.zero_add, ab_add_zero]
  exact ab_add_left_cancel G h

private theorem ab_map_neg {V : Type} (G : AbGroup2TF V) (f : V → V)
    (hadd : ∀ x y, f (G.add x y) = G.add (f x) (f y)) (x : V) : f (G.neg x) = G.neg (f x) := by
  apply ab_neg_unique G
  rw [← hadd, ab_add_right_neg, ab_map_zero G f hadd]

private theorem ab_eq_zero_of_eq_neg {V : Type} (G : AbGroup2TF V) {x : V}
    (h : x = G.neg x) : x = G.zero := by
  apply G.two_torsion_free
  have h1 : G.add (G.neg x) x = G.add x x := by rw [← h]
  rw [← h1]
  exact G.add_left_neg x

private theorem finSum_zero : ∀ {n : Nat}, finSum (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by
    simp only [finSum, Int.zero_add]
    exact finSum_zero

private theorem finSum_congr : ∀ {n : Nat} {f g : Fin n → Int}, (∀ i, f i = g i) →
    finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [finSum]
    rw [h _, finSum_congr (fun i => h _)]

private theorem finSum_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [finSum]
    rw [finSum_add]
    omega

private theorem finSum_neg : ∀ {n : Nat} (f : Fin n → Int),
    finSum (fun i => - f i) = - finSum f
  | 0, _ => rfl
  | _ + 1, f => by
    simp only [finSum]
    rw [finSum_neg]
    omega

private theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  have h1 : (fun i => f i - g i) = (fun i => f i + (- g i)) := by
    funext i; omega
  rw [h1, finSum_add, finSum_neg]
  omega

private theorem finSum_scale_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    finSum (fun i => c * f i) = c * finSum f
  | 0, _, _ => by simp [finSum]
  | _ + 1, c, f => by
    simp only [finSum]
    rw [finSum_scale_left, Int.mul_add]

private theorem finSum_scale_right {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  have h1 : (fun i => f i * c) = (fun i => c * f i) := by funext i; exact Int.mul_comm _ _
  rw [h1, finSum_scale_left, Int.mul_comm]

private theorem finSum_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j))
  | 0, _, _ => by
    simp only [finSum]
    symm
    exact finSum_zero
  | _ + 1, _, f => by
    simp only [finSum]
    rw [finSum_comm (fun i j => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j), ← finSum_add]

private theorem finSum_ite_eq : ∀ {n : Nat} (j : Fin n) (f : Fin n → Int),
    finSum (fun i : Fin n => if i = j then f i else 0) = f j
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, f => by
    simp only [finSum]
    by_cases hj : j.1 = n
    · have hjeq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext hj.symm
      rw [if_pos hjeq]
      have hzero : finSum (fun i : Fin n =>
          if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = j then
            f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro i
          have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠ j := by
            intro h; have hval := congrArg Fin.val h; simp only at hval; have := i.2; omega
          simp [hne]
      rw [hzero, Int.add_zero, hjeq]
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
        intro h; exact hj (congrArg Fin.val h).symm
      rw [if_neg hne, Int.zero_add]
      have hjlt : j.1 < n := by have := j.2; omega
      let j' : Fin n := ⟨j.1, hjlt⟩
      have hcong : finSum (fun i : Fin n =>
          if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = j then
            f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          else 0) =
          finSum (fun i : Fin n => if i = j' then f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else 0) := by
        apply finSum_congr
        intro i
        by_cases h : i = j'
        · have h1 : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = j :=
            Fin.ext (by simpa [j'] using congrArg Fin.val h)
          rw [if_pos h1, if_pos h]
        · have h1 : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠ j := fun heq =>
            h (Fin.ext (by simpa [j'] using congrArg Fin.val heq))
          rw [if_neg h1, if_neg h]
      rw [hcong, finSum_ite_eq j']

/-- Sum of vectors indexed by Fin m. -/
private def vecSum {n : Nat} : {m : Nat} → (Fin m → (Fin n → Int)) → (Fin n → Int)
  | 0, _ => vecZero
  | m + 1, f => vecAdd (f ⟨m, Nat.lt_succ_self m⟩) (vecSum (fun i : Fin m => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))

private theorem vecSum_apply {n : Nat} : ∀ {m : Nat} (f : Fin m → (Fin n → Int)) (k : Fin n),
    vecSum f k = finSum (fun i => f i k)
  | 0, _, _ => rfl
  | _ + 1, f, k => by
    simp only [vecSum, vecAdd, finSum]
    rw [vecSum_apply]

private theorem vec_basis_decomp {n : Nat} (x : Fin n → Int) :
    x = vecSum (fun i : Fin n => vecSmul (x i) (stdBasis i)) := by
  funext k
  rw [vecSum_apply]
  have h : finSum (fun i : Fin n => vecSmul (x i) (stdBasis i) k) =
      finSum (fun i : Fin n => if i = k then x i else 0) := by
    apply finSum_congr
    intro i
    simp only [vecSmul, stdBasis]
    by_cases hik : i = k
    · subst hik; simp
    · have hki : k ≠ i := Ne.symm hik
      simp [hik, hki]
  rw [h, finSum_ite_eq k x]

private theorem map_vecSum {n p : Nat} (f : (Fin n → Int) → (Fin p → Int))
    (hadd : ∀ x y, f (vecAdd x y) = vecAdd (f x) (f y))
    (hzero : f vecZero = vecZero) :
    ∀ {m : Nat} (g : Fin m → (Fin n → Int)),
      f (vecSum g) = vecSum (fun i => f (g i))
  | 0, _ => hzero
  | _ + 1, g => by
    simp only [vecSum]
    rw [hadd, map_vecSum f hadd hzero]

private theorem map_zero_of_add {n p : Nat} (f : (Fin n → Int) → (Fin p → Int))
    (hadd : ∀ x y, f (vecAdd x y) = vecAdd (f x) (f y)) : f vecZero = vecZero := by
  funext k
  have h := congrFun (hadd vecZero vecZero) k
  have hz : vecAdd (vecZero : Fin n → Int) vecZero = vecZero := by funext j; rfl
  rw [hz] at h
  simp only [vecAdd, vecZero] at h ⊢
  omega

private theorem linear_eq_of_basis {n p : Nat} (f g : (Fin n → Int) → (Fin p → Int))
    (hf_add : ∀ x y, f (vecAdd x y) = vecAdd (f x) (f y))
    (hf_smul : ∀ c x, f (vecSmul c x) = vecSmul c (f x))
    (hg_add : ∀ x y, g (vecAdd x y) = vecAdd (g x) (g y))
    (hg_smul : ∀ c x, g (vecSmul c x) = vecSmul c (g x))
    (hbasis : ∀ i : Fin n, f (stdBasis i) = g (stdBasis i)) :
    ∀ x, f x = g x := by
  intro x
  conv => lhs; rw [vec_basis_decomp x]
  conv => rhs; rw [vec_basis_decomp x]
  rw [map_vecSum f hf_add (map_zero_of_add f hf_add),
      map_vecSum g hg_add (map_zero_of_add g hg_add)]
  funext k
  rw [vecSum_apply, vecSum_apply]
  apply finSum_congr
  intro i
  rw [hf_smul, hg_smul, hbasis i]

private theorem bilinear_eq_of_basis {n p : Nat} (f g : (Fin n → Int) → (Fin n → Int) → (Fin p → Int))
    (hf_al : ∀ x1 x2 y, f (vecAdd x1 x2) y = vecAdd (f x1 y) (f x2 y))
    (hf_sl : ∀ c x y, f (vecSmul c x) y = vecSmul c (f x y))
    (hf_ar : ∀ x y1 y2, f x (vecAdd y1 y2) = vecAdd (f x y1) (f x y2))
    (hf_sr : ∀ c x y, f x (vecSmul c y) = vecSmul c (f x y))
    (hg_al : ∀ x1 x2 y, g (vecAdd x1 x2) y = vecAdd (g x1 y) (g x2 y))
    (hg_sl : ∀ c x y, g (vecSmul c x) y = vecSmul c (g x y))
    (hg_ar : ∀ x y1 y2, g x (vecAdd y1 y2) = vecAdd (g x y1) (g x y2))
    (hg_sr : ∀ c x y, g x (vecSmul c y) = vecSmul c (g x y))
    (hbasis : ∀ i j : Fin n, f (stdBasis i) (stdBasis j) = g (stdBasis i) (stdBasis j)) :
    ∀ x y, f x y = g x y := by
  intro x y
  apply linear_eq_of_basis (fun u => f u y) (fun u => g u y)
    (fun u1 u2 => hf_al u1 u2 y) (fun c u => hf_sl c u y)
    (fun u1 u2 => hg_al u1 u2 y) (fun c u => hg_sl c u y) _ x
  intro i
  exact linear_eq_of_basis (f (stdBasis i)) (g (stdBasis i))
    (hf_ar (stdBasis i)) (hf_sr · (stdBasis i))
    (hg_ar (stdBasis i)) (hg_sr · (stdBasis i)) (hbasis i) y

private theorem trilinear_zero_of_basis {n p : Nat}
    (F : (Fin n → Int) → (Fin n → Int) → (Fin n → Int) → (Fin p → Int))
    (h_a1 : ∀ x1 x2 y z, F (vecAdd x1 x2) y z = vecAdd (F x1 y z) (F x2 y z))
    (h_s1 : ∀ c x y z, F (vecSmul c x) y z = vecSmul c (F x y z))
    (h_a2 : ∀ x y1 y2 z, F x (vecAdd y1 y2) z = vecAdd (F x y1 z) (F x y2 z))
    (h_s2 : ∀ c x y z, F x (vecSmul c y) z = vecSmul c (F x y z))
    (h_a3 : ∀ x y z1 z2, F x y (vecAdd z1 z2) = vecAdd (F x y z1) (F x y z2))
    (h_s3 : ∀ c x y z, F x y (vecSmul c z) = vecSmul c (F x y z))
    (hbasis : ∀ i j k : Fin n, F (stdBasis i) (stdBasis j) (stdBasis k) = vecZero) :
    ∀ x y z, F x y z = vecZero := by
  intro x y z
  have h1 : ∀ u, F u y z = vecZero :=
    linear_eq_of_basis (fun u => F u y z) (fun _ => vecZero)
      (fun u1 u2 => h_a1 u1 u2 y z) (fun c u => h_s1 c u y z)
      (fun _ _ => by funext k; rfl) (fun _ _ => by funext k; simp [vecSmul, vecZero])
      (fun i =>
        bilinear_eq_of_basis (F (stdBasis i)) (fun _ _ => vecZero)
          (h_a2 (stdBasis i)) (fun c u v => h_s2 c (stdBasis i) u v)
          (h_a3 (stdBasis i)) (fun c u v => h_s3 c (stdBasis i) u v)
          (fun _ _ _ => by funext k; rfl) (fun _ _ _ => by funext k; simp [vecSmul, vecZero])
          (fun _ _ _ => by funext k; rfl) (fun _ _ _ => by funext k; simp [vecSmul, vecZero])
          (hbasis i) y z)
  exact h1 x

private theorem quad_linear_zero_of_basis {n p : Nat}
    (F : (Fin n → Int) → (Fin n → Int) → (Fin n → Int) → (Fin p → Int))
    (h_a1 : ∀ x1 x2 y z, F (vecAdd x1 x2) y z = vecAdd (F x1 y z) (F x2 y z))
    (h_s1 : ∀ c x y z, F (vecSmul c x) y z = vecSmul c (F x y z))
    (h_a2 : ∀ x y1 y2 z, F x (vecAdd y1 y2) z = vecAdd (F x y1 z) (F x y2 z))
    (h_s2 : ∀ c x y z, F x (vecSmul c y) z = vecSmul c (F x y z))
    (h_a3 : ∀ x y z1 z2, F x y (vecAdd z1 z2) = vecAdd (F x y z1) (F x y z2))
    (h_s3 : ∀ c x y z, F x y (vecSmul c z) = vecSmul c (F x y z))
    (hbasis : ∀ i j k : Fin n,
      vecAdd (F (stdBasis i) (stdBasis j) (stdBasis k))
        (F (stdBasis j) (stdBasis i) (stdBasis k)) = vecZero) :
    ∀ x y, F x x y = vecZero := by
  have hsym : ∀ u v w, vecAdd (F u v w) (F v u w) = vecZero := by
    apply trilinear_zero_of_basis (fun u v w => vecAdd (F u v w) (F v u w))
    · intro x1 x2 y z; rw [h_a1, h_a2]; funext k; simp only [vecAdd]; omega
    · intro c x y z; rw [h_s1, h_s2]; funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add]
    · intro x y1 y2 z; rw [h_a2, h_a1]; funext k; simp only [vecAdd]; omega
    · intro c x y z; rw [h_s2, h_s1]; funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add]
    · intro x y z1 z2; rw [h_a3, h_a3]; funext k; simp only [vecAdd]; omega
    · intro c x y z; rw [h_s3, h_s3]; funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add]
    · exact hbasis
  intro x y
  funext k
  have h := congrFun (hsym x x y) k
  simp only [vecAdd, vecZero] at h ⊢
  omega

private theorem quad_bilinear_zero_of_basis {n p : Nat}
    (F : (Fin n → Int) → (Fin n → Int) → (Fin n → Int) → (Fin n → Int) → (Fin p → Int))
    (h_a1 : ∀ x1 x2 y z w, F (vecAdd x1 x2) y z w = vecAdd (F x1 y z w) (F x2 y z w))
    (h_s1 : ∀ c x y z w, F (vecSmul c x) y z w = vecSmul c (F x y z w))
    (h_a2 : ∀ x y1 y2 z w, F x (vecAdd y1 y2) z w = vecAdd (F x y1 z w) (F x y2 z w))
    (h_s2 : ∀ c x y z w, F x (vecSmul c y) z w = vecSmul c (F x y z w))
    (h_a3 : ∀ x y z1 z2 w, F x y (vecAdd z1 z2) w = vecAdd (F x y z1 w) (F x y z2 w))
    (h_s3 : ∀ c x y z w, F x y (vecSmul c z) w = vecSmul c (F x y z w))
    (h_a4 : ∀ x y z w1 w2, F x y z (vecAdd w1 w2) = vecAdd (F x y z w1) (F x y z w2))
    (h_s4 : ∀ c x y z w, F x y z (vecSmul c w) = vecSmul c (F x y z w))
    (hbasis : ∀ a b c d : Fin n,
      vecAdd (F (stdBasis a) (stdBasis b) (stdBasis c) (stdBasis d))
        (F (stdBasis b) (stdBasis a) (stdBasis c) (stdBasis d)) = vecZero) :
    ∀ x y z, F x x y z = vecZero := by
  intro x y z
  apply linear_eq_of_basis (fun u => F x x y u) (fun _ => vecZero)
    (h_a4 x x y) (fun c u => h_s4 c x x y u)
    (fun _ _ => by funext k; rfl) (fun _ _ => by funext k; simp [vecSmul, vecZero]) _ z
  intro d
  exact quad_linear_zero_of_basis (fun u v w => F u v w (stdBasis d))
    (fun u1 u2 v w => h_a1 u1 u2 v w (stdBasis d))
    (fun c u v w => h_s1 c u v w (stdBasis d))
    (fun u v1 v2 w => h_a2 u v1 v2 w (stdBasis d))
    (fun c u v w => h_s2 c u v w (stdBasis d))
    (fun u v w1 w2 => h_a3 u v w1 w2 (stdBasis d))
    (fun c u v w => h_s3 c u v w (stdBasis d))
    (fun a b c => hbasis a b c d) x y

/-!
## Section 2: Part 1 — Strict A-bilinear Lie algebra hierarchy (C vs H vs O)
-/

private theorem affCJ_add (x y : Fin 4 → Int) :
    affCJ (vecAdd x y) = vecAdd (affCJ x) (affCJ y) := by
  funext k; match k with
  | ⟨0, _⟩ => simp [affCJ, vecAdd]; omega
  | ⟨1, _⟩ => simp [affCJ, vecAdd]
  | ⟨2, _⟩ => simp [affCJ, vecAdd]; omega
  | ⟨3, _⟩ => simp [affCJ, vecAdd]

private theorem affCJ_smul (c : Int) (x : Fin 4 → Int) :
    affCJ (vecSmul c x) = vecSmul c (affCJ x) := by
  funext k; match k with
  | ⟨0, _⟩ => simp [affCJ, vecSmul, Int.mul_neg]
  | ⟨1, _⟩ => simp [affCJ, vecSmul]
  | ⟨2, _⟩ => simp [affCJ, vecSmul, Int.mul_neg]
  | ⟨3, _⟩ => simp [affCJ, vecSmul]

private theorem affCBracket_add_left (x1 x2 y : Fin 4 → Int) :
    affCBracket (vecAdd x1 x2) y = vecAdd (affCBracket x1 y) (affCBracket x2 y) := by
  funext k; match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ =>
    simp only [affCBracket, vecAdd]
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]; omega
  | ⟨3, _⟩ =>
    simp only [affCBracket, vecAdd]
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]; omega

private theorem affCBracket_add_right (x y1 y2 : Fin 4 → Int) :
    affCBracket x (vecAdd y1 y2) = vecAdd (affCBracket x y1) (affCBracket x y2) := by
  funext k; match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ =>
    simp only [affCBracket, vecAdd]
    rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]; omega
  | ⟨3, _⟩ =>
    simp only [affCBracket, vecAdd]
    rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]; omega

private theorem affCBracket_smul_left (c : Int) (x y : Fin 4 → Int) :
    affCBracket (vecSmul c x) y = vecSmul c (affCBracket x y) := by
  funext k; match k with
  | ⟨0, _⟩ => simp [affCBracket, vecSmul]
  | ⟨1, _⟩ => simp [affCBracket, vecSmul]
  | ⟨2, _⟩ =>
    simp only [affCBracket, vecSmul, Int.mul_sub, Int.mul_assoc]
    have h1 : y 0 * (c * x 2) = c * (y 0 * x 2) := by rw [← Int.mul_assoc, Int.mul_comm (y 0) c, Int.mul_assoc]
    have h2 : y 1 * (c * x 3) = c * (y 1 * x 3) := by rw [← Int.mul_assoc, Int.mul_comm (y 1) c, Int.mul_assoc]
    rw [h1, h2]
  | ⟨3, _⟩ =>
    simp only [affCBracket, vecSmul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    have h1 : y 0 * (c * x 3) = c * (y 0 * x 3) := by rw [← Int.mul_assoc, Int.mul_comm (y 0) c, Int.mul_assoc]
    have h2 : y 1 * (c * x 2) = c * (y 1 * x 2) := by rw [← Int.mul_assoc, Int.mul_comm (y 1) c, Int.mul_assoc]
    rw [h1, h2]

private theorem affCBracket_smul_right (c : Int) (x y : Fin 4 → Int) :
    affCBracket x (vecSmul c y) = vecSmul c (affCBracket x y) := by
  funext k; match k with
  | ⟨0, _⟩ => simp [affCBracket, vecSmul]
  | ⟨1, _⟩ => simp [affCBracket, vecSmul]
  | ⟨2, _⟩ =>
    simp only [affCBracket, vecSmul, Int.mul_sub, Int.mul_assoc]
    have h1 : x 0 * (c * y 2) = c * (x 0 * y 2) := by rw [← Int.mul_assoc, Int.mul_comm (x 0) c, Int.mul_assoc]
    have h2 : x 1 * (c * y 3) = c * (x 1 * y 3) := by rw [← Int.mul_assoc, Int.mul_comm (x 1) c, Int.mul_assoc]
    rw [h1, h2]
  | ⟨3, _⟩ =>
    simp only [affCBracket, vecSmul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    have h1 : x 0 * (c * y 3) = c * (x 0 * y 3) := by rw [← Int.mul_assoc, Int.mul_comm (x 0) c, Int.mul_assoc]
    have h2 : x 1 * (c * y 2) = c * (x 1 * y 2) := by rw [← Int.mul_assoc, Int.mul_comm (x 1) c, Int.mul_assoc]
    rw [h1, h2]

private theorem part1a_affC :
    (∀ x, affCJ (affCJ x) = vecNeg x) ∧
    (∀ x, affCBracket x x = vecZero) ∧
    (∀ x y z,
      vecAdd (vecAdd (affCBracket (affCBracket x y) z) (affCBracket (affCBracket y z) x))
        (affCBracket (affCBracket z x) y) = vecZero) ∧
    (∀ x y, affCBracket (affCJ x) y = affCJ (affCBracket x y)) ∧
    (∀ x y, affCBracket x (affCJ y) = affCJ (affCBracket x y)) ∧
    (∃ x y, affCBracket x y ≠ vecZero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; funext k; match k with
    | ⟨0, _⟩ => simp [affCJ, vecNeg]
    | ⟨1, _⟩ => simp [affCJ, vecNeg]
    | ⟨2, _⟩ => simp [affCJ, vecNeg]
    | ⟨3, _⟩ => simp [affCJ, vecNeg]
  · intro x; funext k; match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => simp [affCBracket, vecZero]
    | ⟨3, _⟩ => simp [affCBracket, vecZero]
  · apply trilinear_zero_of_basis
    · intro x1 x2 y z
      rw [affCBracket_add_left, affCBracket_add_left, affCBracket_add_right, affCBracket_add_right, affCBracket_add_left]
      funext k; simp only [vecAdd]; omega
    · intro c x y z
      rw [affCBracket_smul_left, affCBracket_smul_left, affCBracket_smul_right, affCBracket_smul_right, affCBracket_smul_left]
      funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add, Int.mul_add]
    · intro x y1 y2 z
      rw [affCBracket_add_right, affCBracket_add_left, affCBracket_add_left, affCBracket_add_left, affCBracket_add_right]
      funext k; simp only [vecAdd]; omega
    · intro c x y z
      rw [affCBracket_smul_right, affCBracket_smul_left, affCBracket_smul_left, affCBracket_smul_left, affCBracket_smul_right]
      funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add, Int.mul_add]
    · intro x y z1 z2
      rw [affCBracket_add_right, affCBracket_add_right, affCBracket_add_left, affCBracket_add_left, affCBracket_add_left]
      funext k; simp only [vecAdd]; omega
    · intro c x y z
      rw [affCBracket_smul_right, affCBracket_smul_right, affCBracket_smul_left, affCBracket_smul_left, affCBracket_smul_left]
      funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add, Int.mul_add]
    · intro i j k
      funext r
      revert i j k r
      decide
  · apply bilinear_eq_of_basis
    · intro x1 x2 y; rw [affCJ_add, affCBracket_add_left]
    · intro c x y; rw [affCJ_smul, affCBracket_smul_left]
    · intro x y1 y2; rw [affCBracket_add_right]
    · intro c x y; rw [affCBracket_smul_right]
    · intro x1 x2 y; rw [affCBracket_add_left, affCJ_add]
    · intro c x y; rw [affCBracket_smul_left, affCJ_smul]
    · intro x y1 y2; rw [affCBracket_add_right, affCJ_add]
    · intro c x y; rw [affCBracket_smul_right, affCJ_smul]
    · intro i j; funext r; revert i j r; decide
  · apply bilinear_eq_of_basis
    · intro x1 x2 y; rw [affCBracket_add_left]
    · intro c x y; rw [affCBracket_smul_left]
    · intro x y1 y2; rw [affCJ_add, affCBracket_add_right]
    · intro c x y; rw [affCJ_smul, affCBracket_smul_right]
    · intro x1 x2 y; rw [affCBracket_add_left, affCJ_add]
    · intro c x y; rw [affCBracket_smul_left, affCJ_smul]
    · intro x y1 y2; rw [affCBracket_add_right, affCJ_add]
    · intro c x y; rw [affCBracket_smul_right, affCJ_smul]
    · intro i j; funext r; revert i j r; decide
  · refine ⟨stdBasis 0, stdBasis 2, fun h => ?_⟩
    have h2 := congrFun h 2
    exact absurd h2 (by decide)

private theorem part1b_quat_abelian :
    ∀ (V : Type) (L : LieAlg V) (Q : QuatAction L.toAbGroup2TF),
      (∀ x y, L.bracket (Q.I x) y = Q.I (L.bracket x y)) →
      (∀ x y, L.bracket x (Q.I y) = Q.I (L.bracket x y)) →
      (∀ x y, L.bracket (Q.J x) y = Q.J (L.bracket x y)) →
      (∀ x y, L.bracket x (Q.J y) = Q.J (L.bracket x y)) →
      ∀ x y, L.bracket x y = L.zero := by
  intro V L Q hIl _ _ hJr x y
  let z := L.bracket x y
  have hKz : Q.K z = L.neg (Q.K z) := by
    calc Q.K z = Q.I (Q.J (L.bracket x y)) := (Q.IJ z).symm
      _ = Q.I (L.bracket x (Q.J y)) := by rw [← hJr x y]
      _ = L.bracket (Q.I x) (Q.J y) := (hIl x (Q.J y)).symm
      _ = Q.J (L.bracket (Q.I x) y) := hJr (Q.I x) y
      _ = Q.J (Q.I (L.bracket x y)) := by rw [hIl x y]
      _ = L.neg (Q.K z) := Q.JI z
  have hKz0 : Q.K z = L.zero := ab_eq_zero_of_eq_neg L.toAbGroup2TF hKz
  have hnegz : L.neg z = L.zero := by
    calc L.neg z = Q.K (Q.K z) := (Q.K_sq z).symm
      _ = Q.K L.zero := by rw [hKz0]
      _ = L.zero := ab_map_zero L.toAbGroup2TF Q.K Q.K_add
  calc z = L.neg (L.neg z) := (ab_neg_neg L.toAbGroup2TF z).symm
    _ = L.neg L.zero := by rw [hnegz]
    _ = L.zero := ab_neg_zero L.toAbGroup2TF

private theorem part1c_oct_module_zero :
    ∀ (V : Type) (G : AbGroup2TF V) (act : (Fin 8 → Int) → V → V),
      (∀ x, act (stdBasis 0) x = x) →
      (∀ a b x, act (vecAdd a b) x = G.add (act a x) (act b x)) →
      (∀ a b x, act (octMul a b) x = act a (act b x)) →
      ∀ x : V, x = G.zero := by
  intro V G act h1 hadd hmul x
  have hzero_act : act vecZero x = G.zero := by
    have h : G.add (act vecZero x) (act vecZero x) = G.add (act vecZero x) G.zero := by
      rw [← hadd, show vecAdd (vecZero : Fin 8 → Int) vecZero = vecZero from by funext k; rfl,
        ab_add_zero]
    exact ab_add_left_cancel G h
  have hneg_act : ∀ a, act (vecNeg a) x = G.neg (act a x) := by
    intro a
    apply ab_neg_unique G
    rw [← hadd, show vecAdd a (vecNeg a) = vecZero from by funext k; simp only [vecAdd, vecNeg, vecZero]; omega,
      hzero_act]
  have hassoc1 : octMul (octMul (stdBasis 1) (stdBasis 2)) (stdBasis 4) = stdBasis 7 := by
    funext k; revert k; decide
  have hassoc2 : octMul (stdBasis 1) (octMul (stdBasis 2) (stdBasis 4)) = vecNeg (stdBasis 7) := by
    funext k; revert k; decide
  have he7_sq : octMul (stdBasis 7) (stdBasis 7) = vecNeg (stdBasis 0) := by
    funext k; revert k; decide
  have he7_eq : act (stdBasis 7) x = G.neg (act (stdBasis 7) x) := by
    calc act (stdBasis 7) x
        = act (octMul (octMul (stdBasis 1) (stdBasis 2)) (stdBasis 4)) x := by rw [hassoc1]
      _ = act (stdBasis 1) (act (stdBasis 2) (act (stdBasis 4) x)) := by rw [hmul, hmul]
      _ = act (octMul (stdBasis 1) (octMul (stdBasis 2) (stdBasis 4))) x := by rw [hmul (stdBasis 1), hmul (stdBasis 2)]
      _ = act (vecNeg (stdBasis 7)) x := by rw [hassoc2]
      _ = G.neg (act (stdBasis 7) x) := hneg_act (stdBasis 7)
  have he7_zero : act (stdBasis 7) x = G.zero := ab_eq_zero_of_eq_neg G he7_eq
  have hact_zero_r : ∀ a, act a G.zero = G.zero := by
    intro a
    have h0 : G.zero = act vecZero x := hzero_act.symm
    have hmz : octMul a vecZero = vecZero := by
      funext k
      simp only [octMul, vecZero, Int.mul_zero]
      have hz1 : ∀ i : Fin 8, finSum (fun j : Fin 8 =>
          if (octBasisMul i j).2 = k then 0 else 0) = 0 := by
        intro i
        rw [finSum_congr (g := fun _ => 0) (fun j => by split <;> rfl)]
        exact finSum_zero
      rw [finSum_congr hz1]
      exact finSum_zero
    rw [h0, ← hmul, hmz, hzero_act]
  have hnegx : G.neg x = G.zero := by
    calc G.neg x = G.neg (act (stdBasis 0) x) := by rw [h1]
      _ = act (vecNeg (stdBasis 0)) x := (hneg_act (stdBasis 0)).symm
      _ = act (octMul (stdBasis 7) (stdBasis 7)) x := by rw [he7_sq]
      _ = act (stdBasis 7) (act (stdBasis 7) x) := hmul _ _ _
      _ = act (stdBasis 7) G.zero := by rw [he7_zero]
      _ = G.zero := hact_zero_r (stdBasis 7)
  calc x = G.neg (G.neg x) := (ab_neg_neg G x).symm
    _ = G.neg G.zero := by rw [hnegx]
    _ = G.zero := ab_neg_zero G

/-!
## Section 3: Part 2a — Quaternionic hypercomplex witness Z + su(2)
-/

private theorem quatL_add (i : Fin 3) (x y : Fin 4 → Int) :
    quatL i (vecAdd x y) = vecAdd (quatL i x) (quatL i y) := by
  funext k
  match i, k with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [quatL, vecAdd]; omega
  | ⟨0, _⟩, ⟨1, _⟩ => simp [quatL, vecAdd]
  | ⟨0, _⟩, ⟨2, _⟩ => simp [quatL, vecAdd]; omega
  | ⟨0, _⟩, ⟨3, _⟩ => simp [quatL, vecAdd]
  | ⟨1, _⟩, ⟨0, _⟩ => simp [quatL, vecAdd]; omega
  | ⟨1, _⟩, ⟨1, _⟩ => simp [quatL, vecAdd]
  | ⟨1, _⟩, ⟨2, _⟩ => simp [quatL, vecAdd]
  | ⟨1, _⟩, ⟨3, _⟩ => simp [quatL, vecAdd]; omega
  | ⟨2, _⟩, ⟨0, _⟩ => simp [quatL, vecAdd]; omega
  | ⟨2, _⟩, ⟨1, _⟩ => simp [quatL, vecAdd]; omega
  | ⟨2, _⟩, ⟨2, _⟩ => simp [quatL, vecAdd]
  | ⟨2, _⟩, ⟨3, _⟩ => simp [quatL, vecAdd]

private theorem quatL_smul (i : Fin 3) (c : Int) (x : Fin 4 → Int) :
    quatL i (vecSmul c x) = vecSmul c (quatL i x) := by
  funext k
  match i, k with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [quatL, vecSmul, Int.mul_neg]
  | ⟨0, _⟩, ⟨1, _⟩ => simp [quatL, vecSmul]
  | ⟨0, _⟩, ⟨2, _⟩ => simp [quatL, vecSmul, Int.mul_neg]
  | ⟨0, _⟩, ⟨3, _⟩ => simp [quatL, vecSmul]
  | ⟨1, _⟩, ⟨0, _⟩ => simp [quatL, vecSmul, Int.mul_neg]
  | ⟨1, _⟩, ⟨1, _⟩ => simp [quatL, vecSmul]
  | ⟨1, _⟩, ⟨2, _⟩ => simp [quatL, vecSmul]
  | ⟨1, _⟩, ⟨3, _⟩ => simp [quatL, vecSmul, Int.mul_neg]
  | ⟨2, _⟩, ⟨0, _⟩ => simp [quatL, vecSmul, Int.mul_neg]
  | ⟨2, _⟩, ⟨1, _⟩ => simp [quatL, vecSmul, Int.mul_neg]
  | ⟨2, _⟩, ⟨2, _⟩ => simp [quatL, vecSmul]
  | ⟨2, _⟩, ⟨3, _⟩ => simp [quatL, vecSmul]

private theorem su2_add_left (x1 x2 y : Fin 4 → Int) :
    su2PlusZBracket (vecAdd x1 x2) y = vecAdd (su2PlusZBracket x1 y) (su2PlusZBracket x2 y) := by
  funext k; match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => simp only [su2PlusZBracket, vecAdd]; rw [Int.add_mul, Int.add_mul]; omega
  | ⟨2, _⟩ => simp only [su2PlusZBracket, vecAdd]; rw [Int.add_mul, Int.add_mul]; omega
  | ⟨3, _⟩ => simp only [su2PlusZBracket, vecAdd]; rw [Int.add_mul, Int.add_mul]; omega

private theorem su2_add_right (x y1 y2 : Fin 4 → Int) :
    su2PlusZBracket x (vecAdd y1 y2) = vecAdd (su2PlusZBracket x y1) (su2PlusZBracket x y2) := by
  funext k; match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => simp only [su2PlusZBracket, vecAdd]; rw [Int.mul_add, Int.mul_add]; omega
  | ⟨2, _⟩ => simp only [su2PlusZBracket, vecAdd]; rw [Int.mul_add, Int.mul_add]; omega
  | ⟨3, _⟩ => simp only [su2PlusZBracket, vecAdd]; rw [Int.mul_add, Int.mul_add]; omega

private theorem su2_smul_left (c : Int) (x y : Fin 4 → Int) :
    su2PlusZBracket (vecSmul c x) y = vecSmul c (su2PlusZBracket x y) := by
  funext k; match k with
  | ⟨0, _⟩ => simp [su2PlusZBracket, vecSmul]
  | ⟨1, _⟩ => simp [su2PlusZBracket, vecSmul, Int.mul_sub, Int.mul_assoc]
  | ⟨2, _⟩ => simp [su2PlusZBracket, vecSmul, Int.mul_sub, Int.mul_assoc]
  | ⟨3, _⟩ => simp [su2PlusZBracket, vecSmul, Int.mul_sub, Int.mul_assoc]

private theorem su2_smul_right (c : Int) (x y : Fin 4 → Int) :
    su2PlusZBracket x (vecSmul c y) = vecSmul c (su2PlusZBracket x y) := by
  funext k; match k with
  | ⟨0, _⟩ => simp [su2PlusZBracket, vecSmul]
  | ⟨1, _⟩ =>
    simp only [su2PlusZBracket, vecSmul, Int.mul_sub]
    have h1 : x 2 * (c * y 3) = c * (x 2 * y 3) := by rw [← Int.mul_assoc, Int.mul_comm (x 2) c, Int.mul_assoc]
    have h2 : x 3 * (c * y 2) = c * (x 3 * y 2) := by rw [← Int.mul_assoc, Int.mul_comm (x 3) c, Int.mul_assoc]
    rw [h1, h2]
  | ⟨2, _⟩ =>
    simp only [su2PlusZBracket, vecSmul, Int.mul_sub]
    have h1 : x 3 * (c * y 1) = c * (x 3 * y 1) := by rw [← Int.mul_assoc, Int.mul_comm (x 3) c, Int.mul_assoc]
    have h2 : x 1 * (c * y 3) = c * (x 1 * y 3) := by rw [← Int.mul_assoc, Int.mul_comm (x 1) c, Int.mul_assoc]
    rw [h1, h2]
  | ⟨3, _⟩ =>
    simp only [su2PlusZBracket, vecSmul, Int.mul_sub]
    have h1 : x 1 * (c * y 2) = c * (x 1 * y 2) := by rw [← Int.mul_assoc, Int.mul_comm (x 1) c, Int.mul_assoc]
    have h2 : x 2 * (c * y 1) = c * (x 2 * y 1) := by rw [← Int.mul_assoc, Int.mul_comm (x 2) c, Int.mul_assoc]
    rw [h1, h2]

private theorem part2a_su2PlusZ :
    (∀ i : Fin 3, ∀ x, quatL i (quatL i x) = vecNeg x) ∧
    (∀ x, su2PlusZBracket x x = vecZero) ∧
    (∀ x y z,
      vecAdd (vecAdd (su2PlusZBracket (su2PlusZBracket x y) z)
        (su2PlusZBracket (su2PlusZBracket y z) x))
        (su2PlusZBracket (su2PlusZBracket z x) y) = vecZero) ∧
    (∀ x, adTrace su2PlusZBracket x = 0) ∧
    (∀ i : Fin 3, ∀ x y, vecNijenhuis su2PlusZBracket (quatL i) x y = vecZero) ∧
    (∃ x y, su2PlusZBracket x y ≠ vecZero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply linear_eq_of_basis (fun x => quatL i (quatL i x)) vecNeg
      (fun x y => by rw [quatL_add, quatL_add]) (fun c x => by rw [quatL_smul, quatL_smul])
      (fun x y => by funext k; simp [vecAdd, vecNeg]; omega)
      (fun c x => by funext k; simp [vecSmul, vecNeg, Int.mul_neg])
    intro j; funext r; revert i j r; decide
  · intro x; funext k; match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => simp only [su2PlusZBracket, vecZero]; rw [Int.mul_comm (x 3) (x 2)]; omega
    | ⟨2, _⟩ => simp only [su2PlusZBracket, vecZero]; rw [Int.mul_comm (x 1) (x 3)]; omega
    | ⟨3, _⟩ => simp only [su2PlusZBracket, vecZero]; rw [Int.mul_comm (x 2) (x 1)]; omega
  · apply trilinear_zero_of_basis
    · intro x1 x2 y z
      rw [su2_add_left, su2_add_left, su2_add_right, su2_add_right, su2_add_left]
      funext k; simp only [vecAdd]; omega
    · intro c x y z
      rw [su2_smul_left, su2_smul_left, su2_smul_right, su2_smul_right, su2_smul_left]
      funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add, Int.mul_add]
    · intro x y1 y2 z
      rw [su2_add_right, su2_add_left, su2_add_left, su2_add_left, su2_add_right]
      funext k; simp only [vecAdd]; omega
    · intro c x y z
      rw [su2_smul_right, su2_smul_left, su2_smul_left, su2_smul_left, su2_smul_right]
      funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add, Int.mul_add]
    · intro x y z1 z2
      rw [su2_add_right, su2_add_right, su2_add_left, su2_add_left, su2_add_left]
      funext k; simp only [vecAdd]; omega
    · intro c x y z
      rw [su2_smul_right, su2_smul_right, su2_smul_left, su2_smul_left, su2_smul_left]
      funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add, Int.mul_add]
    · intro i j k; funext r; revert i j k r; decide
  · intro x
    simp [adTrace, finSum, su2PlusZBracket, stdBasis]
  · intro i
    apply bilinear_eq_of_basis (vecNijenhuis su2PlusZBracket (quatL i)) (fun _ _ => vecZero)
    · intro x1 x2 y
      simp only [vecNijenhuis, quatL_add, su2_add_left]
      funext k; simp only [vecAdd, vecSub]; omega
    · intro c x y
      simp only [vecNijenhuis, quatL_smul, su2_smul_left]
      funext k; simp only [vecSub, vecSmul]; rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
    · intro x y1 y2
      simp only [vecNijenhuis, quatL_add, su2_add_right]
      funext k; simp only [vecAdd, vecSub]; omega
    · intro c x y
      simp only [vecNijenhuis, quatL_smul, su2_smul_right]
      funext k; simp only [vecSub, vecSmul]; rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
    · intro _ _ _; funext k; rfl
    · intro _ _ _; funext k; simp [vecSmul, vecZero]
    · intro _ _ _; funext k; rfl
    · intro _ _ _; funext k; simp [vecSmul, vecZero]
    · intro a b; funext r; revert i a b r; decide
  · refine ⟨stdBasis 1, stdBasis 2, fun h => ?_⟩
    have h3 := congrFun h 3
    exact absurd h3 (by decide)

/-!
## Section 4: Octonion bilinearity, alternative laws, and Cl_7 anticommutation
-/

private theorem octMul_add_left (x1 x2 y : Fin 8 → Int) :
    octMul (vecAdd x1 x2) y = vecAdd (octMul x1 y) (octMul x2 y) := by
  funext k
  simp only [octMul, vecAdd]
  rw [← finSum_add]
  apply finSum_congr; intro i
  rw [← finSum_add]
  apply finSum_congr; intro j
  split
  · rw [Int.mul_add, Int.add_mul]
  · simp

private theorem octMul_add_right (x y1 y2 : Fin 8 → Int) :
    octMul x (vecAdd y1 y2) = vecAdd (octMul x y1) (octMul x y2) := by
  funext k
  simp only [octMul, vecAdd]
  rw [← finSum_add]
  apply finSum_congr; intro i
  rw [← finSum_add]
  apply finSum_congr; intro j
  split
  · rw [Int.mul_add]
  · simp

private theorem octMul_smul_left (c : Int) (x y : Fin 8 → Int) :
    octMul (vecSmul c x) y = vecSmul c (octMul x y) := by
  funext k
  simp only [octMul, vecSmul]
  rw [← finSum_scale_left]
  apply finSum_congr; intro i
  rw [← finSum_scale_left]
  apply finSum_congr; intro j
  split
  · have h : (octBasisMul i j).1 * (c * x i) * y j = c * ((octBasisMul i j).1 * x i * y j) := by
      rw [← Int.mul_assoc (octBasisMul i j).1 c (x i), Int.mul_comm (octBasisMul i j).1 c,
        Int.mul_assoc c (octBasisMul i j).1 (x i), Int.mul_assoc c ((octBasisMul i j).1 * x i) (y j)]
    exact h
  · simp

private theorem octMul_smul_right (c : Int) (x y : Fin 8 → Int) :
    octMul x (vecSmul c y) = vecSmul c (octMul x y) := by
  funext k
  simp only [octMul, vecSmul]
  rw [← finSum_scale_left]
  apply finSum_congr; intro i
  rw [← finSum_scale_left]
  apply finSum_congr; intro j
  split
  · have h : (octBasisMul i j).1 * x i * (c * y j) = c * ((octBasisMul i j).1 * x i * y j) := by
      rw [← Int.mul_assoc, Int.mul_comm ((octBasisMul i j).1 * x i) c, Int.mul_assoc]
    exact h
  · simp

private theorem octL_add (i : Fin 7) (x y : Fin 8 → Int) :
    octL i (vecAdd x y) = vecAdd (octL i x) (octL i y) :=
  octMul_add_right _ x y

private theorem octL_smul (i : Fin 7) (c : Int) (x : Fin 8 → Int) :
    octL i (vecSmul c x) = vecSmul c (octL i x) :=
  octMul_smul_right c _ x

private theorem octL_sub (i : Fin 7) (x y : Fin 8 → Int) :
    octL i (vecSub x y) = vecSub (octL i x) (octL i y) := by
  have h1 : vecSub x y = vecAdd x (vecSmul (-1) y) := by
    funext k; simp only [vecSub, vecAdd, vecSmul]; omega
  rw [h1, octL_add, octL_smul]
  funext k; simp only [vecAdd, vecSub, vecSmul]; omega

private theorem octMul_stdBasis (a b : Fin 8) :
    octMul (stdBasis a) (stdBasis b) = vecSmul (octBasisMul a b).1 (stdBasis (octBasisMul a b).2) := by
  funext k; revert a b k; decide

private theorem part2b_oct_alt_cl7 :
    (∀ x y, octMul x (octMul x y) = octMul (octMul x x) y) ∧
    (∀ x y, octMul (octMul y x) x = octMul y (octMul x x)) ∧
    (∀ i : Fin 7, ∀ x, octL i (octL i x) = vecNeg x) ∧
    (∀ i j : Fin 7, i ≠ j → ∀ x, vecAdd (octL i (octL j x)) (octL j (octL i x)) = vecZero) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    have h0 : vecSub (octMul x (octMul x y)) (octMul (octMul x x) y) = vecZero := by
      apply quad_linear_zero_of_basis (fun u v w => vecSub (octMul u (octMul v w)) (octMul (octMul u v) w))
      · intro x1 x2 v w; rw [octMul_add_left, octMul_add_left, octMul_add_left]; funext k; simp only [vecAdd, vecSub]; omega
      · intro c u v w; rw [octMul_smul_left, octMul_smul_left, octMul_smul_left]; funext k; simp only [vecSub, vecSmul]; rw [Int.mul_sub]
      · intro u v1 v2 w; rw [octMul_add_left, octMul_add_right, octMul_add_right, octMul_add_left]; funext k; simp only [vecAdd, vecSub]; omega
      · intro c u v w; rw [octMul_smul_left, octMul_smul_right, octMul_smul_right, octMul_smul_left]; funext k; simp only [vecSub, vecSmul]; rw [Int.mul_sub]
      · intro u v w1 w2; rw [octMul_add_right, octMul_add_right, octMul_add_right]; funext k; simp only [vecAdd, vecSub]; omega
      · intro c u v w; rw [octMul_smul_right, octMul_smul_right, octMul_smul_right]; funext k; simp only [vecSub, vecSmul]; rw [Int.mul_sub]
      · intro a b c
        simp only [octMul_stdBasis, octMul_smul_left, octMul_smul_right]
        funext r; revert a b c r; decide
    funext k
    have hk := congrFun h0 k
    simp only [vecSub, vecZero] at hk
    omega
  · intro x y
    have h0 : vecSub (octMul (octMul y x) x) (octMul y (octMul x x)) = vecZero := by
      apply quad_linear_zero_of_basis (fun u v w => vecSub (octMul (octMul w u) v) (octMul w (octMul u v)))
      · intro x1 x2 v w; rw [octMul_add_right, octMul_add_left, octMul_add_left, octMul_add_right]; funext k; simp only [vecAdd, vecSub]; omega
      · intro c u v w; rw [octMul_smul_right, octMul_smul_left, octMul_smul_left, octMul_smul_right]; funext k; simp only [vecSub, vecSmul]; rw [Int.mul_sub]
      · intro u v1 v2 w; rw [octMul_add_right, octMul_add_right, octMul_add_right]; funext k; simp only [vecAdd, vecSub]; omega
      · intro c u v w; rw [octMul_smul_right, octMul_smul_right, octMul_smul_right]; funext k; simp only [vecSub, vecSmul]; rw [Int.mul_sub]
      · intro u v w1 w2; rw [octMul_add_left, octMul_add_left, octMul_add_left]; funext k; simp only [vecAdd, vecSub]; omega
      · intro c u v w; rw [octMul_smul_left, octMul_smul_left, octMul_smul_left]; funext k; simp only [vecSub, vecSmul]; rw [Int.mul_sub]
      · intro a b c
        simp only [octMul_stdBasis, octMul_smul_left, octMul_smul_right]
        funext r; revert a b c r; decide
    funext k
    have hk := congrFun h0 k
    simp only [vecSub, vecZero] at hk
    omega
  · intro i
    apply linear_eq_of_basis (fun x => octL i (octL i x)) vecNeg
      (fun x y => by rw [octL_add, octL_add]) (fun c x => by rw [octL_smul, octL_smul])
      (fun x y => by funext k; simp [vecAdd, vecNeg]; omega)
      (fun c x => by funext k; simp [vecSmul, vecNeg, Int.mul_neg])
    intro j; funext r; revert i j r; decide
  · intro i j hij
    apply linear_eq_of_basis (fun x => vecAdd (octL i (octL j x)) (octL j (octL i x))) (fun _ => vecZero)
      (fun x y => by rw [octL_add, octL_add, octL_add, octL_add]; funext k; simp only [vecAdd]; omega)
      (fun c x => by rw [octL_smul, octL_smul, octL_smul, octL_smul]; funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add])
      (fun _ _ => by funext k; rfl) (fun _ _ => by funext k; simp [vecSmul, vecZero])
    intro a; simp only [octL, octMul_stdBasis, octMul_smul_right]; funext r; revert i j hij a r; decide

/-!
## Section 5: Part 2c & 2d — Exact Octonionic Nijenhuis Classification & Unimodular Rigidity
-/

private theorem vecDot_add_right {n : Nat} (α x y : Fin n → Int) :
    vecDot α (vecAdd x y) = vecDot α x + vecDot α y := by
  simp only [vecDot, vecAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; exact Int.mul_add _ _ _

private theorem vecDot_smul_right {n : Nat} (α : Fin n → Int) (c : Int) (x : Fin n → Int) :
    vecDot α (vecSmul c x) = c * vecDot α x := by
  simp only [vecDot, vecSmul]
  rw [← finSum_scale_left]
  apply finSum_congr; intro k
  rw [← Int.mul_assoc, Int.mul_comm (α k) c, Int.mul_assoc]

private theorem vecDot_stdBasis {n : Nat} (α : Fin n → Int) (a : Fin n) :
    vecDot α (stdBasis a) = α a := by
  simp only [vecDot, stdBasis]
  have h : finSum (fun k : Fin n => α k * if k = a then 1 else 0) =
      finSum (fun k : Fin n => if k = a then α k else 0) := by
    apply finSum_congr; intro k; split <;> simp
  rw [h, finSum_ite_eq a α]

private theorem affineBracket_add_left (α x1 x2 y : Fin 8 → Int) :
    affineBracket α (vecAdd x1 x2) y = vecAdd (affineBracket α x1 y) (affineBracket α x2 y) := by
  funext k
  simp only [affineBracket, vecSub, vecSmul, vecAdd, vecDot_add_right]
  rw [Int.add_mul, Int.mul_add]; omega

private theorem affineBracket_add_right (α x y1 y2 : Fin 8 → Int) :
    affineBracket α x (vecAdd y1 y2) = vecAdd (affineBracket α x y1) (affineBracket α x y2) := by
  funext k
  simp only [affineBracket, vecSub, vecSmul, vecAdd, vecDot_add_right]
  rw [Int.mul_add, Int.add_mul]; omega

private theorem affineBracket_smul_left (α : Fin 8 → Int) (c : Int) (x y : Fin 8 → Int) :
    affineBracket α (vecSmul c x) y = vecSmul c (affineBracket α x y) := by
  funext k
  simp only [affineBracket, vecSub, vecSmul, vecDot_smul_right, Int.mul_sub, Int.mul_assoc]
  have h : vecDot α y * (c * x k) = c * (vecDot α y * x k) := by
    rw [← Int.mul_assoc, Int.mul_comm (vecDot α y) c, Int.mul_assoc]
  rw [h]

private theorem affineBracket_smul_right (α : Fin 8 → Int) (c : Int) (x y : Fin 8 → Int) :
    affineBracket α x (vecSmul c y) = vecSmul c (affineBracket α x y) := by
  funext k
  simp only [affineBracket, vecSub, vecSmul, vecDot_smul_right, Int.mul_sub, Int.mul_assoc]
  have h : vecDot α x * (c * y k) = c * (vecDot α x * y k) := by
    rw [← Int.mul_assoc, Int.mul_comm (vecDot α x) c, Int.mul_assoc]
  rw [h]

private theorem affineBracket_nijenhuis_zero (α : Fin 8 → Int) (i : Fin 7) (x y : Fin 8 → Int) :
    vecNijenhuis (affineBracket α) (octL i) x y = vecZero := by
  have hsq := part2b_oct_alt_cl7.2.2.1 i
  simp only [vecNijenhuis, affineBracket, octL_sub, octL_smul, hsq]
  funext k
  simp only [vecSub, vecSmul, vecNeg, vecZero]
  have h1 : vecDot α y * -x k = -(vecDot α y * x k) := Int.mul_neg _ _
  have h2 : vecDot α x * -y k = -(vecDot α x * y k) := Int.mul_neg _ _
  rw [h1, h2]
  omega

private theorem affineBracket_jacobi (α x y z : Fin 8 → Int) :
    vecAdd (vecAdd (affineBracket α (affineBracket α x y) z)
      (affineBracket α (affineBracket α y z) x))
      (affineBracket α (affineBracket α z x) y) = vecZero := by
  have hdot : ∀ u v, vecDot α (affineBracket α u v) = 0 := by
    intro u v
    simp only [affineBracket]
    have hsub : vecSub (vecSmul (vecDot α u) v) (vecSmul (vecDot α v) u) =
        vecAdd (vecSmul (vecDot α u) v) (vecSmul (- vecDot α v) u) := by
      funext k; simp only [vecSub, vecAdd, vecSmul, Int.neg_mul]; omega
    rw [hsub, vecDot_add_right, vecDot_smul_right, vecDot_smul_right, Int.neg_mul,
      Int.mul_comm (vecDot α u) (vecDot α v)]
    omega
  have hred : ∀ u v w, affineBracket α (affineBracket α u v) w =
      vecNeg (vecSmul (vecDot α w) (affineBracket α u v)) := by
    intro u v w
    funext k
    change vecSub (vecSmul (vecDot α (affineBracket α u v)) w) (vecSmul (vecDot α w) (affineBracket α u v)) k =
      vecNeg (vecSmul (vecDot α w) (affineBracket α u v)) k
    rw [hdot u v]
    simp only [vecSub, vecSmul, vecNeg, Int.zero_mul, Int.zero_sub]
  rw [hred, hred, hred]
  funext k
  simp only [affineBracket, vecAdd, vecSub, vecSmul, vecNeg, vecZero]
  have h1 : vecDot α z * (vecDot α x * y k - vecDot α y * x k) =
      vecDot α z * (vecDot α x * y k) - vecDot α z * (vecDot α y * x k) := Int.mul_sub _ _ _
  have h2 : vecDot α x * (vecDot α y * z k - vecDot α z * y k) =
      vecDot α x * (vecDot α y * z k) - vecDot α x * (vecDot α z * y k) := Int.mul_sub _ _ _
  have h3 : vecDot α y * (vecDot α z * x k - vecDot α x * z k) =
      vecDot α y * (vecDot α z * x k) - vecDot α y * (vecDot α x * z k) := Int.mul_sub _ _ _
  have c1 : vecDot α z * (vecDot α x * y k) = vecDot α x * (vecDot α z * y k) := by
    rw [← Int.mul_assoc, Int.mul_comm (vecDot α z) (vecDot α x), Int.mul_assoc]
  have c2 : vecDot α z * (vecDot α y * x k) = vecDot α y * (vecDot α z * x k) := by
    rw [← Int.mul_assoc, Int.mul_comm (vecDot α z) (vecDot α y), Int.mul_assoc]
  have c3 : vecDot α x * (vecDot α y * z k) = vecDot α y * (vecDot α x * z k) := by
    rw [← Int.mul_assoc, Int.mul_comm (vecDot α x) (vecDot α y), Int.mul_assoc]
  rw [h1, h2, h3, c1, c2, c3]
  omega

private theorem skew_anticomm (B : SkewBilinear 8) (x y : Fin 8 → Int) :
    B.br y x = vecNeg (B.br x y) := by
  have h := B.self (vecAdd x y)
  rw [B.add_left, B.add_right, B.add_right, B.self, B.self] at h
  funext k
  have hk := congrFun h k
  simp only [vecAdd, vecZero, vecNeg] at hk ⊢
  omega

private theorem octL_stdBasis (i : Fin 7) (a : Fin 8) :
    let r := octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ a
    octL i (stdBasis a) = vecSmul r.1 (stdBasis r.2) := by
  funext k; revert i a k; decide

private theorem octL_apply_coord (i : Fin 7) (v : Fin 8 → Int) (c : Fin 8) :
    let r := octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c
    octL i v c = - r.1 * v r.2 := by
  have hlin : ∀ w : Fin 8 → Int, octL i w c = - (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).1 *
      w (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).2 := by
    intro w
    have heq := linear_eq_of_basis
      (fun u => fun (_ : Fin 1) => octL i u c)
      (fun u => fun (_ : Fin 1) => - (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).1 *
        u (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).2)
      (fun u1 u2 => by funext _; simp [octL_add, vecAdd])
      (fun s u => by funext _; simp [octL_smul, vecSmul])
      (fun u1 u2 => by funext _; simp only [vecAdd]; rw [Int.mul_add])
      (fun s u => by
        funext _; simp only [vecSmul]
        rw [← Int.mul_assoc, Int.mul_comm (- (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).1) s, Int.mul_assoc])
      (fun a => by funext _; revert i c a; decide) w
    exact congrFun heq 0
  exact hlin v

/-- Variable encoding for (a, b, c) with a, b, c : Fin 8 into (var_idx, sign).
    Returns (0, 0) when a = b. -/
private def varOf (a b c : Fin 8) : Nat × Int :=
  if a.1 = b.1 then (0, 0)
  else if a.1 < b.1 then (a.1 * 64 + b.1 * 8 + c.1, 1)
  else (b.1 * 64 + a.1 * 8 + c.1, -1)

/-- Evaluate a single (idx, coeff) term against B. -/
private def evalVar (B : SkewBilinear 8) (idx : Nat) : Int :=
  let a := idx / 64
  let rem := idx % 64
  let b := rem / 8
  let c := rem % 8
  if ha : a < 8 then
    if hb : b < 8 then
      if hc : c < 8 then B.br (stdBasis ⟨a, ha⟩) (stdBasis ⟨b, hb⟩) ⟨c, hc⟩
      else 0
    else 0
  else 0

private theorem evalVar_varOf (B : SkewBilinear 8) (a b c : Fin 8) :
    let vs := varOf a b c
    vs.2 * evalVar B vs.1 = B.br (stdBasis a) (stdBasis b) c := by
  simp only [varOf]
  by_cases hab : a.1 = b.1
  · have heq : a = b := Fin.ext hab
    subst heq
    simp [B.self, vecZero]
  · simp only [hab, ↓reduceIte]
    by_cases hlt : a.1 < b.1
    · simp only [hlt, ↓reduceIte, Int.one_mul, evalVar]
      have ha : (a.1 * 64 + b.1 * 8 + c.1) / 64 = a.1 := by have := a.2; have := b.2; have := c.2; omega
      have hb : ((a.1 * 64 + b.1 * 8 + c.1) % 64) / 8 = b.1 := by have := a.2; have := b.2; have := c.2; omega
      have hc : ((a.1 * 64 + b.1 * 8 + c.1) % 64) % 8 = c.1 := by have := a.2; have := b.2; have := c.2; omega
      simp [ha, hb, hc, a.2, b.2, c.2]
    · simp only [hlt, ↓reduceIte, evalVar]
      have ha : (b.1 * 64 + a.1 * 8 + c.1) / 64 = b.1 := by have := a.2; have := b.2; have := c.2; omega
      have hb : ((b.1 * 64 + a.1 * 8 + c.1) % 64) / 8 = a.1 := by have := a.2; have := b.2; have := c.2; omega
      have hc : ((b.1 * 64 + a.1 * 8 + c.1) % 64) % 8 = c.1 := by have := a.2; have := b.2; have := c.2; omega
      simp only [ha, hb, hc, a.2, b.2, c.2, ↓reduceDIte, Fin.eta]
      have hanti := congrFun (skew_anticomm B (stdBasis a) (stdBasis b)) c
      simp only [vecNeg] at hanti
      simp only [Int.neg_mul, Int.one_mul]
      omega

/-- Sparse 4-term Nijenhuis equation for (i, a, b, c). -/
private def nijTerms (i : Fin 7) (a b c : Fin 8) : List (Nat × Int) :=
  let ra := octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ a
  let rb := octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ b
  let rc := octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c
  let t1 := varOf ra.2 rb.2 c
  let t2 := varOf a b c
  let t3 := varOf ra.2 b rc.2
  let t4 := varOf a rb.2 rc.2
  [(t1.1, ra.1 * rb.1 * t1.2), (t2.1, -t2.2), (t3.1, ra.1 * rc.1 * t3.2), (t4.1, rb.1 * rc.1 * t4.2)]

private def evalTermList (B : SkewBilinear 8) : List (Nat × Int) → Int
  | [] => 0
  | (idx, coeff) :: rest => coeff * evalVar B idx + evalTermList B rest

private theorem evalTermList_append (B : SkewBilinear 8) (l1 l2 : List (Nat × Int)) :
    evalTermList B (l1 ++ l2) = evalTermList B l1 + evalTermList B l2 := by
  induction l1 with
  | nil => simp [evalTermList]
  | cons x xs ih =>
    simp only [List.cons_append, evalTermList, ih]; omega

private theorem evalTermList_scale (B : SkewBilinear 8) (s : Int) (l : List (Nat × Int)) :
    evalTermList B (l.map fun e => (e.1, s * e.2)) = s * evalTermList B l := by
  induction l with
  | nil => simp [evalTermList]
  | cons x xs ih =>
    simp only [List.map_cons, evalTermList, ih, Int.mul_add, Int.mul_assoc]

private theorem evalTermList_nijTerms (B : SkewBilinear 8)
    (hN : ∀ i : Fin 7, ∀ x y, vecNijenhuis B.br (octL i) x y = vecZero)
    (i : Fin 7) (a b c : Fin 8) :
    evalTermList B (nijTerms i a b c) = 0 := by
  have h0 := congrFun (hN i (stdBasis a) (stdBasis b)) c
  simp only [vecNijenhuis, vecSub, vecZero] at h0
  simp only [octL_stdBasis, B.smul_left, B.smul_right] at h0
  rw [octL_apply_coord i _ c, octL_apply_coord i _ c] at h0
  simp only [vecSmul] at h0
  simp only [nijTerms, evalTermList, Int.add_zero]
  simp only [Int.mul_assoc, Int.neg_mul, evalVar_varOf]
  have h1 : (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ a).1 *
      ((octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ b).1 *
        B.br (stdBasis (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ a).2)
          (stdBasis (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ b).2) c) =
      (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ a).1 *
      (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ b).1 *
        B.br (stdBasis (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ a).2)
          (stdBasis (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ b).2) c := (Int.mul_assoc _ _ _).symm
  have h3 : -((octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).1 *
      ((octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ a).1 *
        B.br (stdBasis (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ a).2) (stdBasis b)
          (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).2)) =
      -((octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ a).1 *
        (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).1 *
        B.br (stdBasis (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ a).2) (stdBasis b)
          (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).2) := by
    rw [← Int.mul_assoc, Int.mul_comm (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).1]
  have h4 : -((octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).1 *
      ((octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ b).1 *
        B.br (stdBasis a) (stdBasis (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ b).2)
          (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).2)) =
      -((octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ b).1 *
        (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).1 *
        B.br (stdBasis a) (stdBasis (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ b).2)
          (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).2) := by
    rw [← Int.mul_assoc, Int.mul_comm (octBasisMul ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ c).1]
  simp only [Int.neg_mul] at h0
  rw [h1, h3, h4] at h0
  simp only [Int.mul_assoc] at h0
  omega

/-- Insert (idx, coeff) into a sorted/keyed association list, canceling zero entries. -/
private def addTerm (idx : Nat) (coeff : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => if coeff = 0 then [] else [(idx, coeff)]
  | (k, v) :: rest =>
    if idx = k then
      let nv := v + coeff
      if nv = 0 then rest else (k, nv) :: rest
    else (k, v) :: addTerm idx coeff rest

private theorem evalTermList_addTerm (B : SkewBilinear 8) (idx : Nat) (coeff : Int)
    (acc : List (Nat × Int)) :
    evalTermList B (addTerm idx coeff acc) = coeff * evalVar B idx + evalTermList B acc := by
  induction acc with
  | nil =>
    simp only [addTerm]
    split
    · rename_i h0; simp [h0, evalTermList]
    · simp [evalTermList]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [addTerm]
    by_cases heq : idx = k
    · subst heq
      simp only [↓reduceIte]
      split
      · rename_i h0
        simp only [evalTermList]
        have hm : (v + coeff) * evalVar B idx = 0 := by rw [h0, Int.zero_mul]
        rw [Int.add_mul] at hm
        omega
      · simp only [evalTermList, Int.add_mul]; omega
    · simp only [heq, ↓reduceIte, evalTermList, ih]; omega

private def combineTerms (acc : List (Nat × Int)) : List (Nat × Int) → List (Nat × Int)
  | [] => acc
  | (idx, coeff) :: rest => combineTerms (addTerm idx coeff acc) rest

private theorem evalTermList_combineTerms (B : SkewBilinear 8)
    (acc l : List (Nat × Int)) :
    evalTermList B (combineTerms acc l) = evalTermList B l + evalTermList B acc := by
  induction l generalizing acc with
  | nil => simp [combineTerms, evalTermList]
  | cons kv rest ih =>
    rcases kv with ⟨idx, coeff⟩
    simp only [combineTerms, evalTermList]
    rw [ih, evalTermList_addTerm]
    omega

private def certExpand : List (Int × Nat × Nat × Nat × Nat) → List (Nat × Int)
  | [] => []
  | (c, i, a, b, k) :: rest =>
    (if hi : i < 7 then
      if ha : a < 8 then
        if hb : b < 8 then
          if hk : k < 8 then
            (nijTerms ⟨i, hi⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨k, hk⟩).map (fun e => (e.1, c * e.2))
          else []
        else []
      else []
    else []) ++ certExpand rest

private theorem evalTermList_certExpand (B : SkewBilinear 8)
    (hN : ∀ i : Fin 7, ∀ x y, vecNijenhuis B.br (octL i) x y = vecZero)
    (cert : List (Int × Nat × Nat × Nat × Nat)) :
    evalTermList B (certExpand cert) = 0 := by
  induction cert with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨c, i, a, b, k⟩
    simp only [certExpand]
    rw [evalTermList_append, ih, Int.add_zero]
    split
    · split
      · split
        · split
          · rw [evalTermList_scale, evalTermList_nijTerms B hN]; simp
          · rfl
        · rfl
      · rfl
    · rfl

private def checkCert (target : List (Nat × Int))
    (cert : List (Int × Nat × Nat × Nat × Nat)) : Bool :=
  let negTarget := target.map fun e => (e.1, -e.2)
  (combineTerms [] (certExpand cert ++ negTarget)).isEmpty

private theorem checkCert_sound (B : SkewBilinear 8)
    (hN : ∀ i : Fin 7, ∀ x y, vecNijenhuis B.br (octL i) x y = vecZero)
    (target : List (Nat × Int))
    (cert : List (Int × Nat × Nat × Nat × Nat))
    (hcheck : checkCert target cert = true) :
    evalTermList B target = 0 := by
  simp only [checkCert] at hcheck
  have h0 : evalTermList B (combineTerms [] (certExpand cert ++ target.map fun e => (e.1, -e.2))) = 0 := by
    cases hcomb : combineTerms [] (certExpand cert ++ target.map fun e => (e.1, -e.2)) with
    | nil => rfl
    | cons _ _ => rw [hcomb] at hcheck; simp at hcheck
  rw [evalTermList_combineTerms, evalTermList_append, evalTermList_certExpand B hN cert] at h0
  have hneg : evalTermList B (target.map fun e => (e.1, -e.2)) = - evalTermList B target := by
    have h1 : (target.map fun e => (e.1, -e.2)) = (target.map fun e => (e.1, (-1 : Int) * e.2)) := by
      apply List.map_congr_left; intro e _; simp
    rw [h1, evalTermList_scale]
    omega
  rw [hneg] at h0
  simp only [evalTermList, Int.zero_add, Int.add_zero] at h0
  omega

private def offCerts_0 : List ((Nat × Nat × Nat) × Int × List (Int × Nat × Nat × Nat × Nat)) := [
  ((0, 1, 2), 4, [(1, 0, 0, 4, 7), (1, 0, 0, 6, 5), (1, 0, 4, 6, 1), (1, 1, 4, 5, 2), (1, 2, 4, 5, 2), (-1, 3, 0, 1, 2), (-1, 4, 0, 1, 2), (-1, 5, 0, 1, 2), (-1, 6, 0, 1, 2)]),
  ((0, 1, 3), 4, [(-1, 0, 0, 4, 6), (1, 0, 0, 6, 4), (1, 0, 4, 6, 0), (1, 1, 4, 5, 3), (1, 2, 4, 5, 3), (-1, 3, 0, 1, 3), (-1, 4, 0, 1, 3), (-1, 5, 0, 1, 3), (-1, 6, 0, 1, 3)]),
  ((0, 1, 4), 4, [(1, 0, 0, 2, 7), (-1, 0, 0, 4, 1), (-1, 0, 0, 6, 3), (1, 0, 2, 6, 1), (-1, 1, 0, 1, 4), (2, 1, 4, 5, 4), (1, 2, 0, 1, 4), (1, 2, 0, 4, 1), (-1, 2, 0, 5, 0), (-1, 2, 1, 4, 0), (-1, 2, 1, 5, 1), (-2, 3, 0, 1, 4), (1, 3, 0, 3, 6), (1, 3, 1, 2, 6), (1, 4, 0, 3, 6), (1, 4, 1, 2, 6), (-1, 5, 0, 1, 4), (-1, 6, 0, 1, 4)]),
  ((0, 1, 5), 4, [(-1, 0, 0, 2, 6), (-1, 0, 0, 4, 0), (-1, 0, 0, 6, 2), (1, 0, 2, 6, 0), (-1, 1, 0, 1, 5), (2, 1, 4, 5, 5), (1, 2, 0, 1, 5), (1, 2, 0, 4, 0), (1, 2, 0, 5, 1), (1, 2, 1, 4, 1), (-1, 2, 1, 5, 0), (-2, 3, 0, 1, 5), (1, 3, 0, 3, 7), (1, 3, 1, 2, 7), (1, 4, 0, 3, 7), (1, 4, 1, 2, 7), (-1, 5, 0, 1, 5), (-1, 6, 0, 1, 5)]),
  ((0, 1, 6), 4, [(1, 0, 0, 2, 5), (1, 0, 0, 4, 3), (-1, 0, 0, 6, 1), (-1, 0, 2, 4, 1), (-1, 1, 0, 1, 6), (-1, 1, 1, 5, 3), (2, 1, 4, 5, 6), (1, 2, 0, 1, 6), (-1, 2, 0, 4, 3), (2, 2, 1, 5, 3), (-1, 3, 0, 1, 6), (1, 3, 0, 2, 5), (-2, 3, 0, 3, 4), (-1, 3, 1, 2, 4), (-1, 4, 0, 1, 6), (-2, 5, 0, 1, 6), (-1, 5, 0, 2, 5), (-1, 6, 1, 2, 4)]),
  ((0, 1, 7), 4, [(-1, 0, 0, 2, 4), (-1, 0, 0, 4, 2), (1, 0, 0, 6, 0), (1, 0, 2, 4, 0), (1, 0, 2, 6, 2), (-1, 1, 0, 1, 7), (1, 1, 1, 4, 3), (2, 1, 4, 5, 7), (1, 2, 0, 1, 7), (1, 2, 0, 4, 2), (-1, 2, 1, 4, 3), (-1, 2, 1, 5, 2), (-2, 3, 0, 1, 7), (-1, 3, 0, 3, 5), (-1, 3, 1, 2, 5), (-1, 4, 0, 2, 4), (-1, 4, 0, 3, 5), (-2, 5, 0, 1, 7), (-1, 5, 1, 2, 5), (1, 6, 0, 2, 4)]),
  ((0, 2, 1), 4, [(1, 0, 2, 4, 5), (1, 0, 2, 6, 7), (1, 0, 4, 6, 1), (-1, 1, 0, 4, 7), (1, 1, 0, 5, 6), (1, 1, 1, 4, 6), (-1, 1, 1, 5, 7), (1, 1, 4, 5, 2), (-1, 2, 4, 5, 2), (1, 3, 0, 1, 2), (-1, 4, 0, 1, 2), (-2, 4, 0, 2, 1), (-1, 5, 0, 1, 2), (-2, 5, 0, 2, 1), (1, 6, 0, 1, 2)]),
  ((0, 2, 3), 4, [(1, 0, 4, 6, 3), (1, 1, 0, 4, 5), (-1, 1, 0, 5, 4), (-1, 1, 4, 5, 0), (1, 2, 4, 5, 0), (-1, 3, 0, 2, 3), (-1, 4, 0, 2, 3), (-1, 5, 0, 2, 3), (-1, 6, 0, 2, 3)]),
  ((0, 2, 4), 4, [(-1, 0, 0, 2, 4), (2, 0, 4, 6, 4), (-1, 1, 0, 1, 7), (-1, 1, 0, 4, 2), (1, 1, 0, 5, 3), (1, 1, 1, 5, 2), (1, 2, 0, 1, 7), (1, 2, 0, 4, 2), (-1, 2, 1, 4, 3), (-1, 2, 1, 5, 2), (-2, 3, 0, 2, 4), (-1, 3, 0, 3, 5), (-1, 3, 1, 2, 5), (-1, 4, 0, 2, 4), (-1, 4, 0, 3, 5), (-1, 5, 1, 2, 5), (-1, 6, 0, 2, 4)]),
  ((0, 2, 5), 4, [(-1, 0, 0, 2, 5), (1, 0, 2, 6, 3), (2, 0, 4, 6, 5), (1, 1, 0, 1, 6), (-1, 1, 0, 4, 3), (-1, 1, 0, 5, 2), (-1, 1, 1, 4, 2), (-1, 2, 0, 1, 6), (1, 2, 0, 4, 3), (-2, 2, 1, 5, 3), (1, 3, 0, 1, 6), (-1, 3, 0, 2, 5), (2, 3, 0, 3, 4), (1, 3, 1, 2, 4), (-1, 4, 0, 1, 6), (-2, 4, 0, 2, 5), (-1, 5, 0, 2, 5), (1, 6, 1, 2, 4)]),
  ((0, 2, 6), 4, [(-1, 0, 0, 2, 6), (1, 0, 2, 4, 2), (2, 0, 4, 6, 6), (-1, 1, 0, 1, 5), (-1, 1, 0, 4, 0), (-1, 1, 0, 5, 1), (-1, 1, 1, 4, 1), (1, 1, 1, 5, 0), (1, 2, 0, 1, 5), (1, 2, 0, 4, 0), (1, 2, 0, 5, 1), (1, 2, 1, 4, 1), (-1, 2, 1, 5, 0), (-2, 3, 0, 2, 6), (1, 3, 0, 3, 7), (1, 3, 1, 2, 7), (-2, 4, 0, 2, 6), (1, 4, 0, 3, 7), (1, 4, 1, 2, 7), (1, 5, 0, 1, 5), (-1, 6, 0, 1, 5)]),
  ((0, 2, 7), 4, [(-1, 0, 0, 2, 7), (1, 0, 2, 4, 3), (2, 0, 4, 6, 7), (1, 1, 0, 1, 4), (1, 1, 0, 4, 1), (-1, 1, 0, 5, 0), (-1, 1, 1, 4, 0), (-1, 1, 1, 5, 1), (-1, 2, 0, 1, 4), (-1, 2, 0, 4, 1), (1, 2, 0, 5, 0), (1, 2, 1, 4, 0), (1, 2, 1, 5, 1), (-2, 3, 0, 2, 7), (-1, 3, 0, 3, 6), (-1, 3, 1, 2, 6), (-2, 4, 0, 2, 7), (-1, 4, 0, 3, 6), (-1, 4, 1, 2, 6), (1, 5, 0, 1, 4), (-1, 6, 0, 1, 4)]),
  ((0, 3, 1), 4, [(1, 0, 2, 4, 4), (1, 0, 2, 6, 6), (1, 0, 4, 6, 0), (-1, 1, 4, 5, 3), (1, 2, 0, 4, 6), (1, 2, 0, 5, 7), (-1, 2, 1, 4, 7), (-1, 2, 1, 5, 6), (1, 2, 4, 5, 3), (-1, 3, 0, 1, 3), (-2, 3, 0, 3, 1), (1, 4, 0, 1, 3), (-1, 5, 0, 1, 3), (-2, 5, 0, 3, 1), (1, 6, 0, 1, 3)]),
  ((0, 3, 2), 4, [(-1, 0, 4, 6, 3), (-1, 1, 1, 4, 4), (-1, 1, 1, 5, 5), (-1, 1, 4, 5, 0), (-1, 2, 0, 4, 5), (1, 2, 0, 5, 4), (1, 2, 1, 4, 4), (1, 2, 1, 5, 5), (1, 2, 4, 5, 0), (-1, 3, 0, 2, 3), (-2, 3, 0, 3, 2), (-1, 4, 0, 2, 3), (-2, 4, 0, 3, 2), (1, 5, 0, 2, 3), (1, 6, 0, 2, 3)]),
  ((0, 3, 4), 4, [(-1, 0, 0, 2, 5), (1, 0, 2, 6, 3), (1, 1, 0, 1, 6), (-1, 1, 1, 5, 3), (-1, 2, 0, 1, 6), (-1, 2, 0, 5, 2), (-1, 2, 1, 4, 2), (-1, 2, 1, 5, 3), (1, 3, 0, 1, 6), (1, 3, 0, 2, 5), (1, 3, 1, 2, 4), (-1, 4, 0, 1, 6), (-2, 4, 0, 3, 4), (-1, 5, 0, 2, 5), (1, 6, 1, 2, 4)]),
  ((0, 3, 5), 4, [(1, 0, 0, 2, 4), (1, 1, 0, 1, 7), (1, 1, 1, 4, 3), (-1, 2, 0, 1, 7), (-1, 2, 0, 5, 3), (-1, 3, 0, 3, 5), (1, 3, 1, 2, 5), (-1, 4, 0, 2, 4), (-1, 4, 0, 3, 5), (1, 5, 1, 2, 5), (1, 6, 0, 2, 4)]),
  ((0, 3, 6), 4, [(1, 0, 0, 2, 7), (1, 0, 2, 4, 3), (-1, 1, 0, 1, 4), (1, 2, 0, 1, 4), (-1, 3, 0, 3, 6), (1, 3, 1, 2, 6), (-1, 4, 0, 3, 6), (1, 4, 1, 2, 6), (1, 5, 0, 1, 4), (-1, 6, 0, 1, 4)]),
  ((0, 3, 7), 4, [(-1, 0, 0, 2, 6), (-1, 0, 2, 4, 2), (-1, 1, 0, 1, 5), (1, 2, 0, 1, 5), (-1, 3, 0, 3, 7), (1, 3, 1, 2, 7), (-1, 4, 0, 3, 7), (1, 4, 1, 2, 7), (-1, 5, 0, 1, 5), (1, 6, 0, 1, 5)]),
  ((0, 4, 1), 4, [(-1, 0, 0, 4, 1), (-1, 0, 2, 4, 3), (-1, 0, 2, 6, 1), (-1, 1, 0, 4, 1), (1, 1, 1, 5, 1), (1, 2, 0, 5, 0), (1, 2, 1, 4, 0), (-2, 2, 1, 5, 1), (2, 3, 0, 2, 7), (1, 3, 0, 3, 6), (1, 3, 1, 2, 6), (-1, 4, 0, 3, 6), (-1, 4, 1, 2, 6), (-1, 5, 0, 1, 4), (-2, 5, 0, 2, 7), (1, 6, 0, 1, 4)]),
  ((0, 4, 2), 4, [(-1, 0, 0, 4, 2), (1, 0, 2, 6, 2), (-1, 1, 0, 4, 2), (1, 1, 1, 4, 3), (-1, 1, 1, 5, 2), (1, 2, 1, 4, 3), (-2, 2, 1, 5, 2), (-2, 3, 0, 1, 7), (-1, 3, 0, 3, 5), (-1, 3, 1, 2, 5), (2, 4, 0, 1, 7), (-1, 4, 0, 2, 4), (1, 4, 0, 3, 5), (1, 5, 1, 2, 5), (1, 6, 0, 2, 4)]),
  ((0, 4, 3), 4, [(-1, 0, 0, 4, 3), (-1, 1, 0, 4, 3), (-1, 2, 1, 5, 3), (1, 3, 0, 1, 6), (-1, 3, 0, 2, 5), (1, 3, 1, 2, 4), (-1, 4, 0, 1, 6), (1, 5, 0, 2, 5), (-1, 6, 1, 2, 4)]),
  ((0, 4, 5), 4, [(-1, 0, 0, 4, 5), (-1, 0, 2, 6, 5), (-1, 1, 0, 4, 5), (1, 1, 1, 4, 4), (-1, 2, 0, 4, 5), (-1, 2, 1, 5, 5), (1, 3, 0, 2, 3), (1, 4, 0, 2, 3), (-1, 5, 0, 2, 3), (-1, 6, 0, 2, 3)]),
  ((0, 4, 6), 4, [(-1, 0, 0, 4, 6), (1, 0, 2, 4, 4), (-1, 1, 0, 4, 6), (-1, 1, 1, 5, 6), (-1, 2, 0, 4, 6), (-1, 2, 1, 5, 6), (-1, 3, 0, 1, 3), (1, 4, 0, 1, 3), (-1, 5, 0, 1, 3), (1, 6, 0, 1, 3)]),
  ((0, 4, 7), 4, [(-1, 0, 0, 4, 7), (1, 0, 2, 4, 5), (-1, 1, 0, 4, 7), (-1, 1, 1, 5, 7), (-1, 2, 0, 4, 7), (-1, 2, 1, 5, 7), (1, 3, 0, 1, 2), (-1, 4, 0, 1, 2), (-1, 5, 0, 1, 2), (1, 6, 0, 1, 2)])
]

private def offCerts_1 : List ((Nat × Nat × Nat) × Int × List (Int × Nat × Nat × Nat × Nat)) := [
  ((0, 5, 1), 4, [(1, 0, 0, 4, 0), (-1, 0, 2, 4, 2), (-1, 0, 2, 6, 0), (-1, 1, 0, 5, 1), (1, 1, 1, 4, 1), (-1, 2, 0, 4, 0), (1, 2, 1, 5, 0), (-1, 3, 0, 3, 7), (-1, 3, 1, 2, 7), (-1, 4, 0, 3, 7), (1, 4, 1, 2, 7), (-1, 5, 0, 1, 5), (2, 5, 0, 3, 7), (1, 6, 0, 1, 5)]),
  ((0, 5, 2), 4, [(-1, 0, 0, 4, 3), (-1, 1, 0, 5, 2), (1, 1, 1, 4, 2), (1, 1, 1, 5, 3), (1, 2, 0, 4, 3), (-1, 2, 0, 5, 2), (1, 2, 1, 4, 2), (-1, 3, 0, 1, 6), (-1, 3, 0, 2, 5), (1, 3, 1, 2, 4), (1, 4, 0, 1, 6), (1, 5, 0, 2, 5), (-1, 6, 1, 2, 4)]),
  ((0, 5, 3), 4, [(1, 0, 0, 4, 2), (-1, 0, 2, 6, 2), (-1, 1, 0, 5, 3), (-1, 2, 0, 4, 2), (-1, 2, 0, 5, 3), (1, 2, 1, 5, 2), (1, 3, 0, 3, 5), (1, 3, 1, 2, 5), (1, 4, 0, 2, 4), (-1, 4, 0, 3, 5), (-1, 5, 1, 2, 5), (-1, 6, 0, 2, 4)]),
  ((0, 5, 4), 4, [(-1, 0, 0, 4, 5), (1, 0, 2, 6, 5), (-1, 1, 0, 5, 4), (-1, 1, 1, 5, 5), (-1, 2, 0, 5, 4), (1, 2, 1, 4, 4), (-1, 3, 0, 2, 3), (-1, 4, 0, 2, 3), (1, 5, 0, 2, 3), (1, 6, 0, 2, 3)]),
  ((0, 5, 6), 4, [(1, 0, 0, 4, 7), (1, 0, 2, 4, 5), (-1, 1, 0, 5, 6), (1, 1, 1, 4, 6), (-1, 2, 0, 5, 6), (1, 2, 1, 4, 6), (1, 3, 0, 1, 2), (-1, 4, 0, 1, 2), (-1, 5, 0, 1, 2), (1, 6, 0, 1, 2)]),
  ((0, 5, 7), 4, [(-1, 0, 0, 4, 6), (-1, 0, 2, 4, 4), (-1, 1, 0, 5, 7), (1, 1, 1, 4, 7), (-1, 2, 0, 5, 7), (1, 2, 1, 4, 7), (1, 3, 0, 1, 3), (-1, 4, 0, 1, 3), (1, 5, 0, 1, 3), (-1, 6, 0, 1, 3)]),
  ((0, 6, 1), 4, [(-1, 0, 0, 6, 1), (1, 0, 2, 4, 1), (-1, 0, 2, 6, 3), (1, 1, 0, 4, 3), (-1, 2, 0, 4, 3), (1, 2, 0, 5, 2), (1, 2, 1, 4, 2), (-1, 3, 0, 1, 6), (-1, 3, 0, 2, 5), (-1, 3, 1, 2, 4), (1, 4, 0, 1, 6), (1, 5, 0, 2, 5), (1, 6, 1, 2, 4)]),
  ((0, 6, 2), 4, [(-1, 0, 0, 6, 2), (1, 1, 0, 4, 0), (-1, 1, 1, 5, 0), (-1, 2, 0, 4, 0), (1, 2, 1, 5, 0), (-1, 3, 0, 3, 7), (-1, 3, 1, 2, 7), (1, 4, 0, 3, 7), (1, 4, 1, 2, 7), (-1, 5, 0, 1, 5), (1, 6, 0, 1, 5)]),
  ((0, 6, 3), 4, [(-1, 0, 0, 6, 3), (-1, 1, 0, 4, 1), (1, 1, 1, 5, 1), (1, 2, 0, 4, 1), (-1, 2, 1, 5, 1), (1, 3, 0, 3, 6), (1, 3, 1, 2, 6), (-1, 4, 0, 3, 6), (-1, 4, 1, 2, 6), (-1, 5, 0, 1, 4), (1, 6, 0, 1, 4)]),
  ((0, 6, 4), 4, [(-1, 0, 0, 6, 4), (-1, 0, 2, 6, 6), (-1, 1, 0, 4, 6), (1, 1, 1, 5, 6), (1, 2, 0, 5, 7), (1, 2, 1, 4, 7), (1, 3, 0, 1, 3), (-1, 4, 0, 1, 3), (1, 5, 0, 1, 3), (-1, 6, 0, 1, 3)]),
  ((0, 6, 5), 4, [(-1, 0, 0, 6, 5), (-1, 0, 2, 6, 7), (-1, 1, 0, 4, 7), (1, 1, 1, 5, 7), (-1, 2, 0, 5, 6), (-1, 2, 1, 4, 6), (-1, 3, 0, 1, 2), (1, 4, 0, 1, 2), (1, 5, 0, 1, 2), (-1, 6, 0, 1, 2)]),
  ((0, 6, 7), 4, [(-1, 0, 0, 6, 7), (1, 0, 2, 4, 7), (1, 1, 0, 4, 5), (1, 1, 1, 4, 4), (-1, 2, 0, 5, 4), (-1, 2, 1, 4, 4), (1, 3, 0, 2, 3), (1, 4, 0, 2, 3), (-1, 5, 0, 2, 3), (-1, 6, 0, 2, 3)]),
  ((0, 7, 1), 4, [(-1, 0, 0, 6, 0), (-1, 0, 2, 4, 0), (1, 1, 0, 5, 3), (1, 2, 1, 4, 3), (-1, 3, 0, 3, 5), (-1, 3, 1, 2, 5), (1, 4, 0, 2, 4), (1, 4, 0, 3, 5), (1, 5, 1, 2, 5), (-1, 6, 0, 2, 4)]),
  ((0, 7, 2), 4, [(1, 0, 0, 6, 3), (1, 1, 0, 5, 0), (1, 1, 1, 4, 0), (-1, 2, 0, 5, 0), (-1, 2, 1, 4, 0), (-1, 3, 0, 3, 6), (-1, 3, 1, 2, 6), (1, 4, 0, 3, 6), (1, 4, 1, 2, 6), (-1, 5, 0, 1, 4), (1, 6, 0, 1, 4)]),
  ((0, 7, 3), 4, [(-1, 0, 0, 6, 2), (-1, 1, 0, 5, 1), (-1, 1, 1, 4, 1), (1, 2, 0, 5, 1), (1, 2, 1, 4, 1), (-1, 3, 0, 3, 7), (-1, 3, 1, 2, 7), (1, 4, 0, 3, 7), (1, 4, 1, 2, 7), (1, 5, 0, 1, 5), (-1, 6, 0, 1, 5)]),
  ((0, 7, 4), 4, [(1, 0, 0, 6, 5), (-1, 0, 2, 6, 7), (-1, 1, 0, 5, 6), (-1, 1, 1, 4, 6), (-1, 2, 0, 4, 7), (1, 2, 1, 5, 7), (-1, 3, 0, 1, 2), (1, 4, 0, 1, 2), (1, 5, 0, 1, 2), (-1, 6, 0, 1, 2)]),
  ((0, 7, 5), 4, [(-1, 0, 0, 6, 4), (1, 0, 2, 6, 6), (-1, 1, 0, 5, 7), (-1, 1, 1, 4, 7), (1, 2, 0, 4, 6), (-1, 2, 1, 5, 6), (-1, 3, 0, 1, 3), (1, 4, 0, 1, 3), (-1, 5, 0, 1, 3), (1, 6, 0, 1, 3)]),
  ((0, 7, 6), 4, [(-1, 0, 0, 6, 7), (-1, 0, 2, 4, 7), (1, 1, 0, 5, 4), (-1, 1, 1, 5, 5), (-1, 2, 0, 4, 5), (1, 2, 1, 5, 5), (-1, 3, 0, 2, 3), (-1, 4, 0, 2, 3), (1, 5, 0, 2, 3), (1, 6, 0, 2, 3)]),
  ((1, 2, 0), 4, [(-1, 0, 2, 4, 5), (1, 0, 2, 6, 7), (-1, 0, 4, 6, 1), (2, 1, 1, 5, 7), (1, 1, 4, 5, 2), (3, 2, 0, 4, 7), (1, 2, 0, 5, 6), (1, 2, 1, 4, 6), (-3, 2, 1, 5, 7), (-1, 2, 4, 5, 2), (1, 3, 0, 1, 2), (-2, 3, 0, 2, 1), (-2, 3, 0, 3, 0), (-4, 3, 1, 2, 0), (-1, 4, 0, 1, 2), (2, 4, 0, 3, 0), (1, 5, 0, 1, 2), (2, 5, 0, 2, 1), (-1, 6, 0, 1, 2)]),
  ((1, 2, 3), 4, [(1, 0, 4, 6, 2), (1, 1, 4, 5, 1), (1, 2, 1, 4, 5), (-1, 2, 1, 5, 4), (-1, 2, 4, 5, 1), (-1, 3, 1, 2, 3), (-1, 4, 1, 2, 3), (-1, 5, 1, 2, 3), (-1, 6, 1, 2, 3)]),
  ((1, 2, 4), 4, [(-1, 0, 0, 2, 5), (-1, 0, 2, 6, 3), (1, 1, 0, 1, 6), (1, 1, 1, 5, 3), (-1, 2, 0, 1, 6), (1, 2, 0, 5, 2), (1, 2, 1, 4, 2), (1, 2, 1, 5, 3), (-1, 3, 0, 1, 6), (-1, 3, 0, 2, 5), (-1, 3, 1, 2, 4), (1, 4, 0, 1, 6), (2, 4, 0, 3, 4), (1, 5, 0, 2, 5), (-1, 6, 1, 2, 4)]),
  ((1, 2, 5), 4, [(1, 0, 0, 2, 4), (1, 1, 0, 1, 7), (-1, 1, 1, 4, 3), (-1, 2, 0, 1, 7), (1, 2, 0, 5, 3), (1, 3, 0, 3, 5), (-1, 3, 1, 2, 5), (1, 4, 0, 2, 4), (1, 4, 0, 3, 5), (-1, 5, 1, 2, 5), (-1, 6, 0, 2, 4)]),
  ((1, 2, 6), 4, [(1, 0, 0, 2, 7), (-1, 0, 2, 4, 3), (-1, 1, 0, 1, 4), (1, 2, 0, 1, 4), (1, 3, 0, 3, 6), (-1, 3, 1, 2, 6), (1, 4, 0, 3, 6), (-1, 4, 1, 2, 6), (-1, 5, 0, 1, 4), (1, 6, 0, 1, 4)]),
  ((1, 2, 7), 4, [(-1, 0, 0, 2, 6), (1, 0, 2, 4, 2), (-1, 1, 0, 1, 5), (1, 2, 0, 1, 5), (1, 3, 0, 3, 7), (-1, 3, 1, 2, 7), (1, 4, 0, 3, 7), (-1, 4, 1, 2, 7), (1, 5, 0, 1, 5), (-1, 6, 0, 1, 5)])
]

private def offCerts_2 : List ((Nat × Nat × Nat) × Int × List (Int × Nat × Nat × Nat × Nat)) := [
  ((1, 3, 0), 4, [(4, 0, 0, 2, 0), (-1, 0, 2, 4, 4), (-3, 0, 2, 6, 6), (-1, 0, 4, 6, 0), (1, 1, 0, 4, 6), (1, 1, 0, 5, 7), (1, 1, 1, 4, 7), (-1, 1, 1, 5, 6), (3, 1, 4, 5, 3), (-4, 2, 0, 4, 6), (2, 2, 1, 4, 7), (4, 2, 1, 5, 6), (-3, 2, 4, 5, 3), (3, 3, 0, 1, 3), (-2, 3, 0, 2, 0), (4, 3, 0, 3, 1), (4, 3, 1, 2, 1), (-3, 4, 0, 1, 3), (-2, 4, 0, 2, 0), (-2, 4, 0, 3, 1), (1, 5, 0, 1, 3), (2, 5, 0, 3, 1), (-1, 6, 0, 1, 3)]),
  ((1, 3, 2), 4, [(4, 0, 0, 2, 2), (-1, 0, 4, 6, 2), (1, 1, 0, 4, 4), (1, 1, 0, 5, 5), (1, 1, 1, 4, 5), (-1, 1, 1, 5, 4), (-3, 1, 4, 5, 1), (-1, 2, 0, 4, 4), (-1, 2, 0, 5, 5), (-2, 2, 1, 4, 5), (2, 2, 1, 5, 4), (3, 2, 4, 5, 1), (-2, 3, 0, 2, 2), (2, 3, 0, 3, 3), (1, 3, 1, 2, 3), (-2, 4, 0, 2, 2), (2, 4, 0, 3, 3), (1, 4, 1, 2, 3), (1, 5, 1, 2, 3), (1, 6, 1, 2, 3)]),
  ((1, 3, 4), 4, [(1, 0, 0, 2, 4), (2, 0, 4, 6, 4), (-3, 1, 0, 1, 7), (-1, 1, 0, 4, 2), (1, 1, 0, 5, 3), (1, 1, 1, 5, 2), (3, 2, 0, 1, 7), (1, 2, 0, 4, 2), (-1, 2, 1, 4, 3), (-1, 2, 1, 5, 2), (-2, 3, 0, 2, 4), (-1, 3, 0, 3, 5), (-1, 3, 1, 2, 5), (-1, 4, 0, 2, 4), (-1, 4, 0, 3, 5), (-1, 5, 1, 2, 5), (-1, 6, 0, 2, 4)]),
  ((1, 3, 5), 4, [(1, 0, 0, 2, 5), (1, 0, 2, 6, 3), (2, 0, 4, 6, 5), (3, 1, 0, 1, 6), (-1, 1, 0, 4, 3), (-1, 1, 0, 5, 2), (-1, 1, 1, 4, 2), (-3, 2, 0, 1, 6), (1, 2, 0, 4, 3), (-2, 2, 1, 5, 3), (1, 3, 0, 1, 6), (-1, 3, 0, 2, 5), (2, 3, 0, 3, 4), (1, 3, 1, 2, 4), (-1, 4, 0, 1, 6), (-2, 4, 0, 2, 5), (-1, 5, 0, 2, 5), (1, 6, 1, 2, 4)]),
  ((1, 3, 6), 4, [(1, 0, 0, 2, 6), (1, 0, 2, 4, 2), (2, 0, 4, 6, 6), (-3, 1, 0, 1, 5), (-1, 1, 0, 4, 0), (-1, 1, 0, 5, 1), (-1, 1, 1, 4, 1), (1, 1, 1, 5, 0), (3, 2, 0, 1, 5), (1, 2, 0, 4, 0), (1, 2, 0, 5, 1), (1, 2, 1, 4, 1), (-1, 2, 1, 5, 0), (-2, 3, 0, 2, 6), (1, 3, 0, 3, 7), (1, 3, 1, 2, 7), (-2, 4, 0, 2, 6), (1, 4, 0, 3, 7), (1, 4, 1, 2, 7), (1, 5, 0, 1, 5), (-1, 6, 0, 1, 5)]),
  ((1, 3, 7), 4, [(1, 0, 0, 2, 7), (1, 0, 2, 4, 3), (2, 0, 4, 6, 7), (3, 1, 0, 1, 4), (1, 1, 0, 4, 1), (-1, 1, 0, 5, 0), (-1, 1, 1, 4, 0), (-1, 1, 1, 5, 1), (-3, 2, 0, 1, 4), (-1, 2, 0, 4, 1), (1, 2, 0, 5, 0), (1, 2, 1, 4, 0), (1, 2, 1, 5, 1), (-2, 3, 0, 2, 7), (-1, 3, 0, 3, 6), (-1, 3, 1, 2, 6), (-2, 4, 0, 2, 7), (-1, 4, 0, 3, 6), (-1, 4, 1, 2, 6), (1, 5, 0, 1, 4), (-1, 6, 0, 1, 4)]),
  ((1, 4, 0), 4, [(-1, 0, 0, 4, 1), (1, 0, 2, 4, 3), (1, 0, 2, 6, 1), (1, 1, 0, 5, 0), (-1, 1, 1, 4, 0), (-2, 1, 1, 5, 1), (-1, 2, 0, 4, 1), (-2, 2, 1, 4, 0), (1, 2, 1, 5, 1), (-2, 3, 0, 2, 7), (-1, 3, 0, 3, 6), (-1, 3, 1, 2, 6), (1, 4, 0, 3, 6), (1, 4, 1, 2, 6), (1, 5, 0, 1, 4), (2, 5, 0, 2, 7), (-1, 6, 0, 1, 4)]),
  ((1, 4, 2), 4, [(-1, 0, 0, 4, 3), (1, 1, 0, 5, 2), (-1, 1, 1, 4, 2), (-1, 1, 1, 5, 3), (-1, 2, 0, 4, 3), (1, 2, 0, 5, 2), (-1, 2, 1, 4, 2), (-1, 3, 0, 1, 6), (1, 3, 0, 2, 5), (-1, 3, 1, 2, 4), (1, 4, 0, 1, 6), (-1, 5, 0, 2, 5), (1, 6, 1, 2, 4)]),
  ((1, 4, 3), 4, [(1, 0, 0, 4, 2), (1, 0, 2, 6, 2), (1, 1, 0, 5, 3), (1, 2, 0, 4, 2), (1, 2, 0, 5, 3), (-1, 2, 1, 5, 2), (-2, 3, 0, 1, 7), (-1, 3, 0, 3, 5), (-1, 3, 1, 2, 5), (2, 4, 0, 1, 7), (-1, 4, 0, 2, 4), (1, 4, 0, 3, 5), (1, 5, 1, 2, 5), (1, 6, 0, 2, 4)]),
  ((1, 4, 5), 4, [(1, 0, 0, 4, 4), (-1, 0, 2, 6, 4), (1, 1, 0, 5, 5), (-1, 1, 1, 4, 5), (-1, 2, 0, 4, 4), (-1, 2, 1, 4, 5), (1, 3, 1, 2, 3), (1, 4, 1, 2, 3), (-1, 5, 1, 2, 3), (-1, 6, 1, 2, 3)]),
  ((1, 4, 6), 4, [(1, 0, 0, 4, 7), (-1, 0, 2, 4, 5), (1, 1, 0, 5, 6), (-1, 1, 1, 4, 6), (1, 2, 0, 5, 6), (-1, 2, 1, 4, 6), (1, 3, 0, 1, 2), (-1, 4, 0, 1, 2), (1, 5, 0, 1, 2), (-1, 6, 0, 1, 2)]),
  ((1, 4, 7), 4, [(-1, 0, 0, 4, 6), (1, 0, 2, 4, 4), (1, 1, 0, 5, 7), (-1, 1, 1, 4, 7), (1, 2, 0, 5, 7), (-1, 2, 1, 4, 7), (1, 3, 0, 1, 3), (-1, 4, 0, 1, 3), (-1, 5, 0, 1, 3), (1, 6, 0, 1, 3)]),
  ((1, 5, 0), 4, [(1, 0, 0, 4, 0), (1, 0, 2, 4, 2), (1, 0, 2, 6, 0), (-1, 1, 0, 4, 0), (-1, 1, 1, 5, 0), (-1, 2, 0, 5, 1), (1, 2, 1, 4, 1), (-2, 2, 1, 5, 0), (1, 3, 0, 3, 7), (1, 3, 1, 2, 7), (1, 4, 0, 3, 7), (-1, 4, 1, 2, 7), (1, 5, 0, 1, 5), (-2, 5, 0, 3, 7), (-1, 6, 0, 1, 5)]),
  ((1, 5, 2), 4, [(1, 0, 0, 4, 2), (1, 0, 2, 6, 2), (-1, 1, 0, 4, 2), (1, 1, 1, 4, 3), (-1, 1, 1, 5, 2), (1, 2, 1, 4, 3), (-2, 2, 1, 5, 2), (-1, 3, 0, 3, 5), (-1, 3, 1, 2, 5), (-1, 4, 0, 2, 4), (1, 4, 0, 3, 5), (1, 5, 1, 2, 5), (1, 6, 0, 2, 4)]),
  ((1, 5, 3), 4, [(1, 0, 0, 4, 3), (-1, 1, 0, 4, 3), (-1, 2, 1, 5, 3), (-1, 3, 0, 1, 6), (-1, 3, 0, 2, 5), (1, 3, 1, 2, 4), (1, 4, 0, 1, 6), (1, 5, 0, 2, 5), (-1, 6, 1, 2, 4)]),
  ((1, 5, 4), 4, [(1, 0, 0, 4, 4), (1, 0, 2, 6, 4), (-1, 1, 0, 4, 4), (-1, 1, 1, 5, 4), (1, 2, 0, 5, 5), (-1, 2, 1, 5, 4), (-1, 3, 1, 2, 3), (-1, 4, 1, 2, 3), (1, 5, 1, 2, 3), (1, 6, 1, 2, 3)]),
  ((1, 5, 6), 4, [(1, 0, 0, 4, 6), (1, 0, 2, 4, 4), (-1, 1, 0, 4, 6), (-1, 1, 1, 5, 6), (-1, 2, 0, 4, 6), (-1, 2, 1, 5, 6), (1, 3, 0, 1, 3), (-1, 4, 0, 1, 3), (-1, 5, 0, 1, 3), (1, 6, 0, 1, 3)]),
  ((1, 5, 7), 4, [(1, 0, 0, 4, 7), (1, 0, 2, 4, 5), (-1, 1, 0, 4, 7), (-1, 1, 1, 5, 7), (-1, 2, 0, 4, 7), (-1, 2, 1, 5, 7), (-1, 3, 0, 1, 2), (1, 4, 0, 1, 2), (-1, 5, 0, 1, 2), (1, 6, 0, 1, 2)]),
  ((1, 6, 0), 4, [(-1, 0, 0, 6, 1), (-1, 0, 2, 4, 1), (1, 0, 2, 6, 3), (-1, 1, 0, 5, 2), (-1, 1, 1, 4, 2), (-1, 1, 1, 5, 3), (1, 2, 1, 5, 3), (1, 3, 0, 1, 6), (1, 3, 0, 2, 5), (1, 3, 1, 2, 4), (-1, 4, 0, 1, 6), (-1, 5, 0, 2, 5), (-1, 6, 1, 2, 4)]),
  ((1, 6, 2), 4, [(-1, 0, 0, 6, 3), (1, 1, 0, 5, 0), (1, 1, 1, 4, 0), (-1, 2, 0, 5, 0), (-1, 2, 1, 4, 0), (-1, 3, 0, 3, 6), (-1, 3, 1, 2, 6), (1, 4, 0, 3, 6), (1, 4, 1, 2, 6), (1, 5, 0, 1, 4), (-1, 6, 0, 1, 4)]),
  ((1, 6, 3), 4, [(1, 0, 0, 6, 2), (-1, 1, 0, 5, 1), (-1, 1, 1, 4, 1), (1, 2, 0, 5, 1), (1, 2, 1, 4, 1), (-1, 3, 0, 3, 7), (-1, 3, 1, 2, 7), (1, 4, 0, 3, 7), (1, 4, 1, 2, 7), (-1, 5, 0, 1, 5), (1, 6, 0, 1, 5)]),
  ((1, 6, 4), 4, [(-1, 0, 0, 6, 5), (-1, 0, 2, 6, 7), (-1, 1, 0, 5, 6), (-1, 1, 1, 4, 6), (-1, 2, 0, 4, 7), (1, 2, 1, 5, 7), (-1, 3, 0, 1, 2), (1, 4, 0, 1, 2), (-1, 5, 0, 1, 2), (1, 6, 0, 1, 2)]),
  ((1, 6, 5), 4, [(1, 0, 0, 6, 4), (1, 0, 2, 6, 6), (-1, 1, 0, 5, 7), (-1, 1, 1, 4, 7), (1, 2, 0, 4, 6), (-1, 2, 1, 5, 6), (-1, 3, 0, 1, 3), (1, 4, 0, 1, 3), (1, 5, 0, 1, 3), (-1, 6, 0, 1, 3)]),
  ((1, 6, 7), 4, [(-1, 0, 0, 6, 6), (-1, 0, 2, 4, 6), (1, 1, 0, 5, 5), (1, 1, 1, 4, 5), (-1, 2, 0, 5, 5), (-1, 2, 1, 5, 4), (1, 3, 1, 2, 3), (1, 4, 1, 2, 3), (-1, 5, 1, 2, 3), (-1, 6, 1, 2, 3)])
]

private def offCerts_3 : List ((Nat × Nat × Nat) × Int × List (Int × Nat × Nat × Nat × Nat)) := [
  ((1, 7, 0), 4, [(-1, 0, 0, 6, 0), (1, 0, 2, 4, 0), (1, 1, 0, 4, 2), (1, 1, 1, 4, 3), (-1, 1, 1, 5, 2), (-1, 2, 0, 4, 2), (-1, 2, 0, 5, 3), (-2, 2, 1, 4, 3), (1, 2, 1, 5, 2), (1, 3, 0, 3, 5), (1, 3, 1, 2, 5), (-1, 4, 0, 2, 4), (-1, 4, 0, 3, 5), (-1, 5, 1, 2, 5), (1, 6, 0, 2, 4)]),
  ((1, 7, 2), 4, [(-1, 0, 0, 6, 2), (-1, 1, 0, 4, 0), (1, 1, 1, 5, 0), (1, 2, 0, 4, 0), (-1, 2, 1, 5, 0), (1, 3, 0, 3, 7), (1, 3, 1, 2, 7), (-1, 4, 0, 3, 7), (-1, 4, 1, 2, 7), (-1, 5, 0, 1, 5), (1, 6, 0, 1, 5)]),
  ((1, 7, 3), 4, [(-1, 0, 0, 6, 3), (1, 1, 0, 4, 1), (-1, 1, 1, 5, 1), (-1, 2, 0, 4, 1), (1, 2, 1, 5, 1), (-1, 3, 0, 3, 6), (-1, 3, 1, 2, 6), (1, 4, 0, 3, 6), (1, 4, 1, 2, 6), (-1, 5, 0, 1, 4), (1, 6, 0, 1, 4)]),
  ((1, 7, 4), 4, [(-1, 0, 0, 6, 4), (1, 0, 2, 6, 6), (1, 1, 0, 4, 6), (-1, 1, 1, 5, 6), (-1, 2, 0, 5, 7), (-1, 2, 1, 4, 7), (-1, 3, 0, 1, 3), (1, 4, 0, 1, 3), (1, 5, 0, 1, 3), (-1, 6, 0, 1, 3)]),
  ((1, 7, 5), 4, [(-1, 0, 0, 6, 5), (1, 0, 2, 6, 7), (1, 1, 0, 4, 7), (-1, 1, 1, 5, 7), (1, 2, 0, 5, 6), (1, 2, 1, 4, 6), (1, 3, 0, 1, 2), (-1, 4, 0, 1, 2), (1, 5, 0, 1, 2), (-1, 6, 0, 1, 2)]),
  ((1, 7, 6), 4, [(-1, 0, 0, 6, 6), (1, 0, 2, 4, 6), (-1, 1, 0, 4, 4), (1, 1, 1, 5, 4), (1, 2, 0, 4, 4), (-1, 2, 1, 4, 5), (-1, 3, 1, 2, 3), (-1, 4, 1, 2, 3), (1, 5, 1, 2, 3), (1, 6, 1, 2, 3)]),
  ((2, 3, 0), 4, [(-1, 0, 0, 4, 5), (1, 0, 0, 6, 7), (1, 0, 2, 4, 7), (1, 0, 2, 6, 5), (3, 0, 4, 6, 3), (-4, 1, 0, 1, 0), (1, 1, 1, 4, 4), (1, 1, 1, 5, 5), (1, 1, 4, 5, 0), (2, 2, 0, 4, 5), (-2, 2, 0, 5, 4), (-2, 2, 1, 4, 4), (-2, 2, 1, 5, 5), (-3, 2, 4, 5, 0), (2, 3, 0, 1, 0), (1, 3, 0, 2, 3), (2, 3, 0, 3, 2), (2, 3, 1, 2, 2), (1, 4, 0, 2, 3), (2, 4, 0, 3, 2), (2, 4, 1, 2, 2), (2, 5, 0, 1, 0), (-1, 5, 0, 2, 3), (-1, 6, 0, 2, 3)]),
  ((2, 3, 1), 4, [(-1, 0, 0, 4, 4), (-1, 0, 0, 6, 6), (-1, 0, 2, 4, 6), (1, 0, 2, 6, 4), (3, 0, 4, 6, 2), (-4, 1, 0, 1, 1), (1, 1, 4, 5, 1), (1, 2, 0, 4, 4), (1, 2, 0, 5, 5), (2, 2, 1, 4, 5), (-2, 2, 1, 5, 4), (-3, 2, 4, 5, 1), (2, 3, 0, 1, 1), (-2, 3, 0, 3, 3), (-1, 3, 1, 2, 3), (-2, 4, 0, 3, 3), (-1, 4, 1, 2, 3), (2, 5, 0, 1, 1), (-1, 5, 1, 2, 3), (-1, 6, 1, 2, 3)]),
  ((2, 3, 4), 4, [(-3, 0, 0, 2, 7), (1, 0, 0, 4, 1), (1, 0, 0, 6, 3), (-1, 0, 2, 6, 1), (-1, 1, 0, 1, 4), (-2, 1, 4, 5, 4), (-3, 2, 0, 1, 4), (-1, 2, 0, 4, 1), (1, 2, 0, 5, 0), (1, 2, 1, 4, 0), (1, 2, 1, 5, 1), (2, 3, 0, 1, 4), (-1, 3, 0, 3, 6), (-1, 3, 1, 2, 6), (-1, 4, 0, 3, 6), (-1, 4, 1, 2, 6), (1, 5, 0, 1, 4), (1, 6, 0, 1, 4)]),
  ((2, 3, 5), 4, [(3, 0, 0, 2, 6), (1, 0, 0, 4, 0), (1, 0, 0, 6, 2), (-1, 0, 2, 6, 0), (-1, 1, 0, 1, 5), (-2, 1, 4, 5, 5), (-3, 2, 0, 1, 5), (-1, 2, 0, 4, 0), (-1, 2, 0, 5, 1), (-1, 2, 1, 4, 1), (1, 2, 1, 5, 0), (2, 3, 0, 1, 5), (-1, 3, 0, 3, 7), (-1, 3, 1, 2, 7), (-1, 4, 0, 3, 7), (-1, 4, 1, 2, 7), (1, 5, 0, 1, 5), (1, 6, 0, 1, 5)]),
  ((2, 3, 6), 4, [(-3, 0, 0, 2, 5), (-1, 0, 0, 4, 3), (1, 0, 0, 6, 1), (1, 0, 2, 4, 1), (-1, 1, 0, 1, 6), (1, 1, 1, 5, 3), (-2, 1, 4, 5, 6), (-3, 2, 0, 1, 6), (1, 2, 0, 4, 3), (-2, 2, 1, 5, 3), (1, 3, 0, 1, 6), (-1, 3, 0, 2, 5), (2, 3, 0, 3, 4), (1, 3, 1, 2, 4), (1, 4, 0, 1, 6), (2, 5, 0, 1, 6), (1, 5, 0, 2, 5), (1, 6, 1, 2, 4)]),
  ((2, 3, 7), 4, [(3, 0, 0, 2, 4), (1, 0, 0, 4, 2), (-1, 0, 0, 6, 0), (-1, 0, 2, 4, 0), (-1, 0, 2, 6, 2), (-1, 1, 0, 1, 7), (-1, 1, 1, 4, 3), (-2, 1, 4, 5, 7), (-3, 2, 0, 1, 7), (-1, 2, 0, 4, 2), (1, 2, 1, 4, 3), (1, 2, 1, 5, 2), (2, 3, 0, 1, 7), (1, 3, 0, 3, 5), (1, 3, 1, 2, 5), (1, 4, 0, 2, 4), (1, 4, 0, 3, 5), (2, 5, 0, 1, 7), (1, 5, 1, 2, 5), (-1, 6, 0, 2, 4)]),
  ((2, 4, 0), 4, [(1, 0, 0, 6, 0), (-1, 0, 2, 4, 0), (-2, 0, 2, 6, 2), (-1, 1, 0, 4, 2), (-1, 1, 1, 4, 3), (1, 1, 1, 5, 2), (-1, 2, 0, 4, 2), (-1, 2, 0, 5, 3), (-2, 2, 1, 4, 3), (1, 2, 1, 5, 2), (2, 3, 0, 1, 7), (1, 3, 0, 3, 5), (1, 3, 1, 2, 5), (-2, 4, 0, 1, 7), (1, 4, 0, 2, 4), (-1, 4, 0, 3, 5), (-1, 5, 1, 2, 5), (-1, 6, 0, 2, 4)]),
  ((2, 4, 1), 4, [(1, 0, 0, 6, 1), (-1, 0, 2, 4, 1), (1, 0, 2, 6, 3), (1, 1, 0, 4, 3), (1, 2, 0, 4, 3), (-1, 2, 0, 5, 2), (-1, 2, 1, 4, 2), (1, 3, 0, 1, 6), (-1, 3, 0, 2, 5), (1, 3, 1, 2, 4), (-1, 4, 0, 1, 6), (1, 5, 0, 2, 5), (-1, 6, 1, 2, 4)]),
  ((2, 4, 3), 4, [(1, 0, 0, 6, 3), (-1, 1, 0, 4, 1), (-1, 1, 1, 5, 1), (-1, 2, 0, 4, 1), (1, 2, 1, 5, 1), (-2, 3, 0, 2, 7), (-1, 3, 0, 3, 6), (-1, 3, 1, 2, 6), (1, 4, 0, 3, 6), (1, 4, 1, 2, 6), (1, 5, 0, 1, 4), (2, 5, 0, 2, 7), (-1, 6, 0, 1, 4)]),
  ((2, 4, 5), 4, [(1, 0, 0, 6, 5), (1, 0, 2, 6, 7), (-1, 1, 0, 4, 7), (-1, 1, 1, 5, 7), (1, 2, 0, 5, 6), (1, 2, 1, 4, 6), (1, 3, 0, 1, 2), (2, 3, 0, 2, 1), (-1, 4, 0, 1, 2), (-1, 5, 0, 1, 2), (-2, 5, 0, 2, 1), (1, 6, 0, 1, 2)]),
  ((2, 4, 6), 4, [(1, 0, 0, 6, 6), (-1, 0, 2, 4, 6), (1, 1, 0, 4, 4), (-1, 1, 1, 5, 4), (-1, 2, 0, 4, 4), (-1, 2, 1, 4, 5), (1, 3, 1, 2, 3), (-1, 4, 1, 2, 3), (1, 5, 1, 2, 3), (-1, 6, 1, 2, 3)]),
  ((2, 4, 7), 4, [(1, 0, 0, 6, 7), (-1, 0, 2, 4, 7), (1, 1, 0, 4, 5), (-1, 1, 1, 4, 4), (1, 2, 0, 5, 4), (1, 2, 1, 4, 4), (1, 3, 0, 2, 3), (-1, 4, 0, 2, 3), (-1, 5, 0, 2, 3), (1, 6, 0, 2, 3)]),
  ((2, 5, 0), 4, [(-1, 0, 0, 6, 1), (-1, 0, 2, 4, 1), (1, 0, 2, 6, 3), (-1, 1, 0, 5, 2), (-1, 1, 1, 4, 2), (-1, 1, 1, 5, 3), (-1, 2, 1, 5, 3), (1, 3, 0, 1, 6), (1, 3, 0, 2, 5), (-1, 3, 1, 2, 4), (-1, 4, 0, 1, 6), (-1, 5, 0, 2, 5), (1, 6, 1, 2, 4)]),
  ((2, 5, 1), 4, [(1, 0, 0, 6, 0), (1, 0, 2, 4, 0), (1, 1, 0, 5, 3), (-1, 2, 1, 4, 3), (1, 3, 0, 3, 5), (1, 3, 1, 2, 5), (1, 4, 0, 2, 4), (-1, 4, 0, 3, 5), (-1, 5, 1, 2, 5), (-1, 6, 0, 2, 4)]),
  ((2, 5, 3), 4, [(1, 0, 0, 6, 2), (2, 0, 2, 4, 2), (-1, 1, 0, 5, 1), (-1, 1, 1, 4, 1), (-1, 2, 0, 5, 1), (1, 2, 1, 4, 1), (1, 3, 0, 3, 7), (1, 3, 1, 2, 7), (1, 4, 0, 3, 7), (-1, 4, 1, 2, 7), (1, 5, 0, 1, 5), (-2, 5, 0, 3, 7), (-1, 6, 0, 1, 5)]),
  ((2, 5, 4), 4, [(-1, 0, 0, 6, 5), (-2, 0, 2, 4, 5), (-1, 0, 2, 6, 7), (-1, 1, 0, 5, 6), (-1, 1, 1, 4, 6), (2, 1, 1, 5, 7), (1, 2, 0, 4, 7), (-1, 2, 1, 5, 7), (-1, 3, 0, 1, 2), (-2, 3, 0, 2, 1), (1, 4, 0, 1, 2), (1, 5, 0, 1, 2), (2, 5, 0, 2, 1), (-1, 6, 0, 1, 2)]),
  ((2, 5, 6), 4, [(1, 0, 0, 6, 7), (1, 0, 2, 4, 7), (1, 1, 0, 5, 4), (1, 1, 1, 5, 5), (1, 2, 0, 4, 5), (-1, 2, 1, 5, 5), (1, 3, 0, 2, 3), (-1, 4, 0, 2, 3), (-1, 5, 0, 2, 3), (1, 6, 0, 2, 3)]),
  ((2, 5, 7), 4, [(-1, 0, 0, 6, 6), (-1, 0, 2, 4, 6), (1, 1, 0, 5, 5), (1, 1, 1, 4, 5), (-1, 2, 0, 5, 5), (1, 2, 1, 5, 4), (-1, 3, 1, 2, 3), (1, 4, 1, 2, 3), (-1, 5, 1, 2, 3), (1, 6, 1, 2, 3)])
]

private def offCerts_4 : List ((Nat × Nat × Nat) × Int × List (Int × Nat × Nat × Nat × Nat)) := [
  ((2, 6, 0), 4, [(-1, 0, 0, 4, 0), (1, 0, 2, 4, 2), (-1, 0, 2, 6, 0), (1, 1, 0, 4, 0), (1, 1, 1, 5, 0), (-1, 2, 0, 5, 1), (-1, 2, 1, 4, 1), (-2, 2, 1, 5, 0), (1, 3, 0, 3, 7), (1, 3, 1, 2, 7), (-1, 4, 0, 3, 7), (-1, 4, 1, 2, 7), (1, 5, 0, 1, 5), (-1, 6, 0, 1, 5)]),
  ((2, 6, 1), 4, [(-1, 0, 0, 4, 1), (-1, 0, 2, 4, 3), (-1, 0, 2, 6, 1), (1, 1, 0, 4, 1), (1, 1, 1, 5, 1), (1, 2, 0, 5, 0), (1, 2, 1, 4, 0), (-2, 2, 1, 5, 1), (1, 3, 0, 3, 6), (1, 3, 1, 2, 6), (-1, 4, 0, 3, 6), (-1, 4, 1, 2, 6), (-1, 5, 0, 1, 4), (1, 6, 0, 1, 4)]),
  ((2, 6, 3), 4, [(-1, 0, 0, 4, 3), (1, 1, 0, 4, 3), (-1, 2, 1, 5, 3), (1, 3, 0, 1, 6), (1, 3, 0, 2, 5), (1, 3, 1, 2, 4), (-1, 4, 0, 1, 6), (-1, 5, 0, 2, 5), (-1, 6, 1, 2, 4)]),
  ((2, 6, 4), 4, [(-1, 0, 0, 4, 4), (-1, 0, 2, 6, 4), (1, 1, 0, 4, 4), (1, 1, 1, 5, 4), (-1, 2, 0, 5, 5), (-1, 2, 1, 5, 4), (-1, 3, 1, 2, 3), (1, 4, 1, 2, 3), (-1, 5, 1, 2, 3), (1, 6, 1, 2, 3)]),
  ((2, 6, 5), 4, [(-1, 0, 0, 4, 5), (-1, 0, 2, 6, 5), (1, 1, 0, 4, 5), (1, 1, 1, 4, 4), (-1, 2, 0, 4, 5), (-1, 2, 1, 5, 5), (-1, 3, 0, 2, 3), (1, 4, 0, 2, 3), (1, 5, 0, 2, 3), (-1, 6, 0, 2, 3)]),
  ((2, 6, 7), 4, [(-1, 0, 0, 4, 7), (1, 0, 2, 4, 5), (1, 1, 0, 4, 7), (-1, 1, 1, 5, 7), (-1, 2, 0, 4, 7), (-1, 2, 1, 5, 7), (1, 3, 0, 1, 2), (2, 3, 0, 2, 1), (-1, 4, 0, 1, 2), (-1, 5, 0, 1, 2), (-2, 5, 0, 2, 1), (1, 6, 0, 1, 2)]),
  ((2, 7, 0), 4, [(-1, 0, 0, 4, 1), (1, 0, 2, 4, 3), (1, 0, 2, 6, 1), (1, 1, 0, 5, 0), (-1, 1, 1, 4, 0), (1, 2, 0, 4, 1), (2, 2, 1, 4, 0), (-1, 2, 1, 5, 1), (1, 3, 0, 3, 6), (1, 3, 1, 2, 6), (-1, 4, 0, 3, 6), (-1, 4, 1, 2, 6), (1, 5, 0, 1, 4), (-1, 6, 0, 1, 4)]),
  ((2, 7, 1), 4, [(1, 0, 0, 4, 0), (1, 0, 2, 4, 2), (-1, 0, 2, 6, 0), (1, 1, 0, 5, 1), (-1, 1, 1, 4, 1), (-1, 2, 0, 4, 0), (2, 2, 1, 4, 1), (1, 2, 1, 5, 0), (-1, 3, 0, 3, 7), (-1, 3, 1, 2, 7), (1, 4, 0, 3, 7), (1, 4, 1, 2, 7), (1, 5, 0, 1, 5), (-1, 6, 0, 1, 5)]),
  ((2, 7, 3), 4, [(1, 0, 0, 4, 2), (-1, 0, 2, 6, 2), (1, 1, 0, 5, 3), (-1, 2, 0, 4, 2), (-1, 2, 0, 5, 3), (1, 2, 1, 5, 2), (1, 3, 0, 3, 5), (1, 3, 1, 2, 5), (-1, 4, 0, 2, 4), (-1, 4, 0, 3, 5), (-1, 5, 1, 2, 5), (1, 6, 0, 2, 4)]),
  ((2, 7, 4), 4, [(-1, 0, 0, 4, 5), (1, 0, 2, 6, 5), (1, 1, 0, 5, 4), (-1, 1, 1, 5, 5), (-1, 2, 0, 5, 4), (1, 2, 1, 4, 4), (-1, 3, 0, 2, 3), (1, 4, 0, 2, 3), (1, 5, 0, 2, 3), (-1, 6, 0, 2, 3)]),
  ((2, 7, 5), 4, [(1, 0, 0, 4, 4), (-1, 0, 2, 6, 4), (1, 1, 0, 5, 5), (-1, 1, 1, 4, 5), (-1, 2, 0, 4, 4), (1, 2, 1, 4, 5), (1, 3, 1, 2, 3), (-1, 4, 1, 2, 3), (1, 5, 1, 2, 3), (-1, 6, 1, 2, 3)]),
  ((2, 7, 6), 4, [(1, 0, 0, 4, 7), (-1, 0, 2, 4, 5), (-2, 0, 2, 6, 7), (1, 1, 0, 5, 6), (-1, 1, 1, 4, 6), (2, 1, 1, 5, 7), (-1, 2, 0, 5, 6), (1, 2, 1, 4, 6), (-1, 3, 0, 1, 2), (-2, 3, 0, 2, 1), (1, 4, 0, 1, 2), (1, 5, 0, 1, 2), (2, 5, 0, 2, 1), (-1, 6, 0, 1, 2)]),
  ((3, 4, 0), 4, [(-1, 0, 0, 6, 1), (-1, 0, 2, 4, 1), (-1, 0, 2, 6, 3), (1, 1, 0, 5, 2), (1, 1, 1, 4, 2), (-1, 1, 1, 5, 3), (-2, 2, 0, 4, 3), (1, 2, 1, 5, 3), (-1, 3, 0, 1, 6), (1, 3, 0, 2, 5), (-1, 3, 1, 2, 4), (1, 4, 0, 1, 6), (-1, 5, 0, 2, 5), (1, 6, 1, 2, 4)]),
  ((3, 4, 1), 4, [(1, 0, 0, 6, 0), (1, 0, 2, 4, 0), (-2, 0, 2, 6, 2), (-1, 1, 0, 5, 3), (-2, 1, 1, 4, 3), (-2, 2, 0, 4, 2), (-1, 2, 1, 4, 3), (2, 2, 1, 5, 2), (2, 3, 0, 1, 7), (1, 3, 0, 3, 5), (1, 3, 1, 2, 5), (-2, 4, 0, 1, 7), (1, 4, 0, 2, 4), (-1, 4, 0, 3, 5), (-1, 5, 1, 2, 5), (-1, 6, 0, 2, 4)]),
  ((3, 4, 2), 4, [(-1, 0, 0, 6, 3), (-2, 0, 2, 4, 3), (-1, 1, 0, 5, 0), (-1, 1, 1, 4, 0), (2, 1, 1, 5, 1), (2, 2, 0, 4, 1), (1, 2, 0, 5, 0), (1, 2, 1, 4, 0), (-2, 2, 1, 5, 1), (2, 3, 0, 2, 7), (1, 3, 0, 3, 6), (1, 3, 1, 2, 6), (-1, 4, 0, 3, 6), (-1, 4, 1, 2, 6), (-1, 5, 0, 1, 4), (-2, 5, 0, 2, 7), (1, 6, 0, 1, 4)]),
  ((3, 4, 5), 4, [(1, 0, 0, 6, 4), (2, 0, 2, 4, 4), (1, 0, 2, 6, 6), (1, 1, 0, 5, 7), (1, 1, 1, 4, 7), (1, 2, 0, 4, 6), (-2, 2, 1, 4, 7), (-1, 2, 1, 5, 6), (-1, 3, 0, 1, 3), (1, 4, 0, 1, 3), (2, 4, 0, 3, 1), (-1, 5, 0, 1, 3), (-2, 5, 0, 3, 1), (1, 6, 0, 1, 3)]),
  ((3, 4, 6), 4, [(1, 0, 0, 6, 7), (1, 0, 2, 4, 7), (-1, 1, 0, 5, 4), (-2, 1, 1, 4, 4), (1, 1, 1, 5, 5), (1, 2, 0, 4, 5), (2, 2, 0, 5, 4), (2, 2, 1, 4, 4), (-1, 2, 1, 5, 5), (1, 3, 0, 2, 3), (2, 3, 0, 3, 2), (2, 3, 1, 2, 2), (-1, 4, 0, 2, 3), (-2, 4, 0, 3, 2), (-2, 4, 1, 2, 2), (-1, 5, 0, 2, 3), (1, 6, 0, 2, 3)]),
  ((3, 4, 7), 4, [(-1, 0, 0, 6, 6), (-1, 0, 2, 4, 6), (-1, 1, 0, 5, 5), (-1, 1, 1, 4, 5), (1, 2, 0, 5, 5), (2, 2, 1, 4, 5), (1, 2, 1, 5, 4), (2, 3, 0, 3, 3), (1, 3, 1, 2, 3), (-2, 4, 0, 3, 3), (-1, 4, 1, 2, 3), (-1, 5, 1, 2, 3), (1, 6, 1, 2, 3)]),
  ((3, 5, 0), 4, [(-1, 0, 0, 6, 0), (1, 0, 2, 4, 0), (-1, 1, 0, 4, 2), (1, 1, 1, 4, 3), (1, 1, 1, 5, 2), (1, 2, 0, 4, 2), (-1, 2, 0, 5, 3), (-1, 2, 1, 5, 2), (-1, 3, 0, 3, 5), (-1, 3, 1, 2, 5), (-1, 4, 0, 2, 4), (1, 4, 0, 3, 5), (1, 5, 1, 2, 5), (1, 6, 0, 2, 4)]),
  ((3, 5, 1), 4, [(-1, 0, 0, 6, 1), (1, 0, 2, 4, 1), (1, 0, 2, 6, 3), (1, 1, 0, 4, 3), (-2, 1, 1, 5, 3), (-1, 2, 0, 4, 3), (-1, 2, 0, 5, 2), (-1, 2, 1, 4, 2), (1, 3, 0, 1, 6), (1, 3, 0, 2, 5), (-1, 3, 1, 2, 4), (-1, 4, 0, 1, 6), (-1, 5, 0, 2, 5), (1, 6, 1, 2, 4)]),
  ((3, 5, 2), 4, [(-1, 0, 0, 6, 2), (1, 1, 0, 4, 0), (-1, 1, 1, 5, 0), (-1, 2, 0, 4, 0), (2, 2, 0, 5, 1), (1, 2, 1, 5, 0), (-1, 3, 0, 3, 7), (-1, 3, 1, 2, 7), (-1, 4, 0, 3, 7), (1, 4, 1, 2, 7), (-1, 5, 0, 1, 5), (2, 5, 0, 3, 7), (1, 6, 0, 1, 5)]),
  ((3, 5, 4), 4, [(-1, 0, 0, 6, 4), (-1, 0, 2, 6, 6), (-1, 1, 0, 4, 6), (1, 1, 1, 5, 6), (-1, 2, 0, 5, 7), (1, 2, 1, 4, 7), (1, 3, 0, 1, 3), (-1, 4, 0, 1, 3), (-2, 4, 0, 3, 1), (1, 5, 0, 1, 3), (2, 5, 0, 3, 1), (-1, 6, 0, 1, 3)]),
  ((3, 5, 6), 4, [(-1, 0, 0, 6, 6), (1, 0, 2, 4, 6), (1, 1, 0, 4, 4), (-1, 1, 1, 5, 4), (-1, 2, 0, 4, 4), (1, 2, 1, 4, 5), (2, 2, 1, 5, 4), (2, 3, 0, 3, 3), (1, 3, 1, 2, 3), (-2, 4, 0, 3, 3), (-1, 4, 1, 2, 3), (-1, 5, 1, 2, 3), (1, 6, 1, 2, 3)]),
  ((3, 5, 7), 4, [(-1, 0, 0, 6, 7), (1, 0, 2, 4, 7), (1, 1, 0, 4, 5), (1, 1, 1, 4, 4), (-2, 1, 1, 5, 5), (-2, 2, 0, 4, 5), (-1, 2, 0, 5, 4), (-1, 2, 1, 4, 4), (2, 2, 1, 5, 5), (-1, 3, 0, 2, 3), (-2, 3, 0, 3, 2), (-2, 3, 1, 2, 2), (1, 4, 0, 2, 3), (2, 4, 0, 3, 2), (2, 4, 1, 2, 2), (1, 5, 0, 2, 3), (-1, 6, 0, 2, 3)])
]

private def offCerts_5 : List ((Nat × Nat × Nat) × Int × List (Int × Nat × Nat × Nat × Nat)) := [
  ((3, 6, 0), 4, [(1, 0, 0, 4, 1), (1, 0, 2, 4, 3), (-1, 0, 2, 6, 1), (1, 1, 0, 5, 0), (-1, 1, 1, 4, 0), (-1, 2, 0, 4, 1), (-2, 2, 0, 5, 0), (1, 2, 1, 5, 1), (-1, 3, 0, 3, 6), (-1, 3, 1, 2, 6), (1, 4, 0, 3, 6), (1, 4, 1, 2, 6), (1, 5, 0, 1, 4), (-1, 6, 0, 1, 4)]),
  ((3, 6, 1), 4, [(-1, 0, 0, 4, 0), (1, 0, 2, 4, 2), (1, 0, 2, 6, 0), (1, 1, 0, 5, 1), (-1, 1, 1, 4, 1), (1, 2, 0, 4, 0), (-2, 2, 0, 5, 1), (-1, 2, 1, 5, 0), (1, 3, 0, 3, 7), (1, 3, 1, 2, 7), (-1, 4, 0, 3, 7), (-1, 4, 1, 2, 7), (1, 5, 0, 1, 5), (-1, 6, 0, 1, 5)]),
  ((3, 6, 2), 4, [(1, 0, 0, 4, 3), (-2, 0, 2, 6, 3), (1, 1, 0, 5, 2), (-1, 1, 1, 4, 2), (1, 1, 1, 5, 3), (-1, 2, 0, 4, 3), (-1, 2, 0, 5, 2), (1, 2, 1, 4, 2), (-1, 3, 0, 1, 6), (-1, 3, 0, 2, 5), (-1, 3, 1, 2, 4), (1, 4, 0, 1, 6), (1, 5, 0, 2, 5), (1, 6, 1, 2, 4)]),
  ((3, 6, 4), 4, [(1, 0, 0, 4, 5), (-1, 0, 2, 6, 5), (1, 1, 0, 5, 4), (-1, 1, 1, 5, 5), (-2, 2, 0, 4, 5), (-3, 2, 0, 5, 4), (-1, 2, 1, 4, 4), (2, 2, 1, 5, 5), (-1, 3, 0, 2, 3), (-2, 3, 0, 3, 2), (-2, 3, 1, 2, 2), (1, 4, 0, 2, 3), (2, 4, 0, 3, 2), (2, 4, 1, 2, 2), (1, 5, 0, 2, 3), (-1, 6, 0, 2, 3)]),
  ((3, 6, 5), 4, [(-1, 0, 0, 4, 4), (1, 0, 2, 6, 4), (1, 1, 0, 5, 5), (-1, 1, 1, 4, 5), (1, 2, 0, 4, 4), (-2, 2, 0, 5, 5), (-1, 2, 1, 4, 5), (-2, 2, 1, 5, 4), (-2, 3, 0, 3, 3), (-1, 3, 1, 2, 3), (2, 4, 0, 3, 3), (1, 4, 1, 2, 3), (1, 5, 1, 2, 3), (-1, 6, 1, 2, 3)]),
  ((3, 6, 7), 4, [(1, 0, 0, 4, 6), (1, 0, 2, 4, 4), (1, 1, 0, 5, 7), (-1, 1, 1, 4, 7), (-1, 2, 0, 5, 7), (-1, 2, 1, 4, 7), (-1, 3, 0, 1, 3), (1, 4, 0, 1, 3), (2, 4, 0, 3, 1), (-1, 5, 0, 1, 3), (-2, 5, 0, 3, 1), (1, 6, 0, 1, 3)]),
  ((3, 7, 0), 4, [(-1, 0, 0, 4, 0), (-1, 0, 2, 4, 2), (-1, 0, 2, 6, 0), (-1, 1, 0, 4, 0), (-1, 1, 1, 5, 0), (2, 2, 0, 4, 0), (-1, 2, 0, 5, 1), (-1, 2, 1, 4, 1), (1, 3, 0, 3, 7), (1, 3, 1, 2, 7), (-1, 4, 0, 3, 7), (-1, 4, 1, 2, 7), (-1, 5, 0, 1, 5), (1, 6, 0, 1, 5)]),
  ((3, 7, 1), 4, [(-1, 0, 0, 4, 1), (1, 0, 2, 4, 3), (-1, 0, 2, 6, 1), (-1, 1, 0, 4, 1), (-1, 1, 1, 5, 1), (2, 2, 0, 4, 1), (1, 2, 0, 5, 0), (1, 2, 1, 4, 0), (1, 3, 0, 3, 6), (1, 3, 1, 2, 6), (-1, 4, 0, 3, 6), (-1, 4, 1, 2, 6), (1, 5, 0, 1, 4), (-1, 6, 0, 1, 4)]),
  ((3, 7, 2), 4, [(-1, 0, 0, 4, 2), (-1, 0, 2, 6, 2), (-1, 1, 0, 4, 2), (-1, 1, 1, 4, 3), (-1, 1, 1, 5, 2), (2, 2, 0, 4, 2), (1, 2, 1, 4, 3), (-1, 3, 0, 3, 5), (-1, 3, 1, 2, 5), (1, 4, 0, 2, 4), (1, 4, 0, 3, 5), (1, 5, 1, 2, 5), (-1, 6, 0, 2, 4)]),
  ((3, 7, 4), 4, [(-1, 0, 0, 4, 4), (-1, 0, 2, 6, 4), (-1, 1, 0, 4, 4), (-1, 1, 1, 5, 4), (2, 2, 0, 4, 4), (-1, 2, 0, 5, 5), (-2, 2, 1, 4, 5), (-1, 2, 1, 5, 4), (-2, 3, 0, 3, 3), (-1, 3, 1, 2, 3), (2, 4, 0, 3, 3), (1, 4, 1, 2, 3), (1, 5, 1, 2, 3), (-1, 6, 1, 2, 3)]),
  ((3, 7, 5), 4, [(-1, 0, 0, 4, 5), (-1, 0, 2, 6, 5), (-1, 1, 0, 4, 5), (-1, 1, 1, 4, 4), (3, 2, 0, 4, 5), (2, 2, 0, 5, 4), (2, 2, 1, 4, 4), (-1, 2, 1, 5, 5), (1, 3, 0, 2, 3), (2, 3, 0, 3, 2), (2, 3, 1, 2, 2), (-1, 4, 0, 2, 3), (-2, 4, 0, 3, 2), (-2, 4, 1, 2, 2), (-1, 5, 0, 2, 3), (1, 6, 0, 2, 3)]),
  ((3, 7, 6), 4, [(-1, 0, 0, 4, 6), (-1, 0, 2, 4, 4), (-2, 0, 2, 6, 6), (-1, 1, 0, 4, 6), (-1, 1, 1, 5, 6), (1, 2, 0, 4, 6), (2, 2, 1, 4, 7), (1, 2, 1, 5, 6), (1, 3, 0, 1, 3), (-1, 4, 0, 1, 3), (-2, 4, 0, 3, 1), (1, 5, 0, 1, 3), (2, 5, 0, 3, 1), (-1, 6, 0, 1, 3)]),
  ((4, 5, 0), 4, [(1, 0, 0, 4, 5), (1, 0, 0, 6, 7), (1, 0, 2, 4, 7), (-1, 0, 2, 6, 5), (1, 0, 4, 6, 3), (1, 1, 1, 4, 4), (1, 1, 1, 5, 5), (-1, 1, 4, 5, 0), (-1, 2, 4, 5, 0), (-2, 3, 0, 1, 0), (1, 3, 0, 2, 3), (1, 4, 0, 2, 3), (2, 5, 0, 1, 0), (-1, 5, 0, 2, 3), (-1, 6, 0, 2, 3)]),
  ((4, 5, 1), 4, [(1, 0, 0, 4, 4), (-1, 0, 0, 6, 6), (-1, 0, 2, 4, 6), (-1, 0, 2, 6, 4), (1, 0, 4, 6, 2), (-1, 1, 4, 5, 1), (-1, 2, 0, 4, 4), (-1, 2, 0, 5, 5), (-1, 2, 4, 5, 1), (-2, 3, 0, 1, 1), (1, 3, 1, 2, 3), (1, 4, 1, 2, 3), (2, 5, 0, 1, 1), (-1, 5, 1, 2, 3), (-1, 6, 1, 2, 3)]),
  ((4, 5, 2), 4, [(1, 0, 0, 4, 7), (-1, 0, 0, 6, 5), (-1, 0, 4, 6, 1), (-1, 1, 4, 5, 2), (-1, 2, 4, 5, 2), (-1, 3, 0, 1, 2), (-1, 4, 0, 1, 2), (1, 5, 0, 1, 2), (1, 6, 0, 1, 2)]),
  ((4, 5, 3), 4, [(-1, 0, 0, 4, 6), (-1, 0, 0, 6, 4), (-1, 0, 4, 6, 0), (-1, 1, 4, 5, 3), (-1, 2, 4, 5, 3), (-1, 3, 0, 1, 3), (-1, 4, 0, 1, 3), (1, 5, 0, 1, 3), (1, 6, 0, 1, 3)]),
  ((4, 5, 6), 4, [(-1, 0, 0, 2, 5), (1, 0, 0, 4, 3), (1, 0, 0, 6, 1), (1, 0, 2, 4, 1), (1, 1, 0, 1, 6), (1, 1, 1, 5, 3), (-2, 1, 4, 5, 6), (-1, 2, 0, 1, 6), (1, 2, 0, 4, 3), (-2, 2, 1, 5, 3), (-1, 3, 0, 1, 6), (-1, 3, 0, 2, 5), (2, 3, 0, 3, 4), (1, 3, 1, 2, 4), (-1, 4, 0, 1, 6), (2, 5, 0, 1, 6), (1, 5, 0, 2, 5), (1, 6, 1, 2, 4)]),
  ((4, 5, 7), 4, [(1, 0, 0, 2, 4), (-1, 0, 0, 4, 2), (-1, 0, 0, 6, 0), (-1, 0, 2, 4, 0), (-1, 0, 2, 6, 2), (1, 1, 0, 1, 7), (-1, 1, 1, 4, 3), (-2, 1, 4, 5, 7), (-1, 2, 0, 1, 7), (-1, 2, 0, 4, 2), (1, 2, 1, 4, 3), (1, 2, 1, 5, 2), (1, 3, 0, 3, 5), (1, 3, 1, 2, 5), (-2, 4, 0, 1, 7), (1, 4, 0, 2, 4), (1, 4, 0, 3, 5), (2, 5, 0, 1, 7), (1, 5, 1, 2, 5), (-1, 6, 0, 2, 4)]),
  ((4, 6, 0), 4, [(1, 0, 2, 4, 4), (1, 0, 2, 6, 6), (-1, 0, 4, 6, 0), (1, 1, 0, 4, 6), (-1, 1, 0, 5, 7), (-1, 1, 1, 4, 7), (-1, 1, 1, 5, 6), (-1, 1, 4, 5, 3), (1, 2, 4, 5, 3), (-1, 3, 0, 1, 3), (-2, 3, 0, 2, 0), (1, 4, 0, 1, 3), (2, 4, 0, 2, 0), (-1, 5, 0, 1, 3), (1, 6, 0, 1, 3)]),
  ((4, 6, 1), 4, [(-1, 0, 2, 4, 5), (-1, 0, 2, 6, 7), (-1, 0, 4, 6, 1), (-1, 1, 0, 4, 7), (-1, 1, 0, 5, 6), (-1, 1, 1, 4, 6), (1, 1, 1, 5, 7), (-1, 1, 4, 5, 2), (1, 2, 4, 5, 2), (-1, 3, 0, 1, 2), (-2, 3, 0, 2, 1), (1, 4, 0, 1, 2), (2, 4, 0, 2, 1), (1, 5, 0, 1, 2), (-1, 6, 0, 1, 2)]),
  ((4, 6, 2), 4, [(-1, 0, 4, 6, 2), (1, 1, 0, 4, 4), (-1, 1, 0, 5, 5), (-1, 1, 1, 4, 5), (-1, 1, 1, 5, 4), (1, 1, 4, 5, 1), (-1, 2, 0, 4, 4), (1, 2, 0, 5, 5), (-1, 2, 4, 5, 1), (-2, 3, 0, 2, 2), (1, 3, 1, 2, 3), (2, 4, 0, 2, 2), (-1, 4, 1, 2, 3), (1, 5, 1, 2, 3), (-1, 6, 1, 2, 3)]),
  ((4, 6, 3), 4, [(-1, 0, 4, 6, 3), (1, 1, 0, 4, 5), (1, 1, 0, 5, 4), (1, 1, 4, 5, 0), (-1, 2, 4, 5, 0), (-1, 3, 0, 2, 3), (1, 4, 0, 2, 3), (-1, 5, 0, 2, 3), (1, 6, 0, 2, 3)]),
  ((4, 6, 5), 4, [(1, 0, 0, 2, 5), (-1, 0, 2, 6, 3), (-2, 0, 4, 6, 5), (-1, 1, 0, 1, 6), (-1, 1, 0, 4, 3), (1, 1, 0, 5, 2), (1, 1, 1, 4, 2), (1, 2, 0, 1, 6), (-1, 2, 0, 4, 3), (2, 2, 1, 5, 3), (-1, 3, 0, 1, 6), (-1, 3, 0, 2, 5), (-2, 3, 0, 3, 4), (-1, 3, 1, 2, 4), (1, 4, 0, 1, 6), (2, 4, 0, 2, 5), (-1, 5, 0, 2, 5), (-1, 6, 1, 2, 4)]),
  ((4, 6, 7), 4, [(1, 0, 0, 2, 7), (-1, 0, 2, 4, 3), (-2, 0, 4, 6, 7), (-1, 1, 0, 1, 4), (1, 1, 0, 4, 1), (1, 1, 0, 5, 0), (1, 1, 1, 4, 0), (1, 1, 1, 5, 1), (1, 2, 0, 1, 4), (1, 2, 0, 4, 1), (-1, 2, 0, 5, 0), (-1, 2, 1, 4, 0), (-1, 2, 1, 5, 1), (1, 3, 0, 3, 6), (1, 3, 1, 2, 6), (2, 4, 0, 2, 7), (1, 4, 0, 3, 6), (1, 4, 1, 2, 6), (-1, 5, 0, 1, 4), (-2, 5, 0, 2, 7), (1, 6, 0, 1, 4)])
]

private def offCerts_6 : List ((Nat × Nat × Nat) × Int × List (Int × Nat × Nat × Nat × Nat)) := [
  ((4, 7, 0), 4, [(1, 0, 2, 4, 5), (1, 0, 2, 6, 7), (1, 0, 4, 6, 1), (-1, 1, 4, 5, 2), (1, 2, 0, 4, 7), (1, 2, 0, 5, 6), (1, 2, 1, 4, 6), (-1, 2, 1, 5, 7), (1, 2, 4, 5, 2), (1, 3, 0, 1, 2), (-2, 3, 0, 3, 0), (-1, 4, 0, 1, 2), (2, 4, 0, 3, 0), (-1, 5, 0, 1, 2), (1, 6, 0, 1, 2)]),
  ((4, 7, 1), 4, [(1, 0, 2, 4, 4), (1, 0, 2, 6, 6), (-1, 0, 4, 6, 0), (1, 1, 4, 5, 3), (1, 2, 0, 4, 6), (-1, 2, 0, 5, 7), (-1, 2, 1, 4, 7), (-1, 2, 1, 5, 6), (-1, 2, 4, 5, 3), (-1, 3, 0, 1, 3), (-2, 3, 0, 3, 1), (1, 4, 0, 1, 3), (2, 4, 0, 3, 1), (-1, 5, 0, 1, 3), (1, 6, 0, 1, 3)]),
  ((4, 7, 2), 4, [(1, 0, 4, 6, 3), (-1, 1, 1, 4, 4), (1, 1, 1, 5, 5), (1, 1, 4, 5, 0), (1, 2, 0, 4, 5), (1, 2, 0, 5, 4), (1, 2, 1, 4, 4), (-1, 2, 1, 5, 5), (-1, 2, 4, 5, 0), (1, 3, 0, 2, 3), (2, 3, 1, 2, 2), (-1, 4, 0, 2, 3), (-2, 4, 1, 2, 2), (-1, 5, 0, 2, 3), (1, 6, 0, 2, 3)]),
  ((4, 7, 3), 4, [(-1, 0, 4, 6, 2), (-1, 1, 4, 5, 1), (1, 2, 1, 4, 5), (1, 2, 1, 5, 4), (1, 2, 4, 5, 1), (1, 3, 1, 2, 3), (-1, 4, 1, 2, 3), (-1, 5, 1, 2, 3), (1, 6, 1, 2, 3)]),
  ((4, 7, 5), 4, [(-1, 0, 0, 2, 4), (2, 0, 2, 6, 2), (-1, 1, 0, 1, 7), (1, 1, 1, 4, 3), (1, 2, 0, 1, 7), (2, 2, 0, 4, 2), (1, 2, 0, 5, 3), (-2, 2, 1, 5, 2), (-2, 3, 0, 1, 7), (-3, 3, 0, 3, 5), (-1, 3, 1, 2, 5), (2, 4, 0, 1, 7), (-1, 4, 0, 2, 4), (1, 4, 0, 3, 5), (-1, 5, 1, 2, 5), (1, 6, 0, 2, 4)]),
  ((4, 7, 6), 4, [(-1, 0, 0, 2, 7), (1, 0, 2, 4, 3), (1, 1, 0, 1, 4), (-2, 1, 1, 5, 1), (-1, 2, 0, 1, 4), (-2, 2, 0, 4, 1), (2, 2, 1, 5, 1), (-2, 3, 0, 2, 7), (-3, 3, 0, 3, 6), (-1, 3, 1, 2, 6), (1, 4, 0, 3, 6), (-1, 4, 1, 2, 6), (1, 5, 0, 1, 4), (2, 5, 0, 2, 7), (-1, 6, 0, 1, 4)]),
  ((5, 6, 0), 4, [(1, 0, 2, 4, 5), (1, 0, 2, 6, 7), (-1, 0, 4, 6, 1), (1, 1, 4, 5, 2), (1, 2, 0, 4, 7), (1, 2, 0, 5, 6), (1, 2, 1, 4, 6), (-1, 2, 1, 5, 7), (-1, 2, 4, 5, 2), (1, 3, 0, 1, 2), (-2, 3, 0, 3, 0), (-1, 4, 0, 1, 2), (2, 4, 0, 3, 0), (-1, 5, 0, 1, 2), (1, 6, 0, 1, 2)]),
  ((5, 6, 1), 4, [(1, 0, 2, 4, 4), (1, 0, 2, 6, 6), (1, 0, 4, 6, 0), (-1, 1, 4, 5, 3), (1, 2, 0, 4, 6), (-1, 2, 0, 5, 7), (-1, 2, 1, 4, 7), (-1, 2, 1, 5, 6), (1, 2, 4, 5, 3), (-1, 3, 0, 1, 3), (-2, 3, 0, 3, 1), (1, 4, 0, 1, 3), (2, 4, 0, 3, 1), (-1, 5, 0, 1, 3), (1, 6, 0, 1, 3)]),
  ((5, 6, 2), 4, [(-1, 0, 4, 6, 3), (-1, 1, 1, 4, 4), (1, 1, 1, 5, 5), (-1, 1, 4, 5, 0), (1, 2, 0, 4, 5), (1, 2, 0, 5, 4), (1, 2, 1, 4, 4), (-1, 2, 1, 5, 5), (1, 2, 4, 5, 0), (1, 3, 0, 2, 3), (2, 3, 1, 2, 2), (-1, 4, 0, 2, 3), (-2, 4, 1, 2, 2), (-1, 5, 0, 2, 3), (1, 6, 0, 2, 3)]),
  ((5, 6, 3), 4, [(1, 0, 4, 6, 2), (1, 1, 4, 5, 1), (1, 2, 1, 4, 5), (1, 2, 1, 5, 4), (-1, 2, 4, 5, 1), (1, 3, 1, 2, 3), (-1, 4, 1, 2, 3), (-1, 5, 1, 2, 3), (1, 6, 1, 2, 3)]),
  ((5, 6, 4), 4, [(-1, 0, 0, 2, 5), (-1, 0, 2, 6, 3), (1, 1, 0, 1, 6), (1, 1, 1, 5, 3), (-1, 2, 0, 1, 6), (1, 2, 0, 5, 2), (1, 2, 1, 4, 2), (-1, 2, 1, 5, 3), (-1, 3, 0, 1, 6), (-1, 3, 0, 2, 5), (1, 3, 1, 2, 4), (1, 4, 0, 1, 6), (2, 4, 0, 3, 4), (1, 5, 0, 2, 5), (1, 6, 1, 2, 4)]),
  ((5, 6, 7), 4, [(-1, 0, 0, 2, 6), (-1, 0, 2, 4, 2), (-1, 1, 0, 1, 5), (1, 2, 0, 1, 5), (2, 2, 0, 5, 1), (-1, 3, 0, 3, 7), (1, 3, 1, 2, 7), (1, 4, 0, 3, 7), (1, 4, 1, 2, 7), (-1, 5, 0, 1, 5), (2, 5, 0, 3, 7), (1, 6, 0, 1, 5)]),
  ((5, 7, 0), 4, [(-1, 0, 2, 4, 4), (-1, 0, 2, 6, 6), (-1, 0, 4, 6, 0), (-1, 1, 0, 4, 6), (1, 1, 0, 5, 7), (1, 1, 1, 4, 7), (1, 1, 1, 5, 6), (-1, 1, 4, 5, 3), (1, 2, 4, 5, 3), (1, 3, 0, 1, 3), (2, 3, 0, 2, 0), (-1, 4, 0, 1, 3), (-2, 4, 0, 2, 0), (1, 5, 0, 1, 3), (-1, 6, 0, 1, 3)]),
  ((5, 7, 1), 4, [(1, 0, 2, 4, 5), (1, 0, 2, 6, 7), (-1, 0, 4, 6, 1), (1, 1, 0, 4, 7), (1, 1, 0, 5, 6), (1, 1, 1, 4, 6), (-1, 1, 1, 5, 7), (-1, 1, 4, 5, 2), (1, 2, 4, 5, 2), (1, 3, 0, 1, 2), (2, 3, 0, 2, 1), (-1, 4, 0, 1, 2), (-2, 4, 0, 2, 1), (-1, 5, 0, 1, 2), (1, 6, 0, 1, 2)]),
  ((5, 7, 2), 4, [(-1, 0, 4, 6, 2), (-1, 1, 0, 4, 4), (1, 1, 0, 5, 5), (1, 1, 1, 4, 5), (1, 1, 1, 5, 4), (1, 1, 4, 5, 1), (1, 2, 0, 4, 4), (-1, 2, 0, 5, 5), (-1, 2, 4, 5, 1), (2, 3, 0, 2, 2), (-1, 3, 1, 2, 3), (-2, 4, 0, 2, 2), (1, 4, 1, 2, 3), (-1, 5, 1, 2, 3), (1, 6, 1, 2, 3)]),
  ((5, 7, 3), 4, [(-1, 0, 4, 6, 3), (-1, 1, 0, 4, 5), (-1, 1, 0, 5, 4), (1, 1, 4, 5, 0), (-1, 2, 4, 5, 0), (1, 3, 0, 2, 3), (-1, 4, 0, 2, 3), (1, 5, 0, 2, 3), (-1, 6, 0, 2, 3)]),
  ((5, 7, 4), 4, [(1, 0, 0, 2, 4), (-2, 0, 4, 6, 4), (1, 1, 0, 1, 7), (1, 1, 0, 4, 2), (1, 1, 0, 5, 3), (-1, 1, 1, 5, 2), (-1, 2, 0, 1, 7), (-1, 2, 0, 4, 2), (1, 2, 1, 4, 3), (1, 2, 1, 5, 2), (2, 3, 0, 2, 4), (1, 3, 0, 3, 5), (1, 3, 1, 2, 5), (-1, 4, 0, 2, 4), (1, 4, 0, 3, 5), (1, 5, 1, 2, 5), (-1, 6, 0, 2, 4)]),
  ((5, 7, 6), 4, [(1, 0, 0, 2, 6), (1, 0, 2, 4, 2), (-2, 0, 4, 6, 6), (1, 1, 0, 1, 5), (1, 1, 0, 4, 0), (-1, 1, 0, 5, 1), (-1, 1, 1, 4, 1), (-1, 1, 1, 5, 0), (-1, 2, 0, 1, 5), (-1, 2, 0, 4, 0), (-1, 2, 0, 5, 1), (1, 2, 1, 4, 1), (1, 2, 1, 5, 0), (2, 3, 0, 2, 6), (-1, 3, 0, 3, 7), (-1, 3, 1, 2, 7), (-2, 4, 0, 2, 6), (1, 4, 0, 3, 7), (-1, 4, 1, 2, 7), (1, 5, 0, 1, 5), (-2, 5, 0, 3, 7), (-1, 6, 0, 1, 5)]),
  ((6, 7, 0), 4, [(1, 0, 0, 4, 5), (1, 0, 0, 6, 7), (1, 0, 2, 4, 7), (-1, 0, 2, 6, 5), (-1, 0, 4, 6, 3), (1, 1, 1, 4, 4), (1, 1, 1, 5, 5), (1, 1, 4, 5, 0), (1, 2, 4, 5, 0), (-2, 3, 0, 1, 0), (1, 3, 0, 2, 3), (1, 4, 0, 2, 3), (2, 5, 0, 1, 0), (-1, 5, 0, 2, 3), (-1, 6, 0, 2, 3)]),
  ((6, 7, 1), 4, [(1, 0, 0, 4, 4), (-1, 0, 0, 6, 6), (-1, 0, 2, 4, 6), (-1, 0, 2, 6, 4), (-1, 0, 4, 6, 2), (1, 1, 4, 5, 1), (-1, 2, 0, 4, 4), (-1, 2, 0, 5, 5), (1, 2, 4, 5, 1), (-2, 3, 0, 1, 1), (1, 3, 1, 2, 3), (1, 4, 1, 2, 3), (2, 5, 0, 1, 1), (-1, 5, 1, 2, 3), (-1, 6, 1, 2, 3)]),
  ((6, 7, 2), 4, [(1, 0, 0, 4, 7), (-1, 0, 0, 6, 5), (1, 0, 4, 6, 1), (1, 1, 4, 5, 2), (1, 2, 4, 5, 2), (-1, 3, 0, 1, 2), (-1, 4, 0, 1, 2), (1, 5, 0, 1, 2), (1, 6, 0, 1, 2)]),
  ((6, 7, 3), 4, [(-1, 0, 0, 4, 6), (-1, 0, 0, 6, 4), (1, 0, 4, 6, 0), (1, 1, 4, 5, 3), (1, 2, 4, 5, 3), (-1, 3, 0, 1, 3), (-1, 4, 0, 1, 3), (1, 5, 0, 1, 3), (1, 6, 0, 1, 3)]),
  ((6, 7, 4), 4, [(1, 0, 0, 2, 7), (-1, 0, 0, 4, 1), (1, 0, 0, 6, 3), (1, 0, 2, 6, 1), (-1, 1, 0, 1, 4), (2, 1, 4, 5, 4), (1, 2, 0, 1, 4), (1, 2, 0, 4, 1), (-1, 2, 0, 5, 0), (-1, 2, 1, 4, 0), (-1, 2, 1, 5, 1), (-2, 3, 0, 1, 4), (1, 3, 0, 3, 6), (1, 3, 1, 2, 6), (1, 4, 0, 3, 6), (1, 4, 1, 2, 6), (1, 5, 0, 1, 4), (1, 6, 0, 1, 4)]),
  ((6, 7, 5), 4, [(-1, 0, 0, 2, 6), (-1, 0, 0, 4, 0), (1, 0, 0, 6, 2), (1, 0, 2, 6, 0), (-1, 1, 0, 1, 5), (2, 1, 4, 5, 5), (1, 2, 0, 1, 5), (1, 2, 0, 4, 0), (1, 2, 0, 5, 1), (1, 2, 1, 4, 1), (-1, 2, 1, 5, 0), (-2, 3, 0, 1, 5), (1, 3, 0, 3, 7), (1, 3, 1, 2, 7), (1, 4, 0, 3, 7), (1, 4, 1, 2, 7), (1, 5, 0, 1, 5), (1, 6, 0, 1, 5)])
]

private def offCerts : List ((Nat × Nat × Nat) × Int × List (Int × Nat × Nat × Nat × Nat)) :=
  offCerts_0 ++ offCerts_1 ++ offCerts_2 ++ offCerts_3 ++ offCerts_4 ++ offCerts_5 ++ offCerts_6

private def diagCerts_0 : List ((Nat × Nat × Nat) × Int × List (Int × Nat × Nat × Nat × Nat)) := [
  ((0, 2, 1), 4, [(-1, 0, 0, 4, 4), (-1, 0, 0, 6, 6), (-1, 0, 2, 4, 6), (1, 0, 2, 6, 4), (2, 0, 4, 6, 2), (1, 1, 0, 4, 4), (1, 1, 0, 5, 5), (1, 1, 1, 4, 5), (-1, 1, 1, 5, 4), (-2, 1, 4, 5, 1), (2, 3, 0, 1, 1), (-2, 3, 0, 2, 2), (-2, 4, 0, 2, 2), (2, 5, 0, 1, 1)]),
  ((0, 3, 1), 4, [(-1, 0, 0, 4, 4), (-1, 0, 0, 6, 6), (-1, 0, 2, 4, 6), (1, 0, 2, 6, 4), (2, 0, 4, 6, 2), (1, 2, 0, 4, 4), (1, 2, 0, 5, 5), (1, 2, 1, 4, 5), (-1, 2, 1, 5, 4), (-2, 2, 4, 5, 1), (2, 3, 0, 1, 1), (-2, 3, 0, 3, 3), (-2, 4, 0, 3, 3), (2, 5, 0, 1, 1)]),
  ((0, 4, 1), 4, [(-2, 0, 0, 4, 4), (-1, 0, 0, 6, 6), (-1, 0, 2, 4, 6), (1, 0, 4, 6, 2), (-1, 1, 0, 4, 4), (-1, 1, 1, 5, 4), (-1, 1, 4, 5, 1), (-1, 2, 0, 4, 4), (-1, 2, 1, 5, 4), (-1, 2, 4, 5, 1), (2, 3, 0, 1, 1), (2, 5, 0, 1, 1)]),
  ((0, 5, 1), 4, [(-1, 0, 0, 6, 6), (-1, 0, 2, 4, 6), (1, 0, 4, 6, 2), (-1, 1, 0, 5, 5), (1, 1, 1, 4, 5), (-1, 1, 4, 5, 1), (-1, 2, 0, 5, 5), (1, 2, 1, 4, 5), (-1, 2, 4, 5, 1), (2, 3, 0, 1, 1), (2, 5, 0, 1, 1)]),
  ((0, 6, 1), 4, [(-1, 0, 0, 4, 4), (-2, 0, 0, 6, 6), (1, 0, 2, 6, 4), (1, 0, 4, 6, 2), (1, 1, 0, 4, 4), (-1, 1, 1, 5, 4), (-1, 1, 4, 5, 1), (1, 2, 0, 5, 5), (1, 2, 1, 4, 5), (-1, 2, 4, 5, 1), (2, 3, 0, 1, 1), (2, 5, 0, 1, 1)]),
  ((0, 7, 1), 4, [(-1, 0, 0, 4, 4), (1, 0, 2, 6, 4), (1, 0, 4, 6, 2), (1, 1, 0, 5, 5), (1, 1, 1, 4, 5), (-1, 1, 4, 5, 1), (1, 2, 0, 4, 4), (-1, 2, 1, 5, 4), (-1, 2, 4, 5, 1), (2, 3, 0, 1, 1), (2, 5, 0, 1, 1)]),
  ((1, 2, 0), 4, [(1, 0, 0, 4, 5), (-1, 0, 0, 6, 7), (-1, 0, 2, 4, 7), (-1, 0, 2, 6, 5), (-2, 0, 4, 6, 3), (-1, 2, 0, 4, 5), (1, 2, 0, 5, 4), (1, 2, 1, 4, 4), (1, 2, 1, 5, 5), (2, 2, 4, 5, 0), (-2, 3, 0, 1, 0), (-2, 3, 1, 2, 2), (-2, 4, 1, 2, 2), (-2, 5, 0, 1, 0)]),
  ((1, 3, 0), 4, [(4, 0, 0, 2, 3), (1, 0, 0, 4, 5), (-1, 0, 0, 6, 7), (-1, 0, 2, 4, 7), (-1, 0, 2, 6, 5), (-2, 0, 4, 6, 3), (1, 1, 0, 4, 5), (-1, 1, 0, 5, 4), (-1, 1, 1, 4, 4), (-1, 1, 1, 5, 5), (-2, 1, 4, 5, 0), (-2, 2, 0, 4, 5), (2, 2, 0, 5, 4), (2, 2, 1, 4, 4), (2, 2, 1, 5, 5), (4, 2, 4, 5, 0), (-2, 3, 0, 1, 0), (-2, 3, 0, 2, 3), (-2, 3, 0, 3, 2), (-2, 3, 1, 2, 2), (-2, 4, 0, 2, 3), (-2, 4, 0, 3, 2), (-2, 4, 1, 2, 2), (-2, 5, 0, 1, 0)]),
  ((1, 4, 0), 4, [(-1, 0, 0, 6, 7), (-1, 0, 2, 4, 7), (-1, 0, 4, 6, 3), (1, 1, 0, 5, 4), (-1, 1, 1, 4, 4), (1, 1, 4, 5, 0), (1, 2, 0, 5, 4), (-1, 2, 1, 4, 4), (1, 2, 4, 5, 0), (-2, 3, 0, 1, 0), (-2, 5, 0, 1, 0)]),
  ((1, 5, 0), 4, [(2, 0, 0, 4, 5), (-1, 0, 0, 6, 7), (-1, 0, 2, 4, 7), (-1, 0, 4, 6, 3), (-1, 1, 0, 4, 5), (-1, 1, 1, 5, 5), (1, 1, 4, 5, 0), (-1, 2, 0, 4, 5), (-1, 2, 1, 5, 5), (1, 2, 4, 5, 0), (-2, 3, 0, 1, 0), (-2, 5, 0, 1, 0)]),
  ((1, 6, 0), 4, [(1, 0, 0, 4, 5), (-1, 0, 2, 6, 5), (-1, 0, 4, 6, 3), (1, 1, 0, 5, 4), (1, 1, 1, 4, 4), (1, 1, 4, 5, 0), (-1, 2, 0, 4, 5), (1, 2, 1, 5, 5), (1, 2, 4, 5, 0), (-2, 3, 0, 1, 0), (-2, 5, 0, 1, 0)]),
  ((1, 7, 0), 4, [(1, 0, 0, 4, 5), (-2, 0, 0, 6, 7), (-1, 0, 2, 6, 5), (-1, 0, 4, 6, 3), (-1, 1, 0, 4, 5), (1, 1, 1, 5, 5), (1, 1, 4, 5, 0), (1, 2, 0, 5, 4), (1, 2, 1, 4, 4), (1, 2, 4, 5, 0), (-2, 3, 0, 1, 0), (-2, 5, 0, 1, 0)]),
  ((2, 1, 0), 4, [(-2, 0, 2, 6, 6), (1, 1, 0, 4, 6), (1, 1, 0, 5, 7), (1, 1, 1, 4, 7), (-1, 1, 1, 5, 6), (2, 1, 4, 5, 3), (-3, 2, 0, 4, 6), (1, 2, 0, 5, 7), (1, 2, 1, 4, 7), (3, 2, 1, 5, 6), (-2, 2, 4, 5, 3), (2, 3, 0, 1, 3), (-2, 3, 0, 2, 0), (2, 3, 0, 3, 1), (4, 3, 1, 2, 1), (-2, 4, 0, 1, 3), (-2, 4, 0, 2, 0), (-2, 4, 0, 3, 1)]),
  ((2, 3, 0), 4, [(1, 0, 0, 4, 6), (-1, 0, 0, 6, 4), (-1, 0, 2, 4, 4), (-3, 0, 2, 6, 6), (-2, 0, 4, 6, 0), (-4, 1, 0, 1, 3), (1, 1, 0, 4, 6), (1, 1, 0, 5, 7), (1, 1, 1, 4, 7), (-1, 1, 1, 5, 6), (2, 1, 4, 5, 3), (-4, 2, 0, 4, 6), (2, 2, 1, 4, 7), (4, 2, 1, 5, 6), (-4, 2, 4, 5, 3), (4, 3, 0, 1, 3), (-2, 3, 0, 2, 0), (4, 3, 0, 3, 1), (4, 3, 1, 2, 1), (-2, 4, 0, 1, 3), (-2, 4, 0, 2, 0), (-2, 4, 0, 3, 1), (2, 5, 0, 1, 3), (2, 5, 0, 3, 1)]),
  ((2, 4, 0), 4, [(1, 0, 0, 6, 4), (-1, 0, 2, 4, 4), (1, 0, 4, 6, 0), (1, 1, 0, 5, 7), (1, 1, 1, 4, 7), (1, 1, 4, 5, 3), (-1, 2, 0, 5, 7), (-1, 2, 1, 4, 7), (-1, 2, 4, 5, 3), (-2, 3, 0, 2, 0), (-2, 4, 0, 2, 0)]),
  ((2, 5, 0), 4, [(1, 0, 0, 6, 4), (1, 0, 2, 4, 4), (1, 0, 4, 6, 0), (1, 1, 0, 4, 6), (-1, 1, 1, 5, 6), (1, 1, 4, 5, 3), (-1, 2, 0, 4, 6), (1, 2, 1, 5, 6), (-1, 2, 4, 5, 3), (-2, 3, 0, 2, 0), (-2, 4, 0, 2, 0)]),
  ((2, 6, 0), 4, [(-1, 0, 0, 4, 6), (-1, 0, 2, 6, 6), (1, 0, 4, 6, 0), (2, 1, 0, 4, 6), (1, 1, 0, 5, 7), (1, 1, 1, 4, 7), (1, 1, 4, 5, 3), (-1, 2, 0, 4, 6), (-1, 2, 1, 5, 6), (-1, 2, 4, 5, 3), (-2, 3, 0, 2, 0), (-2, 4, 0, 2, 0)]),
  ((2, 7, 0), 4, [(-1, 0, 0, 4, 6), (1, 0, 2, 6, 6), (1, 0, 4, 6, 0), (1, 1, 0, 4, 6), (2, 1, 0, 5, 7), (-1, 1, 1, 5, 6), (1, 1, 4, 5, 3), (-1, 2, 0, 5, 7), (1, 2, 1, 4, 7), (-1, 2, 4, 5, 3), (-2, 3, 0, 2, 0), (-2, 4, 0, 2, 0)]),
  ((3, 1, 0), 4, [(-4, 0, 0, 2, 1), (-2, 0, 2, 6, 7), (1, 1, 0, 4, 7), (-1, 1, 0, 5, 6), (-1, 1, 1, 4, 6), (-1, 1, 1, 5, 7), (-2, 1, 4, 5, 2), (-3, 2, 0, 4, 7), (-1, 2, 0, 5, 6), (-1, 2, 1, 4, 6), (3, 2, 1, 5, 7), (2, 2, 4, 5, 2), (-2, 3, 0, 1, 2), (2, 3, 0, 2, 1), (2, 3, 0, 3, 0), (4, 3, 1, 2, 0), (2, 4, 0, 1, 2), (2, 4, 0, 2, 1), (-2, 4, 0, 3, 0)]),
  ((3, 2, 0), 4, [(1, 0, 0, 4, 7), (1, 0, 0, 6, 5), (1, 0, 2, 4, 5), (-1, 0, 2, 6, 7), (2, 0, 4, 6, 1), (4, 1, 0, 1, 2), (-2, 1, 1, 5, 7), (-3, 2, 0, 4, 7), (-1, 2, 0, 5, 6), (-1, 2, 1, 4, 6), (3, 2, 1, 5, 7), (2, 2, 4, 5, 2), (-2, 3, 0, 1, 2), (2, 3, 0, 2, 1), (2, 3, 0, 3, 0), (4, 3, 1, 2, 0), (-2, 4, 0, 3, 0), (-2, 5, 0, 1, 2), (-2, 5, 0, 2, 1)]),
  ((3, 4, 0), 4, [(-1, 0, 0, 6, 5), (-1, 0, 2, 4, 5), (-1, 0, 4, 6, 1), (1, 1, 0, 5, 6), (1, 1, 1, 4, 6), (1, 1, 4, 5, 2), (-1, 2, 0, 5, 6), (-1, 2, 1, 4, 6), (-1, 2, 4, 5, 2), (-2, 3, 0, 3, 0), (-2, 4, 0, 3, 0)]),
  ((3, 5, 0), 4, [(-1, 0, 0, 6, 5), (1, 0, 2, 4, 5), (-1, 0, 4, 6, 1), (-1, 1, 0, 4, 7), (1, 1, 1, 5, 7), (1, 1, 4, 5, 2), (1, 2, 0, 4, 7), (-1, 2, 1, 5, 7), (-1, 2, 4, 5, 2), (-2, 3, 0, 3, 0), (-2, 4, 0, 3, 0)]),
  ((3, 6, 0), 4, [(-1, 0, 0, 4, 7), (1, 0, 2, 6, 7), (-1, 0, 4, 6, 1), (1, 1, 0, 5, 6), (-1, 1, 1, 4, 6), (1, 1, 4, 5, 2), (1, 2, 0, 4, 7), (-2, 2, 0, 5, 6), (-1, 2, 1, 5, 7), (-1, 2, 4, 5, 2), (-2, 3, 0, 3, 0), (-2, 4, 0, 3, 0)]),
  ((3, 7, 0), 4, [(-1, 0, 0, 4, 7), (-1, 0, 2, 6, 7), (-1, 0, 4, 6, 1), (-1, 1, 0, 4, 7), (-1, 1, 1, 5, 7), (1, 1, 4, 5, 2), (2, 2, 0, 4, 7), (-1, 2, 0, 5, 6), (-1, 2, 1, 4, 6), (-1, 2, 4, 5, 2), (-2, 3, 0, 3, 0), (-2, 4, 0, 3, 0)])
]

private def diagCerts_1 : List ((Nat × Nat × Nat) × Int × List (Int × Nat × Nat × Nat × Nat)) := [
  ((4, 1, 0), 4, [(-2, 0, 0, 4, 0), (-1, 1, 0, 4, 0), (-1, 1, 0, 5, 1), (1, 1, 1, 4, 1), (-1, 1, 1, 5, 0), (-1, 2, 0, 4, 0), (-1, 2, 0, 5, 1), (1, 2, 1, 4, 1), (-1, 2, 1, 5, 0)]),
  ((4, 2, 0), 4, [(-1, 0, 0, 4, 0), (-1, 0, 0, 6, 2), (1, 0, 2, 4, 2), (-1, 0, 2, 6, 0), (-2, 1, 0, 4, 0), (-1, 2, 0, 4, 0), (-1, 2, 0, 5, 1), (-1, 2, 1, 4, 1), (-1, 2, 1, 5, 0)]),
  ((4, 3, 0), 4, [(-1, 0, 0, 4, 0), (-1, 0, 0, 6, 2), (-1, 0, 2, 4, 2), (-1, 0, 2, 6, 0), (-1, 1, 0, 4, 0), (-1, 1, 0, 5, 1), (-1, 1, 1, 4, 1), (-1, 1, 1, 5, 0), (-2, 2, 0, 4, 0)]),
  ((4, 5, 0), 4, [(1, 0, 0, 2, 6), (-2, 0, 0, 4, 0), (1, 0, 0, 6, 2), (1, 0, 2, 4, 2), (1, 1, 0, 1, 5), (-1, 1, 0, 4, 0), (-1, 1, 1, 5, 0), (-2, 1, 4, 5, 5), (-1, 2, 0, 1, 5), (-1, 2, 0, 4, 0), (-2, 2, 0, 5, 1), (-1, 2, 1, 5, 0), (-2, 3, 0, 1, 5), (-2, 4, 1, 2, 7), (2, 5, 0, 1, 5), (-2, 5, 0, 3, 7)]),
  ((4, 6, 0), 4, [(1, 0, 0, 2, 6), (-1, 0, 0, 4, 0), (-1, 0, 2, 6, 0), (-2, 0, 4, 6, 6), (1, 1, 0, 1, 5), (-2, 1, 0, 4, 0), (1, 1, 0, 5, 1), (1, 1, 1, 4, 1), (-1, 2, 0, 1, 5), (-1, 2, 0, 4, 0), (-2, 2, 0, 5, 1), (-2, 2, 1, 4, 1), (-1, 2, 1, 5, 0), (-2, 3, 0, 2, 6), (2, 4, 0, 2, 6), (-2, 4, 0, 3, 7), (-2, 4, 1, 2, 7)]),
  ((4, 7, 0), 4, [(1, 0, 0, 2, 6), (-1, 0, 0, 4, 0), (-1, 0, 2, 6, 0), (1, 1, 0, 1, 5), (-1, 1, 0, 4, 0), (-1, 1, 1, 5, 0), (-1, 2, 0, 1, 5), (-2, 2, 0, 4, 0), (-1, 2, 0, 5, 1), (-1, 2, 1, 4, 1), (-2, 3, 0, 3, 7), (-2, 4, 1, 2, 7)]),
  ((5, 1, 0), 4, [(-2, 0, 0, 4, 1), (1, 1, 0, 4, 1), (-1, 1, 0, 5, 0), (1, 1, 1, 4, 0), (1, 1, 1, 5, 1), (1, 2, 0, 4, 1), (-1, 2, 0, 5, 0), (1, 2, 1, 4, 0), (1, 2, 1, 5, 1)]),
  ((5, 2, 0), 4, [(-1, 0, 0, 4, 1), (1, 0, 0, 6, 3), (1, 0, 2, 4, 3), (1, 0, 2, 6, 1), (-2, 1, 0, 5, 0), (1, 2, 0, 4, 1), (-1, 2, 0, 5, 0), (1, 2, 1, 4, 0), (-1, 2, 1, 5, 1)]),
  ((5, 3, 0), 4, [(-1, 0, 0, 4, 1), (1, 0, 0, 6, 3), (-1, 0, 2, 4, 3), (1, 0, 2, 6, 1), (1, 1, 0, 4, 1), (-1, 1, 0, 5, 0), (1, 1, 1, 4, 0), (-1, 1, 1, 5, 1), (-2, 2, 0, 5, 0)]),
  ((5, 4, 0), 4, [(1, 0, 0, 2, 7), (-1, 0, 0, 6, 3), (-1, 0, 2, 4, 3), (-1, 1, 0, 1, 4), (-1, 1, 0, 5, 0), (1, 1, 1, 4, 0), (2, 1, 1, 5, 1), (2, 1, 4, 5, 4), (1, 2, 0, 1, 4), (2, 2, 0, 4, 1), (-1, 2, 0, 5, 0), (1, 2, 1, 4, 0), (-2, 2, 1, 5, 1), (2, 3, 0, 1, 4), (2, 3, 0, 2, 7), (2, 3, 0, 3, 6), (2, 3, 1, 2, 6), (-2, 5, 0, 1, 4), (-2, 5, 0, 2, 7)]),
  ((5, 6, 0), 4, [(1, 0, 0, 2, 7), (-1, 0, 0, 4, 1), (1, 0, 2, 6, 1), (-1, 1, 0, 1, 4), (-1, 1, 0, 5, 0), (1, 1, 1, 4, 0), (1, 2, 0, 1, 4), (1, 2, 0, 4, 1), (-2, 2, 0, 5, 0), (-1, 2, 1, 5, 1), (2, 3, 1, 2, 6), (2, 4, 0, 3, 6)]),
  ((5, 7, 0), 4, [(1, 0, 0, 2, 7), (-1, 0, 0, 4, 1), (1, 0, 2, 6, 1), (-2, 0, 4, 6, 7), (-1, 1, 0, 1, 4), (-1, 1, 0, 4, 1), (-2, 1, 0, 5, 0), (1, 1, 1, 5, 1), (1, 2, 0, 1, 4), (2, 2, 0, 4, 1), (-1, 2, 0, 5, 0), (1, 2, 1, 4, 0), (-2, 2, 1, 5, 1), (2, 3, 0, 2, 7), (2, 3, 0, 3, 6), (2, 3, 1, 2, 6), (-2, 4, 0, 2, 7)]),
  ((6, 1, 0), 4, [(-2, 0, 0, 6, 0), (-1, 1, 0, 4, 2), (-1, 1, 0, 5, 3), (-1, 1, 1, 4, 3), (1, 1, 1, 5, 2), (1, 2, 0, 4, 2), (1, 2, 0, 5, 3), (1, 2, 1, 4, 3), (-1, 2, 1, 5, 2)]),
  ((6, 2, 0), 4, [(1, 0, 0, 4, 2), (-1, 0, 0, 6, 0), (1, 0, 2, 4, 0), (1, 0, 2, 6, 2), (-2, 1, 0, 4, 2), (1, 2, 0, 4, 2), (1, 2, 0, 5, 3), (1, 2, 1, 4, 3), (1, 2, 1, 5, 2)]),
  ((6, 3, 0), 4, [(1, 0, 0, 4, 2), (-1, 0, 0, 6, 0), (1, 0, 2, 4, 0), (-1, 0, 2, 6, 2), (-1, 1, 0, 4, 2), (-1, 1, 0, 5, 3), (1, 1, 1, 4, 3), (1, 1, 1, 5, 2), (2, 2, 0, 5, 3)]),
  ((6, 4, 0), 4, [(-1, 0, 0, 2, 4), (-1, 0, 0, 6, 0), (1, 0, 2, 4, 0), (2, 0, 2, 6, 2), (2, 0, 4, 6, 4), (-1, 1, 0, 1, 7), (1, 1, 0, 5, 3), (1, 1, 1, 4, 3), (1, 2, 0, 1, 7), (2, 2, 0, 4, 2), (1, 2, 0, 5, 3), (1, 2, 1, 4, 3), (-2, 2, 1, 5, 2), (-2, 3, 0, 1, 7), (2, 3, 0, 2, 4), (-2, 3, 0, 3, 5), (-2, 3, 1, 2, 5), (2, 4, 0, 1, 7), (-2, 4, 0, 2, 4)]),
  ((6, 5, 0), 4, [(-1, 0, 0, 2, 4), (-1, 0, 0, 6, 0), (1, 0, 2, 4, 0), (-1, 1, 0, 1, 7), (-1, 1, 0, 4, 2), (1, 1, 1, 5, 2), (1, 2, 0, 1, 7), (1, 2, 0, 4, 2), (-1, 2, 1, 5, 2), (-2, 3, 1, 2, 5), (-2, 4, 0, 3, 5)]),
  ((6, 7, 0), 4, [(-1, 0, 0, 2, 4), (-1, 0, 0, 4, 2), (-2, 0, 0, 6, 0), (1, 0, 2, 6, 2), (-1, 1, 0, 1, 7), (-1, 1, 0, 4, 2), (1, 1, 1, 5, 2), (2, 1, 4, 5, 7), (1, 2, 0, 1, 7), (2, 2, 0, 4, 2), (1, 2, 0, 5, 3), (1, 2, 1, 4, 3), (-2, 2, 1, 5, 2), (-2, 3, 0, 1, 7), (-2, 3, 0, 3, 5), (-2, 3, 1, 2, 5), (2, 5, 0, 1, 7)]),
  ((7, 1, 0), 4, [(2, 0, 0, 6, 1), (1, 1, 0, 4, 3), (-1, 1, 0, 5, 2), (-1, 1, 1, 4, 2), (-1, 1, 1, 5, 3), (-1, 2, 0, 4, 3), (1, 2, 0, 5, 2), (1, 2, 1, 4, 2), (1, 2, 1, 5, 3)]),
  ((7, 2, 0), 4, [(1, 0, 0, 4, 3), (1, 0, 0, 6, 1), (1, 0, 2, 4, 1), (-1, 0, 2, 6, 3), (-2, 1, 0, 5, 2), (-1, 2, 0, 4, 3), (1, 2, 0, 5, 2), (-1, 2, 1, 4, 2), (1, 2, 1, 5, 3)]),
  ((7, 3, 0), 4, [(1, 0, 0, 4, 3), (1, 0, 0, 6, 1), (1, 0, 2, 4, 1), (1, 0, 2, 6, 3), (1, 1, 0, 4, 3), (-1, 1, 0, 5, 2), (-1, 1, 1, 4, 2), (1, 1, 1, 5, 3), (-2, 2, 0, 4, 3)]),
  ((7, 4, 0), 4, [(-1, 0, 0, 2, 5), (1, 0, 0, 6, 1), (1, 0, 2, 4, 1), (2, 0, 2, 6, 3), (1, 1, 0, 1, 6), (-1, 1, 0, 5, 2), (-1, 1, 1, 4, 2), (-1, 2, 0, 1, 6), (2, 2, 0, 4, 3), (-1, 2, 0, 5, 2), (-1, 2, 1, 4, 2), (-2, 2, 1, 5, 3), (2, 3, 0, 1, 6), (4, 3, 0, 3, 4), (2, 3, 1, 2, 4), (-2, 4, 0, 1, 6), (-2, 4, 0, 3, 4)]),
  ((7, 5, 0), 4, [(-1, 0, 0, 2, 5), (1, 0, 0, 6, 1), (1, 0, 2, 4, 1), (2, 0, 4, 6, 5), (1, 1, 0, 1, 6), (-1, 1, 0, 4, 3), (1, 1, 1, 5, 3), (-1, 2, 0, 1, 6), (1, 2, 0, 4, 3), (-1, 2, 1, 5, 3), (-2, 3, 0, 2, 5), (2, 3, 0, 3, 4), (2, 3, 1, 2, 4), (2, 4, 0, 2, 5)]),
  ((7, 6, 0), 4, [(-1, 0, 0, 2, 5), (-1, 0, 0, 4, 3), (1, 0, 2, 6, 3), (1, 1, 0, 1, 6), (-1, 1, 0, 5, 2), (-1, 1, 1, 4, 2), (-2, 1, 4, 5, 6), (-1, 2, 0, 1, 6), (1, 2, 0, 4, 3), (-1, 2, 1, 5, 3), (2, 3, 0, 1, 6), (2, 3, 0, 3, 4), (2, 3, 1, 2, 4), (-2, 5, 0, 1, 6)])
]

private def diagCerts : List ((Nat × Nat × Nat) × Int × List (Int × Nat × Nat × Nat × Nat)) :=
  diagCerts_0 ++ diagCerts_1


private def checkOffEntry
    (entry : (Nat × Nat × Nat) × Int × List (Int × Nat × Nat × Nat × Nat)) : Bool :=
  let ((a, b, c), d, cert) := entry
  if ha : a < 8 then
    if hb : b < 8 then
      if hc : c < 8 then
        let vs := varOf ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
        decide (d > 0) && checkCert [(vs.1, d * vs.2)] cert
      else false
    else false
  else false

private def checkDiagEntry
    (entry : (Nat × Nat × Nat) × Int × List (Int × Nat × Nat × Nat × Nat)) : Bool :=
  let ((a, b, b0), d, cert) := entry
  if ha : a < 8 then
    if hb : b < 8 then
      if hb0 : b0 < 8 then
        let vs1 := varOf ⟨a, ha⟩ ⟨b, hb⟩ ⟨b, hb⟩
        let vs0 := varOf ⟨a, ha⟩ ⟨b0, hb0⟩ ⟨b0, hb0⟩
        decide (d > 0) && checkCert [(vs1.1, d * vs1.2), (vs0.1, -(d * vs0.2))] cert
      else false
    else false
  else false

private theorem offCerts_0_valid : offCerts_0.all checkOffEntry = true := by decide
private theorem offCerts_1_valid : offCerts_1.all checkOffEntry = true := by decide
private theorem offCerts_2_valid : offCerts_2.all checkOffEntry = true := by decide
private theorem offCerts_3_valid : offCerts_3.all checkOffEntry = true := by decide
private theorem offCerts_4_valid : offCerts_4.all checkOffEntry = true := by decide
private theorem offCerts_5_valid : offCerts_5.all checkOffEntry = true := by decide
private theorem offCerts_6_valid : offCerts_6.all checkOffEntry = true := by decide

private theorem offCerts_all_valid : offCerts.all checkOffEntry = true := by
  simp only [offCerts, List.all_append, offCerts_0_valid, offCerts_1_valid, offCerts_2_valid,
    offCerts_3_valid, offCerts_4_valid, offCerts_5_valid, offCerts_6_valid, Bool.and_self]

private theorem diagCerts_all_valid : diagCerts.all checkDiagEntry = true := by decide

private theorem offCerts_complete :
    ∀ a b c : Fin 8, a.1 < b.1 → c ≠ a → c ≠ b →
      ∃ d cert, ((a.1, b.1, c.1), d, cert) ∈ offCerts := by
  have hbool : (List.finRange 8).all (fun a =>
      (List.finRange 8).all (fun b =>
        (List.finRange 8).all (fun c =>
          !(decide (a.1 < b.1) && decide (c ≠ a) && decide (c ≠ b)) ||
          offCerts.any (fun e => e.1 == (a.1, b.1, c.1))))) = true := by decide
  intro a b c hab hca hcb
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hbool
  have h1 := hbool a (List.mem_finRange a) b (List.mem_finRange b) c (List.mem_finRange c)
  rcases h1 with hfalse | ⟨⟨key, d, cert⟩, hmem, heq⟩
  · exfalso
    have ht : (decide (a.1 < b.1) && decide (c ≠ a) && decide (c ≠ b)) = true := by
      simp [hab, hca, hcb]
    rw [ht] at hfalse
    exact Bool.false_ne_true hfalse.symm
  · dsimp only at heq
    rw [heq] at hmem
    exact ⟨d, cert, hmem⟩

private def diagRef (a : Fin 8) : Fin 8 :=
  if a = 0 then 1 else 0

private theorem diagCerts_complete :
    ∀ a b : Fin 8, b ≠ a → b ≠ diagRef a →
      ∃ d cert, ((a.1, b.1, (diagRef a).1), d, cert) ∈ diagCerts := by
  have hbool : (List.finRange 8).all (fun a =>
      (List.finRange 8).all (fun b =>
        !(decide (b ≠ a) && decide (b ≠ diagRef a)) ||
        diagCerts.any (fun e => e.1 == (a.1, b.1, (diagRef a).1)))) = true := by decide
  intro a b hba hbr
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hbool
  have h1 := hbool a (List.mem_finRange a) b (List.mem_finRange b)
  rcases h1 with hfalse | ⟨⟨key, d, cert⟩, hmem, heq⟩
  · exfalso
    have ht : (decide (b ≠ a) && decide (b ≠ diagRef a)) = true := by
      simp [hba, hbr]
    rw [ht] at hfalse
    exact Bool.false_ne_true hfalse.symm
  · dsimp only at heq
    rw [heq] at hmem
    exact ⟨d, cert, hmem⟩

private theorem oct_nij_off_zero (B : SkewBilinear 8)
    (hN : ∀ i : Fin 7, ∀ x y, vecNijenhuis B.br (octL i) x y = vecZero)
    (a b c : Fin 8) (hab : a.1 < b.1) (hca : c ≠ a) (hcb : c ≠ b) :
    B.br (stdBasis a) (stdBasis b) c = 0 := by
  rcases offCerts_complete a b c hab hca hcb with ⟨d, cert, hmem⟩
  have hvalid := (List.all_eq_true.mp offCerts_all_valid) ((a.1, b.1, c.1), d, cert) hmem
  simp only [checkOffEntry, a.2, b.2, c.2, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  have h0 := checkCert_sound B hN _ cert hvalid.2
  simp only [evalTermList, Int.add_zero] at h0
  rw [Int.mul_assoc, evalVar_varOf] at h0
  have hd : d ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp h0 with h1 | h2
  · exact absurd h1 hd
  · exact h2

private theorem oct_nij_diag_eq (B : SkewBilinear 8)
    (hN : ∀ i : Fin 7, ∀ x y, vecNijenhuis B.br (octL i) x y = vecZero)
    (a b : Fin 8) (hba : b ≠ a) :
    B.br (stdBasis a) (stdBasis b) b = B.br (stdBasis a) (stdBasis (diagRef a)) (diagRef a) := by
  by_cases hbr : b = diagRef a
  · rw [hbr]
  · rcases diagCerts_complete a b hba hbr with ⟨d, cert, hmem⟩
    have hvalid := (List.all_eq_true.mp diagCerts_all_valid) ((a.1, b.1, (diagRef a).1), d, cert) hmem
    simp only [checkDiagEntry, a.2, b.2, (diagRef a).2, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, Fin.eta] at hvalid
    have h0 := checkCert_sound B hN _ cert hvalid.2
    simp only [evalTermList, Int.add_zero, Int.neg_mul] at h0
    rw [Int.mul_assoc, Int.mul_assoc, evalVar_varOf, evalVar_varOf] at h0
    have hsub : d * (B.br (stdBasis a) (stdBasis b) b -
        B.br (stdBasis a) (stdBasis (diagRef a)) (diagRef a)) = 0 := by
      rw [Int.mul_sub]; omega
    have hd : d ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp hsub with h1 | h2
    · exact absurd h1 hd
    · omega

private theorem part2c_classification (B : SkewBilinear 8) :
    (∀ i : Fin 7, ∀ x y, vecNijenhuis B.br (octL i) x y = vecZero) ↔
    (∃ α : Fin 8 → Int, ∀ x y, B.br x y = affineBracket α x y) := by
  constructor
  · intro hN
    let α : Fin 8 → Int := fun a => B.br (stdBasis a) (stdBasis (diagRef a)) (diagRef a)
    refine ⟨α, ?_⟩
    apply bilinear_eq_of_basis B.br (affineBracket α)
      B.add_left B.smul_left B.add_right B.smul_right
      (affineBracket_add_left α) (affineBracket_smul_left α)
      (affineBracket_add_right α) (affineBracket_smul_right α)
    intro a b
    funext c
    simp only [affineBracket, vecSub, vecSmul, vecDot_stdBasis, stdBasis]
    by_cases hab : a = b
    · subst hab
      rw [B.self]
      simp [vecZero]
    · by_cases hca : c = a
      · subst hca
        have hanti := congrFun (skew_anticomm B (stdBasis b) (stdBasis c)) c
        simp only [vecNeg] at hanti
        have hdiag := oct_nij_diag_eq B hN b c hab
        simp only [hab, ↓reduceIte, Int.mul_zero, Int.mul_one, Int.zero_sub]
        dsimp only [α]
        omega
      · by_cases hcb : c = b
        · subst hcb
          have hdiag := oct_nij_diag_eq B hN a c (Ne.symm hab)
          simp only [hca, ↓reduceIte, Int.mul_one, Int.mul_zero, Int.sub_zero]
          exact hdiag
        · simp only [hca, hcb, ↓reduceIte, Int.mul_zero, Int.sub_self]
          by_cases hlt : a.1 < b.1
          · exact oct_nij_off_zero B hN a b c hlt hca hcb
          · have hgt : b.1 < a.1 := by
              have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
              omega
            have hanti := congrFun (skew_anticomm B (stdBasis b) (stdBasis a)) c
            simp only [vecNeg] at hanti
            have h0 := oct_nij_off_zero B hN b a c hgt hcb hca
            omega
  · rintro ⟨α, hα⟩ i x y
    have heq : vecNijenhuis B.br (octL i) x y = vecNijenhuis (affineBracket α) (octL i) x y := by
      simp only [vecNijenhuis, hα]
    rw [heq]
    exact affineBracket_nijenhuis_zero α i x y

private theorem adTrace_affineBracket (α : Fin 8 → Int) (a : Fin 8) :
    adTrace (affineBracket α) (stdBasis a) = 7 * α a := by
  simp only [adTrace, affineBracket, vecSub, vecSmul, vecDot_stdBasis, stdBasis, ↓reduceIte, Int.mul_one]
  have hterm : ∀ k : Fin 8,
      α a - α k * (if k = a then 1 else 0) =
      α a - (if k = a then α k else 0) := by
    intro k
    by_cases hka : k = a <;> simp [hka]
  rw [finSum_congr hterm, finSum_sub, finSum_ite_eq a α]
  have h8 : finSum (fun _ : Fin 8 => α a) = 8 * α a := by
    simp only [finSum]; omega
  rw [h8]
  omega

private theorem part2d_affine_and_unimodular :
    (∀ α x y z,
      vecAdd (vecAdd (affineBracket α (affineBracket α x y) z)
        (affineBracket α (affineBracket α y z) x))
        (affineBracket α (affineBracket α z x) y) = vecZero) ∧
    (∃ x y, affineBracket (stdBasis 0) x y ≠ vecZero) ∧
    (∀ B : SkewBilinear 8,
      (∀ i : Fin 7, ∀ x y, vecNijenhuis B.br (octL i) x y = vecZero) →
      (∀ x, adTrace B.br x = 0) →
      ∀ x y, B.br x y = vecZero) := by
  refine ⟨affineBracket_jacobi, ?_, ?_⟩
  · refine ⟨stdBasis 0, stdBasis 1, fun h => ?_⟩
    have h1 := congrFun h 1
    exact absurd h1 (by decide)
  · intro B hN htr x y
    rcases (part2c_classification B).mp hN with ⟨α, hα⟩
    have hα0 : ∀ a : Fin 8, α a = 0 := by
      intro a
      have h0 := htr (stdBasis a)
      have htr_eq : adTrace B.br (stdBasis a) = adTrace (affineBracket α) (stdBasis a) := by
        simp only [adTrace, hα]
      rw [htr_eq, adTrace_affineBracket] at h0
      omega
    rw [hα x y]
    funext k
    have hd1 : vecDot α x = 0 := by
      simp only [vecDot]
      rw [finSum_congr (g := fun _ => 0) (fun j => by rw [hα0 j, Int.zero_mul])]
      exact finSum_zero
    have hd2 : vecDot α y = 0 := by
      simp only [vecDot]
      rw [finSum_congr (g := fun _ => 0) (fun j => by rw [hα0 j, Int.zero_mul])]
      exact finSum_zero
    simp [affineBracket, vecSub, vecSmul, hd1, hd2, vecZero]

/-!
## Section 6: Part 3 — Malcev algebra Im(O) and derivation Lie algebra Der(O)
-/

private theorem imOctEmbed_add (x y : Fin 7 → Int) :
    imOctEmbed (vecAdd x y) = vecAdd (imOctEmbed x) (imOctEmbed y) := by
  funext k; match k with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

private theorem imOctEmbed_smul (c : Int) (x : Fin 7 → Int) :
    imOctEmbed (vecSmul c x) = vecSmul c (imOctEmbed x) := by
  funext k; match k with
  | ⟨0, _⟩ => simp [imOctEmbed, vecSmul]
  | ⟨_ + 1, _⟩ => rfl

private theorem imOctComm_add_left (x1 x2 y : Fin 7 → Int) :
    imOctComm (vecAdd x1 x2) y = vecAdd (imOctComm x1 y) (imOctComm x2 y) := by
  funext k
  simp only [imOctComm, imOctProj, octComm, imOctEmbed_add, octMul_add_left, octMul_add_right,
    vecAdd, vecSub]
  omega

private theorem imOctComm_add_right (x y1 y2 : Fin 7 → Int) :
    imOctComm x (vecAdd y1 y2) = vecAdd (imOctComm x y1) (imOctComm x y2) := by
  funext k
  simp only [imOctComm, imOctProj, octComm, imOctEmbed_add, octMul_add_left, octMul_add_right,
    vecAdd, vecSub]
  omega

private theorem imOctComm_smul_left (c : Int) (x y : Fin 7 → Int) :
    imOctComm (vecSmul c x) y = vecSmul c (imOctComm x y) := by
  funext k
  simp only [imOctComm, imOctProj, octComm, imOctEmbed_smul, octMul_smul_left, octMul_smul_right,
    vecSmul, vecSub]
  rw [Int.mul_sub]

private theorem imOctComm_smul_right (c : Int) (x y : Fin 7 → Int) :
    imOctComm x (vecSmul c y) = vecSmul c (imOctComm x y) := by
  funext k
  simp only [imOctComm, imOctProj, octComm, imOctEmbed_smul, octMul_smul_left, octMul_smul_right,
    vecSmul, vecSub]
  rw [Int.mul_sub]

private theorem imOctJacobi_add1 (x1 x2 y z : Fin 7 → Int) :
    imOctJacobi (vecAdd x1 x2) y z = vecAdd (imOctJacobi x1 y z) (imOctJacobi x2 y z) := by
  simp only [imOctJacobi, imOctComm_add_left, imOctComm_add_right]
  funext k; simp only [vecAdd]; omega

private theorem imOctJacobi_add2 (x y1 y2 z : Fin 7 → Int) :
    imOctJacobi x (vecAdd y1 y2) z = vecAdd (imOctJacobi x y1 z) (imOctJacobi x y2 z) := by
  simp only [imOctJacobi, imOctComm_add_left, imOctComm_add_right]
  funext k; simp only [vecAdd]; omega

private theorem imOctJacobi_add3 (x y z1 z2 : Fin 7 → Int) :
    imOctJacobi x y (vecAdd z1 z2) = vecAdd (imOctJacobi x y z1) (imOctJacobi x y z2) := by
  simp only [imOctJacobi, imOctComm_add_left, imOctComm_add_right]
  funext k; simp only [vecAdd]; omega

private theorem imOctJacobi_smul1 (c : Int) (x y z : Fin 7 → Int) :
    imOctJacobi (vecSmul c x) y z = vecSmul c (imOctJacobi x y z) := by
  simp only [imOctJacobi, imOctComm_smul_left, imOctComm_smul_right]
  funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add, Int.mul_add]

private theorem imOctJacobi_smul2 (c : Int) (x y z : Fin 7 → Int) :
    imOctJacobi x (vecSmul c y) z = vecSmul c (imOctJacobi x y z) := by
  simp only [imOctJacobi, imOctComm_smul_left, imOctComm_smul_right]
  funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add, Int.mul_add]

private theorem imOctJacobi_smul3 (c : Int) (x y z : Fin 7 → Int) :
    imOctJacobi x y (vecSmul c z) = vecSmul c (imOctJacobi x y z) := by
  simp only [imOctJacobi, imOctComm_smul_left, imOctComm_smul_right]
  funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add, Int.mul_add]

private def imOctBasisComm (a b : Fin 7) : Int × Fin 7 :=
  let r := octBasisMul ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩ ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩
  match r.2 with
  | ⟨0, _⟩ => (0, 0)
  | ⟨m + 1, hm⟩ => (2 * r.1, ⟨m, Nat.lt_of_succ_lt_succ hm⟩)

private theorem imOctComm_stdBasis (a b : Fin 7) :
    imOctComm (stdBasis a) (stdBasis b) =
      vecSmul (imOctBasisComm a b).1 (stdBasis (imOctBasisComm a b).2) := by
  funext k; revert a b k; decide

private theorem imOctJacobi_stdBasis (a b c : Fin 7) :
    imOctJacobi (stdBasis a) (stdBasis b) (stdBasis c) =
      let r1 := imOctBasisComm a b
      let r1' := imOctBasisComm r1.2 c
      let r2 := imOctBasisComm b c
      let r2' := imOctBasisComm r2.2 a
      let r3 := imOctBasisComm c a
      let r3' := imOctBasisComm r3.2 b
      vecAdd (vecAdd (vecSmul (r1.1 * r1'.1) (stdBasis r1'.2))
        (vecSmul (r2.1 * r2'.1) (stdBasis r2'.2)))
        (vecSmul (r3.1 * r3'.1) (stdBasis r3'.2)) := by
  simp only [imOctJacobi, imOctComm_stdBasis, imOctComm_smul_left]
  funext k; simp only [vecAdd, vecSmul, Int.mul_assoc]

private def malcevHalf (a b c d : Fin 7) (r : Fin 7) : Int :=
  let s := imOctBasisComm b d
  let r1 := imOctBasisComm a c
  let r1' := imOctBasisComm r1.2 s.2
  let r2 := imOctBasisComm c s.2
  let r2' := imOctBasisComm r2.2 a
  let r3 := imOctBasisComm s.2 a
  let r3' := imOctBasisComm r3.2 c
  let lhs := s.1 * (
    (if r = r1'.2 then r1.1 * r1'.1 else 0) +
    (if r = r2'.2 then r2.1 * r2'.1 else 0) +
    (if r = r3'.2 then r3.1 * r3'.1 else 0))
  let t1 := imOctBasisComm a c
  let t1' := imOctBasisComm t1.2 d
  let u1 := imOctBasisComm t1'.2 b
  let t2 := imOctBasisComm c d
  let t2' := imOctBasisComm t2.2 a
  let u2 := imOctBasisComm t2'.2 b
  let t3 := imOctBasisComm d a
  let t3' := imOctBasisComm t3.2 c
  let u3 := imOctBasisComm t3'.2 b
  let rhs :=
    (t1.1 * t1'.1) * (if r = u1.2 then u1.1 else 0) +
    (t2.1 * t2'.1) * (if r = u2.2 then u2.1 else 0) +
    (t3.1 * t3'.1) * (if r = u3.2 then u3.1 else 0)
  lhs - rhs

private def malcevBasisTerm (a b c d : Fin 7) (r : Fin 7) : Int :=
  malcevHalf a b c d r + malcevHalf b a c d r

private def malcevHalfVec (a b c d : Fin 7) : Fin 7 → Int :=
  let s := imOctBasisComm b d
  let r1 := imOctBasisComm a c
  let r1' := imOctBasisComm r1.2 s.2
  let r2 := imOctBasisComm c s.2
  let r2' := imOctBasisComm r2.2 a
  let r3 := imOctBasisComm s.2 a
  let r3' := imOctBasisComm r3.2 c
  let t1 := imOctBasisComm a c
  let t1' := imOctBasisComm t1.2 d
  let u1 := imOctBasisComm t1'.2 b
  let t2 := imOctBasisComm c d
  let t2' := imOctBasisComm t2.2 a
  let u2 := imOctBasisComm t2'.2 b
  let t3 := imOctBasisComm d a
  let t3' := imOctBasisComm t3.2 c
  let u3 := imOctBasisComm t3'.2 b
  fun r =>
    s.1 * (
      (if r = r1'.2 then r1.1 * r1'.1 else 0) +
      (if r = r2'.2 then r2.1 * r2'.1 else 0) +
      (if r = r3'.2 then r3.1 * r3'.1 else 0)) -
    ((t1.1 * t1'.1) * (if r = u1.2 then u1.1 else 0) +
     (t2.1 * t2'.1) * (if r = u2.2 then u2.1 else 0) +
     (t3.1 * t3'.1) * (if r = u3.2 then u3.1 else 0))

private theorem malcevHalfVec_eq (a b c d r : Fin 7) :
    malcevHalfVec a b c d r = malcevHalf a b c d r := rfl

private def malcevCheckPair (a b : Fin 7) : Bool :=
  (List.finRange 7).all fun c =>
    (List.finRange 7).all fun d =>
      let v1 := malcevHalfVec a b c d
      let v2 := malcevHalfVec b a c d
      (List.finRange 7).all fun r => decide (v1 r + v2 r = 0)

private def malcevCheckRow (a : Fin 7) : Bool :=
  (List.finRange 7).all fun b => !(decide (a.1 ≤ b.1)) || malcevCheckPair a b

private theorem malcevCheck_0 : malcevCheckRow 0 = true := by decide
private theorem malcevCheck_1 : malcevCheckRow 1 = true := by decide
private theorem malcevCheck_2 : malcevCheckRow 2 = true := by decide
private theorem malcevCheck_3 : malcevCheckRow 3 = true := by decide
private theorem malcevCheck_4 : malcevCheckRow 4 = true := by decide
private theorem malcevCheck_5 : malcevCheckRow 5 = true := by decide
private theorem malcevCheck_6 : malcevCheckRow 6 = true := by decide

private theorem malcevCheck_row (a : Fin 7) : malcevCheckRow a = true := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact malcevCheck_0
  · exact malcevCheck_1
  · exact malcevCheck_2
  · exact malcevCheck_3
  · exact malcevCheck_4
  · exact malcevCheck_5
  · exact malcevCheck_6

private theorem malcevBasis_le (a b c d r : Fin 7) (hab : a.1 ≤ b.1) :
    malcevBasisTerm a b c d r = 0 := by
  have h := malcevCheck_row a
  simp only [malcevCheckRow, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    malcevCheckPair, decide_eq_true_eq] at h
  have h1 := h b (List.mem_finRange b)
  rcases h1 with hfalse | hok
  · exfalso
    have ht : decide (a.1 ≤ b.1) = true := decide_eq_true hab
    rw [ht] at hfalse
    exact Bool.false_ne_true hfalse.symm
  · exact hok c (List.mem_finRange c) d (List.mem_finRange d) r (List.mem_finRange r)

private theorem malcevBasis_all (a b c d r : Fin 7) : malcevBasisTerm a b c d r = 0 := by
  by_cases hab : a.1 ≤ b.1
  · exact malcevBasis_le a b c d r hab
  · have hba : b.1 ≤ a.1 := by omega
    have h := malcevBasis_le b a c d r hba
    simp only [malcevBasisTerm] at h ⊢
    omega

private theorem part3a_malcev :
    (∀ x, imOctComm x x = vecZero) ∧
    (∀ x y z, imOctJacobi x y (imOctComm x z) = imOctComm (imOctJacobi x y z) x) ∧
    (∃ x y z, imOctJacobi x y z ≠ vecZero) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; funext k; simp [imOctComm, imOctProj, octComm, vecSub, vecZero]
  · intro x y z
    have h0 : vecSub (imOctJacobi x y (imOctComm x z)) (imOctComm (imOctJacobi x y z) x) = vecZero := by
      apply quad_bilinear_zero_of_basis
        (fun u v y w => vecSub (imOctJacobi u y (imOctComm v w)) (imOctComm (imOctJacobi u y w) v))
      · intro x1 x2 v y w
        rw [imOctJacobi_add1, imOctJacobi_add1, imOctComm_add_left]
        funext k; simp only [vecAdd, vecSub]; omega
      · intro c u v y w
        rw [imOctJacobi_smul1, imOctJacobi_smul1, imOctComm_smul_left]
        funext k; simp only [vecSub, vecSmul]; rw [Int.mul_sub]
      · intro u v1 v2 y w
        rw [imOctComm_add_left, imOctJacobi_add3, imOctComm_add_right]
        funext k; simp only [vecAdd, vecSub]; omega
      · intro c u v y w
        rw [imOctComm_smul_left, imOctJacobi_smul3, imOctComm_smul_right]
        funext k; simp only [vecSub, vecSmul]; rw [Int.mul_sub]
      · intro u v y1 y2 w
        rw [imOctJacobi_add2, imOctJacobi_add2, imOctComm_add_left]
        funext k; simp only [vecAdd, vecSub]; omega
      · intro c u v y w
        rw [imOctJacobi_smul2, imOctJacobi_smul2, imOctComm_smul_left]
        funext k; simp only [vecSub, vecSmul]; rw [Int.mul_sub]
      · intro u v y w1 w2
        rw [imOctComm_add_right, imOctJacobi_add3, imOctJacobi_add3, imOctComm_add_left]
        funext k; simp only [vecAdd, vecSub]; omega
      · intro c u v y w
        rw [imOctComm_smul_right, imOctJacobi_smul3, imOctJacobi_smul3, imOctComm_smul_left]
        funext k; simp only [vecSub, vecSmul]; rw [Int.mul_sub]
      · intro a b c d
        simp only [imOctComm_stdBasis, imOctJacobi_smul3, imOctJacobi_stdBasis,
          imOctComm_add_left, imOctComm_smul_left]
        funext r
        have h := malcevBasis_all a b c d r
        simp only [malcevBasisTerm, malcevHalf] at h
        simp only [vecSub, vecAdd, vecSmul, stdBasis, vecZero]
        have h1 : ∀ (c : Int) (p : Prop) [Decidable p], c * (if p then 1 else 0) = if p then c else 0 := by
          intro c p _; split <;> simp
        simp only [h1]
        exact h
    funext k
    have hk := congrFun h0 k
    simp only [vecSub, vecZero] at hk
    omega
  · refine ⟨stdBasis 0, stdBasis 1, stdBasis 3, fun h => ?_⟩
    have h6 := congrFun h 6
    exact absurd h6 (by decide)

/-- Explicit derivation D1 in g_2 = Der(O_Z). -/
private def octD1 (x : Fin 8 → Int) : Fin 8 → Int :=
  fun k =>
    match k.1 with
    | 1 => -2 * x 2
    | 2 => 2 * x 1
    | 4 => x 7
    | 5 => -x 6
    | 6 => x 5
    | 7 => -x 4
    | _ => 0

/-- Explicit derivation D2 in g_2 = Der(O_Z). -/
private def octD2 (x : Fin 8 → Int) : Fin 8 → Int :=
  fun k =>
    match k.1 with
    | 1 => -2 * x 4
    | 2 => -x 7
    | 3 => x 6
    | 4 => 2 * x 1
    | 6 => -x 3
    | 7 => x 2
    | _ => 0

private theorem octD1_add (x y : Fin 8 → Int) :
    octD1 (vecAdd x y) = vecAdd (octD1 x) (octD1 y) := by
  funext k; match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => simp only [octD1, vecAdd]; rw [Int.mul_add]
  | ⟨2, _⟩ => simp only [octD1, vecAdd]; rw [Int.mul_add]
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => simp only [octD1, vecAdd]; omega
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => simp only [octD1, vecAdd]; omega

private theorem octD1_smul (c : Int) (x : Fin 8 → Int) :
    octD1 (vecSmul c x) = vecSmul c (octD1 x) := by
  funext k; match k with
  | ⟨0, _⟩ => simp [octD1, vecSmul]
  | ⟨1, _⟩ => simp only [octD1, vecSmul]; rw [← Int.mul_assoc, Int.mul_comm (-2) c, Int.mul_assoc]
  | ⟨2, _⟩ => simp only [octD1, vecSmul]; rw [← Int.mul_assoc, Int.mul_comm 2 c, Int.mul_assoc]
  | ⟨3, _⟩ => simp [octD1, vecSmul]
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => simp [octD1, vecSmul, Int.mul_neg]
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => simp [octD1, vecSmul, Int.mul_neg]

private theorem octD2_add (x y : Fin 8 → Int) :
    octD2 (vecAdd x y) = vecAdd (octD2 x) (octD2 y) := by
  funext k; match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => simp only [octD2, vecAdd]; rw [Int.mul_add]
  | ⟨2, _⟩ => simp only [octD2, vecAdd]; omega
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => simp only [octD2, vecAdd]; rw [Int.mul_add]
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => simp only [octD2, vecAdd]; omega
  | ⟨7, _⟩ => rfl

private theorem octD2_smul (c : Int) (x : Fin 8 → Int) :
    octD2 (vecSmul c x) = vecSmul c (octD2 x) := by
  funext k; match k with
  | ⟨0, _⟩ => simp [octD2, vecSmul]
  | ⟨1, _⟩ => simp only [octD2, vecSmul]; rw [← Int.mul_assoc, Int.mul_comm (-2) c, Int.mul_assoc]
  | ⟨2, _⟩ => simp [octD2, vecSmul, Int.mul_neg]
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => simp only [octD2, vecSmul]; rw [← Int.mul_assoc, Int.mul_comm 2 c, Int.mul_assoc]
  | ⟨5, _⟩ => simp [octD2, vecSmul]
  | ⟨6, _⟩ => simp [octD2, vecSmul, Int.mul_neg]
  | ⟨7, _⟩ => rfl

private theorem octD1_isDer : IsOctDerivation octD1 := by
  refine ⟨octD1_add, ?_⟩
  apply bilinear_eq_of_basis (fun x y => octD1 (octMul x y))
    (fun x y => vecAdd (octMul (octD1 x) y) (octMul x (octD1 y)))
  · intro x1 x2 y; rw [octMul_add_left, octD1_add]
  · intro c x y; rw [octMul_smul_left, octD1_smul]
  · intro x y1 y2; rw [octMul_add_right, octD1_add]
  · intro c x y; rw [octMul_smul_right, octD1_smul]
  · intro x1 x2 y; rw [octD1_add, octMul_add_left, octMul_add_left]; funext k; simp only [vecAdd]; omega
  · intro c x y; rw [octD1_smul, octMul_smul_left, octMul_smul_left]; funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add]
  · intro x y1 y2; rw [octD1_add, octMul_add_right, octMul_add_right]; funext k; simp only [vecAdd]; omega
  · intro c x y; rw [octD1_smul, octMul_smul_right, octMul_smul_right]; funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add]
  · intro a b; funext r; revert a b r; decide

private theorem octD2_isDer : IsOctDerivation octD2 := by
  refine ⟨octD2_add, ?_⟩
  apply bilinear_eq_of_basis (fun x y => octD2 (octMul x y))
    (fun x y => vecAdd (octMul (octD2 x) y) (octMul x (octD2 y)))
  · intro x1 x2 y; rw [octMul_add_left, octD2_add]
  · intro c x y; rw [octMul_smul_left, octD2_smul]
  · intro x y1 y2; rw [octMul_add_right, octD2_add]
  · intro c x y; rw [octMul_smul_right, octD2_smul]
  · intro x1 x2 y; rw [octD2_add, octMul_add_left, octMul_add_left]; funext k; simp only [vecAdd]; omega
  · intro c x y; rw [octD2_smul, octMul_smul_left, octMul_smul_left]; funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add]
  · intro x y1 y2; rw [octD2_add, octMul_add_right, octMul_add_right]; funext k; simp only [vecAdd]; omega
  · intro c x y; rw [octD2_smul, octMul_smul_right, octMul_smul_right]; funext k; simp only [vecAdd, vecSmul]; rw [Int.mul_add]
  · intro a b; funext r; revert a b r; decide

private theorem octMul_sub_left (x1 x2 y : Fin 8 → Int) :
    octMul (vecSub x1 x2) y = vecSub (octMul x1 y) (octMul x2 y) := by
  have h1 : vecSub x1 x2 = vecAdd x1 (vecSmul (-1) x2) := by
    funext k; simp only [vecSub, vecAdd, vecSmul]; omega
  rw [h1, octMul_add_left, octMul_smul_left]
  funext k; simp only [vecAdd, vecSub, vecSmul]; omega

private theorem octMul_sub_right (x y1 y2 : Fin 8 → Int) :
    octMul x (vecSub y1 y2) = vecSub (octMul x y1) (octMul x y2) := by
  have h1 : vecSub y1 y2 = vecAdd y1 (vecSmul (-1) y2) := by
    funext k; simp only [vecSub, vecAdd, vecSmul]; omega
  rw [h1, octMul_add_right, octMul_smul_right]
  funext k; simp only [vecAdd, vecSub, vecSmul]; omega

private theorem part3b_derivations :
    (∀ D1 D2, IsOctDerivation D1 → IsOctDerivation D2 →
      IsOctDerivation (fun x => vecSub (D1 (D2 x)) (D2 (D1 x)))) ∧
    (∃ D1 D2, IsOctDerivation D1 ∧ IsOctDerivation D2 ∧
      ∃ x, vecSub (D1 (D2 x)) (D2 (D1 x)) ≠ vecZero) := by
  constructor
  · intro D1 D2 h1 h2
    refine ⟨?_, ?_⟩
    · intro x y
      dsimp only
      rw [h2.1, h1.1, h1.1, h2.1]
      funext k; simp only [vecAdd, vecSub]; omega
    · intro x y
      dsimp only
      rw [h2.2 x y, h1.1, h1.2, h1.2, h1.2 x y, h2.1, h2.2, h2.2, octMul_sub_left, octMul_sub_right]
      funext k; simp only [vecAdd, vecSub]; omega
  · refine ⟨octD1, octD2, octD1_isDer, octD2_isDer, stdBasis 2, fun h => ?_⟩
    have h4 := congrFun h 4
    exact absurd h4 (by decide)

/-!
## Section 7: Assembly of main theorem
-/

theorem main_proof :
    ((∀ x, affCJ (affCJ x) = vecNeg x) ∧
      (∀ x, affCBracket x x = vecZero) ∧
      (∀ x y z,
        vecAdd (vecAdd (affCBracket (affCBracket x y) z) (affCBracket (affCBracket y z) x))
          (affCBracket (affCBracket z x) y) = vecZero) ∧
      (∀ x y, affCBracket (affCJ x) y = affCJ (affCBracket x y)) ∧
      (∀ x y, affCBracket x (affCJ y) = affCJ (affCBracket x y)) ∧
      (∃ x y, affCBracket x y ≠ vecZero)) ∧
    (∀ (V : Type) (L : LieAlg V) (Q : QuatAction L.toAbGroup2TF),
      (∀ x y, L.bracket (Q.I x) y = Q.I (L.bracket x y)) →
      (∀ x y, L.bracket x (Q.I y) = Q.I (L.bracket x y)) →
      (∀ x y, L.bracket (Q.J x) y = Q.J (L.bracket x y)) →
      (∀ x y, L.bracket x (Q.J y) = Q.J (L.bracket x y)) →
      ∀ x y, L.bracket x y = L.zero) ∧
    (∀ (V : Type) (G : AbGroup2TF V) (act : (Fin 8 → Int) → V → V),
      (∀ x, act (stdBasis 0) x = x) →
      (∀ a b x, act (vecAdd a b) x = G.add (act a x) (act b x)) →
      (∀ a b x, act (octMul a b) x = act a (act b x)) →
      ∀ x : V, x = G.zero) ∧
    ((∀ i : Fin 3, ∀ x, quatL i (quatL i x) = vecNeg x) ∧
      (∀ x, su2PlusZBracket x x = vecZero) ∧
      (∀ x y z,
        vecAdd (vecAdd (su2PlusZBracket (su2PlusZBracket x y) z)
          (su2PlusZBracket (su2PlusZBracket y z) x))
          (su2PlusZBracket (su2PlusZBracket z x) y) = vecZero) ∧
      (∀ x, adTrace su2PlusZBracket x = 0) ∧
      (∀ i : Fin 3, ∀ x y, vecNijenhuis su2PlusZBracket (quatL i) x y = vecZero) ∧
      (∃ x y, su2PlusZBracket x y ≠ vecZero)) ∧
    ((∀ x y, octMul x (octMul x y) = octMul (octMul x x) y) ∧
      (∀ x y, octMul (octMul y x) x = octMul y (octMul x x)) ∧
      (∀ i : Fin 7, ∀ x, octL i (octL i x) = vecNeg x) ∧
      (∀ i j : Fin 7, i ≠ j → ∀ x, vecAdd (octL i (octL j x)) (octL j (octL i x)) = vecZero)) ∧
    (∀ B : SkewBilinear 8,
      (∀ i : Fin 7, ∀ x y, vecNijenhuis B.br (octL i) x y = vecZero) ↔
      (∃ α : Fin 8 → Int, ∀ x y, B.br x y = affineBracket α x y)) ∧
    ((∀ α x y z,
        vecAdd (vecAdd (affineBracket α (affineBracket α x y) z)
          (affineBracket α (affineBracket α y z) x))
          (affineBracket α (affineBracket α z x) y) = vecZero) ∧
      (∃ x y, affineBracket (stdBasis 0) x y ≠ vecZero) ∧
      (∀ B : SkewBilinear 8,
        (∀ i : Fin 7, ∀ x y, vecNijenhuis B.br (octL i) x y = vecZero) →
        (∀ x, adTrace B.br x = 0) →
        ∀ x y, B.br x y = vecZero)) ∧
    ((∀ x, imOctComm x x = vecZero) ∧
      (∀ x y z, imOctJacobi x y (imOctComm x z) = imOctComm (imOctJacobi x y z) x) ∧
      (∃ x y z, imOctJacobi x y z ≠ vecZero)) ∧
    ((∀ D1 D2, IsOctDerivation D1 → IsOctDerivation D2 →
        IsOctDerivation (fun x => vecSub (D1 (D2 x)) (D2 (D1 x)))) ∧
      (∃ D1 D2, IsOctDerivation D1 ∧ IsOctDerivation D2 ∧
        ∃ x, vecSub (D1 (D2 x)) (D2 (D1 x)) ≠ vecZero)) :=
  ⟨part1a_affC, part1b_quat_abelian, part1c_oct_module_zero,
   part2a_su2PlusZ, part2b_oct_alt_cl7, part2c_classification,
   part2d_affine_and_unimodular, part3a_malcev, part3b_derivations⟩

end OMA.P_mo_253681

theorem OMA.solution : type_of% @OMA.S_mo_253681.main :=
  OMA.P_mo_253681.main_proof
