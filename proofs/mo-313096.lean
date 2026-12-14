import OMAStatements.S_mo_313096

namespace OMA.P_mo_313096

open OMA.S_mo_313096

/-!
# Proof of MathOverflow 313096: Invariant Lattices of Group Representations over a p-adic Field

Sections:
1. DVR, vector space, and lattice foundations
2. Part 1: Irreducible reduction rigidity in arbitrary dimension
3. Part 2: Dimension-2 O-basis, Bruhat-Tits tree geometry, and Ribet's lemma
4. Part 3: Feit's exact classification for S_n on V_n
5. Part 4: Exact S_3 benchmark computation and OMA.solution
-/

-- ============================================================================
-- Section 1: DVR, Vector Space, and Lattice Foundations
-- ============================================================================

section DVRBasics

variable {O K k : Type} [CommRing O] [Field K] [Field k] (D : DVR O K k)

private lemma emb_neg (a : O) : D.emb (-a) = -D.emb a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← D.emb_add, neg_add_cancel, D.emb_zero]

private lemma emb_sub (a b : O) : D.emb (a - b) = D.emb a - D.emb b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, D.emb_add, emb_neg]

private lemma emb_natCast : ∀ n : Nat, D.emb (n : O) = (n : K)
  | 0 => by simp [D.emb_zero]
  | n + 1 => by simp [Nat.cast_succ, D.emb_add, D.emb_one, emb_natCast n]

private lemma emb_pow (a : O) : ∀ n : Nat, D.emb (a ^ n) = (D.emb a) ^ n
  | 0 => by simp [D.emb_one]
  | n + 1 => by simp [pow_succ, D.emb_mul, emb_pow a n]

private lemma red_neg (a : O) : D.red (-a) = -D.red a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← D.red_add, neg_add_cancel, D.red_zero]

private lemma red_sub (a b : O) : D.red (a - b) = D.red a - D.red b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, D.red_add, red_neg]

private lemma red_pi : D.red D.pi = 0 :=
  (D.ker_red D.pi).2 ⟨1, (mul_one D.pi).symm⟩

private lemma red_pow (a : O) : ∀ n : Nat, D.red (a ^ n) = (D.red a) ^ n
  | 0 => by simp [D.red_one]
  | n + 1 => by simp [pow_succ, D.red_mul, red_pow a n]

private lemma red_natCast : ∀ n : Nat, D.red (n : O) = (n : k)
  | 0 => by simp [D.red_zero]
  | n + 1 => by simp [Nat.cast_succ, D.red_add, D.red_one, red_natCast n]

private lemma red_pi_pow_pos {n : Nat} (hn : 0 < n) : D.red (D.pi ^ n) = 0 := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m => rw [pow_succ, D.red_mul, red_pi, mul_zero]

private lemma emb_ne_zero_of_red_ne_zero {u : O} (hu : D.red u ≠ 0) : D.emb u ≠ 0 := by
  intro h
  have hu0 : u = 0 := D.emb_inj (by rw [h, D.emb_zero])
  exact hu (by rw [hu0, D.red_zero])

private lemma pi_zpow_ne_zero (n : Int) : (D.emb D.pi) ^ n ≠ 0 :=
  zpow_ne_zero n D.pi_ne_zero

private lemma pi_zpow_add (m n : Int) :
    (D.emb D.pi) ^ (m + n) = (D.emb D.pi) ^ m * (D.emb D.pi) ^ n :=
  zpow_add₀ D.pi_ne_zero m n

private lemma pi_zpow_sub (m n : Int) :
    (D.emb D.pi) ^ (m - n) = (D.emb D.pi) ^ m * (D.emb D.pi) ^ (-n) := by
  have h : m - n = m + -n := by omega
  rw [h, pi_zpow_add]

private lemma pi_zpow_neg_mul (n : Int) :
    (D.emb D.pi) ^ (-n) * (D.emb D.pi) ^ n = 1 := by
  rw [← pi_zpow_add]
  have h : -n + n = 0 := by omega
  rw [h, zpow_zero]

private lemma pi_zpow_mul_neg (n : Int) :
    (D.emb D.pi) ^ n * (D.emb D.pi) ^ (-n) = 1 := by
  rw [← pi_zpow_add]
  have h : n + -n = 0 := by omega
  rw [h, zpow_zero]

private lemma pi_zpow_natCast (n : Nat) :
    (D.emb D.pi) ^ (n : Int) = D.emb (D.pi ^ n) := by
  rw [zpow_natCast, emb_pow]

private lemma pi_zpow_one : (D.emb D.pi) ^ (1 : Int) = D.emb D.pi := zpow_one _

private lemma pi_zpow_neg1_mul_pi : (D.emb D.pi) ^ (-1 : Int) * D.emb D.pi = 1 := by
  have h := pi_zpow_neg_mul D 1
  rwa [pi_zpow_one] at h

private lemma pi_zpow_mul_pi (n : Int) : (D.emb D.pi) ^ n * D.emb D.pi = (D.emb D.pi) ^ (n + 1) := by
  rw [pi_zpow_add, pi_zpow_one]

private lemma pi_mul_pi_zpow_neg1 : D.emb D.pi * (D.emb D.pi) ^ (-1 : Int) = 1 := by
  have h := pi_zpow_mul_neg D 1
  rwa [pi_zpow_one] at h

private lemma unit_of_red_ne_zero {u : O} (hu : D.red u ≠ 0) :
    ∃ v : O, u * v = 1 := by
  have hue : D.emb u ≠ 0 := emb_ne_zero_of_red_ne_zero D hu
  have hinv_ne : (D.emb u)⁻¹ ≠ 0 := inv_ne_zero hue
  rcases D.val_decomp (D.emb u)⁻¹ hinv_ne with ⟨n, w, hw, hdecomp⟩
  have hprod : D.emb u * ((D.emb D.pi) ^ n * D.emb w) = 1 := by
    rw [← hdecomp, mul_inv_cancel₀ hue]
  rcases Int.lt_trichotomy n 0 with hn | rfl | hn
  · -- n < 0: let m = (-n).toNat > 0, then D.pi ^ m = u * w
    have hm_pos : 0 < (-n).toNat := by omega
    have hm_eq : ((-n).toNat : Int) = -n := Int.toNat_of_nonneg (by omega)
    have hmul : D.emb (D.pi ^ (-n).toNat) = D.emb (u * w) := by
      rw [← pi_zpow_natCast, hm_eq, D.emb_mul]
      have h1 : (D.emb D.pi) ^ (-n) * (D.emb u * ((D.emb D.pi) ^ n * D.emb w)) =
          (D.emb D.pi) ^ (-n) * 1 := congrArg ((D.emb D.pi) ^ (-n) * ·) hprod
      rw [mul_one] at h1
      have h2 : (D.emb D.pi) ^ (-n) * (D.emb u * ((D.emb D.pi) ^ n * D.emb w)) =
          ((D.emb D.pi) ^ (-n) * (D.emb D.pi) ^ n) * (D.emb u * D.emb w) := by
        rw [mul_left_comm (D.emb u), ← mul_assoc]
      rw [h2, pi_zpow_neg_mul, one_mul] at h1
      exact h1.symm
    have heq : D.pi ^ (-n).toNat = u * w := D.emb_inj hmul
    have hred := congrArg D.red heq
    rw [red_pi_pow_pos D hm_pos, D.red_mul] at hred
    exact False.elim (mul_ne_zero hu hw hred.symm)
  · -- n = 0: u * w = 1
    rw [zpow_zero, one_mul, ← D.emb_mul, ← D.emb_one] at hprod
    exact ⟨w, D.emb_inj hprod⟩
  · -- n > 0: 1 = D.pi^n * (u * w)
    have hm_pos : 0 < n.toNat := by omega
    have hm_eq : (n.toNat : Int) = n := Int.toNat_of_nonneg (by omega)
    have hmul : D.emb (D.pi ^ n.toNat * (u * w)) = D.emb 1 := by
      rw [D.emb_mul, D.emb_mul, ← pi_zpow_natCast, hm_eq, D.emb_one]
      rw [← mul_assoc, mul_comm ((D.emb D.pi) ^ n) (D.emb u), mul_assoc]
      exact hprod
    have heq : D.pi ^ n.toNat * (u * w) = 1 := D.emb_inj hmul
    have hred := congrArg D.red heq
    rw [D.red_mul, red_pi_pow_pos D hm_pos, zero_mul, D.red_one] at hred
    exact False.elim (zero_ne_one hred)

private lemma val_unique {n₁ n₂ : Int} {u₁ u₂ : O}
    (hu₁ : D.red u₁ ≠ 0) (hu₂ : D.red u₂ ≠ 0)
    (heq : (D.emb D.pi) ^ n₁ * D.emb u₁ = (D.emb D.pi) ^ n₂ * D.emb u₂) :
    n₁ = n₂ := by
  by_contra hne
  rcases Int.lt_or_gt_of_ne hne with hlt | hgt
  · -- n₁ < n₂: u₁ = π^(n₂ - n₁) * u₂
    have hm_pos : 0 < (n₂ - n₁).toNat := by omega
    have hm_eq : ((n₂ - n₁).toNat : Int) = n₂ - n₁ := Int.toNat_of_nonneg (by omega)
    have h1 : D.emb u₁ = D.emb (D.pi ^ (n₂ - n₁).toNat * u₂) := by
      rw [D.emb_mul, ← pi_zpow_natCast, hm_eq, pi_zpow_sub]
      have hmul := congrArg ((D.emb D.pi) ^ (-n₁) * ·) heq
      rw [← mul_assoc, pi_zpow_neg_mul, one_mul] at hmul
      rw [hmul, ← mul_assoc, mul_comm ((D.emb D.pi) ^ (-n₁))]
    have hred := congrArg D.red (D.emb_inj h1)
    rw [D.red_mul, red_pi_pow_pos D hm_pos, zero_mul] at hred
    exact hu₁ hred
  · -- n₂ < n₁: u₂ = π^(n₁ - n₂) * u₁
    have hm_pos : 0 < (n₁ - n₂).toNat := by omega
    have hm_eq : ((n₁ - n₂).toNat : Int) = n₁ - n₂ := Int.toNat_of_nonneg (by omega)
    have h1 : D.emb u₂ = D.emb (D.pi ^ (n₁ - n₂).toNat * u₁) := by
      rw [D.emb_mul, ← pi_zpow_natCast, hm_eq, pi_zpow_sub]
      have hmul := congrArg ((D.emb D.pi) ^ (-n₂) * ·) heq.symm
      rw [← mul_assoc, pi_zpow_neg_mul, one_mul] at hmul
      rw [hmul, ← mul_assoc, mul_comm ((D.emb D.pi) ^ (-n₂))]
    have hred := congrArg D.red (D.emb_inj h1)
    rw [D.red_mul, red_pi_pow_pos D hm_pos, zero_mul] at hred
    exact hu₂ hred

private lemma in_O_of_val_nonneg {n : Int} (hn : 0 ≤ n) (u : O) :
    ∃ a : O, (D.emb D.pi) ^ n * D.emb u = D.emb a := by
  refine ⟨D.pi ^ n.toNat * u, ?_⟩
  rw [D.emb_mul, ← pi_zpow_natCast, Int.toNat_of_nonneg hn]

private lemma val_nonneg_of_in_O {n : Int} {u : O} (hu : D.red u ≠ 0)
    (h : ∃ a : O, (D.emb D.pi) ^ n * D.emb u = D.emb a) : 0 ≤ n := by
  rcases h with ⟨a, ha⟩
  by_contra hlt
  have hneg : n < 0 := by omega
  have hm_pos : 0 < (-n).toNat := by omega
  have hm_eq : ((-n).toNat : Int) = -n := Int.toNat_of_nonneg (by omega)
  have h1 : D.emb u = D.emb (D.pi ^ (-n).toNat * a) := by
    rw [D.emb_mul, ← pi_zpow_natCast, hm_eq]
    have hmul := congrArg ((D.emb D.pi) ^ (-n) * ·) ha
    rw [← mul_assoc, pi_zpow_neg_mul, one_mul] at hmul
    exact hmul
  have hred := congrArg D.red (D.emb_inj h1)
  rw [D.red_mul, red_pi_pow_pos D hm_pos, zero_mul] at hred
  exact hu hred

private lemma in_pi_pow_of_le {m₁ m₂ : Int} (hle : m₁ ≤ m₂) {x : K}
    (hx : ∃ a : O, x = (D.emb D.pi) ^ m₂ * D.emb a) :
    ∃ b : O, x = (D.emb D.pi) ^ m₁ * D.emb b := by
  rcases hx with ⟨a, rfl⟩
  have hd : 0 ≤ m₂ - m₁ := by omega
  refine ⟨D.pi ^ (m₂ - m₁).toNat * a, ?_⟩
  rw [D.emb_mul, ← pi_zpow_natCast, Int.toNat_of_nonneg hd, ← mul_assoc, ← pi_zpow_add]
  have hm : m₁ + (m₂ - m₁) = m₂ := by omega
  rw [hm]

private lemma val_of_in_O_ne_zero {a : O} (ha : a ≠ 0) :
    ∃ (n : Nat) (u : O), D.red u ≠ 0 ∧ a = D.pi ^ n * u := by
  have hae : D.emb a ≠ 0 := fun h => ha (D.emb_inj (by rw [h, D.emb_zero]))
  rcases D.val_decomp (D.emb a) hae with ⟨m, u, hu, hdecomp⟩
  have hm : 0 ≤ m := val_nonneg_of_in_O D hu ⟨a, hdecomp.symm⟩
  refine ⟨m.toNat, u, hu, D.emb_inj ?_⟩
  rw [D.emb_mul, ← pi_zpow_natCast, Int.toNat_of_nonneg hm, ← hdecomp]

private lemma in_O_div_of_val_le {x y : K} {m₁ m₂ : Int} {u₁ u₂ : O}
    (hu₁ : D.red u₁ ≠ 0) (_hu₂ : D.red u₂ ≠ 0)
    (hx : x = (D.emb D.pi) ^ m₁ * D.emb u₁)
    (hy : y = (D.emb D.pi) ^ m₂ * D.emb u₂)
    (hle : m₁ ≤ m₂) :
    ∃ a : O, y = D.emb a * x := by
  rcases unit_of_red_ne_zero D hu₁ with ⟨v₁, hv₁⟩
  have hd : 0 ≤ m₂ - m₁ := by omega
  refine ⟨D.pi ^ (m₂ - m₁).toNat * u₂ * v₁, ?_⟩
  rw [hx, hy, D.emb_mul, D.emb_mul, ← pi_zpow_natCast, Int.toNat_of_nonneg hd]
  have hv1e : D.emb u₁ * D.emb v₁ = 1 := by rw [← D.emb_mul, hv₁, D.emb_one]
  calc (D.emb D.pi) ^ m₂ * D.emb u₂
      = ((D.emb D.pi) ^ (m₂ - m₁) * (D.emb D.pi) ^ m₁) * (D.emb u₂ * (D.emb u₁ * D.emb v₁)) := by
          rw [← pi_zpow_add, hv1e, mul_one]
          have : m₂ - m₁ + m₁ = m₂ := by omega
          rw [this]
    _ = (D.emb D.pi) ^ (m₂ - m₁) * D.emb u₂ * D.emb v₁ * ((D.emb D.pi) ^ m₁ * D.emb u₁) := by
          have hreorder : ∀ a b c d e : K, (a * b) * (c * (d * e)) = a * c * e * (b * d) := by
            intro a b c d e
            calc (a * b) * (c * (d * e))
                = a * (b * (c * (d * e))) := mul_assoc a b _
              _ = a * (c * (b * (d * e))) := by rw [mul_left_comm b c]
              _ = a * (c * (b * (e * d))) := by rw [mul_comm d e]
              _ = a * (c * (e * (b * d))) := by rw [mul_left_comm b e]
              _ = a * c * e * (b * d) := by rw [← mul_assoc, ← mul_assoc]
          exact hreorder _ _ _ _ _

end DVRBasics

-- ============================================================================
-- Vector Space and Representation Lemmas
-- ============================================================================

section VecBasics

variable {K : Type} [Field K] {d : Nat}

private lemma vAdd_comm (u v : Fin d → K) : vAdd u v = vAdd v u := by
  funext i; exact add_comm (u i) (v i)

private lemma vAdd_assoc (u v w : Fin d → K) : vAdd (vAdd u v) w = vAdd u (vAdd v w) := by
  funext i; exact add_assoc (u i) (v i) (w i)

private lemma vAdd_zero (v : Fin d → K) : vAdd v vZero = v := by
  funext i; exact add_zero (v i)

private lemma vZero_add (v : Fin d → K) : vAdd vZero v = v := by
  funext i; exact zero_add (v i)

private lemma vAdd_neg_cancel (v : Fin d → K) : vAdd v (vNeg v) = vZero := by
  funext i; exact add_neg_cancel (v i)

private lemma vNeg_add_cancel (v : Fin d → K) : vAdd (vNeg v) v = vZero := by
  funext i; exact neg_add_cancel (v i)

private lemma vSmul_one (v : Fin d → K) : vSmul (1 : K) v = v := by
  funext i; exact one_mul (v i)

private lemma vSmul_zero (v : Fin d → K) : vSmul (0 : K) v = vZero := by
  funext i; exact zero_mul (v i)

private lemma vSmul_vZero (c : K) : vSmul c (vZero : Fin d → K) = vZero := by
  funext i; exact mul_zero c

private lemma vSmul_smul (a b : K) (v : Fin d → K) : vSmul a (vSmul b v) = vSmul (a * b) v := by
  funext i; exact (mul_assoc a b (v i)).symm

private lemma vSmul_add (c : K) (u v : Fin d → K) :
    vSmul c (vAdd u v) = vAdd (vSmul c u) (vSmul c v) := by
  funext i; exact mul_add c (u i) (v i)

private lemma vAdd_smul (a b : K) (v : Fin d → K) :
    vSmul (a + b) v = vAdd (vSmul a v) (vSmul b v) := by
  funext i; exact add_mul a b (v i)

private lemma vSmul_neg (c : K) (v : Fin d → K) : vSmul c (vNeg v) = vNeg (vSmul c v) := by
  funext i; exact mul_neg c (v i)

private lemma vNeg_smul (c : K) (v : Fin d → K) : vSmul (-c) v = vNeg (vSmul c v) := by
  funext i; exact neg_mul c (v i)

private lemma vNeg_eq_smul (v : Fin d → K) : vNeg v = vSmul (-1 : K) v := by
  funext i; exact (neg_one_mul (v i)).symm

private lemma vNeg_add (u v : Fin d → K) : vNeg (vAdd u v) = vAdd (vNeg u) (vNeg v) := by
  funext i; exact neg_add (u i) (v i)

private lemma vNeg_neg (v : Fin d → K) : vNeg (vNeg v) = v := by
  funext i; exact neg_neg (v i)

private lemma vAdd_neg_add_cancel (u v : Fin d → K) : vAdd (vAdd u (vNeg v)) v = u := by
  rw [vAdd_assoc, vNeg_add_cancel, vAdd_zero]

private lemma rep_act_zero {G : Type} [Group G] (ρ : LinRep G K d) (g : G) :
    ρ.act g vZero = vZero := by
  calc ρ.act g vZero = ρ.act g (vSmul (0 : K) vZero) := by rw [vSmul_zero]
    _ = vSmul (0 : K) (ρ.act g vZero) := ρ.act_smul g 0 vZero
    _ = vZero := vSmul_zero _

private lemma rep_act_neg {G : Type} [Group G] (ρ : LinRep G K d) (g : G) (v : Fin d → K) :
    ρ.act g (vNeg v) = vNeg (ρ.act g v) := by
  rw [vNeg_eq_smul, ρ.act_smul, ← vNeg_eq_smul]

end VecBasics

-- ============================================================================
-- Lattice Basic Lemmas
-- ============================================================================

section LatticeBasics

variable {O K k : Type} [CommRing O] [Field K] [Field k] {D : DVR O K k} {d : Nat}

private lemma lat_neg_mem (L : Lattice D d) {v : Fin d → K} (hv : L.mem v) :
    L.mem (vNeg v) := by
  have h := L.smul_mem (-1 : O) hv
  rw [emb_neg, D.emb_one, ← vNeg_eq_smul] at h
  exact h

private lemma lat_sub_mem (L : Lattice D d) {u v : Fin d → K} (hu : L.mem u) (hv : L.mem v) :
    L.mem (vAdd u (vNeg v)) :=
  L.add_mem hu (lat_neg_mem L hv)

private lemma scaleLattice_zero_eq (L : Lattice D d) (v : Fin d → K) :
    scaleLattice 0 L v ↔ L.mem v := by
  have h : -(0 : Int) = 0 := rfl
  simp only [scaleLattice, h, zpow_zero, vSmul_one]

private lemma scaleLattice_smul_pi (L : Lattice D d) (m : Int) (v : Fin d → K) :
    scaleLattice m L (vSmul ((D.emb D.pi) ^ m) v) ↔ L.mem v := by
  simp only [scaleLattice, vSmul_smul, pi_zpow_neg_mul, vSmul_one]

private lemma scaleLattice_zero_mem (L : Lattice D d) (m : Int) :
    scaleLattice m L vZero := by
  simp only [scaleLattice, vSmul_vZero]; exact L.zero_mem

private lemma scaleLattice_add_mem (L : Lattice D d) (m : Int) {u v : Fin d → K}
    (hu : scaleLattice m L u) (hv : scaleLattice m L v) :
    scaleLattice m L (vAdd u v) := by
  simp only [scaleLattice, vSmul_add]; exact L.add_mem hu hv

private lemma scaleLattice_smul_mem (L : Lattice D d) (m : Int) (a : O) {v : Fin d → K}
    (hv : scaleLattice m L v) :
    scaleLattice m L (vSmul (D.emb a) v) := by
  simp only [scaleLattice] at hv ⊢
  rw [vSmul_smul, mul_comm ((D.emb D.pi) ^ (-m)) (D.emb a), ← vSmul_smul]
  exact L.smul_mem a hv

private lemma scaleLattice_neg_mem (L : Lattice D d) (m : Int) {v : Fin d → K}
    (hv : scaleLattice m L v) :
    scaleLattice m L (vNeg v) := by
  simp only [scaleLattice, vSmul_neg]; exact lat_neg_mem L hv

private lemma scaleLattice_mono (L : Lattice D d) {m₁ m₂ : Int} (hle : m₁ ≤ m₂)
    {v : Fin d → K} (hv : scaleLattice m₂ L v) :
    scaleLattice m₁ L v := by
  simp only [scaleLattice] at hv ⊢
  have hd : 0 ≤ m₂ - m₁ := by omega
  have h1 : (D.emb D.pi) ^ (-m₁) = D.emb (D.pi ^ (m₂ - m₁).toNat) * (D.emb D.pi) ^ (-m₂) := by
    rw [← pi_zpow_natCast, Int.toNat_of_nonneg hd, ← pi_zpow_add]
    have : m₂ - m₁ + -m₂ = -m₁ := by omega
    rw [this]
  rw [h1, ← vSmul_smul]
  exact L.smul_mem _ hv

private lemma scaleLattice_comp (L : Lattice D d) (m₁ m₂ : Int) (v : Fin d → K) :
    scaleLattice m₁ L (vSmul ((D.emb D.pi) ^ (-m₂)) v) ↔ scaleLattice (m₁ + m₂) L v := by
  simp only [scaleLattice, vSmul_smul, ← pi_zpow_add]
  have : -m₁ + -m₂ = -(m₁ + m₂) := by omega
  rw [this]

private def mkScaledLattice (L : Lattice D d) (m : Int) : Lattice D d where
  mem := scaleLattice m L
  zero_mem := scaleLattice_zero_mem L m
  add_mem := scaleLattice_add_mem L m
  smul_mem := scaleLattice_smul_mem L m
  bounded := by
    rcases L.bounded with ⟨m₁, m₂, h₁, h₂⟩
    refine ⟨m + m₁, m + m₂, ?_, ?_⟩
    · intro v hv
      apply h₁
      intro i
      rcases hv i with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      simp only [vSmul, ha, ← mul_assoc, ← pi_zpow_add]
      have : -m + (m + m₁) = m₁ := by omega
      rw [this]
    · intro v hv i
      rcases h₂ _ hv i with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have hmul := congrArg ((D.emb D.pi) ^ m * ·) ha
      simp only [vSmul] at hmul
      rw [← mul_assoc, pi_zpow_mul_neg, one_mul, ← mul_assoc, ← pi_zpow_add] at hmul
      exact hmul

private lemma scaleLattice_isGInvariant {G : Type} [Group G] (ρ : LinRep G K d)
    (L : Lattice D d) (hL : IsGInvariant ρ L) (m : Int) :
    IsGInvariant ρ (mkScaledLattice L m) := by
  intro g v hv
  simp only [mkScaledLattice, scaleLattice] at hv ⊢
  rw [← ρ.act_smul]
  exact hL g _ hv

private lemma exists_lattice_bounds (L₁ L₂ : Lattice D d) :
    ∃ a b : Int,
      (∀ v, scaleLattice a L₂ v → L₁.mem v) ∧
      (∀ v, L₁.mem v → scaleLattice b L₂ v) := by
  rcases L₁.bounded with ⟨a₁, b₁, ha₁, hb₁⟩
  rcases L₂.bounded with ⟨a₂, b₂, ha₂, hb₂⟩
  refine ⟨a₁ - b₂, b₁ - a₂, ?_, ?_⟩
  · intro v hv
    apply ha₁
    intro i
    rcases hb₂ _ hv i with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hmul := congrArg ((D.emb D.pi) ^ (a₁ - b₂) * ·) hc
    simp only [vSmul] at hmul
    rw [← mul_assoc, pi_zpow_mul_neg, one_mul, ← mul_assoc, ← pi_zpow_add] at hmul
    have : a₁ - b₂ + b₂ = a₁ := by omega
    rw [this] at hmul
    exact hmul
  · intro v hv
    apply ha₂
    intro i
    rcases hb₁ v hv i with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    simp only [vSmul, hc, ← mul_assoc, ← pi_zpow_add]
    have : -(b₁ - a₂) + b₁ = a₂ := by omega
    rw [this]

private lemma exists_max_scale (L₁ L₂ : Lattice D d) (hd : 0 < d) :
    ∃ m : Int,
      (∀ v, L₁.mem v → scaleLattice m L₂ v) ∧
      (∃ v, L₁.mem v ∧ ¬ scaleLattice (m + 1) L₂ v) := by
  rcases exists_lattice_bounds L₁ L₂ with ⟨a, b, ha, hb⟩
  -- Find a nonzero vector in L₁ to bound m from above
  rcases L₁.bounded with ⟨m₁, _, hm₁, _⟩
  rcases L₂.bounded with ⟨_, m₂, _, hm₂⟩
  -- Let v₀ have coordinate (D.emb D.pi)^m₁ at index 0 and 0 elsewhere
  let v₀ : Fin d → K := fun i => if i.val = 0 then (D.emb D.pi) ^ m₁ else 0
  have hv₀_mem : L₁.mem v₀ := by
    apply hm₁
    intro i
    by_cases h0 : i.val = 0
    · exact ⟨1, by simp [v₀, h0, D.emb_one]⟩
    · exact ⟨0, by simp [v₀, h0, D.emb_zero]⟩
  -- v₀ cannot lie in scaleLattice (m₁ - m₂ + 1) L₂
  have hnot_hi : ¬ (∀ v, L₁.mem v → scaleLattice (m₁ - m₂ + 1) L₂ v) := by
    intro hall
    have hv₀_in := hall v₀ hv₀_mem
    rcases hm₂ _ hv₀_in ⟨0, hd⟩ with ⟨c, hc⟩
    simp only [vSmul, v₀, ite_true] at hc
    have hmul := congrArg ((D.emb D.pi) ^ (m₁ - m₂ + 1) * ·) hc
    rw [← mul_assoc, pi_zpow_mul_neg, one_mul, ← mul_assoc, ← pi_zpow_add] at hmul
    have hexp : m₁ - m₂ + 1 + m₂ = m₁ + 1 := by omega
    rw [hexp] at hmul
    have h1 : (D.emb D.pi) ^ (-1 : Int) * D.emb (1 : O) = D.emb c := by
      have h2 := congrArg ((D.emb D.pi) ^ (-(m₁ + 1)) * ·) hmul
      rw [← pi_zpow_add, ← mul_assoc, pi_zpow_neg_mul, one_mul] at h2
      have : -(m₁ + 1) + m₁ = -1 := by omega
      rw [this] at h2
      rw [D.emb_one, mul_one]
      exact h2
    have hnonneg : (0 : Int) ≤ -1 := val_nonneg_of_in_O D (by rw [D.red_one]; exact one_ne_zero) ⟨c, h1⟩
    omega
  -- Now walk up from b to hi := m₁ - m₂ + 1
  have hwalk : ∀ (k : Nat) (cur : Int),
      (∀ v, L₁.mem v → scaleLattice cur L₂ v) →
      ¬ (∀ v, L₁.mem v → scaleLattice (cur + (k : Int)) L₂ v) →
      ∃ m : Int,
        (∀ v, L₁.mem v → scaleLattice m L₂ v) ∧
        ¬ (∀ v, L₁.mem v → scaleLattice (m + 1) L₂ v) := by
    intro k
    induction k with
    | zero =>
      intro cur hcur hnot
      have h0 : cur + ((0 : Nat) : Int) = cur := by omega
      rw [h0] at hnot
      exact False.elim (hnot hcur)
    | succ k ih =>
      intro cur hcur hnot
      by_cases hnext : ∀ v, L₁.mem v → scaleLattice (cur + 1) L₂ v
      · apply ih (cur + 1) hnext
        have : cur + 1 + (k : Int) = cur + ((k + 1 : Nat) : Int) := by omega
        rw [this]
        exact hnot
      · exact ⟨cur, hcur, hnext⟩
  -- Ensure b ≤ m₁ - m₂ + 1
  have hb_le : b ≤ m₁ - m₂ + 1 := by
    by_contra hgt
    have hle : m₁ - m₂ + 1 ≤ b := by omega
    exact hnot_hi (fun v hv => scaleLattice_mono L₂ hle (hb v hv))
  have hk_eq : b + ((m₁ - m₂ + 1 - b).toNat : Int) = m₁ - m₂ + 1 := by omega
  rcases hwalk (m₁ - m₂ + 1 - b).toNat b hb (by rw [hk_eq]; exact hnot_hi) with ⟨m, hm1, hm2⟩
  refine ⟨m, hm1, ?_⟩
  by_contra hall
  apply hm2
  intro v hv
  by_contra hnv
  exact hall ⟨v, hv, hnv⟩

end LatticeBasics

-- ============================================================================
-- Section 2: Part 1 — Irreducible Reduction Rigidity
-- ============================================================================

section Part1

variable {O K k G : Type} [CommRing O] [Field K] [Field k] [Group G]

private theorem part1_rigidity
    (D : DVR O K k) (d : Nat) (ρ : LinRep G K d) (L₀ : Lattice D d)
    (hL₀ : IsGInvariant ρ L₀) (hirr : RedIrreducible ρ L₀)
    (L : Lattice D d) (hL : IsGInvariant ρ L) :
    Homothetic L L₀ ∧ RedIso ρ L L₀ := by
  -- Handle d = 0 separately
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : ∀ v : Fin 0 → K, v = vZero := fun v => by funext i; exact Fin.elim0 i
    refine ⟨⟨0, fun v => ?_⟩, ?_⟩
    · rw [hzero v, scaleLattice_zero_eq]; exact ⟨fun _ => L₀.zero_mem, fun _ => L.zero_mem⟩
    · refine ⟨id, id, fun v _ => by rw [hzero v]; exact L₀.zero_mem,
        fun v _ => by rw [hzero v]; exact L.zero_mem,
        fun _ _ _ _ => by rw [hzero (vAdd _ _)]; exact scaleLattice_zero_mem L₀ 1,
        fun _ _ _ => by rw [hzero (vAdd _ _)]; exact scaleLattice_zero_mem L₀ 1,
        fun _ _ _ => by rw [hzero (vAdd _ _)]; exact scaleLattice_zero_mem L₀ 1,
        fun _ _ => by rw [hzero (vAdd _ _)]; exact scaleLattice_zero_mem L 1,
        fun _ _ => by rw [hzero (vAdd _ _)]; exact scaleLattice_zero_mem L₀ 1⟩
  · -- d > 0: scale L by maximal π^m with L ⊆ π^m L₀
    rcases exists_max_scale L L₀ hd with ⟨m, hm_sub, ⟨v_wit, hv_wit_L, hv_wit_not⟩⟩
    let L' : Lattice D d := mkScaledLattice L (-m)
    have hL'_inv : IsGInvariant ρ L' := scaleLattice_isGInvariant ρ L hL (-m)
    have hL'_sub : ∀ v, L'.mem v → L₀.mem v := by
      intro v hv
      simp only [L', mkScaledLattice, scaleLattice] at hv
      have hnn : -(-m) = m := by omega
      rw [hnn] at hv
      have h1 := hm_sub _ hv
      simp only [scaleLattice, vSmul_smul, pi_zpow_neg_mul, vSmul_one] at h1
      exact h1
    have hL'_not_pi : ∃ v, L'.mem v ∧ ¬ scaleLattice 1 L₀ v := by
      refine ⟨vSmul ((D.emb D.pi) ^ (-m)) v_wit, ?_, ?_⟩
      · simp only [L', mkScaledLattice, scaleLattice]
        have hnn : -(-m) = m := by omega
        rw [hnn, vSmul_smul, pi_zpow_mul_neg, vSmul_one]
        exact hv_wit_L
      · intro hpi
        apply hv_wit_not
        have hcomp := (scaleLattice_comp L₀ 1 m v_wit).1 hpi
        have : (1 : Int) + m = m + 1 := by omega
        rw [this] at hcomp
        exact hcomp
    -- Form W = L' + π L₀ as a RedSubspace of L₀
    let W : RedSubspace L₀ :=
      { mem := fun v => ∃ u w, L'.mem u ∧ scaleLattice 1 L₀ w ∧ v = vAdd u w
        contains_piL := fun v hv => ⟨vZero, v, L'.zero_mem, hv, (vZero_add v).symm⟩
        sub_L := fun v ⟨u, w, hu, hw, hv⟩ => by
          rw [hv]
          exact L₀.add_mem (hL'_sub u hu) ((scaleLattice_zero_eq L₀ w).1 (scaleLattice_mono L₀ (by omega) hw))
        add_mem := fun ⟨u₁, w₁, hu₁, hw₁, hv₁⟩ ⟨u₂, w₂, hu₂, hw₂, hv₂⟩ => by
          refine ⟨vAdd u₁ u₂, vAdd w₁ w₂, L'.add_mem hu₁ hu₂, scaleLattice_add_mem L₀ 1 hw₁ hw₂, ?_⟩
          rw [hv₁, hv₂]
          funext i; exact add_add_add_comm (u₁ i) (w₁ i) (u₂ i) (w₂ i)
        smul_mem := fun a _ ⟨u, w, hu, hw, hv⟩ => by
          refine ⟨vSmul (D.emb a) u, vSmul (D.emb a) w, L'.smul_mem a hu, scaleLattice_smul_mem L₀ 1 a hw, ?_⟩
          rw [hv, vSmul_add] }
    have hW_inv : W.IsGInvariant ρ := by
      intro g v ⟨u, w, hu, hw, hv⟩
      refine ⟨ρ.act g u, ρ.act g w, hL'_inv g u hu, ?_, by rw [hv, ρ.act_add]⟩
      exact scaleLattice_isGInvariant ρ L₀ hL₀ 1 g w hw
    have hW_full : ∀ v, L₀.mem v → W.mem v := by
      intro v hv
      by_contra hnv
      apply hirr W hW_inv
      refine ⟨?_, ⟨v, hv, hnv⟩⟩
      rcases hL'_not_pi with ⟨u, hu, hnu⟩
      exact ⟨u, ⟨u, vZero, hu, scaleLattice_zero_mem L₀ 1, (vAdd_zero u).symm⟩, hnu⟩
    -- Induction: for all r : Nat, L₀ ⊆ L' + π^r L₀
    have hiter : ∀ (r : Nat) (v : Fin d → K), L₀.mem v →
        ∃ u w, L'.mem u ∧ scaleLattice (r : Int) L₀ w ∧ v = vAdd u w := by
      intro r
      induction r with
      | zero =>
        intro v hv
        exact ⟨vZero, v, L'.zero_mem, (scaleLattice_zero_eq L₀ v).2 hv, (vZero_add v).symm⟩
      | succ r ih =>
        intro v hv
        rcases ih v hv with ⟨u₁, w₁, hu₁, hw₁, hv₁⟩
        -- w₁ ∈ π^r L₀, so π^{-r} w₁ ∈ L₀ = W
        rcases hW_full _ hw₁ with ⟨u₂, w₂, hu₂, hw₂, hdecomp⟩
        refine ⟨vAdd u₁ (vSmul ((D.emb D.pi) ^ (r : Int)) u₂),
                vSmul ((D.emb D.pi) ^ (r : Int)) w₂, ?_, ?_, ?_⟩
        · apply L'.add_mem hu₁
          rw [pi_zpow_natCast]
          exact L'.smul_mem _ hu₂
        · simp only [scaleLattice, vSmul_smul, ← pi_zpow_add]
          have : -((r + 1 : Nat) : Int) + (r : Int) = -1 := by omega
          rw [this]
          exact hw₂
        · rw [hv₁, vAdd_assoc, ← vSmul_add, ← hdecomp, vSmul_smul, pi_zpow_mul_neg, vSmul_one]
    -- Since L' is a lattice, π^R L₀ ⊆ L' for some R : Nat
    rcases exists_lattice_bounds L' L₀ with ⟨a, _, ha, _⟩
    let R : Nat := if 0 ≤ a then a.toNat else 0
    have haR : a ≤ (R : Int) := by
      simp only [R]; split <;> omega
    have hL₀_sub_L' : ∀ v, L₀.mem v → L'.mem v := by
      intro v hv
      rcases hiter R v hv with ⟨u, w, hu, hw, rfl⟩
      exact L'.add_mem hu (ha w (scaleLattice_mono L₀ haR hw))
    -- Therefore L = π^m L₀
    have hL_eq : ∀ v, L.mem v ↔ scaleLattice m L₀ v := by
      intro v
      constructor
      · exact hm_sub v
      · intro hv
        have h1 : L'.mem (vSmul ((D.emb D.pi) ^ (-m)) v) := hL₀_sub_L' _ hv
        simp only [L', mkScaledLattice, scaleLattice] at h1
        have hnn : -(-m) = m := by omega
        rw [hnn, vSmul_smul, pi_zpow_mul_neg, vSmul_one] at h1
        exact h1
    refine ⟨⟨m, hL_eq⟩, ?_⟩
    -- RedIso ρ L L₀ via f = π^{-m} · -, g = π^m · -
    refine ⟨vSmul ((D.emb D.pi) ^ (-m)), vSmul ((D.emb D.pi) ^ m), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv; exact (hL_eq v).1 hv
    · intro v hv; exact (hL_eq _).2 (by simp only [scaleLattice, vSmul_smul, pi_zpow_neg_mul, vSmul_one]; exact hv)
    · intro u v _ _
      rw [vSmul_add, vAdd_neg_cancel]; exact scaleLattice_zero_mem L₀ 1
    · intro a v _
      rw [vSmul_smul, vSmul_smul, mul_comm ((D.emb D.pi) ^ (-m)) (D.emb a), vAdd_neg_cancel]
      exact scaleLattice_zero_mem L₀ 1
    · intro g v _
      rw [ρ.act_smul, vAdd_neg_cancel]; exact scaleLattice_zero_mem L₀ 1
    · intro v _
      rw [vSmul_smul, pi_zpow_mul_neg, vSmul_one, vAdd_neg_cancel]
      exact scaleLattice_zero_mem L 1
    · intro v _
      rw [vSmul_smul, pi_zpow_neg_mul, vSmul_one, vAdd_neg_cancel]
      exact scaleLattice_zero_mem L₀ 1

end Part1


-- ============================================================================
-- Section 3: Part 2 — Dimension-2 O-Basis, Bruhat-Tits Tree & Ribet's Lemma
-- ============================================================================

section Part2

variable {O K k G : Type} [CommRing O] [Field K] [Field k] [Group G]

/-- Find the minimum integer `m ≥ lo` satisfying `P m`, given `P hi` and `lo ≤ hi`. -/
private lemma exists_min_int_ge (P : Int → Prop) (lo hi : Int) (hle : lo ≤ hi) (hhi : P hi) :
    ∃ m : Int, lo ≤ m ∧ P m ∧ ∀ n : Int, lo ≤ n → P n → m ≤ n := by
  have hwalk : ∀ (d : Nat) (cur : Int),
      lo ≤ cur →
      (∀ n : Int, lo ≤ n → n < cur → ¬ P n) →
      P (cur + (d : Int)) →
      ∃ m : Int, lo ≤ m ∧ P m ∧ ∀ n : Int, lo ≤ n → P n → m ≤ n := by
    intro d
    induction d with
    | zero =>
      intro cur hle' hbelow hcur
      have h0 : cur + ((0 : Nat) : Int) = cur := by omega
      rw [h0] at hcur
      exact ⟨cur, hle', hcur, fun n hlo hn => by
        by_contra hgt
        exact hbelow n hlo (by omega) hn⟩
    | succ d ih =>
      intro cur hle' hbelow hhi'
      by_cases hcur : P cur
      · exact ⟨cur, hle', hcur, fun n hlo hn => by
          by_contra hgt
          exact hbelow n hlo (by omega) hn⟩
      · apply ih (cur + 1) (by omega)
        · intro n hlo hlt hn
          have hcase : n < cur ∨ n = cur := by omega
          rcases hcase with hlt' | rfl
          · exact hbelow n hlo hlt' hn
          · exact hcur hn
        · have : cur + 1 + (d : Int) = cur + ((d + 1 : Nat) : Int) := by omega
          rw [this]
          exact hhi'
  have hd : lo + ((hi - lo).toNat : Int) = hi := by omega
  exact hwalk (hi - lo).toNat lo (Int.le_refl lo) (fun _ h1 h2 => False.elim (by omega)) (by rw [hd]; exact hhi)

/-- Every lattice in `K^2` admits a 2-element `O`-basis `(b₁, b₂)`. -/
private lemma exists_basis_dim2 (D : DVR O K k) (L : Lattice D 2) :
    ∃ b₁ b₂ : Fin 2 → K,
      L.mem b₁ ∧ L.mem b₂ ∧
      (∀ v, L.mem v ↔ ∃ a b : O, v = vAdd (vSmul (D.emb a) b₁) (vSmul (D.emb b) b₂)) ∧
      (∀ a b : O, vAdd (vSmul (D.emb a) b₁) (vSmul (D.emb b) b₂) = vZero → a = 0 ∧ b = 0) ∧
      (∀ a b : O, scaleLattice 1 L (vAdd (vSmul (D.emb a) b₁) (vSmul (D.emb b) b₂)) ↔
        D.red a = 0 ∧ D.red b = 0) := by
  rcases L.bounded with ⟨m₁, m₂, hm₁, hm₂⟩
  -- Helper: any vector in L has valuation ≥ m₂ at every coordinate
  have hval_ge : ∀ (v : Fin 2 → K) (i : Fin 2) (n : Int) (u : O),
      L.mem v → D.red u ≠ 0 → v i = (D.emb D.pi) ^ n * D.emb u → m₂ ≤ n := by
    intro v i n u hv hu hvi
    rcases hm₂ v hv i with ⟨c, hc⟩
    have hmul : (D.emb D.pi) ^ (n - m₂) * D.emb u = D.emb c := by
      have h1 : (D.emb D.pi) ^ n * D.emb u = (D.emb D.pi) ^ m₂ * D.emb c := hvi.symm.trans hc
      have h2 := congrArg ((D.emb D.pi) ^ (-m₂) * ·) h1
      rw [← mul_assoc, ← pi_zpow_add, ← mul_assoc, pi_zpow_neg_mul, one_mul] at h2
      have : -m₂ + n = n - m₂ := by omega
      rw [this] at h2
      exact h2
    have hnn := val_nonneg_of_in_O D hu ⟨c, hmul⟩
    omega
  -- Witness vectors (π^{m₁}, 0) and (0, π^{m₁}) in L
  let e₀ : Fin 2 → K := fun i => if i.val = 0 then (D.emb D.pi) ^ m₁ else 0
  let e₁ : Fin 2 → K := fun i => if i.val = 1 then (D.emb D.pi) ^ m₁ else 0
  have he₀ : L.mem e₀ := by
    apply hm₁; intro i
    match i with
    | ⟨0, _⟩ => exact ⟨1, by simp [e₀, D.emb_one]⟩
    | ⟨1, _⟩ => exact ⟨0, by simp [e₀, D.emb_zero]⟩
  have he₁ : L.mem e₁ := by
    apply hm₁; intro i
    match i with
    | ⟨0, _⟩ => exact ⟨0, by simp [e₁, D.emb_zero]⟩
    | ⟨1, _⟩ => exact ⟨1, by simp [e₁, D.emb_one]⟩
  have hm₂_le_m₁ : m₂ ≤ m₁ :=
    hval_ge e₀ ⟨0, by decide⟩ m₁ 1 he₀ (by rw [D.red_one]; exact one_ne_zero)
      (by simp [e₀, D.emb_one])
  -- Step 1: Minimal valuation n₂ of v 1 among v ∈ L with v 0 = 0
  let P₂ : Int → Prop := fun n =>
    ∃ v : Fin 2 → K, L.mem v ∧ v ⟨0, by decide⟩ = 0 ∧
      ∃ u : O, D.red u ≠ 0 ∧ v ⟨1, by decide⟩ = (D.emb D.pi) ^ n * D.emb u
  have hP₂_m₁ : P₂ m₁ :=
    ⟨e₁, he₁, by simp [e₁], 1, by rw [D.red_one]; exact one_ne_zero, by simp [e₁, D.emb_one]⟩
  rcases exists_min_int_ge P₂ m₂ m₁ hm₂_le_m₁ hP₂_m₁ with ⟨n₂, _, ⟨b₂, hb₂_mem, hb₂_0, u₂, hu₂, hb₂_1⟩, hn₂_min⟩
  -- Every v ∈ L with v 0 = 0 is an O-multiple of b₂
  have hspan_b₂ : ∀ v : Fin 2 → K, L.mem v → v ⟨0, by decide⟩ = 0 →
      ∃ b : O, v = vSmul (D.emb b) b₂ := by
    intro v hv hv0
    by_cases hv1 : v ⟨1, by decide⟩ = 0
    · refine ⟨0, ?_⟩
      funext i
      match i with
      | ⟨0, _⟩ => simp only [vSmul, D.emb_zero, zero_mul]; exact hv0
      | ⟨1, _⟩ => simp only [vSmul, D.emb_zero, zero_mul]; exact hv1
    · rcases D.val_decomp (v ⟨1, by decide⟩) hv1 with ⟨n, u, hu, hvn⟩
      have hn_ge_m₂ : m₂ ≤ n := hval_ge v ⟨1, by decide⟩ n u hv hu hvn
      have hn_ge : n₂ ≤ n := hn₂_min n hn_ge_m₂ ⟨v, hv, hv0, u, hu, hvn⟩
      rcases in_O_div_of_val_le D hu₂ hu hb₂_1 hvn hn_ge with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      funext i
      match i with
      | ⟨0, _⟩ => simp only [vSmul]; rw [hv0, hb₂_0, mul_zero]
      | ⟨1, _⟩ => simp only [vSmul]; exact hb
  -- Step 2: Minimal valuation n₁ of v 0 among v ∈ L
  let P₁ : Int → Prop := fun n =>
    ∃ v : Fin 2 → K, L.mem v ∧
      ∃ u : O, D.red u ≠ 0 ∧ v ⟨0, by decide⟩ = (D.emb D.pi) ^ n * D.emb u
  have hP₁_m₁ : P₁ m₁ :=
    ⟨e₀, he₀, 1, by rw [D.red_one]; exact one_ne_zero, by simp [e₀, D.emb_one]⟩
  rcases exists_min_int_ge P₁ m₂ m₁ hm₂_le_m₁ hP₁_m₁ with ⟨n₁, _, ⟨b₁, hb₁_mem, u₁, hu₁, hb₁_0⟩, hn₁_min⟩
  -- Every v ∈ L is an O-linear combination of b₁ and b₂
  have hmem_iff : ∀ v, L.mem v ↔ ∃ a b : O, v = vAdd (vSmul (D.emb a) b₁) (vSmul (D.emb b) b₂) := by
    intro v
    constructor
    · intro hv
      by_cases hv0 : v ⟨0, by decide⟩ = 0
      · rcases hspan_b₂ v hv hv0 with ⟨b, hb⟩
        exact ⟨0, b, by rw [D.emb_zero, vSmul_zero, vZero_add]; exact hb⟩
      · rcases D.val_decomp (v ⟨0, by decide⟩) hv0 with ⟨n, u, hu, hvn⟩
        have hn_ge_m₂ : m₂ ≤ n := hval_ge v ⟨0, by decide⟩ n u hv hu hvn
        have hn_ge : n₁ ≤ n := hn₁_min n hn_ge_m₂ ⟨v, hv, u, hu, hvn⟩
        rcases in_O_div_of_val_le D hu₁ hu hb₁_0 hvn hn_ge with ⟨a, ha⟩
        let w := vAdd v (vNeg (vSmul (D.emb a) b₁))
        have hw_mem : L.mem w := lat_sub_mem L hv (L.smul_mem a hb₁_mem)
        have hw0 : w ⟨0, by decide⟩ = 0 := by
          simp only [w, vAdd, vNeg, vSmul, ha, add_neg_cancel]
        rcases hspan_b₂ w hw_mem hw0 with ⟨b, hb⟩
        refine ⟨a, b, ?_⟩
        have h1 : v = vAdd w (vSmul (D.emb a) b₁) := (vAdd_neg_add_cancel v _).symm
        rw [h1, hb, vAdd_comm]
    · rintro ⟨a, b, rfl⟩
      exact L.add_mem (L.smul_mem a hb₁_mem) (L.smul_mem b hb₂_mem)
  -- Linear independence over O
  have hindep : ∀ a b : O, vAdd (vSmul (D.emb a) b₁) (vSmul (D.emb b) b₂) = vZero → a = 0 ∧ b = 0 := by
    intro a b h
    have h0 := congrFun h ⟨0, by decide⟩
    simp only [vAdd, vSmul, vZero, hb₂_0, mul_zero, add_zero] at h0
    have hb1_ne : b₁ ⟨0, by decide⟩ ≠ 0 := by
      rw [hb₁_0]; exact mul_ne_zero (pi_zpow_ne_zero D n₁) (emb_ne_zero_of_red_ne_zero D hu₁)
    have ha0 : D.emb a = 0 := (mul_eq_zero.mp h0).resolve_right hb1_ne
    have ha : a = 0 := D.emb_inj (by rw [ha0, D.emb_zero])
    have h1 := congrFun h ⟨1, by decide⟩
    simp only [vAdd, vSmul, vZero, ha0, zero_mul, zero_add] at h1
    have hb2_ne : b₂ ⟨1, by decide⟩ ≠ 0 := by
      rw [hb₂_1]; exact mul_ne_zero (pi_zpow_ne_zero D n₂) (emb_ne_zero_of_red_ne_zero D hu₂)
    have hb0 : D.emb b = 0 := (mul_eq_zero.mp h1).resolve_right hb2_ne
    exact ⟨ha, D.emb_inj (by rw [hb0, D.emb_zero])⟩
  -- Mod-π membership criterion
  have hmod : ∀ a b : O,
      scaleLattice 1 L (vAdd (vSmul (D.emb a) b₁) (vSmul (D.emb b) b₂)) ↔
        D.red a = 0 ∧ D.red b = 0 := by
    intro a b
    constructor
    · intro h
      rcases (hmem_iff _).1 h with ⟨a', b', hab'⟩
      have hmul := congrArg (vSmul (D.emb D.pi)) hab'
      rw [vSmul_smul, pi_mul_pi_zpow_neg1, vSmul_one, vSmul_add, vSmul_smul, vSmul_smul] at hmul
      have hdiff : vAdd (vSmul (D.emb (a - D.pi * a')) b₁) (vSmul (D.emb (b - D.pi * b')) b₂) = vZero := by
        rw [emb_sub, emb_sub, D.emb_mul, D.emb_mul]
        funext i
        have hi := congrFun hmul i
        simp only [vAdd, vSmul, vZero] at hi ⊢
        rw [sub_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg, add_add_add_comm, ← neg_add, hi, add_neg_cancel]
      rcases hindep _ _ hdiff with ⟨ha', hb'⟩
      exact ⟨(D.ker_red a).2 ⟨a', sub_eq_zero.mp ha'⟩, (D.ker_red b).2 ⟨b', sub_eq_zero.mp hb'⟩⟩
    · rintro ⟨ha, hb⟩
      rcases (D.ker_red a).1 ha with ⟨a', rfl⟩
      rcases (D.ker_red b).1 hb with ⟨b', rfl⟩
      apply (hmem_iff _).2
      refine ⟨a', b', ?_⟩
      simp only [vSmul_add, vSmul_smul, D.emb_mul]
      rw [← mul_assoc, pi_zpow_neg1_mul_pi, one_mul, ← mul_assoc, pi_zpow_neg1_mul_pi, one_mul]
  exact ⟨b₁, b₂, hb₁_mem, hb₂_mem, hmem_iff, hindep, hmod⟩

/-- Every proper nonzero mod-`π` subspace of a 2D lattice `L` is 1-dimensional mod `π L`. -/
private lemma redSubspace_dim1 (D : DVR O K k) (L : Lattice D 2) (W : RedSubspace L)
    (hW : W.IsProperNonzero) :
    ∃ v₀ : Fin 2 → K, W.mem v₀ ∧ ¬ scaleLattice 1 L v₀ ∧
      ∀ v : Fin 2 → K, W.mem v ↔
        ∃ c : O, scaleLattice 1 L (vAdd v (vNeg (vSmul (D.emb c) v₀))) := by
  rcases exists_basis_dim2 D L with ⟨b₁, b₂, hb₁, hb₂, hmem, _, hmod⟩
  rcases hW with ⟨⟨v₀, hv₀_W, hv₀_notpi⟩, ⟨v_out, hv_out_L, hv_out_notW⟩⟩
  refine ⟨v₀, hv₀_W, hv₀_notpi, ?_⟩
  rcases (hmem v₀).1 (W.sub_L v₀ hv₀_W) with ⟨a₀, b₀, hv₀_eq⟩
  have hab₀_ne : D.red a₀ ≠ 0 ∨ D.red b₀ ≠ 0 := by
    by_contra hboth
    have ha0 : D.red a₀ = 0 := by by_contra h; exact hboth (Or.inl h)
    have hb0 : D.red b₀ = 0 := by by_contra h; exact hboth (Or.inr h)
    exact hv₀_notpi (by rw [hv₀_eq]; exact (hmod a₀ b₀).2 ⟨ha0, hb0⟩)
  intro v
  constructor
  · intro hv_W
    rcases (hmem v).1 (W.sub_L v hv_W) with ⟨a, b, hv_eq⟩
    -- Determinant a₀ * b - b₀ * a must vanish mod π
    have hdet : D.red (a₀ * b - b₀ * a) = 0 := by
      by_contra hdet_ne
      rcases unit_of_red_ne_zero D hdet_ne with ⟨dinv, hdinv⟩
      -- Then b₁ and b₂ are both in W, contradicting hv_out_notW
      have hb₁_W : W.mem b₁ := by
        have hcomb : vAdd (vSmul (D.emb (dinv * b)) v₀) (vSmul (D.emb (-(dinv * b₀))) v) = b₁ := by
          rw [hv₀_eq, hv_eq]
          funext i
          simp only [vAdd, vSmul, emb_neg, D.emb_mul]
          have hcalc : D.emb dinv * D.emb b * (D.emb a₀ * b₁ i + D.emb b₀ * b₂ i) +
              -(D.emb dinv * D.emb b₀) * (D.emb a * b₁ i + D.emb b * b₂ i) =
              D.emb (dinv * (a₀ * b - b₀ * a)) * b₁ i := by
            rw [D.emb_mul, emb_sub, D.emb_mul, D.emb_mul]
            rw [mul_add, mul_add, neg_mul, neg_mul]
            have h1 : D.emb dinv * D.emb b * (D.emb a₀ * b₁ i) +
                D.emb dinv * D.emb b * (D.emb b₀ * b₂ i) +
                (-(D.emb dinv * D.emb b₀ * (D.emb a * b₁ i)) +
                 -(D.emb dinv * D.emb b₀ * (D.emb b * b₂ i))) =
                (D.emb dinv * D.emb b * (D.emb a₀ * b₁ i) +
                 -(D.emb dinv * D.emb b₀ * (D.emb a * b₁ i))) +
                (D.emb dinv * D.emb b * (D.emb b₀ * b₂ i) +
                 -(D.emb dinv * D.emb b₀ * (D.emb b * b₂ i))) :=
              add_add_add_comm _ _ _ _
            rw [h1]
            have hcancel : D.emb dinv * D.emb b * (D.emb b₀ * b₂ i) +
                -(D.emb dinv * D.emb b₀ * (D.emb b * b₂ i)) = 0 := by
              have hsame : D.emb dinv * D.emb b * (D.emb b₀ * b₂ i) =
                  D.emb dinv * D.emb b₀ * (D.emb b * b₂ i) := by
                rw [mul_assoc, mul_assoc, mul_left_comm (D.emb b) (D.emb b₀)]
              rw [hsame, add_neg_cancel]
            rw [hcancel, add_zero]
            have hterm : D.emb dinv * D.emb b * (D.emb a₀ * b₁ i) +
                -(D.emb dinv * D.emb b₀ * (D.emb a * b₁ i)) =
                D.emb dinv * (D.emb a₀ * D.emb b - D.emb b₀ * D.emb a) * b₁ i := by
              rw [mul_sub, sub_mul, sub_eq_add_neg]
              congr 1
              · rw [mul_assoc, mul_assoc, mul_assoc, mul_left_comm (D.emb b) (D.emb a₀)]
              · rw [mul_assoc, mul_assoc, mul_assoc]
            exact hterm
          rw [hcalc, mul_comm dinv, hdinv, D.emb_one, one_mul]
        rw [← hcomb]
        exact W.add_mem (W.smul_mem _ hv₀_W) (W.smul_mem _ hv_W)
      have hb₂_W : W.mem b₂ := by
        have hcomb : vAdd (vSmul (D.emb (-(dinv * a))) v₀) (vSmul (D.emb (dinv * a₀)) v) = b₂ := by
          rw [hv₀_eq, hv_eq]
          funext i
          simp only [vAdd, vSmul, emb_neg, D.emb_mul]
          have hcalc : -(D.emb dinv * D.emb a) * (D.emb a₀ * b₁ i + D.emb b₀ * b₂ i) +
              D.emb dinv * D.emb a₀ * (D.emb a * b₁ i + D.emb b * b₂ i) =
              D.emb (dinv * (a₀ * b - b₀ * a)) * b₂ i := by
            rw [D.emb_mul, emb_sub, D.emb_mul, D.emb_mul]
            rw [mul_add, mul_add, neg_mul, neg_mul]
            have h1 : (-(D.emb dinv * D.emb a * (D.emb a₀ * b₁ i)) +
                 -(D.emb dinv * D.emb a * (D.emb b₀ * b₂ i))) +
                (D.emb dinv * D.emb a₀ * (D.emb a * b₁ i) +
                 D.emb dinv * D.emb a₀ * (D.emb b * b₂ i)) =
                (-(D.emb dinv * D.emb a * (D.emb a₀ * b₁ i)) +
                 D.emb dinv * D.emb a₀ * (D.emb a * b₁ i)) +
                (-(D.emb dinv * D.emb a * (D.emb b₀ * b₂ i)) +
                 D.emb dinv * D.emb a₀ * (D.emb b * b₂ i)) :=
              add_add_add_comm _ _ _ _
            rw [h1]
            have hcancel : -(D.emb dinv * D.emb a * (D.emb a₀ * b₁ i)) +
                D.emb dinv * D.emb a₀ * (D.emb a * b₁ i) = 0 := by
              have hsame : D.emb dinv * D.emb a * (D.emb a₀ * b₁ i) =
                  D.emb dinv * D.emb a₀ * (D.emb a * b₁ i) := by
                rw [mul_assoc, mul_assoc, mul_left_comm (D.emb a) (D.emb a₀)]
              rw [hsame, neg_add_cancel]
            rw [hcancel, zero_add, add_comm]
            rw [mul_sub, sub_mul, sub_eq_add_neg]
            congr 1
            · rw [mul_assoc, mul_assoc, mul_assoc]
            · rw [mul_assoc, mul_assoc, mul_assoc, mul_left_comm (D.emb a) (D.emb b₀)]
          rw [hcalc, mul_comm dinv, hdinv, D.emb_one, one_mul]
        rw [← hcomb]
        exact W.add_mem (W.smul_mem _ hv₀_W) (W.smul_mem _ hv_W)
      rcases (hmem v_out).1 hv_out_L with ⟨x, y, rfl⟩
      exact hv_out_notW (W.add_mem (W.smul_mem x hb₁_W) (W.smul_mem y hb₂_W))
    -- Now D.red (a₀ * b - b₀ * a) = 0, so (a, b) ≡ c * (a₀, b₀) mod π
    rcases hab₀_ne with ha₀_ne | hb₀_ne
    · rcases unit_of_red_ne_zero D ha₀_ne with ⟨a₀_inv, ha₀_inv⟩
      refine ⟨a * a₀_inv, ?_⟩
      have hdiff : vAdd v (vNeg (vSmul (D.emb (a * a₀_inv)) v₀)) =
          vAdd (vSmul (D.emb (a - a * a₀_inv * a₀)) b₁) (vSmul (D.emb (b - a * a₀_inv * b₀)) b₂) := by
        rw [hv_eq, hv₀_eq]
        funext i
        simp only [vAdd, vNeg, vSmul, emb_sub, D.emb_mul]
        rw [mul_add, neg_add, add_add_add_comm, sub_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg]
        congr 1 <;> rw [← mul_assoc]
      rw [hdiff]
      apply (hmod _ _).2
      have hred_inv : D.red a₀ * D.red a₀_inv = 1 := by rw [← D.red_mul, ha₀_inv, D.red_one]
      constructor
      · rw [red_sub, D.red_mul, D.red_mul, mul_assoc, mul_comm (D.red a₀_inv), hred_inv, mul_one, sub_self]
      · have hdet' : D.red a₀ * D.red b = D.red b₀ * D.red a := by
          rw [red_sub, D.red_mul, D.red_mul] at hdet; exact sub_eq_zero.mp hdet
        rw [red_sub, D.red_mul, D.red_mul]
        apply sub_eq_zero.mpr
        calc D.red b = 1 * D.red b := (one_mul _).symm
          _ = (D.red a₀_inv * D.red a₀) * D.red b := by rw [mul_comm (D.red a₀_inv), hred_inv]
          _ = D.red a₀_inv * (D.red a₀ * D.red b) := mul_assoc _ _ _
          _ = D.red a₀_inv * (D.red b₀ * D.red a) := by rw [hdet']
          _ = D.red a * D.red a₀_inv * D.red b₀ := by
              rw [mul_comm (D.red b₀), mul_left_comm, mul_comm (D.red a₀_inv), mul_assoc,
                  mul_comm (D.red b₀), ← mul_assoc]
    · rcases unit_of_red_ne_zero D hb₀_ne with ⟨b₀_inv, hb₀_inv⟩
      refine ⟨b * b₀_inv, ?_⟩
      have hdiff : vAdd v (vNeg (vSmul (D.emb (b * b₀_inv)) v₀)) =
          vAdd (vSmul (D.emb (a - b * b₀_inv * a₀)) b₁) (vSmul (D.emb (b - b * b₀_inv * b₀)) b₂) := by
        rw [hv_eq, hv₀_eq]
        funext i
        simp only [vAdd, vNeg, vSmul, emb_sub, D.emb_mul]
        rw [mul_add, neg_add, add_add_add_comm, sub_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg]
        congr 1 <;> rw [← mul_assoc]
      rw [hdiff]
      apply (hmod _ _).2
      have hred_inv : D.red b₀ * D.red b₀_inv = 1 := by rw [← D.red_mul, hb₀_inv, D.red_one]
      constructor
      · have hdet' : D.red a₀ * D.red b = D.red b₀ * D.red a := by
          rw [red_sub, D.red_mul, D.red_mul] at hdet; exact sub_eq_zero.mp hdet
        rw [red_sub, D.red_mul, D.red_mul]
        apply sub_eq_zero.mpr
        calc D.red a = 1 * D.red a := (one_mul _).symm
          _ = (D.red b₀_inv * D.red b₀) * D.red a := by rw [mul_comm (D.red b₀_inv), hred_inv]
          _ = D.red b₀_inv * (D.red b₀ * D.red a) := mul_assoc _ _ _
          _ = D.red b₀_inv * (D.red a₀ * D.red b) := by rw [← hdet']
          _ = D.red b * D.red b₀_inv * D.red a₀ := by
              rw [mul_comm (D.red a₀), mul_left_comm, mul_comm (D.red b₀_inv), mul_assoc,
                  mul_comm (D.red a₀), ← mul_assoc]
      · rw [red_sub, D.red_mul, D.red_mul, mul_assoc, mul_comm (D.red b₀_inv), hred_inv, mul_one, sub_self]
  · rintro ⟨c, hc⟩
    have h1 : v = vAdd (vAdd v (vNeg (vSmul (D.emb c) v₀))) (vSmul (D.emb c) v₀) :=
      (vAdd_neg_add_cancel v _).symm
    rw [h1]
    exact W.add_mem (W.contains_piL _ hc) (W.smul_mem c hv₀_W)

/-- Part 2A: Neighbor-submodule bijection in dimension 2. -/
private theorem part2A_correspondence (D : DVR O K k) (ρ : LinRep G K 2)
    (L : Lattice D 2) (_hL : IsGInvariant ρ L) :
    (∀ (L' : Lattice D 2), IsGInvariant ρ L' → IsSubNeighbor L L' →
      ∃ W : RedSubspace L, W.IsGInvariant ρ ∧ W.IsProperNonzero ∧ ∀ v, W.mem v ↔ L'.mem v) ∧
    (∀ (W : RedSubspace L), W.IsGInvariant ρ → W.IsProperNonzero →
      ∃ L' : Lattice D 2, IsGInvariant ρ L' ∧ IsSubNeighbor L L' ∧ ∀ v, L'.mem v ↔ W.mem v) := by
  constructor
  · intro L' hL' ⟨hpi, hsub, hne1, hne2⟩
    refine ⟨{ mem := L'.mem
              contains_piL := hpi
              sub_L := hsub
              add_mem := L'.add_mem
              smul_mem := L'.smul_mem }, hL', ⟨hne1, hne2⟩, fun _ => Iff.rfl⟩
  · intro W hW ⟨hne1, hne2⟩
    rcases L.bounded with ⟨m₁, m₂, hm₁, hm₂⟩
    refine ⟨{ mem := W.mem
              zero_mem := W.contains_piL vZero (scaleLattice_zero_mem L 1)
              add_mem := W.add_mem
              smul_mem := W.smul_mem
              bounded := ⟨m₁ + 1, m₂, ?_, ?_⟩ }, hW, ⟨W.contains_piL, W.sub_L, hne1, hne2⟩, fun _ => Iff.rfl⟩
    · intro v hv
      apply W.contains_piL
      apply hm₁
      intro i
      rcases hv i with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      simp only [vSmul, ha, ← mul_assoc, ← pi_zpow_add]
      have : -1 + (m₁ + 1) = m₁ := by omega
      rw [this]
    · intro v hv
      exact hm₂ v (W.sub_L v hv)

/-- Part 2B: Geodesic convexity in the Bruhat-Tits tree. -/
private theorem part2B_geodesic (D : DVR O K k) (ρ : LinRep G K 2)
    (L₁ L₂ : Lattice D 2) (hL₁ : IsGInvariant ρ L₁) (hL₂ : IsGInvariant ρ L₂)
    (hsub : LatSub L₁ L₂) (hnotpi : ∃ v, L₁.mem v ∧ ¬ scaleLattice 1 L₂ v) :
    ∃ (dist : Nat) (M : Fin (dist + 1) → Lattice D 2),
      (∀ v, (M ⟨0, Nat.zero_lt_succ dist⟩).mem v ↔ L₂.mem v) ∧
      (∀ v, (M ⟨dist, Nat.lt_succ_self dist⟩).mem v ↔ L₁.mem v) ∧
      (∀ j, IsGInvariant ρ (M j)) ∧
      (∀ j : Fin dist,
        IsSubNeighbor (M ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                      (M ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) := by
  -- Find minimal dist : Nat such that π^dist L₂ ⊆ L₁
  rcases exists_lattice_bounds L₁ L₂ with ⟨a, _, ha, _⟩
  let hi : Nat := if 0 ≤ a then a.toNat else 0
  have ha_le : a ≤ (hi : Int) := by simp only [hi]; split <;> omega
  have hhi : ∀ v, scaleLattice (hi : Int) L₂ v → L₁.mem v :=
    fun v hv => ha v (scaleLattice_mono L₂ ha_le hv)
  -- Find smallest dist ≤ hi with ∀ v, scaleLattice dist L₂ v → L₁.mem v
  let P : Int → Prop := fun n => ∀ v, scaleLattice n L₂ v → L₁.mem v
  rcases exists_min_int_ge P 0 (hi : Int) (by omega) hhi with ⟨distZ, hdistZ_nn, hdist_sub, hdist_min⟩
  let dist : Nat := distZ.toNat
  have hdist_eq : (dist : Int) = distZ := Int.toNat_of_nonneg hdistZ_nn
  -- Define M_j = L₁ + π^j L₂
  let mkM : Nat → Lattice D 2 := fun j =>
    { mem := fun v => ∃ u w, L₁.mem u ∧ scaleLattice (j : Int) L₂ w ∧ v = vAdd u w
      zero_mem := ⟨vZero, vZero, L₁.zero_mem, scaleLattice_zero_mem L₂ _, (vAdd_zero _).symm⟩
      add_mem := fun ⟨u₁, w₁, hu₁, hw₁, hv₁⟩ ⟨u₂, w₂, hu₂, hw₂, hv₂⟩ =>
        ⟨vAdd u₁ u₂, vAdd w₁ w₂, L₁.add_mem hu₁ hu₂, scaleLattice_add_mem L₂ _ hw₁ hw₂, by
          rw [hv₁, hv₂]; funext i; exact add_add_add_comm _ _ _ _⟩
      smul_mem := fun c _ ⟨u, w, hu, hw, hv⟩ =>
        ⟨vSmul (D.emb c) u, vSmul (D.emb c) w, L₁.smul_mem c hu, scaleLattice_smul_mem L₂ _ c hw, by
          rw [hv, vSmul_add]⟩
      bounded := by
        rcases L₁.bounded with ⟨a₁, _, ha₁, _⟩
        rcases L₂.bounded with ⟨_, b₂, _, hb₂⟩
        refine ⟨a₁, b₂, ?_, ?_⟩
        · intro v hv
          exact ⟨v, vZero, ha₁ v hv, scaleLattice_zero_mem L₂ _, (vAdd_zero v).symm⟩
        · intro v ⟨u, w, hu, hw, hv⟩
          rw [hv]
          apply hb₂
          exact L₂.add_mem (hsub u hu) ((scaleLattice_zero_eq L₂ w).1 (scaleLattice_mono L₂ (by omega) hw)) }
  refine ⟨dist, fun j => mkM j.val, ?_, ?_, ?_, ?_⟩
  · -- M 0 = L₂
    intro v
    constructor
    · rintro ⟨u, w, hu, hw, hv⟩
      rw [hv]
      exact L₂.add_mem (hsub u hu) ((scaleLattice_zero_eq L₂ w).1 hw)
    · intro hv
      exact ⟨vZero, v, L₁.zero_mem, (scaleLattice_zero_eq L₂ v).2 hv, (vZero_add v).symm⟩
  · -- M dist = L₁
    intro v
    constructor
    · rintro ⟨u, w, hu, hw, hv⟩
      rw [hv]; rw [hdist_eq] at hw
      exact L₁.add_mem hu (hdist_sub w hw)
    · intro hv
      exact ⟨v, vZero, hv, scaleLattice_zero_mem L₂ _, (vAdd_zero v).symm⟩
  · -- Each M j is G-invariant
    intro j g v ⟨u, w, hu, hw, hv⟩
    rw [hv]
    refine ⟨ρ.act g u, ρ.act g w, hL₁ g u hu, ?_, ρ.act_add g u w⟩
    exact scaleLattice_isGInvariant ρ L₂ hL₂ (j.val : Int) g w hw
  · -- Each step (M j, M (j+1)) is a proper sub-neighbor
    intro j
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- π M_j ⊆ M_{j+1}
      intro v hv
      rcases hv with ⟨u, w, hu, hw, hv⟩
      have hmul := congrArg (vSmul (D.emb D.pi)) hv
      rw [vSmul_smul, pi_mul_pi_zpow_neg1, vSmul_one, vSmul_add] at hmul
      refine ⟨vSmul (D.emb D.pi) u, vSmul (D.emb D.pi) w, L₁.smul_mem D.pi hu, ?_, hmul⟩
      simp only [scaleLattice, vSmul_smul, pi_zpow_mul_pi]
      have : -((j.val + 1 : Nat) : Int) + 1 = -(j.val : Int) := by omega
      rw [this]
      exact hw
    · -- M_{j+1} ⊆ M_j
      intro v ⟨u, w, hu, hw, hv⟩
      exact ⟨u, w, hu, scaleLattice_mono L₂ (by dsimp; omega) hw, hv⟩
    · -- ∃ v ∈ M_{j+1} \ π M_j
      rcases hnotpi with ⟨v, hv₁, hv_notpi⟩
      refine ⟨v, ⟨v, vZero, hv₁, scaleLattice_zero_mem L₂ _, (vAdd_zero v).symm⟩, ?_⟩
      intro hpi
      apply hv_notpi
      rcases hpi with ⟨u, w, hu, hw, hEq⟩
      have hL₂_mem : L₂.mem (vSmul ((D.emb D.pi) ^ (-1 : Int)) v) := by
        rw [hEq]
        exact L₂.add_mem (hsub u hu) ((scaleLattice_zero_eq L₂ w).1 (scaleLattice_mono L₂ (by omega) hw))
      exact hL₂_mem
    · -- ∃ v ∈ M_j \ M_{j+1}
      by_contra hall
      have hstep : ∀ v, scaleLattice (j.val : Int) L₂ v →
          ∃ u w, L₁.mem u ∧ scaleLattice ((j.val + 1 : Nat) : Int) L₂ w ∧ v = vAdd u w := by
        intro v hv
        by_contra hnot
        exact hall ⟨v, ⟨vZero, v, L₁.zero_mem, hv, (vZero_add v).symm⟩, hnot⟩
      -- By induction on r, π^j L₂ ⊆ L₁ + π^{j + r} L₂ for all r
      have hiter : ∀ (r : Nat) (v : Fin 2 → K), scaleLattice (j.val : Int) L₂ v →
          ∃ u w, L₁.mem u ∧ scaleLattice ((j.val + r : Nat) : Int) L₂ w ∧ v = vAdd u w := by
        intro r
        induction r with
        | zero =>
          intro v hv
          exact ⟨vZero, v, L₁.zero_mem, hv, (vZero_add v).symm⟩
        | succ r ih =>
          intro v hv
          rcases ih v hv with ⟨u₁, w₁, hu₁, hw₁, rfl⟩
          -- w₁ ∈ π^{j+r} L₂, so π^{-r} w₁ ∈ π^j L₂
          have hw₁' : scaleLattice (j.val : Int) L₂ (vSmul ((D.emb D.pi) ^ (-(r : Int))) w₁) := by
            simp only [scaleLattice, vSmul_smul, ← pi_zpow_add]
            have : -(j.val : Int) + -(r : Int) = -((j.val + r : Nat) : Int) := by omega
            rw [this]
            exact hw₁
          rcases hstep _ hw₁' with ⟨u₂, w₂, hu₂, hw₂, hdec⟩
          refine ⟨vAdd u₁ (vSmul ((D.emb D.pi) ^ (r : Int)) u₂),
                  vSmul ((D.emb D.pi) ^ (r : Int)) w₂, ?_, ?_, ?_⟩
          · apply L₁.add_mem hu₁
            rw [pi_zpow_natCast]
            exact L₁.smul_mem _ hu₂
          · simp only [scaleLattice, vSmul_smul, ← pi_zpow_add]
            have : -((j.val + (r + 1) : Nat) : Int) + (r : Int) = -((j.val + 1 : Nat) : Int) := by omega
            rw [this]
            exact hw₂
          · rw [vAdd_assoc, ← vSmul_add, ← hdec, vSmul_smul, pi_zpow_mul_neg, vSmul_one]
      -- Take r = dist - j.val
      have hj_sub : P (j.val : Int) := by
        intro v hv
        rcases hiter (dist - j.val) v hv with ⟨u, w, hu, hw, rfl⟩
        have hsum : j.val + (dist - j.val) = dist := Nat.add_sub_cancel' (Nat.le_of_lt j.isLt)
        rw [hsum, hdist_eq] at hw
        exact L₁.add_mem hu (hdist_sub w hw)
      have hle_min := hdist_min (j.val : Int) (by omega) hj_sub
      have hj_lt : (j.val : Int) < distZ := by omega
      omega

/-- Part 2C: Shape trichotomy (≥ 3 distinct neighbors in X_V^G implies scalar action mod π
    and every Bruhat-Tits neighbor is G-invariant). -/
private theorem part2C_trichotomy (D : DVR O K k) (ρ : LinRep G K 2)
    (L : Lattice D 2) (hL : IsGInvariant ρ L)
    (h3 : ∃ L₁ L₂ L₃ : Lattice D 2,
      IsGInvariant ρ L₁ ∧ IsGInvariant ρ L₂ ∧ IsGInvariant ρ L₃ ∧
      IsSubNeighbor L L₁ ∧ IsSubNeighbor L L₂ ∧ IsSubNeighbor L L₃ ∧
      (¬ ∀ v, L₁.mem v ↔ L₂.mem v) ∧
      (¬ ∀ v, L₁.mem v ↔ L₃.mem v) ∧
      (¬ ∀ v, L₂.mem v ↔ L₃.mem v)) :
    RedScalarAction ρ L ∧ (∀ L' : Lattice D 2, IsSubNeighbor L L' → IsGInvariant ρ L') := by
  rcases h3 with ⟨L₁, L₂, L₃, hL₁, hL₂, hL₃, hN₁, hN₂, hN₃, hne12, hne13, hne23⟩
  rcases (part2A_correspondence D ρ L hL).1 L₁ hL₁ hN₁ with ⟨W₁, hW₁_inv, hW₁_prop, hW₁_eq⟩
  rcases (part2A_correspondence D ρ L hL).1 L₂ hL₂ hN₂ with ⟨W₂, hW₂_inv, hW₂_prop, hW₂_eq⟩
  rcases (part2A_correspondence D ρ L hL).1 L₃ hL₃ hN₃ with ⟨W₃, hW₃_inv, hW₃_prop, hW₃_eq⟩
  rcases redSubspace_dim1 D L W₁ hW₁_prop with ⟨v₁, hv₁_W, hv₁_npi, hW₁_span⟩
  rcases redSubspace_dim1 D L W₂ hW₂_prop with ⟨v₂, hv₂_W, hv₂_npi, hW₂_span⟩
  rcases redSubspace_dim1 D L W₃ hW₃_prop with ⟨v₃, hv₃_W, hv₃_npi, hW₃_span⟩
  have hv₁_L : L.mem v₁ := W₁.sub_L v₁ hv₁_W
  have hv₂_L : L.mem v₂ := W₂.sub_L v₂ hv₂_W
  have hv₃_L : L.mem v₃ := W₃.sub_L v₃ hv₃_W
  -- Helper: if W_i and W_j are distinct, then v_i ∉ W_j
  have hnot_in : ∀ (Wi Wj : RedSubspace L) (vi : Fin 2 → K),
      Wi.IsProperNonzero → Wj.IsProperNonzero →
      (∀ v, Wi.mem v ↔ ∃ c : O, scaleLattice 1 L (vAdd v (vNeg (vSmul (D.emb c) vi)))) →
      (¬ ∀ v, Wi.mem v ↔ Wj.mem v) →
      ¬ Wj.mem vi := by
    intro Wi Wj vi hWi_p hWj_p hWi_sp hneq hvi_Wj
    -- If vi ∈ Wj, then Wi ⊆ Wj; since both are 1-dim mod π, Wi = Wj!
    rcases redSubspace_dim1 D L Wj hWj_p with ⟨vj, hvj_W, hvj_npi, hWj_sp⟩
    rcases (hWj_sp vi).1 hvi_Wj with ⟨c, hc⟩
    -- c must be a unit mod π, else vi ∈ π L
    have hc_ne : D.red c ≠ 0 := by
      intro hc0
      rcases (D.ker_red c).1 hc0 with ⟨c', rfl⟩
      have hcvj : scaleLattice 1 L (vSmul (D.emb (D.pi * c')) vj) := by
        simp only [scaleLattice, D.emb_mul, vSmul_smul]
        rw [← mul_assoc, pi_zpow_neg1_mul_pi, one_mul]
        exact L.smul_mem c' (Wj.sub_L vj hvj_W)
      have hvi_pi : scaleLattice 1 L vi := by
        have h1 := scaleLattice_add_mem L 1 hc hcvj
        rw [vAdd_neg_add_cancel] at h1
        exact h1
      rcases hWi_p.1 with ⟨x, hx_W, hx_npi⟩
      rcases (hWi_sp x).1 hx_W with ⟨d, hd⟩
      have hdx : scaleLattice 1 L x := by
        have h1 := scaleLattice_add_mem L 1 hd (scaleLattice_smul_mem L 1 d hvi_pi)
        rw [vAdd_neg_add_cancel] at h1
        exact h1
      exact hx_npi hdx
    rcases unit_of_red_ne_zero D hc_ne with ⟨cinv, hcinv⟩
    -- Then vj ≡ cinv * vi mod π L, so Wj ⊆ Wi
    have hvj_Wi : Wi.mem vj := by
      apply (hWi_sp vj).2
      refine ⟨cinv, ?_⟩
      have h1 := scaleLattice_smul_mem L 1 cinv (scaleLattice_neg_mem L 1 hc)
      have h2 : vSmul (D.emb cinv) (vNeg (vAdd vi (vNeg (vSmul (D.emb c) vj)))) =
          vAdd vj (vNeg (vSmul (D.emb cinv) vi)) := by
        rw [vNeg_add, vNeg_neg, vSmul_add, vSmul_neg, vSmul_smul, ← D.emb_mul, mul_comm cinv c, hcinv, D.emb_one, vSmul_one, vAdd_comm]
      rw [h2] at h1
      exact h1
    apply hneq
    intro v
    constructor
    · intro hv
      rcases (hWi_sp v).1 hv with ⟨d, hd⟩
      have h1 : v = vAdd (vAdd v (vNeg (vSmul (D.emb d) vi))) (vSmul (D.emb d) vi) := (vAdd_neg_add_cancel v _).symm
      rw [h1]
      exact Wj.add_mem (Wj.contains_piL _ hd) (Wj.smul_mem d hvi_Wj)
    · intro hv
      rcases (hWj_sp v).1 hv with ⟨d, hd⟩
      have h1 : v = vAdd (vAdd v (vNeg (vSmul (D.emb d) vj))) (vSmul (D.emb d) vj) := (vAdd_neg_add_cancel v _).symm
      rw [h1]
      exact Wi.add_mem (Wi.contains_piL _ hd) (Wi.smul_mem d hvj_Wi)
  have hWne12 : ¬ ∀ v, W₁.mem v ↔ W₂.mem v := fun h => hne12 (fun v => by rw [← hW₁_eq, ← hW₂_eq]; exact h v)
  have hWne13 : ¬ ∀ v, W₁.mem v ↔ W₃.mem v := fun h => hne13 (fun v => by rw [← hW₁_eq, ← hW₃_eq]; exact h v)
  have hWne23 : ¬ ∀ v, W₂.mem v ↔ W₃.mem v := fun h => hne23 (fun v => by rw [← hW₂_eq, ← hW₃_eq]; exact h v)
  have hv₁_nW₂ : ¬ W₂.mem v₁ := hnot_in W₁ W₂ v₁ hW₁_prop hW₂_prop hW₁_span hWne12
  have hv₂_nW₁ : ¬ W₁.mem v₂ := hnot_in W₂ W₁ v₂ hW₂_prop hW₁_prop hW₂_span (fun h => hWne12 (fun v => (h v).symm))
  have hv₃_nW₁ : ¬ W₁.mem v₃ := hnot_in W₃ W₁ v₃ hW₃_prop hW₁_prop hW₃_span (fun h => hWne13 (fun v => (h v).symm))
  have hv₃_nW₂ : ¬ W₂.mem v₃ := hnot_in W₃ W₂ v₃ hW₃_prop hW₂_prop hW₃_span (fun h => hWne23 (fun v => (h v).symm))
  -- v₁, v₂ are linearly independent mod π L
  have hindep12 : ∀ a b : O,
      scaleLattice 1 L (vAdd (vSmul (D.emb a) v₁) (vSmul (D.emb b) v₂)) →
      D.red a = 0 ∧ D.red b = 0 := by
    intro a b hab
    constructor
    · by_contra ha
      rcases unit_of_red_ne_zero D ha with ⟨ainv, hainv⟩
      apply hv₁_nW₂
      apply (hW₂_span v₁).2
      refine ⟨-(ainv * b), ?_⟩
      have h1 := scaleLattice_smul_mem L 1 ainv hab
      have h2 : vSmul (D.emb ainv) (vAdd (vSmul (D.emb a) v₁) (vSmul (D.emb b) v₂)) =
          vAdd v₁ (vNeg (vSmul (D.emb (-(ainv * b))) v₂)) := by
        rw [vSmul_add, vSmul_smul, vSmul_smul, ← D.emb_mul, mul_comm ainv a, hainv, D.emb_one, vSmul_one,
            emb_neg, vNeg_smul, vNeg_neg, D.emb_mul]
      rw [h2] at h1
      exact h1
    · by_contra hb
      rcases unit_of_red_ne_zero D hb with ⟨binv, hbinv⟩
      apply hv₂_nW₁
      apply (hW₁_span v₂).2
      refine ⟨-(binv * a), ?_⟩
      have h1 := scaleLattice_smul_mem L 1 binv hab
      have h2 : vSmul (D.emb binv) (vAdd (vSmul (D.emb a) v₁) (vSmul (D.emb b) v₂)) =
          vAdd v₂ (vNeg (vSmul (D.emb (-(binv * a))) v₁)) := by
        rw [vSmul_add, vSmul_smul, vSmul_smul, ← D.emb_mul binv b, mul_comm binv b, hbinv, D.emb_one, vSmul_one,
            emb_neg, vNeg_smul, vNeg_neg, D.emb_mul, vAdd_comm]
      rw [h2] at h1
      exact h1
  -- v₁, v₂ span L mod π L (since W₁ + W₂ is a RedSubspace strictly containing W₁)
  have hspan12 : ∀ v, L.mem v →
      ∃ a b : O, scaleLattice 1 L (vAdd v (vNeg (vAdd (vSmul (D.emb a) v₁) (vSmul (D.emb b) v₂)))) := by
    let S : RedSubspace L :=
      { mem := fun v => ∃ a b : O, scaleLattice 1 L (vAdd v (vNeg (vAdd (vSmul (D.emb a) v₁) (vSmul (D.emb b) v₂))))
        contains_piL := fun v hv => ⟨0, 0, by
          simp only [D.emb_zero, vSmul_zero, vAdd_zero, vNeg_eq_smul, vSmul_vZero, vAdd_zero]
          exact hv⟩
        sub_L := fun v ⟨a, b, hab⟩ => by
          have h1 : v = vAdd (vAdd v (vNeg (vAdd (vSmul (D.emb a) v₁) (vSmul (D.emb b) v₂))))
                             (vAdd (vSmul (D.emb a) v₁) (vSmul (D.emb b) v₂)) := (vAdd_neg_add_cancel v _).symm
          rw [h1]
          exact L.add_mem ((scaleLattice_zero_eq L _).1 (scaleLattice_mono L (by omega) hab))
            (L.add_mem (L.smul_mem a hv₁_L) (L.smul_mem b hv₂_L))
        add_mem := fun {u v} ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ => ⟨a₁ + a₂, b₁ + b₂, by
          have hsum := scaleLattice_add_mem L 1 h₁ h₂
          have heq : vAdd (vAdd u (vNeg (vAdd (vSmul (D.emb a₁) v₁) (vSmul (D.emb b₁) v₂))))
                          (vAdd v (vNeg (vAdd (vSmul (D.emb a₂) v₁) (vSmul (D.emb b₂) v₂)))) =
              vAdd (vAdd u v) (vNeg (vAdd (vSmul (D.emb (a₁ + a₂)) v₁) (vSmul (D.emb (b₁ + b₂)) v₂))) := by
            funext i
            simp only [vAdd, vNeg, vSmul, D.emb_add]
            rw [add_mul, add_mul, add_add_add_comm (u i), neg_add, neg_add, neg_add, neg_add, neg_add]
            congr 1
            exact add_add_add_comm _ _ _ _
          rw [heq] at hsum
          exact hsum⟩
        smul_mem := fun c {v} ⟨a, b, hab⟩ => ⟨c * a, c * b, by
          have hsc := scaleLattice_smul_mem L 1 c hab
          have heq : vSmul (D.emb c) (vAdd v (vNeg (vAdd (vSmul (D.emb a) v₁) (vSmul (D.emb b) v₂)))) =
              vAdd (vSmul (D.emb c) v) (vNeg (vAdd (vSmul (D.emb (c * a)) v₁) (vSmul (D.emb (c * b)) v₂))) := by
            rw [vSmul_add, vSmul_neg, vSmul_add, vSmul_smul, vSmul_smul, D.emb_mul, D.emb_mul]
          rw [heq] at hsc
          exact hsc⟩ }
    intro v hv
    by_contra hv_notS
    have hS_prop : S.IsProperNonzero :=
      ⟨⟨v₁, ⟨1, 0, by simp [D.emb_one, D.emb_zero, vSmul_one, vSmul_zero, vAdd_zero, vAdd_neg_cancel]; exact scaleLattice_zero_mem L 1⟩, hv₁_npi⟩,
       ⟨v, hv, hv_notS⟩⟩
    rcases redSubspace_dim1 D L S hS_prop with ⟨vs, hvs_S, _, hS_sp⟩
    -- Both v₁ and v₂ lie in S, so S = W₁ and v₂ ∈ W₁, contradiction!
    have hv₁_S : S.mem v₁ := ⟨1, 0, by simp [D.emb_one, D.emb_zero, vSmul_one, vSmul_zero, vAdd_zero, vAdd_neg_cancel]; exact scaleLattice_zero_mem L 1⟩
    have hv₂_S : S.mem v₂ := ⟨0, 1, by simp [D.emb_one, D.emb_zero, vSmul_one, vSmul_zero, vZero_add, vAdd_neg_cancel]; exact scaleLattice_zero_mem L 1⟩
    rcases (hS_sp v₁).1 hv₁_S with ⟨c₁, hc₁⟩
    rcases (hS_sp v₂).1 hv₂_S with ⟨c₂, hc₂⟩
    have hc₁_ne : D.red c₁ ≠ 0 := by
      intro hc10
      rcases (D.ker_red c₁).1 hc10 with ⟨c₁', rfl⟩
      have hpi : scaleLattice 1 L (vSmul (D.emb (D.pi * c₁')) vs) := by
        simp only [scaleLattice, D.emb_mul, vSmul_smul]
        rw [← mul_assoc, pi_zpow_neg1_mul_pi, one_mul]
        exact L.smul_mem c₁' (S.sub_L vs hvs_S)
      have h1 := scaleLattice_add_mem L 1 hc₁ hpi
      rw [vAdd_neg_add_cancel] at h1
      exact hv₁_npi h1
    rcases unit_of_red_ne_zero D hc₁_ne with ⟨c₁_inv, hc₁_inv⟩
    -- Then v₂ ≡ (c₂ * c₁_inv) * v₁ mod π L, so v₂ ∈ W₁!
    apply hv₂_nW₁
    apply (hW₁_span v₂).2
    refine ⟨c₂ * c₁_inv, ?_⟩
    have h1 := scaleLattice_smul_mem L 1 (-(c₂ * c₁_inv)) hc₁
    have h2 := scaleLattice_add_mem L 1 hc₂ h1
    have heq : vAdd (vAdd v₂ (vNeg (vSmul (D.emb c₂) vs)))
                    (vSmul (D.emb (-(c₂ * c₁_inv))) (vAdd v₁ (vNeg (vSmul (D.emb c₁) vs)))) =
        vAdd v₂ (vNeg (vSmul (D.emb (c₂ * c₁_inv)) v₁)) := by
      funext i
      simp only [vAdd, vNeg, vSmul, emb_neg, D.emb_mul]
      rw [mul_add, mul_neg, neg_mul, neg_mul, neg_neg]
      have hcancel : -(D.emb c₂ * vs i) + D.emb c₂ * D.emb c₁_inv * (D.emb c₁ * vs i) = 0 := by
        have hsame : D.emb c₂ * D.emb c₁_inv * (D.emb c₁ * vs i) = D.emb c₂ * vs i := by
          rw [mul_assoc, ← mul_assoc (D.emb c₁_inv), mul_comm (D.emb c₁_inv), ← D.emb_mul, hc₁_inv, D.emb_one, one_mul]
        rw [hsame, neg_add_cancel]
      rw [add_assoc, ← add_assoc (-(D.emb c₂ * vs i)), add_comm (-(D.emb c₂ * vs i)),
          add_assoc, hcancel, add_zero]
    rw [heq] at h2
    exact h2
  -- Write v₃ ≡ c₁ v₁ + c₂ v₂ mod π L; both c₁, c₂ are units mod π
  rcases hspan12 v₃ hv₃_L with ⟨c₁, c₂, hv₃_dec⟩
  have hc₁_ne : D.red c₁ ≠ 0 := by
    intro h0
    rcases (D.ker_red c₁).1 h0 with ⟨c₁', rfl⟩
    apply hv₃_nW₂
    apply (hW₂_span v₃).2
    refine ⟨c₂, ?_⟩
    have hpi : scaleLattice 1 L (vSmul (D.emb (D.pi * c₁')) v₁) := by
      simp only [scaleLattice, D.emb_mul, vSmul_smul]
      rw [← mul_assoc, pi_zpow_neg1_mul_pi, one_mul]
      exact L.smul_mem c₁' hv₁_L
    have h1 := scaleLattice_add_mem L 1 hv₃_dec hpi
    have heq : vAdd (vAdd v₃ (vNeg (vAdd (vSmul (D.emb (D.pi * c₁')) v₁) (vSmul (D.emb c₂) v₂))))
                    (vSmul (D.emb (D.pi * c₁')) v₁) =
        vAdd v₃ (vNeg (vSmul (D.emb c₂) v₂)) := by
      rw [vNeg_add, vAdd_assoc, vAdd_comm (vNeg (vSmul (D.emb (D.pi * c₁')) v₁)), vAdd_assoc, vNeg_add_cancel, vAdd_zero]
    rw [heq] at h1
    exact h1
  have hc₂_ne : D.red c₂ ≠ 0 := by
    intro h0
    rcases (D.ker_red c₂).1 h0 with ⟨c₂', rfl⟩
    apply hv₃_nW₁
    apply (hW₁_span v₃).2
    refine ⟨c₁, ?_⟩
    have hpi : scaleLattice 1 L (vSmul (D.emb (D.pi * c₂')) v₂) := by
      simp only [scaleLattice, D.emb_mul, vSmul_smul]
      rw [← mul_assoc, pi_zpow_neg1_mul_pi, one_mul]
      exact L.smul_mem c₂' hv₂_L
    have h1 := scaleLattice_add_mem L 1 hv₃_dec hpi
    have heq : vAdd (vAdd v₃ (vNeg (vAdd (vSmul (D.emb c₁) v₁) (vSmul (D.emb (D.pi * c₂')) v₂))))
                    (vSmul (D.emb (D.pi * c₂')) v₂) =
        vAdd v₃ (vNeg (vSmul (D.emb c₁) v₁)) := by
      rw [vNeg_add, vAdd_assoc, vAdd_assoc, vNeg_add_cancel, vAdd_zero]
    rw [heq] at h1
    exact h1
  -- Now prove RedScalarAction ρ L
  have hscalar : RedScalarAction ρ L := by
    intro g
    rcases (hW₁_span (ρ.act g v₁)).1 (hW₁_inv g v₁ hv₁_W) with ⟨l₁, hl₁⟩
    rcases (hW₂_span (ρ.act g v₂)).1 (hW₂_inv g v₂ hv₂_W) with ⟨l₂, hl₂⟩
    rcases (hW₃_span (ρ.act g v₃)).1 (hW₃_inv g v₃ hv₃_W) with ⟨l₃, hl₃⟩
    -- Compare ρ.act g v₃ two ways mod π L
    have hact_dec : scaleLattice 1 L (vAdd (ρ.act g v₃) (vNeg (vAdd (vSmul (D.emb c₁) (ρ.act g v₁)) (vSmul (D.emb c₂) (ρ.act g v₂))))) := by
      have h1 := scaleLattice_isGInvariant ρ L hL 1 g _ hv₃_dec
      simp only [mkScaledLattice] at h1
      rw [ρ.act_add, rep_act_neg, ρ.act_add, ρ.act_smul, ρ.act_smul] at h1
      exact h1
    -- Substitute ρ.act g v₁ ≡ l₁ v₁, ρ.act g v₂ ≡ l₂ v₂, ρ.act g v₃ ≡ l₃ v₃
    have hlin : scaleLattice 1 L
        (vAdd (vSmul (D.emb (c₁ * (l₃ - l₁))) v₁) (vSmul (D.emb (c₂ * (l₃ - l₂))) v₂)) := by
      have hA := scaleLattice_neg_mem L 1 hl₃
      have hB := scaleLattice_smul_mem L 1 l₃ hv₃_dec
      have hC := scaleLattice_smul_mem L 1 c₁ hl₁
      have hD := scaleLattice_smul_mem L 1 c₂ hl₂
      have hsum := scaleLattice_add_mem L 1
        (scaleLattice_add_mem L 1 hact_dec hA)
        (scaleLattice_add_mem L 1 (scaleLattice_neg_mem L 1 hB) (scaleLattice_add_mem L 1 hC hD))
      have heq : vAdd (vAdd (vAdd (ρ.act g v₃) (vNeg (vAdd (vSmul (D.emb c₁) (ρ.act g v₁)) (vSmul (D.emb c₂) (ρ.act g v₂)))))
                            (vNeg (vAdd (ρ.act g v₃) (vNeg (vSmul (D.emb l₃) v₃)))))
                      (vAdd (vNeg (vSmul (D.emb l₃) (vAdd v₃ (vNeg (vAdd (vSmul (D.emb c₁) v₁) (vSmul (D.emb c₂) v₂))))))
                            (vAdd (vSmul (D.emb c₁) (vAdd (ρ.act g v₁) (vNeg (vSmul (D.emb l₁) v₁))))
                                  (vSmul (D.emb c₂) (vAdd (ρ.act g v₂) (vNeg (vSmul (D.emb l₂) v₂)))))) =
          vAdd (vSmul (D.emb (c₁ * (l₃ - l₁))) v₁) (vSmul (D.emb (c₂ * (l₃ - l₂))) v₂) := by
        funext i
        simp only [vAdd, vNeg, vSmul, D.emb_mul, emb_sub]
        have hcancel_all : ∀ (x y1 y2 z w1 w2 a1 a2 l1 l2 l3 : K),
            ((x + -(a1 * y1 + a2 * y2)) + -(x + -(l3 * z))) +
            (-(l3 * (z + -(a1 * w1 + a2 * w2))) +
             (a1 * (y1 + -(l1 * w1)) + a2 * (y2 + -(l2 * w2)))) =
            a1 * (l3 - l1) * w1 + a2 * (l3 - l2) * w2 := by
          intro x y1 y2 z w1 w2 a1 a2 l1 l2 l3
          -- First simplify part 1: (x - (a1*y1 + a2*y2)) - (x - l3*z) = l3*z - a1*y1 - a2*y2
          have p1 : (x + -(a1 * y1 + a2 * y2)) + -(x + -(l3 * z)) =
              l3 * z + -(a1 * y1 + a2 * y2) := by
            have hneg : -(x + -(l3 * z)) = -x + l3 * z := by rw [neg_add, neg_neg]
            rw [hneg, add_assoc, add_comm (-(a1 * y1 + a2 * y2)), ← add_assoc,
                ← add_assoc, add_neg_cancel, zero_add, add_comm]
          -- Second simplify part 2: -(l3*(z - (a1*w1+a2*w2))) = -(l3*z) + l3*a1*w1 + l3*a2*w2
          have p2 : -(l3 * (z + -(a1 * w1 + a2 * w2))) =
              -(l3 * z) + (l3 * (a1 * w1) + l3 * (a2 * w2)) := by
            rw [mul_add, mul_neg, neg_add, neg_neg, mul_add]
          rw [p1, p2]
          -- Cancel l3 * z
          have p3 : (l3 * z + -(a1 * y1 + a2 * y2)) +
              (-(l3 * z) + (l3 * (a1 * w1) + l3 * (a2 * w2)) +
               (a1 * (y1 + -(l1 * w1)) + a2 * (y2 + -(l2 * w2)))) =
              -(a1 * y1 + a2 * y2) + (l3 * (a1 * w1) + l3 * (a2 * w2)) +
              (a1 * (y1 + -(l1 * w1)) + a2 * (y2 + -(l2 * w2))) := by
            have hcancelZ : ∀ (A B C : K), (A + B) + (-A + C) = B + C := by
              intro A B C
              calc (A + B) + (-A + C) = (A + -A) + (B + C) := add_add_add_comm A B (-A) C
                _ = B + C := by rw [add_neg_cancel, zero_add]
            rw [add_assoc (-(l3 * z)), hcancelZ, ← add_assoc]
          rw [p3, mul_add, mul_add, mul_neg, mul_neg, neg_add]
          -- Cancel a1*y1 and a2*y2
          have p4 : -(a1 * y1) + -(a2 * y2) + (l3 * (a1 * w1) + l3 * (a2 * w2)) +
              (a1 * y1 + -(a1 * (l1 * w1)) + (a2 * y2 + -(a2 * (l2 * w2)))) =
              (l3 * (a1 * w1) + -(a1 * (l1 * w1))) + (l3 * (a2 * w2) + -(a2 * (l2 * w2))) := by
            have hA1 : a1 * y1 + -(a1 * (l1 * w1)) + (a2 * y2 + -(a2 * (l2 * w2))) =
                (a1 * y1 + a2 * y2) + (-(a1 * (l1 * w1)) + -(a2 * (l2 * w2))) :=
              add_add_add_comm _ _ _ _
            rw [hA1, add_comm (-(a1 * y1) + -(a2 * y2)), add_assoc (l3 * (a1 * w1) + l3 * (a2 * w2)),
                ← add_assoc (-(a1 * y1) + -(a2 * y2)), ← neg_add, neg_add_cancel, zero_add]
            exact add_add_add_comm _ _ _ _
          rw [p4]
          congr 1
          · rw [mul_sub, sub_mul, sub_eq_add_neg, mul_left_comm l3 a1, mul_assoc a1 l3, mul_assoc a1 l1]
          · rw [mul_sub, sub_mul, sub_eq_add_neg, mul_left_comm l3 a2, mul_assoc a2 l3, mul_assoc a2 l2]
        exact hcancel_all _ _ _ _ _ _ _ _ _ _ _
      rw [heq] at hsum
      exact hsum
    rcases hindep12 _ _ hlin with ⟨h1, h2⟩
    rw [D.red_mul, red_sub] at h1 h2
    have hl31 : D.red l₃ = D.red l₁ := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc₁_ne)
    have hl32 : D.red l₃ = D.red l₂ := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hc₂_ne)
    have hl12 : D.red (l₂ - l₁) = 0 := by rw [red_sub, ← hl32, hl31, sub_self]
    refine ⟨l₁, ?_⟩
    intro v hv
    rcases hspan12 v hv with ⟨a, b, hab⟩
    -- ρ.act g v - l₁ v = ρ.act g (v - a v₁ - b v₂) - l₁ (v - a v₁ - b v₂) + a (ρ.act g v₁ - l₁ v₁) + b (ρ.act g v₂ - l₂ v₂) + b (l₂ - l₁) v₂
    have hpart1 : scaleLattice 1 L (ρ.act g (vAdd v (vNeg (vAdd (vSmul (D.emb a) v₁) (vSmul (D.emb b) v₂))))) := by
      have h := scaleLattice_isGInvariant ρ L hL 1 g _ hab
      simp only [mkScaledLattice] at h; exact h
    have hpart2 : scaleLattice 1 L (vNeg (vSmul (D.emb l₁) (vAdd v (vNeg (vAdd (vSmul (D.emb a) v₁) (vSmul (D.emb b) v₂)))))) :=
      scaleLattice_neg_mem L 1 (scaleLattice_smul_mem L 1 l₁ hab)
    have hpart3 : scaleLattice 1 L (vSmul (D.emb a) (vAdd (ρ.act g v₁) (vNeg (vSmul (D.emb l₁) v₁)))) :=
      scaleLattice_smul_mem L 1 a hl₁
    have hpart4 : scaleLattice 1 L (vSmul (D.emb b) (vAdd (ρ.act g v₂) (vNeg (vSmul (D.emb l₂) v₂)))) :=
      scaleLattice_smul_mem L 1 b hl₂
    have hpart5 : scaleLattice 1 L (vSmul (D.emb (b * (l₂ - l₁))) v₂) := by
      rcases (D.ker_red (l₂ - l₁)).1 hl12 with ⟨t, ht⟩
      rw [ht]
      simp only [scaleLattice, D.emb_mul, vSmul_smul]
      rw [mul_left_comm ((D.emb D.pi) ^ (-1 : Int)) (D.emb b), ← mul_assoc ((D.emb D.pi) ^ (-1 : Int)),
          pi_zpow_neg1_mul_pi, one_mul, ← D.emb_mul]
      exact L.smul_mem (b * t) hv₂_L
    have htot := scaleLattice_add_mem L 1
      (scaleLattice_add_mem L 1 hpart1 hpart2)
      (scaleLattice_add_mem L 1 hpart3 (scaleLattice_add_mem L 1 hpart4 hpart5))
    have heq : vAdd (vAdd (ρ.act g (vAdd v (vNeg (vAdd (vSmul (D.emb a) v₁) (vSmul (D.emb b) v₂)))))
                          (vNeg (vSmul (D.emb l₁) (vAdd v (vNeg (vAdd (vSmul (D.emb a) v₁) (vSmul (D.emb b) v₂)))))))
                    (vAdd (vSmul (D.emb a) (vAdd (ρ.act g v₁) (vNeg (vSmul (D.emb l₁) v₁))))
                          (vAdd (vSmul (D.emb b) (vAdd (ρ.act g v₂) (vNeg (vSmul (D.emb l₂) v₂))))
                                (vSmul (D.emb (b * (l₂ - l₁))) v₂))) =
        vAdd (ρ.act g v) (vNeg (vSmul (D.emb l₁) v)) := by
      rw [ρ.act_add, rep_act_neg, ρ.act_add, ρ.act_smul, ρ.act_smul]
      funext i
      simp only [vAdd, vNeg, vSmul, D.emb_mul, emb_sub]
      have hcalc : ∀ (gv gv1 gv2 x w1 w2 ca cb l1 l2 : K),
          (gv + -(ca * gv1 + cb * gv2) + -(l1 * (x + -(ca * w1 + cb * w2)))) +
          (ca * (gv1 + -(l1 * w1)) + (cb * (gv2 + -(l2 * w2)) + cb * (l2 - l1) * w2)) =
          gv + -(l1 * x) := by
        intro gv gv1 gv2 x w1 w2 ca cb l1 l2
        have h1 : cb * (gv2 + -(l2 * w2)) + cb * (l2 - l1) * w2 = cb * gv2 + -(cb * (l1 * w2)) := by
          rw [mul_add, mul_neg, mul_sub, sub_mul, sub_eq_add_neg, mul_assoc cb l2 w2, mul_assoc cb l1 w2,
              add_assoc, ← add_assoc (-(cb * (l2 * w2))), neg_add_cancel, zero_add]
        have h2 : -(l1 * (x + -(ca * w1 + cb * w2))) = -(l1 * x) + (ca * (l1 * w1) + cb * (l1 * w2)) := by
          rw [mul_add, mul_neg, neg_add, neg_neg, mul_add, mul_left_comm l1 ca, mul_left_comm l1 cb]
        rw [h1, h2, mul_add, mul_neg]
        have h3 : (ca * gv1 + -(ca * (l1 * w1))) + (cb * gv2 + -(cb * (l1 * w2))) =
            (ca * gv1 + cb * gv2) + -(ca * (l1 * w1) + cb * (l1 * w2)) := by
          rw [neg_add]; exact add_add_add_comm _ _ _ _
        rw [h3]
        -- Now (gv - A) + (-(l1*x) + B) + (A - B) = gv - l1*x
        have h4 : ∀ (u1 u2 A B : K), (u1 + -A + (u2 + B)) + (A + -B) = u1 + u2 := by
          intro u1 u2 A B
          calc (u1 + -A + (u2 + B)) + (A + -B)
              = (u1 + u2) + (-A + B) + (A + -B) := by rw [add_add_add_comm u1 (-A) u2 B]
            _ = (u1 + u2) + ((-A + B) + (A + -B)) := add_assoc _ _ _
            _ = (u1 + u2) + ((-A + A) + (B + -B)) := by rw [add_add_add_comm (-A) B A (-B)]
            _ = u1 + u2 := by rw [neg_add_cancel, add_neg_cancel, add_zero, add_zero]
        exact h4 _ _ _ _
      exact hcalc _ _ _ _ _ _ _ _ _ _
    rw [heq] at htot
    exact htot
  refine ⟨hscalar, ?_⟩
  -- Every Bruhat-Tits sub-neighbor L' of L is G-invariant
  intro L' ⟨hpi, hsub, _, _⟩ g v hv
  rcases hscalar g with ⟨a, ha⟩
  have h1 : ρ.act g v = vAdd (vAdd (ρ.act g v) (vNeg (vSmul (D.emb a) v))) (vSmul (D.emb a) v) :=
    (vAdd_neg_add_cancel _ _).symm
  rw [h1]
  exact L'.add_mem (hpi _ (ha v (hsub v hv))) (L'.smul_mem a hv)

/-- Part 2D: Ribet's lemma (unique neighbor in X_V^G implies reducible non-semisimple reduction). -/
private theorem part2D_ribet (D : DVR O K k) (ρ : LinRep G K 2)
    (L : Lattice D 2) (hL : IsGInvariant ρ L)
    (huniq : ∃ L₁ : Lattice D 2, IsGInvariant ρ L₁ ∧ IsSubNeighbor L L₁ ∧
      ∀ L₂ : Lattice D 2, IsGInvariant ρ L₂ → IsSubNeighbor L L₂ →
        ∀ v, L₂.mem v ↔ L₁.mem v) :
    RedReducibleNonSemisimple ρ L := by
  rcases huniq with ⟨L₁, hL₁_inv, hL₁_N, hL₁_uniq⟩
  rcases (part2A_correspondence D ρ L hL).1 L₁ hL₁_inv hL₁_N with ⟨W₁, hW₁_inv, hW₁_prop, hW₁_eq⟩
  refine ⟨W₁, hW₁_inv, hW₁_prop, ?_⟩
  intro W' hW'_inv ⟨hinter, hsum⟩
  -- W' must be proper nonzero
  have hW'_prop : W'.IsProperNonzero := by
    constructor
    · rcases hW₁_prop.2 with ⟨x, hx_L, hx_nW₁⟩
      rcases hsum x hx_L with ⟨u, w, hu, hw, rfl⟩
      refine ⟨w, hw, ?_⟩
      intro hw_pi
      exact hx_nW₁ (W₁.add_mem hu (W₁.contains_piL w hw_pi))
    · rcases hW₁_prop.1 with ⟨u, hu_W₁, hu_npi⟩
      exact ⟨u, W₁.sub_L u hu_W₁, fun hu_W' => hu_npi (hinter u hu_W₁ hu_W')⟩
  rcases (part2A_correspondence D ρ L hL).2 W' hW'_inv hW'_prop with ⟨L₂, hL₂_inv, hL₂_N, hL₂_eq⟩
  have hsame : ∀ v, W'.mem v ↔ W₁.mem v := by
    intro v
    rw [← hL₂_eq, hW₁_eq]
    exact hL₁_uniq L₂ hL₂_inv hL₂_N v
  rcases hW₁_prop.1 with ⟨u, hu_W₁, hu_npi⟩
  exact hu_npi (hinter u hu_W₁ ((hsame u).2 hu_W₁))

end Part2


-- ============================================================================
-- Section 4: Part 3 — Feit's Exact Classification for S_n on V_n
-- ============================================================================

section Part3

variable {O K k : Type} [CommRing O] [Field K] [Field k]

/-- Index skipping `i` in `Fin (n + 1)` to embed `Fin n`. -/
private def skipIdx {n : Nat} (i : Fin (n + 1)) (t : Fin n) : Fin (n + 1) :=
  if h : t.val < i.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩

private lemma skipIdx_ne {n : Nat} (i : Fin (n + 1)) (t : Fin n) : skipIdx i t ≠ i := by
  simp only [skipIdx]
  split
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma skipIdx_inj {n : Nat} (i : Fin (n + 1)) : Function.Injective (skipIdx i) := by
  intro t₁ t₂ h
  simp only [skipIdx] at h
  split at h <;> split at h
  · apply Fin.ext; have := congrArg Fin.val h; dsimp at this; exact this
  · have := congrArg Fin.val h; dsimp at this; omega
  · have := congrArg Fin.val h; dsimp at this; omega
  · apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega

private lemma skipIdx_surj {n : Nat} (i j : Fin (n + 1)) (hne : j ≠ i) :
    ∃ t : Fin n, skipIdx i t = j := by
  by_cases hlt : j.val < i.val
  · refine ⟨⟨j.val, by omega⟩, ?_⟩
    simp only [skipIdx, hlt, dite_true]
  · have hgt : i.val < j.val := by
      have hne' : j.val ≠ i.val := fun h => hne (Fin.ext h)
      omega
    refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    have hnot : ¬ (j.val - 1 < i.val) := by omega
    simp only [skipIdx, hnot, dite_false]
    apply Fin.ext; dsimp; omega

private lemma sumFin_zero {M : Type} [AddCommMonoid M] : ∀ {n : Nat},
    sumFin (fun _ : Fin n => (0 : M)) = 0
  | 0 => rfl
  | n + 1 => by simp only [sumFin, zero_add, sumFin_zero]

private lemma sumFin_add {M : Type} [AddCommMonoid M] : ∀ {n : Nat} (f g : Fin n → M),
    sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_add, add_add_add_comm]

private lemma sumFin_smul {R : Type} [Semiring R] : ∀ {n : Nat} (c : R) (f : Fin n → R),
    sumFin (fun i => c * f i) = c * sumFin f
  | 0, _, _ => by simp [sumFin]
  | n + 1, c, f => by
    simp only [sumFin]
    rw [sumFin_smul, mul_add]

private lemma sumFin_vAdd {n : Nat} (u v : Fin n → K) :
    sumFin (vAdd u v) = sumFin u + sumFin v := sumFin_add u v

private lemma sumFin_vSmul {n : Nat} (c : K) (v : Fin n → K) :
    sumFin (vSmul c v) = c * sumFin v := sumFin_smul c v

private lemma sumFin_head_tail {M : Type} [AddCommMonoid M] :
    ∀ {n : Nat} (hn : 1 ≤ n) (f : Fin n → M),
      sumFin f = f ⟨0, by omega⟩ + sumFin (fun t : Fin (n - 1) => f ⟨t.val + 1, by omega⟩)
  | 0, hn, _ => False.elim (by omega)
  | _ + 1, _, _ => rfl

private lemma sumFin_const {R : Type} [Semiring R] : ∀ {n : Nat} (c : R),
    sumFin (fun _ : Fin n => c) = (n : R) * c
  | 0, _ => by simp [sumFin]
  | n + 1, c => by
    simp only [sumFin, Nat.cast_succ, add_mul, one_mul]
    rw [sumFin_const, add_comm]

private lemma sumFin_emb (D : DVR O K k) : ∀ {n : Nat} (f : Fin n → O),
    sumFin (fun i => D.emb (f i)) = D.emb (sumFin f)
  | 0, _ => by simp [sumFin, D.emb_zero]
  | n + 1, f => by
    simp only [sumFin, D.emb_add]
    rw [sumFin_emb]

private lemma sumFin_single {M : Type} [AddCommMonoid M] : ∀ {n : Nat} (i : Fin n) (c : M),
    sumFin (fun t : Fin n => if t = i then c else 0) = c
  | 0, i, _ => Fin.elim0 i
  | n + 1, ⟨0, _⟩, c => by
    rw [sumFin]
    simp only [ite_true]
    have hrest : (fun t : Fin n => if (⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then c else 0) =
        fun _ => 0 := by
      funext t
      simp
    rw [hrest, sumFin_zero, add_zero]
  | n + 1, ⟨m + 1, hm⟩, c => by
    rw [sumFin]
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨m + 1, hm⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [h0, ite_false, zero_add]
    have hrest : (fun t : Fin n => if (⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ : Fin (n + 1)) = ⟨m + 1, hm⟩ then c else 0) =
        fun t : Fin n => if t = ⟨m, Nat.lt_of_succ_lt_succ hm⟩ then c else 0 := by
      funext t
      by_cases ht : t = ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      · subst ht; simp
      · have hne : (⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ : Fin (n + 1)) ≠ ⟨m + 1, hm⟩ := by
          intro h; apply ht; apply Fin.ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
        simp [ht, hne]
    rw [hrest]
    exact sumFin_single ⟨m, Nat.lt_of_succ_lt_succ hm⟩ c

private lemma sumFin_skipIdx {M : Type} [AddCommMonoid M] : ∀ {n : Nat} (i : Fin (n + 1)) (f : Fin (n + 1) → M),
    sumFin f = f i + sumFin (fun t : Fin n => f (skipIdx i t))
  | 0, ⟨0, _⟩, f => by
    simp only [sumFin]
  | n + 1, ⟨0, _⟩, f => by
    rw [sumFin]
    congr 1
  | n + 1, ⟨m + 1, hm⟩, f => by
    let g : Fin (n + 1) → M := fun t => f ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩
    have ih := sumFin_skipIdx ⟨m, Nat.lt_of_succ_lt_succ hm⟩ g
    have h0 : skipIdx ⟨m + 1, hm⟩ ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
      simp [skipIdx]
    have hrest : (fun t : Fin n => f (skipIdx ⟨m + 1, hm⟩ ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)) =
        (fun t : Fin n => g (skipIdx ⟨m, Nat.lt_of_succ_lt_succ hm⟩ t)) := by
      funext t
      simp only [skipIdx, g]
      by_cases ht : t.val < m
      · have ht' : t.val + 1 < m + 1 := by omega
        simp [ht, ht']
      · have ht' : ¬ (t.val + 1 < m + 1) := by omega
        simp [ht, ht']
    calc sumFin f
        = f ⟨0, Nat.zero_lt_succ (n + 1)⟩ + sumFin g := rfl
      _ = f ⟨0, Nat.zero_lt_succ (n + 1)⟩ + (g ⟨m, Nat.lt_of_succ_lt_succ hm⟩ + sumFin (fun t => g (skipIdx ⟨m, Nat.lt_of_succ_lt_succ hm⟩ t))) := by rw [ih]
      _ = g ⟨m, Nat.lt_of_succ_lt_succ hm⟩ + (f ⟨0, Nat.zero_lt_succ (n + 1)⟩ + sumFin (fun t => g (skipIdx ⟨m, Nat.lt_of_succ_lt_succ hm⟩ t))) := add_left_comm _ _ _
      _ = f ⟨m + 1, hm⟩ + sumFin (fun t : Fin (n + 1) => f (skipIdx ⟨m + 1, hm⟩ t)) := by
          rw [sumFin, h0, hrest]

private lemma sumFin_perm {M : Type} [AddCommMonoid M] : ∀ {n : Nat} (σ : Perm n) (f : Fin n → M),
    sumFin (fun i => f (σ.invFun i)) = sumFin f
  | 0, _, _ => rfl
  | n + 1, σ, f => by
    let z0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let i0 : Fin (n + 1) := σ.toFun z0
    have hinv0 : σ.invFun i0 = z0 := σ.left_inv z0
    rw [sumFin_skipIdx i0 (fun i => f (σ.invFun i)), hinv0]
    rw [sumFin_skipIdx z0 f]
    congr 1
    -- Induce a permutation τ : Perm n such that σ.invFun (skipIdx i0 t) = skipIdx z0 (τ.invFun t)
    have hinv_ne : ∀ t : Fin n, σ.invFun (skipIdx i0 t) ≠ z0 := by
      intro t h
      have h1 := congrArg σ.toFun h
      rw [σ.right_inv] at h1
      exact skipIdx_ne i0 t h1
    have hto_ne : ∀ t : Fin n, σ.toFun (skipIdx z0 t) ≠ i0 := by
      intro t h
      have h1 := congrArg σ.invFun h
      rw [σ.left_inv, hinv0] at h1
      exact skipIdx_ne z0 t h1
    -- Use Classical.choose to extract the induced bijection on Fin n
    let invF : Fin n → Fin n := fun t => Classical.choose (skipIdx_surj z0 (σ.invFun (skipIdx i0 t)) (hinv_ne t))
    let toF : Fin n → Fin n := fun t => Classical.choose (skipIdx_surj i0 (σ.toFun (skipIdx z0 t)) (hto_ne t))
    have hinvF : ∀ t, skipIdx z0 (invF t) = σ.invFun (skipIdx i0 t) :=
      fun t => Classical.choose_spec (skipIdx_surj z0 (σ.invFun (skipIdx i0 t)) (hinv_ne t))
    have htoF : ∀ t, skipIdx i0 (toF t) = σ.toFun (skipIdx z0 t) :=
      fun t => Classical.choose_spec (skipIdx_surj i0 (σ.toFun (skipIdx z0 t)) (hto_ne t))
    let τ : Perm n :=
      { toFun := toF
        invFun := invF
        left_inv := fun t => skipIdx_inj z0 (by rw [hinvF, htoF, σ.left_inv])
        right_inv := fun t => skipIdx_inj i0 (by rw [htoF, hinvF, σ.right_inv]) }
    have hfun : (fun t : Fin n => f (σ.invFun (skipIdx i0 t))) =
        (fun t : Fin n => (fun s => f (skipIdx z0 s)) (τ.invFun t)) := by
      funext t; exact congrArg f (hinvF t).symm
    rw [hfun]
    exact sumFin_perm τ (fun s => f (skipIdx z0 s))

/-- Transposition swapping indices `i` and `j` in `Fin n`. -/
private def swapPerm {n : Nat} (i j : Fin n) : Perm n where
  toFun t := if t = i then j else if t = j then i else t
  invFun t := if t = i then j else if t = j then i else t
  left_inv t := by
    by_cases hti : t = i
    · subst hti; by_cases hij : t = j <;> simp [hij, Ne.symm]
    · by_cases htj : t = j
      · subst htj; simp [hti]
      · simp [hti, htj]
  right_inv t := by
    by_cases hti : t = i
    · subst hti; by_cases hij : t = j <;> simp [hij, Ne.symm]
    · by_cases htj : t = j
      · subst htj; simp [hti]
      · simp [hti, htj]

/-- Elementary root vector `e_i - e_j` in `V_n`. -/
private def rootVec {n : Nat} (i j : Fin n) : Fin n → K :=
  fun t => (if t = i then (1 : K) else 0) + -(if t = j then (1 : K) else 0)

private lemma rootVec_in_V {n : Nat} (i j : Fin n) : InReflSubspace (rootVec (K := K) i j) := by
  unfold InReflSubspace rootVec
  rw [sumFin_add]
  have hneg : sumFin (fun t : Fin n => -(if t = j then (1 : K) else 0)) =
      -(sumFin (fun t : Fin n => if t = j then (1 : K) else 0)) := by
    have h1 : (fun t : Fin n => -(if t = j then (1 : K) else 0)) =
        (fun t : Fin n => (-1 : K) * (if t = j then (1 : K) else 0)) := by
      funext t; exact (neg_one_mul _).symm
    rw [h1, sumFin_smul, neg_one_mul]
  rw [hneg, sumFin_single, sumFin_single, add_neg_cancel]

private lemma reflLat_neg_mem {D : DVR O K k} {n : Nat} (L : ReflLattice D n)
    {v : Fin n → K} (hv : L.mem v) : L.mem (vNeg v) := by
  have h := L.smul_mem (-1 : O) hv
  rw [emb_neg, D.emb_one, ← vNeg_eq_smul] at h
  exact h

private lemma reflLat_sub_mem {D : DVR O K k} {n : Nat} (L : ReflLattice D n)
    {u v : Fin n → K} (hu : L.mem u) (hv : L.mem v) : L.mem (vAdd u (vNeg v)) :=
  L.add_mem hu (reflLat_neg_mem L hv)

/-- Part 3: Feit's exact classification for `S_n` on `V_n = {x ∈ K^n | ∑ x_i = 0}` (`n ≥ 3`). -/
private theorem part3_feit
    (D : DVR O K k) (n e : Nat) (hn : 3 ≤ n)
    (hne : ∃ u : O, D.red u ≠ 0 ∧ ((n : O) = D.pi ^ e * u)) :
    ∃ L_feit : Fin (e + 1) → ReflLattice D n,
      (∀ j, (L_feit j).IsSnInvariant ∧ ∀ v, (L_feit j).mem v ↔ feitLatMem D n j.val v) ∧
      (∀ j₁ j₂ : Fin (e + 1), ReflHomothetic (L_feit j₁) (L_feit j₂) → j₁ = j₂) ∧
      (∀ L : ReflLattice D n, L.IsSnInvariant →
        ∃! j : Fin (e + 1), ReflHomothetic L (L_feit j)) := by
  rcases hne with ⟨u_n, hu_n, hn_eq⟩
  rcases unit_of_red_ne_zero D hu_n with ⟨u_n_inv, hu_n_inv⟩
  have hnK_eq : (n : K) = (D.emb D.pi) ^ (e : Int) * D.emb u_n := by
    rw [← emb_natCast D n, hn_eq, D.emb_mul, ← pi_zpow_natCast]
  have hnK_ne : (n : K) ≠ 0 := by
    rw [hnK_eq]; exact mul_ne_zero (pi_zpow_ne_zero D (e : Int)) (emb_ne_zero_of_red_ne_zero D hu_n)
  -- Basic indices 0, 1, 2 in Fin n (since n ≥ 3)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  -- Fundamental weight vector w₀ = (1/n)(1 - n, 1, ..., 1)
  let w₀ : Fin n → K := fun t =>
    if t = i0 then (n : K)⁻¹ * ((1 : K) - (n : K)) else (n : K)⁻¹
  have hw₀_V : InReflSubspace w₀ := by
    unfold InReflSubspace
    have hw₀_eq : w₀ = fun t : Fin n => (n : K)⁻¹ + (if t = i0 then (-1 : K) else 0) := by
      funext t
      by_cases ht : t = i0
      · simp only [w₀, ht, ite_true]
        rw [mul_sub, mul_one, inv_mul_cancel₀ hnK_ne, sub_eq_add_neg]
      · simp only [w₀, ht, ite_false, add_zero]
    rw [hw₀_eq, sumFin_add, sumFin_const, sumFin_single, mul_inv_cancel₀ hnK_ne, add_neg_cancel]
  have hw₀_wt : weightLatMem D n w₀ := by
    refine ⟨hw₀_V, ?_⟩
    intro i j
    by_cases hi : i = i0 <;> by_cases hj : j = i0
    · exact ⟨0, by simp [w₀, hi, hj, D.emb_zero]⟩
    · refine ⟨-1, ?_⟩
      simp only [w₀, hi, hj, ite_true, ite_false, emb_neg, D.emb_one]
      rw [mul_sub, mul_one, inv_mul_cancel₀ hnK_ne, sub_sub_cancel_left]
    · refine ⟨1, ?_⟩
      simp only [w₀, hi, hj, ite_true, ite_false, D.emb_one]
      rw [mul_sub, mul_one, inv_mul_cancel₀ hnK_ne, sub_sub_cancel]
    · exact ⟨0, by simp [w₀, hi, hj, D.emb_zero]⟩
  -- Every weight lattice vector decomposes as L_root + O · w₀
  have hwt_decomp : ∀ v, weightLatMem D n v →
      ∃ u : Fin n → K, ∃ s : O, rootLatMem D n u ∧ v = vAdd u (vSmul (D.emb s) w₀) := by
    intro v ⟨hv_V, hv_diff⟩
    -- Choose a t : O with v t - v i0 = D.emb (a t)
    let a : Fin n → O := fun t => Classical.choose (hv_diff t i0)
    have ha : ∀ t, v t - v i0 = D.emb (a t) := fun t => Classical.choose_spec (hv_diff t i0)
    let s : O := sumFin a
    -- 0 = sumFin v = n * v i0 + D.emb s, so v i0 = -(n : K)⁻¹ * D.emb s
    have hv0 : v i0 = -((n : K)⁻¹ * D.emb s) := by
      have h1 : v = fun t => v i0 + D.emb (a t) := by
        funext t; rw [← ha t, add_sub_cancel]
      have hsum : (n : K) * v i0 + D.emb s = 0 := by
        calc (n : K) * v i0 + D.emb s
            = sumFin (fun _ : Fin n => v i0) + sumFin (fun t => D.emb (a t)) := by
                rw [sumFin_const, sumFin_emb]
          _ = sumFin (fun t => v i0 + D.emb (a t)) := (sumFin_add _ _).symm
          _ = sumFin v := by rw [← h1]
          _ = 0 := hv_V
      have h2 : (n : K) * v i0 = -D.emb s := eq_neg_of_add_eq_zero_left hsum
      have h3 := congrArg ((n : K)⁻¹ * ·) h2
      rw [← mul_assoc, inv_mul_cancel₀ hnK_ne, one_mul, mul_neg] at h3
      exact h3
    refine ⟨vAdd v (vNeg (vSmul (D.emb (-s)) w₀)), -s, ?_, (vAdd_neg_add_cancel v _).symm⟩
    constructor
    · -- InReflSubspace
      unfold InReflSubspace
      rw [sumFin_vAdd]
      have hneg : sumFin (vNeg (vSmul (D.emb (-s)) w₀)) = -(D.emb (-s) * sumFin w₀) := by
        have h1 : vNeg (vSmul (D.emb (-s)) w₀) = vSmul (-(D.emb (-s))) w₀ := by
          funext t; simp [vNeg, vSmul]
        rw [h1, sumFin_vSmul, neg_mul]
      rw [hv_V, hneg, hw₀_V, mul_zero, neg_zero, add_zero]
    · -- Every coordinate is in D.emb O
      intro t
      by_cases ht : t = i0
      · subst ht
        refine ⟨-s, ?_⟩
        simp only [vAdd, vNeg, vSmul, w₀, ite_true, emb_neg, hv0]
        rw [mul_sub, mul_one, inv_mul_cancel₀ hnK_ne, neg_mul, neg_neg,
            mul_sub, mul_one, mul_comm (D.emb s) (n : K)⁻¹,
            sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]
      · refine ⟨a t, ?_⟩
        simp only [vAdd, vNeg, vSmul, w₀, ht, ite_false, emb_neg]
        have hvt : v t = v i0 + D.emb (a t) := by rw [← ha t, add_sub_cancel]
        rw [hvt, hv0, neg_mul, neg_neg, mul_comm (D.emb s) (n : K)⁻¹,
            add_comm (-((n : K)⁻¹ * D.emb s)), add_assoc, neg_add_cancel, add_zero]
  -- Criterion: c · w₀ ∈ L_root ↔ ∃ d : O, c = D.pi ^ e * d
  have hw₀_root_iff : ∀ c : O, rootLatMem D n (vSmul (D.emb c) w₀) ↔ ∃ d : O, c = D.pi ^ e * d := by
    intro c
    constructor
    · intro ⟨_, hcoords⟩
      rcases hcoords i1 with ⟨b, hb⟩
      have hi1_ne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [i1, i0] at this; omega
      simp only [vSmul, w₀, hi1_ne, ite_false] at hb
      have hmul := congrArg ((n : K) * ·) hb
      rw [mul_left_comm, mul_inv_cancel₀ hnK_ne, mul_one, ← emb_natCast D n, ← D.emb_mul] at hmul
      have heq : c = (n : O) * b := D.emb_inj hmul
      rw [hn_eq, mul_assoc] at heq
      exact ⟨u_n * b, heq⟩
    · rintro ⟨d, rfl⟩
      constructor
      · unfold InReflSubspace; rw [sumFin_vSmul, hw₀_V, mul_zero]
      · intro t
        have hmul_inv : D.emb (D.pi ^ e * d) * (n : K)⁻¹ = D.emb (d * u_n_inv) := by
          rw [D.emb_mul, ← pi_zpow_natCast, hnK_eq, mul_inv,
              mul_assoc ((D.emb D.pi) ^ (e : Int)), mul_left_comm (D.emb d) ((D.emb D.pi) ^ (e : Int))⁻¹,
              ← mul_assoc ((D.emb D.pi) ^ (e : Int)), mul_inv_cancel₀ (pi_zpow_ne_zero D (e : Int)), one_mul,
              D.emb_mul]
          congr 1
          have h1 : D.emb u_n * D.emb u_n_inv = 1 := by rw [← D.emb_mul, hu_n_inv, D.emb_one]
          exact inv_eq_of_mul_eq_one_right h1
        by_cases ht : t = i0
        · refine ⟨d * u_n_inv - D.pi ^ e * d, ?_⟩
          simp only [vSmul, w₀, ht, ite_true, emb_sub]
          rw [mul_sub, mul_one, inv_mul_cancel₀ hnK_ne, mul_sub, mul_one, hmul_inv]
        · refine ⟨d * u_n_inv, ?_⟩
          simp only [vSmul, w₀, ht, ite_false]
          exact hmul_inv
  -- Root lattice properties
  have hroot_zero : rootLatMem D n vZero :=
    ⟨sumFin_zero, fun _ => ⟨0, D.emb_zero.symm⟩⟩
  have hroot_add : ∀ {u v}, rootLatMem D n u → rootLatMem D n v → rootLatMem D n (vAdd u v) := by
    intro u v ⟨huV, huc⟩ ⟨hvV, hvc⟩
    refine ⟨by unfold InReflSubspace; rw [sumFin_vAdd, huV, hvV, add_zero], fun i => ?_⟩
    rcases huc i with ⟨a, ha⟩; rcases hvc i with ⟨b, hb⟩
    exact ⟨a + b, by simp [vAdd, ha, hb, D.emb_add]⟩
  have hroot_smul : ∀ (c : O) {v}, rootLatMem D n v → rootLatMem D n (vSmul (D.emb c) v) := by
    intro c v ⟨hvV, hvc⟩
    refine ⟨by unfold InReflSubspace; rw [sumFin_vSmul, hvV, mul_zero], fun i => ?_⟩
    rcases hvc i with ⟨a, ha⟩
    exact ⟨c * a, by simp [vSmul, ha, D.emb_mul]⟩
  have hroot_sub_wt : ∀ v, rootLatMem D n v → weightLatMem D n v := by
    intro v ⟨hvV, hvc⟩
    refine ⟨hvV, fun i j => ?_⟩
    rcases hvc i with ⟨a, ha⟩; rcases hvc j with ⟨b, hb⟩
    exact ⟨a - b, by rw [ha, hb, emb_sub]⟩
  have hwt_zero : weightLatMem D n vZero := hroot_sub_wt vZero hroot_zero
  have hwt_add : ∀ {u v}, weightLatMem D n u → weightLatMem D n v → weightLatMem D n (vAdd u v) := by
    intro u v ⟨huV, hud⟩ ⟨hvV, hvd⟩
    refine ⟨by unfold InReflSubspace; rw [sumFin_vAdd, huV, hvV, add_zero], fun i j => ?_⟩
    rcases hud i j with ⟨a, ha⟩; rcases hvd i j with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    simp only [vAdd, D.emb_add, ← ha, ← hb]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_add_add_comm]
  have hwt_smul : ∀ (c : O) {v}, weightLatMem D n v → weightLatMem D n (vSmul (D.emb c) v) := by
    intro c v ⟨hvV, hvd⟩
    refine ⟨by unfold InReflSubspace; rw [sumFin_vSmul, hvV, mul_zero], fun i j => ?_⟩
    rcases hvd i j with ⟨a, ha⟩
    exact ⟨c * a, by simp only [vSmul, D.emb_mul, ← ha, mul_sub]⟩
  have hroot_perm : ∀ (σ : Perm n) v, rootLatMem D n v → rootLatMem D n ((permRep K n).act σ v) := by
    intro σ v ⟨hvV, hvc⟩
    exact ⟨by unfold InReflSubspace; exact (sumFin_perm σ v).trans hvV, fun i => hvc (σ.invFun i)⟩
  have hwt_perm : ∀ (σ : Perm n) v, weightLatMem D n v → weightLatMem D n ((permRep K n).act σ v) := by
    intro σ v ⟨hvV, hvd⟩
    exact ⟨by unfold InReflSubspace; exact (sumFin_perm σ v).trans hvV, fun i j => hvd (σ.invFun i) (σ.invFun j)⟩
  -- Every weight lattice vector has π^e · w ∈ L_root
  have hpie_wt_sub_root : ∀ w, weightLatMem D n w → rootLatMem D n (vSmul ((D.emb D.pi) ^ (e : Int)) w) := by
    intro w hw
    rcases hwt_decomp w hw with ⟨u, s, hu, rfl⟩
    rw [vSmul_add, pi_zpow_natCast]
    apply hroot_add (hroot_smul _ hu)
    rw [vSmul_smul, ← D.emb_mul]
    exact (hw₀_root_iff _).2 ⟨s, rfl⟩
  -- Characterization: feitLatMem D n j v ↔ ∃ u c, rootLatMem D n u ∧ v = u + (π^j * c) · w₀
  have hfeit_char : ∀ (j : Nat) (v : Fin n → K),
      feitLatMem D n j v ↔
        ∃ u : Fin n → K, ∃ c : O, rootLatMem D n u ∧ v = vAdd u (vSmul (D.emb (D.pi ^ j * c)) w₀) := by
    intro j v
    constructor
    · rintro ⟨u₁, w, hu₁, hw, rfl⟩
      rcases hwt_decomp w hw with ⟨u₂, s, hu₂, rfl⟩
      refine ⟨vAdd u₁ (vSmul (D.emb (D.pi ^ j)) u₂), s,
              hroot_add hu₁ (hroot_smul _ hu₂), ?_⟩
      rw [vSmul_add, pi_zpow_natCast, vAdd_assoc, vSmul_smul, D.emb_mul]
    · rintro ⟨u, c, hu, rfl⟩
      refine ⟨u, vSmul (D.emb c) w₀, hu, hwt_smul c hw₀_wt, ?_⟩
      rw [pi_zpow_natCast, vSmul_smul, D.emb_mul]
  -- Construct L_feit : Fin (e + 1) → ReflLattice D n
  let mkFeit : Nat → ReflLattice D n := fun j =>
    { mem := feitLatMem D n j
      sub_V := fun v ⟨u, w, hu, hw, hv⟩ => by
        rw [hv]; unfold InReflSubspace
        rw [sumFin_vAdd, sumFin_vSmul, hu.1, hw.1, mul_zero, add_zero]
      zero_mem := ⟨vZero, vZero, hroot_zero, hwt_zero, by rw [vSmul_vZero, vAdd_zero]⟩
      add_mem := fun ⟨u₁, w₁, hu₁, hw₁, hv₁⟩ ⟨u₂, w₂, hu₂, hw₂, hv₂⟩ =>
        ⟨vAdd u₁ u₂, vAdd w₁ w₂, hroot_add hu₁ hu₂, hwt_add hw₁ hw₂, by
          rw [hv₁, hv₂, vSmul_add]; funext i; exact add_add_add_comm _ _ _ _⟩
      smul_mem := fun c _ ⟨u, w, hu, hw, hv⟩ =>
        ⟨vSmul (D.emb c) u, vSmul (D.emb c) w, hroot_smul c hu, hwt_smul c hw, by
          rw [hv, vSmul_add, vSmul_smul, vSmul_smul, mul_comm (D.emb c)]⟩
      bounded := by
        refine ⟨0, -(e : Int), ?_, ?_⟩
        · intro v hvV hcoords
          refine ⟨v, vZero, ⟨hvV, fun i => ?_⟩, hwt_zero, by rw [vSmul_vZero, vAdd_zero]⟩
          rcases hcoords i with ⟨a, ha⟩
          exact ⟨a, by rw [zpow_zero, one_mul] at ha; exact ha⟩
        · intro v ⟨u, w, hu, hw, hv⟩ i
          -- v ∈ L_wt, so π^e v ∈ L_root, hence v i = π^{-e} · a
          have hv_wt : weightLatMem D n v := by
            rw [hv]
            apply hwt_add (hroot_sub_wt u hu)
            rw [pi_zpow_natCast]
            exact hwt_smul _ hw
          rcases (hpie_wt_sub_root v hv_wt).2 i with ⟨a, ha⟩
          refine ⟨a, ?_⟩
          have hmul := congrArg ((D.emb D.pi) ^ (-(e : Int)) * ·) ha
          simp only [vSmul] at hmul
          rw [← mul_assoc, pi_zpow_neg_mul, one_mul] at hmul
          exact hmul }
  let L_feit : Fin (e + 1) → ReflLattice D n := fun j => mkFeit j.val
  -- Each L_feit j is S_n-invariant
  have hfeit_inv : ∀ j : Fin (e + 1), (L_feit j).IsSnInvariant := by
    intro j σ v hmem
    rcases hmem with ⟨u, w, hu, hw, hv⟩
    rw [hv, (permRep K n).act_add, (permRep K n).act_smul]
    exact ⟨_, _, hroot_perm σ u hu, hwt_perm σ w hw, rfl⟩
  -- Distinctness up to homothety
  have hfeit_inj : ∀ j₁ j₂ : Fin (e + 1), ReflHomothetic (L_feit j₁) (L_feit j₂) → j₁ = j₂ := by
    intro j₁ j₂ ⟨m, hm⟩
    -- Helper: min valuation of v i - v t for v ∈ L_feit j is 0 (using n ≥ 3!)
    have hdiff_O : ∀ (j : Fin (e + 1)) (v : Fin n → K), (L_feit j).mem v →
        ∀ i t, ∃ a : O, v i - v t = D.emb a := by
      intro j v hmem
      rcases hmem with ⟨u, w, hu, hw, hv⟩
      have hvw : weightLatMem D n v := by
        rw [hv]; apply hwt_add (hroot_sub_wt u hu); rw [pi_zpow_natCast]; exact hwt_smul _ hw
      exact hvw.2
    -- rootVec i0 i1 ∈ L_feit j for every j, and its (i0, i2) difference is 1
    have hrv_mem : ∀ j : Fin (e + 1), (L_feit j).mem (rootVec i0 i1) := by
      intro j
      refine ⟨rootVec i0 i1, vZero, ⟨rootVec_in_V i0 i1, fun t => ?_⟩, hwt_zero, by rw [vSmul_vZero, vAdd_zero]⟩
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      by_cases ht0 : t = i0
      · exact ⟨1, by simp [rootVec, ht0, h01, D.emb_one]⟩
      · by_cases ht1 : t = i1
        · exact ⟨-1, by simp [rootVec, ht1, h01.symm, emb_neg, D.emb_one]⟩
        · exact ⟨0, by simp [rootVec, ht0, ht1, D.emb_zero]⟩
    have hrv_diff : rootVec (K := K) i0 i1 i0 - rootVec (K := K) i0 i1 i2 = 1 := by
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have h20 : i2 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [i2, i0] at this; omega
      have h21 : i2 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i2, i1] at this; omega
      simp [rootVec, h01, h20, h21]
    -- Show m = 0
    have hm0 : m = 0 := by
      have hle0 : 0 ≤ -m := by
        have h1 := (hm (rootVec i0 i1)).1 (hrv_mem j₁)
        rcases hdiff_O j₂ _ h1 i0 i2 with ⟨a, ha⟩
        simp only [vSmul, ← mul_sub, hrv_diff, mul_one] at ha
        exact val_nonneg_of_in_O D (by rw [D.red_one]; exact one_ne_zero) ⟨a, by rw [D.emb_one, mul_one]; exact ha⟩
      have hge0 : 0 ≤ m := by
        have h1 : (L_feit j₁).mem (vSmul ((D.emb D.pi) ^ m) (rootVec i0 i1)) := by
          apply (hm _).2
          rw [vSmul_smul, pi_zpow_neg_mul, vSmul_one]
          exact hrv_mem j₂
        rcases hdiff_O j₁ _ h1 i0 i2 with ⟨a, ha⟩
        simp only [vSmul, ← mul_sub, hrv_diff, mul_one] at ha
        exact val_nonneg_of_in_O D (by rw [D.red_one]; exact one_ne_zero) ⟨a, by rw [D.emb_one, mul_one]; exact ha⟩
      omega
    subst hm0
    have hsame : ∀ v, feitLatMem D n j₁.val v ↔ feitLatMem D n j₂.val v := by
      intro v
      have h := hm v
      have hz : -(0 : Int) = 0 := rfl
      rw [hz, zpow_zero, vSmul_one] at h
      exact h
    -- Show j₁.val ≤ j₂.val and j₂.val ≤ j₁.val
    have hle_dir : ∀ (a b : Nat), a ≤ e → b ≤ e →
        (∀ v, feitLatMem D n a v → feitLatMem D n b v) → b ≤ a := by
      intro a b hae hbe hsub
      have hmem_a : feitLatMem D n a (vSmul (D.emb (D.pi ^ a * 1)) w₀) :=
        (hfeit_char a _).2 ⟨vZero, 1, hroot_zero, (vZero_add _).symm⟩
      rcases (hfeit_char b _).1 (hsub _ hmem_a) with ⟨u, c, hu, heq⟩
      -- (π^a - π^b * c) · w₀ = u ∈ L_root
      have hdiff_root : rootLatMem D n (vSmul (D.emb (D.pi ^ a - D.pi ^ b * c)) w₀) := by
        have h1 : vSmul (D.emb (D.pi ^ a - D.pi ^ b * c)) w₀ = u := by
          rw [emb_sub, sub_eq_add_neg, vAdd_smul, vNeg_smul]
          have h2 : vSmul (D.emb (D.pi ^ a)) w₀ = vAdd u (vSmul (D.emb (D.pi ^ b * c)) w₀) := by
            rw [mul_one] at heq; exact heq
          rw [h2, vAdd_assoc, vAdd_neg_cancel, vAdd_zero]
        rw [h1]; exact hu
      rcases (hw₀_root_iff _).1 hdiff_root with ⟨d, hd⟩
      by_contra hlt
      have hab : a < b := by omega
      -- π^a = π^b * c + π^e * d = π^(a+1) * (...)
      have hdiv : ∃ q : O, D.pi ^ a = D.pi ^ (a + 1) * q := by
        have hb_eq : D.pi ^ b = D.pi ^ (a + 1) * D.pi ^ (b - (a + 1)) := by
          rw [← pow_add]; congr 1; omega
        have he_eq : D.pi ^ e = D.pi ^ (a + 1) * D.pi ^ (e - (a + 1)) := by
          rw [← pow_add]; congr 1; omega
        refine ⟨D.pi ^ (b - (a + 1)) * c + D.pi ^ (e - (a + 1)) * d, ?_⟩
        have h1 : D.pi ^ a = D.pi ^ e * d + D.pi ^ b * c := eq_add_of_sub_eq hd
        rw [h1, add_comm, hb_eq, he_eq, mul_add, mul_assoc, mul_assoc]
      rcases hdiv with ⟨q, hq⟩
      have h1 : (D.emb D.pi) ^ (a : Int) * D.emb (1 : O) =
          (D.emb D.pi) ^ (a : Int) * D.emb (D.pi * q) := by
        calc (D.emb D.pi) ^ (a : Int) * D.emb (1 : O)
            = D.emb (D.pi ^ a) := by rw [D.emb_one, mul_one, pi_zpow_natCast]
          _ = D.emb (D.pi ^ (a + 1) * q) := congrArg D.emb hq
          _ = D.emb (D.pi ^ a * (D.pi * q)) := by rw [pow_succ, mul_assoc]
          _ = (D.emb D.pi) ^ (a : Int) * D.emb (D.pi * q) := by rw [D.emb_mul, ← pi_zpow_natCast]
      have h2 : D.emb (1 : O) = D.emb (D.pi * q) :=
        mul_left_cancel₀ (pi_zpow_ne_zero D (a : Int)) h1
      have hred := congrArg D.red (D.emb_inj h2)
      rw [D.red_one, D.red_mul, red_pi, zero_mul] at hred
      exact one_ne_zero hred
    apply Fin.ext
    have h1 := hle_dir j₁.val j₂.val (by omega) (by omega) (fun v hv => (hsame v).1 hv)
    have h2 := hle_dir j₂.val j₁.val (by omega) (by omega) (fun v hv => (hsame v).2 hv)
    omega
  -- Classification: every S_n-invariant lattice L in V_n is homothetic to a unique L_feit j
  refine ⟨L_feit, fun j => ⟨hfeit_inv j, fun _ => Iff.rfl⟩, hfeit_inj, ?_⟩
  intro L hL_inv
  -- Step 1: Find minimum valuation m of v i - v t over all v ∈ L and i, t : Fin n
  rcases L.bounded with ⟨m₁, m₂, hm₁, hm₂⟩
  -- Witness vector π^{m₁} · rootVec i0 i1 ∈ L has (i0, i2) diff = π^{m₁} · 1
  have hwit_mem : L.mem (vSmul ((D.emb D.pi) ^ m₁) (rootVec i0 i1)) := by
    apply hm₁
    · unfold InReflSubspace; rw [sumFin_vSmul, rootVec_in_V, mul_zero]
    · intro t
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      by_cases ht0 : t = i0
      · exact ⟨1, by simp [vSmul, rootVec, ht0, h01, D.emb_one]⟩
      · by_cases ht1 : t = i1
        · exact ⟨-1, by simp [vSmul, rootVec, ht1, h01.symm, emb_neg, D.emb_one]⟩
        · exact ⟨0, by simp [vSmul, rootVec, ht0, ht1, D.emb_zero]⟩
  -- Every v ∈ L has v i - v t = π^{m₂} · c for some c : O, hence any nonzero diff has val ≥ m₂
  have hdiff_ge_m₂ : ∀ v, L.mem v → ∀ i t, ∃ c : O, v i - v t = (D.emb D.pi) ^ m₂ * D.emb c := by
    intro v hv i t
    rcases hm₂ v hv i with ⟨a, ha⟩
    rcases hm₂ v hv t with ⟨b, hb⟩
    exact ⟨a - b, by rw [ha, hb, emb_sub, mul_sub]⟩
  have hval_diff_ge : ∀ v i t (r : Int) (u : O), L.mem v → D.red u ≠ 0 →
      v i - v t = (D.emb D.pi) ^ r * D.emb u → m₂ ≤ r := by
    intro v i t r u hv hu hvt
    rcases hdiff_ge_m₂ v hv i t with ⟨c, hc⟩
    have h1 : (D.emb D.pi) ^ (r - m₂) * D.emb u = D.emb c := by
      have h2 := congrArg ((D.emb D.pi) ^ (-m₂) * ·) (hvt.symm.trans hc)
      rw [← mul_assoc, ← pi_zpow_add, ← mul_assoc, pi_zpow_neg_mul, one_mul] at h2
      have : -m₂ + r = r - m₂ := by omega
      rw [this] at h2
      exact h2
    have hnn := val_nonneg_of_in_O D hu ⟨c, h1⟩
    omega
  let Pdiff : Int → Prop := fun r =>
    ∃ v : Fin n → K, ∃ i t : Fin n, L.mem v ∧ ∃ u : O, D.red u ≠ 0 ∧ v i - v t = (D.emb D.pi) ^ r * D.emb u
  have hPdiff_m₁ : Pdiff m₁ := by
    refine ⟨vSmul ((D.emb D.pi) ^ m₁) (rootVec i0 i1), i0, i2, hwit_mem, 1,
            by rw [D.red_one]; exact one_ne_zero, ?_⟩
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have h20 : i2 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [i2, i0] at this; omega
    have h21 : i2 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i2, i1] at this; omega
    simp [vSmul, rootVec, h01, h20, h21, D.emb_one]
  have hm₂_le_m₁ : m₂ ≤ m₁ := by
    rcases hPdiff_m₁ with ⟨v, i, t, hv, u, hu, hvt⟩
    exact hval_diff_ge v i t m₁ u hv hu hvt
  rcases exists_min_int_ge Pdiff m₂ m₁ hm₂_le_m₁ hPdiff_m₁ with
    ⟨m, _, ⟨v_min, a_idx, b_idx, hv_min_L, u_min, hu_min, hv_min_diff⟩, hm_min⟩
  -- Define L' = π^{-m} L
  let L'mem : (Fin n → K) → Prop := fun v => L.mem (vSmul ((D.emb D.pi) ^ m) v)
  have hL'_zero : L'mem vZero := by simp only [L'mem, vSmul_vZero]; exact L.zero_mem
  have hL'_add : ∀ {u v}, L'mem u → L'mem v → L'mem (vAdd u v) := by
    intro u v hu hv; simp only [L'mem, vSmul_add]; exact L.add_mem hu hv
  have hL'_smul : ∀ (c : O) {v}, L'mem v → L'mem (vSmul (D.emb c) v) := by
    intro c v hv
    show L.mem (vSmul ((D.emb D.pi) ^ m) (vSmul (D.emb c) v))
    rw [vSmul_smul, mul_comm ((D.emb D.pi) ^ m) (D.emb c), ← vSmul_smul]
    exact L.smul_mem c hv
  have hL'_inv : ∀ (σ : Perm n) v, L'mem v → L'mem ((permRep K n).act σ v) := by
    intro σ v hv; simp only [L'mem] at hv ⊢; rw [← (permRep K n).act_smul]; exact hL_inv σ _ hv
  -- Step 2: L' ⊆ L_wt
  have hL'_sub_wt : ∀ v, L'mem v → weightLatMem D n v := by
    intro v hv
    constructor
    · have hV := L.sub_V _ hv
      unfold InReflSubspace at hV ⊢
      rw [sumFin_vSmul] at hV
      exact (mul_eq_zero.mp hV).resolve_left (pi_zpow_ne_zero D m)
    · intro i t
      by_cases h0 : v i - v t = 0
      · exact ⟨0, by rw [h0, D.emb_zero]⟩
      · rcases D.val_decomp (v i - v t) h0 with ⟨r, u, hu, hru⟩
        have hscaled : (vSmul ((D.emb D.pi) ^ m) v) i - (vSmul ((D.emb D.pi) ^ m) v) t =
            (D.emb D.pi) ^ (m + r) * D.emb u := by
          simp only [vSmul, ← mul_sub, hru, ← mul_assoc, pi_zpow_add]
        have hge_m₂ : m₂ ≤ m + r := hval_diff_ge _ i t (m + r) u hv hu hscaled
        have hge_m : m ≤ m + r := hm_min (m + r) hge_m₂ ⟨_, i, t, hv, u, hu, hscaled⟩
        exact in_O_of_val_nonneg D (by omega) u |>.imp fun c hc => hru.trans hc
  -- Step 3: L_root ⊆ L'
  -- First, rootVec a_idx b_idx ∈ L' using transposition swapPerm a_idx b_idx
  have hab_ne : a_idx ≠ b_idx := by
    intro heq; subst heq; rw [sub_self] at hv_min_diff
    exact mul_ne_zero (pi_zpow_ne_zero D m) (emb_ne_zero_of_red_ne_zero D hu_min) hv_min_diff.symm
  have hroot_ab : L'mem (rootVec a_idx b_idx) := by
    let w := vSmul ((D.emb D.pi) ^ (-m)) v_min
    have hw_L' : L'mem w := by
      simp only [L'mem, w, vSmul_smul, pi_zpow_mul_neg, vSmul_one]; exact hv_min_L
    have hw_diff : w a_idx - w b_idx = D.emb u_min := by
      simp only [w, vSmul, ← mul_sub, hv_min_diff, ← mul_assoc, pi_zpow_neg_mul, one_mul]
    let d_vec := vAdd w (vNeg ((permRep K n).act (swapPerm a_idx b_idx) w))
    have hd_L' : L'mem d_vec := by
      apply hL'_add hw_L'
      have hneg := hL'_smul (-1 : O) (hL'_inv (swapPerm a_idx b_idx) w hw_L')
      rw [emb_neg, D.emb_one, ← vNeg_eq_smul] at hneg
      exact hneg
    rcases unit_of_red_ne_zero D hu_min with ⟨u_inv, hu_inv⟩
    have hscaled : vSmul (D.emb u_inv) d_vec = rootVec a_idx b_idx := by
      have huinv_e : D.emb u_inv * D.emb u_min = 1 := by
        rw [← D.emb_mul, mul_comm u_inv u_min, hu_inv, D.emb_one]
      funext t
      simp only [vSmul, d_vec, vAdd, vNeg, permRep, swapPerm, rootVec]
      by_cases hta : t = a_idx
      · subst hta
        simp only [ite_true, hab_ne, ite_false, neg_zero, add_zero]
        rw [← sub_eq_add_neg, hw_diff, huinv_e]
      · by_cases htb : t = b_idx
        · subst htb
          simp only [hta, ite_false, ite_true, zero_add]
          have hba : w t + -(w a_idx) = -(D.emb u_min) := by
            rw [← hw_diff, neg_sub, sub_eq_add_neg]
          rw [hba, mul_neg, huinv_e]
        · simp only [hta, htb, ite_false, add_neg_cancel, mul_zero, neg_zero, add_zero]
    rw [← hscaled]
    exact hL'_smul u_inv hd_L'
  -- By S_n-invariance, rootVec i t ∈ L' for all i, t : Fin n
  have hroot_all : ∀ i t : Fin n, L'mem (rootVec i t) := by
    intro i t
    by_cases hit : i = t
    · subst hit
      have hz : rootVec (K := K) i i = vZero := by
        funext s; simp only [rootVec, vZero, add_neg_cancel]
      rw [hz]; exact hL'_zero
    · -- Construct σ ∈ S_n sending a_idx ↦ i and b_idx ↦ t via composition of at most 2 transpositions
      have hact_rv : ∀ (σ : Perm n) (p q : Fin n),
          (permRep K n).act σ (rootVec p q) = rootVec (σ.toFun p) (σ.toFun q) := by
        intro σ p q
        funext s
        simp only [permRep, rootVec]
        have hp : σ.invFun s = p ↔ s = σ.toFun p :=
          ⟨fun h => by rw [← h, σ.right_inv], fun h => by rw [h, σ.left_inv]⟩
        have hq : σ.invFun s = q ↔ s = σ.toFun q :=
          ⟨fun h => by rw [← h, σ.right_inv], fun h => by rw [h, σ.left_inv]⟩
        simp only [hp, hq]
      -- First map a_idx to i using τ₁ = swapPerm a_idx i
      let τ₁ := swapPerm a_idx i
      have h1 : L'mem (rootVec i (τ₁.toFun b_idx)) := by
        have h := hL'_inv τ₁ _ hroot_ab
        rw [hact_rv] at h
        have hτa : τ₁.toFun a_idx = i := by simp [τ₁, swapPerm]
        rw [hτa] at h
        exact h
      -- Next map τ₁.toFun b_idx to t while fixing i using τ₂ = swapPerm (τ₁.toFun b_idx) t
      let b' := τ₁.toFun b_idx
      have hb'_ne_i : b' ≠ i := by
        intro heq
        have hτa : τ₁.toFun a_idx = i := by simp [τ₁, swapPerm]
        have h2 := congrArg τ₁.invFun (heq.trans hτa.symm)
        rw [τ₁.left_inv, τ₁.left_inv] at h2
        exact hab_ne h2.symm
      let τ₂ := swapPerm b' t
      have h2 := hL'_inv τ₂ _ h1
      rw [hact_rv] at h2
      have hτ2i : τ₂.toFun i = i := by simp [τ₂, swapPerm, hb'_ne_i.symm, hit]
      have hτ2b : τ₂.toFun b' = t := by simp [τ₂, swapPerm]
      rw [hτ2i, hτ2b] at h2
      exact h2
  -- Therefore L_root ⊆ L'
  have hroot_sub_L' : ∀ v, rootLatMem D n v → L'mem v := by
    intro v ⟨hvV, hvc⟩
    -- v = ∑_{t = 0}^{n-2} v (t+1) · (e_{t+1} - e_{i0})
    have hsum_last : ∀ (m : Nat) (f : Fin (m + 1) → K),
        sumFin f = sumFin (fun t : Fin m => f ⟨t.val, by omega⟩) + f ⟨m, Nat.lt_succ_self m⟩ := by
      intro m
      induction m with
      | zero => intro f; simp [sumFin]
      | succ m ihm =>
        intro f
        calc sumFin f
            = f ⟨0, Nat.zero_lt_succ (m + 1)⟩ + sumFin (fun t : Fin (m + 1) => f ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩) := rfl
          _ = f ⟨0, Nat.zero_lt_succ (m + 1)⟩ + (sumFin (fun t : Fin m => f ⟨t.val + 1, by omega⟩) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) := by
              rw [ihm (fun t : Fin (m + 1) => f ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)]
          _ = sumFin (fun t : Fin (m + 1) => f ⟨t.val, by omega⟩) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
              rw [← add_assoc]; rfl
    have hdecomp_fin : ∀ (k : Nat) (hk : k + 1 ≤ n),
        L'mem (fun s : Fin n =>
          if s = i0 then -(sumFin (fun t : Fin k => v ⟨t.val + 1, by omega⟩))
          else if s.val < k + 1 then v s else 0) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hz : (fun s : Fin n =>
            if s = i0 then -(sumFin (fun t : Fin 0 => v ⟨t.val + 1, by omega⟩))
            else if s.val < 1 then v s else 0) = vZero := by
          funext s
          by_cases hs0 : s = i0
          · simp [hs0, sumFin, vZero]
          · have hgt : ¬ (s.val < 1) := by
              have hne : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
              omega
            simp [hs0, hgt, vZero]
        rw [hz]; exact hL'_zero
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        let idx : Fin n := ⟨k + 1, by omega⟩
        rcases hvc idx with ⟨a_k, ha_k⟩
        have hstep := hL'_add hprev (hL'_smul a_k (hroot_all idx i0))
        have heq : vAdd (fun s : Fin n =>
              if s = i0 then -(sumFin (fun t : Fin k => v ⟨t.val + 1, by omega⟩))
              else if s.val < k + 1 then v s else 0)
            (vSmul (D.emb a_k) (rootVec idx i0)) =
            (fun s : Fin n =>
              if s = i0 then -(sumFin (fun t : Fin (k + 1) => v ⟨t.val + 1, by omega⟩))
              else if s.val < k + 2 then v s else 0) := by
          funext s
          simp only [vAdd, vSmul, rootVec, ← ha_k]
          by_cases hs0 : s = i0
          · subst hs0
            have hne : i0 ≠ idx := by intro h; have := congrArg Fin.val h; dsimp [i0, idx] at this; omega
            simp only [ite_true, hne, ite_false, zero_add, mul_neg, mul_one]
            rw [hsum_last k (fun t : Fin (k + 1) => v ⟨t.val + 1, by omega⟩), neg_add]
          · simp only [hs0, ite_false, neg_zero, add_zero]
            by_cases hsk : s.val < k + 1
            · have hsne : s ≠ idx := by intro h; have := congrArg Fin.val h; dsimp [idx] at this; omega
              have hsk1 : s.val < k + 2 := by omega
              simp [hsk, hsne, hsk1]
            · by_cases hseq : s = idx
              · subst hseq
                have hlt : idx.val < k + 2 := by dsimp [idx]; omega
                simp [hsk, hlt]
              · have hnot1 : ¬ (s.val < k + 2) := by
                  have hne' : s.val ≠ k + 1 := fun h => hseq (Fin.ext h)
                  omega
                simp [hsk, hseq, hnot1]
        rw [heq] at hstep
        exact hstep
    have hfull := hdecomp_fin (n - 1) (by omega)
    have hveq : (fun s : Fin n =>
        if s = i0 then -(sumFin (fun t : Fin (n - 1) => v ⟨t.val + 1, by omega⟩))
        else if s.val < n - 1 + 1 then v s else 0) = v := by
      -- Since sumFin v = 0 and n = (n - 1) + 1, v i0 = -(sumFin tail)
      have htail : v i0 + sumFin (fun t : Fin (n - 1) => v ⟨t.val + 1, by omega⟩) = 0 := by
        have hht := sumFin_head_tail (by omega : 1 ≤ n) v
        rw [hvV] at hht
        exact hht.symm
      funext s
      by_cases hs0 : s = i0
      · subst hs0
        simp only [ite_true]
        exact (eq_neg_of_add_eq_zero_left htail).symm
      · have hlt : s.val < n - 1 + 1 := by omega
        simp [hs0, hlt]
    rw [← hveq]; exact hfull
  -- Step 4: Ideal I = {c : O | c · w₀ ∈ L'} contains π^e, so take minimal j ≤ e with π^j · w₀ ∈ L'
  let Pideal : Int → Prop := fun j => 0 ≤ j ∧ L'mem (vSmul (D.emb (D.pi ^ j.toNat)) w₀)
  have hPideal_e : Pideal (e : Int) := by
    refine ⟨by omega, hroot_sub_L' _ ?_⟩
    rw [Int.toNat_natCast]
    exact (hw₀_root_iff _).2 ⟨1, (mul_one _).symm⟩
  rcases exists_min_int_ge Pideal 0 (e : Int) (by omega) hPideal_e with ⟨jZ, hjZ_nn, ⟨_, hj_mem⟩, hj_min⟩
  have hj_le_e : jZ.toNat ≤ e := by
    have h := hj_min (e : Int) (by omega) hPideal_e
    omega
  let j_fin : Fin (e + 1) := ⟨jZ.toNat, by omega⟩
  -- Show L'mem = feitLatMem D n j_fin.val
  have hL'_eq_feit : ∀ v, L'mem v ↔ feitLatMem D n j_fin.val v := by
    intro v
    constructor
    · intro hv
      rcases hwt_decomp v (hL'_sub_wt v hv) with ⟨u, c, hu, rfl⟩
      have hcw_L' : L'mem (vSmul (D.emb c) w₀) := by
        have h1 : vSmul (D.emb c) w₀ = vAdd (vAdd u (vSmul (D.emb c) w₀)) (vNeg u) := by
          rw [vAdd_comm u, vAdd_assoc, vAdd_neg_cancel, vAdd_zero]
        rw [h1]
        have hnegu := hL'_smul (-1 : O) (hroot_sub_L' u hu)
        rw [emb_neg, D.emb_one, ← vNeg_eq_smul] at hnegu
        exact hL'_add hv hnegu
      -- Show c = π^{j_fin.val} * q for some q : O
      have hc_div : ∃ q : O, c = D.pi ^ j_fin.val * q := by
        by_cases hc0 : c = 0
        · exact ⟨0, by rw [hc0, mul_zero]⟩
        · rcases val_of_in_O_ne_zero D hc0 with ⟨r, u_c, hu_c, rfl⟩
          rcases unit_of_red_ne_zero D hu_c with ⟨u_c_inv, hu_c_inv⟩
          have hr_mem : L'mem (vSmul (D.emb (D.pi ^ r)) w₀) := by
            have h1 := hL'_smul u_c_inv hcw_L'
            rw [vSmul_smul, ← D.emb_mul, mul_comm u_c_inv, mul_assoc, hu_c_inv, mul_one] at h1
            exact h1
          have hj_le_r : j_fin.val ≤ r := by
            have h := hj_min (r : Int) (by omega) ⟨by omega, by rw [Int.toNat_natCast]; exact hr_mem⟩
            dsimp [j_fin]
            omega
          refine ⟨D.pi ^ (r - j_fin.val) * u_c, ?_⟩
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj_le_r]
      rcases hc_div with ⟨q, rfl⟩
      exact (hfeit_char j_fin.val _).2 ⟨u, q, hu, rfl⟩
    · intro hv
      rcases (hfeit_char j_fin.val v).1 hv with ⟨u, c, hu, rfl⟩
      apply hL'_add (hroot_sub_L' u hu)
      rw [D.emb_mul, mul_comm (D.emb (D.pi ^ j_fin.val)), ← vSmul_smul]
      exact hL'_smul c hj_mem
  -- Therefore ReflHomothetic L (L_feit j_fin)
  have hhom : ReflHomothetic L (L_feit j_fin) := by
    refine ⟨m, fun v => ?_⟩
    have h := hL'_eq_feit (vSmul ((D.emb D.pi) ^ (-m)) v)
    simp only [L'mem, vSmul_smul, pi_zpow_mul_neg, vSmul_one] at h
    exact h
  refine ⟨j_fin, hhom, ?_⟩
  intro j' hj'
  -- ReflHomothetic is transitive/symmetric, so L_feit j' and L_feit j_fin are homothetic
  rcases hhom with ⟨m₁', hm₁'⟩
  rcases hj' with ⟨m₂', hm₂'⟩
  apply hfeit_inj j' j_fin
  refine ⟨m₁' - m₂', fun v => ?_⟩
  have h1 := hm₂' (vSmul ((D.emb D.pi) ^ m₂') v)
  rw [vSmul_smul, pi_zpow_neg_mul, vSmul_one] at h1
  have h2 := hm₁' (vSmul ((D.emb D.pi) ^ m₂') v)
  rw [vSmul_smul, ← pi_zpow_add] at h2
  have hexp : -m₁' + m₂' = -(m₁' - m₂') := by omega
  rw [hexp] at h2
  exact h1.symm.trans h2

end Part3

/-! ## Section 5: Part 4 — Exact `S_3` Benchmark Computation -/

section Part4

variable {O K k : Type} [CommRing O] [Field K] [Field k]

private lemma k2ToRefl3_in_V (v : Fin 2 → K) : InReflSubspace (k2ToRefl3 v) := by
  simp only [InReflSubspace, sumFin, k2ToRefl3, add_zero]
  rw [← add_assoc, add_neg_cancel]

private lemma refl3ToK2_k2ToRefl3 (v : Fin 2 → K) : refl3ToK2 (k2ToRefl3 v) = v := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private lemma k2ToRefl3_refl3ToK2 {w : Fin 3 → K} (hw : InReflSubspace w) :
    k2ToRefl3 (refl3ToK2 w) = w := by
  have hsum : w ⟨0, by decide⟩ + w ⟨1, by decide⟩ + w ⟨2, by decide⟩ = 0 := by
    simp only [InReflSubspace, sumFin, add_zero] at hw
    rw [add_assoc]
    exact hw
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ =>
    simp only [k2ToRefl3, refl3ToK2]
    exact (eq_neg_of_add_eq_zero_right hsum).symm

private lemma k2ToRefl3_vZero : k2ToRefl3 (vZero : Fin 2 → K) = vZero := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => simp [k2ToRefl3, vZero]

private lemma k2ToRefl3_vAdd (u v : Fin 2 → K) :
    k2ToRefl3 (vAdd u v) = vAdd (k2ToRefl3 u) (k2ToRefl3 v) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ =>
    simp only [k2ToRefl3, vAdd]
    rw [add_add_add_comm, neg_add]

private lemma k2ToRefl3_vSmul (c : K) (v : Fin 2 → K) :
    k2ToRefl3 (vSmul c v) = vSmul c (k2ToRefl3 v) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ =>
    simp only [k2ToRefl3, vSmul]
    rw [← mul_add, mul_neg]

private lemma refl3ToK2_vZero : refl3ToK2 (vZero : Fin 3 → K) = vZero := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private lemma refl3ToK2_vAdd (u v : Fin 3 → K) :
    refl3ToK2 (vAdd u v) = vAdd (refl3ToK2 u) (refl3ToK2 v) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private lemma refl3ToK2_vSmul (c : K) (v : Fin 3 → K) :
    refl3ToK2 (vSmul c v) = vSmul c (refl3ToK2 v) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private lemma permRep_in_V (σ : Perm 3) {w : Fin 3 → K} (hw : InReflSubspace w) :
    InReflSubspace ((permRep K 3).act σ w) := by
  simp only [InReflSubspace, permRep]
  rw [sumFin_perm σ w]
  exact hw

private lemma k2ToRefl3_act (σ : Perm 3) (v : Fin 2 → K) :
    k2ToRefl3 ((s3StdRep K).act σ v) = (permRep K 3).act σ (k2ToRefl3 v) := by
  exact k2ToRefl3_refl3ToK2 (permRep_in_V σ (k2ToRefl3_in_V v))

private lemma refl3ToK2_act (σ : Perm 3) {w : Fin 3 → K} (hw : InReflSubspace w) :
    refl3ToK2 ((permRep K 3).act σ w) = (s3StdRep K).act σ (refl3ToK2 w) := by
  simp only [s3StdRep]
  rw [k2ToRefl3_refl3ToK2 hw]

private def refl3ToLat2 (D : DVR O K k) (L : ReflLattice D 3) : Lattice D 2 where
  mem v := L.mem (k2ToRefl3 v)
  zero_mem := by rw [k2ToRefl3_vZero]; exact L.zero_mem
  add_mem hu hv := by rw [k2ToRefl3_vAdd]; exact L.add_mem hu hv
  smul_mem := fun a {_} hv => by rw [k2ToRefl3_vSmul]; exact L.smul_mem a hv
  bounded := by
    rcases L.bounded with ⟨m₁, m₂, hlo, hhi⟩
    refine ⟨m₁, m₂, ?_, ?_⟩
    · intro v hv
      apply hlo (k2ToRefl3 v) (k2ToRefl3_in_V v)
      intro j
      match j with
      | ⟨0, _⟩ => exact hv ⟨0, by decide⟩
      | ⟨1, _⟩ => exact hv ⟨1, by decide⟩
      | ⟨2, _⟩ =>
        rcases hv ⟨0, by decide⟩ with ⟨a₀, ha₀⟩
        rcases hv ⟨1, by decide⟩ with ⟨a₁, ha₁⟩
        refine ⟨-(a₀ + a₁), ?_⟩
        simp only [k2ToRefl3]
        rw [ha₀, ha₁, emb_neg, D.emb_add, mul_neg, mul_add, neg_add]
    · intro v hv i
      match i with
      | ⟨0, _⟩ => exact hhi (k2ToRefl3 v) hv ⟨0, by decide⟩
      | ⟨1, _⟩ => exact hhi (k2ToRefl3 v) hv ⟨1, by decide⟩

private def lat2ToRefl3 (D : DVR O K k) (L : Lattice D 2) : ReflLattice D 3 where
  mem w := InReflSubspace w ∧ L.mem (refl3ToK2 w)
  sub_V _ hw := hw.1
  zero_mem := ⟨by simp [InReflSubspace, sumFin, vZero], by rw [refl3ToK2_vZero]; exact L.zero_mem⟩
  add_mem hu hv := ⟨by
    simp only [InReflSubspace] at hu hv ⊢
    rw [sumFin_vAdd, hu.1, hv.1, add_zero],
    by rw [refl3ToK2_vAdd]; exact L.add_mem hu.2 hv.2⟩
  smul_mem a _ hv := ⟨by
    simp only [InReflSubspace] at hv ⊢
    rw [sumFin_vSmul, hv.1, mul_zero],
    by rw [refl3ToK2_vSmul]; exact L.smul_mem a hv.2⟩
  bounded := by
    rcases L.bounded with ⟨m₁, m₂, hlo, hhi⟩
    refine ⟨m₁, m₂, ?_, ?_⟩
    · intro w hw hcoord
      refine ⟨hw, hlo (refl3ToK2 w) (fun i => ?_)⟩
      match i with
      | ⟨0, _⟩ => exact hcoord ⟨0, by decide⟩
      | ⟨1, _⟩ => exact hcoord ⟨1, by decide⟩
    · intro w hw i
      match i with
      | ⟨0, _⟩ => exact hhi (refl3ToK2 w) hw.2 ⟨0, by decide⟩
      | ⟨1, _⟩ => exact hhi (refl3ToK2 w) hw.2 ⟨1, by decide⟩
      | ⟨2, _⟩ =>
        rcases hhi (refl3ToK2 w) hw.2 ⟨0, by decide⟩ with ⟨a₀, ha₀⟩
        rcases hhi (refl3ToK2 w) hw.2 ⟨1, by decide⟩ with ⟨a₁, ha₁⟩
        have hw2 : w ⟨2, by decide⟩ = -(w ⟨0, by decide⟩ + w ⟨1, by decide⟩) := by
          have h := congrFun (k2ToRefl3_refl3ToK2 hw.1) ⟨2, by decide⟩
          exact h.symm
        refine ⟨-(a₀ + a₁), ?_⟩
        simp only [refl3ToK2] at ha₀ ha₁
        rw [hw2, ha₀, ha₁, emb_neg, D.emb_add, mul_neg, mul_add, neg_add]

private lemma refl3ToLat2_inv (D : DVR O K k) {L : ReflLattice D 3} (hinv : L.IsSnInvariant) :
    IsGInvariant (s3StdRep K) (refl3ToLat2 D L) := by
  intro σ v hv
  change L.mem (k2ToRefl3 ((s3StdRep K).act σ v))
  rw [k2ToRefl3_act]
  exact hinv σ (k2ToRefl3 v) hv

private lemma lat2ToRefl3_inv (D : DVR O K k) {L : Lattice D 2} (hinv : IsGInvariant (s3StdRep K) L) :
    (lat2ToRefl3 D L).IsSnInvariant := by
  intro σ w hw
  refine ⟨permRep_in_V σ hw.1, ?_⟩
  rw [refl3ToK2_act σ hw.1]
  exact hinv σ (refl3ToK2 w) hw.2

private lemma homothetic_of_reflHomothetic (D : DVR O K k) {L : Lattice D 2} {L' : ReflLattice D 3}
    (hhom : ReflHomothetic (lat2ToRefl3 D L) L') :
    Homothetic L (refl3ToLat2 D L') := by
  rcases hhom with ⟨m, hm⟩
  refine ⟨m, fun v => ?_⟩
  have h := hm (k2ToRefl3 v)
  simp only [lat2ToRefl3, refl3ToK2_k2ToRefl3] at h
  change L.mem v ↔ L'.mem (k2ToRefl3 (vSmul ((D.emb D.pi) ^ (-m)) v))
  rw [k2ToRefl3_vSmul]
  exact ⟨fun hv => h.1 ⟨k2ToRefl3_in_V v, hv⟩, fun hv => (h.2 hv).2⟩

private lemma reflHomothetic_of_homothetic (D : DVR O K k) {L₁ L₂ : ReflLattice D 3}
    (hhom : Homothetic (refl3ToLat2 D L₁) (refl3ToLat2 D L₂)) :
    ReflHomothetic L₁ L₂ := by
  rcases hhom with ⟨m, hm⟩
  refine ⟨m, fun w => ?_⟩
  by_cases hw : InReflSubspace w
  · have h := hm (refl3ToK2 w)
    change L₁.mem (k2ToRefl3 (refl3ToK2 w)) ↔
        L₂.mem (k2ToRefl3 (vSmul ((D.emb D.pi) ^ (-m)) (refl3ToK2 w))) at h
    rw [k2ToRefl3_vSmul, k2ToRefl3_refl3ToK2 hw] at h
    exact h
  · constructor
    · intro h1; exact False.elim (hw (L₁.sub_V w h1))
    · intro h2
      have hv := L₂.sub_V _ h2
      simp only [InReflSubspace] at hv hw
      rw [sumFin_vSmul] at hv
      rcases mul_eq_zero.1 hv with hpi | hsum
      · exact False.elim (pi_zpow_ne_zero D (-m) hpi)
      · exact False.elim (hw hsum)

private def tau01 : Perm 3 := swapPerm ⟨0, by decide⟩ ⟨1, by decide⟩
private def tau02 : Perm 3 := swapPerm ⟨0, by decide⟩ ⟨2, by decide⟩

private lemma s3_act_tau01 (v : Fin 2 → K) :
    (s3StdRep K).act tau01 v ⟨0, by decide⟩ = v ⟨1, by decide⟩ ∧
    (s3StdRep K).act tau01 v ⟨1, by decide⟩ = v ⟨0, by decide⟩ := by
  constructor <;> simp [s3StdRep, refl3ToK2, permRep, k2ToRefl3, tau01, swapPerm]

private lemma s3_act_tau02 (v : Fin 2 → K) :
    (s3StdRep K).act tau02 v ⟨0, by decide⟩ = -(v ⟨0, by decide⟩ + v ⟨1, by decide⟩) ∧
    (s3StdRep K).act tau02 v ⟨1, by decide⟩ = v ⟨1, by decide⟩ := by
  constructor <;> simp [s3StdRep, refl3ToK2, permRep, k2ToRefl3, tau02, swapPerm]

/-- Standard `O^2` lattice in `K^2` (corresponding to the `A_2` root lattice in `V_3`). -/
private def stdLat2 (D : DVR O K k) : Lattice D 2 where
  mem v := ∀ i : Fin 2, ∃ a : O, v i = D.emb a
  zero_mem := fun _ => ⟨0, D.emb_zero.symm⟩
  add_mem hu hv i := by
    rcases hu i with ⟨a, ha⟩
    rcases hv i with ⟨b, hb⟩
    exact ⟨a + b, by simp [vAdd, ha, hb, D.emb_add]⟩
  smul_mem := fun c {_} hv i => by
    rcases hv i with ⟨a, ha⟩
    exact ⟨c * a, by simp [vSmul, ha, D.emb_mul]⟩
  bounded := ⟨0, 0,
    fun _ hv i => by rcases hv i with ⟨a, ha⟩; rw [zpow_zero, one_mul] at ha; exact ⟨a, ha⟩,
    fun _ hv i => by rcases hv i with ⟨a, ha⟩; exact ⟨a, by rw [zpow_zero, one_mul]; exact ha⟩⟩

private lemma stdLat2_isGInvariant (D : DVR O K k) :
    IsGInvariant (s3StdRep K) (stdLat2 D) := by
  intro σ v hv i
  rcases hv ⟨0, by decide⟩ with ⟨a, ha⟩
  rcases hv ⟨1, by decide⟩ with ⟨b, hb⟩
  have hk2 : ∀ j : Fin 3, ∃ c : O, k2ToRefl3 v j = D.emb c := by
    intro j
    match j with
    | ⟨0, _⟩ => exact ⟨a, ha⟩
    | ⟨1, _⟩ => exact ⟨b, hb⟩
    | ⟨2, _⟩ =>
      refine ⟨-(a + b), ?_⟩
      change -(v ⟨0, by decide⟩ + v ⟨1, by decide⟩) = D.emb (-(a + b))
      rw [ha, hb, emb_neg, D.emb_add]
  match i with
  | ⟨0, _⟩ => exact hk2 (σ.invFun ⟨0, by decide⟩)
  | ⟨1, _⟩ => exact hk2 (σ.invFun ⟨1, by decide⟩)

private lemma scaleLattice1_stdLat2_iff (D : DVR O K k) (a b : O)
    (v : Fin 2 → K) (hv0 : v ⟨0, by decide⟩ = D.emb a) (hv1 : v ⟨1, by decide⟩ = D.emb b) :
    scaleLattice 1 (stdLat2 D) v ↔ D.red a = 0 ∧ D.red b = 0 := by
  have h1 : ∀ c : O, (∃ r : O, (D.emb D.pi) ^ (-1 : Int) * D.emb c = D.emb r) ↔ D.red c = 0 := by
    intro c
    constructor
    · rintro ⟨r, hr⟩
      have hmul : D.emb c = D.emb (D.pi * r) := by
        rw [D.emb_mul, ← hr, ← mul_assoc, pi_mul_pi_zpow_neg1, one_mul]
      have hc : c = D.pi * r := D.emb_inj hmul
      rw [hc, D.red_mul, red_pi, zero_mul]
    · intro hred
      rcases (D.ker_red c).1 hred with ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      rw [D.emb_mul, ← mul_assoc, pi_zpow_neg1_mul_pi, one_mul]
  constructor
  · intro hv
    have h0 := hv ⟨0, by decide⟩
    have h1' := hv ⟨1, by decide⟩
    simp only [vSmul, hv0, hv1] at h0 h1'
    exact ⟨(h1 a).1 h0, (h1 b).1 h1'⟩
  · rintro ⟨ha, hb⟩ i
    match i with
    | ⟨0, _⟩ => simp only [vSmul, hv0]; exact (h1 a).2 ha
    | ⟨1, _⟩ => simp only [vSmul, hv1]; exact (h1 b).2 hb

/-- In `stdLat2 D`, any `S_3`-invariant proper nonzero `RedSubspace` forces `D.red 3 = 0`. -/
private lemma stdLat2_redIrreducible_of_red_three_ne_zero (D : DVR O K k)
    (h3 : D.red (3 : O) ≠ 0) : RedIrreducible (s3StdRep K) (stdLat2 D) := by
  intro W hW_inv hW_prop
  rcases redSubspace_dim1 D (stdLat2 D) W hW_prop with ⟨v₀, hv₀_W_raw, hv₀_npi, hW_span⟩
  have hv₀_mem : (stdLat2 D).mem v₀ := W.sub_L v₀ hv₀_W_raw
  rcases hv₀_mem ⟨0, by decide⟩ with ⟨a, ha⟩
  rcases hv₀_mem ⟨1, by decide⟩ with ⟨b, hb⟩
  have hab_nz : D.red a ≠ 0 ∨ D.red b ≠ 0 := by
    by_contra h
    push Not at h
    exact hv₀_npi ((scaleLattice1_stdLat2_iff D a b v₀ ha hb).2 h)
  have hv₀_W : W.mem v₀ := by
    rw [hW_span]
    refine ⟨1, ?_⟩
    rw [D.emb_one, vSmul_one, vAdd_neg_cancel]
    exact scaleLattice_zero_mem (stdLat2 D) 1
  -- Action of tau01 on v0
  have htau01_W : W.mem ((s3StdRep K).act tau01 v₀) := hW_inv tau01 v₀ hv₀_W
  rcases (hW_span _).1 htau01_W with ⟨l₁, hl₁⟩
  have h01 := s3_act_tau01 v₀
  have hsub01_0 : vAdd ((s3StdRep K).act tau01 v₀) (vNeg (vSmul (D.emb l₁) v₀)) ⟨0, by decide⟩ =
      D.emb (b - l₁ * a) := by
    simp only [vAdd, vNeg, vSmul, h01.1, ha, hb, emb_sub, D.emb_mul]
    rw [sub_eq_add_neg]
  have hsub01_1 : vAdd ((s3StdRep K).act tau01 v₀) (vNeg (vSmul (D.emb l₁) v₀)) ⟨1, by decide⟩ =
      D.emb (a - l₁ * b) := by
    simp only [vAdd, vNeg, vSmul, h01.2, ha, hb, emb_sub, D.emb_mul]
    rw [sub_eq_add_neg]
  have hred01 := (scaleLattice1_stdLat2_iff D (b - l₁ * a) (a - l₁ * b) _ hsub01_0 hsub01_1).1 hl₁
  have hba : D.red b = D.red l₁ * D.red a := by
    have h := hred01.1
    rw [red_sub, D.red_mul] at h
    exact sub_eq_zero.1 h
  have hab : D.red a = D.red l₁ * D.red b := by
    have h := hred01.2
    rw [red_sub, D.red_mul] at h
    exact sub_eq_zero.1 h
  -- Action of tau02 on v0
  have htau02_W : W.mem ((s3StdRep K).act tau02 v₀) := hW_inv tau02 v₀ hv₀_W
  rcases (hW_span _).1 htau02_W with ⟨l₂, hl₂⟩
  have h02 := s3_act_tau02 v₀
  let c : O := -(a + b)
  have hsub02_0 : vAdd ((s3StdRep K).act tau02 v₀) (vNeg (vSmul (D.emb l₂) v₀)) ⟨0, by decide⟩ =
      D.emb (c - l₂ * a) := by
    simp only [vAdd, vNeg, vSmul, h02.1, ha, hb, c, emb_sub, emb_neg, D.emb_add, D.emb_mul]
    rw [sub_eq_add_neg]
  have hsub02_1 : vAdd ((s3StdRep K).act tau02 v₀) (vNeg (vSmul (D.emb l₂) v₀)) ⟨1, by decide⟩ =
      D.emb (b - l₂ * b) := by
    simp only [vAdd, vNeg, vSmul, h02.2, hb, emb_sub, D.emb_mul]
    rw [sub_eq_add_neg]
  have hred02 := (scaleLattice1_stdLat2_iff D (c - l₂ * a) (b - l₂ * b) _ hsub02_0 hsub02_1).1 hl₂
  have hca : D.red c = D.red l₂ * D.red a := by
    have h := hred02.1
    rw [red_sub, D.red_mul] at h
    exact sub_eq_zero.1 h
  have hbb : D.red b = D.red l₂ * D.red b := by
    have h := hred02.2
    rw [red_sub, D.red_mul] at h
    exact sub_eq_zero.1 h
  -- l₁^2 = 1
  have hl1_sq : D.red l₁ * D.red l₁ = 1 := by
    rcases hab_nz with ha_nz | hb_nz
    · have h1 : D.red a = (D.red l₁ * D.red l₁) * D.red a := by
        rw [mul_assoc, ← hba]; exact hab
      have h2 : (D.red l₁ * D.red l₁ - 1) * D.red a = 0 := by
        rw [sub_mul, one_mul, ← h1, sub_self]
      rcases mul_eq_zero.1 h2 with hsq | h0
      · exact sub_eq_zero.1 hsq
      · exact False.elim (ha_nz h0)
    · have h1 : D.red b = (D.red l₁ * D.red l₁) * D.red b := by
        rw [mul_assoc, ← hab]; exact hba
      have h2 : (D.red l₁ * D.red l₁ - 1) * D.red b = 0 := by
        rw [sub_mul, one_mul, ← h1, sub_self]
      rcases mul_eq_zero.1 h2 with hsq | h0
      · exact sub_eq_zero.1 hsq
      · exact False.elim (hb_nz h0)
  have hl1_cases : D.red l₁ = 1 ∨ D.red l₁ = -1 := by
    have hfac : (D.red l₁ - 1) * (D.red l₁ + 1) = 0 := by
      rw [sub_mul, mul_add, mul_one, one_mul, hl1_sq, add_comm (1 : k) (D.red l₁),
        add_sub_add_left_eq_sub, sub_self]
    rcases mul_eq_zero.1 hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  rcases hl1_cases with hl1_1 | hl1_neg1
  · -- D.red l₁ = 1 => D.red b = D.red a ≠ 0 => D.red l₂ = 1 => D.red c = D.red a => 3 * D.red a = 0
    rw [hl1_1, one_mul] at hba
    have ha_nz : D.red a ≠ 0 := by
      rcases hab_nz with h | h
      · exact h
      · rw [hba] at h; exact h
    have hb_nz : D.red b ≠ 0 := by rw [hba]; exact ha_nz
    have hl2_1 : D.red l₂ = 1 := by
      have h1 : (D.red l₂ - 1) * D.red b = 0 := by
        rw [sub_mul, one_mul, ← hbb, sub_self]
      rcases mul_eq_zero.1 h1 with h | h
      · exact sub_eq_zero.1 h
      · exact False.elim (hb_nz h)
    rw [hl2_1, one_mul] at hca
    have hsum0 : D.red a + D.red b + D.red c = 0 := by
      simp only [c, red_neg, D.red_add]
      exact add_neg_cancel (D.red a + D.red b)
    have h3a : D.red (3 : O) * D.red a = 0 := by
      have h3k : D.red (3 : O) = (1 : k) + 1 + 1 := by
        have h3n : (3 : O) = ((3 : Nat) : O) := Nat.cast_ofNat.symm
        rw [h3n, red_natCast, show (3 : Nat) = 2 + 1 from rfl, Nat.cast_add,
          show (2 : Nat) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
      rw [h3k, add_mul, add_mul, one_mul]
      calc D.red a + D.red a + D.red a
          = D.red a + D.red b + D.red c := by rw [hba, hca]
        _ = 0 := hsum0
    rcases mul_eq_zero.1 h3a with h | h
    · exact h3 h
    · exact ha_nz h
  · -- D.red l₁ = -1 => D.red b = -D.red a ≠ 0 => D.red c = 0 => D.red l₂ = 1 => D.red a = 0
    rw [hl1_neg1, neg_one_mul] at hba
    have ha_nz : D.red a ≠ 0 := by
      rcases hab_nz with h | h
      · exact h
      · rw [hba] at h; exact fun ha0 => h (by rw [ha0, neg_zero])
    have hb_nz : D.red b ≠ 0 := by
      rw [hba]; exact neg_ne_zero.2 ha_nz
    have hc0 : D.red c = 0 := by
      simp only [c, red_neg, D.red_add, hba, add_neg_cancel, neg_zero]
    have hl2_1 : D.red l₂ = 1 := by
      have h1 : (D.red l₂ - 1) * D.red b = 0 := by
        rw [sub_mul, one_mul, ← hbb, sub_self]
      rcases mul_eq_zero.1 h1 with h | h
      · exact sub_eq_zero.1 h
      · exact False.elim (hb_nz h)
    rw [hl2_1, one_mul] at hca
    exact ha_nz (hca.symm.trans hc0)

private lemma add_sub_add_comm_K (a b c d : K) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  simp only [sub_eq_add_neg, neg_add]
  rw [add_assoc a b (-c + -d), add_left_comm b (-c) (-d), ← add_assoc a (-c)]

private lemma three_sub_sum_K (x a b c : K) :
    (x - a) + (x - b) + (x - c) = (x + x + x) - (a + b + c) := by
  rw [add_sub_add_comm_K, add_sub_add_comm_K]

private theorem part4_s3_benchmark (D : DVR O K k) :
    (D.red (3 : O) ≠ 0 →
      ∃ L₀ : Lattice D 2, IsGInvariant (s3StdRep K) L₀ ∧ RedIrreducible (s3StdRep K) L₀ ∧
        ∀ L : Lattice D 2, IsGInvariant (s3StdRep K) L → Homothetic L L₀ ∧ RedIso (s3StdRep K) L L₀) ∧
    ((∃ u : O, D.red u ≠ 0 ∧ (3 : O) = D.pi * u) →
      ∃ L₀ L₁ : Lattice D 2,
        IsGInvariant (s3StdRep K) L₀ ∧ IsGInvariant (s3StdRep K) L₁ ∧
        ¬ Homothetic L₀ L₁ ∧
        RedReducibleNonSemisimple (s3StdRep K) L₀ ∧
        RedReducibleNonSemisimple (s3StdRep K) L₁ ∧
        ¬ RedIso (s3StdRep K) L₀ L₁ ∧
        ∀ L : Lattice D 2, IsGInvariant (s3StdRep K) L →
          Homothetic L L₀ ∨ Homothetic L L₁) := by
  constructor
  · -- Case 1: v_π(3) = 0
    intro h3
    have hinv := stdLat2_isGInvariant D
    have hirr := stdLat2_redIrreducible_of_red_three_ne_zero D h3
    refine ⟨stdLat2 D, hinv, hirr, fun L hL => part1_rigidity D 2 (s3StdRep K) (stdLat2 D) hinv hirr L hL⟩
  · -- Case 2: v_π(3) = 1
    rintro ⟨u, hu, h3⟩
    have h3_eq_sum : (D.emb (3 : O) : K) = 1 + 1 + 1 := by
      have h3n : (3 : O) = ((3 : Nat) : O) := Nat.cast_ofNat.symm
      rw [h3n, emb_natCast, show (3 : Nat) = 2 + 1 from rfl, Nat.cast_add,
        show (2 : Nat) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
    have h3_pow : ∃ u' : O, D.red u' ≠ 0 ∧ ((3 : Nat) : O) = D.pi ^ 1 * u' :=
      ⟨u, hu, by rw [pow_one]; exact h3⟩
    rcases part3_feit D 3 1 (Nat.le_refl 3) h3_pow with ⟨L_feit, hfeit_spec, hfeit_inj, hfeit_ex⟩
    let L₀ : Lattice D 2 := refl3ToLat2 D (L_feit ⟨0, by decide⟩)
    let L₁ : Lattice D 2 := refl3ToLat2 D (L_feit ⟨1, by decide⟩)
    have hL₀_inv : IsGInvariant (s3StdRep K) L₀ :=
      refl3ToLat2_inv D (hfeit_spec ⟨0, by decide⟩).1
    have hL₁_inv : IsGInvariant (s3StdRep K) L₁ :=
      refl3ToLat2_inv D (hfeit_spec ⟨1, by decide⟩).1
    have hL₀_not_hom_L₁ : ¬ Homothetic L₀ L₁ := by
      intro hhom
      have h01 := hfeit_inj ⟨0, by decide⟩ ⟨1, by decide⟩ (reflHomothetic_of_homothetic D hhom)
      cases h01
    have hall : ∀ L : Lattice D 2, IsGInvariant (s3StdRep K) L →
        Homothetic L L₀ ∨ Homothetic L L₁ := by
      intro L hL
      rcases hfeit_ex (lat2ToRefl3 D L) (lat2ToRefl3_inv D hL) with ⟨j, hj, _⟩
      match j with
      | ⟨0, _⟩ => exact Or.inl (homothetic_of_reflHomothetic D hj)
      | ⟨1, _⟩ => exact Or.inr (homothetic_of_reflHomothetic D hj)
    -- Helper: w' ∈ L_wt => D.emb D.pi * w' i ∈ D.emb O
    have hpi_wt_in_O : ∀ w' : Fin 3 → K, weightLatMem D 3 w' → ∀ i : Fin 3,
        ∃ a : O, D.emb D.pi * w' i = D.emb a := by
      intro w' hw' i
      rcases hw'.2 i ⟨0, by decide⟩ with ⟨d₀, hd₀⟩
      rcases hw'.2 i ⟨1, by decide⟩ with ⟨d₁, hd₁⟩
      rcases hw'.2 i ⟨2, by decide⟩ with ⟨d₂, hd₂⟩
      rcases unit_of_red_ne_zero D hu with ⟨u_inv, hu_inv⟩
      have hsum_w : w' ⟨0, by decide⟩ + w' ⟨1, by decide⟩ + w' ⟨2, by decide⟩ = 0 := by
        have h := hw'.1
        simp only [InReflSubspace, sumFin, add_zero] at h
        rw [add_assoc]; exact h
      have h3wi : D.emb (3 : O) * w' i = D.emb (d₀ + d₁ + d₂) := by
        rw [h3_eq_sum, add_mul, add_mul, one_mul, D.emb_add, D.emb_add, ← hd₀, ← hd₁, ← hd₂,
          three_sub_sum_K, hsum_w, sub_zero]
      have h1 : D.emb D.pi * D.emb u * w' i = D.emb (d₀ + d₁ + d₂) := by
        rw [← D.emb_mul, ← h3]; exact h3wi
      have h2 : D.emb u_inv * (D.emb D.pi * D.emb u * w' i) =
          D.emb u_inv * D.emb (d₀ + d₁ + d₂) := congrArg (D.emb u_inv * ·) h1
      have h3' : D.emb u_inv * (D.emb D.pi * D.emb u * w' i) = D.emb D.pi * w' i := by
        calc D.emb u_inv * (D.emb D.pi * D.emb u * w' i)
            = D.emb D.pi * (D.emb u * D.emb u_inv) * w' i := by
                rw [mul_comm (D.emb u_inv), mul_assoc, mul_assoc, mul_comm (w' i), ← mul_assoc,
                  mul_assoc (D.emb D.pi), ← mul_assoc (D.emb u), ← mul_assoc (D.emb D.pi)]
          _ = D.emb D.pi * 1 * w' i := by rw [← D.emb_mul, hu_inv, D.emb_one]
          _ = D.emb D.pi * w' i := by rw [mul_one]
      rw [h3', ← D.emb_mul] at h2
      exact ⟨u_inv * (d₀ + d₁ + d₂), h2⟩
    -- Characterize L₀.mem as weightLatMem and L₁.mem as rootLatMem
    have hL₀_mem : ∀ v, L₀.mem v ↔ weightLatMem D 3 (k2ToRefl3 v) := by
      intro v
      change (L_feit ⟨0, by decide⟩).mem (k2ToRefl3 v) ↔ weightLatMem D 3 (k2ToRefl3 v)
      rw [(hfeit_spec ⟨0, by decide⟩).2]
      constructor
      · rintro ⟨u', w', hu', hw', hvw⟩
        refine ⟨k2ToRefl3_in_V v, fun i j => ?_⟩
        rcases hu'.2 i with ⟨ai, hai⟩
        rcases hu'.2 j with ⟨aj, haj⟩
        rcases hw'.2 i j with ⟨d, hd⟩
        refine ⟨ai - aj + d, ?_⟩
        rw [hvw]
        change (u' i + (D.emb D.pi) ^ (0 : Int) * w' i) - (u' j + (D.emb D.pi) ^ (0 : Int) * w' j) = _
        rw [zpow_zero, one_mul, one_mul, add_sub_add_comm_K, D.emb_add, emb_sub, ← hai, ← haj, ← hd]
      · intro hw
        exact ⟨vZero, k2ToRefl3 v,
          ⟨by simp [InReflSubspace, sumFin, vZero], fun _ => ⟨0, D.emb_zero.symm⟩⟩,
          hw, by change k2ToRefl3 v = vAdd vZero (vSmul ((D.emb D.pi) ^ (0 : Int)) (k2ToRefl3 v))
                 rw [zpow_zero, vSmul_one, vZero_add]⟩
    have hL₁_mem : ∀ v, L₁.mem v ↔ rootLatMem D 3 (k2ToRefl3 v) := by
      intro v
      change (L_feit ⟨1, by decide⟩).mem (k2ToRefl3 v) ↔ rootLatMem D 3 (k2ToRefl3 v)
      rw [(hfeit_spec ⟨1, by decide⟩).2]
      constructor
      · rintro ⟨u', w', hu', hw', hvw⟩
        refine ⟨k2ToRefl3_in_V v, fun i => ?_⟩
        rcases hu'.2 i with ⟨ai, hai⟩
        rcases hpi_wt_in_O w' hw' i with ⟨b, hb⟩
        refine ⟨ai + b, ?_⟩
        rw [hvw]
        change u' i + (D.emb D.pi) ^ (1 : Int) * w' i = _
        rw [pi_zpow_one, D.emb_add, hai, hb]
      · intro hr
        exact ⟨k2ToRefl3 v, vZero, hr,
          ⟨by simp [InReflSubspace, sumFin, vZero], fun _ _ => ⟨0, by simp [vZero, D.emb_zero]⟩⟩,
          by rw [vSmul_vZero, vAdd_zero]⟩
    -- Inclusion L₁ ⊆ L₀ and π L₀ ⊆ L₁
    have hL1_sub_L0 : LatSub L₁ L₀ := by
      intro v hv
      rw [hL₁_mem] at hv
      rw [hL₀_mem]
      refine ⟨hv.1, fun i j => ?_⟩
      rcases hv.2 i with ⟨ai, hai⟩
      rcases hv.2 j with ⟨aj, haj⟩
      exact ⟨ai - aj, by rw [emb_sub, hai, haj]⟩
    have hpiL0_sub_L1 : LatSub (mkScaledLattice L₀ 1) L₁ := by
      intro v hv
      change L₀.mem (vSmul ((D.emb D.pi) ^ (-1 : Int)) v) at hv
      rw [hL₀_mem] at hv
      rw [hL₁_mem]
      refine ⟨k2ToRefl3_in_V v, fun i => ?_⟩
      let w' : Fin 3 → K := k2ToRefl3 (vSmul ((D.emb D.pi) ^ (-1 : Int)) v)
      have hw'_eq : k2ToRefl3 v = vSmul (D.emb D.pi) w' := by
        simp only [w', k2ToRefl3_vSmul, vSmul_smul, pi_mul_pi_zpow_neg1, vSmul_one]
      rcases hpi_wt_in_O w' hv i with ⟨a, ha⟩
      exact ⟨a, by rw [hw'_eq]; exact ha⟩
    -- Strict inclusions: L₀ ≠ L₁ and L₁ ≠ π L₀
    have hL0_nsub_L1 : ¬ LatSub L₀ L₁ := by
      intro hsub
      apply hL₀_not_hom_L₁
      refine ⟨0, fun v => ?_⟩
      rw [scaleLattice_zero_eq]
      exact ⟨hsub v, hL1_sub_L0 v⟩
    have hL1_nsub_piL0 : ¬ LatSub L₁ (mkScaledLattice L₀ 1) := by
      intro hsub
      apply hL₀_not_hom_L₁
      refine ⟨-1, fun v => ?_⟩
      simp only [scaleLattice]
      constructor
      · intro hv
        have h1 : (mkScaledLattice L₀ 1).mem (vSmul ((D.emb D.pi) ^ (1 : Int)) v) := by
          change L₀.mem (vSmul ((D.emb D.pi) ^ (-1 : Int)) (vSmul ((D.emb D.pi) ^ (1 : Int)) v))
          rw [vSmul_smul, pi_zpow_neg_mul, vSmul_one]
          exact hv
        exact hpiL0_sub_L1 _ h1
      · intro hv
        have h1 : (mkScaledLattice L₀ 1).mem (vSmul ((D.emb D.pi) ^ (1 : Int)) v) := hsub _ hv
        change L₀.mem (vSmul ((D.emb D.pi) ^ (-1 : Int)) (vSmul ((D.emb D.pi) ^ (1 : Int)) v)) at h1
        rw [vSmul_smul, pi_zpow_neg_mul, vSmul_one] at h1
        exact h1
    -- Explicit witness vectors for strict inclusions
    have hL0_has_not_L1 : ∃ v, L₀.mem v ∧ ¬ L₁.mem v := by
      by_contra h
      push Not at h
      exact hL0_nsub_L1 h
    have hL1_has_not_piL0 : ∃ v, L₁.mem v ∧ ¬ scaleLattice 1 L₀ v := by
      by_contra h
      push Not at h
      exact hL1_nsub_piL0 h
    -- L₁ is a sub-neighbor of L₀
    have hsub_L0_L1 : IsSubNeighbor L₀ L₁ :=
      ⟨fun v hv => hpiL0_sub_L1 v hv, hL1_sub_L0, hL1_has_not_piL0, hL0_has_not_L1⟩
    -- π L₀ is a sub-neighbor of L₁
    have hsub_L1_piL0 : IsSubNeighbor L₁ (mkScaledLattice L₀ 1) := by
      refine ⟨fun v hv => hL1_sub_L0 _ hv, hpiL0_sub_L1, ?_, hL1_has_not_piL0⟩
      rcases hL0_has_not_L1 with ⟨v, hv0, hv1⟩
      refine ⟨vSmul (D.emb D.pi) v, ?_, ?_⟩
      · change L₀.mem (vSmul ((D.emb D.pi) ^ (-1 : Int)) (vSmul (D.emb D.pi) v))
        rw [vSmul_smul, pi_zpow_neg1_mul_pi, vSmul_one]
        exact hv0
      · intro hpi
        change L₁.mem (vSmul ((D.emb D.pi) ^ (-1 : Int)) (vSmul (D.emb D.pi) v)) at hpi
        rw [vSmul_smul, pi_zpow_neg1_mul_pi, vSmul_one] at hpi
        exact hv1 hpi
    -- Helper: if L' is a sub-neighbor of L, L' cannot be homothetic to L
    have hnot_hom_sub : ∀ (A B : Lattice D 2), IsSubNeighbor A B → ¬ Homothetic B A := by
      rintro A B ⟨hpiAB, hBA, ⟨v₁, hv₁B, hv₁npi⟩, ⟨v₂, hv₂A, hv₂nB⟩⟩ ⟨m, hm⟩
      by_cases hm0 : m ≤ 0
      · apply hv₂nB
        rw [hm]
        exact scaleLattice_mono A hm0 ((scaleLattice_zero_eq A v₂).2 hv₂A)
      · have hm1 : 1 ≤ m := by omega
        apply hv₁npi
        rw [hm] at hv₁B
        exact scaleLattice_mono A hm1 hv₁B
    -- Uniqueness of S_3-invariant sub-neighbor of L₀ => Ribet gives RedReducibleNonSemisimple L₀
    have hribet_L0 : RedReducibleNonSemisimple (s3StdRep K) L₀ := by
      apply part2D_ribet D (s3StdRep K) L₀ hL₀_inv
      refine ⟨L₁, hL₁_inv, hsub_L0_L1, fun L' hL'_inv hL'_sub => ?_⟩
      rcases hall L' hL'_inv with hhom0 | ⟨m, hm⟩
      · exact False.elim (hnot_hom_sub L₀ L' hL'_sub hhom0)
      · have hm_ge0 : 0 ≤ m := by
          by_contra hlt
          have hle : m ≤ -1 := by omega
          apply hL1_nsub_piL0
          intro v hv
          have hmem : L'.mem (vSmul ((D.emb D.pi) ^ (-1 : Int)) v) := by
            rw [hm]
            change L₁.mem (vSmul ((D.emb D.pi) ^ (-m)) (vSmul ((D.emb D.pi) ^ (-1 : Int)) v))
            rw [vSmul_smul, ← pi_zpow_add]
            have hsc := scaleLattice_mono L₁ (m₁ := m + 1) (m₂ := 0) (by omega)
              ((scaleLattice_zero_eq L₁ v).2 hv)
            change L₁.mem (vSmul ((D.emb D.pi) ^ (-(m + 1))) v) at hsc
            have heq : -(m + 1) = -m + -1 := by omega
            rw [heq] at hsc
            exact hsc
          exact hL'_sub.2.1 _ hmem
        have hm_le0 : m ≤ 0 := by
          by_contra hgt
          have hge : 1 ≤ m := by omega
          apply hL0_nsub_L1
          intro v hv
          have hv_piL0 : scaleLattice 1 L₀ (vSmul (D.emb D.pi) v) := by
            change L₀.mem (vSmul ((D.emb D.pi) ^ (-1 : Int)) (vSmul (D.emb D.pi) v))
            rw [vSmul_smul, pi_zpow_neg1_mul_pi, vSmul_one]
            exact hv
          have hv_L' := hL'_sub.1 _ hv_piL0
          rw [hm] at hv_L'
          change L₁.mem (vSmul ((D.emb D.pi) ^ (-m)) (vSmul (D.emb D.pi) v)) at hv_L'
          rw [vSmul_smul] at hv_L'
          have h1 : (D.emb D.pi) ^ (-m) * D.emb D.pi = (D.emb D.pi) ^ (-(m - 1)) := by
            rw [pi_zpow_mul_pi]; congr 1; omega
          rw [h1] at hv_L'
          have hsc : scaleLattice (m - 1) L₁ v := hv_L'
          have h0 := scaleLattice_mono L₁ (m₁ := 0) (m₂ := m - 1) (by omega) hsc
          rw [scaleLattice_zero_eq] at h0
          exact h0
        have hm0 : m = 0 := by omega
        intro v
        rw [hm, hm0, scaleLattice_zero_eq]
    -- Uniqueness of S_3-invariant sub-neighbor of L₁ => Ribet gives RedReducibleNonSemisimple L₁
    have hribet_L1 : RedReducibleNonSemisimple (s3StdRep K) L₁ := by
      apply part2D_ribet D (s3StdRep K) L₁ hL₁_inv
      refine ⟨mkScaledLattice L₀ 1, scaleLattice_isGInvariant (s3StdRep K) L₀ hL₀_inv 1,
        hsub_L1_piL0, fun L' hL'_inv hL'_sub => ?_⟩
      rcases hall L' hL'_inv with ⟨m, hm⟩ | hhom1
      · have hm_ge1 : 1 ≤ m := by
          by_contra hlt
          have hle : m ≤ 0 := by omega
          apply hL0_nsub_L1
          intro v hv
          have hmem : L'.mem v := by
            rw [hm]
            exact scaleLattice_mono L₀ hle ((scaleLattice_zero_eq L₀ v).2 hv)
          exact hL'_sub.2.1 v hmem
        have hm_le1 : m ≤ 1 := by
          by_contra hgt
          have hge : 2 ≤ m := by omega
          rcases hL'_sub.2.2.1 with ⟨v, hvL', hvnpi⟩
          apply hvnpi
          rw [hm] at hvL'
          have h2 : scaleLattice 2 L₀ v := scaleLattice_mono L₀ hge hvL'
          change L₀.mem (vSmul ((D.emb D.pi) ^ (-2 : Int)) v) at h2
          have h1 : (mkScaledLattice L₀ 1).mem (vSmul ((D.emb D.pi) ^ (-1 : Int)) v) := by
            change L₀.mem (vSmul ((D.emb D.pi) ^ (-1 : Int)) (vSmul ((D.emb D.pi) ^ (-1 : Int)) v))
            rw [vSmul_smul, ← pi_zpow_add]
            exact h2
          exact hpiL0_sub_L1 _ h1
        have hm1 : m = 1 := by omega
        intro v
        rw [hm, hm1]
        rfl
      · exact False.elim (hnot_hom_sub L₁ L' hL'_sub hhom1)
    -- ¬ RedIso (s3StdRep K) L₀ L₁
    have hnot_iso : ¬ RedIso (s3StdRep K) L₀ L₁ := by
      rintro ⟨f, g, hf_mem, hg_mem, hf_add, hf_smul, hf_equiv, _, hfg⟩
      -- Note L₁.mem v ↔ (stdLat2 D).mem v
      have hL1_std : ∀ v, L₁.mem v ↔ (stdLat2 D).mem v := by
        intro v
        rw [hL₁_mem]
        constructor
        · intro hr i
          match i with
          | ⟨0, _⟩ => exact hr.2 ⟨0, by decide⟩
          | ⟨1, _⟩ => exact hr.2 ⟨1, by decide⟩
        · intro hs
          refine ⟨k2ToRefl3_in_V v, fun j => ?_⟩
          rcases hs ⟨0, by decide⟩ with ⟨a, ha⟩
          rcases hs ⟨1, by decide⟩ with ⟨b, hb⟩
          match j with
          | ⟨0, _⟩ => exact ⟨a, ha⟩
          | ⟨1, _⟩ => exact ⟨b, hb⟩
          | ⟨2, _⟩ =>
            refine ⟨-(a + b), ?_⟩
            change -(v ⟨0, by decide⟩ + v ⟨1, by decide⟩) = D.emb (-(a + b))
            rw [ha, hb, emb_neg, D.emb_add]
      have hsc_L1_std : ∀ v, scaleLattice 1 L₁ v ↔ scaleLattice 1 (stdLat2 D) v := by
        intro v
        exact hL1_std (vSmul ((D.emb D.pi) ^ (-1 : Int)) v)
      -- f maps π L₀ into π L₁
      have hf_pi : ∀ v, scaleLattice 1 L₀ v → scaleLattice 1 L₁ (f v) := by
        intro v hv
        let w' := vSmul ((D.emb D.pi) ^ (-1 : Int)) v
        have hw' : L₀.mem w' := hv
        have hv_eq : v = vSmul (D.emb D.pi) w' := by
          simp only [w', vSmul_smul, pi_mul_pi_zpow_neg1, vSmul_one]
        have hsm := hf_smul D.pi w' hw'
        rw [← hv_eq] at hsm
        have hpi_fw : scaleLattice 1 L₁ (vSmul (D.emb D.pi) (f w')) := by
          change L₁.mem (vSmul ((D.emb D.pi) ^ (-1 : Int)) (vSmul (D.emb D.pi) (f w')))
          rw [vSmul_smul, pi_zpow_neg1_mul_pi, vSmul_one]
          exact hf_mem w' hw'
        have hsum := scaleLattice_add_mem L₁ 1 hsm hpi_fw
        rw [vAdd_neg_add_cancel] at hsum
        exact hsum
      -- O-basis {e₁, w_sgn} of L₀: e₁ = (2/3, -1/3), w_sgn = (1, -1)
      have h3_ne : (D.emb (3 : O) : K) ≠ 0 := by
        rw [h3, D.emb_mul]
        exact mul_ne_zero D.pi_ne_zero (emb_ne_zero_of_red_ne_zero D hu)
      let inv3 : K := (D.emb (3 : O))⁻¹
      have h3_mul_inv3 : D.emb (3 : O) * inv3 = 1 := mul_inv_cancel₀ h3_ne
      let e₁ : Fin 2 → K := fun i => match i with
        | ⟨0, _⟩ => (1 + 1) * inv3
        | ⟨1, _⟩ => -inv3
      let w_sgn : Fin 2 → K := fun i => match i with
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => -1
      have he1_L0 : L₀.mem e₁ := by
        rw [hL₀_mem]
        refine ⟨k2ToRefl3_in_V e₁, fun i j => ?_⟩
        have hk2_2 : k2ToRefl3 e₁ ⟨2, by decide⟩ = -inv3 := by
          simp only [k2ToRefl3, e₁]
          rw [add_mul, one_mul, add_assoc, add_neg_cancel, add_zero]
        have hdiff1 : (1 + 1) * inv3 - (-inv3) = D.emb (1 : O) := by
          rw [D.emb_one, sub_neg_eq_add, add_mul, one_mul]
          calc inv3 + inv3 + inv3 = (1 + 1 + 1) * inv3 := by rw [add_mul, add_mul, one_mul]
            _ = D.emb (3 : O) * inv3 := by rw [h3_eq_sum]
            _ = 1 := h3_mul_inv3
        have hdiff2 : (-inv3) - (1 + 1) * inv3 = D.emb (-1 : O) := by
          rw [emb_neg, ← hdiff1, neg_sub]
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨0, by simp [D.emb_zero]⟩
        | ⟨1, _⟩, ⟨1, _⟩ => exact ⟨0, by simp [D.emb_zero]⟩
        | ⟨2, _⟩, ⟨2, _⟩ => exact ⟨0, by simp [D.emb_zero]⟩
        | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨1, hdiff1⟩
        | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨1, by rw [hk2_2]; exact hdiff1⟩
        | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨-1, hdiff2⟩
        | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨-1, by rw [hk2_2]; exact hdiff2⟩
        | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨0, by rw [hk2_2]; simp [k2ToRefl3, e₁, D.emb_zero]⟩
        | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨0, by rw [hk2_2]; simp [k2ToRefl3, e₁, D.emb_zero]⟩
      have hwsgn_L0 : L₀.mem w_sgn := by
        apply hL1_sub_L0
        rw [hL1_std]
        intro i
        match i with
        | ⟨0, _⟩ => exact ⟨1, D.emb_one.symm⟩
        | ⟨1, _⟩ => exact ⟨-1, by rw [emb_neg, D.emb_one]⟩
      -- Every v ∈ L₀ is an O-linear combination of e₁ and w_sgn
      have hL0_span : ∀ v, L₀.mem v → ∃ c₁ c₂ : O, v = vAdd (vSmul (D.emb c₁) e₁) (vSmul (D.emb c₂) w_sgn) := by
        intro v hv
        rw [hL₀_mem] at hv
        rcases hv.2 ⟨0, by decide⟩ ⟨1, by decide⟩ with ⟨a, ha⟩
        rcases hv.2 ⟨1, by decide⟩ ⟨2, by decide⟩ with ⟨b, hb⟩
        simp only [k2ToRefl3] at ha hb
        refine ⟨a + (b + b), -b, ?_⟩
        funext i
        let x := v ⟨0, by decide⟩
        let y := v ⟨1, by decide⟩
        have hxy : x - y = D.emb a := ha
        have hb' : x + y + y = D.emb b := by
          have h : y - -(x + y) = x + y + y := by
            rw [sub_neg_eq_add, add_comm y (x + y)]
          rw [← h]; exact hb
        have h3xy : D.emb (a + (b + b)) = D.emb (3 : O) * (x + y) := by
          rw [D.emb_add, D.emb_add, ← hxy, ← hb', h3_eq_sum]
          simp only [add_mul, one_mul, sub_eq_add_neg]
          have hstep1 : x + -y + (x + y + y) = x + x + y := by
            rw [← add_assoc (x + -y) (x + y) y, add_assoc x (-y) (x + y), add_comm x y,
              ← add_assoc (-y) y x, neg_add_cancel, zero_add]
          rw [← add_assoc (x + -y), hstep1]
          rw [add_assoc (x + x) y (x + y + y), add_comm y (x + y + y),
            ← add_assoc (x + x) (x + y + y) y]
          calc x + x + (x + y + y) + y
              = x + (x + x + y) + (y + y) := by simp only [add_assoc]
            _ = x + (x + (y + x)) + (y + y) := by rw [add_assoc x x y, add_comm x y]
            _ = (x + y) + (x + y) + (x + y) := by
                  simp only [add_assoc]
                  rw [add_left_comm x y (x + (y + y)), add_left_comm x y y]
        have hc1_inv3 : D.emb (a + (b + b)) * inv3 = x + y := by
          rw [h3xy, mul_comm (D.emb (3 : O)), mul_assoc, h3_mul_inv3, mul_one]
        match i with
        | ⟨0, _⟩ =>
          change x = D.emb (a + (b + b)) * ((1 + 1) * inv3) + D.emb (-b) * 1
          rw [← mul_assoc, mul_comm (D.emb (a + (b + b))), mul_assoc, hc1_inv3, emb_neg, mul_one,
            ← hb', add_mul, one_mul]
          rw [add_comm x y, ← add_assoc (y + x) y x,
            add_comm (y + x + y) x, add_assoc x (y + x + y) (-(y + x + y)), add_neg_cancel, add_zero]
        | ⟨1, _⟩ =>
          change y = D.emb (a + (b + b)) * (-inv3) + D.emb (-b) * (-1)
          rw [mul_neg, hc1_inv3, emb_neg, neg_mul_neg, mul_one, ← hb']
          rw [add_comm (-(x + y)) (x + y + y), add_assoc (x + y) y (-(x + y)),
            add_comm y (-(x + y)), ← add_assoc (x + y) (-(x + y)) y, add_neg_cancel, zero_add]
      -- Step 1: f w_sgn ∉ π L₁
      have hf_wsgn_npi : ¬ scaleLattice 1 L₁ (f w_sgn) := by
        intro hpi
        have hall_collin : ∀ v, L₁.mem v → ∃ c : O,
            scaleLattice 1 L₁ (vAdd v (vNeg (vSmul (D.emb c) (f e₁)))) := by
          intro v hv
          rcases hL0_span (g v) (hg_mem v hv) with ⟨c₁, c₂, hgv⟩
          refine ⟨c₁, ?_⟩
          have h1 : scaleLattice 1 L₁ (vAdd (f (g v)) (vNeg v)) := hfg v hv
          have h2 : scaleLattice 1 L₁ (vAdd (f (vAdd (vSmul (D.emb c₁) e₁) (vSmul (D.emb c₂) w_sgn)))
              (vNeg (vAdd (f (vSmul (D.emb c₁) e₁)) (f (vSmul (D.emb c₂) w_sgn))))) :=
            hf_add _ _ (L₀.smul_mem c₁ he1_L0) (L₀.smul_mem c₂ hwsgn_L0)
          rw [← hgv] at h2
          have h3' : scaleLattice 1 L₁ (vAdd (f (vSmul (D.emb c₁) e₁)) (vNeg (vSmul (D.emb c₁) (f e₁)))) :=
            hf_smul c₁ e₁ he1_L0
          have h4' : scaleLattice 1 L₁ (vAdd (f (vSmul (D.emb c₂) w_sgn)) (vNeg (vSmul (D.emb c₂) (f w_sgn)))) :=
            hf_smul c₂ w_sgn hwsgn_L0
          have h5' : scaleLattice 1 L₁ (vSmul (D.emb c₂) (f w_sgn)) :=
            scaleLattice_smul_mem L₁ 1 c₂ hpi
          have h6' : scaleLattice 1 L₁ (f (vSmul (D.emb c₂) w_sgn)) := by
            have := scaleLattice_add_mem L₁ 1 h4' h5'
            rw [vAdd_neg_add_cancel] at this; exact this
          have h7' : scaleLattice 1 L₁ (vAdd (f (g v)) (vNeg (vSmul (D.emb c₁) (f e₁)))) := by
            have ha := scaleLattice_add_mem L₁ 1 h2 (scaleLattice_add_mem L₁ 1 h3' h6')
            have heq : vAdd (vAdd (f (g v)) (vNeg (vAdd (f (vSmul (D.emb c₁) e₁)) (f (vSmul (D.emb c₂) w_sgn)))))
                (vAdd (vAdd (f (vSmul (D.emb c₁) e₁)) (vNeg (vSmul (D.emb c₁) (f e₁)))) (f (vSmul (D.emb c₂) w_sgn))) =
                vAdd (f (g v)) (vNeg (vSmul (D.emb c₁) (f e₁))) := by
              funext i
              simp only [vAdd, vNeg, neg_add]
              generalize f (g v) i = A
              generalize f (vSmul (D.emb c₁) e₁) i = B
              generalize f (vSmul (D.emb c₂) w_sgn) i = C
              generalize vSmul (D.emb c₁) (f e₁) i = E
              rw [add_assoc B (-E) C, add_comm (-E) C]
              calc A + (-B + -C) + (B + (C + -E))
                  = A + ((-B + -C) + (B + C)) + -E := by simp only [add_assoc]
                _ = A + 0 + -E := by
                    rw [add_comm (-B) (-C), add_assoc (-C) (-B) (B + C),
                      ← add_assoc (-B) B C, neg_add_cancel, zero_add, neg_add_cancel]
                _ = A + -E := by rw [add_zero]
            rw [heq] at ha; exact ha
          have h8' := scaleLattice_add_mem L₁ 1 (scaleLattice_neg_mem L₁ 1 h1) h7'
          have heq2 : vAdd (vNeg (vAdd (f (g v)) (vNeg v))) (vAdd (f (g v)) (vNeg (vSmul (D.emb c₁) (f e₁)))) =
              vAdd v (vNeg (vSmul (D.emb c₁) (f e₁))) := by
            funext i
            simp only [vAdd, vNeg, neg_add, neg_neg]
            rw [add_comm (-(f (g v) i)) (v i), add_assoc (v i) (-(f (g v) i)),
              ← add_assoc (-(f (g v) i)) (f (g v) i), neg_add_cancel, zero_add]
          rw [heq2] at h8'; exact h8'
        -- Apply to std basis vectors (1, 0) and (0, 1) in L₁
        let b₀ : Fin 2 → K := fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
        let b₁ : Fin 2 → K := fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
        have hb0_L1 : L₁.mem b₀ := by
          rw [hL1_std]; intro i; match i with | ⟨0, _⟩ => exact ⟨1, D.emb_one.symm⟩ | ⟨1, _⟩ => exact ⟨0, D.emb_zero.symm⟩
        have hb1_L1 : L₁.mem b₁ := by
          rw [hL1_std]; intro i; match i with | ⟨0, _⟩ => exact ⟨0, D.emb_zero.symm⟩ | ⟨1, _⟩ => exact ⟨1, D.emb_one.symm⟩
        rcases hall_collin b₀ hb0_L1 with ⟨c₀, hc₀⟩
        rcases hall_collin b₁ hb1_L1 with ⟨c₁, hc₁⟩
        have hfe1_std : (stdLat2 D).mem (f e₁) := (hL1_std _).1 (hf_mem e₁ he1_L0)
        rcases hfe1_std ⟨0, by decide⟩ with ⟨p, hp⟩
        rcases hfe1_std ⟨1, by decide⟩ with ⟨q, hq⟩
        rw [hsc_L1_std] at hc₀ hc₁
        have h0_eq : vAdd b₀ (vNeg (vSmul (D.emb c₀) (f e₁))) ⟨0, by decide⟩ = D.emb (1 - c₀ * p) ∧
            vAdd b₀ (vNeg (vSmul (D.emb c₀) (f e₁))) ⟨1, by decide⟩ = D.emb (0 - c₀ * q) := by
          constructor
          · simp only [vAdd, vNeg, vSmul, b₀, hp, emb_sub, D.emb_mul, D.emb_one]; rw [sub_eq_add_neg]
          · simp only [vAdd, vNeg, vSmul, b₀, hq, emb_sub, D.emb_mul, D.emb_zero]; rw [sub_eq_add_neg]
        have h1_eq : vAdd b₁ (vNeg (vSmul (D.emb c₁) (f e₁))) ⟨0, by decide⟩ = D.emb (0 - c₁ * p) ∧
            vAdd b₁ (vNeg (vSmul (D.emb c₁) (f e₁))) ⟨1, by decide⟩ = D.emb (1 - c₁ * q) := by
          constructor
          · simp only [vAdd, vNeg, vSmul, b₁, hp, emb_sub, D.emb_mul, D.emb_zero]; rw [sub_eq_add_neg]
          · simp only [vAdd, vNeg, vSmul, b₁, hq, emb_sub, D.emb_mul, D.emb_one]; rw [sub_eq_add_neg]
        have hr0 := (scaleLattice1_stdLat2_iff D _ _ _ h0_eq.1 h0_eq.2).1 hc₀
        have hr1 := (scaleLattice1_stdLat2_iff D _ _ _ h1_eq.1 h1_eq.2).1 hc₁
        have hr00 : D.red c₀ * D.red p = 1 := by
          have h := hr0.1; rw [red_sub, D.red_one, D.red_mul] at h; exact (sub_eq_zero.1 h).symm
        have hr01 : D.red c₀ * D.red q = 0 := by
          have h := hr0.2; rw [red_sub, D.red_zero, zero_sub, neg_eq_zero, D.red_mul] at h; exact h
        have hr11 : D.red c₁ * D.red q = 1 := by
          have h := hr1.2; rw [red_sub, D.red_one, D.red_mul] at h; exact (sub_eq_zero.1 h).symm
        have hcp0 : D.red c₀ ≠ 0 := fun h => by rw [h, zero_mul] at hr00; exact zero_ne_one hr00
        have hq0 : D.red q = 0 := by
          rcases mul_eq_zero.1 hr01 with h | h
          · exact False.elim (hcp0 h)
          · exact h
        rw [hq0, mul_zero] at hr11
        exact zero_ne_one hr11
      -- Step 2: τ₀₁ w_sgn + w_sgn ∈ π L₀ and τ₀₂ w_sgn + w_sgn ∈ π L₀
      have hsgn01 : scaleLattice 1 L₀ (vAdd ((s3StdRep K).act tau01 w_sgn) w_sgn) := by
        have h0 : vAdd ((s3StdRep K).act tau01 w_sgn) w_sgn = vZero := by
          have h01 := s3_act_tau01 w_sgn
          funext i
          match i with
          | ⟨0, _⟩ => simp only [vAdd, vZero, h01.1, w_sgn, neg_add_cancel]
          | ⟨1, _⟩ => simp only [vAdd, vZero, h01.2, w_sgn, add_neg_cancel]
        rw [h0]
        exact scaleLattice_zero_mem L₀ 1
      have hsgn02 : scaleLattice 1 L₀ (vAdd ((s3StdRep K).act tau02 w_sgn) w_sgn) := by
        change L₀.mem (vSmul ((D.emb D.pi) ^ (-1 : Int)) (vAdd ((s3StdRep K).act tau02 w_sgn) w_sgn))
        rw [hL₀_mem]
        refine ⟨k2ToRefl3_in_V _, fun i j => ?_⟩
        have h02 := s3_act_tau02 w_sgn
        have hv0 : vAdd ((s3StdRep K).act tau02 w_sgn) w_sgn ⟨0, by decide⟩ = 1 := by
          simp only [vAdd, h02.1, w_sgn, add_neg_cancel, neg_zero, zero_add]
        have hv1 : vAdd ((s3StdRep K).act tau02 w_sgn) w_sgn ⟨1, by decide⟩ = -(1 + 1) := by
          simp only [vAdd, h02.2, w_sgn, neg_add]
        have h3pi : (D.emb D.pi) ^ (-1 : Int) * (1 - -(1 + 1)) = D.emb u := by
          have h1 : (1 : K) - -(1 + 1) = D.emb (3 : O) := by
            rw [h3_eq_sum, sub_neg_eq_add, add_assoc]
          rw [h1, h3, D.emb_mul, ← mul_assoc, pi_zpow_neg1_mul_pi, one_mul]
        have h3pi_neg : (D.emb D.pi) ^ (-1 : Int) * (-(1 + 1) - 1) = D.emb (-u) := by
          have h1 : -(1 + 1 : K) - 1 = -(1 - -(1 + 1)) := by
            rw [sub_neg_eq_add, sub_eq_add_neg, neg_add, neg_add, neg_add, add_assoc]
          rw [h1, mul_neg, h3pi, emb_neg]
        have hk2_0 : k2ToRefl3 (vSmul ((D.emb D.pi) ^ (-1 : Int)) (vAdd ((s3StdRep K).act tau02 w_sgn) w_sgn))
            ⟨0, by decide⟩ = (D.emb D.pi) ^ (-1 : Int) * 1 := by
          simp only [k2ToRefl3, vSmul, hv0]
        have hk2_1 : k2ToRefl3 (vSmul ((D.emb D.pi) ^ (-1 : Int)) (vAdd ((s3StdRep K).act tau02 w_sgn) w_sgn))
            ⟨1, by decide⟩ = (D.emb D.pi) ^ (-1 : Int) * (-(1 + 1)) := by
          simp only [k2ToRefl3, vSmul, hv1]
        have hk2_2 : k2ToRefl3 (vSmul ((D.emb D.pi) ^ (-1 : Int)) (vAdd ((s3StdRep K).act tau02 w_sgn) w_sgn))
            ⟨2, by decide⟩ = (D.emb D.pi) ^ (-1 : Int) * 1 := by
          simp only [k2ToRefl3, vSmul, hv0, hv1]
          rw [← mul_add, ← mul_neg]
          congr 1
          rw [neg_add, neg_neg, add_comm (-1 : K), add_assoc, add_neg_cancel, add_zero]
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨0, by simp [D.emb_zero]⟩
        | ⟨1, _⟩, ⟨1, _⟩ => exact ⟨0, by simp [D.emb_zero]⟩
        | ⟨2, _⟩, ⟨2, _⟩ => exact ⟨0, by simp [D.emb_zero]⟩
        | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨0, by rw [hk2_0, hk2_2, sub_self, D.emb_zero]⟩
        | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨0, by rw [hk2_0, hk2_2, sub_self, D.emb_zero]⟩
        | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨u, by rw [hk2_0, hk2_1, ← mul_sub]; exact h3pi⟩
        | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨u, by rw [hk2_2, hk2_1, ← mul_sub]; exact h3pi⟩
        | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨-u, by rw [hk2_0, hk2_1, ← mul_sub]; exact h3pi_neg⟩
        | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨-u, by rw [hk2_2, hk2_1, ← mul_sub]; exact h3pi_neg⟩
      -- Step 3: Transport to z := f w_sgn ∈ L₁ \ π L₁
      let z : Fin 2 → K := f w_sgn
      have hz_sgn : ∀ σ : Perm 3,
          scaleLattice 1 L₀ (vAdd ((s3StdRep K).act σ w_sgn) w_sgn) →
          scaleLattice 1 L₁ (vAdd ((s3StdRep K).act σ z) z) := by
        intro σ hσ
        have h1 : scaleLattice 1 L₁ (f (vAdd ((s3StdRep K).act σ w_sgn) w_sgn)) := hf_pi _ hσ
        have h2 : scaleLattice 1 L₁ (vAdd (f (vAdd ((s3StdRep K).act σ w_sgn) w_sgn))
            (vNeg (vAdd (f ((s3StdRep K).act σ w_sgn)) z))) :=
          hf_add _ _ (hL₀_inv σ w_sgn hwsgn_L0) hwsgn_L0
        have h3' : scaleLattice 1 L₁ (vAdd (f ((s3StdRep K).act σ w_sgn)) (vNeg ((s3StdRep K).act σ z))) :=
          hf_equiv σ w_sgn hwsgn_L0
        have hcomb := scaleLattice_add_mem L₁ 1
          (scaleLattice_add_mem L₁ 1 (scaleLattice_neg_mem L₁ 1 h2) h1)
          (scaleLattice_neg_mem L₁ 1 h3')
        have heq : vAdd (vAdd (vNeg (vAdd (f (vAdd ((s3StdRep K).act σ w_sgn) w_sgn))
            (vNeg (vAdd (f ((s3StdRep K).act σ w_sgn)) z))))
            (f (vAdd ((s3StdRep K).act σ w_sgn) w_sgn)))
            (vNeg (vAdd (f ((s3StdRep K).act σ w_sgn)) (vNeg ((s3StdRep K).act σ z)))) =
            vAdd ((s3StdRep K).act σ z) z := by
          funext i
          simp only [vAdd, vNeg, neg_add, neg_neg]
          generalize f (vAdd ((s3StdRep K).act σ w_sgn) w_sgn) i = A
          generalize f ((s3StdRep K).act σ w_sgn) i = B
          generalize z i = C
          generalize (s3StdRep K).act σ z i = E
          calc -A + (B + C) + A + (-B + E)
              = (-A + A) + (B + C) + (-B + E) := by
                  rw [add_assoc (-A), add_comm (B + C) A, ← add_assoc (-A) A (B + C)]
            _ = (B + C) + (-B + E) := by rw [neg_add_cancel, zero_add]
            _ = (B + -B) + (C + E) := by
                  rw [add_assoc B C (-B + E), add_left_comm C (-B) E, ← add_assoc B (-B)]
            _ = E + C := by rw [add_neg_cancel, zero_add, add_comm]
        rw [heq] at hcomb
        exact hcomb
      have hz01 : scaleLattice 1 (stdLat2 D) (vAdd ((s3StdRep K).act tau01 z) z) :=
        (hsc_L1_std _).1 (hz_sgn tau01 hsgn01)
      have hz02 : scaleLattice 1 (stdLat2 D) (vAdd ((s3StdRep K).act tau02 z) z) :=
        (hsc_L1_std _).1 (hz_sgn tau02 hsgn02)
      -- Step 4: Write z = (emb a, emb b) and derive contradiction
      have hz_std : (stdLat2 D).mem z := (hL1_std z).1 (hf_mem w_sgn hwsgn_L0)
      rcases hz_std ⟨0, by decide⟩ with ⟨a, ha⟩
      rcases hz_std ⟨1, by decide⟩ with ⟨b, hb⟩
      have hab_nz : D.red a ≠ 0 ∨ D.red b ≠ 0 := by
        by_contra h
        push Not at h
        exact hf_wsgn_npi ((hsc_L1_std z).2 ((scaleLattice1_stdLat2_iff D a b z ha hb).2 h))
      have h01 := s3_act_tau01 z
      have hz01_0 : vAdd ((s3StdRep K).act tau01 z) z ⟨0, by decide⟩ = D.emb (b + a) := by
        simp only [vAdd, h01.1, ha, hb, D.emb_add]
      have hz01_1 : vAdd ((s3StdRep K).act tau01 z) z ⟨1, by decide⟩ = D.emb (a + b) := by
        simp only [vAdd, h01.2, ha, hb, D.emb_add]
      have hr01 := (scaleLattice1_stdLat2_iff D (b + a) (a + b) _ hz01_0 hz01_1).1 hz01
      have hba : D.red b = -D.red a := by
        have h := hr01.1; rw [D.red_add] at h; exact eq_neg_of_add_eq_zero_left h
      have h02 := s3_act_tau02 z
      have hz02_0 : vAdd ((s3StdRep K).act tau02 z) z ⟨0, by decide⟩ = D.emb (-b) := by
        simp only [vAdd, h02.1, ha, hb, emb_neg, neg_add]
        rw [add_comm (-D.emb a) (-D.emb b), add_assoc, neg_add_cancel, add_zero]
      have hz02_1 : vAdd ((s3StdRep K).act tau02 z) z ⟨1, by decide⟩ = D.emb (b + b) := by
        simp only [vAdd, h02.2, hb, D.emb_add]
      have hr02 := (scaleLattice1_stdLat2_iff D (-b) (b + b) _ hz02_0 hz02_1).1 hz02
      have hb0 : D.red b = 0 := by
        have h := hr02.1; rw [red_neg, neg_eq_zero] at h; exact h
      have ha0 : D.red a = 0 := by
        rw [hb0] at hba
        exact neg_eq_zero.1 hba.symm
      rcases hab_nz with h | h
      · exact h ha0
      · exact h hb0
    exact ⟨L₀, L₁, hL₀_inv, hL₁_inv, hL₀_not_hom_L₁, hribet_L0, hribet_L1, hnot_iso, hall⟩

end Part4

end OMA.P_mo_313096

theorem OMA.solution : type_of% @OMA.S_mo_313096.main :=
  ⟨fun _ _ _ _ _ _ _ _ D d ρ L₀ hinv hirr L hL =>
      OMA.P_mo_313096.part1_rigidity D d ρ L₀ hinv hirr L hL,
   fun _ _ _ _ _ _ _ _ D ρ =>
     ⟨OMA.P_mo_313096.part2A_correspondence D ρ,
      OMA.P_mo_313096.part2B_geodesic D ρ,
      OMA.P_mo_313096.part2C_trichotomy D ρ,
      OMA.P_mo_313096.part2D_ribet D ρ⟩,
   fun _ _ _ _ _ _ D n e hn hne =>
      OMA.P_mo_313096.part3_feit D n e hn hne,
   fun _ _ _ _ _ _ D =>
      OMA.P_mo_313096.part4_s3_benchmark D⟩
