import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1

namespace OMA.Erdos138GvN

open Finset

lemma ea {G : Type*} [AddGroup G] (a x : G) :
    Equiv.addRight a x = x + a := rfl

lemma eb {G : Type*} [AddGroup G] (a x : G) :
    Equiv.addLeft a x = a + x := rfl

lemma ec {F : Type*} [GroupWithZero F] (a : F) (ha : a ≠ 0) (x : F) :
    Equiv.mulLeft₀ a ha x = a * x := rfl

lemma ae {ι : Type*} [Fintype ι] (qc : 0 < (Fintype.card ι : ℝ)) {n : ℕ} (hn : Even n)
    (a : ι → ℝ) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i, a i) ^ n ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, a i ^ n := by
  simpa only [mul_sum] using Real.pow_arith_mean_le_arith_mean_pow_of_even univ _ a
    (fun _ _ => inv_nonneg.2 qc.le) (by simp [qc.ne']) hn

def pf {m : ℕ} (α : Type*) :
    (Fin (m + 1) → α) ≃ (Fin m → α) × α where
  toFun f := (fun i => f i.castSucc, f (Fin.last m))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv p := by
    rcases p with ⟨f, x⟩
    apply Prod.ext
    · ext i; simp
    · simp

lemma gs {P : ℕ} [NeZero P] {m : ℕ} (u : ZMod P → ℝ) :
    ∑ h' : Fin (m + 1) → ZMod P, ∑ x : ZMod P,
        ∏ ω' : Fin (m + 1) → Bool,
          u (x + ∑ i : Fin (m + 1), if ω' i then h' i else 0) =
      ∑ qd : ZMod P, ∑ x : ZMod P, ∑ h : Fin m → ZMod P,
        ∏ ω : Fin m → Bool,
          (u (x + ∑ i : Fin m, if ω i then h i else 0) *
            u ((x + ∑ i : Fin m, if ω i then h i else 0) + qd)) := by
  rw [Fintype.sum_equiv (pf (ZMod P)) _
      (fun p => ∑ x : ZMod P, ∏ ω' : Fin (m + 1) → Bool,
        u (x + ∑ i : Fin (m + 1), if ω' i then Fin.snoc p.1 p.2 i else 0)) (fun h' => by
    have hs : Fin.snoc (pf (ZMod P) h').1 (pf (ZMod P) h').2 = h' :=
      (pf (ZMod P)).left_inv h'
    simp_rw [hs])]
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun qd _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  refine sum_congr rfl fun h _ => ?_
  rw [Fintype.prod_equiv (pf Bool) _
      (fun p : (Fin m → Bool) × Bool => u (x + ∑ i : Fin (m + 1),
        if Fin.snoc (α := fun _ => Bool) p.1 p.2 i then
          Fin.snoc (α := fun _ => ZMod P) h qd i
        else 0)) (fun ω' =>
    congrArg (fun φ : Fin (m + 1) → Bool =>
      u (x + ∑ i : Fin (m + 1),
        if φ i then Fin.snoc (α := fun _ => ZMod P) h qd i else 0))
      ((pf Bool).left_inv ω').symm)]
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun ω _ => ?_
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fintype.prod_bool,
    if_true, Bool.false_eq_true, if_false, add_zero]
  rw [mul_comm, ← add_assoc]

theorem gg {P : ℕ} [NeZero P] [Fact P.Prime] :
    ∀ (n : ℕ) (u : ZMod P → ℝ)
      (g : Fin (n + 1) → ZMod P → ℝ), (∀ i z, |g i z| ≤ 1) →
      ∀ (c : Fin (n + 1) → ZMod P), (∀ i, c i ≠ 0) →
        |((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
            u y * ∏ i : Fin (n + 1), g i (y + c i * r)| ^ (2 ^ (n + 1)) ≤
          ((P : ℝ) ^ (n + 2))⁻¹ * ∑ x : ZMod P, ∑ h : Fin (n + 1) → ZMod P,
            ∏ ω : Fin (n + 1) → Bool,
              u (x + ∑ i : Fin (n + 1), if ω i then h i else 0)
  | 0, u, g, hg, c, hc => by
    have qf : 0 < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
    have qa : 0 ≤ (P : ℝ)⁻¹ := by positivity
    have qj : ∀ y : ZMod P,
        ∑ r : ZMod P, u y * ∏ i : Fin 1, g i (y + c i * r) = u y * ∑ z : ZMod P, g 0 z := by
      intro y
      simp_rw [Fin.prod_univ_one, ← mul_sum]
      congr 1
      exact Fintype.sum_equiv ((Equiv.mulLeft₀ (c 0) (hc 0)).trans (Equiv.addLeft y))
        (fun r => g 0 (y + c 0 * r)) (g 0) fun _ => rfl
    have hfact : ((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
          u y * ∏ i : Fin 1, g i (y + c i * r) =
        ((P : ℝ)⁻¹ * ∑ y : ZMod P, u y) * ((P : ℝ)⁻¹ * ∑ z : ZMod P, g 0 z) := by
      simp_rw [qj, ← sum_mul]
      ring
    have wa : |(P : ℝ)⁻¹ * ∑ z : ZMod P, g 0 z| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg qa]
      calc
        (P : ℝ)⁻¹ * |∑ z : ZMod P, g 0 z|
          ≤ (P : ℝ)⁻¹ * ∑ z : ZMod P, |g 0 z| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) qa
        _ ≤ (P : ℝ)⁻¹ * ∑ _z : ZMod P, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => hg 0 z)
              qa
        _ = (P : ℝ)⁻¹ * (P : ℝ) := by
            rw [sum_const, card_univ, ZMod.card P, nsmul_eq_mul, mul_one]
        _ = 1 := inv_mul_cancel₀ qf.ne'
    have hle : |((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
          u y * ∏ i : Fin 1, g i (y + c i * r)| ≤
        |(P : ℝ)⁻¹ * ∑ y : ZMod P, u y| := by
      rw [hfact, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) wa
    have hsq : |((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
          u y * ∏ i : Fin 1, g i (y + c i * r)| ^ (2 ^ 1) ≤
        ((P : ℝ)⁻¹ * ∑ y : ZMod P, u y) ^ 2 := by
      simpa only [pow_one, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    refine hsq.trans_eq ?_
    have hrhs : ∑ x : ZMod P, ∑ h : Fin 1 → ZMod P,
          ∏ ω : Fin 1 → Bool, u (x + ∑ i : Fin 1, if ω i then h i else 0) =
        ∑ x : ZMod P, ∑ y : ZMod P, u x * u y := by
      refine sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod P)) _
          (fun h0 => ∏ ω : Fin 1 → Bool, u (x + ∑ i : Fin 1, if ω i then h0 else 0)) (fun h => by
        simp only [Fin.sum_univ_one]; rfl)]
      refine Fintype.sum_equiv (Equiv.addLeft x) _ (fun y => u x * u y) fun h0 => ?_
      rw [Fintype.prod_equiv (Equiv.funUnique (Fin 1) Bool) _
          (fun b => u (x + ∑ _i : Fin 1, if b then h0 else 0)) (fun ω => by
        simp only [Fin.sum_univ_one]; rfl)]
      rw [eb]
      simp only [Fin.sum_univ_one, Fintype.prod_bool, if_true, Bool.false_eq_true, if_false,
        add_zero]
      rw [mul_comm]
    rw [hrhs, ← sum_mul_sum]
    ring
  | n + 1, u, g, hg, c, hc => by
    have qa : 0 ≤ (P : ℝ)⁻¹ := by positivity
    have qc : 0 < (Fintype.card (ZMod P) : ℝ) := by rw [ZMod.card]; exact_mod_cast NeZero.pos P
    let cL : ZMod P := c (Fin.last (n + 1))
    have hcL : cL ≠ 0 := hc (Fin.last (n + 1))
    let gL : ZMod P → ℝ := g (Fin.last (n + 1))
    let G (z r : ZMod P) : ℝ :=
      u (z - cL * r) * ∏ i : Fin (n + 1), g i.castSucc (z + (c i.castSucc - cL) * r)
    let A (z : ZMod P) : ℝ := (P : ℝ)⁻¹ * ∑ r : ZMod P, G z r
    let S : ℝ :=
      ((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
        u y * ∏ i : Fin (n + 2), g i (y + c i * r)
    have hre : ∀ r : ZMod P,
        ∑ y : ZMod P, u y * ∏ i : Fin (n + 2), g i (y + c i * r) =
          ∑ z : ZMod P, gL z * G z r := by
      intro r
      refine Fintype.sum_equiv (Equiv.addRight (cL * r)) _ _ fun y => ?_
      rw [ea, Fin.prod_univ_castSucc]
      have hsub : (y + cL * r) - cL * r = y := add_sub_cancel_right y (cL * r)
      have hprod : ∏ i : Fin (n + 1), g i.castSucc (y + c i.castSucc * r) =
          ∏ i : Fin (n + 1), g i.castSucc ((y + cL * r) + (c i.castSucc - cL) * r) := by
        refine prod_congr rfl fun i _ => ?_
        congr 1; ring
      have hlast : g (Fin.last (n + 1)) (y + c (Fin.last (n + 1)) * r) = gL (y + cL * r) := rfl
      dsimp only [G]
      rw [hsub, ← hprod, hlast]
      ring
    have qq : S = (P : ℝ)⁻¹ * ∑ z : ZMod P, gL z * A z := by
      dsimp only [S, A]
      rw [sum_comm]
      simp_rw [hre]
      rw [sum_comm]
      have qr : ∀ z : ZMod P, gL z * ((P : ℝ)⁻¹ * ∑ r : ZMod P, G z r) =
          (P : ℝ)⁻¹ * (gL z * ∑ r : ZMod P, G z r) := fun z => by ring
      simp_rw [qr, ← mul_sum, ← mul_assoc]
      congr 1
      ring
    have wb : |S| ≤ (P : ℝ)⁻¹ * ∑ z : ZMod P, |A z| := by
      rw [qq, abs_mul, abs_of_nonneg qa]
      refine mul_le_mul_of_nonneg_left ?_ qa
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hg (Fin.last (n + 1)) z)
    have havg : ((P : ℝ)⁻¹ * ∑ z : ZMod P, |A z|) ^ 2 ≤ (P : ℝ)⁻¹ * ∑ z : ZMod P, (A z) ^ 2 := by
      have h0 := ae qc even_two fun z => |A z|
      simpa only [ZMod.card P, sq_abs] using h0
    have qs : |S| ^ 2 ≤ (P : ℝ)⁻¹ * ∑ z : ZMod P, (A z) ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg S) wb 2).trans havg
    let ut (t y : ZMod P) : ℝ := u y * u (y + (-cL * t))
    let gt (t : ZMod P) (i : Fin (n + 1)) (w : ZMod P) : ℝ :=
      g i.castSucc w * g i.castSucc (w + (c i.castSucc - cL) * t)
    let Xt (t : ZMod P) : ℝ :=
      ((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
        ut t y * ∏ i : Fin (n + 1), gt t i (y + c i.castSucc * r)
    have wc : ∀ z : ZMod P,
        (A z) ^ 2 = ((P : ℝ) ^ 2)⁻¹ * ∑ r : ZMod P, ∑ t : ZMod P, G z r * G z (r + t) := by
      intro z
      dsimp only [A]
      rw [mul_pow, ← inv_pow]
      congr 1
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun r _ => ?_
      exact (Fintype.sum_equiv (Equiv.addLeft r)
        (fun t => G z r * G z (r + t)) (fun r' => G z r * G z r') fun _ => rfl).symm
    have qg : (P : ℝ)⁻¹ * ∑ z : ZMod P, (A z) ^ 2 = (P : ℝ)⁻¹ * ∑ t : ZMod P, Xt t := by
      congr 1
      have qr : ∑ z : ZMod P, (A z) ^ 2 =
          ((P : ℝ) ^ 2)⁻¹ * ∑ z : ZMod P, ∑ r : ZMod P, ∑ t : ZMod P, G z r * G z (r + t) := by
        simp only [wc]
        rw [← mul_sum]
      have hmid : ∀ t : ZMod P,
          ∑ z : ZMod P, ∑ r : ZMod P, G z r * G z (r + t) =
            ∑ y : ZMod P, ∑ r : ZMod P,
              ut t y * ∏ i : Fin (n + 1), gt t i (y + c i.castSucc * r) := by
        intro t
        rw [sum_comm]
        rw [sum_comm (f := fun y r => ut t y * ∏ i : Fin (n + 1), gt t i (y + c i.castSucc * r))]
        refine sum_congr rfl fun r _ => ?_
        refine (Fintype.sum_equiv (Equiv.addRight (cL * r))
          (fun y => ut t y * ∏ i : Fin (n + 1), gt t i (y + c i.castSucc * r))
          (fun z => G z r * G z (r + t)) fun y => ?_).symm
        rw [ea]
        dsimp only [G, ut, gt]
        rw [prod_mul_distrib]
        have hu1 : (y + cL * r) - cL * r = y := add_sub_cancel_right y (cL * r)
        have hu2 : (y + cL * r) - cL * (r + t) = y + (-cL * t) := by ring
        have hp1 : ∏ i : Fin (n + 1), g i.castSucc ((y + cL * r) + (c i.castSucc - cL) * r) =
            ∏ i : Fin (n + 1), g i.castSucc (y + c i.castSucc * r) := by
          refine prod_congr rfl fun i _ => ?_
          congr 1; ring
        have hp2 :
            ∏ i : Fin (n + 1), g i.castSucc ((y + cL * r) + (c i.castSucc - cL) * (r + t)) =
              ∏ i : Fin (n + 1),
                g i.castSucc ((y + c i.castSucc * r) + (c i.castSucc - cL) * t) := by
          refine prod_congr rfl fun i _ => ?_
          congr 1; ring
        rw [hu1, hu2, hp1, hp2]
        ring
      have hcomm :
          ∑ z : ZMod P, ∑ r : ZMod P, ∑ t : ZMod P, G z r * G z (r + t) =
            ∑ t : ZMod P, ∑ z : ZMod P, ∑ r : ZMod P, G z r * G z (r + t) := by
        simp_rw [sum_comm (s := univ) (f := fun r t => G _ r * G _ (r + t))]
        exact sum_comm
      rw [qr, hcomm]
      simp_rw [hmid]
      dsimp only [Xt]
      rw [mul_sum]
    have qs' : |S| ^ 2 ≤ (P : ℝ)⁻¹ * ∑ t : ZMod P, Xt t := qs.trans_eq qg
    have qk : |S| ^ 2 ≤ (P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t| := by
      refine qs'.trans (mul_le_mul_of_nonneg_left ?_ qa)
      exact sum_le_sum fun t _ => le_abs_self (Xt t)
    have qp : |S| ^ (2 ^ (n + 2)) ≤ ((P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t|) ^ (2 ^ (n + 1)) := by
      rw [pow_succ', pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg |S|) qk (2 ^ (n + 1))
    have qv :
        ((P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t|) ^ (2 ^ (n + 1)) ≤
          (P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t| ^ (2 ^ (n + 1)) := by
      have h0 := ae qc (Nat.even_pow.2 ⟨even_two, n.succ_ne_zero⟩) fun t => |Xt t|
      simpa only [ZMod.card P] using h0
    have hih :
        (P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t| ^ (2 ^ (n + 1)) ≤
          (P : ℝ)⁻¹ * ∑ t : ZMod P,
            ((P : ℝ) ^ (n + 2))⁻¹ * ∑ x : ZMod P, ∑ h : Fin (n + 1) → ZMod P,
              ∏ ω : Fin (n + 1) → Bool,
                ut t (x + ∑ i : Fin (n + 1), if ω i then h i else 0) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) qa
      have hgt : ∀ i z, |gt t i z| ≤ 1 := fun i z => by
        dsimp only [gt]
        rw [abs_mul]
        exact mul_le_one₀ (hg i.castSucc z) (abs_nonneg _) (hg i.castSucc _)
      have hc' : ∀ i : Fin (n + 1), c i.castSucc ≠ 0 := fun i => hc i.castSucc
      exact gg n (ut t) (gt t) hgt (fun i => c i.castSucc) hc'
    refine (qp.trans qv).trans (hih.trans_eq ?_)
    rw [← mul_sum, ← mul_assoc, show (P : ℝ)⁻¹ * ((P : ℝ) ^ (n + 2))⁻¹ =
        ((P : ℝ) ^ (n + 3))⁻¹ by rw [pow_succ, mul_inv]; ring]
    congr 1
    dsimp only [ut]
    rw [Fintype.sum_equiv (Equiv.mulLeft₀ (-cL) (neg_ne_zero.mpr hcL)) _
        (fun qd => ∑ x : ZMod P, ∑ h : Fin (n + 1) → ZMod P,
          ∏ ω : Fin (n + 1) → Bool,
            u (x + ∑ i : Fin (n + 1), if ω i then h i else 0) *
              u ((x + ∑ i : Fin (n + 1), if ω i then h i else 0) + qd))
        (fun _ => by simp only [ec])]
    rw [← gs u, sum_comm]

end OMA.Erdos138GvN


open Finset

def vh : Prop :=
  ∀ (s p : ℕ) [Fact p.Prime], 1 ≤ s →
    ∀ (c : Fin (s + 1) → ZMod p), Function.Injective c →
    ∀ (f : Fin (s + 1) → ZMod p → ℝ),
      (∀ i : Fin s, ∀ x : ZMod p, |f i.castSucc x| ≤ 1) →
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f i (x + c i * d)) ^ (2 ^ s) ≤
      (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ ω : Fin s → Bool,
            f (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0)

theorem gv : vh := by
  classical
  intro s p _ hs c hc f hf
  obtain ⟨n,rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  let last := Fin.last (n+1)
  let u := f last
  let g := fun (i : Fin (n+1)) => f i.castSucc
  let b := fun (i : Fin (n+1)) => c i.castSucc - c last
  have hb (i : Fin (n+1)) : b i ≠ 0 := by
    intro h
    exact Fin.castSucc_ne_last i (hc (sub_eq_zero.mp h))
  have h := OMA.Erdos138GvN.gg n u g hf b hb
  let T := ∑ x : ZMod p, ∑ d : ZMod p, ∏ j : Fin (n+1+1), f j (x + c j * d)
  let U := ∑ x : ZMod p, ∑ h : Fin (n+1) → ZMod p,
      ∏ ω : Fin (n+1) → Bool, u (x + ∑ i, if ω i then h i else 0)
  have wd : T = ∑ y : ZMod p, ∑ d : ZMod p, u y * ∏ i, g i (y + b i * d) := by
    dsimp only [T]
    rw [sum_comm, sum_comm (f := fun y d => u y * ∏ i, g i (y + b i * d))]
    refine sum_congr rfl fun d _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight (c last * d)) _ _ fun x => ?_
    rw [OMA.Erdos138GvN.ea, Fin.prod_univ_castSucc, mul_comm]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    dsimp only [g,b]
    congr 1
    ring
  rw [← wd] at h
  change |((p : ℝ)^2)⁻¹ * T|^(2^(n+1)) ≤ ((p : ℝ)^(n+2))⁻¹ * U at h
  change T^(2^(n+1)) ≤ (p : ℝ)^(2^(n+1+1) - (n+1) - 1) * U
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let e := 2^(n+1)
  have hpos : (0:ℝ) < (p:ℝ)^(2*e) := pow_pos hp _
  have hexp : n+2 ≤ 2*e := by
    have : n+1 < 2^(n+1) := Nat.lt_two_pow_self
    dsimp [e]
    omega
  have ql : (p : ℝ)^(2*e) = (p : ℝ)^(2*e-(n+2)) * (p : ℝ)^(n+2) := by
    rw [←pow_add, Nat.sub_add_cancel hexp]
  have hn : 2^(n+1+1) - (n+1) - 1 = 2*e-(n+2) := by
    change 2^(n+1+1) - (n+1) - 1 = 2*2^(n+1)-(n+2)
    rw [pow_succ (2:ℕ) (n+1)]
    omega
  have hnorm : |T|^e / (p:ℝ)^(2*e) ≤ U / (p:ℝ)^(n+2) := by
    simpa only [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (p:ℝ))),
      mul_pow, inv_pow, ← pow_mul, div_eq_inv_mul, e] using h
  calc
    T^e ≤ |T|^e := by simpa only [abs_pow] using (le_abs_self (T^e))
    _ ≤ (U / (p:ℝ)^(n+2)) * (p:ℝ)^(2*e) := (div_le_iff₀ hpos).mp hnorm
    _ = (p:ℝ)^(2^(n+1+1)-(n+1)-1) * U := by
      rw [hn, ql]
      field_simp

-- The telescoping AP count follows reduction #37840.
lemma ps : ∀ (k : ℕ) (u v : Fin k → ℝ),
    (∏ i : Fin k, u i) - (∏ i : Fin k, v i) =
    ∑ m : Fin k, ∏ i : Fin k,
      if i < m then v i else if i = m then u i - v i else u i := by
  intro k
  induction k with
  | zero => intro u v; simp
  | succ k ih =>
    intro u v
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have ql : (∏ i : Fin k, u i.castSucc) * u (Fin.last k) -
        (∏ i : Fin k, v i.castSucc) * v (Fin.last k) =
        ((∏ i : Fin k, u i.castSucc) - (∏ i : Fin k, v i.castSucc)) * u (Fin.last k) +
        (∏ i : Fin k, v i.castSucc) * (u (Fin.last k) - v (Fin.last k)) := by ring
    rw [ql, ih (fun i => u i.castSucc) (fun i => v i.castSucc), sum_mul]
    congr 1
    · apply sum_congr rfl
      intro m _
      rw [Fin.prod_univ_castSucc]
      have qm : ¬ (Fin.last k < m.castSucc) := not_lt.mpr (Fin.le_last _)
      have we : Fin.last k ≠ m.castSucc := (Fin.castSucc_lt_last m).ne'
      simp only [qm, we, ↓reduceIte]
      congr 1
      apply prod_congr rfl
      intro i _
      simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    · rw [Fin.prod_univ_castSucc]
      have qm : ¬ (Fin.last k < Fin.last k) := lt_irrefl _
      simp only [qm, ↓reduceIte]
      congr 1
      apply prod_congr rfl
      intro i _
      simp [Fin.castSucc_lt_last i]

lemma ap {k p : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (S : Finset (ZMod p))
    (qi : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ S) → d = 0) :
    (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k,
      (if x + (i.val : ZMod p) * d ∈ S then (1 : ℝ) else 0)) = (S.card : ℝ) := by
  classical
  have qj : ∀ x : ZMod p,
      (∑ d : ZMod p, ∏ i : Fin k, (if x + (i.val : ZMod p) * d ∈ S then (1 : ℝ) else 0)) =
      if x ∈ S then (1 : ℝ) else 0 := by
    intro x
    rw [sum_eq_single (0 : ZMod p)]
    · by_cases hx : x ∈ S
      · simp [hx]
      · simp only [mul_zero, add_zero, hx, ↓reduceIte]
        exact prod_eq_zero (mem_univ (⟨0, by omega⟩ : Fin k)) rfl
    · intro d _ hd0
      have hnot : ¬ ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ S := fun h => hd0 (qi x d h)
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact prod_eq_zero (mem_univ i) (if_neg hi)
    · intro h; exact (h (mem_univ 0)).elim
  simp_rw [qj]
  simp

lemma lu {k p : ℕ} [Fact p.Prime] (hk : 5 ≤ k) (hkp : k ≤ p)
    (hvn : vh) (S : Finset (ZMod p))
    (qi : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ S) → d = 0)
    (wf : (2 : ℝ) ≤ (p : ℝ) * ((S.card : ℝ) / (p : ℝ)) ^ (k - 1)) :
    let α : ℝ := (S.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
    (p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
      ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
        ∏ ω : Fin (k - 1) → Bool,
          f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) := by
  classical
  intro α f
  have qh : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) qh.le
  have hα1 : α ≤ 1 := by
    rw [div_le_one qh]
    have hc : S.card ≤ Fintype.card (ZMod p) := card_le_univ S
    rw [ZMod.card] at hc
    exact_mod_cast hc
  let wg : ZMod p → ℝ := fun x => if x ∈ S then 1 else 0
  let g : Fin k → Fin k → ZMod p → ℝ := fun m i y =>
    if i < m then α else if i = m then f y else wg y
  have wh : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, wg (x + (i.val : ZMod p) * d)) =
      (S.card : ℝ) := ap (by omega) S qi
  have wi : (∑ _x : ZMod p, ∑ _d : ZMod p, ∏ _i : Fin k, α) = (p : ℝ) ^ 2 * α ^ k := by
    simp [ZMod.card, sq, mul_assoc]
  have htele : (S.card : ℝ) - (p : ℝ) ^ 2 * α ^ k =
      ∑ m : Fin k, ∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d) := by
    rw [← wh, ← wi, ← sum_sub_distrib]
    simp_rw [← sum_sub_distrib, ps]
    trans ∑ x : ZMod p, ∑ m : Fin k, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)
    · apply sum_congr rfl; intro x _
      exact sum_comm
    · exact sum_comm
  have hcard_le : (S.card : ℝ) ≤ (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) := by
    have qq : (S.card : ℝ) = (p : ℝ) * α := by
      dsimp [α]; field_simp
    have hpow : α ^ k = α * α ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    rw [qq, hpow]
    have hmul := mul_le_mul_of_nonneg_left wf (mul_nonneg qh.le hα0)
    linarith
  have hdisc : (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) ≤
      ∑ m : Fin k, |∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| := by
    have h1 : (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) ≤ |(S.card : ℝ) - (p : ℝ) ^ 2 * α ^ k| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    exact h1.trans (htele ▸ abs_sum_le_sum_abs _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hex_m : ∃ m : Fin k, (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ)) ≤
      |∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| := by
    by_contra hno
    push Not at hno
    have hsum_lt : ∑ m : Fin k, |∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| <
        ∑ _m : Fin k, (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ)) := by
      apply sum_lt_sum_of_nonempty
      · exact ⟨⟨0, by omega⟩, mem_univ _⟩
      · intro m _; exact hno m
    have hrhs : (∑ _m : Fin k, (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) =
        (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) := by
      simp [Fintype.card_fin]
      field_simp
    linarith
  obtain ⟨m, hm⟩ := hex_m
  let s : ℕ := k - 1
  have hsk : s + 1 = k := by omega
  let e : Fin (s + 1) ≃ Fin k := finCongr hsk
  let σ : Fin (s + 1) ≃ Fin (s + 1) := Equiv.swap (e.symm m) (Fin.last s)
  let c' : Fin (s + 1) → ZMod p := fun i => ((e (σ i)).val : ZMod p)
  have hc'_inj : Function.Injective c' := by
    intro i j hij
    have hi : (e (σ i)).val < p := lt_of_lt_of_le (e (σ i)).isLt hkp
    have hj : (e (σ j)).val < p := lt_of_lt_of_le (e (σ j)).isLt hkp
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact σ.injective (e.injective (Fin.ext hval))
  let f' : Fin (s + 1) → ZMod p → ℝ := fun i y => g m (e (σ i)) y
  have hf'_bdd : ∀ i : Fin s, ∀ y : ZMod p, |f' i.castSucc y| ≤ 1 := by
    intro i y
    have hne : e (σ i.castSucc) ≠ m := by
      intro heq
      have h1 : σ i.castSucc = e.symm m := by rw [← heq, Equiv.symm_apply_apply]
      have h2 : i.castSucc = Fin.last s := by
        apply σ.injective
        rw [h1, Equiv.swap_apply_right]
      exact (Fin.castSucc_lt_last i).ne h2
    dsimp [f', g]
    by_cases hlt : e (σ i.castSucc) < m
    · rw [if_pos hlt, abs_of_nonneg hα0]; exact hα1
    · rw [if_neg hlt, if_neg hne]
      dsimp [wg]; split_ifs <;> norm_num
  have hf'_last : f' (Fin.last s) = f := by
    ext y
    have heq : e (σ (Fin.last s)) = m := by
      dsimp [σ]
      rw [Equiv.swap_apply_right, Equiv.apply_symm_apply]
    dsimp [f', g]
    rw [heq, if_neg (lt_irrefl _), if_pos rfl]
  have qg : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f' i (x + c' i * d)) =
      ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d) := by
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro d _
    exact Fintype.prod_equiv (σ.trans e) _ _ (fun _ => rfl)
  have qn := hvn s p (by omega) c' hc'_inj f' hf'_bdd
  rw [hf'_last, qg] at qn
  have heven : Even (2 ^ s) := by
    rw [show s = (s - 1) + 1 by omega, pow_succ']
    exact even_two_mul _
  have qw : 0 ≤ (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hα0 k)) (mul_nonneg (by norm_num) hk_pos.le)
  have qo : ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s) ≤
      (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ ω : Fin s → Bool,
            f (x + ∑ j : Fin s, if ω j then h j else 0) := by
    have h1 := pow_le_pow_left₀ qw hm (2 ^ s)
    rw [heven.pow_abs] at h1
    exact h1.trans qn
  have qt : (2 ^ (s + 1) - s - 1) + k = 2 * 2 ^ s := by
    have hle : s + 1 ≤ 2 ^ (s + 1) := by
      have := Nat.lt_two_pow_self (n := s + 1)
      omega
    have hpow2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ, mul_comm]
    omega
  have qx : ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s) =
      (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
        ((p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ s)) := by
    rw [mul_div_assoc, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, qt]
  rw [qx] at qo
  exact le_of_mul_le_mul_left qo (pow_pos qh _)


noncomputable def qb {p : ℕ} [NeZero p] (s : ℕ) (u : ZMod p → ℝ) :=
  ∑ x : ZMod p, ∑ h : Fin s → ZMod p, ∏ ω : Fin s → Bool,
    u (x + ∑ i, if ω i then h i else 0)

noncomputable def qe {p : ℕ} [NeZero p] : ℕ → (ZMod p → ℝ) → ℝ
  | 0, u => ∑ x, u x
  | n+1, u => ∑ t, qe n (fun x => u x * u (x+t))

lemma ci {p : ℕ} [NeZero p] (n : ℕ) (u : ZMod p → ℝ) :
    qb n u = qe n u := by
  induction n generalizing u with
  | zero => simp [qb, qe]
  | succ n ih =>
    calc
      qb (n+1) u = ∑ t, qb n (fun x => u x * u (x+t)) := by
        unfold qb
        rw [sum_comm]
        exact OMA.Erdos138GvN.gs u
      _ = _ := sum_congr rfl (fun t _ => ih _)

lemma en (p b : ℕ) (hp : 2 ≤ p) (hb : b < p)
    (hd : 2 ≤ ((b : ℝ) / p) ^ 4 * p) : 5 ≤ p := by
  by_contra! h
  interval_cases p <;> interval_cases b <;> norm_num at hd

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H1 := by
  classical
  intro p hp E hno α f hd
  have qy : E ≠ univ := by
    rintro rfl
    exact hno ⟨0, 1, one_ne_zero, by simp⟩
  have qc : E.card < p := by
    by_contra! he
    apply qy
    exact eq_of_subset_of_card_le (subset_univ E) (by simpa [ZMod.card] using he)
  have hkp := en p E.card (Fact.out : p.Prime).two_le qc hd
  have qi (a d : ZMod p) (h : ∀ i : Fin 5, a + (i.val : ZMod p) * d ∈ E) : d = 0 := by
    by_contra hn
    exact hno ⟨a, d, hn, fun i hi => h ⟨i, hi⟩⟩
  have hh := lu (k:=5) (by decide) hkp gv E qi
    (by simpa only [mul_comm] using hd)
  have bound : (p:ℝ)^5 * (α^5/10)^16 ≤ qb 4 f := by
    simpa only [qb, Nat.reduceSub, Nat.reducePow, Nat.cast_ofNat,
      show (2:ℝ)*5=10 by norm_num] using hh
  rw [ci] at bound
  refine bound.trans_eq ?_
  simp only [qe]
  repeat' apply sum_congr rfl <;> intro _ _
  simp only [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm]
