import OMAStatements.S_mo_127290
import Mathlib

-- Problem: mo-127290
-- Upstream: https://mathoverflow.net/questions/127290
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P127290
open OMA.S_mo_127290

theorem natSum_eq : ∀ (n : ℕ) (f : Fin n → ℕ), natSum n f = ∑ i : Fin n, f i := by
  intro n
  induction n with
  | zero => intro f; simp [natSum]
  | succ n ih => intro f; rw [Fin.sum_univ_castSucc, ← ih]; rfl

theorem intSum_eq : ∀ (n : ℕ) (f : Fin n → ℤ), intSum n f = ∑ i : Fin n, f i := by
  intro n
  induction n with
  | zero => intro f; simp [intSum]
  | succ n ih => intro f; rw [Fin.sum_univ_castSucc, ← ih]; rfl

theorem handshake {r δ : ℕ} (src dst : Fin δ → Fin r) :
    ∑ i, branchDeg src dst i = 2 * δ := by
  simp only [branchDeg, natSum_eq]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
  ring

theorem reach_nb {r δ : ℕ} {src dst : Fin δ → Fin r} {act : Fin δ → Bool} {u w : Fin r}
    (h : DualReach src dst act u w) : u ≠ w → ∃ v, v ≠ u ∧ DualAdj src dst act u v := by
  induction h with
  | refl u => intro h; exact absurd rfl h
  | @step u v w hadj hr ih =>
    intro huw
    by_cases hvu : v = u
    · subst hvu; exact ih huw
    · exact ⟨_, hvu, hadj⟩

theorem nb (C : StableNodalCurve) (p : Fin C.r) (hd1 : dualizingDeg C p = 1) :
    ∃ e : Fin C.δ, ∃ v, v ≠ p ∧ ((C.src e = p ∧ C.dst e = v) ∨ (C.src e = v ∧ C.dst e = p)) := by
  by_cases h : ∃ j, j ≠ p
  · obtain ⟨j, hj⟩ := h
    obtain ⟨v, hv, e, -, he⟩ := reach_nb (C.connected p j) (Ne.symm hj)
    exact ⟨e, v, hv, he⟩
  · exfalso
    have hall : ∀ j, j = p := fun j => Classical.byContradiction (fun hj => h ⟨j, hj⟩)
    have hs := handshake C.src C.dst
    rw [Finset.sum_eq_single p (fun j _ hj => absurd (hall j) hj) (by simp)] at hs
    unfold dualizingDeg at hd1
    rw [hs] at hd1
    push_cast at hd1
    omega

theorem vneg (C : StableNodalCurve) (active : Fin C.δ → Bool) (deg : Fin C.r → ℤ)
    (h : ∀ i, deg i < 0) : VanishesGlobally C active deg := by
  intro supp hs i
  exact hs.1 i (h i)

theorem vof (C : StableNodalCurve) (active : Fin C.δ → Bool) (deg : Fin C.r → ℤ) (p : Fin C.r)
    (hneg : ∀ i, i ≠ p → deg i < 0) (hp : deg p ≤ 0)
    (hnb : deg p = 0 → ∃ j, j ≠ p ∧ DualAdj C.src C.dst active p j) :
    VanishesGlobally C active deg := by
  intro supp hs i
  obtain ⟨h1, h2⟩ := hs
  have hoth : ∀ j, j ≠ p → supp j = false := fun j hj => h1 j (hneg j hj)
  by_cases hip : i = p
  · subst hip
    rcases lt_or_eq_of_le hp with h | h
    · exact h1 i h
    · obtain ⟨j, hj, hadj⟩ := hnb h
      exact h2 i j h hadj (hoth j hj)
  · exact hoth i hip

theorem part1 : Part1 := by
  intro C
  have hd : ∀ i, 1 ≤ dualizingDeg C i := fun i => by
    have := C.stable i; unfold dualizingDeg; omega
  have hsum : intSum C.r (dualizingDeg C) = 2 * arithGenus C - 2 := by
    have hs : ((∑ i, branchDeg C.src C.dst i : ℕ) : ℤ) = 2 * C.δ := by
      rw [handshake]; push_cast; ring
    rw [intSum_eq]; unfold dualizingDeg arithGenus; rw [natSum_eq]
    push_cast at hs ⊢
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hpa : 2 ≤ arithGenus C := by
    have h1 : ∑ i : Fin C.r, (1:ℤ) ≤ ∑ i, dualizingDeg C i := Finset.sum_le_sum (fun i _ => hd i)
    rw [← intSum_eq C.r (dualizingDeg C), hsum] at h1
    simp at h1
    have := C.hr
    omega
  have key2 : ∀ n : ℤ, 2 ≤ n → ∀ i, (1-n)*dualizingDeg C i ≤ -1 := fun n hn i => by
    nlinarith [hd i]
  have key3 : ∀ n : ℤ, 3 ≤ n → ∀ i, (1-n)*dualizingDeg C i ≤ -2 * dualizingDeg C i :=
    fun n hn i => by nlinarith [hd i]
  have d1 : ∀ n : ℤ, 3 ≤ n → ∀ i, (1-n)*dualizingDeg C i + 2 = 0 → dualizingDeg C i = 1 :=
    fun n hn i h => by nlinarith [hd i]
  refine ⟨⟨hpa, hsum⟩, fun n hn => vneg _ _ _ (fun i => by linarith [key2 n hn i]),
    fun n hn => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p q
    apply vof _ _ _ p
    · intro i hi; beta_reduce; rw [if_neg hi]; split_ifs <;> linarith [key3 n hn i, hd i]
    · beta_reduce; rw [if_pos rfl]; split_ifs <;> linarith [key3 n hn p, hd p]
    · intro h0
      beta_reduce at h0
      by_cases hpq : p = q
      · subst hpq
        rw [if_pos rfl] at h0
        obtain ⟨e, v, hv, he⟩ := nb C p (d1 n hn p (by linarith))
        exact ⟨v, hv, e, rfl, he⟩
      · rw [if_pos rfl, if_neg hpq] at h0; linarith [key3 n hn p, hd p]
  · intro p
    apply vof _ _ _ p
    · intro i hi; beta_reduce; rw [if_neg hi]; linarith [key3 n hn i, hd i]
    · beta_reduce; rw [if_pos rfl]; linarith [key3 n hn p, hd p]
    · intro h0; beta_reduce at h0; rw [if_pos rfl] at h0
      obtain ⟨e, v, hv, he⟩ := nb C p (d1 n hn p h0)
      exact ⟨v, hv, e, rfl, he⟩
  · intro p e; apply vneg; intro i; beta_reduce; split_ifs <;> linarith [key3 n hn i, hd i]
  · intro e1 e2 _; apply vneg; intro i; linarith [key3 n hn i, hd i]
  · intro e
    apply vof _ _ _ (C.src e)
    · intro i hi; beta_reduce; rw [if_neg hi]; split_ifs <;> linarith [key3 n hn i, hd i]
    · beta_reduce; rw [if_pos rfl]; split_ifs <;> linarith [key3 n hn (C.src e), hd (C.src e)]
    · intro h0; beta_reduce at h0; rw [if_pos rfl] at h0
      by_cases hsd : C.src e = C.dst e
      · rw [if_pos hsd] at h0
        obtain ⟨e', v, hv, he⟩ := nb C (C.src e) (d1 n hn _ (by linarith))
        refine ⟨v, hv, e', ?_, he⟩
        simp only [ne_eq, decide_eq_true_eq]
        rintro rfl
        rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hv (h2.symm.trans hsd.symm)
        · exact hv h1.symm
      · rw [if_neg hsd] at h0; linarith [key3 n hn (C.src e), hd (C.src e)]

def Xs : FPS := fun n => if n = 1 then 1 else 0

theorem loopX (b : FPS) (k m : ℕ) : fpsMul.loop Xs b k m = if m = 0 then 0 else b (k+1) := by
  induction m with
  | zero => simp [fpsMul.loop, Xs]
  | succ m ih =>
    rw [fpsMul.loop, ih]
    rcases m with _ | m
    · simp [Xs]
    · simp [Xs]

theorem mulX (u : FPS) (h0 : u 0 = 0) : fpsMul Xs (fun n => u (n+1)) = u := by
  funext n
  rcases n with _ | _ | k
  · simp [fpsMul, Xs, h0]
  · simp [fpsMul, Xs]
  · simp only [fpsMul]
    rw [loopX]; simp

theorem part2 : Part2 := by
  have sq : ∀ u : NormNodeAlg, InNodeMaxSq u ↔ (u.1 0 = 0 ∧ u.1 1 = 0 ∧ u.2 0 = 0 ∧ u.2 1 = 0) := by
    intro u; constructor
    · rintro ⟨a1, b1, a2, b2, ⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, ⟨h4, h4'⟩, rfl⟩
      simp [normAdd, normMul, fpsAdd, fpsMul, h1, h1', h2, h2', h3, h3', h4, h4']
    · rintro ⟨h10, h11, h20, h21⟩
      refine ⟨(Xs, Xs), (fun n => u.1 (n+1), fun n => u.2 (n+1)), (Xs, Xs),
        (fun _ => 0, fun _ => 0), ⟨by simp [Xs], by simp [Xs]⟩, ⟨h11, h21⟩,
        ⟨by simp [Xs], by simp [Xs]⟩, ⟨rfl, rfl⟩, ?_⟩
      have z : fpsMul Xs (fun _ => 0) = fun _ => 0 := mulX (fun _ => 0) rfl
      simp only [normAdd, normMul]
      rw [mulX u.1 h10, mulX u.2 h20, z]
      refine Prod.ext ?_ ?_ <;> funext n <;> simp [fpsAdd]
  refine ⟨?_, sq, ?_, ?_⟩
  · intro u; constructor
    · intro h
      have h1 : u.1 0 * 1 = u.2 0 * 0 := h ((fun _ => 1), (fun _ => 0))
      have h2 : u.1 0 * 0 = u.2 0 * 1 := h ((fun _ => 0), (fun _ => 1))
      constructor <;> linarith
    · rintro ⟨h1, h2⟩ v
      show u.1 0 * v.1 0 = u.2 0 * v.2 0
      rw [h1, h2]; ring
  · intro c1 c2
    exact ⟨((fun n => if n = 1 then c1 else 0), (fun n => if n = 1 then c2 else 0)),
      ⟨by simp, by simp⟩, by simp, by simp⟩
  · intro u hu
    rw [sq]; constructor
    · rintro ⟨a, b⟩; exact ⟨hu.1, a, hu.2, b⟩
    · rintro ⟨_, a, _, b⟩; exact ⟨a, b⟩

theorem hbt {f : ℚ → ℚ} {v : ℚ} (N D : ℚ → ℚ) (δ A B : ℚ) (hδ : 0 < δ) (hB : 0 < B)
    (h : ∀ u : ℚ, u ≠ 0 → -δ < u → u < δ →
      B ≤ |D u| ∧ |N u| ≤ A ∧ f u - v * u = u ^ 2 * N u / D u) :
    HasBranchTangent f v := by
  refine ⟨δ, (A/B)^2, hδ, sq_nonneg _, fun u hu h1 h2 => ?_⟩
  obtain ⟨hD, hN, he⟩ := h u hu h1 h2
  have hD0 : 0 < |D u| := lt_of_lt_of_le hB hD
  have hA : 0 ≤ A := le_trans (abs_nonneg _) hN
  have key : |f u - v*u| ≤ A / B * u^2 := by
    rw [he, abs_div, abs_mul, abs_of_nonneg (sq_nonneg u), div_le_iff₀ hD0]
    calc u^2 * |N u| ≤ u^2 * A := mul_le_mul_of_nonneg_left hN (sq_nonneg u)
      _ = A / B * u^2 * B := by field_simp
      _ ≤ A / B * u^2 * |D u| :=
        mul_le_mul_of_nonneg_left hD (mul_nonneg (div_nonneg hA hB.le) (sq_nonneg u))
  have := pow_le_pow_left₀ (abs_nonneg _) key 2
  rw [sq_abs] at this
  calc (f u - v*u)^2 ≤ (A/B*u^2)^2 := this
    _ = (A/B)^2 * u^4 := by ring

theorem sqsub (t : ℚ) (h1 : t ≠ 1) (h2 : t ≠ -1) : t^2 - 1 ≠ 0 := by
  intro h
  have : (t-1)*(t+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact h1 (by linarith)
  · exact h2 (by linarith)

theorem tgen (t : ℚ) (a0 : t ≠ 0) (a1 : t ≠ 1) (a2 : t ≠ -1) :
    ∃ v1 : ℚ, v1 ≠ 0 ∧ HasBranchTangent (fun u => phi3Smooth (t + u) 1 - phi3Smooth t 1) v1 := by
  have hA := sqsub t a1 a2
  have ha : 0 < |t^2-1| := abs_pos.mpr hA
  refine ⟨-2*(t^2+1)/(t^2-1)^2, div_ne_zero (ne_of_lt (by nlinarith [sq_nonneg t]))
    (pow_ne_zero 2 hA), ?_⟩
  apply hbt (fun u => 2*(t^3+3*t+(t^2+1)*u)) (fun u => ((t+u)^2-1)*(t^2-1)^2)
    (min 1 (|t^2-1|/(2*(2*|t|+1)))) (2*(|t|^3+3*|t|+t^2+1)) (|t^2-1|/2*|t^2-1|^2)
    (lt_min one_pos (by positivity)) (by positivity)
  intro u hu h1 h2
  have hu0 : |u| < min 1 (|t^2-1|/(2*(2*|t|+1))) := abs_lt.mpr ⟨h1, h2⟩
  have hu1 : |u| < 1 := lt_of_lt_of_le hu0 (min_le_left _ _)
  have hu2 : |u| < |t^2-1|/(2*(2*|t|+1)) := lt_of_lt_of_le hu0 (min_le_right _ _)
  have hpos : 0 < 2*(2*|t|+1) := by positivity
  rw [lt_div_iff₀ hpos] at hu2
  have hts := abs_le.mp (le_refl |t|)
  have hu' := abs_lt.mp hu1
  have hv1 : |2*t+u| ≤ 2*|t|+1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hw : |2*t*u+u^2| ≤ |u| * (2*|t|+1) := by
    rw [show 2*t*u+u^2 = u*(2*t+u) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left hv1 (abs_nonneg u)
  have hD1 : |t^2-1|/2 ≤ |(t+u)^2-1| := by
    have := abs_sub_abs_le_abs_sub (t^2-1) ((t+u)^2-1)
    rw [show (t^2-1) - ((t+u)^2-1) = -(2*t*u+u^2) by ring, abs_neg] at this
    nlinarith
  have hD1pos : 0 < |(t+u)^2-1| := by linarith
  have hD1ne : (t+u)^2 - 1 ≠ 0 := abs_pos.mp hD1pos
  refine ⟨?_, ?_, ?_⟩
  · beta_reduce
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right hD1 (by positivity)
  · beta_reduce
    have ht3 := abs_le.mp (le_of_eq (abs_pow t 3))
    have q1 : (t^2+1)*u ≤ t^2+1 := by nlinarith [sq_nonneg t]
    have q2 : -(t^2+1) ≤ (t^2+1)*u := by nlinarith [sq_nonneg t]
    rw [abs_le]; constructor <;> linarith
  · show 2*(t+u)/((t+u)^2-1) - 2*t/(t^2-1) - (-2*(t^2+1)/(t^2-1)^2)*u
      = u^2*(2*(t^3+3*t+(t^2+1)*u))/(((t+u)^2-1)*(t^2-1)^2)
    field_simp
    ring

theorem n7a : HasBranchTangent (fun u => phi3Smooth u 1) (-2) := by
  apply hbt (fun u => 2*u) (fun u => u^2-1) (1/2) 1 (3/4) (by norm_num) (by norm_num)
  intro u hu h1 h2
  have hD : u^2 - 1 < 0 := by nlinarith
  have hD' := hD.ne
  refine ⟨?_, ?_, ?_⟩
  · beta_reduce; rw [abs_of_neg hD]; nlinarith
  · beta_reduce; rw [abs_le]; constructor <;> linarith
  · show 2*u/(u^2-1) - (-2)*u = u^2*(2*u)/(u^2-1)
    field_simp; ring

theorem n7b : HasBranchTangent (fun u => phi3Smooth u 4) 1 := by
  apply hbt (fun u => 3*u-u^3) (fun u => (u^2-1)^2) (1/2) 3 (1/2) (by norm_num) (by norm_num)
  intro u hu h1 h2
  have hD : u^2 - 1 < 0 := by nlinarith
  have hD' := hD.ne
  have hu3 : |u^3| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hu3' := abs_le.mp hu3
  refine ⟨?_, ?_, ?_⟩
  · beta_reduce; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  · beta_reduce; rw [abs_le]; constructor <;> linarith
  · show u*(u^2+1)/(u^2-1)^2 - 1*u = u^2*(3*u-u^3)/(u^2-1)^2
    field_simp; ring

theorem n7c : HasBranchTangent (fun u => phi3Smooth (1 / u) 1) 2 := by
  apply hbt (fun u => 2*u) (fun u => 1-u^2) (1/2) 1 (3/4) (by norm_num) (by norm_num)
  intro u hu h1 h2
  have hD : 0 < 1 - u^2 := by nlinarith
  have hD' := hD.ne'
  refine ⟨?_, ?_, ?_⟩
  · beta_reduce; rw [abs_of_pos hD]; nlinarith
  · beta_reduce; rw [abs_le]; constructor <;> linarith
  · show 2*(1/u)/((1/u)^2-1) - 2*u = u^2*(2*u)/(1-u^2)
    rw [show (1/u)^2 - 1 = (1-u^2)/u^2 by field_simp]
    field_simp; ring

theorem n7d : HasBranchTangent (fun u => phi3Smooth (1 / u) 4) 1 := by
  apply hbt (fun u => 3*u-u^3) (fun u => (1-u^2)^2) (1/2) 3 (1/2) (by norm_num) (by norm_num)
  intro u hu h1 h2
  have hD : 0 < 1 - u^2 := by nlinarith
  have hD' := hD.ne'
  have hu3 : |u^3| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hu3' := abs_le.mp hu3
  refine ⟨?_, ?_, ?_⟩
  · beta_reduce; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  · beta_reduce; rw [abs_le]; constructor <;> linarith
  · show (1/u)*((1/u)^2+1)/((1/u)^2-1)^2 - 1*u = u^2*(3*u-u^3)/(1-u^2)^2
    rw [show (1/u)^2 - 1 = (1-u^2)/u^2 by field_simp]
    field_simp; ring

theorem n8a : HasBranchTangent (fun u => phi3Smooth (1 + u) 2 / phi3Smooth (1 + u) 3) 1 := by
  apply hbt (fun _ => -1) (fun u => 2*(1+u)) (1/2) 1 1 (by norm_num) (by norm_num)
  intro u hu h1 h2
  have hT : (1+u)^2 - 1 = u*(2+u) := by ring
  have hT' : u*(2+u) ≠ 0 := mul_ne_zero hu (by linarith)
  have h3 : (1+u) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · beta_reduce; rw [abs_of_pos (by linarith)]; linarith
  · norm_num
  · show (4*(1+u)^2/((1+u)^2-1)^2)/(8*(1+u)^3/((1+u)^2-1)^3) - 1*u = u^2*(-1)/(2*(1+u))
    rw [hT]
    field_simp; ring

theorem n8b : HasBranchTangent (fun u => phi3Smooth (1 + u) 4 / phi3Smooth (1 + u) 3) (1/2) := by
  apply hbt (fun u => u^2-2) (fun u => 8*(1+u)^2) (1/2) 2 2 (by norm_num) (by norm_num)
  intro u hu h1 h2
  have hT : (1+u)^2 - 1 = u*(2+u) := by ring
  have hT' : u*(2+u) ≠ 0 := mul_ne_zero hu (by linarith)
  have h3 : (1+u) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · beta_reduce; rw [abs_of_nonneg (by positivity)]; nlinarith
  · beta_reduce; rw [abs_le]; constructor <;> nlinarith
  · show ((1+u)*((1+u)^2+1)/((1+u)^2-1)^2)/(8*(1+u)^3/((1+u)^2-1)^3) - 1/2*u
      = u^2*(u^2-2)/(8*(1+u)^2)
    rw [hT]
    field_simp; ring

theorem n8c : HasBranchTangent (fun u => phi3Smooth (-1 + u) 2 / phi3Smooth (-1 + u) 3) 1 := by
  apply hbt (fun _ => -1) (fun u => 2*(-1+u)) (1/2) 1 1 (by norm_num) (by norm_num)
  intro u hu h1 h2
  have hT : (-1+u)^2 - 1 = u*(u-2) := by ring
  have hT' : u*(u-2) ≠ 0 := mul_ne_zero hu (by linarith)
  have h3 : (-1+u) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · beta_reduce; rw [abs_of_neg (by linarith)]; linarith
  · norm_num
  · show (4*(-1+u)^2/((-1+u)^2-1)^2)/(8*(-1+u)^3/((-1+u)^2-1)^3) - 1*u = u^2*(-1)/(2*(-1+u))
    rw [hT]
    field_simp; ring

theorem n8d : HasBranchTangent (fun u => phi3Smooth (-1 + u) 4 / phi3Smooth (-1 + u) 3) (-1/2) := by
  apply hbt (fun u => u^2-2) (fun u => 8*(-1+u)^2) (1/2) 2 2 (by norm_num) (by norm_num)
  intro u hu h1 h2
  have hT : (-1+u)^2 - 1 = u*(u-2) := by ring
  have hT' : u*(u-2) ≠ 0 := mul_ne_zero hu (by linarith)
  have h3 : (-1+u) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · beta_reduce; rw [abs_of_nonneg (by positivity)]; nlinarith
  · beta_reduce; rw [abs_le]; constructor <;> nlinarith
  · show ((-1+u)*((-1+u)^2+1)/((-1+u)^2-1)^2)/(8*(-1+u)^3/((-1+u)^2-1)^3) - (-1/2)*u
      = u^2*(u^2-2)/(8*(-1+u)^2)
    rw [hT]
    field_simp; ring

theorem p1 (t : ℚ) (h0 : t ≠ 0) (h1 : t ≠ 1) (h2 : t ≠ -1) :
    ProjEq (phi2Smooth t) (phi2Smooth (-1 / t)) := by
  have hA := sqsub t h1 h2
  have hB : (-1/t)^2 - 1 = -(t^2-1)/t^2 := by field_simp; ring
  refine ⟨1, one_ne_zero, fun i => ?_⟩
  match i with
  | ⟨0, _⟩ => show (1:ℚ) = 1 * 1; norm_num
  | ⟨1, _⟩ =>
    show 2*t/(t^2-1) = 1 * (2*(-1/t)/((-1/t)^2-1))
    rw [hB, one_mul]; field_simp
  | ⟨2, _⟩ =>
    show 4*t^2/(t^2-1)^2 = 1 * (4*(-1/t)^2/((-1/t)^2-1)^2)
    rw [hB, one_mul]; field_simp

theorem p3 (t1 t2 : ℚ) (a0 : t1 ≠ 0) (a1 : t1 ≠ 1) (a2 : t1 ≠ -1) (b0 : t2 ≠ 0) (b1 : t2 ≠ 1)
    (b2 : t2 ≠ -1) (h : ProjEq (phi3Smooth t1) (phi3Smooth t2)) : t1 = t2 := by
  obtain ⟨c, hc, h⟩ := h
  have h0 : (1:ℚ) = c * 1 := h 0
  have hc1 : c = 1 := by linarith
  subst hc1
  have hA1 := sqsub t1 a1 a2
  have hA2 := sqsub t2 b1 b2
  have e1 : 2*t1/(t1^2-1) = 1 * (2*t2/(t2^2-1)) := h 1
  have e4 : t1*(t1^2+1)/(t1^2-1)^2 = 1 * (t2*(t2^2+1)/(t2^2-1)^2) := h 4
  rw [one_mul, div_eq_div_iff hA1 hA2] at e1
  rw [one_mul, div_eq_div_iff (pow_ne_zero 2 hA1) (pow_ne_zero 2 hA2)] at e4
  have e5 : (t2*(t1^2+1) - t1*(t2^2+1)) * (t2*(t1^2-1)^2) = 0 := by
    linear_combination t1 * e4 - (t1^2+1)*(t2*(t1^2-1)+t1*(t2^2-1))/2 * e1
  rcases mul_eq_zero.mp e5 with h5 | h5
  · linear_combination (-1/2) * h5 - (1/4) * e1
  · exfalso
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact b0 h6
    · exact hA1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h6)

theorem part3 : Part3 := by
  refine ⟨p1, ⟨2, -1/2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, p1 2 (by norm_num) (by norm_num) (by norm_num)⟩, p3, ?_, ?_,
    fun t a0 a1 a2 => tgen t a0 a1 a2,
    ⟨-2, 1, 2, 1, n7a, n7b, n7c, n7d, by norm_num⟩,
    ⟨1, 1/2, 1, -1/2, n8a, n8b, n8c, n8d, by norm_num⟩⟩
  · intro t a0 a1 a2
    constructor
    · rintro ⟨c, hc, h⟩
      have h1 : 2*t/(t^2-1) = c*0 := h 1
      rw [mul_zero, div_eq_zero_iff] at h1
      rcases h1 with h | h
      · exact a0 (by linarith)
      · exact sqsub t a1 a2 h
    · rintro ⟨c, hc, h⟩
      have h0 : (1:ℚ) = c*0 := h 0
      simp at h0
  · rintro ⟨c, hc, h⟩
    have h0 : (1:ℚ) = c*0 := h 0
    simp at h0

end OMA.P127290

theorem OMA.solution : type_of% @OMA.S_mo_127290.main :=
  ⟨OMA.P127290.part1, OMA.P127290.part2, OMA.P127290.part3⟩
