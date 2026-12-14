import OMAStatements.S_mo_212566
import Mathlib

/-!
# A quotient of `c₀` without the approximation property

We prove `OMA.S_mo_212566.main`. Index by finite binary words and split them into finite blocks: each
word of length less than two forms its own block; for longer words, the key records the length, the last
two bits, and the bits before those last two at the positions congruent to `r(w)` modulo 8. For each
block `B` and each sign pattern `ε : B → {±1}` reserve one coordinate of `c₀`; this gives vectors `e_w`
and functionals `f_w` with `f_w (e_v) = [w = v]`. Put `z_u = f_{u0} - f_{u1} + Σ_{a,b} f_{uab}`,
`M = ⋂ ker z_u` and `X = c₀ ⧸ M`. In `X`, `x_u = (e_{u0} - e_{u1}) / 2 = (Σ_{a,b} e_{uab}) / 4`.

The trace `β_n(T) = 2^{-n} Σ_{|u| = n} z_u (T x_u)` equals `1` for the identity and tends to `0` for
every finite-rank `T`. Let `K` be the union of `{0, x_[]}` and the scaled finite sets `s_n F_n`, which
tend uniformly to zero; `K` is compact. Random-sign averaging over groups of words in distinct blocks
bounds `|β_n(S) - β_{n+1}(S)|` by `10√2 · s_n · sup_{y ∈ K} ‖S y‖`. Bounding `β_0` and summing the
differences gives `|β_N(S)| ≤ CConst · sup_{y ∈ K} ‖S y‖`. Applied to `S = I - T`, this rules out a
uniform error below `1 / (2 · CConst)` on `K` for every finite-rank `T`.
The construction is inspired by Enflo's trace method and by Szankowski's construction of subspaces
without the approximation property.
-/

namespace MO212566

open scoped ZeroAtInfty

/-! ### 0. Finite sign-average and block Cauchy–Schwarz -/

/-- Sign function `Bool → ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Bit sign `(-1)^b`: `false ↦ 1`, `true ↦ -1`. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

lemma sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

lemma sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

lemma abs_sign (b : Bool) : |sign b| = 1 := by
  cases b <;> norm_num [sign]

lemma bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> norm_num [bitSign]

lemma abs_bitSign (b : Bool) : |bitSign b| = 1 := by
  cases b <;> norm_num [bitSign]

lemma sum_sign_mul_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∑ η : ι → Bool, sign (η i) * sign (η j)) =
      if i = j then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  by_cases h : i = j
  · subst h
    simp [sign_mul_self]
  · rw [if_neg h]
    let flip : (ι → Bool) → (ι → Bool) := fun η => Function.update η i (!η i)
    have hinv : Function.Involutive flip := fun η => by
      ext k
      by_cases hk : k = i
      · subst hk; simp [flip]
      · simp [flip, hk]
    let p : Equiv.Perm (ι → Bool) := hinv.toPerm flip
    have hsum :
        (∑ η : ι → Bool, sign (η i) * sign (η j)) =
          ∑ η : ι → Bool, sign (p η i) * sign (p η j) :=
      (Equiv.sum_comp p (fun η : ι → Bool => sign (η i) * sign (η j))).symm
    have hneg :
        (∑ η : ι → Bool, sign (p η i) * sign (p η j)) =
          -(∑ η : ι → Bool, sign (η i) * sign (η j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun η _ => ?_
      have hi : p η i = !η i := by simp [p, Function.Involutive.toPerm, flip]
      have hj : p η j = η j := by
        simp [p, Function.Involutive.toPerm, flip, Ne.symm h]
      rw [hi, hj, sign_not, neg_mul]
    linarith

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ i : ι, a i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i : ι, ∑ j : ι, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      (∑ i : ι, ∑ j : ι, (a i - a j) ^ 2) =
        2 * ((Fintype.card ι : ℝ) * (∑ i : ι, (a i) ^ 2) - (∑ i : ι, a i) ^ 2) := by
    have h1 : ∀ i : ι, (∑ j : ι, (a i - a j) ^ 2) =
        (Fintype.card ι : ℝ) * (a i) ^ 2 - (2 * ∑ j : ι, a j) * a i + ∑ j : ι, (a j) ^ 2 := by
      intro i
      have hterm : ∀ j : ι, (a i - a j) ^ 2 = (a i) ^ 2 - (2 * a i) * a j + (a j) ^ 2 := by
        intro j; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  linarith

theorem sign_average_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ι → V) (φ : ι → (V →L[ℝ] ℝ)) (T : V →L[ℝ] V) :
    ((Fintype.card (ι → Bool) : ℝ)⁻¹) *
      (∑ η : ι → Bool, (∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j))) =
      ∑ i : ι, φ i (T (v i)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hexp : ∀ η : ι → Bool,
      (∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j)) =
        ∑ i : ι, ∑ j : ι, (sign (η i) * sign (η j)) * φ i (T (v j)) := by
    intro η
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ i : ι,
      (∑ η : ι → Bool, ∑ j : ι, (sign (η i) * sign (η j)) * φ i (T (v j))) =
        (Fintype.card (ι → Bool) : ℝ) * φ i (T (v i)) := by
    intro i
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_sign_mul_sign]
    simp
  simp_rw [hinner, ← Finset.mul_sum]
  rw [inv_mul_cancel_left₀ (ne_of_gt hcard_pos)]

theorem abs_sum_le_of_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ι → V) (φ : ι → (V →L[ℝ] ℝ)) (T : V →L[ℝ] V)
    {A B : ℝ} (hA : 0 ≤ A)
    (hφ : ∀ η : ι → Bool, ‖∑ i : ι, sign (η i) • φ i‖ ≤ A)
    (hTv : ∀ η : ι → Bool, ‖T (∑ j : ι, sign (η j) • v j)‖ ≤ B) :
    |∑ i : ι, φ i (T (v i))| ≤ A * B := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [← sign_average_eq v φ T, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
  have hsum_le :
      |∑ η : ι → Bool, (∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j))| ≤
        (Fintype.card (ι → Bool) : ℝ) * (A * B) := by
    calc
      |∑ η : ι → Bool, (∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j))|
          ≤ ∑ η : ι → Bool, |(∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _η : ι → Bool, (A * B) := by
        refine Finset.sum_le_sum fun η _ => ?_
        have h1 : |(∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j))| ≤
            ‖∑ i : ι, sign (η i) • φ i‖ * ‖T (∑ j : ι, sign (η j) • v j)‖ := by
          simpa [Real.norm_eq_abs] using
            ContinuousLinearMap.le_opNorm (∑ i : ι, sign (η i) • φ i)
              (T (∑ j : ι, sign (η j) • v j))
        exact h1.trans (mul_le_mul (hφ η) (hTv η) (norm_nonneg _) hA)
      _ = (Fintype.card (ι → Bool) : ℝ) * (A * B) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (Fintype.card (ι → Bool) : ℝ)⁻¹ *
        |∑ η : ι → Bool, (∑ i : ι, sign (η i) • φ i) (T (∑ j : ι, sign (η j) • v j))|
        ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ * ((Fintype.card (ι → Bool) : ℝ) * (A * B)) :=
      mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
    _ = A * B := inv_mul_cancel_left₀ (ne_of_gt hcard_pos) _

noncomputable def blockF {B : Type*} [Fintype B] [DecidableEq B] (w : B) :
    ((B → Bool) → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ((Fintype.card (B → Bool) : ℝ)⁻¹) * ∑ ε : B → Bool, sign (ε w) * x ε
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : ∀ ε : B → Bool, sign (ε w) * (c * x ε) = c * (sign (ε w) * x ε) := by
          intro ε; ring
        simp_rw [h, ← Finset.mul_sum]
        ring }
    1
    (fun x => by
      have hcard_pos : (0 : ℝ) < (Fintype.card (B → Bool) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hcard_pos)]
      have hsum : |∑ ε : B → Bool, sign (ε w) * x ε| ≤ (Fintype.card (B → Bool) : ℝ) * ‖x‖ := by
        calc
          |∑ ε : B → Bool, sign (ε w) * x ε|
              ≤ ∑ ε : B → Bool, |sign (ε w) * x ε| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ε : B → Bool, ‖x‖ := by
            refine Finset.sum_le_sum fun ε _ => ?_
            rw [abs_mul, abs_sign, one_mul]
            exact norm_le_pi_norm x ε
          _ = (Fintype.card (B → Bool) : ℝ) * ‖x‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]
      calc
        (Fintype.card (B → Bool) : ℝ)⁻¹ * |∑ ε : B → Bool, sign (ε w) * x ε|
            ≤ (Fintype.card (B → Bool) : ℝ)⁻¹ * ((Fintype.card (B → Bool) : ℝ) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
        _ = ‖x‖ := inv_mul_cancel_left₀ (ne_of_gt hcard_pos) _)

theorem norm_signed_sum_blockF_le_sqrt
    {B : Type*} [Fintype B] [DecidableEq B] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → B) (hw : Function.Injective w) (η : ι → Bool) :
    ‖∑ k : ι, sign (η k) • blockF (w k)‖ ≤ Real.sqrt (Fintype.card ι) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (B → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  set g : (B → Bool) → ℝ := fun ε => ∑ k : ι, sign (η k) * sign (ε (w k))
  have heval : (∑ k : ι, sign (η k) • blockF (w k)) x =
      (Fintype.card (B → Bool) : ℝ)⁻¹ * ∑ ε : B → Bool, g ε * x ε := by
    rw [sum_apply]
    simp_rw [smul_apply, smul_eq_mul, blockF, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : ∀ k : ι,
        sign (η k) * ((Fintype.card (B → Bool) : ℝ)⁻¹ * ∑ ε : B → Bool, sign (ε (w k)) * x ε) =
          (Fintype.card (B → Bool) : ℝ)⁻¹ *
            ∑ ε : B → Bool, (sign (η k) * sign (ε (w k))) * x ε := by
      intro k
      rw [← mul_assoc, mul_comm (sign (η k)), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ε _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε _ => by
      simp [g, Finset.sum_mul]
  rw [Real.norm_eq_abs, heval, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
  have hsum_abs : |∑ ε : B → Bool, g ε * x ε| ≤ (∑ ε : B → Bool, |g ε|) * ‖x‖ := by
    calc
      |∑ ε : B → Bool, g ε * x ε|
          ≤ ∑ ε : B → Bool, |g ε * x ε| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ε : B → Bool, |g ε| * ‖x‖ := by
        refine Finset.sum_le_sum fun ε _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x ε) (abs_nonneg _)
      _ = (∑ ε : B → Bool, |g ε|) * ‖x‖ := by rw [← Finset.sum_mul]
  have hsq : (∑ ε : B → Bool, (g ε) ^ 2) = (Fintype.card ι : ℝ) * (Fintype.card (B → Bool) : ℝ) := by
    have hterm : ∀ ε : B → Bool,
        (g ε) ^ 2 = ∑ k : ι, ∑ l : ι,
          (sign (η k) * sign (η l)) * (sign (ε (w k)) * sign (ε (w l))) := by
      intro ε
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ k : ι,
        (∑ ε : B → Bool, ∑ l : ι,
          (sign (η k) * sign (η l)) * (sign (ε (w k)) * sign (ε (w l)))) =
          (Fintype.card (B → Bool) : ℝ) := by
      intro k
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_sign_mul_sign]
      have hsimp : ∀ l : ι,
          (sign (η k) * sign (η l)) *
            (if w k = w l then (Fintype.card (B → Bool) : ℝ) else 0) =
            if l = k then (Fintype.card (B → Bool) : ℝ) else 0 := by
        intro l
        by_cases hlk : l = k
        · subst hlk
          simp [sign_mul_self]
        · have hne : w k ≠ w l := fun heq => hlk (hw heq).symm
          simp [hlk, hne]
      simp_rw [hsimp]
      simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have havg_le : (Fintype.card (B → Bool) : ℝ)⁻¹ * (∑ ε : B → Bool, |g ε|) ≤
      Real.sqrt (Fintype.card ι) := by
    have hcs := sq_sum_le_card_mul_sum_sq (fun ε : B → Bool => |g ε|)
    simp_rw [sq_abs] at hcs
    rw [hsq] at hcs
    have hnonneg : 0 ≤ (Fintype.card (B → Bool) : ℝ)⁻¹ * (∑ ε : B → Bool, |g ε|) :=
      mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hsq_le : ((Fintype.card (B → Bool) : ℝ)⁻¹ * (∑ ε : B → Bool, |g ε|)) ^ 2 ≤
        (Fintype.card ι : ℝ) := by
      rw [mul_pow, inv_pow]
      have hcard_sq_pos : (0 : ℝ) < (Fintype.card (B → Bool) : ℝ) ^ 2 := sq_pos_of_pos hcard_pos
      calc
        ((Fintype.card (B → Bool) : ℝ) ^ 2)⁻¹ * (∑ ε : B → Bool, |g ε|) ^ 2
            ≤ ((Fintype.card (B → Bool) : ℝ) ^ 2)⁻¹ *
              ((Fintype.card (B → Bool) : ℝ) *
                ((Fintype.card ι : ℝ) * (Fintype.card (B → Bool) : ℝ))) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hcard_sq_pos.le)
        _ = (Fintype.card ι : ℝ) := by
          field_simp [ne_of_gt hcard_pos]
    calc
      (Fintype.card (B → Bool) : ℝ)⁻¹ * (∑ ε : B → Bool, |g ε|)
          = Real.sqrt (((Fintype.card (B → Bool) : ℝ)⁻¹ * (∑ ε : B → Bool, |g ε|)) ^ 2) :=
        (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (Fintype.card ι) := Real.sqrt_le_sqrt hsq_le
  calc
    (Fintype.card (B → Bool) : ℝ)⁻¹ * |∑ ε : B → Bool, g ε * x ε|
        ≤ (Fintype.card (B → Bool) : ℝ)⁻¹ * ((∑ ε : B → Bool, |g ε|) * ‖x‖) :=
      mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hcard_pos.le)
    _ = ((Fintype.card (B → Bool) : ℝ)⁻¹ * (∑ ε : B → Bool, |g ε|)) * ‖x‖ := by ring
    _ ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := mul_le_mul_of_nonneg_right havg_le (norm_nonneg _)

/-! ### 1. Binary words, block keys, and coordinate embedding into `ℕ` -/

abbrev Word := List Bool

def wordsOfLen : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => (wordsOfLen n).image (fun u => u ++ [false]) ∪
      (wordsOfLen n).image (fun u => u ++ [true])

lemma mem_wordsOfLen (w : Word) (n : ℕ) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [hu]
    · intro hlen
      have hne : w ≠ [] := by intro h; simp [h] at hlen
      have hsplit : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
      have hdl : w.dropLast.length = n := by simp [hlen]
      cases hb : w.getLast hne
      · left; exact ⟨w.dropLast, hdl, by simpa [hb] using hsplit⟩
      · right; exact ⟨w.dropLast, hdl, by simpa [hb] using hsplit⟩

lemma card_wordsOfLen (n : ℕ) : (wordsOfLen n).card = 2 ^ n := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    have hdisj : Disjoint ((wordsOfLen n).image (fun u => u ++ [false]))
        ((wordsOfLen n).image (fun u => u ++ [true])) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨u₂, _, heq⟩
      have := congrArg List.reverse heq
      simp at this
    have hinj_f : Function.Injective (fun u : Word => u ++ [false]) := fun _ _ h =>
      (List.append_left_inj [false]).mp h
    have hinj_t : Function.Injective (fun u : Word => u ++ [true]) := fun _ _ h =>
      (List.append_left_inj [true]).mp h
    simp only [wordsOfLen]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj_f,
      Finset.card_image_of_injective _ hinj_t, ih, pow_succ]
    ring

def residue (l : ℕ) (a b : Bool) : ℕ :=
  4 * (l % 2) + 2 * a.toNat + b.toNat

def sampleBits (w : Word) (r : ℕ) : List Bool :=
  ((List.range (w.length - 2)).filter (fun i => i % 8 = r)).map (fun i => w.getD i false)

inductive BlockKey : Type
  | singleton (w : Word) : BlockKey
  | normal (l : ℕ) (a b : Bool) (sampled : List Bool) : BlockKey
  deriving DecidableEq

def blockKey (w : Word) : BlockKey :=
  if w.length < 2 then
    BlockKey.singleton w
  else
    let l := w.length
    let a := w.getD (l - 2) false
    let b := w.getD (l - 1) false
    BlockKey.normal l a b (sampleBits w (residue l a b))

def blockKeyLen : BlockKey → ℕ
  | BlockKey.singleton w => w.length
  | BlockKey.normal l _ _ _ => l

lemma blockKeyLen_blockKey (w : Word) : blockKeyLen (blockKey w) = w.length := by
  unfold blockKey
  split_ifs <;> rfl

def blockFinset (k : BlockKey) : Finset Word :=
  (wordsOfLen (blockKeyLen k)).filter (fun w => blockKey w = k)

abbrev BlockWords (k : BlockKey) : Type := { w : Word // w ∈ blockFinset k }

lemma mem_blockFinset (w : Word) (k : BlockKey) : w ∈ blockFinset k ↔ blockKey w = k := by
  simp only [blockFinset, Finset.mem_filter, mem_wordsOfLen]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [← h, blockKeyLen_blockKey]

lemma mem_blockFinset_self (w : Word) : w ∈ blockFinset (blockKey w) :=
  (mem_blockFinset w (blockKey w)).mpr rfl

instance instCountableBlockKey : Countable BlockKey := by
  have hinj : Function.Injective (fun k : BlockKey =>
      match k with
      | BlockKey.singleton w => Sum.inl w
      | BlockKey.normal l a b s => Sum.inr (l, a, b, s)) := by
    rintro (w₁ | ⟨l₁, a₁, b₁, s₁⟩) (w₂ | ⟨l₂, a₂, b₂, s₂⟩) h <;> simp_all
  exact hinj.countable

abbrev Coord : Type := Σ k : BlockKey, (BlockWords k → Bool)

noncomputable def enc : Coord → ℕ :=
  Classical.choose (Countable.exists_injective_nat Coord)

lemma enc_injective : Function.Injective enc :=
  Classical.choose_spec (Countable.exists_injective_nat Coord)

/-! ### 2. Coordinate vectors `e_w` and functionals `f_w` on `C₀(ℕ, ℝ)` -/

/-- Wrapper around `C₀(ℕ, ℝ)` with a single canonical `NormedAddCommGroup` / `NormedSpace ℝ`
instance, avoiding the `instMetricSpace` vs `instNormedAddCommGroup` topology diamond on
`C₀(ℕ, ℝ) →L[ℝ] _`. Definitionally equal to `C₀(ℕ, ℝ)`. -/
def C0Space : Type := C₀(ℕ, ℝ)

noncomputable instance : NormedAddCommGroup C0Space :=
  ZeroAtInftyContinuousMap.instNormedAddCommGroup

noncomputable instance : NormedSpace ℝ C0Space :=
  inferInstanceAs (NormedSpace ℝ C₀(ℕ, ℝ))

def toC0 (x : C0Space) : C₀(ℕ, ℝ) := x

def c0Eval (x : C0Space) (n : ℕ) : ℝ := (toC0 x) n

lemma c0Eval_add (x y : C0Space) (n : ℕ) : c0Eval (x + y) n = c0Eval x n + c0Eval y n := rfl

lemma c0Eval_smul (r : ℝ) (x : C0Space) (n : ℕ) : c0Eval (r • x) n = r * c0Eval x n := rfl

lemma c0Eval_zero (n : ℕ) : c0Eval 0 n = 0 := rfl

lemma abs_c0Eval_le_norm (x : C0Space) (n : ℕ) : |c0Eval x n| ≤ ‖x‖ := by
  change |c0Eval x n| ≤ ‖toC0 x‖
  simpa [c0Eval, Real.norm_eq_abs] using
    BoundedContinuousFunction.norm_coe_le_norm (toC0 x).toBCF n

lemma norm_c0_le (x : C0Space) {C : ℝ} (hC : 0 ≤ C) (h : ∀ n : ℕ, |c0Eval x n| ≤ C) :
    ‖x‖ ≤ C := by
  change ‖toC0 x‖ ≤ C
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hC]
  intro n
  simpa [c0Eval, Real.norm_eq_abs] using h n

noncomputable def ofFinsetSupport (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ n, n ∉ S → g n = 0) :
    C0Space :=
  ({ toFun := g
     continuous_toFun := continuous_of_discreteTopology
     zero_at_infty' := by
       rw [Filter.cocompact_eq_cofinite]
       refine tendsto_nhds_of_eventually_eq ?_
       rw [Filter.eventually_cofinite]
       refine S.finite_toSet.subset ?_
       intro n hn
       by_contra hnot
       exact hn (hg n hnot) } : C₀(ℕ, ℝ))

@[simp]
lemma c0Eval_ofFinsetSupport (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ n, n ∉ S → g n = 0) (n : ℕ) :
    c0Eval (ofFinsetSupport S g hg) n = g n := rfl

noncomputable def restrictBlock (k : BlockKey) : C0Space →L[ℝ] ((BlockWords k → Bool) → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x ε => c0Eval x (enc ⟨k, ε⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      simp only [one_mul]
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro ε
      change |c0Eval x (enc ⟨k, ε⟩)| ≤ ‖x‖
      exact abs_c0Eval_le_norm x (enc ⟨k, ε⟩))

lemma norm_restrictBlock_le_one (k : BlockKey) : ‖restrictBlock k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

noncomputable def eVec (w : Word) : C0Space :=
  ofFinsetSupport
    (Finset.univ.image (fun ε : BlockWords (blockKey w) → Bool => enc ⟨blockKey w, ε⟩))
    (fun n =>
      if h : ∃ ε : BlockWords (blockKey w) → Bool, enc ⟨blockKey w, ε⟩ = n then
        sign (Classical.choose h ⟨w, mem_blockFinset_self w⟩)
      else 0)
    (fun n hn => by
      rw [dif_neg]
      rintro ⟨ε, rfl⟩
      exact hn (Finset.mem_image_of_mem _ (Finset.mem_univ ε)))

lemma eVec_apply_enc (w : Word) (k : BlockKey) (ε : BlockWords k → Bool) :
    c0Eval (eVec w) (enc ⟨k, ε⟩) =
      if hk : blockKey w = k then sign (ε ⟨w, (mem_blockFinset w k).mpr hk⟩) else 0 := by
  rw [eVec, c0Eval_ofFinsetSupport]
  by_cases hk : blockKey w = k
  · subst hk
    have hex : ∃ ε' : BlockWords (blockKey w) → Bool,
        enc ⟨blockKey w, ε'⟩ = enc ⟨blockKey w, ε⟩ := ⟨ε, rfl⟩
    rw [dif_pos hex, dif_pos rfl]
    have hch : Classical.choose hex = ε := by
      have hspec := enc_injective (Classical.choose_spec hex)
      exact eq_of_heq (Sigma.mk.inj hspec).2
    rw [hch]
  · rw [dif_neg, dif_neg hk]
    rintro ⟨ε', hε'⟩
    exact hk (Sigma.mk.inj (enc_injective hε')).1

lemma eVec_apply_eq_zero_of_not_mem (w : Word) (n : ℕ)
    (hn : ∀ ε : BlockWords (blockKey w) → Bool, enc ⟨blockKey w, ε⟩ ≠ n) :
    c0Eval (eVec w) n = 0 := by
  rw [eVec, c0Eval_ofFinsetSupport, dif_neg]
  rintro ⟨ε, hε⟩
  exact hn ε hε

noncomputable def fFunc (w : Word) : C0Space →L[ℝ] ℝ :=
  (blockF ⟨w, mem_blockFinset_self w⟩).comp (restrictBlock (blockKey w))

/-! ### 3. Biorthogonality, (E1), and (E2) -/

lemma fFunc_eVec (w v : Word) : fFunc w (eVec v) = if w = v then 1 else 0 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  change (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ)⁻¹ *
      ∑ ε : BlockWords (blockKey w) → Bool,
        sign (ε ⟨w, mem_blockFinset_self w⟩) * c0Eval (eVec v) (enc ⟨blockKey w, ε⟩) = _
  simp_rw [eVec_apply_enc]
  by_cases hk : blockKey v = blockKey w
  · simp_rw [dif_pos hk]
    rw [sum_sign_mul_sign]
    by_cases hwv : w = v
    · subst hwv
      rw [if_pos rfl, if_pos rfl, inv_mul_cancel₀ (ne_of_gt hcard_pos)]
    · have hne : (⟨w, mem_blockFinset_self w⟩ : BlockWords (blockKey w)) ≠
          ⟨v, (mem_blockFinset v (blockKey w)).mpr hk⟩ := by
        intro h
        exact hwv (congrArg Subtype.val h)
      rw [if_neg hne, if_neg hwv, mul_zero]
  · simp_rw [dif_neg hk, mul_zero, Finset.sum_const_zero, mul_zero]
    have hwv : w ≠ v := fun h => hk (by rw [h])
    rw [if_neg hwv]

lemma norm_eVec_le_one (w : Word) : ‖eVec w‖ ≤ 1 := by
  refine norm_c0_le (eVec w) zero_le_one fun n => ?_
  rw [eVec, c0Eval_ofFinsetSupport]
  split_ifs
  · rw [abs_sign]
  · norm_num

lemma norm_fFunc_le_one (w : Word) : ‖fFunc w‖ ≤ 1 := by
  unfold fFunc
  have h1 : ‖blockF (⟨w, mem_blockFinset_self w⟩ : BlockWords (blockKey w))‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc
    ‖(blockF ⟨w, mem_blockFinset_self w⟩).comp (restrictBlock (blockKey w))‖
        ≤ ‖blockF (⟨w, mem_blockFinset_self w⟩ : BlockWords (blockKey w))‖ *
          ‖restrictBlock (blockKey w)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul h1 (norm_restrictBlock_le_one _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Estimate (E1): a signed sum of `e_w` from distinct blocks has sup norm `≤ 1`. -/
lemma norm_signed_sum_eVec_le_one {ι : Type*} [Fintype ι]
    (w : ι → Word) (hw : Function.Injective (fun i => blockKey (w i))) (η : ι → Bool) :
    ‖∑ i : ι, sign (η i) • eVec (w i)‖ ≤ 1 := by
  classical
  refine norm_c0_le _ zero_le_one fun n => ?_
  have heval : c0Eval (∑ i : ι, sign (η i) • eVec (w i)) n =
      ∑ i : ι, sign (η i) * c0Eval (eVec (w i)) n := by
    have hcoe : ∀ (s : Finset ι) (f : ι → C0Space),
        c0Eval (∑ i ∈ s, f i) n = ∑ i ∈ s, c0Eval (f i) n := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [c0Eval_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, c0Eval_add, ih]
    rw [hcoe]
    rfl
  rw [heval]
  by_cases hex : ∃ i : ι, ∃ ε : BlockWords (blockKey (w i)) → Bool,
      enc ⟨blockKey (w i), ε⟩ = n
  · obtain ⟨i₀, ε₀, hε₀⟩ := hex
    have hother : ∀ i : ι, i ≠ i₀ → sign (η i) * c0Eval (eVec (w i)) n = 0 := by
      intro i hi
      have hzero : c0Eval (eVec (w i)) n = 0 := by
        apply eVec_apply_eq_zero_of_not_mem
        intro ε hε
        have hsig := enc_injective (hε.trans hε₀.symm)
        exact hi (hw (Sigma.mk.inj hsig).1)
      rw [hzero, mul_zero]
    rw [Finset.sum_eq_single i₀ (fun i _ hi => hother i hi) (fun h => absurd (Finset.mem_univ i₀) h)]
    rw [abs_mul, abs_sign, one_mul]
    exact (abs_c0Eval_le_norm (eVec (w i₀)) n).trans (norm_eVec_le_one (w i₀))
  · push Not at hex
    have hall : ∀ i : ι, sign (η i) * c0Eval (eVec (w i)) n = 0 := by
      intro i
      rw [eVec_apply_eq_zero_of_not_mem (w i) n (fun ε => hex i ε), mul_zero]
    simp [hall]

/-- Estimate (E2): a signed sum of distinct `f_w` in one block has operator norm `≤ √|ι|`. -/
lemma norm_signed_sum_fFunc_le_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : BlockKey) (w : ι → Word) (hw_inj : Function.Injective w)
    (hw_blk : ∀ i, blockKey (w i) = k) (η : ι → Bool) :
    ‖∑ i : ι, sign (η i) • fFunc (w i)‖ ≤ Real.sqrt (Fintype.card ι) := by
  let w' : ι → BlockWords k := fun i => ⟨w i, (mem_blockFinset (w i) k).mpr (hw_blk i)⟩
  have hw'_inj : Function.Injective w' := fun i j h => hw_inj (congrArg Subtype.val h)
  have hcomp : (∑ i : ι, sign (η i) • fFunc (w i)) =
      (∑ i : ι, sign (η i) • blockF (w' i)).comp (restrictBlock k) := by
    ext x
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hbi : blockKey (w i) = k := hw_blk i
    cases hbi
    rfl
  rw [hcomp]
  calc
    ‖(∑ i : ι, sign (η i) • blockF (w' i)).comp (restrictBlock k)‖
        ≤ ‖∑ i : ι, sign (η i) • blockF (w' i)‖ * ‖restrictBlock k‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ Real.sqrt (Fintype.card ι) * 1 :=
      mul_le_mul (norm_signed_sum_blockF_le_sqrt w' hw'_inj η)
        (norm_restrictBlock_le_one k) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Fintype.card ι) := mul_one _

/-! ### 4. Functionals `z_u`, closed subspace `M`, quotient `X`, and `x_u` -/

noncomputable def zFunc (u : Word) : C0Space →L[ℝ] ℝ :=
  fFunc (u ++ [false]) - fFunc (u ++ [true]) +
    ∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b])

lemma norm_zFunc_le (u : Word) : ‖zFunc u‖ ≤ 6 := by
  unfold zFunc
  have h1 : ‖fFunc (u ++ [false]) - fFunc (u ++ [true])‖ ≤ 2 := by
    calc
      ‖fFunc (u ++ [false]) - fFunc (u ++ [true])‖
          ≤ ‖fFunc (u ++ [false])‖ + ‖fFunc (u ++ [true])‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_fFunc_le_one _) (norm_fFunc_le_one _)
      _ = 2 := by norm_num
  have h2 : ‖∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b])‖ ≤ 4 := by
    calc
      ‖∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b])‖
          ≤ ∑ a : Bool, ‖∑ b : Bool, fFunc (u ++ [a, b])‖ := norm_sum_le _ _
      _ ≤ ∑ a : Bool, ∑ b : Bool, ‖fFunc (u ++ [a, b])‖ :=
        Finset.sum_le_sum fun a _ => norm_sum_le _ _
      _ ≤ ∑ _a : Bool, ∑ _b : Bool, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => norm_fFunc_le_one _
      _ = 4 := by simp; norm_num
  linarith [norm_add_le (fFunc (u ++ [false]) - fFunc (u ++ [true]))
    (∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b]))]

noncomputable def MSub : Submodule ℝ C0Space :=
  ⨅ u : Word, LinearMap.ker (zFunc u : C0Space →ₗ[ℝ] ℝ)

lemma isClosed_MSub : IsClosed (MSub : Set C0Space) := by
  have hset : (MSub : Set C0Space) = ⋂ u : Word, (zFunc u) ⁻¹' {0} := by
    ext x
    simp [MSub, LinearMap.mem_ker]
  rw [hset]
  exact isClosed_iInter fun u => isClosed_singleton.preimage (zFunc u).continuous

def XSpace : Type := C0Space ⧸ MSub

noncomputable instance : NormedAddCommGroup XSpace :=
  @Submodule.Quotient.normedAddCommGroup C0Space _ ℝ _ _ MSub isClosed_MSub

noncomputable instance : NormedSpace ℝ XSpace :=
  Submodule.Quotient.normedSpace MSub ℝ

noncomputable def qMk : C0Space →L[ℝ] XSpace :=
  LinearMap.mkContinuous (MSub.mkQ : C0Space →ₗ[ℝ] XSpace) 1
    (fun x => by
      change ‖(Submodule.Quotient.mk x : C0Space ⧸ MSub)‖ ≤ 1 * ‖x‖
      simpa using Submodule.Quotient.norm_mk_le MSub x)

lemma norm_qMk_le_one : ‖qMk‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

noncomputable def liftToX (L : C0Space →L[ℝ] ℝ)
    (hL : MSub ≤ LinearMap.ker (L : C0Space →ₗ[ℝ] ℝ)) : XSpace →L[ℝ] ℝ :=
  let f : XSpace →ₗ[ℝ] ℝ := MSub.liftQ (L : C0Space →ₗ[ℝ] ℝ) hL
  LinearMap.mkContinuous f ‖L‖ (by
    intro y
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hdenom : 0 < ‖L‖ + 1 := by linarith [norm_nonneg L]
    obtain ⟨x, hx, hnx⟩ := Submodule.Quotient.norm_mk_lt (S := MSub) (y : C0Space ⧸ MSub)
      (div_pos hε hdenom)
    have hy_eq : y = qMk x := hx.symm
    have hval : f y = L x := by
      rw [hy_eq]; rfl
    rw [hval]
    have h1 : ‖L x‖ ≤ ‖L‖ * ‖x‖ := ContinuousLinearMap.le_opNorm L x
    have h2 : ‖L‖ * ‖x‖ ≤ ‖L‖ * (‖y‖ + ε / (‖L‖ + 1)) :=
      mul_le_mul_of_nonneg_left hnx.le (norm_nonneg L)
    have h3 : ‖L‖ * (ε / (‖L‖ + 1)) ≤ ε := by
      have hdiv : ‖L‖ / (‖L‖ + 1) ≤ 1 := (div_le_one hdenom).mpr (by linarith)
      calc
        ‖L‖ * (ε / (‖L‖ + 1)) = (‖L‖ / (‖L‖ + 1)) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hdiv hε.le
        _ = ε := one_mul ε
    linarith)

lemma liftToX_apply (L : C0Space →L[ℝ] ℝ)
    (hL : MSub ≤ LinearMap.ker (L : C0Space →ₗ[ℝ] ℝ)) (x : C0Space) :
    liftToX L hL (qMk x) = L x := by
  rfl

lemma norm_liftToX_le (L : C0Space →L[ℝ] ℝ)
    (hL : MSub ≤ LinearMap.ker (L : C0Space →ₗ[ℝ] ℝ)) :
    ‖liftToX L hL‖ ≤ ‖L‖ := by
  unfold liftToX
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

noncomputable def zQ (u : Word) : XSpace →L[ℝ] ℝ :=
  liftToX (zFunc u) (iInf_le (fun v : Word => LinearMap.ker (zFunc v : C0Space →ₗ[ℝ] ℝ)) u)

lemma zQ_qMk (u : Word) (x : C0Space) : zQ u (qMk x) = zFunc u x := rfl

lemma norm_zQ_le (u : Word) : ‖zQ u‖ ≤ 6 :=
  (norm_liftToX_le _ _).trans (norm_zFunc_le u)

lemma norm_sum_lift_le {ι : Type*} [Fintype ι]
    (L : ι → (C0Space →L[ℝ] ℝ))
    (hL : ∀ i, MSub ≤ LinearMap.ker (L i : C0Space →ₗ[ℝ] ℝ)) :
    ‖∑ i : ι, liftToX (L i) (hL i)‖ ≤ ‖∑ i : ι, L i‖ := by
  have hker : MSub ≤ LinearMap.ker ((∑ i : ι, L i : C0Space →L[ℝ] ℝ) : C0Space →ₗ[ℝ] ℝ) := by
    intro x hx
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sum_apply]
    exact Finset.sum_eq_zero fun i _ => hL i hx
  have heq : (∑ i : ι, liftToX (L i) (hL i)) = liftToX (∑ i : ι, L i) hker := by
    ext y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective MSub y
    change (∑ i : ι, liftToX (L i) (hL i)) (qMk x) = liftToX (∑ i : ι, L i) hker (qMk x)
    rw [sum_apply, liftToX_apply, sum_apply]
    refine Finset.sum_congr rfl fun i _ => liftToX_apply _ _ _
  rw [heq]
  exact norm_liftToX_le _ hker

noncomputable def EVec (w : Word) : XSpace := qMk (eVec w)

lemma norm_EVec_le_one (w : Word) : ‖EVec w‖ ≤ 1 := by
  change ‖(Submodule.Quotient.mk (eVec w) : C0Space ⧸ MSub)‖ ≤ 1
  exact (Submodule.Quotient.norm_mk_le MSub (eVec w)).trans (norm_eVec_le_one w)

noncomputable def xVec (u : Word) : XSpace :=
  (1 / 2 : ℝ) • (EVec (u ++ [false]) - EVec (u ++ [true]))

lemma zFunc_eVec_expand (v w : Word) :
    zFunc v (eVec w) =
      (if v ++ [false] = w then (1 : ℝ) else 0)
      - (if v ++ [true] = w then 1 else 0)
      + ∑ a : Bool, ∑ b : Bool, if v ++ [a, b] = w then (1 : ℝ) else 0 := by
  simp only [zFunc, add_apply, sub_apply, sum_apply, fFunc_eVec]

lemma zFunc_x1 (v u : Word) :
    zFunc v ((1 / 2 : ℝ) • (eVec (u ++ [false]) - eVec (u ++ [true]))) = if v = u then 1 else 0 := by
  rw [map_smul, map_sub, smul_eq_mul, zFunc_eVec_expand, zFunc_eVec_expand]
  by_cases hvu : v = u
  · subst hvu
    have hne1 : ∀ a b : Bool, v ++ [a, b] ≠ v ++ [false] := fun a b h => by
      have := congrArg List.length h; simp at this
    have hne2 : ∀ a b : Bool, v ++ [a, b] ≠ v ++ [true] := fun a b h => by
      have := congrArg List.length h; simp at this
    simp [hne1, hne2]
    norm_num
  · rw [if_neg hvu]
    have hf : v ++ [false] ≠ u ++ [false] := fun h => hvu ((List.append_left_inj [false]).mp h)
    have ht : v ++ [true] ≠ u ++ [true] := fun h => hvu ((List.append_left_inj [true]).mp h)
    have hft : v ++ [false] ≠ u ++ [true] := fun h => by
      have := congrArg List.reverse h; simp at this
    have htf : v ++ [true] ≠ u ++ [false] := fun h => by
      have := congrArg List.reverse h; simp at this
    have hsum_eq :
        (∑ a : Bool, ∑ b : Bool, if v ++ [a, b] = u ++ [false] then (1 : ℝ) else 0) =
          ∑ a : Bool, ∑ b : Bool, if v ++ [a, b] = u ++ [true] then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      have hinner : ∀ b : Bool,
          (∑ a : Bool, if v ++ [a, b] = u ++ [false] then (1 : ℝ) else 0) =
            if b = false then (∑ a : Bool, if v ++ [a] = u then (1 : ℝ) else 0) else 0 := by
        intro b
        cases b
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hiff : v ++ [a, false] = u ++ [false] ↔ v ++ [a] = u := by
            have : v ++ [a, false] = (v ++ [a]) ++ [false] := by simp [List.append_assoc]
            rw [this, List.append_left_inj]
          simp [hiff]
        · simp only [Bool.true_eq_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hne : v ++ [a, true] ≠ u ++ [false] := fun h => by
            have := congrArg List.reverse h; simp at this
          simp [hne]
      have hinner2 : ∀ b : Bool,
          (∑ a : Bool, if v ++ [a, b] = u ++ [true] then (1 : ℝ) else 0) =
            if b = true then (∑ a : Bool, if v ++ [a] = u then (1 : ℝ) else 0) else 0 := by
        intro b
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hne : v ++ [a, false] ≠ u ++ [true] := fun h => by
            have := congrArg List.reverse h; simp at this
          simp [hne]
        · simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hiff : v ++ [a, true] = u ++ [true] ↔ v ++ [a] = u := by
            have : v ++ [a, true] = (v ++ [a]) ++ [true] := by simp [List.append_assoc]
            rw [this, List.append_left_inj]
          simp [hiff]
      rw [Finset.sum_congr rfl fun b _ => hinner b, Finset.sum_comm,
        Finset.sum_congr rfl fun b _ => hinner2 b]
      simp
    simp only [hf, ht, hft, htf, ↓reduceIte, sub_self, zero_add, hsum_eq, mul_zero]

lemma zFunc_x2 (v u : Word) :
    zFunc v ((1 / 4 : ℝ) • ∑ a : Bool, ∑ b : Bool, eVec (u ++ [a, b])) = if v = u then 1 else 0 := by
  rw [map_smul, map_sum, smul_eq_mul]
  have hterm : ∀ a : Bool,
      zFunc v (∑ b : Bool, eVec (u ++ [a, b])) =
        ∑ b : Bool, ((if v ++ [false] = u ++ [a, b] then (1 : ℝ) else 0)
          - (if v ++ [true] = u ++ [a, b] then 1 else 0)
          + ∑ c : Bool, ∑ d : Bool, if v ++ [c, d] = u ++ [a, b] then (1 : ℝ) else 0) := by
    intro a
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => zFunc_eVec_expand v (u ++ [a, b])
  simp_rw [hterm]
  have hcancel : ∀ a : Bool,
      (∑ b : Bool, ((if v ++ [false] = u ++ [a, b] then (1 : ℝ) else 0)
        - (if v ++ [true] = u ++ [a, b] then 1 else 0))) = 0 := by
    intro a
    have h1 : ∀ b : Bool, v ++ [b] = u ++ [a, b] ↔ v = u ++ [a] := by
      intro b
      have : u ++ [a, b] = (u ++ [a]) ++ [b] := by simp [List.append_assoc]
      rw [this, List.append_left_inj]
    have h2 : v ++ [false] ≠ u ++ [a, true] := fun h => by
      have := congrArg List.reverse h; simp at this
    have h3 : v ++ [true] ≠ u ++ [a, false] := fun h => by
      have := congrArg List.reverse h; simp at this
    rw [Fintype.sum_bool]
    simp only [h1, h2, h3, ↓reduceIte]
    ring
  have hsplit :
      (∑ a : Bool, ∑ b : Bool, ((if v ++ [false] = u ++ [a, b] then (1 : ℝ) else 0)
        - (if v ++ [true] = u ++ [a, b] then 1 else 0)
        + ∑ c : Bool, ∑ d : Bool, if v ++ [c, d] = u ++ [a, b] then (1 : ℝ) else 0)) =
        ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
          if v ++ [c, d] = u ++ [a, b] then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_add_distrib, hcancel a, zero_add]
  rw [hsplit]
  have hcd : ∀ a b c d : Bool, v ++ [c, d] = u ++ [a, b] ↔ (v = u ∧ c = a ∧ d = b) := by
    intro a b c d
    constructor
    · intro h
      have hrev := congrArg List.reverse h
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append] at hrev
      have hd : d = b := (List.cons.inj hrev).1
      have hrev2 := (List.cons.inj hrev).2
      have hc : c = a := (List.cons.inj hrev2).1
      have hv : v = u := List.reverse_injective (List.cons.inj hrev2).2
      exact ⟨hv, hc, hd⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  simp_rw [hcd]
  by_cases hvu : v = u
  · subst hvu
    rw [if_pos rfl]
    simp only [Fintype.sum_bool, true_and, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, and_self, and_false, false_and, add_zero, zero_add]
    norm_num
  · simp [hvu]

lemma xVec_eq_four (u : Word) :
    xVec u = (1 / 4 : ℝ) • ∑ a : Bool, ∑ b : Bool, EVec (u ++ [a, b]) := by
  have h1 : xVec u = qMk ((1 / 2 : ℝ) • (eVec (u ++ [false]) - eVec (u ++ [true]))) := by
    simp [xVec, EVec, map_smul, map_sub]
  have h2 : (1 / 4 : ℝ) • ∑ a : Bool, ∑ b : Bool, EVec (u ++ [a, b]) =
      qMk ((1 / 4 : ℝ) • ∑ a : Bool, ∑ b : Bool, eVec (u ++ [a, b])) := by
    simp [EVec, map_smul]
  rw [h1, h2]
  change (Submodule.Quotient.mk _ : C0Space ⧸ MSub) = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  change _ ∈ ⨅ v : Word, LinearMap.ker (zFunc v : C0Space →ₗ[ℝ] ℝ)
  rw [Submodule.mem_iInf]
  intro v
  rw [LinearMap.mem_ker]
  change zFunc v _ = 0
  rw [map_sub, zFunc_x1, zFunc_x2, sub_self]

lemma zQ_xVec (v u : Word) : zQ v (xVec u) = if v = u then 1 else 0 := by
  have h1 : xVec u = qMk ((1 / 2 : ℝ) • (eVec (u ++ [false]) - eVec (u ++ [true]))) := by
    simp [xVec, EVec, map_smul, map_sub]
  rw [h1, zQ_qMk, zFunc_x1]

lemma norm_xVec_le_one (u : Word) : ‖xVec u‖ ≤ 1 := by
  unfold xVec
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : ‖EVec (u ++ [false]) - EVec (u ++ [true])‖ ≤ 2 := by
    calc
      ‖EVec (u ++ [false]) - EVec (u ++ [true])‖
          ≤ ‖EVec (u ++ [false])‖ + ‖EVec (u ++ [true])‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_EVec_le_one _) (norm_EVec_le_one _)
      _ = 2 := by norm_num
  linarith

/-! ### 5. Finite trace functionals `β_n(T)` -/

noncomputable def beta (n : ℕ) (T : XSpace →L[ℝ] XSpace) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ u ∈ wordsOfLen n, zQ u (T (xVec u))

lemma beta_id (n : ℕ) : beta n (ContinuousLinearMap.id ℝ XSpace) = 1 := by
  unfold beta
  simp [zQ_xVec, card_wordsOfLen]

lemma zQ_tendsto_zero_of_point (y : XSpace) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ wordsOfLen n, |zQ u y| < δ := by
  classical
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective MSub y
  have htend : Filter.Tendsto (fun m => c0Eval x m) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (toC0 x) (Filter.cocompact ℕ) (nhds 0) :=
      ZeroAtInftyContinuousMapClass.zero_at_infty (toC0 x)
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h0
    exact h0
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M₀, hM₀⟩ := htend (δ / 7) (by linarith)
  let coordLen : ℕ → ℕ := fun m =>
    if h : ∃ c : Coord, enc c = m then blockKeyLen (Classical.choose h).1 else 0
  let N : ℕ := (Finset.range M₀).sup coordLen + 1
  refine ⟨N, fun n hn u hu => ?_⟩
  have hulen : u.length = n := (mem_wordsOfLen u n).mp hu
  have hf_le : ∀ w : Word, N ≤ w.length → |fFunc w x| ≤ δ / 7 := by
    intro w hwlen
    have hcard_pos : (0 : ℝ) < (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    change |(Fintype.card (BlockWords (blockKey w) → Bool) : ℝ)⁻¹ *
        ∑ ε : BlockWords (blockKey w) → Bool,
          sign (ε ⟨w, mem_blockFinset_self w⟩) * c0Eval x (enc ⟨blockKey w, ε⟩)| ≤ δ / 7
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    have hsum : |∑ ε : BlockWords (blockKey w) → Bool,
        sign (ε ⟨w, mem_blockFinset_self w⟩) * c0Eval x (enc ⟨blockKey w, ε⟩)| ≤
        (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ) * (δ / 7) := by
      calc
        |∑ ε : BlockWords (blockKey w) → Bool,
            sign (ε ⟨w, mem_blockFinset_self w⟩) * c0Eval x (enc ⟨blockKey w, ε⟩)|
            ≤ ∑ ε : BlockWords (blockKey w) → Bool,
              |sign (ε ⟨w, mem_blockFinset_self w⟩) * c0Eval x (enc ⟨blockKey w, ε⟩)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ε : BlockWords (blockKey w) → Bool, (δ / 7) := by
          refine Finset.sum_le_sum fun ε _ => ?_
          rw [abs_mul, abs_sign, one_mul]
          have hge : M₀ ≤ enc ⟨blockKey w, ε⟩ := by
            by_contra hlt
            push Not at hlt
            have hmem : enc ⟨blockKey w, ε⟩ ∈ Finset.range M₀ := Finset.mem_range.mpr hlt
            have hsup : coordLen (enc ⟨blockKey w, ε⟩) ≤ (Finset.range M₀).sup coordLen :=
              Finset.le_sup hmem
            have hex : ∃ c : Coord, enc c = enc ⟨blockKey w, ε⟩ := ⟨⟨blockKey w, ε⟩, rfl⟩
            have hch : Classical.choose hex = ⟨blockKey w, ε⟩ :=
              enc_injective (Classical.choose_spec hex)
            have hcl : coordLen (enc ⟨blockKey w, ε⟩) = w.length := by
              simp only [coordLen, dif_pos hex, hch, blockKeyLen_blockKey]
            omega
          have hdist := hM₀ (enc ⟨blockKey w, ε⟩) hge
          simpa [Real.dist_eq, sub_zero] using hdist.le
        _ = (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ) * (δ / 7) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    calc
      (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ)⁻¹ *
          |∑ ε : BlockWords (blockKey w) → Bool,
            sign (ε ⟨w, mem_blockFinset_self w⟩) * c0Eval x (enc ⟨blockKey w, ε⟩)|
          ≤ (Fintype.card (BlockWords (blockKey w) → Bool) : ℝ)⁻¹ *
            ((Fintype.card (BlockWords (blockKey w) → Bool) : ℝ) * (δ / 7)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
      _ = δ / 7 := inv_mul_cancel_left₀ (ne_of_gt hcard_pos) _
  change |zQ u (qMk x)| < δ
  rw [zQ_qMk]
  have hz_eval : zFunc u x = fFunc (u ++ [false]) x - fFunc (u ++ [true]) x +
      ∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b]) x := by
    simp only [zFunc, add_apply, sub_apply, sum_apply]
  rw [hz_eval]
  have h1 : |fFunc (u ++ [false]) x| ≤ δ / 7 := hf_le _ (by simp [hulen]; omega)
  have h2 : |fFunc (u ++ [true]) x| ≤ δ / 7 := hf_le _ (by simp [hulen]; omega)
  have h3 : |∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b]) x| ≤ 4 * (δ / 7) := by
    calc
      |∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b]) x|
          ≤ ∑ a : Bool, |∑ b : Bool, fFunc (u ++ [a, b]) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Bool, ∑ b : Bool, |fFunc (u ++ [a, b]) x| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Bool, ∑ _b : Bool, (δ / 7) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          hf_le _ (by simp [hulen]; omega)
      _ = 4 * (δ / 7) := by simp; ring
  have htri1 : |fFunc (u ++ [false]) x - fFunc (u ++ [true]) x +
      ∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b]) x| ≤
      |fFunc (u ++ [false]) x - fFunc (u ++ [true]) x| +
      |∑ a : Bool, ∑ b : Bool, fFunc (u ++ [a, b]) x| := abs_add_le _ _
  have htri2 : |fFunc (u ++ [false]) x - fFunc (u ++ [true]) x| ≤
      |fFunc (u ++ [false]) x| + |fFunc (u ++ [true]) x| := abs_sub _ _
  linarith

lemma beta_tendsto_zero (T : XSpace →L[ℝ] XSpace)
    (hT : FiniteDimensional ℝ (LinearMap.range (T : XSpace →ₗ[ℝ] XSpace))) :
    Filter.Tendsto (fun n => beta n T) Filter.atTop (nhds 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : Submodule ℝ XSpace := LinearMap.range (T : XSpace →ₗ[ℝ] XSpace)
  have _ : FiniteDimensional ℝ R := hT
  let _ : ProperSpace R := FiniteDimensional.proper ℝ R
  let KT : Set XSpace := (R.subtype : R → XSpace) '' Metric.closedBall (0 : R) ‖T‖
  have hKT_compact : IsCompact KT :=
    (isCompact_closedBall (0 : R) ‖T‖).image continuous_subtype_val
  have hKT_mem : ∀ u : Word, T (xVec u) ∈ KT := by
    intro u
    refine ⟨⟨T (xVec u), ⟨xVec u, rfl⟩⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖T (xVec u)‖ ≤ ‖T‖
    calc
      ‖T (xVec u)‖ ≤ ‖T‖ * ‖xVec u‖ := ContinuousLinearMap.le_opNorm T (xVec u)
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (norm_xVec_le_one u) (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  obtain ⟨F, hF_cover⟩ := hKT_compact.elim_finite_subcover
    (fun y : XSpace => Metric.ball y (ε / 13))
    (fun _ => Metric.isOpen_ball)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by linarith)⟩)
  have hNy : ∀ y : XSpace, ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ wordsOfLen n, |zQ u y| < ε / 2 :=
    fun y => zQ_tendsto_zero_of_point y (by linarith)
  choose Nf hNf using hNy
  refine ⟨F.sup Nf, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  unfold beta
  rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) n))]
  have hterm : ∀ u ∈ wordsOfLen n, |zQ u (T (xVec u))| ≤ 6 * (ε / 13) + ε / 2 := by
    intro u hu
    have hmem : T (xVec u) ∈ ⋃ y ∈ F, Metric.ball y (ε / 13) := hF_cover (hKT_mem u)
    rcases Set.mem_iUnion₂.mp hmem with ⟨y, hyF, hyball⟩
    have hdist : ‖T (xVec u) - y‖ < ε / 13 := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hyball
    have h1 : |zQ u (T (xVec u) - y)| ≤ 6 * (ε / 13) := by
      calc
        |zQ u (T (xVec u) - y)| ≤ ‖zQ u‖ * ‖T (xVec u) - y‖ := by
          simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (zQ u) (T (xVec u) - y)
        _ ≤ 6 * (ε / 13) := mul_le_mul (norm_zQ_le u) hdist.le (norm_nonneg _) (by norm_num)
    have h2 : |zQ u y| < ε / 2 := hNf y n ((Finset.le_sup hyF).trans hn) u hu
    have hsplit : zQ u (T (xVec u)) = zQ u (T (xVec u) - y) + zQ u y := by
      rw [map_sub]; ring
    rw [hsplit]
    linarith [abs_add_le (zQ u (T (xVec u) - y)) (zQ u y)]
  have hsum : |∑ u ∈ wordsOfLen n, zQ u (T (xVec u))| ≤
      (2 : ℝ) ^ n * (6 * (ε / 13) + ε / 2) := by
    calc
      |∑ u ∈ wordsOfLen n, zQ u (T (xVec u))|
          ≤ ∑ u ∈ wordsOfLen n, |zQ u (T (xVec u))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ wordsOfLen n, (6 * (ε / 13) + ε / 2) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ n * (6 * (ε / 13) + ε / 2) := by
        rw [Finset.sum_const, card_wordsOfLen, nsmul_eq_mul]
        push_cast
        rfl
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hle : ((2 : ℝ) ^ n)⁻¹ * |∑ u ∈ wordsOfLen n, zQ u (T (xVec u))| ≤
      6 * (ε / 13) + ε / 2 := by
    calc
      ((2 : ℝ) ^ n)⁻¹ * |∑ u ∈ wordsOfLen n, zQ u (T (xVec u))|
          ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * (6 * (ε / 13) + ε / 2)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpow_pos.le)
      _ = 6 * (ε / 13) + ε / 2 := inv_mul_cancel_left₀ (ne_of_gt hpow_pos) _
  linarith

/-! ### 6. Cancellation, groups, slots, and level estimate (§3) -/

noncomputable def hFunc (u : Word) (a b : Bool) : C0Space →L[ℝ] ℝ :=
  zFunc u - bitSign b • zFunc (u ++ [a])

noncomputable def hQ (u : Word) (a b : Bool) : XSpace →L[ℝ] ℝ :=
  zQ u - bitSign b • zQ (u ++ [a])

lemma sum_wordsOfLen_succ {α : Type*} [AddCommMonoid α] (n : ℕ) (F : Word → α) :
    ∑ v ∈ wordsOfLen (n + 1), F v =
      ∑ u ∈ wordsOfLen n, ∑ a : Bool, F (u ++ [a]) := by
  have hdisj : Disjoint ((wordsOfLen n).image (fun u => u ++ [false]))
      ((wordsOfLen n).image (fun u => u ++ [true])) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u₂, _, heq⟩
    have := congrArg List.reverse heq
    simp at this
  have hinj_f : Function.Injective (fun u : Word => u ++ [false]) := fun _ _ h =>
    (List.append_left_inj [false]).mp h
  have hinj_t : Function.Injective (fun u : Word => u ++ [true]) := fun _ _ h =>
    (List.append_left_inj [true]).mp h
  change ∑ v ∈ (wordsOfLen n).image (fun u => u ++ [false]) ∪
      (wordsOfLen n).image (fun u => u ++ [true]), F v = _
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinj_f h),
    Finset.sum_image (fun _ _ _ _ h => hinj_t h), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [add_comm]

lemma beta_sub_beta_succ (n : ℕ) (T : XSpace →L[ℝ] XSpace) :
    beta n T - beta (n + 1) T =
      ((2 : ℝ) ^ (n + 2))⁻¹ *
        ∑ u ∈ wordsOfLen n, ∑ a : Bool, ∑ b : Bool, hQ u a b (T (EVec (u ++ [a, b]))) := by
  have hbeta_n : beta n T = ((2 : ℝ) ^ (n + 2))⁻¹ *
      ∑ u ∈ wordsOfLen n, ∑ a : Bool, ∑ b : Bool, zQ u (T (EVec (u ++ [a, b]))) := by
    unfold beta
    have hterm : ∀ u ∈ wordsOfLen n,
        zQ u (T (xVec u)) = (1 / 4 : ℝ) * ∑ a : Bool, ∑ b : Bool, zQ u (T (EVec (u ++ [a, b]))) := by
      intro u _
      rw [xVec_eq_four u, map_smul, map_smul, smul_eq_mul, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, map_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [pow_add]
    norm_num
    ring
  have hbeta_succ : beta (n + 1) T = ((2 : ℝ) ^ (n + 2))⁻¹ *
      ∑ u ∈ wordsOfLen n, ∑ a : Bool, ∑ b : Bool,
        bitSign b * zQ (u ++ [a]) (T (EVec (u ++ [a, b]))) := by
    unfold beta
    rw [sum_wordsOfLen_succ]
    have hterm : ∀ u ∈ wordsOfLen n,
        (∑ a : Bool, zQ (u ++ [a]) (T (xVec (u ++ [a])))) =
          (1 / 2 : ℝ) * ∑ a : Bool, ∑ b : Bool,
            bitSign b * zQ (u ++ [a]) (T (EVec (u ++ [a, b]))) := by
      intro u _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hx : xVec (u ++ [a]) = (1 / 2 : ℝ) • (EVec (u ++ [a, false]) - EVec (u ++ [a, true])) := by
        simp [xVec, List.append_assoc]
      rw [hx, map_smul, map_smul, smul_eq_mul, map_sub, map_sub]
      simp [bitSign]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [pow_succ, pow_succ]
    ring
  rw [hbeta_n, hbeta_succ, ← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [hQ]

def freePos (n : ℕ) (a b : Bool) : Finset ℕ :=
  (Finset.range (n - 1)).filter (fun i => i % 8 = residue (n + 2) a b)

def fixedPos (n : ℕ) (a b : Bool) : Finset ℕ :=
  (Finset.range n).filter (fun i => i ∉ freePos n a b)

def mkWord (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (ξ : freePos n a b → Bool) : Word :=
  List.ofFn fun i : Fin n =>
    if h : (i : ℕ) ∈ freePos n a b then ξ ⟨i, h⟩
    else g ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, h⟩⟩

lemma mkWord_length (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (ξ : freePos n a b → Bool) :
    (mkWord n a b g ξ).length = n := by
  simp [mkWord]

lemma mkWord_getD (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (ξ : freePos n a b → Bool) (i : ℕ) (hi : i < n) :
    (mkWord n a b g ξ).getD i false =
      if h : i ∈ freePos n a b then ξ ⟨i, h⟩
      else g ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩⟩ := by
  simp [mkWord, List.getD_eq_getElem?_getD, hi]

lemma getD_append_left (u v : Word) (i : ℕ) (hi : i < u.length) :
    (u ++ v).getD i false = u.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_right (u v : Word) (i : ℕ) (hi : u.length ≤ i) :
    (u ++ v).getD i false = v.getD (i - u.length) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma mkWord_injective (n : ℕ) (a b : Bool) (g : fixedPos n a b → Bool) :
    Function.Injective (mkWord n a b g) := by
  intro ξ₁ ξ₂ h
  funext ⟨i, hi⟩
  have hi_lt : i < n := by
    have h1 := (Finset.mem_filter.mp hi).1
    rw [Finset.mem_range] at h1
    omega
  have hget := congrArg (fun w : Word => w.getD i false) h
  rw [mkWord_getD n a b g ξ₁ i hi_lt, mkWord_getD n a b g ξ₂ i hi_lt, dif_pos hi, dif_pos hi] at hget
  exact hget

noncomputable def groupVec (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (η : (freePos n a b → Bool) → Bool) : XSpace :=
  ∑ ξ : freePos n a b → Bool, sign (η ξ) • EVec (mkWord n a b g ξ ++ [a, b])

lemma group_words_distinct_blocks (n : ℕ) (a b : Bool) (g : fixedPos n a b → Bool) :
    Function.Injective (fun ξ : freePos n a b → Bool =>
      blockKey (mkWord n a b g ξ ++ [a, b])) := by
  intro ξ₁ ξ₂ hkey
  set w₁ := mkWord n a b g ξ₁ ++ [a, b]
  set w₂ := mkWord n a b g ξ₂ ++ [a, b]
  have hl₁ : w₁.length = n + 2 := by simp [w₁, mkWord_length]
  have hl₂ : w₂.length = n + 2 := by simp [w₂, mkWord_length]
  have hnotlt₁ : ¬ w₁.length < 2 := by omega
  have hnotlt₂ : ¬ w₂.length < 2 := by omega
  have ha₁ : w₁.getD (w₁.length - 2) false = a := by
    rw [hl₁]
    simp [w₁, mkWord_length]
  have hb₁ : w₁.getD (w₁.length - 1) false = b := by
    rw [hl₁]
    simp [w₁, mkWord_length]
  have ha₂ : w₂.getD (w₂.length - 2) false = a := by
    rw [hl₂]
    simp [w₂, mkWord_length]
  have hb₂ : w₂.getD (w₂.length - 1) false = b := by
    rw [hl₂]
    simp [w₂, mkWord_length]
  have hsb : sampleBits w₁ (residue (n + 2) a b) = sampleBits w₂ (residue (n + 2) a b) := by
    dsimp only at hkey
    change blockKey w₁ = blockKey w₂ at hkey
    unfold blockKey at hkey
    rw [if_neg hnotlt₁, if_neg hnotlt₂] at hkey
    dsimp only at hkey
    rw [ha₁, hb₁, ha₂, hb₂, hl₁, hl₂] at hkey
    exact (BlockKey.normal.inj hkey).2.2.2
  unfold sampleBits at hsb
  rw [hl₁, hl₂] at hsb
  have hmap := List.map_eq_map_iff.mp hsb
  funext ⟨i, hi⟩
  have hi_mem := Finset.mem_filter.mp hi
  have hi_lt_n1 : i < n - 1 := Finset.mem_range.mp hi_mem.1
  have hi_lt : i < n := by omega
  have hi_mod : i % 8 = residue (n + 2) a b := hi_mem.2
  have hi_in : i ∈ (List.range (n + 2 - 2)).filter (fun j => j % 8 = residue (n + 2) a b) := by
    simp [List.mem_filter, List.mem_range, hi_lt, hi_mod]
  have hget := hmap i hi_in
  have hget₁ : w₁.getD i false = ξ₁ ⟨i, hi⟩ := by
    rw [getD_append_left (mkWord n a b g ξ₁) [a, b] i (by rw [mkWord_length]; exact hi_lt),
      mkWord_getD n a b g ξ₁ i hi_lt, dif_pos hi]
  have hget₂ : w₂.getD i false = ξ₂ ⟨i, hi⟩ := by
    rw [getD_append_left (mkWord n a b g ξ₂) [a, b] i (by rw [mkWord_length]; exact hi_lt),
      mkWord_getD n a b g ξ₂ i hi_lt, dif_pos hi]
  rw [hget₁, hget₂] at hget
  exact hget

lemma norm_groupVec_le_one (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (η : (freePos n a b → Bool) → Bool) :
    ‖groupVec n a b g η‖ ≤ 1 := by
  have hq : groupVec n a b g η =
      qMk (∑ ξ : freePos n a b → Bool, sign (η ξ) • eVec (mkWord n a b g ξ ++ [a, b])) := by
    simp [groupVec, EVec, map_sum, map_smul]
  rw [hq]
  have h1 : ‖qMk (∑ ξ : freePos n a b → Bool, sign (η ξ) • eVec (mkWord n a b g ξ ++ [a, b]))‖ ≤
      ‖∑ ξ : freePos n a b → Bool, sign (η ξ) • eVec (mkWord n a b g ξ ++ [a, b])‖ := by
    have hle := ContinuousLinearMap.le_opNorm qMk
      (∑ ξ : freePos n a b → Bool, sign (η ξ) • eVec (mkWord n a b g ξ ++ [a, b]))
    exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) norm_qMk_le_one)
  exact h1.trans (norm_signed_sum_eVec_le_one _ (group_words_distinct_blocks n a b g) η)

lemma slot_same_block (n : ℕ) (a b : Bool) (g : fixedPos n a b → Bool) (suf : Word)
    (hsuf : suf.length = 1 ∨ (suf.length = 2 ∧ suf ≠ [a, b]) ∨ suf.length = 3)
    (ξ₁ ξ₂ : freePos n a b → Bool) :
    blockKey (mkWord n a b g ξ₁ ++ suf) = blockKey (mkWord n a b g ξ₂ ++ suf) := by
  set u₁ := mkWord n a b g ξ₁
  set u₂ := mkWord n a b g ξ₂
  set w₁ := u₁ ++ suf
  set w₂ := u₂ ++ suf
  have hu₁ : u₁.length = n := mkWord_length n a b g ξ₁
  have hu₂ : u₂.length = n := mkWord_length n a b g ξ₂
  have hl₁ : w₁.length = n + suf.length := by simp [w₁, hu₁]
  have hl₂ : w₂.length = n + suf.length := by simp [w₂, hu₂]
  by_cases hlt : n + suf.length < 2
  · have hn0 : n = 0 := by omega
    have heq : u₁ = u₂ := List.ext_getElem (by omega) (fun i hi _ => by omega)
    simp [w₁, w₂, heq]
  · have hnotlt₁ : ¬ w₁.length < 2 := by omega
    have hnotlt₂ : ¬ w₂.length < 2 := by omega
    have hbit_eq : ∀ i : ℕ, (i < n → i ∉ freePos n a b) → w₁.getD i false = w₂.getD i false := by
      intro i hi
      by_cases hin : i < n
      · rw [getD_append_left u₁ suf i (by omega), getD_append_left u₂ suf i (by omega),
          mkWord_getD n a b g ξ₁ i hin, mkWord_getD n a b g ξ₂ i hin,
          dif_neg (hi hin), dif_neg (hi hin)]
      · rw [getD_append_right u₁ suf i (by omega), getD_append_right u₂ suf i (by omega), hu₁, hu₂]
    have hlast2 : w₁.getD (n + suf.length - 2) false = w₂.getD (n + suf.length - 2) false := by
      apply hbit_eq
      intro hin hfree
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hfree).1
      omega
    have hlast1 : w₁.getD (n + suf.length - 1) false = w₂.getD (n + suf.length - 1) false := by
      apply hbit_eq
      intro hin hfree
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hfree).1
      omega
    set a' := w₁.getD (n + suf.length - 2) false
    set b' := w₁.getD (n + suf.length - 1) false
    have hres_ne : residue (n + suf.length) a' b' ≠ residue (n + 2) a b := by
      have hres_mod : ∀ (l₁ l₂ : ℕ) (x₁ y₁ x₂ y₂ : Bool), l₁ % 2 ≠ l₂ % 2 →
          residue l₁ x₁ y₁ ≠ residue l₂ x₂ y₂ := by
        intro l₁ l₂ x₁ y₁ x₂ y₂ hpar
        unfold residue
        cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp <;> omega
      have hres_bits : ∀ (l : ℕ) (x₁ y₁ x₂ y₂ : Bool), ¬ (x₁ = x₂ ∧ y₁ = y₂) →
          residue l x₁ y₁ ≠ residue l x₂ y₂ := by
        intro l x₁ y₁ x₂ y₂ hne
        unfold residue
        cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp_all <;> omega
      rcases hsuf with hs1 | ⟨hs2, hsne⟩ | hs3
      · exact hres_mod _ _ a' b' a b (by omega)
      · have ha' : a' = suf.getD 0 false := by
          have : n + suf.length - 2 = n := by omega
          simpa [a', w₁, this, hu₁] using getD_append_right u₁ suf n (by omega)
        have hb' : b' = suf.getD 1 false := by
          have : n + suf.length - 1 = n + 1 := by omega
          simpa [b', w₁, this, hu₁] using getD_append_right u₁ suf (n + 1) (by omega)
        have hsuf_eq : suf = [a', b'] := by
          refine List.ext_getElem (by simp [hs2]) fun i hi _ => ?_
          match i, hi with
          | 0, _ =>
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < suf.length by omega)] using ha'.symm
          | 1, _ =>
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 1 < suf.length by omega)] using hb'.symm
          | _ + 2, hi => omega
        have hab_ne : ¬ (a' = a ∧ b' = b) := by
          rintro ⟨h1, h2⟩
          rw [h1, h2] at hsuf_eq
          exact hsne hsuf_eq
        rw [hs2]
        exact hres_bits (n + 2) a' b' a b hab_ne
      · exact hres_mod _ _ a' b' a b (by omega)
    unfold blockKey
    rw [if_neg hnotlt₁, if_neg hnotlt₂]
    dsimp only
    rw [hl₁, hl₂, ← hlast2, ← hlast1]
    congr 1
    unfold sampleBits
    rw [hl₁, hl₂]
    rw [List.map_eq_map_iff]
    intro i hi
    have hi_mod : i % 8 = residue (n + suf.length) a' b' :=
      of_decide_eq_true (List.mem_filter.mp hi).2
    apply hbit_eq
    intro _ hfree
    have hmod2 : i % 8 = residue (n + 2) a b := (Finset.mem_filter.mp hfree).2
    exact hres_ne (hi_mod.symm.trans hmod2)

lemma hFunc_eq_ten_slots (u : Word) (a b : Bool) :
    hFunc u a b =
      fFunc (u ++ [false])
      + (-1 : ℝ) • fFunc (u ++ [true])
      + fFunc (u ++ [!a, false])
      + fFunc (u ++ [!a, true])
      + fFunc (u ++ [a, !b])
      + fFunc (u ++ [a, !b])
      + (-bitSign b) • fFunc (u ++ [a, false, false])
      + (-bitSign b) • fFunc (u ++ [a, false, true])
      + (-bitSign b) • fFunc (u ++ [a, true, false])
      + (-bitSign b) • fFunc (u ++ [a, true, true]) := by
  ext x
  cases a <;> cases b <;>
    simp [hFunc, zFunc, bitSign, List.append_assoc] <;> ring

lemma norm_signed_slot_le (n : ℕ) (a b : Bool) (g : fixedPos n a b → Bool)
    (η : (freePos n a b → Bool) → Bool) (c : ℝ) (hc : |c| = 1) (suf : Word)
    (hsuf : suf.length = 1 ∨ (suf.length = 2 ∧ suf ≠ [a, b]) ∨ suf.length = 3) :
    ‖∑ ξ : freePos n a b → Bool, sign (η ξ) • (c • fFunc (mkWord n a b g ξ ++ suf))‖ ≤
      Real.sqrt (Fintype.card (freePos n a b → Bool)) := by
  have hpull :
      (∑ ξ : freePos n a b → Bool, sign (η ξ) • (c • fFunc (mkWord n a b g ξ ++ suf))) =
        c • ∑ ξ : freePos n a b → Bool, sign (η ξ) • fFunc (mkWord n a b g ξ ++ suf) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ξ _ => by
      rw [smul_smul, smul_smul, mul_comm]
  rw [hpull]
  refine (norm_smul_le c
    (∑ ξ : freePos n a b → Bool, sign (η ξ) • fFunc (mkWord n a b g ξ ++ suf))).trans ?_
  rw [Real.norm_eq_abs, hc, one_mul]
  let ξ₀ : freePos n a b → Bool := fun _ => false
  refine norm_signed_sum_fFunc_le_sqrt (blockKey (mkWord n a b g ξ₀ ++ suf))
    (fun ξ => mkWord n a b g ξ ++ suf) ?_ ?_ η
  · intro ξ₁ ξ₂ h
    exact mkWord_injective n a b g ((List.append_left_inj suf).mp h)
  · intro ξ
    exact slot_same_block n a b g suf hsuf ξ ξ₀

lemma norm_groupH_le (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (η : (freePos n a b → Bool) → Bool) :
    ‖∑ ξ : freePos n a b → Bool, sign (η ξ) • hQ (mkWord n a b g ξ) a b‖ ≤
      10 * Real.sqrt (Fintype.card (freePos n a b → Bool)) := by
  have hker : ∀ ξ : freePos n a b → Bool,
      MSub ≤ LinearMap.ker ((sign (η ξ) • hFunc (mkWord n a b g ξ) a b : C0Space →L[ℝ] ℝ) :
        C0Space →ₗ[ℝ] ℝ) := by
    intro ξ x hx
    have h1 : zFunc (mkWord n a b g ξ) x = 0 := by
      have := (Submodule.mem_iInf _).mp hx (mkWord n a b g ξ)
      exact this
    have h2 : zFunc (mkWord n a b g ξ ++ [a]) x = 0 := by
      have := (Submodule.mem_iInf _).mp hx (mkWord n a b g ξ ++ [a])
      exact this
    simp [LinearMap.mem_ker, hFunc, h1, h2]
  have hlift_eq :
      (∑ ξ : freePos n a b → Bool, sign (η ξ) • hQ (mkWord n a b g ξ) a b) =
        ∑ ξ : freePos n a b → Bool,
          liftToX (sign (η ξ) • hFunc (mkWord n a b g ξ) a b) (hker ξ) := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    ext y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective MSub y
    change (sign (η ξ) • hQ (mkWord n a b g ξ) a b) (qMk x) =
      liftToX (sign (η ξ) • hFunc (mkWord n a b g ξ) a b) (hker ξ) (qMk x)
    rw [liftToX_apply]
    simp [hQ, hFunc, zQ_qMk]
  rw [hlift_eq]
  refine (norm_sum_lift_le _ hker).trans ?_
  set m := Fintype.card (freePos n a b → Bool)
  have hslot : ∀ (c : ℝ) (hc : |c| = 1) (suf : Word)
      (hsuf : suf.length = 1 ∨ (suf.length = 2 ∧ suf ≠ [a, b]) ∨ suf.length = 3),
      ‖∑ ξ : freePos n a b → Bool, sign (η ξ) • (c • fFunc (mkWord n a b g ξ ++ suf))‖ ≤
        Real.sqrt m := fun c hc suf hsuf => norm_signed_slot_le n a b g η c hc suf hsuf
  have hsplit :
      (∑ ξ : freePos n a b → Bool, sign (η ξ) • hFunc (mkWord n a b g ξ) a b) =
        (∑ ξ, sign (η ξ) • ((1 : ℝ) • fFunc (mkWord n a b g ξ ++ [false])))
        + (∑ ξ, sign (η ξ) • ((-1 : ℝ) • fFunc (mkWord n a b g ξ ++ [true])))
        + (∑ ξ, sign (η ξ) • ((1 : ℝ) • fFunc (mkWord n a b g ξ ++ [!a, false])))
        + (∑ ξ, sign (η ξ) • ((1 : ℝ) • fFunc (mkWord n a b g ξ ++ [!a, true])))
        + (∑ ξ, sign (η ξ) • ((1 : ℝ) • fFunc (mkWord n a b g ξ ++ [a, !b])))
        + (∑ ξ, sign (η ξ) • ((1 : ℝ) • fFunc (mkWord n a b g ξ ++ [a, !b])))
        + (∑ ξ, sign (η ξ) • ((-bitSign b) • fFunc (mkWord n a b g ξ ++ [a, false, false])))
        + (∑ ξ, sign (η ξ) • ((-bitSign b) • fFunc (mkWord n a b g ξ ++ [a, false, true])))
        + (∑ ξ, sign (η ξ) • ((-bitSign b) • fFunc (mkWord n a b g ξ ++ [a, true, false])))
        + (∑ ξ, sign (η ξ) • ((-bitSign b) • fFunc (mkWord n a b g ξ ++ [a, true, true]))) := by
    simp_rw [hFunc_eq_ten_slots, smul_add, Finset.sum_add_distrib, one_smul]
  rw [hsplit]
  have h1 := hslot 1 (by norm_num) [false] (Or.inl rfl)
  have h2 := hslot (-1) (by norm_num) [true] (Or.inl rfl)
  have h3 := hslot 1 (by norm_num) [!a, false] (Or.inr (Or.inl ⟨rfl, by cases a <;> simp⟩))
  have h4 := hslot 1 (by norm_num) [!a, true] (Or.inr (Or.inl ⟨rfl, by cases a <;> simp⟩))
  have h5 := hslot 1 (by norm_num) [a, !b] (Or.inr (Or.inl ⟨rfl, by cases b <;> simp⟩))
  have h6 := hslot 1 (by norm_num) [a, !b] (Or.inr (Or.inl ⟨rfl, by cases b <;> simp⟩))
  have h7 := hslot (-bitSign b) (by rw [abs_neg, abs_bitSign]) [a, false, false] (Or.inr (Or.inr rfl))
  have h8 := hslot (-bitSign b) (by rw [abs_neg, abs_bitSign]) [a, false, true] (Or.inr (Or.inr rfl))
  have h9 := hslot (-bitSign b) (by rw [abs_neg, abs_bitSign]) [a, true, false] (Or.inr (Or.inr rfl))
  have h10 := hslot (-bitSign b) (by rw [abs_neg, abs_bitSign]) [a, true, true] (Or.inr (Or.inr rfl))
  have htri : ∀ (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : C0Space →L[ℝ] ℝ),
      ‖x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉ + x₁₀‖ ≤
        ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ + ‖x₆‖ + ‖x₇‖ + ‖x₈‖ + ‖x₉‖ + ‖x₁₀‖ := by
    intro x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀
    linarith [norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉) x₁₀,
      norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈) x₉,
      norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇) x₈,
      norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) x₇,
      norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆,
      norm_add_le (x₁ + x₂ + x₃ + x₄) x₅,
      norm_add_le (x₁ + x₂ + x₃) x₄,
      norm_add_le (x₁ + x₂) x₃,
      norm_add_le x₁ x₂]
  exact (htri _ _ _ _ _ _ _ _ _ _).trans (by linarith)

noncomputable def FSet (n : ℕ) : Finset XSpace := by
  classical
  exact Finset.univ.biUnion fun a : Bool =>
    Finset.univ.biUnion fun b : Bool =>
      Finset.univ.biUnion fun g : fixedPos n a b → Bool =>
        Finset.univ.image fun η : (freePos n a b → Bool) → Bool => groupVec n a b g η

lemma groupVec_mem_FSet (n : ℕ) (a b : Bool)
    (g : fixedPos n a b → Bool) (η : (freePos n a b → Bool) → Bool) :
    groupVec n a b g η ∈ FSet n := by
  classical
  simp only [FSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨a, b, g, η, rfl⟩

noncomputable def rConst : ℝ := (Real.sqrt (Real.sqrt 2))⁻¹

noncomputable def sScale (n : ℕ) : ℝ := rConst ^ (n / 8)

lemma rConst_pos : 0 < rConst := by
  unfold rConst
  positivity

lemma rConst_lt_one : rConst < 1 := by
  unfold rConst
  have h1 : (1 : ℝ) < Real.sqrt (Real.sqrt 2) := by
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one h2
  exact inv_lt_one_of_one_lt₀ h1

lemma sScale_pos (n : ℕ) : 0 < sScale n := pow_pos rConst_pos _

lemma rConst_sq : rConst ^ 2 = (Real.sqrt 2)⁻¹ := by
  unfold rConst
  rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg 2)]

lemma rConst_pow_four : rConst ^ 4 = (2 : ℝ)⁻¹ := by
  have h : rConst ^ 4 = (rConst ^ 2) ^ 2 := by ring
  rw [h, rConst_sq, inv_pow, Real.sq_sqrt (by norm_num)]

def mkWordEquiv (n : ℕ) (a b : Bool) :
    (fixedPos n a b → Bool) × (freePos n a b → Bool) ≃ { u : Word // u ∈ wordsOfLen n } where
  toFun p := ⟨mkWord n a b p.1 p.2, (mem_wordsOfLen _ _).mpr (mkWord_length n a b p.1 p.2)⟩
  invFun u := (fun i => u.1.getD i.1 false, fun i => u.1.getD i.1 false)
  left_inv p := by
    ext i
    · have hi_lt : (i : ℕ) < n := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1
      have hi_not : (i : ℕ) ∉ freePos n a b := (Finset.mem_filter.mp i.2).2
      change (mkWord n a b p.1 p.2).getD i.1 false = p.1 i
      rw [mkWord_getD n a b p.1 p.2 i.1 hi_lt, dif_neg hi_not]
    · have hi_lt : (i : ℕ) < n := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1
        omega
      change (mkWord n a b p.1 p.2).getD i.1 false = p.2 i
      rw [mkWord_getD n a b p.1 p.2 i.1 hi_lt, dif_pos i.2]
  right_inv u := by
    apply Subtype.ext
    have hu_len : u.1.length = n := (mem_wordsOfLen u.1 n).mp u.2
    refine List.ext_getElem (by rw [mkWord_length, hu_len]) fun i hi _ => ?_
    have hi_lt : i < n := by rwa [mkWord_length] at hi
    have h1 : (mkWord n a b (fun j => u.1.getD j.1 false) (fun j => u.1.getD j.1 false)).getD i false =
        u.1.getD i false := by
      rw [mkWord_getD n a b _ _ i hi_lt]
      split_ifs <;> rfl
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i < u.1.length by omega)] at h1
    simpa using h1

lemma freePos_card_add_one_ge (n : ℕ) (a b : Bool) :
    n / 8 ≤ (freePos n a b).card + 1 := by
  set r := residue (n + 2) a b
  have hr : r < 8 := by
    unfold r residue
    cases a <;> cases b <;> simp <;> omega
  let S := (Finset.range (n / 8 - 1)).image (fun j => 8 * j + r)
  have hsub : S ⊆ freePos n a b := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    simp only [freePos, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · omega
    · show (8 * j + r) % 8 = r
      omega
  have hcard : S.card = n / 8 - 1 := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by omega), Finset.card_range]
  have hle : n / 8 - 1 ≤ (freePos n a b).card := hcard ▸ Finset.card_le_card hsub
  omega

lemma abs_beta_sub_succ_le (n : ℕ) (S : XSpace →L[ℝ] XSpace) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ y ∈ FSet n, ‖S (sScale n • y)‖ ≤ M) :
    |beta n S - beta (n + 1) S| ≤ 10 * Real.sqrt 2 * sScale n * M := by
  rw [beta_sub_beta_succ, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) _))]
  have hpair : ∀ a b : Bool,
      |∑ u ∈ wordsOfLen n, hQ u a b (S (EVec (u ++ [a, b])))| ≤
        (2 : ℝ) ^ n * (10 * Real.sqrt 2 * sScale n * M) := by
    intro a b
    have hrew :
        (∑ u ∈ wordsOfLen n, hQ u a b (S (EVec (u ++ [a, b])))) =
          ∑ g : fixedPos n a b → Bool, ∑ ξ : freePos n a b → Bool,
            hQ (mkWord n a b g ξ) a b (S (EVec (mkWord n a b g ξ ++ [a, b]))) := by
      rw [← Finset.sum_coe_sort (wordsOfLen n)]
      rw [← Equiv.sum_comp (mkWordEquiv n a b)]
      rw [Fintype.sum_prod_type]
      rfl
    rw [hrew]
    set m : ℕ := Fintype.card (freePos n a b → Bool)
    set numG : ℕ := Fintype.card (fixedPos n a b → Bool)
    have hprod_card : numG * m = 2 ^ n := by
      have h1 := Fintype.card_congr (mkWordEquiv n a b)
      rw [Fintype.card_prod, Fintype.card_coe, card_wordsOfLen] at h1
      exact h1
    have hgroup_le : ∀ g : fixedPos n a b → Bool,
        |∑ ξ : freePos n a b → Bool,
            hQ (mkWord n a b g ξ) a b (S (EVec (mkWord n a b g ξ ++ [a, b])))| ≤
          (10 * Real.sqrt m) * ((sScale n)⁻¹ * M) := by
      intro g
      refine abs_sum_le_of_bounds
        (fun ξ => EVec (mkWord n a b g ξ ++ [a, b]))
        (fun ξ => hQ (mkWord n a b g ξ) a b)
        S (by positivity)
        (fun η => norm_groupH_le n a b g η)
        (fun η => ?_)
      have hmem := groupVec_mem_FSet n a b g η
      have hbd := hS _ hmem
      have hspos := sScale_pos n
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hspos] at hbd
      have hmul := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hspos.le)
      rwa [inv_mul_cancel_left₀ (ne_of_gt hspos)] at hmul
    have hsum_le :
        |∑ g : fixedPos n a b → Bool, ∑ ξ : freePos n a b → Bool,
            hQ (mkWord n a b g ξ) a b (S (EVec (mkWord n a b g ξ ++ [a, b])))| ≤
          (numG : ℝ) * ((10 * Real.sqrt m) * ((sScale n)⁻¹ * M)) := by
      calc
        |∑ g, ∑ ξ, hQ (mkWord n a b g ξ) a b (S (EVec (mkWord n a b g ξ ++ [a, b])))|
            ≤ ∑ g, |∑ ξ, hQ (mkWord n a b g ξ) a b (S (EVec (mkWord n a b g ξ ++ [a, b])))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _g : fixedPos n a b → Bool, ((10 * Real.sqrt m) * ((sScale n)⁻¹ * M)) :=
          Finset.sum_le_sum fun g _ => hgroup_le g
        _ = (numG : ℝ) * ((10 * Real.sqrt m) * ((sScale n)⁻¹ * M)) := by
          simp [numG, Finset.sum_const, nsmul_eq_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hm_ge : (2 : ℝ) ^ (n / 8) ≤ 2 * (m : ℝ) := by
      have hm_eq : m = 2 ^ (freePos n a b).card := by
        simp [m, Fintype.card_bool]
      rw [hm_eq]
      have hpow : (2 : ℕ) ^ (n / 8) ≤ 2 ^ ((freePos n a b).card + 1) :=
        Nat.pow_le_pow_right (by norm_num) (freePos_card_add_one_ge n a b)
      have hpow' : (2 : ℝ) ^ (n / 8) ≤ (2 : ℝ) ^ ((freePos n a b).card + 1) := by
        exact_mod_cast hpow
      rw [pow_succ'] at hpow'
      simpa using hpow'
    have hinv_sqrt_m : (Real.sqrt m)⁻¹ ≤ Real.sqrt 2 * (sScale n) ^ 2 := by
      have hsq_eq : (Real.sqrt 2 * (sScale n) ^ 2) ^ 2 = 2 * ((2 : ℝ) ^ (n / 8))⁻¹ := by
        have h4 : ((sScale n) ^ 2) ^ 2 = ((2 : ℝ) ^ (n / 8))⁻¹ := by
          unfold sScale
          rw [← pow_mul, ← pow_mul, mul_comm (n / 8), pow_mul, rConst_pow_four, inv_pow]
        rw [mul_pow, Real.sq_sqrt (by norm_num), h4]
      have hsq_le : ((Real.sqrt m)⁻¹) ^ 2 ≤ (Real.sqrt 2 * (sScale n) ^ 2) ^ 2 := by
        rw [hsq_eq, inv_pow, Real.sq_sqrt hm_pos.le]
        rw [inv_le_iff_one_le_mul₀ hm_pos]
        have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (n / 8) := pow_pos (by norm_num) _
        have hmul := mul_le_mul_of_nonneg_left hm_ge (inv_nonneg.mpr h2pow_pos.le)
        rw [inv_mul_cancel₀ (ne_of_gt h2pow_pos)] at hmul
        linarith
      have hnonneg1 : 0 ≤ (Real.sqrt m)⁻¹ := inv_nonneg.mpr hsqrt_m_pos.le
      have hnonneg2 : 0 ≤ Real.sqrt 2 * (sScale n) ^ 2 := by positivity
      calc
        (Real.sqrt m)⁻¹ = Real.sqrt (((Real.sqrt m)⁻¹) ^ 2) := (Real.sqrt_sq hnonneg1).symm
        _ ≤ Real.sqrt ((Real.sqrt 2 * (sScale n) ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt 2 * (sScale n) ^ 2 := Real.sqrt_sq hnonneg2
    have hnumG_sqrt : (numG : ℝ) * Real.sqrt m = (2 : ℝ) ^ n * (Real.sqrt m)⁻¹ := by
      have hprod_real : (numG : ℝ) * (m : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hprod_card
      have hmsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      calc
        (numG : ℝ) * Real.sqrt m
            = (numG : ℝ) * (Real.sqrt m * Real.sqrt m) * (Real.sqrt m)⁻¹ := by
          field_simp [ne_of_gt hsqrt_m_pos]
        _ = ((numG : ℝ) * (m : ℝ)) * (Real.sqrt m)⁻¹ := by rw [hmsq]
        _ = (2 : ℝ) ^ n * (Real.sqrt m)⁻¹ := by rw [hprod_real]
    have hbound2 :
        (numG : ℝ) * ((10 * Real.sqrt m) * ((sScale n)⁻¹ * M)) ≤
          (2 : ℝ) ^ n * (10 * Real.sqrt 2 * sScale n * M) := by
      have hrew2 :
          (numG : ℝ) * ((10 * Real.sqrt m) * ((sScale n)⁻¹ * M)) =
            ((2 : ℝ) ^ n * (10 * ((sScale n)⁻¹ * M))) * (Real.sqrt m)⁻¹ := by
        calc
          (numG : ℝ) * ((10 * Real.sqrt m) * ((sScale n)⁻¹ * M))
              = ((numG : ℝ) * Real.sqrt m) * (10 * ((sScale n)⁻¹ * M)) := by ring
          _ = ((2 : ℝ) ^ n * (Real.sqrt m)⁻¹) * (10 * ((sScale n)⁻¹ * M)) := by rw [hnumG_sqrt]
          _ = ((2 : ℝ) ^ n * (10 * ((sScale n)⁻¹ * M))) * (Real.sqrt m)⁻¹ := by ring
      rw [hrew2]
      have hcoeff_nonneg : 0 ≤ (2 : ℝ) ^ n * (10 * ((sScale n)⁻¹ * M)) := by
        have := (sScale_pos n).le
        positivity
      calc
        ((2 : ℝ) ^ n * (10 * ((sScale n)⁻¹ * M))) * (Real.sqrt m)⁻¹
            ≤ ((2 : ℝ) ^ n * (10 * ((sScale n)⁻¹ * M))) * (Real.sqrt 2 * (sScale n) ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_sqrt_m hcoeff_nonneg
        _ = (2 : ℝ) ^ n * (10 * Real.sqrt 2 * ((sScale n)⁻¹ * (sScale n) ^ 2) * M) := by ring
        _ = (2 : ℝ) ^ n * (10 * Real.sqrt 2 * sScale n * M) := by
          have hsne : sScale n ≠ 0 := ne_of_gt (sScale_pos n)
          have : (sScale n)⁻¹ * (sScale n) ^ 2 = sScale n := by field_simp [hsne]
          rw [this]
    exact hsum_le.trans hbound2
  have hsum_all :
      |∑ u ∈ wordsOfLen n, ∑ a : Bool, ∑ b : Bool, hQ u a b (S (EVec (u ++ [a, b])))| ≤
        (2 : ℝ) ^ (n + 2) * (10 * Real.sqrt 2 * sScale n * M) := by
    have hswap :
        (∑ u ∈ wordsOfLen n, ∑ a : Bool, ∑ b : Bool, hQ u a b (S (EVec (u ++ [a, b])))) =
          ∑ a : Bool, ∑ b : Bool, ∑ u ∈ wordsOfLen n, hQ u a b (S (EVec (u ++ [a, b]))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hswap]
    calc
      |∑ a : Bool, ∑ b : Bool, ∑ u ∈ wordsOfLen n, hQ u a b (S (EVec (u ++ [a, b])))|
          ≤ ∑ a : Bool, |∑ b : Bool, ∑ u ∈ wordsOfLen n, hQ u a b (S (EVec (u ++ [a, b])))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Bool, ∑ b : Bool, |∑ u ∈ wordsOfLen n, hQ u a b (S (EVec (u ++ [a, b])))| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Bool, ∑ _b : Bool, (2 : ℝ) ^ n * (10 * Real.sqrt 2 * sScale n * M) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpair a b
      _ = (2 : ℝ) ^ (n + 2) * (10 * Real.sqrt 2 * sScale n * M) := by
        simp [pow_add]
        ring
  calc
    ((2 : ℝ) ^ (n + 2))⁻¹ *
        |∑ u ∈ wordsOfLen n, ∑ a : Bool, ∑ b : Bool, hQ u a b (S (EVec (u ++ [a, b])))|
        ≤ ((2 : ℝ) ^ (n + 2))⁻¹ * ((2 : ℝ) ^ (n + 2) * (10 * Real.sqrt 2 * sScale n * M)) :=
      mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
    _ = 10 * Real.sqrt 2 * sScale n * M :=
      inv_mul_cancel_left₀ (ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) _)) _

/-! ### 7. Explicit compact obstruction `K` and final contradiction (§4) -/

noncomputable def KSet : Set XSpace :=
  {0, xVec []} ∪ ⋃ n : ℕ, (fun y => sScale n • y) '' (FSet n : Set XSpace)

lemma norm_le_one_of_mem_FSet (n : ℕ) {y : XSpace} (hy : y ∈ FSet n) : ‖y‖ ≤ 1 := by
  classical
  simp only [FSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hy
  rcases hy with ⟨a, b, g, η, rfl⟩
  exact norm_groupVec_le_one n a b g η

lemma sScale_tendsto_zero : Filter.Tendsto sScale Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun k : ℕ => rConst ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one rConst_pos.le rConst_lt_one
  have hdiv : Filter.Tendsto (fun n : ℕ => n / 8) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro k
    exact ⟨8 * k, fun n hn => by omega⟩
  exact hpow.comp hdiv

lemma isCompact_KSet : IsCompact KSet := by
  let A : ℕ → Set XSpace := fun n => (fun y => sScale n • y) '' (FSet n : Set XSpace)
  have hK_eq : KSet = {xVec []} ∪ ({0} ∪ ⋃ n : ℕ, A n) := by
    unfold KSet
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, A]
    tauto
  rw [hK_eq]
  refine isCompact_singleton.union ?_
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcover
  have h0_mem : (0 : XSpace) ∈ ⋃ i : ι, U i :=
    hcover (Or.inl rfl)
  rcases Set.mem_iUnion.mp h0_mem with ⟨i₀, hi₀⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU i₀) 0 hi₀
  have htend := Metric.tendsto_atTop.mp sScale_tendsto_zero ε hε
  obtain ⟨N, hN⟩ := htend
  have hfin_compact : IsCompact (⋃ n ∈ Finset.range N, A n) := by
    refine (Finset.range N).isCompact_biUnion fun n _ => ?_
    exact ((FSet n).finite_toSet.image _).isCompact
  have hfin_cover : (⋃ n ∈ Finset.range N, A n) ⊆ ⋃ i : ι, U i := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨n, _, hxn⟩
    exact hcover (Or.inr (Set.mem_iUnion.mpr ⟨n, hxn⟩))
  obtain ⟨t, ht⟩ := hfin_compact.elim_finite_subcover U hU hfin_cover
  classical
  refine ⟨insert i₀ t, ?_⟩
  intro x hx
  rcases hx with rfl | huni
  · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hi₀⟩
  · rcases Set.mem_iUnion.mp huni with ⟨n, hxn⟩
    by_cases hn : n < N
    · have hxfin : x ∈ ⋃ m ∈ Finset.range N, A m :=
        Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, hxn⟩
      rcases Set.mem_iUnion₂.mp (ht hxfin) with ⟨i, hit, hxi⟩
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit, hxi⟩
    · have hge : N ≤ n := Nat.le_of_not_lt hn
      rcases hxn with ⟨y, hyF, rfl⟩
      have hs_lt : sScale n < ε := by
        have h1 := hN n hge
        simpa [Real.dist_eq, sub_zero, abs_of_pos (sScale_pos n)] using h1
      have hnorm : ‖sScale n • y‖ < ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sScale_pos n)]
        have hy1 : ‖y‖ ≤ 1 := norm_le_one_of_mem_FSet n hyF
        have hmul : sScale n * ‖y‖ ≤ sScale n * 1 :=
          mul_le_mul_of_nonneg_left hy1 (sScale_pos n).le
        linarith
      have hmem_ball : sScale n • y ∈ Metric.ball (0 : XSpace) ε := by
        simpa [Metric.mem_ball, dist_zero_right] using hnorm
      exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hball hmem_ball⟩

noncomputable def CConst : ℝ := 6 + 80 * Real.sqrt 2 / (1 - rConst)

lemma CConst_pos : 0 < CConst := by
  unfold CConst
  have h1 : 0 < 1 - rConst := sub_pos.mpr rConst_lt_one
  positivity

lemma sum_sScale_eight_mul (N : ℕ) :
    ∑ n ∈ Finset.range (8 * N), sScale n = 8 * ∑ k ∈ Finset.range N, rConst ^ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.range (8 * (N + 1)) = Finset.range (8 * N) ∪
        (Finset.range 8).image (fun j => 8 * N + j) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hm
        by_cases hlt : m < 8 * N
        · exact Or.inl hlt
        · right
          refine ⟨m - 8 * N, by omega, by omega⟩
      · rintro (hlt | ⟨j, hj, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range (8 * N))
        ((Finset.range 8).image (fun j => 8 * N + j)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_range] at hm1
      rcases Finset.mem_image.mp hm2 with ⟨j, _, rfl⟩
      omega
    rw [hsplit, Finset.sum_union hdisj, ih,
      Finset.sum_image (fun j₁ _ j₂ _ h => by omega)]
    have hblk : ∀ j ∈ Finset.range 8, sScale (8 * N + j) = rConst ^ N := by
      intro j hj
      rw [Finset.mem_range] at hj
      unfold sScale
      have : (8 * N + j) / 8 = N := by omega
      rw [this]
    rw [Finset.sum_congr rfl hblk, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_succ]
    ring

lemma sum_sScale_le (N : ℕ) : ∑ n ∈ Finset.range N, sScale n ≤ 8 / (1 - rConst) := by
  have hsub : Finset.range N ⊆ Finset.range (8 * N) :=
    Finset.range_mono (by omega)
  have hle1 : ∑ n ∈ Finset.range N, sScale n ≤ ∑ n ∈ Finset.range (8 * N), sScale n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => (sScale_pos n).le)
  rw [sum_sScale_eight_mul] at hle1
  have hgeom : ∑ k ∈ Finset.range N, rConst ^ k = (1 - rConst ^ N) / (1 - rConst) := by
    have h1 := geom_sum_eq (ne_of_lt rConst_lt_one) N
    have hne : rConst - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt rConst_lt_one)
    have hne2 : 1 - rConst ≠ 0 := sub_ne_zero.mpr (ne_of_gt rConst_lt_one)
    rw [h1]
    field_simp [hne, hne2]
    ring
  have hdenom : 0 < 1 - rConst := sub_pos.mpr rConst_lt_one
  have hgeom_le : ∑ k ∈ Finset.range N, rConst ^ k ≤ 1 / (1 - rConst) := by
    rw [hgeom]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg rConst_pos.le N]) hdenom.le
  calc
    ∑ n ∈ Finset.range N, sScale n ≤ 8 * ∑ k ∈ Finset.range N, rConst ^ k := hle1
    _ ≤ 8 * (1 / (1 - rConst)) := mul_le_mul_of_nonneg_left hgeom_le (by norm_num)
    _ = 8 / (1 - rConst) := by ring

lemma abs_beta_le_const_mul (S : XSpace →L[ℝ] XSpace) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ y ∈ KSet, ‖S y‖ ≤ M) (N : ℕ) :
    |beta N S| ≤ CConst * M := by
  have hbeta0 : |beta 0 S| ≤ 6 * M := by
    have h0 : beta 0 S = zQ [] (S (xVec [])) := by
      simp [beta, wordsOfLen]
    rw [h0]
    have hxmem : xVec [] ∈ KSet := Or.inl (by simp)
    calc
      |zQ [] (S (xVec []))| ≤ ‖zQ []‖ * ‖S (xVec [])‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (zQ []) (S (xVec []))
      _ ≤ 6 * M := mul_le_mul (norm_zQ_le []) (hS _ hxmem) (norm_nonneg _) (by norm_num)
  have hteles : beta 0 S - beta N S = ∑ n ∈ Finset.range N, (beta n S - beta (n + 1) S) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  have hdiff : |beta N S| ≤ |beta 0 S| + ∑ n ∈ Finset.range N, |beta n S - beta (n + 1) S| := by
    have heq : beta N S = beta 0 S - (beta 0 S - beta N S) := by ring
    calc
      |beta N S| = |beta 0 S - (beta 0 S - beta N S)| := by rw [← heq]
      _ ≤ |beta 0 S| + |beta 0 S - beta N S| := abs_sub _ _
      _ = |beta 0 S| + |∑ n ∈ Finset.range N, (beta n S - beta (n + 1) S)| := by rw [hteles]
      _ ≤ |beta 0 S| + ∑ n ∈ Finset.range N, |beta n S - beta (n + 1) S| :=
        add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
  have hstep : ∀ n ∈ Finset.range N,
      |beta n S - beta (n + 1) S| ≤ 10 * Real.sqrt 2 * sScale n * M := by
    intro n _
    refine abs_beta_sub_succ_le n S hM fun y hy => ?_
    exact hS _ (Or.inr (Set.mem_iUnion.mpr ⟨n, ⟨y, hy, rfl⟩⟩))
  have hsum_step : ∑ n ∈ Finset.range N, |beta n S - beta (n + 1) S| ≤
      (80 * Real.sqrt 2 / (1 - rConst)) * M := by
    calc
      ∑ n ∈ Finset.range N, |beta n S - beta (n + 1) S|
          ≤ ∑ n ∈ Finset.range N, (10 * Real.sqrt 2 * sScale n * M) :=
        Finset.sum_le_sum hstep
      _ = (10 * Real.sqrt 2 * M) * ∑ n ∈ Finset.range N, sScale n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ (10 * Real.sqrt 2 * M) * (8 / (1 - rConst)) :=
        mul_le_mul_of_nonneg_left (sum_sScale_le N) (by positivity)
      _ = (80 * Real.sqrt 2 / (1 - rConst)) * M := by ring
  unfold CConst
  linarith

theorem not_hasApproximationProperty_XSpace :
    ¬ OMA.S_mo_212566.HasApproximationProperty XSpace := by
  intro hAP
  have hε : 0 < (2 * CConst)⁻¹ := inv_pos.mpr (by linarith [CConst_pos])
  obtain ⟨T, hT_fd, hT_approx⟩ := hAP KSet isCompact_KSet (2 * CConst)⁻¹ hε
  let S : XSpace →L[ℝ] XSpace := ContinuousLinearMap.id ℝ XSpace - T
  have hS_bound : ∀ y ∈ KSet, ‖S y‖ ≤ (2 * CConst)⁻¹ := by
    intro y hy
    have h1 : ‖S y‖ = ‖T y - y‖ := by
      change ‖y - T y‖ = ‖T y - y‖
      rw [norm_sub_rev]
    rw [h1]
    exact (hT_approx y hy).le
  have hbeta_S : ∀ N : ℕ, |beta N S| ≤ 1 / 2 := by
    intro N
    have h1 := abs_beta_le_const_mul S hε.le hS_bound N
    have hCne : CConst ≠ 0 := ne_of_gt CConst_pos
    have h2 : CConst * (2 * CConst)⁻¹ = 1 / 2 := by
      field_simp [hCne]
    linarith
  have hbeta_eq : ∀ N : ℕ, beta N S = 1 - beta N T := by
    intro N
    have hsub : beta N S = beta N (ContinuousLinearMap.id ℝ XSpace) - beta N T := by
      unfold beta
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      change zQ u (xVec u - T (xVec u)) = zQ u (xVec u) - zQ u (T (xVec u))
      rw [map_sub]
    rw [hsub, beta_id N]
  have htend : Filter.Tendsto (fun N => |beta N S|) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun N => 1 - beta N T) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (beta_tendsto_zero T hT_fd)
    simp only [sub_zero] at h1
    have h2 : Filter.Tendsto (fun N => |1 - beta N T|) Filter.atTop (nhds |1|) :=
      h1.abs
    simpa [hbeta_eq] using h2
  have hle : (1 : ℝ) ≤ 1 / 2 :=
    le_of_tendsto' htend hbeta_S
  linarith

end MO212566

section
open scoped ZeroAtInfty

theorem OMA.solution : type_of% @OMA.S_mo_212566.main :=
  ⟨MO212566.MSub, MO212566.isClosed_MSub, MO212566.not_hasApproximationProperty_XSpace⟩


end
