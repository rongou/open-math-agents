import OMAStatements.S_mo_393617
import Mathlib

open Finset
namespace OMA.Aux183

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Flat := AffineSubspace ℝ Point

def pt (x y z : ℝ) : Point := !₂[x, y, z]

theorem pt0 (x y z : ℝ) : pt x y z 0 = x := rfl
theorem pt1 (x y z : ℝ) : pt x y z 1 = y := rfl
theorem pt2 (x y z : ℝ) : pt x y z 2 = z := rfl

theorem pt_eta (p : Point) : p = pt (p 0) (p 1) (p 2) := by
  ext i; fin_cases i <;> rfl

theorem pt_sub (x y z x' y' z' : ℝ) : pt x y z - pt x' y' z' = pt (x - x') (y - y') (z - z') := by
  ext i; fin_cases i <;> rfl

theorem pt_smul (t x y z : ℝ) : t • pt x y z = pt (t * x) (t * y) (t * z) := by
  ext i; fin_cases i <;> rfl

theorem pt_add (x y z x' y' z' : ℝ) : pt x y z + pt x' y' z' = pt (x + x') (y + y') (z + z') := by
  ext i; fin_cases i <;> rfl

theorem pt_inj {x y z x' y' z' : ℝ} (h : pt x y z = pt x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [pt0] using congrArg (fun p : Point => p 0) h
  · simpa [pt1] using congrArg (fun p : Point => p 1) h
  · simpa [pt2] using congrArg (fun p : Point => p 2) h

noncomputable def lineOf (al be A B C : ℝ) : Flat :=
  AffineSubspace.mk' (pt 0 be (B * be + C)) (ℝ ∙ pt 1 al (A + B * al))

noncomputable def planeOf (A B C : ℝ) : Flat :=
  AffineSubspace.mk' (pt 0 0 C) (Submodule.span ℝ {pt 1 0 A, pt 0 1 B})

theorem mem_lineOf (al be A B C : ℝ) (p : Point) :
    p ∈ lineOf al be A B C ↔ p 1 = al * p 0 + be ∧ p 2 = A * p 0 + B * p 1 + C := by
  unfold lineOf
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    rw [pt_eta p, pt_sub, pt_smul] at ht
    obtain ⟨h0, h1, h2⟩ := pt_inj ht
    have ht0 : t = p 0 := by linarith
    rw [ht0] at h1 h2
    have e1 : p 1 = al * p 0 + be := by linarith
    refine ⟨e1, ?_⟩
    rw [e1]; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨p 0, ?_⟩
    rw [pt_smul]; conv_rhs => rw [pt_eta p, pt_sub]
    congr 1 <;> [ring; (rw [h1]; ring); (rw [h2, h1]; ring)]

theorem mem_planeOf (A B C : ℝ) (p : Point) :
    p ∈ planeOf A B C ↔ p 2 = A * p 0 + B * p 1 + C := by
  unfold planeOf
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, hab⟩
    rw [pt_eta p, pt_sub, pt_smul, pt_smul, pt_add] at hab
    obtain ⟨h0, h1, h2⟩ := pt_inj hab
    have ha : a = p 0 := by linarith
    have hb : b = p 1 := by linarith
    rw [ha, hb] at h2; linarith
  · intro h
    refine ⟨p 0, p 1, ?_⟩
    rw [pt_smul, pt_smul, pt_add]; conv_rhs => rw [pt_eta p, pt_sub]
    congr 1 <;> [ring; ring; (rw [h]; ring)]

theorem finrank_lineOf (al be A B C : ℝ) :
    Module.finrank ℝ (lineOf al be A B C).direction = 1 := by
  unfold lineOf
  rw [AffineSubspace.direction_mk']
  apply finrank_span_singleton
  intro h
  have := congrArg (fun p : Point => p 0) h
  simp [pt0] at this

theorem finrank_planeOf (A B C : ℝ) :
    Module.finrank ℝ (planeOf A B C).direction = 2 := by
  unfold planeOf
  rw [AffineSubspace.direction_mk']
  have hli : LinearIndependent ℝ ![pt 1 0 A, pt 0 1 B] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [pt_smul, pt_smul, pt_add] at hst
    have h0 : (0 : Point) = pt 0 0 0 := by ext i; fin_cases i <;> rfl
    rw [h0] at hst
    obtain ⟨a, b, _⟩ := pt_inj hst
    constructor <;> linarith
  have := finrank_span_eq_card hli
  rw [show ({pt 1 0 A, pt 0 1 B} : Set Point) = Set.range ![pt 1 0 A, pt 0 1 B] by
    ext x; simp [or_comm]]
  simpa using this

theorem digbound (B : ℤ) (hB : 1 ≤ B) : ∀ (N : ℕ) (d : Fin N → ℤ), (∀ i, 2 * |d i| ≤ B - 1) →
    2 * |∑ i, d i * B ^ (i : ℕ)| < B ^ N := by
  intro N
  induction N with
  | zero => intro d _; simp
  | succ N ih =>
    intro d hd
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => d i.castSucc) (fun i => hd _)
    simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
    have h2 := hd (Fin.last N)
    have hp : 0 < B ^ N := pow_pos (by omega) N
    calc 2 * |∑ i : Fin N, d i.castSucc * B ^ (i : ℕ) + d (Fin.last N) * B ^ N|
        ≤ 2 * |∑ i : Fin N, d i.castSucc * B ^ (i : ℕ)| + 2 * |d (Fin.last N)| * B ^ N := by
          have h3 := abs_add_le (∑ i : Fin N, d i.castSucc * B ^ (i : ℕ)) (d (Fin.last N) * B ^ N)
          rw [abs_mul, abs_of_pos hp] at h3
          linarith
      _ < B ^ N + (B - 1) * B ^ N := by nlinarith
      _ = B ^ (N + 1) := by ring

theorem radix (B : ℤ) (hB : 1 ≤ B) : ∀ (N : ℕ) (d : Fin N → ℤ), (∀ i, 2 * |d i| ≤ B - 1) →
    ∑ i, d i * B ^ (i : ℕ) = 0 → ∀ i, d i = 0 := by
  intro N
  induction N with
  | zero => intro d _ _ i; exact i.elim0
  | succ N ih =>
    intro d hd hs
    rw [Fin.sum_univ_castSucc] at hs
    have h1 := digbound B hB N (fun i => d i.castSucc) (fun i => hd _)
    simp only [Fin.val_castSucc, Fin.val_last] at h1 hs
    have hp : 0 < B ^ N := pow_pos (by omega) N
    have hl : d (Fin.last N) = 0 := by
      have he : ∑ i : Fin N, d i.castSucc * B ^ (i : ℕ) = - (d (Fin.last N) * B ^ N) := by linarith
      rw [he, abs_neg, abs_mul, abs_of_pos hp] at h1
      have : |d (Fin.last N)| < 1 := by nlinarith
      have := abs_nonneg (d (Fin.last N))
      have : |d (Fin.last N)| = 0 := by omega
      simpa using this
    rw [hl, zero_mul, add_zero] at hs
    have ih' := ih (fun i => d i.castSucc) (fun i => hd _) hs
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hl
    · exact ih' j
abbrev BL := Fin 4 → Fin 4
abbrev KK := BL → Fin 4

def al (m : BL) : ℤ := ∑ i, (m i : ℤ) * 20 ^ (i : ℕ)
def be (m : BL) : ℤ := -∑ i, (m i : ℤ) * 20 ^ (i : ℕ) * (i : ℤ)

theorem al_bd (m : BL) : 0 ≤ al m ∧ al m ≤ 25263 := by
  have h0 := (m 0).isLt; have h1 := (m 1).isLt; have h2 := (m 2).isLt; have h3 := (m 3).isLt
  simp only [al, Fin.sum_univ_four]
  norm_num
  omega

theorem al_inj {m m' : BL} (h : al m = al m') : m = m' := by
  have hr := radix 20 (by norm_num) 4 (fun i => (m i : ℤ) - m' i) (by
    intro i; have := (m i).isLt; have := (m' i).isLt
    have : |((m i : ℕ) : ℤ) - ((m' i : ℕ) : ℤ)| ≤ 3 := abs_le.mpr ⟨by omega, by omega⟩
    linarith) (by
    have : al m - al m' = 0 := by rw [h]; ring
    rw [← this]; simp only [al, ← Finset.sum_sub_distrib, sub_mul])
  funext i; apply Fin.ext; have := hr i; omega

def gv (m : BL) (j : Fin 4) : ℤ := al m * (j : ℤ) + be m

theorem gv_eq (m : BL) (j : Fin 4) : gv m j = ∑ i, (m i : ℤ) * ((j : ℤ) - i) * 20 ^ (i : ℕ) := by
  simp only [gv, al, be, Fin.sum_univ_four]; ring

theorem gv_agree {m m' : BL} {j : Fin 4} (h : gv m j = gv m' j) : ∀ i, i ≠ j → m i = m' i := by
  have hr := radix 20 (by norm_num) 4 (fun i => ((m i : ℤ) - m' i) * ((j : ℤ) - i)) (by
    intro i; have := (m i).isLt; have := (m' i).isLt; have := i.isLt; have := j.isLt
    have h1 : |((m i : ℕ) : ℤ) - ((m' i : ℕ) : ℤ)| ≤ 3 := abs_le.mpr ⟨by omega, by omega⟩
    have h2 : |((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)| ≤ 3 := abs_le.mpr ⟨by omega, by omega⟩
    rw [abs_mul]
    have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    linarith) (by
    have : gv m j - gv m' j = 0 := by rw [h]; ring
    rw [← this, gv_eq, gv_eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring)
  intro i hij
  have := hr i
  rcases mul_eq_zero.mp this with h1 | h1
  · apply Fin.ext; omega
  · exact absurd (Fin.ext (by omega)) hij

theorem gv_update (m : BL) (j t : Fin 4) : gv (Function.update m j t) j = gv m j := by
  rw [gv_eq, gv_eq]
  apply Finset.sum_congr rfl; intro i _
  by_cases hij : i = j
  · subst hij; ring
  · rw [Function.update_of_ne hij]

noncomputable def eqv : BL ≃ Fin (Fintype.card BL) := Fintype.equivFin BL
noncomputable def sc (μ : BL) : ℤ := (10 ^ 6) ^ ((eqv μ : ℕ))

theorem radix2 (f : BL → ℤ) (hf : ∀ μ, 2 * |f μ| ≤ 10 ^ 6 - 1) (h : ∑ μ, f μ * sc μ = 0) :
    ∀ μ, f μ = 0 := by
  have hr := radix (10 ^ 6) (by norm_num) (Fintype.card BL) (fun i => f (eqv.symm i))
    (fun i => hf _) (by
      rw [← h, ← Equiv.sum_comp eqv.symm]
      apply Finset.sum_congr rfl; intro i _; simp [sc])
  intro μ; have := hr (eqv μ); simpa using this

noncomputable def Bk (k : KK) : ℤ := ∑ μ, (k μ : ℤ) * sc μ
noncomputable def Ak (k : KK) : ℤ := -∑ μ, (k μ : ℤ) * sc μ * al μ
noncomputable def Ck (k : KK) : ℤ := -∑ μ, (k μ : ℤ) * sc μ * be μ

theorem slope_eq (k : KK) (c : ℤ) : Ak k + Bk k * c = ∑ μ, (k μ : ℤ) * sc μ * (c - al μ) := by
  rw [show (∑ μ, (k μ : ℤ) * sc μ * (c - al μ)) = (∑ μ, (k μ : ℤ) * sc μ) * c - ∑ μ, (k μ : ℤ) * sc μ * al μ from by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro x _; ring]
  simp only [Ak, Bk]; ring

theorem icpt_eq (k : KK) (c : ℤ) : Bk k * c + Ck k = ∑ μ, (k μ : ℤ) * sc μ * (c - be μ) := by
  rw [show (∑ μ, (k μ : ℤ) * sc μ * (c - be μ)) = (∑ μ, (k μ : ℤ) * sc μ) * c - ∑ μ, (k μ : ℤ) * sc μ * be μ from by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro x _; ring]
  simp only [Ck, Bk]; ring

theorem Bk_inj {k k' : KK} (h : Bk k = Bk k') : k = k' := by
  have hr := radix2 (fun μ => (k μ : ℤ) - k' μ) (by
    intro μ; have := (k μ).isLt; have := (k' μ).isLt
    have : |((k μ : ℕ) : ℤ) - ((k' μ : ℕ) : ℤ)| ≤ 3 := abs_le.mpr ⟨by omega, by omega⟩
    linarith) (by
    have : Bk k - Bk k' = 0 := by rw [h]; ring
    rw [← this]; simp only [Bk, ← Finset.sum_sub_distrib, sub_mul])
  funext μ; apply Fin.ext; have := hr μ; omega

theorem slope_agree {k k' : KK} {l : BL} (h : Ak k + Bk k * al l = Ak k' + Bk k' * al l) :
    ∀ μ, μ ≠ l → k μ = k' μ := by
  have hr := radix2 (fun μ => ((k μ : ℤ) - k' μ) * (al l - al μ)) (by
    intro μ; have := (k μ).isLt; have := (k' μ).isLt
    have h1 : |((k μ : ℕ) : ℤ) - ((k' μ : ℕ) : ℤ)| ≤ 3 := abs_le.mpr ⟨by omega, by omega⟩
    have a1 := al_bd l; have a2 := al_bd μ
    have h2 : |al l - al μ| ≤ 25263 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul]
    have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    linarith) (by
    have : (Ak k + Bk k * al l) - (Ak k' + Bk k' * al l) = 0 := by rw [h]; ring
    rw [← this, slope_eq, slope_eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring)
  intro μ hμ
  have := hr μ
  rcases mul_eq_zero.mp this with h1 | h1
  · apply Fin.ext; omega
  · exact absurd (al_inj (by linarith)).symm hμ

theorem agree_line {k k' : KK} {l : BL} (h : ∀ μ, μ ≠ l → k μ = k' μ) :
    Ak k + Bk k * al l = Ak k' + Bk k' * al l ∧ Bk k * be l + Ck k = Bk k' * be l + Ck k' := by
  constructor
  · rw [slope_eq, slope_eq]; apply Finset.sum_congr rfl; intro μ _
    by_cases hμ : μ = l
    · subst hμ; ring
    · rw [h μ hμ]
  · rw [icpt_eq, icpt_eq]; apply Finset.sum_congr rfl; intro μ _
    by_cases hμ : μ = l
    · subst hμ; ring
    · rw [h μ hμ]

theorem lineOf_congr {al be A B C A' B' C' : ℝ} (h1 : A + B * al = A' + B' * al)
    (h2 : B * be + C = B' * be + C') : lineOf al be A B C = lineOf al be A' B' C' := by
  unfold lineOf; rw [h1, h2]

noncomputable def Fz (k : KK) (x y : ℝ) : ℝ := (Ak k : ℝ) * x + (Bk k : ℝ) * y + (Ck k : ℝ)
noncomputable def LL (l : BL) (k : KK) : Flat := lineOf (al l) (be l) (Ak k) (Bk k) (Ck k)
noncomputable def Pl (k : KK) : Flat := planeOf (Ak k) (Bk k) (Ck k)
noncomputable def PP (j : Fin 4) (m : BL) (k : KK) : Point :=
  pt ((j : ℕ) : ℝ) (gv m j : ℝ) (Fz k ((j : ℕ) : ℝ) (gv m j : ℝ))

theorem memL (l : BL) (k : KK) (p : Point) :
    p ∈ LL l k ↔ p 1 = (al l : ℝ) * p 0 + be l ∧ p 2 = Fz k (p 0) (p 1) := by
  rw [LL, mem_lineOf]; rfl

theorem memPl (k : KK) (p : Point) : p ∈ Pl k ↔ p 2 = Fz k (p 0) (p 1) := by
  rw [Pl, mem_planeOf]; rfl

theorem gv_cast (m : BL) (j : Fin 4) : (gv m j : ℝ) = (al m : ℝ) * ((j : ℕ) : ℝ) + be m := by
  simp [gv]

theorem le_Pl {l : BL} {k k' : KK} (h : LL l k ≤ Pl k') :
    (Ak k : ℝ) + Bk k * al l = Ak k' + Bk k' * al l ∧ (Bk k : ℝ) * be l + Ck k = Bk k' * be l + Ck k' := by
  have h0 : pt 0 (be l) (Fz k 0 (be l)) ∈ LL l k := by
    rw [memL]; simp [pt0, pt1, pt2]
  have h1 : pt 1 (al l + be l) (Fz k 1 (al l + be l)) ∈ LL l k := by
    rw [memL]; simp [pt0, pt1, pt2]
  have e0 := (memPl _ _).1 (h h0); have e1 := (memPl _ _).1 (h h1)
  simp only [pt0, pt1, pt2, Fz] at e0 e1
  constructor <;> linarith

theorem le_Pl_of {l : BL} {k k' : KK} (h : ∀ μ, μ ≠ l → k μ = k' μ) : LL l k ≤ Pl k' := by
  obtain ⟨h1, h2⟩ := agree_line h
  have r1 : (Ak k : ℝ) + Bk k * al l = Ak k' + Bk k' * al l := by exact_mod_cast h1
  have r2 : (Bk k : ℝ) * be l + Ck k = Bk k' * be l + Ck k' := by exact_mod_cast h2
  intro p hp
  rw [memL] at hp; rw [memPl]
  obtain ⟨a, b⟩ := hp
  rw [b, a]; simp only [Fz]
  linear_combination (p 0) * r1 + r2

theorem LL_le_Pl (l : BL) (k : KK) : LL l k ≤ Pl k := le_Pl_of (fun _ _ => rfl)

theorem Pl_inj {k k' : KK} (h : Pl k = Pl k') : k = k' := by
  have a0 : pt 0 0 (Fz k 0 0) ∈ Pl k := by rw [memPl]; simp [pt0, pt1, pt2]
  have a1 : pt 0 1 (Fz k 0 1) ∈ Pl k := by rw [memPl]; simp [pt0, pt1, pt2]
  rw [h, memPl] at a0 a1
  simp only [pt0, pt1, pt2, Fz] at a0 a1
  apply Bk_inj
  have : (Bk k : ℝ) = Bk k' := by linarith
  exact_mod_cast this

theorem LL_al {l l' : BL} {k k' : KK} (h : LL l k = LL l' k') : l = l' := by
  have a0 : pt 0 (be l) (Fz k 0 (be l)) ∈ LL l k := by rw [memL]; simp [pt0, pt1, pt2]
  have a1 : pt 1 (al l + be l) (Fz k 1 (al l + be l)) ∈ LL l k := by rw [memL]; simp [pt0, pt1, pt2]
  rw [h, memL] at a0 a1
  simp only [pt0, pt1, pt2] at a0 a1
  apply al_inj
  have : (al l : ℝ) = al l' := by linarith [a0.1, a1.1]
  exact_mod_cast this

theorem upd_eq {α : Type*} [DecidableEq α] {β : Type*} (f g : α → β) (a : α)
    (h : ∀ x, x ≠ a → f x = g x) : f = Function.update g a (f a) := by
  funext x; by_cases hx : x = a
  · subst hx; simp
  · rw [Function.update_of_ne hx, h x hx]

set_option maxRecDepth 20000 in
open Classical in
theorem construction :
    ∃ (points : Finset Point) (lines planes : Finset Flat),
      (∀ line ∈ lines, Module.finrank ℝ line.direction = 1) ∧
      (∀ plane ∈ planes, Module.finrank ℝ plane.direction = 2) ∧
      (∃ p ∈ points, ∃ plane ∈ planes, p ∈ plane) ∧
      (∀ line ∈ lines,
        {p | p ∈ points ∧ p ∈ line}.ncard = 4 ∧
        {plane | plane ∈ planes ∧ line ≤ plane}.ncard = 4) ∧
      (∀ p ∈ points, ∀ plane ∈ planes, p ∈ plane →
        {line | line ∈ lines ∧ p ∈ line ∧ line ≤ plane}.ncard = 4) := by
  refine ⟨univ.image (fun q : Fin 4 × BL × KK => PP q.1 q.2.1 q.2.2),
    univ.image (fun q : BL × KK => LL q.1 q.2), univ.image Pl, ?_, ?_, ?_, ?_, ?_⟩
  · intro line hl
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hl
    exact finrank_lineOf _ _ _ _ _
  · intro plane hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    exact finrank_planeOf _ _ _
  · refine ⟨PP 0 0 0, Finset.mem_image.2 ⟨(0, 0, 0), mem_univ _, rfl⟩, Pl 0,
      Finset.mem_image.2 ⟨0, mem_univ _, rfl⟩, ?_⟩
    rw [memPl]; simp [PP, pt0, pt1, pt2]
  · intro line hl
    obtain ⟨⟨l, k⟩, -, rfl⟩ := Finset.mem_image.1 hl
    constructor
    · have hs : {p | p ∈ univ.image (fun q : Fin 4 × BL × KK => PP q.1 q.2.1 q.2.2) ∧ p ∈ LL l k}
          = Set.range (fun j : Fin 4 => PP j l k) := by
        ext p; constructor
        · rintro ⟨hp, hpl⟩
          obtain ⟨⟨j, m, k'⟩, -, rfl⟩ := Finset.mem_image.1 hp
          rw [memL] at hpl
          simp only [PP, pt0, pt1, pt2] at hpl
          obtain ⟨e1, e2⟩ := hpl
          have hg : gv m j = gv l j := by
            have : (gv m j : ℝ) = gv l j := by rw [gv_cast l]; exact e1
            exact_mod_cast this
          refine ⟨j, ?_⟩
          simp only [PP]; rw [hg] at e2 ⊢; rw [e2]
        · rintro ⟨j, rfl⟩
          refine ⟨Finset.mem_image.2 ⟨(j, l, k), mem_univ _, rfl⟩, ?_⟩
          rw [memL]; simp only [PP, pt0, pt1, pt2]
          exact ⟨gv_cast l j, by simp⟩
      rw [hs, Set.ncard_range_of_injective]
      · simp
      · intro j j' h
        have := (pt_inj h).1
        apply Fin.ext; exact_mod_cast this
    · have hs : {plane | plane ∈ univ.image Pl ∧ LL l k ≤ plane}
          = Set.range (fun t : Fin 4 => Pl (Function.update k l t)) := by
        ext pl; constructor
        · rintro ⟨hp, hle⟩
          obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨r1, -⟩ := le_Pl hle
          have i1 : Ak k + Bk k * al l = Ak k' + Bk k' * al l := by exact_mod_cast r1
          have ag := slope_agree i1
          exact ⟨k' l, by show Pl (Function.update k l (k' l)) = Pl k'; rw [← upd_eq k' k l (fun x hx => (ag x hx).symm)]⟩
        · rintro ⟨t, rfl⟩
          refine ⟨Finset.mem_image.2 ⟨_, mem_univ _, rfl⟩, le_Pl_of ?_⟩
          intro μ hμ; rw [Function.update_of_ne hμ]
      rw [hs, Set.ncard_range_of_injective]
      · simp
      · intro t t' h
        have := congrFun (Pl_inj h) l
        simpa using this
  · intro p hp plane hpl hin
    obtain ⟨⟨j, m, k''⟩, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hpl
    rw [memPl] at hin
    simp only [PP, pt0, pt1, pt2] at hin
    have hs : {line | line ∈ univ.image (fun q : BL × KK => LL q.1 q.2) ∧ PP j m k'' ∈ line ∧ line ≤ Pl k}
        = Set.range (fun t : Fin 4 => LL (Function.update m j t) k) := by
      ext ln; constructor
      · rintro ⟨hl, hpin, hle⟩
        obtain ⟨⟨l', k'⟩, -, rfl⟩ := Finset.mem_image.1 hl
        rw [memL] at hpin
        simp only [PP, pt0, pt1, pt2] at hpin
        have hg : gv m j = gv l' j := by
          have : (gv m j : ℝ) = gv l' j := by rw [gv_cast l']; exact hpin.1
          exact_mod_cast this
        have ag := gv_agree hg
        obtain ⟨r1, r2⟩ := le_Pl hle
        refine ⟨l' j, ?_⟩
        simp only
        rw [← upd_eq l' m j (fun x hx => (ag x hx).symm)]
        exact (lineOf_congr r1 r2).symm
      · rintro ⟨t, rfl⟩
        refine ⟨Finset.mem_image.2 ⟨(_, k), mem_univ _, rfl⟩, ?_, LL_le_Pl _ _⟩
        rw [memL]; simp only [PP, pt0, pt1, pt2]
        refine ⟨?_, hin⟩
        rw [← gv_cast, gv_update]
    rw [hs, Set.ncard_range_of_injective]
    · simp
    · intro t t' h
      have := congrFun (LL_al h) j
      simpa using this

end OMA.Aux183

theorem OMA.solution : type_of% @OMA.S_mo_393617.main := OMA.Aux183.construction
