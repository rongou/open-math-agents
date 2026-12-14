import OMAReductions.R_oeis_a279897_R1
import Mathlib

-- Step oeis-a279897.R1.H1: hypothesis H1 of reduction oeis-a279897.R1.
-- The body below is the merged root proof proofs/oeis-a279897.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> OMA.root); its import of the statement module is dropped
-- because OMAReductions.R_oeis_a279897_R1 already imports it. All credit for the mathematics goes to the
-- author of that proof. H1 is a top-level conjunct of the root statement, so it is the
-- projection OMA.root.1.
/-! Credit: the colour-orbit lemma (renaming the three values, row-major canonical form) adapts the one used in
the proofs of oeis-a275229 / oeis-a275505 / oeis-a276300 from the same team. -/

namespace OMA.Helpers_a279897
open OMA.S_oeis_a279897 Finset

/-! ### Orbit lemma: renaming colours -/

def perm (σ : Equiv.Perm (Fin 3)) {R C : ℕ} (x : Fin R → Fin C → Fin 3) : Fin R → Fin C → Fin 3 :=
  fun i j => σ (x i j)

def Pr {n : ℕ} (x : Fin n → Fin 3 → Fin 3) : Prop :=
  ((univ : Finset (Fin n × Fin 3)).filter (fun q => Exceptional x q)).card = 1

instance {n : ℕ} : DecidablePred (@Pr n) := fun x => by unfold Pr; infer_instance

lemma exc_perm {n : ℕ} (σ : Equiv.Perm (Fin 3)) (x : Fin n → Fin 3 → Fin 3) (q : Fin n × Fin 3) :
    Exceptional (perm σ x) q ↔ Exceptional x q := by
  unfold Exceptional perm
  have h : ∀ p : Fin n × Fin 3, (KingAdj p q ∧ σ (x p.1 p.2) ≠ σ (x q.1 q.2)) ↔
      (KingAdj p q ∧ x p.1 p.2 ≠ x q.1 q.2) := fun p => by
    rw [σ.injective.ne_iff]
  simp only [h]

lemma Pr_perm {n : ℕ} (σ : Equiv.Perm (Fin 3)) (x : Fin n → Fin 3 → Fin 3) :
    Pr (perm σ x) ↔ Pr x := by
  unfold Pr
  simp only [exc_perm]

lemma Pr_two {n : ℕ} (x : Fin n → Fin 3 → Fin 3) (h : Pr x) :
    ∃ p q : Fin n × Fin 3, x p.1 p.2 ≠ x q.1 q.2 := by
  unfold Pr at h
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h
  have hq' : Exceptional x q := by
    have : q ∈ (univ : Finset (Fin n × Fin 3)).filter (fun q => Exceptional x q) := by
      rw [hq]; exact Finset.mem_singleton_self q
    exact (Finset.mem_filter.mp this).2
  unfold Exceptional at hq'
  have hpos : 0 < ((univ : Finset (Fin n × Fin 3)).filter
      (fun p => KingAdj p q ∧ x p.1 p.2 ≠ x q.1 q.2)).card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p, q, (Finset.mem_filter.mp hp).2.2⟩

/-- the row-major first position -/
lemma rmn_zero {R C : ℕ} (x : Fin R → Fin C → Fin 3) (h : RowMajorNew x) (i : Fin R) (j : Fin C)
    (hi : i.val = 0) (hj : j.val = 0) : x i j = 0 := by
  by_contra hne
  obtain ⟨i', j', hij, _⟩ := h i j 0 (by
    rcases Fin.eq_zero_or_eq_succ (x i j) with h0 | ⟨k, hk⟩
    · exact absurd h0 hne
    · rw [hk]; exact Fin.succ_pos k)
  rcases hij with h1 | ⟨_, h2⟩
  · exact absurd h1 (by rw [Fin.lt_def]; omega)
  · exact absurd h2 (by rw [Fin.lt_def]; omega)

def before {R C : ℕ} (p q : Fin R × Fin C) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

lemma before_iff {R C : ℕ} (p q : Fin R × Fin C) : before p q ↔ toLex p < toLex q := by
  unfold before; rw [Prod.Lex.toLex_lt_toLex]

/-- If x is in row major order and uses a nonzero value, the first nonzero value is 1 -/
lemma first_nonzero {R C : ℕ} (x : Fin R → Fin C → Fin 3) (h : RowMajorNew x) (p : Fin R × Fin C)
    (hp : x p.1 p.2 ≠ 0) (hmin : ∀ q, before q p → x q.1 q.2 = 0) : x p.1 p.2 = 1 := by
  by_contra h1
  have h2 : x p.1 p.2 = 2 := by
    have := (x p.1 p.2).isLt
    apply Fin.ext
    have h0 : (x p.1 p.2).val ≠ 0 := fun e => hp (Fin.ext e)
    have h1' : (x p.1 p.2).val ≠ 1 := fun e => h1 (Fin.ext e)
    simp only [Fin.val_two]; omega
  obtain ⟨i', j', hij, he⟩ := h p.1 p.2 1 (by rw [h2]; decide)
  have := hmin (i', j') hij
  rw [he] at this
  exact absurd this (by decide)

lemma exists_first {R C : ℕ} (P : Fin R × Fin C → Prop) [DecidablePred P] (h : ∃ q, P q) :
    ∃ p, P p ∧ ∀ q, before q p → ¬P q := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Lex (Fin R × Fin C)), S = (univ.filter P).image toLex := ⟨_, rfl⟩
  have hne : S.Nonempty := by
    obtain ⟨q, hq⟩ := h; exact ⟨toLex q, by simp [hS, hq]⟩
  have hm := Finset.min'_mem S hne
  have hmin := Finset.min'_le S
  have hm' : S.min' hne ∈ (univ.filter P).image toLex := by rw [← hS]; exact hm
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hm'
  refine ⟨p, (Finset.mem_filter.mp hp).2, fun q hq hPq => ?_⟩
  have h1 := hmin (toLex q) (by rw [hS]; exact Finset.mem_image.mpr ⟨q, by simp [hPq], rfl⟩)
  rw [← hpe] at h1
  rw [before_iff] at hq
  exact absurd hq (not_lt.mpr h1)

lemma before_zero {R C : ℕ} (i : Fin R) (j : Fin C) (i0 : Fin R) (j0 : Fin C) (hi0 : i0.val = 0)
    (hj0 : j0.val = 0) (hne : ¬(i.val = 0 ∧ j.val = 0)) : before (i0, j0) (i, j) := by
  unfold before
  by_cases hi : i.val = 0
  · right; refine ⟨Fin.ext (by simp [hi0, hi]), ?_⟩
    rw [Fin.lt_def]; simp only; omega
  · left; rw [Fin.lt_def]; simp only; omega

lemma perm_fix {ρ : Equiv.Perm (Fin 3)} (h0 : ρ 0 = 0) (h1 : ρ 1 = 1) : ρ = 1 := by
  have h2 : ρ 2 = 2 := by
    have a := ρ.injective.ne (show (2 : Fin 3) ≠ 0 by decide)
    have b := ρ.injective.ne (show (2 : Fin 3) ≠ 1 by decide)
    rw [h0] at a; rw [h1] at b
    revert a b; generalize ρ 2 = v; decide +revert
  ext k; fin_cases k <;> simp [h0, h1, h2]

theorem orbit {R : ℕ} (hR : 0 < R) :
    ((univ : Finset (Fin R → Fin 3 → Fin 3)).filter Pr).card =
      6 * ((univ : Finset (Fin R → Fin 3 → Fin 3)).filter (fun x => Pr x ∧ RowMajorNew x)).card := by
  have hC : 0 < 3 := by norm_num
  have h2 := @Pr_two R
  classical
  set i0 : Fin R := ⟨0, hR⟩
  set j0 : Fin 3 := ⟨0, hC⟩
  have hperm : (univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
    rw [Finset.card_univ, Fintype.card_perm]; rfl
  rw [← hperm, ← Finset.card_product]
  symm
  apply Finset.card_bij (fun (a : Equiv.Perm (Fin 3) × (Fin R → Fin 3 → Fin 3)) _ => perm a.1 a.2)
  · rintro ⟨σ, x⟩ ha
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at ha ⊢
    exact (Pr_perm σ x).2 ha.1
  · rintro ⟨σ, x⟩ ha ⟨τ, y⟩ hb he
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at ha hb
    simp only at he
    set ρ := τ⁻¹ * σ with hρ
    have hy : ∀ i j, y i j = ρ (x i j) := by
      intro i j
      have := congrFun (congrFun he i) j
      simp only [perm] at this
      rw [hρ, Equiv.Perm.mul_apply, this]; simp
    have hx0 := rmn_zero x ha.2 i0 j0 rfl rfl
    have hy0 := rmn_zero y hb.2 i0 j0 rfl rfl
    have hr0 : ρ 0 = 0 := by have := hy i0 j0; rw [hx0, hy0] at this; exact this.symm
    obtain ⟨p, q, hpq⟩ := h2 x ha.1
    have hex : ∃ r : Fin R × Fin 3, x r.1 r.2 ≠ 0 := by
      by_contra hc; push Not at hc; exact hpq (by rw [hc p, hc q])
    obtain ⟨r, hr, hrmin⟩ := exists_first (fun r : Fin R × Fin 3 => x r.1 r.2 ≠ 0) hex
    have hrmin' : ∀ q, before q r → x q.1 q.2 = 0 := fun q hq => by simpa using hrmin q hq
    have hx1 := first_nonzero x ha.2 r hr hrmin'
    have hy1 : y r.1 r.2 = 1 := by
      apply first_nonzero y hb.2 r
      · rw [hy, hx1]; intro h; rw [← hr0] at h; exact absurd (ρ.injective h) (by decide)
      · intro q hq; rw [hy, hrmin' q hq, hr0]
    have hr1 : ρ 1 = 1 := by have := hy r.1 r.2; rw [hx1, hy1] at this; exact this.symm
    have hρ1 := perm_fix hr0 hr1
    have hxy : x = y := by funext i j; rw [hy, hρ1]; rfl
    subst hxy
    have : σ = τ := by
      have := congrArg (fun g => τ * g) hρ1
      simp only [hρ, mul_one, ← mul_assoc, mul_inv_cancel, one_mul] at this
      exact this
    rw [this]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    set c0 := y i0 j0
    obtain ⟨p, q, hpq⟩ := h2 y hy
    have hex : ∃ r : Fin R × Fin 3, y r.1 r.2 ≠ c0 := by
      by_contra hc; push Not at hc; exact hpq (by rw [hc p, hc q])
    obtain ⟨r, hr, hrmin⟩ := exists_first (fun r : Fin R × Fin 3 => y r.1 r.2 ≠ c0) hex
    have hrmin' : ∀ q, before q r → y q.1 q.2 = c0 := fun q hq => by simpa using hrmin q hq
    set c1 := y r.1 r.2
    -- the third colour
    obtain ⟨c2, h20, h21⟩ : ∃ c2 : Fin 3, c2 ≠ c0 ∧ c2 ≠ c1 := by
      revert hr; generalize c0 = a; generalize c1 = b; intro hr; revert a b; decide
    have hall : ∀ v : Fin 3, v = c0 ∨ v = c1 ∨ v = c2 := by
      revert hr h20 h21; generalize c0 = a; generalize c1 = b; generalize c2 = c; revert a b c; decide
    let f : Fin 3 → Fin 3 := ![c0, c1, c2]
    have hf : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f, eq_comm]
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    have hσ0 : σ 0 = c0 := rfl
    have hσ1 : σ 1 = c1 := rfl
    have hσ2 : σ 2 = c2 := rfl
    refine ⟨(σ, perm σ.symm y), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨(Pr_perm σ.symm y).2 hy, ?_⟩
      intro i j u hu
      have hval : ∀ i j, perm σ.symm y i j = 0 ↔ y i j = c0 := fun i j => by
        simp only [perm]; rw [Equiv.symm_apply_eq, hσ0]
      have hval1 : ∀ i j, perm σ.symm y i j = 1 ↔ y i j = c1 := fun i j => by
        simp only [perm]; rw [Equiv.symm_apply_eq, hσ1]
      have hval2 : ∀ i j, perm σ.symm y i j = 2 ↔ y i j = c2 := fun i j => by
        simp only [perm]; rw [Equiv.symm_apply_eq, hσ2]
      have hnz : perm σ.symm y i j ≠ 0 := by
        intro h0; rw [h0] at hu; exact absurd hu (by simp [Fin.lt_def])
      have hne00 : ¬(i.val = 0 ∧ j.val = 0) := by
        rintro ⟨hi, hj⟩
        have : i = i0 := Fin.ext hi
        have : j = j0 := Fin.ext hj
        subst_vars
        exact hnz ((hval _ _).2 rfl)
      fin_cases u
      · exact ⟨i0, j0, before_zero i j i0 j0 rfl rfl hne00, (hval _ _).2 rfl⟩
      · -- the entry is 2
        have h2' : perm σ.symm y i j = 2 := by
          have := (perm σ.symm y i j).isLt
          rw [Fin.lt_def] at hu; apply Fin.ext; simp only [Fin.val_two]
          simp only [Fin.val_one] at hu; omega
        have hyc2 := (hval2 i j).1 h2'
        refine ⟨r.1, r.2, ?_, (hval1 _ _).2 rfl⟩
        have hb : ¬before (i, j) r := fun hb => by
          have := hrmin' (i, j) hb; rw [hyc2] at this; exact h20 this
        have hneq : (i, j) ≠ r := fun e => by
          have : c1 = y i j := by rw [show c1 = y r.1 r.2 from rfl, ← e]
          rw [hyc2] at this; exact h21 this.symm
        show before r (i, j)
        rw [before_iff] at hb ⊢
        rcases lt_trichotomy (toLex r) (toLex (i, j)) with h | h | h
        · exact h
        · exact absurd (toLex.injective h).symm hneq
        · exact absurd h hb
      · exact absurd hu (by have := (perm σ.symm y i j).isLt; rw [Fin.lt_def]; simp; omega)
    · funext i j; simp [perm]



/-! ### Local window -/

abbrev Row := Fin 3 → Fin 3

def neq (a b : Fin 3) : ℕ := if a = b then 0 else 1

def colU (r : Row) (v : Fin 3) (j : Fin 3) : ℕ :=
  ![neq (r 0) v + neq (r 1) v, neq (r 0) v + neq (r 1) v + neq (r 2) v, neq (r 1) v + neq (r 2) v] j

def oTot (o : Option Row) (j : Fin 3) : ℕ := match o with
  | none => 0
  | some _ => ![2, 3, 2] j

def oUne (o : Option Row) (v : Fin 3) (j : Fin 3) : ℕ := match o with
  | none => 0
  | some r => colU r v j

def sTot (j : Fin 3) : ℕ := ![1, 2, 1] j

def sUne (c : Row) (j : Fin 3) : ℕ :=
  ![neq (c 1) (c 0), neq (c 0) (c 1) + neq (c 2) (c 1), neq (c 1) (c 2)] j

def locExc (p : Option Row) (c : Row) (q : Option Row) (j : Fin 3) : Prop :=
  oTot p j + oTot q j + sTot j < 2 * (oUne p (c j) j + oUne q (c j) j + sUne c j)

instance (p : Option Row) (c : Row) (q : Option Row) (j : Fin 3) : Decidable (locExc p c q j) := by
  unfold locExc; infer_instance

def rowExc (p : Option Row) (c : Row) (q : Option Row) : ℕ :=
  (if locExc p c q 0 then 1 else 0) + (if locExc p c q 1 then 1 else 0) +
    (if locExc p c q 2 then 1 else 0)

def colAdj (j j' : Fin 3) : Prop := j'.val ≤ j.val + 1 ∧ j.val ≤ j'.val + 1

instance (j j' : Fin 3) : Decidable (colAdj j j') := by unfold colAdj; infer_instance

lemma card_adj (j : Fin 3) : ((univ : Finset (Fin 3)).filter (fun j' => colAdj j j')).card = ![2, 3, 2] j := by
  fin_cases j <;> decide

lemma card_self (j : Fin 3) :
    ((univ : Finset (Fin 3)).filter (fun j' => j' ≠ j ∧ colAdj j j')).card = sTot j := by
  fin_cases j <;> decide

lemma card_adjU (r : Row) (v j : Fin 3) :
    ((univ : Finset (Fin 3)).filter (fun j' => colAdj j j' ∧ r j' ≠ v)).card = colU r v j := by
  rw [Finset.card_filter, Fin.sum_univ_three]
  fin_cases j <;> simp [colU, colAdj, neq] <;> split_ifs <;> simp_all

lemma card_selfU (c : Row) (j : Fin 3) :
    ((univ : Finset (Fin 3)).filter (fun j' => j' ≠ j ∧ colAdj j j' ∧ c j' ≠ c j)).card = sUne c j := by
  rw [Finset.card_filter, Fin.sum_univ_three]
  fin_cases j <;> simp [sUne, colAdj, neq] <;> split_ifs <;> simp_all

lemma card_rows {n : ℕ} (P : Fin n × Fin 3 → Prop) [DecidablePred P] :
    ((univ : Finset (Fin n × Fin 3)).filter P).card =
      ∑ i' : Fin n, ((univ : Finset (Fin 3)).filter (fun j' => P (i', j'))).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.card_filter]

lemma sum3 {n : ℕ} (i : Fin n) (G : Fin n → ℕ)
    (hG : ∀ i' : Fin n, i'.val + 1 < i.val ∨ i.val + 1 < i'.val → G i' = 0) :
    ∑ i', G i' = (if h : 0 < i.val then G ⟨i.val - 1, by omega⟩ else 0) + G i +
      (if h : i.val + 1 < n then G ⟨i.val + 1, h⟩ else 0) := by
  have hpt : ∀ i' : Fin n, G i' = (if i'.val + 1 = i.val then G i' else 0) + (if i' = i then G i' else 0) +
      (if i'.val = i.val + 1 then G i' else 0) := by
    intro i'
    by_cases h1 : i'.val + 1 = i.val
    · have h2 : i' ≠ i := fun e => by rw [e] at h1; omega
      rw [if_pos h1, if_neg h2, if_neg (show ¬ i'.val = i.val + 1 by omega)]; ring
    · by_cases h2 : i' = i
      · subst h2
        rw [if_neg h1, if_pos rfl, if_neg (show ¬ i'.val = i'.val + 1 by omega)]; ring
      · by_cases h3 : i'.val = i.val + 1
        · rw [if_neg h1, if_neg h2, if_pos h3]; ring
        · have hne : i'.val ≠ i.val := fun e => h2 (Fin.ext e)
          rw [if_neg h1, if_neg h2, if_neg h3, hG i' (by omega)]
  rw [Finset.sum_congr rfl (fun i' _ => hpt i'), Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  congr 1
  · by_cases h : 0 < i.val
    · rw [dif_pos h, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · split_ifs with hc
        · rfl
        · exfalso; apply hc; simp only; omega
      · intro b _ hb
        rw [if_neg]
        intro e; apply hb; apply Fin.ext; simp only; omega
      · simp
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (by omega)]
  · rw [Finset.sum_ite_eq']; simp
  · by_cases h : i.val + 1 < n
    · rw [dif_pos h, Finset.sum_eq_single ⟨i.val + 1, h⟩]
      · split_ifs with hc
        · rfl
        · exfalso; apply hc; rfl
      · intro b _ hb
        rw [if_neg]
        intro e; apply hb; apply Fin.ext; simp only; omega
      · simp
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (by have := b.isLt; omega)]

def prevO {n : ℕ} (p : Option Row) (x : Fin n → Row) (i : Fin n) : Option Row :=
  if h : 0 < i.val then some (x ⟨i.val - 1, by omega⟩) else p

def nextO {n : ℕ} (x : Fin n → Row) (i : Fin n) : Option Row :=
  if h : i.val + 1 < n then some (x ⟨i.val + 1, h⟩) else none

lemma tot_eq {n : ℕ} (x : Fin n → Row) (i : Fin n) (j : Fin 3) :
    ((univ : Finset (Fin n × Fin 3)).filter (fun p => KingAdj p (i, j))).card =
      oTot (prevO none x i) j + oTot (nextO x i) j + sTot j := by
  rw [card_rows, sum3 i]
  · have e0 : ((univ : Finset (Fin 3)).filter (fun j' => KingAdj (i, j') (i, j))) =
        (univ : Finset (Fin 3)).filter (fun j' => j' ≠ j ∧ colAdj j j') := by
      apply Finset.filter_congr
      intro j' _
      unfold KingAdj colAdj
      constructor
      · rintro ⟨h1, -, -, h4, h5⟩
        exact ⟨fun e => h1 (by rw [e]), h4, h5⟩
      · rintro ⟨h1, h4, h5⟩
        exact ⟨fun e => h1 (Prod.ext_iff.mp e).2, by dsimp only; omega, by dsimp only; omega, h4, h5⟩
    rw [e0, card_self]
    have em : (if h : 0 < i.val then ((univ : Finset (Fin 3)).filter
        (fun j' => KingAdj ((⟨i.val - 1, by omega⟩ : Fin n), j') (i, j))).card else 0) = oTot (prevO none x i) j := by
      unfold prevO
      split_ifs with h
      · simp only [oTot]
        rw [← card_adj j]
        congr 1
        apply Finset.filter_congr
        intro j' _
        unfold KingAdj colAdj
        constructor
        · rintro ⟨-, -, -, h4, h5⟩; exact ⟨h4, h5⟩
        · rintro ⟨h4, h5⟩
          refine ⟨fun e => ?_, by simp only; omega, by simp only; omega, h4, h5⟩
          have := congrArg (fun q => q.1.val) e; simp only at this; omega
      · rfl
    have ep : (if h : i.val + 1 < n then ((univ : Finset (Fin 3)).filter
        (fun j' => KingAdj ((⟨i.val + 1, h⟩ : Fin n), j') (i, j))).card else 0) = oTot (nextO x i) j := by
      unfold nextO
      split_ifs with h
      · simp only [oTot]
        rw [← card_adj j]
        congr 1
        apply Finset.filter_congr
        intro j' _
        unfold KingAdj colAdj
        constructor
        · rintro ⟨-, -, -, h4, h5⟩; exact ⟨h4, h5⟩
        · rintro ⟨h4, h5⟩
          refine ⟨fun e => ?_, by simp only; omega, by simp only; omega, h4, h5⟩
          have := congrArg (fun q => q.1.val) e; simp only at this; omega
      · rfl
    rw [em, ep]; ring
  · intro i' hi'
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j' _ h
    have h2 := h.2.1
    have h3 := h.2.2.1
    dsimp only at h2 h3
    omega

lemma une_eq {n : ℕ} (x : Fin n → Row) (i : Fin n) (j : Fin 3) :
    ((univ : Finset (Fin n × Fin 3)).filter (fun p => KingAdj p (i, j) ∧ x p.1 p.2 ≠ x i j)).card =
      oUne (prevO none x i) (x i j) j + oUne (nextO x i) (x i j) j + sUne (x i) j := by
  rw [card_rows, sum3 i]
  · have e0 : ((univ : Finset (Fin 3)).filter (fun j' => KingAdj (i, j') (i, j) ∧ x i j' ≠ x i j)) =
        (univ : Finset (Fin 3)).filter (fun j' => j' ≠ j ∧ colAdj j j' ∧ x i j' ≠ x i j) := by
      apply Finset.filter_congr
      intro j' _
      unfold KingAdj colAdj
      constructor
      · rintro ⟨⟨h1, -, -, h4, h5⟩, h6⟩
        exact ⟨fun e => h1 (by rw [e]), ⟨h4, h5⟩, h6⟩
      · rintro ⟨h1, ⟨h4, h5⟩, h6⟩
        exact ⟨⟨fun e => h1 (Prod.ext_iff.mp e).2, by dsimp only; omega, by dsimp only; omega, h4, h5⟩, h6⟩
    rw [e0, card_selfU]
    have em : (if h : 0 < i.val then ((univ : Finset (Fin 3)).filter
        (fun j' => KingAdj ((⟨i.val - 1, by omega⟩ : Fin n), j') (i, j) ∧
          x (⟨i.val - 1, by omega⟩ : Fin n) j' ≠ x i j)).card else 0) =
        oUne (prevO none x i) (x i j) j := by
      unfold prevO
      split_ifs with h
      · simp only [oUne]
        rw [← card_adjU]
        congr 1
        apply Finset.filter_congr
        intro j' _
        unfold KingAdj colAdj
        constructor
        · rintro ⟨⟨-, -, -, h4, h5⟩, h6⟩; exact ⟨⟨h4, h5⟩, h6⟩
        · rintro ⟨⟨h4, h5⟩, h6⟩
          refine ⟨⟨fun e => ?_, by simp only; omega, by simp only; omega, h4, h5⟩, h6⟩
          have := congrArg (fun q => q.1.val) e; simp only at this; omega
      · rfl
    have ep : (if h : i.val + 1 < n then ((univ : Finset (Fin 3)).filter
        (fun j' => KingAdj ((⟨i.val + 1, h⟩ : Fin n), j') (i, j) ∧
          x (⟨i.val + 1, h⟩ : Fin n) j' ≠ x i j)).card else 0) = oUne (nextO x i) (x i j) j := by
      unfold nextO
      split_ifs with h
      · simp only [oUne]
        rw [← card_adjU]
        congr 1
        apply Finset.filter_congr
        intro j' _
        unfold KingAdj colAdj
        constructor
        · rintro ⟨⟨-, -, -, h4, h5⟩, h6⟩; exact ⟨⟨h4, h5⟩, h6⟩
        · rintro ⟨⟨h4, h5⟩, h6⟩
          refine ⟨⟨fun e => ?_, by simp only; omega, by simp only; omega, h4, h5⟩, h6⟩
          have := congrArg (fun q => q.1.val) e; simp only at this; omega
      · rfl
    rw [em, ep]; ring
  · intro i' hi'
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j' _ h
    have h2 := h.1.2.1
    have h3 := h.1.2.2.1
    dsimp only at h2 h3
    omega

lemma exc_local {n : ℕ} (x : Fin n → Row) (i : Fin n) (j : Fin 3) :
    Exceptional x (i, j) ↔ locExc (prevO none x i) (x i) (nextO x i) j := by
  unfold Exceptional locExc
  simp only
  rw [tot_eq, une_eq]

lemma excCount {n : ℕ} (x : Fin n → Row) :
    ((univ : Finset (Fin n × Fin 3)).filter (fun q => Exceptional x q)).card =
      ∑ i : Fin n, rowExc (prevO none x i) (x i) (nextO x i) := by
  rw [card_rows]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [exc_local]
  rw [Finset.card_filter, Fin.sum_univ_three]
  rfl

/-! ### Chain -/

def excC (p : Option Row) (c : Row) : (t : ℕ) → (Fin t → Row) → ℕ
  | 0, _ => rowExc p c none
  | t + 1, y => rowExc p c (some (y 0)) + excC (some c) (y 0) t (Fin.tail y)

lemma sum_rows : ∀ (t : ℕ) (p : Option Row) (x : Fin (t + 1) → Row),
    ∑ i : Fin (t + 1), rowExc (prevO p x i) (x i) (nextO x i) = excC p (x 0) t (Fin.tail x) := by
  intro t
  induction t with
  | zero =>
    intro p x
    simp [prevO, nextO, excC]
  | succ t ih =>
    intro p x
    rw [Fin.sum_univ_succ]
    have h0 : prevO p x 0 = p := by simp [prevO]
    have h1 : nextO x 0 = some (Fin.tail x 0) := by
      simp only [nextO]; rw [dif_pos (by simp)]; rfl
    rw [h0, h1]
    have hrest : ∀ i : Fin (t + 1), rowExc (prevO p x i.succ) (x i.succ) (nextO x i.succ) =
        rowExc (prevO (some (x 0)) (Fin.tail x) i) (Fin.tail x i) (nextO (Fin.tail x) i) := by
      intro i
      have e1 : prevO p x i.succ = prevO (some (x 0)) (Fin.tail x) i := by
        unfold prevO
        rw [dif_pos (by simp)]
        by_cases hi : 0 < i.val
        · rw [dif_pos hi]
          congr 2
          apply Fin.ext; simp; omega
        · rw [dif_neg hi]
          congr 2
          apply Fin.ext; simp only [Fin.val_succ, Fin.val_zero]; omega
      have e2 : nextO x i.succ = nextO (Fin.tail x) i := by
        unfold nextO
        by_cases hi : i.val + 1 < t + 1
        · rw [dif_pos (by simp; omega), dif_pos hi]
          rfl
        · rw [dif_neg (by simp; omega), dif_neg hi]
      rw [e1, e2]
      rfl
    rw [Finset.sum_congr rfl (fun i _ => hrest i), ih]
    rfl

def cnt (t : ℕ) (p : Option Row) (c : Row) (k : ℕ) : ℕ :=
  ((univ : Finset (Fin t → Row)).filter (fun y => k + excC p c t y = 1)).card

lemma cnt_zero (p : Option Row) (c : Row) (k : ℕ) :
    cnt 0 p c k = if k + rowExc p c none = 1 then 1 else 0 := by
  unfold cnt
  by_cases h : k + rowExc p c none = 1 <;> simp [excC, h]

lemma cnt_succ (t : ℕ) (p : Option Row) (c : Row) (k : ℕ) :
    cnt (t + 1) p c k = ∑ r : Row, if k + rowExc p c (some r) ≤ 1 then
      cnt t (some c) r (k + rowExc p c (some r)) else 0 := by
  unfold cnt
  rw [Finset.card_eq_sum_card_fiberwise (f := fun y : Fin (t + 1) → Row => y 0) (t := Finset.univ)
    (by simp)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.filter_filter]
  split_ifs with hle
  · refine Finset.card_bij' (fun y _ => Fin.tail y) (fun y _ => Fin.cons r y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨h1, h2⟩ := hy
      simp only [excC] at h1
      rw [h2] at h1
      omega
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨?_, by simp⟩
      simp only [excC, Fin.cons_zero, Fin.tail_cons]
      omega
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [← hy.2]
      exact Fin.cons_self_tail y
    · intro y _
      exact Fin.tail_cons _ _
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y _ ⟨h1, h2⟩
    simp only [excC] at h1
    rw [h2] at h1
    omega

lemma Pr_iff {n : ℕ} (x : Fin (n + 1) → Row) : Pr x ↔ excC none (x 0) n (Fin.tail x) = 1 := by
  unfold Pr
  rw [excCount, sum_rows]

lemma total_cnt (n : ℕ) :
    ((univ : Finset (Fin (n + 1) → Fin 3 → Fin 3)).filter Pr).card = ∑ c : Row, cnt n none c 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (n + 1) → Row => x 0) (t := Finset.univ)
    (by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]
  unfold cnt
  refine Finset.card_bij' (fun y _ => Fin.tail y) (fun y _ => Fin.cons c y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [Pr_iff, hy.2] at hy
    omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨?_, by simp⟩
    rw [Pr_iff]
    simp only [Fin.cons_zero, Fin.tail_cons]
    omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [← hy.2]
    exact Fin.cons_self_tail y
  · intro y _
    exact Fin.tail_cons _ _

/-! ### Tables -/

def code (r : Row) : Fin 27 := ⟨9 * (r 0).val + 3 * (r 1).val + (r 2).val, by omega⟩

def dec (i : Fin 27) : Row := fun j => ⟨(i.val / 3 ^ (2 - j.val)) % 3, Nat.mod_lt _ (by norm_num)⟩

lemma code_dec : ∀ i : Fin 27, code (dec i) = i := by decide +kernel

lemma dec_code : ∀ r : Row, dec (code r) = r := by decide +kernel

def odec (p : Fin 28) : Option Row := if h : p.val = 0 then none else some (dec ⟨p.val - 1, by omega⟩)

def csome (c : Fin 27) : Fin 28 := ⟨c.val + 1, by omega⟩

lemma odec_csome (c : Fin 27) : odec (csome c) = some (dec c) := by
  unfold odec csome
  rw [dif_neg (by simp)]
  rfl

lemma odec_zero : odec 0 = none := rfl

lemma sum_row (f : Row → ℤ) : ∑ r : Row, f r = ∑ l : Fin 27, f (dec l) := by
  let e : Fin 27 ≃ Row := ⟨dec, code, code_dec, dec_code⟩
  exact (e.sum_comp f).symm

/-! ### Colour symmetry -/

def act (σ : Equiv.Perm (Fin 3)) (r : Row) : Row := fun j => σ (r j)

def actO (σ : Equiv.Perm (Fin 3)) (o : Option Row) : Option Row := o.map (act σ)

lemma neq_perm (σ : Equiv.Perm (Fin 3)) (a b : Fin 3) : neq (σ a) (σ b) = neq a b := by
  unfold neq; simp [σ.injective.eq_iff]

lemma colU_perm (σ : Equiv.Perm (Fin 3)) (r : Row) (v j : Fin 3) :
    colU (act σ r) (σ v) j = colU r v j := by
  unfold colU act; simp only [neq_perm]

lemma oTot_perm (σ : Equiv.Perm (Fin 3)) (o : Option Row) (j : Fin 3) : oTot (actO σ o) j = oTot o j := by
  cases o <;> rfl

lemma oUne_perm (σ : Equiv.Perm (Fin 3)) (o : Option Row) (v j : Fin 3) :
    oUne (actO σ o) (σ v) j = oUne o v j := by
  cases o with
  | none => rfl
  | some r => exact colU_perm σ r v j

lemma sUne_perm (σ : Equiv.Perm (Fin 3)) (c : Row) (j : Fin 3) : sUne (act σ c) j = sUne c j := by
  unfold sUne act; simp only [neq_perm]

lemma locExc_perm (σ : Equiv.Perm (Fin 3)) (p : Option Row) (c : Row) (q : Option Row) (j : Fin 3) :
    locExc (actO σ p) (act σ c) (actO σ q) j ↔ locExc p c q j := by
  unfold locExc
  have h1 := oUne_perm σ p (c j) j
  have h2 := oUne_perm σ q (c j) j
  have e : act σ c j = σ (c j) := rfl
  rw [e, h1, h2, oTot_perm, oTot_perm, sUne_perm]

lemma rowExc_perm (σ : Equiv.Perm (Fin 3)) (p : Option Row) (c : Row) (q : Option Row) :
    rowExc (actO σ p) (act σ c) (actO σ q) = rowExc p c q := by
  unfold rowExc
  simp only [locExc_perm]

lemma cnt_perm (σ : Equiv.Perm (Fin 3)) : ∀ (t : ℕ) (p : Option Row) (c : Row) (k : ℕ),
    cnt t (actO σ p) (act σ c) k = cnt t p c k := by
  intro t
  induction t with
  | zero =>
    intro p c k
    rw [cnt_zero, cnt_zero]
    have := rowExc_perm σ p c none
    rw [show actO σ none = none from rfl] at this
    rw [this]
  | succ t ih =>
    intro p c k
    rw [cnt_succ, cnt_succ]
    let e : Row ≃ Row := ⟨act σ, act σ.symm, fun r => by funext j; simp [act],
      fun r => by funext j; simp [act]⟩
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : rowExc (actO σ p) (act σ c) (some (e r)) = rowExc p c (some r) :=
      rowExc_perm σ p c (some r)
    rw [h1]
    split_ifs
    · exact ih (some c) r (k + rowExc p c (some r))
    · rfl

def perms : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 0 2,
    Equiv.swap 0 2 * Equiv.swap 0 1]

def PMI : List (List ℕ) :=
  [[0, 0, 3, 0, 0, 0, 3, 3, 3, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 2, 2, 2, 5, 2, 2],
    [0, 0, 3, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
    [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
    [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
    [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
    [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
    [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
    [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
    [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
    [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
    [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [5, 5, 5, 5, 5, 5, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 2, 2, 2, 5, 2, 2]]

def RPI : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
    [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
    [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
    [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
    [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
    [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
    [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
    [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
    [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
    [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
    [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
    [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
    [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
    [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
    [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
    [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
    [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

def RCI : List (List ℕ) :=
  [[0, 1, 1, 3, 4, 5, 3, 5, 4, 4, 3, 5, 1, 0, 1, 5, 3, 4, 4, 5, 3, 5, 4, 3, 1, 1, 0],
    [0, 1, 1, 3, 4, 5, 3, 5, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17, 9, 11, 10, 15, 17, 16, 12, 14, 13],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 2, 1, 6, 8, 7, 3, 5, 4, 18, 20, 19, 24, 26, 25, 21, 23, 22, 9, 11, 10, 15, 17, 16, 12, 14, 13],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 2, 1, 6, 8, 7, 3, 5, 4, 18, 20, 19, 24, 26, 25, 21, 23, 22, 9, 11, 10, 15, 17, 16, 12, 14, 13],
    [0, 2, 1, 6, 8, 7, 3, 5, 4, 18, 20, 19, 24, 26, 25, 21, 23, 22, 9, 11, 10, 15, 17, 16, 12, 14, 13],
    [0, 2, 1, 6, 8, 7, 3, 5, 4, 18, 20, 19, 24, 26, 25, 21, 23, 22, 9, 11, 10, 15, 17, 16, 12, 14, 13],
    [13, 12, 14, 10, 9, 11, 16, 15, 17, 4, 3, 5, 1, 0, 2, 7, 6, 8, 22, 21, 23, 19, 18, 20, 25, 24, 26],
    [13, 12, 14, 10, 9, 11, 16, 15, 17, 4, 3, 5, 1, 0, 2, 7, 6, 8, 22, 21, 23, 19, 18, 20, 25, 24, 26],
    [13, 12, 14, 10, 9, 11, 16, 15, 17, 4, 3, 5, 1, 0, 2, 7, 6, 8, 22, 21, 23, 19, 18, 20, 25, 24, 26],
    [13, 12, 14, 10, 9, 11, 16, 15, 17, 4, 3, 5, 1, 0, 2, 7, 6, 8, 22, 21, 23, 19, 18, 20, 25, 24, 26],
    [13, 12, 14, 10, 9, 11, 16, 15, 17, 4, 3, 5, 1, 0, 1, 5, 3, 4, 17, 15, 16, 11, 9, 10, 14, 12, 13],
    [26, 24, 25, 20, 18, 19, 23, 21, 22, 8, 6, 7, 2, 0, 1, 5, 3, 4, 17, 15, 16, 11, 9, 10, 14, 12, 13],
    [26, 24, 25, 20, 18, 19, 23, 21, 22, 8, 6, 7, 2, 0, 1, 5, 3, 4, 17, 15, 16, 11, 9, 10, 14, 12, 13],
    [26, 24, 25, 20, 18, 19, 23, 21, 22, 8, 6, 7, 2, 0, 1, 5, 3, 4, 17, 15, 16, 11, 9, 10, 14, 12, 13],
    [26, 24, 25, 20, 18, 19, 23, 21, 22, 8, 6, 7, 2, 0, 1, 5, 3, 4, 17, 15, 16, 11, 9, 10, 14, 12, 13],
    [13, 14, 12, 16, 17, 15, 10, 11, 9, 22, 23, 21, 25, 26, 24, 19, 20, 18, 4, 5, 3, 7, 8, 6, 1, 2, 0],
    [13, 14, 12, 16, 17, 15, 10, 11, 9, 22, 23, 21, 25, 26, 24, 19, 20, 18, 4, 5, 3, 7, 8, 6, 1, 2, 0],
    [13, 14, 12, 16, 17, 15, 10, 11, 9, 22, 23, 21, 25, 26, 24, 19, 20, 18, 4, 5, 3, 7, 8, 6, 1, 2, 0],
    [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
    [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
    [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
    [13, 14, 12, 16, 17, 15, 10, 11, 9, 22, 23, 21, 25, 26, 24, 19, 20, 18, 4, 5, 3, 7, 8, 6, 1, 2, 0],
    [26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
    [13, 14, 12, 16, 17, 15, 10, 11, 9, 17, 16, 15, 14, 13, 12, 11, 10, 9, 4, 5, 3, 5, 4, 3, 1, 1, 0]]

def pm (p : Fin 28) (c : Fin 27) : Equiv.Perm (Fin 3) := perms.getD ((PMI.getD p.val []).getD c.val 0) 1

def rp (p : Fin 28) (c : Fin 27) : Fin 28 := ⟨((RPI.getD p.val []).getD c.val 0) % 28, Nat.mod_lt _ (by norm_num)⟩

def rc (p : Fin 28) (c : Fin 27) : Fin 27 := ⟨((RCI.getD p.val []).getD c.val 0) % 27, Nat.mod_lt _ (by norm_num)⟩

lemma rep_ok_0 : ∀ c : Fin 27, actO (pm 0 c) (odec 0) = odec (rp 0 c) ∧
    act (pm 0 c) (dec c) = dec (rc 0 c) := by
  decide +kernel

lemma rep_ok_1 : ∀ c : Fin 27, actO (pm 1 c) (odec 1) = odec (rp 1 c) ∧
    act (pm 1 c) (dec c) = dec (rc 1 c) := by
  decide +kernel

lemma rep_ok_2 : ∀ c : Fin 27, actO (pm 2 c) (odec 2) = odec (rp 2 c) ∧
    act (pm 2 c) (dec c) = dec (rc 2 c) := by
  decide +kernel

lemma rep_ok_3 : ∀ c : Fin 27, actO (pm 3 c) (odec 3) = odec (rp 3 c) ∧
    act (pm 3 c) (dec c) = dec (rc 3 c) := by
  decide +kernel

lemma rep_ok_4 : ∀ c : Fin 27, actO (pm 4 c) (odec 4) = odec (rp 4 c) ∧
    act (pm 4 c) (dec c) = dec (rc 4 c) := by
  decide +kernel

lemma rep_ok_5 : ∀ c : Fin 27, actO (pm 5 c) (odec 5) = odec (rp 5 c) ∧
    act (pm 5 c) (dec c) = dec (rc 5 c) := by
  decide +kernel

lemma rep_ok_6 : ∀ c : Fin 27, actO (pm 6 c) (odec 6) = odec (rp 6 c) ∧
    act (pm 6 c) (dec c) = dec (rc 6 c) := by
  decide +kernel

lemma rep_ok_7 : ∀ c : Fin 27, actO (pm 7 c) (odec 7) = odec (rp 7 c) ∧
    act (pm 7 c) (dec c) = dec (rc 7 c) := by
  decide +kernel

lemma rep_ok_8 : ∀ c : Fin 27, actO (pm 8 c) (odec 8) = odec (rp 8 c) ∧
    act (pm 8 c) (dec c) = dec (rc 8 c) := by
  decide +kernel

lemma rep_ok_9 : ∀ c : Fin 27, actO (pm 9 c) (odec 9) = odec (rp 9 c) ∧
    act (pm 9 c) (dec c) = dec (rc 9 c) := by
  decide +kernel

lemma rep_ok_10 : ∀ c : Fin 27, actO (pm 10 c) (odec 10) = odec (rp 10 c) ∧
    act (pm 10 c) (dec c) = dec (rc 10 c) := by
  decide +kernel

lemma rep_ok_11 : ∀ c : Fin 27, actO (pm 11 c) (odec 11) = odec (rp 11 c) ∧
    act (pm 11 c) (dec c) = dec (rc 11 c) := by
  decide +kernel

lemma rep_ok_12 : ∀ c : Fin 27, actO (pm 12 c) (odec 12) = odec (rp 12 c) ∧
    act (pm 12 c) (dec c) = dec (rc 12 c) := by
  decide +kernel

lemma rep_ok_13 : ∀ c : Fin 27, actO (pm 13 c) (odec 13) = odec (rp 13 c) ∧
    act (pm 13 c) (dec c) = dec (rc 13 c) := by
  decide +kernel

lemma rep_ok_14 : ∀ c : Fin 27, actO (pm 14 c) (odec 14) = odec (rp 14 c) ∧
    act (pm 14 c) (dec c) = dec (rc 14 c) := by
  decide +kernel

lemma rep_ok_15 : ∀ c : Fin 27, actO (pm 15 c) (odec 15) = odec (rp 15 c) ∧
    act (pm 15 c) (dec c) = dec (rc 15 c) := by
  decide +kernel

lemma rep_ok_16 : ∀ c : Fin 27, actO (pm 16 c) (odec 16) = odec (rp 16 c) ∧
    act (pm 16 c) (dec c) = dec (rc 16 c) := by
  decide +kernel

lemma rep_ok_17 : ∀ c : Fin 27, actO (pm 17 c) (odec 17) = odec (rp 17 c) ∧
    act (pm 17 c) (dec c) = dec (rc 17 c) := by
  decide +kernel

lemma rep_ok_18 : ∀ c : Fin 27, actO (pm 18 c) (odec 18) = odec (rp 18 c) ∧
    act (pm 18 c) (dec c) = dec (rc 18 c) := by
  decide +kernel

lemma rep_ok_19 : ∀ c : Fin 27, actO (pm 19 c) (odec 19) = odec (rp 19 c) ∧
    act (pm 19 c) (dec c) = dec (rc 19 c) := by
  decide +kernel

lemma rep_ok_20 : ∀ c : Fin 27, actO (pm 20 c) (odec 20) = odec (rp 20 c) ∧
    act (pm 20 c) (dec c) = dec (rc 20 c) := by
  decide +kernel

lemma rep_ok_21 : ∀ c : Fin 27, actO (pm 21 c) (odec 21) = odec (rp 21 c) ∧
    act (pm 21 c) (dec c) = dec (rc 21 c) := by
  decide +kernel

lemma rep_ok_22 : ∀ c : Fin 27, actO (pm 22 c) (odec 22) = odec (rp 22 c) ∧
    act (pm 22 c) (dec c) = dec (rc 22 c) := by
  decide +kernel

lemma rep_ok_23 : ∀ c : Fin 27, actO (pm 23 c) (odec 23) = odec (rp 23 c) ∧
    act (pm 23 c) (dec c) = dec (rc 23 c) := by
  decide +kernel

lemma rep_ok_24 : ∀ c : Fin 27, actO (pm 24 c) (odec 24) = odec (rp 24 c) ∧
    act (pm 24 c) (dec c) = dec (rc 24 c) := by
  decide +kernel

lemma rep_ok_25 : ∀ c : Fin 27, actO (pm 25 c) (odec 25) = odec (rp 25 c) ∧
    act (pm 25 c) (dec c) = dec (rc 25 c) := by
  decide +kernel

lemma rep_ok_26 : ∀ c : Fin 27, actO (pm 26 c) (odec 26) = odec (rp 26 c) ∧
    act (pm 26 c) (dec c) = dec (rc 26 c) := by
  decide +kernel

lemma rep_ok_27 : ∀ c : Fin 27, actO (pm 27 c) (odec 27) = odec (rp 27 c) ∧
    act (pm 27 c) (dec c) = dec (rc 27 c) := by
  decide +kernel

lemma rep_ok : ∀ p : Fin 28, ∀ c : Fin 27, actO (pm p c) (odec p) = odec (rp p c) ∧
    act (pm p c) (dec c) = dec (rc p c) := by
  intro p
  fin_cases p
  · exact rep_ok_0
  · exact rep_ok_1
  · exact rep_ok_2
  · exact rep_ok_3
  · exact rep_ok_4
  · exact rep_ok_5
  · exact rep_ok_6
  · exact rep_ok_7
  · exact rep_ok_8
  · exact rep_ok_9
  · exact rep_ok_10
  · exact rep_ok_11
  · exact rep_ok_12
  · exact rep_ok_13
  · exact rep_ok_14
  · exact rep_ok_15
  · exact rep_ok_16
  · exact rep_ok_17
  · exact rep_ok_18
  · exact rep_ok_19
  · exact rep_ok_20
  · exact rep_ok_21
  · exact rep_ok_22
  · exact rep_ok_23
  · exact rep_ok_24
  · exact rep_ok_25
  · exact rep_ok_26
  · exact rep_ok_27

set_option maxRecDepth 100000 in
def TL0 : List (List ℤ) :=
  [[0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1]]

set_option maxRecDepth 100000 in
def TL1 : List (List ℤ) :=
  [[6, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 6, 1],
    [6, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [6, 1, 2, 0, 1, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [6, 1, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1],
    [6, 1, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [2, 1, 2, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [2, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1],
    [6, 1, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 6, 1],
    [2, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 6, 1],
    [2, 1, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 6, 1],
    [6, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [6, 1, 1, 0, 1, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 2, 0, 6, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [6, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1],
    [2, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 2, 0, 6, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1],
    [0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 6, 1, 2, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1],
    [2, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 6, 1],
    [0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 6, 1, 2, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 6, 1],
    [0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 6, 1],
    [6, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 2, 1],
    [6, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1],
    [6, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 6, 1],
    [2, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1],
    [0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 2, 0, 2, 1],
    [0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 6, 1],
    [2, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 6, 1],
    [0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 6, 1],
    [0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 6, 1]]

set_option maxRecDepth 100000 in
def TL2 : List (List ℤ) :=
  [[12, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 12, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 12, 1],
    [20, 3, 3, 0, 3, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 6, 1],
    [16, 1, 4, 0, 1, 0, 1, 0, 4, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 8, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 6, 1],
    [16, 1, 1, 0, 4, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 8, 1],
    [12, 1, 3, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 3, 0, 1, 0, 0, 0, 1, 0, 12, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 6, 1],
    [8, 1, 4, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 16, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 6, 1],
    [8, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 12, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 8, 1],
    [12, 1, 1, 0, 3, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 12, 1],
    [8, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 8, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 12, 1],
    [8, 1, 1, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 16, 1],
    [16, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 4, 0, 8, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 6, 1],
    [12, 1, 1, 0, 1, 0, 1, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 0, 12, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 6, 1],
    [12, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 8, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 8, 1],
    [8, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 4, 0, 16, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 6, 1],
    [6, 1, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 0, 20, 3, 3, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 1, 0, 6, 1],
    [6, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 16, 1, 4, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 8, 1],
    [8, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 8, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 12, 1],
    [6, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 12, 1, 3, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 0, 1, 0, 1, 0, 1, 0, 12, 1],
    [6, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 8, 1, 4, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 16, 1],
    [16, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 1, 0, 8, 1],
    [12, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 8, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 8, 1],
    [12, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 3, 0, 1, 0, 12, 1],
    [8, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 12, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 8, 1],
    [6, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 16, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 1, 0, 4, 0, 8, 1],
    [6, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 12, 1, 1, 0, 0, 0, 1, 0, 3, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 3, 0, 12, 1],
    [8, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 4, 0, 1, 0, 16, 1],
    [6, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 8, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 4, 0, 1, 0, 1, 0, 4, 0, 16, 1],
    [6, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 1, 0, 6, 1, 1, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 20, 3]]

set_option maxRecDepth 100000 in
def TL3 : List (List ℤ) :=
  [[34, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 34, 3, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 34, 3],
    [54, 5, 3, 0, 3, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 1, 0, 20, 3, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 20, 3],
    [38, 3, 6, 0, 1, 0, 1, 0, 6, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 26, 3, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 20, 3],
    [38, 3, 1, 0, 6, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 0, 1, 0, 20, 3, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 26, 3],
    [34, 3, 5, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 5, 0, 1, 0, 0, 0, 1, 0, 34, 3, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 20, 3],
    [26, 3, 6, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 38, 3, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 20, 3],
    [26, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 34, 3, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 26, 3],
    [34, 3, 1, 0, 5, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 20, 3, 1, 0, 0, 0, 0, 0, 1, 0, 5, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 34, 3],
    [26, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 26, 3, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 34, 3],
    [26, 3, 1, 0, 6, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 0, 0, 0, 0, 0, 1, 0, 20, 3, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 38, 3],
    [38, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 6, 0, 26, 3, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 20, 3],
    [34, 3, 1, 0, 1, 0, 1, 0, 5, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 5, 0, 34, 3, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 20, 3],
    [34, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 26, 3, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 26, 3],
    [26, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 6, 0, 1, 0, 0, 0, 6, 0, 38, 3, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 20, 3],
    [20, 3, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 0, 54, 5, 3, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 1, 0, 20, 3],
    [20, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 38, 3, 6, 0, 0, 0, 1, 0, 6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 26, 3],
    [26, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 26, 3, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 34, 3],
    [20, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 34, 3, 5, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 5, 0, 1, 0, 1, 0, 1, 0, 34, 3],
    [20, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 26, 3, 6, 0, 0, 0, 0, 0, 6, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 38, 3],
    [38, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 20, 3, 1, 0, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 1, 0, 26, 3],
    [34, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 26, 3, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 26, 3],
    [34, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 1, 0, 20, 3, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0, 34, 3],
    [26, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 34, 3, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 26, 3],
    [20, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 38, 3, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 6, 0, 26, 3],
    [20, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 34, 3, 1, 0, 0, 0, 1, 0, 5, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 0, 34, 3],
    [26, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 20, 3, 1, 0, 0, 0, 0, 0, 1, 0, 6, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 6, 0, 1, 0, 38, 3],
    [20, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 26, 3, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 6, 0, 1, 0, 1, 0, 6, 0, 38, 3],
    [20, 3, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 1, 0, 20, 3, 1, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 54, 5]]

set_option maxRecDepth 100000 in
def TL4 : List (List ℤ) :=
  [[68, 5, 3, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 68, 5, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 68, 5],
    [116, 11, 9, 0, 9, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 9, 0, 0, 0, 0, 0, 3, 0, 54, 5, 3, 0, 0, 0, 0, 0, 3, 0, 9, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 54, 5],
    [76, 5, 12, 0, 3, 0, 3, 0, 10, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 60, 5, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 54, 5],
    [76, 5, 3, 0, 12, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 10, 0, 3, 0, 0, 0, 0, 0, 3, 0, 54, 5, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 60, 5],
    [68, 5, 9, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 9, 0, 3, 0, 0, 0, 3, 0, 68, 5, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 54, 5],
    [60, 5, 10, 0, 3, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 76, 5, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 54, 5],
    [60, 5, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 68, 5, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 60, 5],
    [68, 5, 3, 0, 9, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 54, 5, 3, 0, 0, 0, 0, 0, 3, 0, 9, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 68, 5],
    [60, 5, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 60, 5, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 68, 5],
    [60, 5, 3, 0, 10, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 12, 0, 3, 0, 0, 0, 0, 0, 3, 0, 54, 5, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 76, 5],
    [76, 5, 3, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 12, 0, 0, 0, 0, 0, 10, 0, 60, 5, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 54, 5],
    [68, 5, 3, 0, 3, 0, 3, 0, 9, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 9, 0, 68, 5, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 54, 5],
    [68, 5, 3, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 60, 5, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 60, 5],
    [60, 5, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 10, 0, 3, 0, 0, 0, 12, 0, 76, 5, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 54, 5],
    [54, 5, 3, 0, 3, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 9, 0, 116, 11, 9, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 3, 0, 3, 0, 54, 5],
    [54, 5, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 76, 5, 12, 0, 0, 0, 3, 0, 10, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 60, 5],
    [60, 5, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 60, 5, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 68, 5],
    [54, 5, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 68, 5, 9, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 9, 0, 3, 0, 3, 0, 3, 0, 68, 5],
    [54, 5, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 60, 5, 10, 0, 0, 0, 0, 0, 12, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 3, 0, 76, 5],
    [76, 5, 3, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 54, 5, 3, 0, 0, 0, 0, 0, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 10, 0, 3, 0, 60, 5],
    [68, 5, 3, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 60, 5, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 60, 5],
    [68, 5, 3, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 9, 0, 3, 0, 0, 0, 0, 0, 3, 0, 54, 5, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 9, 0, 3, 0, 68, 5],
    [60, 5, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 68, 5, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 60, 5],
    [54, 5, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 76, 5, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 3, 0, 10, 0, 60, 5],
    [54, 5, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 3, 0, 68, 5, 3, 0, 0, 0, 3, 0, 9, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 0, 9, 0, 68, 5],
    [60, 5, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 54, 5, 3, 0, 0, 0, 0, 0, 3, 0, 10, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 12, 0, 3, 0, 76, 5],
    [54, 5, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 3, 0, 60, 5, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 10, 0, 3, 0, 3, 0, 12, 0, 76, 5],
    [54, 5, 3, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 9, 0, 3, 0, 0, 0, 0, 0, 3, 0, 54, 5, 3, 0, 0, 0, 0, 0, 9, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 9, 0, 9, 0, 116, 11]]

set_option maxRecDepth 100000 in
def TL5 : List (List ℤ) :=
  [[158, 11, 5, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 158, 11, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 5, 0, 158, 11],
    [290, 21, 15, 0, 15, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 15, 0, 0, 0, 0, 0, 5, 0, 116, 11, 5, 0, 0, 0, 0, 0, 5, 0, 15, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 116, 11],
    [174, 11, 20, 0, 5, 0, 5, 0, 20, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 134, 11, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 116, 11],
    [174, 11, 5, 0, 20, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 20, 0, 5, 0, 0, 0, 0, 0, 5, 0, 116, 11, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 134, 11],
    [158, 11, 15, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 15, 0, 5, 0, 0, 0, 5, 0, 158, 11, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 116, 11],
    [134, 11, 20, 0, 5, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 174, 11, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 116, 11],
    [134, 11, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 158, 11, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 134, 11],
    [158, 11, 5, 0, 15, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 116, 11, 5, 0, 0, 0, 0, 0, 5, 0, 15, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 5, 0, 158, 11],
    [134, 11, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 134, 11, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 5, 0, 158, 11],
    [134, 11, 5, 0, 20, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 20, 0, 5, 0, 0, 0, 0, 0, 5, 0, 116, 11, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 5, 0, 174, 11],
    [174, 11, 5, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 20, 0, 0, 0, 0, 0, 20, 0, 134, 11, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 116, 11],
    [158, 11, 5, 0, 5, 0, 5, 0, 15, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 15, 0, 158, 11, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 116, 11],
    [158, 11, 5, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 134, 11, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 134, 11],
    [134, 11, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 20, 0, 5, 0, 0, 0, 20, 0, 174, 11, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 116, 11],
    [116, 11, 5, 0, 5, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 15, 0, 290, 21, 15, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 5, 0, 5, 0, 116, 11],
    [116, 11, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 174, 11, 20, 0, 0, 0, 5, 0, 20, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 134, 11],
    [134, 11, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 134, 11, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 5, 0, 158, 11],
    [116, 11, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 158, 11, 15, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 15, 0, 5, 0, 5, 0, 5, 0, 158, 11],
    [116, 11, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 134, 11, 20, 0, 0, 0, 0, 0, 20, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 5, 0, 174, 11],
    [174, 11, 5, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 116, 11, 5, 0, 0, 0, 0, 0, 5, 0, 20, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 20, 0, 5, 0, 134, 11],
    [158, 11, 5, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 134, 11, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 134, 11],
    [158, 11, 5, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 15, 0, 5, 0, 0, 0, 0, 0, 5, 0, 116, 11, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 15, 0, 5, 0, 158, 11],
    [134, 11, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 158, 11, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 134, 11],
    [116, 11, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 174, 11, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 5, 0, 20, 0, 134, 11],
    [116, 11, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 5, 0, 0, 0, 5, 0, 158, 11, 5, 0, 0, 0, 5, 0, 15, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 5, 0, 15, 0, 158, 11],
    [134, 11, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 116, 11, 5, 0, 0, 0, 0, 0, 5, 0, 20, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 20, 0, 5, 0, 174, 11],
    [116, 11, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 0, 0, 5, 0, 134, 11, 5, 0, 0, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 20, 0, 5, 0, 5, 0, 20, 0, 174, 11],
    [116, 11, 5, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 15, 0, 5, 0, 0, 0, 0, 0, 5, 0, 116, 11, 5, 0, 0, 0, 0, 0, 15, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 5, 0, 15, 0, 15, 0, 290, 21]]

set_option maxRecDepth 100000 in
def TL6 : List (List ℤ) :=
  [[360, 21, 11, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 360, 21, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 11, 0, 360, 21],
    [632, 43, 33, 0, 33, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 33, 0, 0, 0, 0, 0, 11, 0, 290, 21, 11, 0, 0, 0, 0, 0, 11, 0, 33, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 290, 21],
    [392, 21, 42, 0, 11, 0, 11, 0, 36, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 11, 0, 320, 21, 11, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 290, 21],
    [392, 21, 11, 0, 42, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 36, 0, 11, 0, 0, 0, 0, 0, 11, 0, 290, 21, 11, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 320, 21],
    [360, 21, 31, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 31, 0, 11, 0, 0, 0, 11, 0, 360, 21, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 290, 21],
    [320, 21, 36, 0, 11, 0, 0, 0, 42, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 392, 21, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 290, 21],
    [320, 21, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 360, 21, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 320, 21],
    [360, 21, 11, 0, 31, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 11, 0, 290, 21, 11, 0, 0, 0, 0, 0, 11, 0, 31, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 11, 0, 360, 21],
    [320, 21, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 11, 0, 320, 21, 11, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 11, 0, 360, 21],
    [320, 21, 11, 0, 36, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 42, 0, 11, 0, 0, 0, 0, 0, 11, 0, 290, 21, 11, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 11, 0, 392, 21],
    [392, 21, 11, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 42, 0, 0, 0, 0, 0, 36, 0, 320, 21, 11, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 290, 21],
    [360, 21, 11, 0, 11, 0, 11, 0, 31, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 31, 0, 360, 21, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 290, 21],
    [360, 21, 11, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 11, 0, 320, 21, 11, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 320, 21],
    [320, 21, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 36, 0, 11, 0, 0, 0, 42, 0, 392, 21, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 290, 21],
    [290, 21, 11, 0, 11, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 33, 0, 632, 43, 33, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 33, 0, 0, 0, 11, 0, 11, 0, 290, 21],
    [290, 21, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 392, 21, 42, 0, 0, 0, 11, 0, 36, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 320, 21],
    [320, 21, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 11, 0, 320, 21, 11, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 11, 0, 360, 21],
    [290, 21, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 360, 21, 31, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 31, 0, 11, 0, 11, 0, 11, 0, 360, 21],
    [290, 21, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 11, 0, 320, 21, 36, 0, 0, 0, 0, 0, 42, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 11, 0, 392, 21],
    [392, 21, 11, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 11, 0, 290, 21, 11, 0, 0, 0, 0, 0, 11, 0, 42, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 36, 0, 11, 0, 320, 21],
    [360, 21, 11, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 11, 0, 320, 21, 11, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 320, 21],
    [360, 21, 11, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 31, 0, 11, 0, 0, 0, 0, 0, 11, 0, 290, 21, 11, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 31, 0, 11, 0, 360, 21],
    [320, 21, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 360, 21, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 320, 21],
    [290, 21, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 392, 21, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 0, 0, 0, 0, 42, 0, 0, 0, 11, 0, 36, 0, 320, 21],
    [290, 21, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 11, 0, 0, 0, 11, 0, 360, 21, 11, 0, 0, 0, 11, 0, 31, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 11, 0, 31, 0, 360, 21],
    [320, 21, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 11, 0, 290, 21, 11, 0, 0, 0, 0, 0, 11, 0, 36, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 42, 0, 11, 0, 392, 21],
    [290, 21, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 11, 0, 320, 21, 11, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 36, 0, 11, 0, 11, 0, 42, 0, 392, 21],
    [290, 21, 11, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 33, 0, 11, 0, 0, 0, 0, 0, 11, 0, 290, 21, 11, 0, 0, 0, 0, 0, 33, 0, 11, 0, 0, 0, 11, 0, 0, 0, 11, 0, 11, 0, 33, 0, 33, 0, 632, 43]]

set_option maxRecDepth 100000 in
def TL7 : List (List ℤ) :=
  [[786, 43, 21, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 786, 43, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 21, 0, 786, 43],
    [1454, 85, 63, 0, 63, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 63, 0, 0, 0, 0, 0, 21, 0, 632, 43, 21, 0, 0, 0, 0, 0, 21, 0, 63, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 632, 43],
    [850, 43, 78, 0, 21, 0, 21, 0, 74, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 21, 0, 698, 43, 21, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 632, 43],
    [850, 43, 21, 0, 78, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 74, 0, 21, 0, 0, 0, 0, 0, 21, 0, 632, 43, 21, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 698, 43],
    [786, 43, 57, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 57, 0, 21, 0, 0, 0, 21, 0, 786, 43, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 632, 43],
    [698, 43, 74, 0, 21, 0, 0, 0, 78, 0, 0, 0, 0, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 850, 43, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 632, 43],
    [698, 43, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 786, 43, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 698, 43],
    [786, 43, 21, 0, 57, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 21, 0, 632, 43, 21, 0, 0, 0, 0, 0, 21, 0, 57, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 21, 0, 786, 43],
    [698, 43, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 21, 0, 698, 43, 21, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 21, 0, 786, 43],
    [698, 43, 21, 0, 74, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 78, 0, 21, 0, 0, 0, 0, 0, 21, 0, 632, 43, 21, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 21, 0, 850, 43],
    [850, 43, 21, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 78, 0, 0, 0, 0, 0, 74, 0, 698, 43, 21, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 632, 43],
    [786, 43, 21, 0, 21, 0, 21, 0, 57, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 57, 0, 786, 43, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 632, 43],
    [786, 43, 21, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 21, 0, 698, 43, 21, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 698, 43],
    [698, 43, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 74, 0, 21, 0, 0, 0, 78, 0, 850, 43, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 632, 43],
    [632, 43, 21, 0, 21, 0, 0, 0, 63, 0, 0, 0, 0, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 63, 0, 1454, 85, 63, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 21, 0, 21, 0, 632, 43],
    [632, 43, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 850, 43, 78, 0, 0, 0, 21, 0, 74, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 698, 43],
    [698, 43, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 21, 0, 698, 43, 21, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 21, 0, 786, 43],
    [632, 43, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 786, 43, 57, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 57, 0, 21, 0, 21, 0, 21, 0, 786, 43],
    [632, 43, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 21, 0, 698, 43, 74, 0, 0, 0, 0, 0, 78, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 21, 0, 850, 43],
    [850, 43, 21, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 21, 0, 632, 43, 21, 0, 0, 0, 0, 0, 21, 0, 78, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 74, 0, 21, 0, 698, 43],
    [786, 43, 21, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 21, 0, 698, 43, 21, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 698, 43],
    [786, 43, 21, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 57, 0, 21, 0, 0, 0, 0, 0, 21, 0, 632, 43, 21, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 57, 0, 21, 0, 786, 43],
    [698, 43, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 786, 43, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 698, 43],
    [632, 43, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 850, 43, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 0, 0, 0, 0, 78, 0, 0, 0, 21, 0, 74, 0, 698, 43],
    [632, 43, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 21, 0, 21, 0, 0, 0, 21, 0, 786, 43, 21, 0, 0, 0, 21, 0, 57, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 21, 0, 57, 0, 786, 43],
    [698, 43, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 21, 0, 632, 43, 21, 0, 0, 0, 0, 0, 21, 0, 74, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 78, 0, 21, 0, 850, 43],
    [632, 43, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 0, 0, 21, 0, 698, 43, 21, 0, 0, 0, 0, 0, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 74, 0, 21, 0, 21, 0, 78, 0, 850, 43],
    [632, 43, 21, 0, 21, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 63, 0, 21, 0, 0, 0, 0, 0, 21, 0, 632, 43, 21, 0, 0, 0, 0, 0, 63, 0, 21, 0, 0, 0, 21, 0, 0, 0, 21, 0, 21, 0, 63, 0, 63, 0, 1454, 85]]

set_option maxRecDepth 100000 in
def TL8 : List (List ℤ) :=
  [[1748, 85, 43, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 1748, 85, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 43, 0, 1748, 85],
    [3180, 171, 129, 0, 129, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 129, 0, 0, 0, 0, 0, 43, 0, 1454, 85, 43, 0, 0, 0, 0, 0, 43, 0, 129, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 1454, 85],
    [1876, 85, 160, 0, 43, 0, 43, 0, 142, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1580, 85, 43, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 1454, 85],
    [1876, 85, 43, 0, 160, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 142, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1454, 85, 43, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 1580, 85],
    [1748, 85, 117, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 117, 0, 43, 0, 0, 0, 43, 0, 1748, 85, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 1454, 85],
    [1580, 85, 142, 0, 43, 0, 0, 0, 160, 0, 0, 0, 0, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 1876, 85, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 1454, 85],
    [1580, 85, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 1748, 85, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 1580, 85],
    [1748, 85, 43, 0, 117, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1454, 85, 43, 0, 0, 0, 0, 0, 43, 0, 117, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 43, 0, 1748, 85],
    [1580, 85, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1580, 85, 43, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 43, 0, 1748, 85],
    [1580, 85, 43, 0, 142, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 160, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1454, 85, 43, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 43, 0, 1876, 85],
    [1876, 85, 43, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 160, 0, 0, 0, 0, 0, 142, 0, 1580, 85, 43, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 1454, 85],
    [1748, 85, 43, 0, 43, 0, 43, 0, 117, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 117, 0, 1748, 85, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 1454, 85],
    [1748, 85, 43, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1580, 85, 43, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 1580, 85],
    [1580, 85, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 142, 0, 43, 0, 0, 0, 160, 0, 1876, 85, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 1454, 85],
    [1454, 85, 43, 0, 43, 0, 0, 0, 129, 0, 0, 0, 0, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 129, 0, 3180, 171, 129, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 0, 0, 0, 0, 129, 0, 0, 0, 43, 0, 43, 0, 1454, 85],
    [1454, 85, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 1876, 85, 160, 0, 0, 0, 43, 0, 142, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 1580, 85],
    [1580, 85, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1580, 85, 43, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 43, 0, 1748, 85],
    [1454, 85, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 1748, 85, 117, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 117, 0, 43, 0, 43, 0, 43, 0, 1748, 85],
    [1454, 85, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1580, 85, 142, 0, 0, 0, 0, 0, 160, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 43, 0, 1876, 85],
    [1876, 85, 43, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1454, 85, 43, 0, 0, 0, 0, 0, 43, 0, 160, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 142, 0, 43, 0, 1580, 85],
    [1748, 85, 43, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1580, 85, 43, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 1580, 85],
    [1748, 85, 43, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 117, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1454, 85, 43, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 117, 0, 43, 0, 1748, 85],
    [1580, 85, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 1748, 85, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 1580, 85],
    [1454, 85, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 1876, 85, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 0, 0, 0, 0, 160, 0, 0, 0, 43, 0, 142, 0, 1580, 85],
    [1454, 85, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 43, 0, 43, 0, 0, 0, 43, 0, 1748, 85, 43, 0, 0, 0, 43, 0, 117, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 43, 0, 117, 0, 1748, 85],
    [1580, 85, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1454, 85, 43, 0, 0, 0, 0, 0, 43, 0, 142, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 160, 0, 43, 0, 1876, 85],
    [1454, 85, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1580, 85, 43, 0, 0, 0, 0, 0, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 142, 0, 43, 0, 43, 0, 160, 0, 1876, 85],
    [1454, 85, 43, 0, 43, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 129, 0, 43, 0, 0, 0, 0, 0, 43, 0, 1454, 85, 43, 0, 0, 0, 0, 0, 129, 0, 43, 0, 0, 0, 43, 0, 0, 0, 43, 0, 43, 0, 129, 0, 129, 0, 3180, 171]]

def TLs : Fin 9 → List (List ℤ) := ![TL0, TL1, TL2, TL3, TL4, TL5, TL6, TL7, TL8]

def tabk (t : Fin 9) (p : Fin 28) (c : Fin 27) (k : ℕ) : ℤ :=
  if k ≤ 1 then ((TLs t).getD p.val []).getD (2 * c.val + k) 0 else 0

lemma tab_zero : ∀ p : Fin 28, ∀ c : Fin 27, ∀ k : Fin 2,
    (if k.val + rowExc (odec p) (dec c) none = 1 then 1 else 0 : ℤ) = tabk 0 p c k.val := by
  decide +kernel

lemma tsym1 : ∀ p : Fin 28, ∀ c : Fin 27, ∀ k : Fin 2, tabk 1 p c k.val = tabk 1 (rp p c) (rc p c) k.val := by
  decide +kernel

lemma tsym2 : ∀ p : Fin 28, ∀ c : Fin 27, ∀ k : Fin 2, tabk 2 p c k.val = tabk 2 (rp p c) (rc p c) k.val := by
  decide +kernel

lemma tsym3 : ∀ p : Fin 28, ∀ c : Fin 27, ∀ k : Fin 2, tabk 3 p c k.val = tabk 3 (rp p c) (rc p c) k.val := by
  decide +kernel

lemma tsym4 : ∀ p : Fin 28, ∀ c : Fin 27, ∀ k : Fin 2, tabk 4 p c k.val = tabk 4 (rp p c) (rc p c) k.val := by
  decide +kernel

lemma tsym5 : ∀ p : Fin 28, ∀ c : Fin 27, ∀ k : Fin 2, tabk 5 p c k.val = tabk 5 (rp p c) (rc p c) k.val := by
  decide +kernel

lemma tsym6 : ∀ p : Fin 28, ∀ c : Fin 27, ∀ k : Fin 2, tabk 6 p c k.val = tabk 6 (rp p c) (rc p c) k.val := by
  decide +kernel

lemma tsym7 : ∀ p : Fin 28, ∀ c : Fin 27, ∀ k : Fin 2, tabk 7 p c k.val = tabk 7 (rp p c) (rc p c) k.val := by
  decide +kernel

lemma tsym8 : ∀ p : Fin 28, ∀ c : Fin 27, ∀ k : Fin 2, tabk 8 p c k.val = tabk 8 (rp p c) (rc p c) k.val := by
  decide +kernel

lemma tsym (t : Fin 8) : ∀ p : Fin 28, ∀ c : Fin 27, ∀ k : Fin 2,
    tabk t.succ p c k.val = tabk t.succ (rp p c) (rc p c) k.val := by
  fin_cases t
  · exact tsym1
  · exact tsym2
  · exact tsym3
  · exact tsym4
  · exact tsym5
  · exact tsym6
  · exact tsym7
  · exact tsym8

def REPS : List (Fin 28 × Fin 27) := [((0 : Fin 28), (0 : Fin 27)), ((0 : Fin 28), (1 : Fin 27)), ((0 : Fin 28), (3 : Fin 27)), ((0 : Fin 28), (4 : Fin 27)), ((0 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (0 : Fin 27)), ((1 : Fin 28), (1 : Fin 27)), ((1 : Fin 28), (3 : Fin 27))] ++ ([((1 : Fin 28), (4 : Fin 27)), ((1 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (9 : Fin 27)), ((1 : Fin 28), (10 : Fin 27)), ((1 : Fin 28), (11 : Fin 27)), ((1 : Fin 28), (12 : Fin 27)), ((1 : Fin 28), (13 : Fin 27)), ((1 : Fin 28), (14 : Fin 27))] ++ ([((1 : Fin 28), (15 : Fin 27)), ((1 : Fin 28), (16 : Fin 27)), ((1 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (0 : Fin 27)), ((2 : Fin 28), (1 : Fin 27)), ((2 : Fin 28), (2 : Fin 27)), ((2 : Fin 28), (3 : Fin 27)), ((2 : Fin 28), (4 : Fin 27))] ++ ([((2 : Fin 28), (5 : Fin 27)), ((2 : Fin 28), (6 : Fin 27)), ((2 : Fin 28), (7 : Fin 27)), ((2 : Fin 28), (8 : Fin 27)), ((2 : Fin 28), (9 : Fin 27)), ((2 : Fin 28), (10 : Fin 27)), ((2 : Fin 28), (11 : Fin 27)), ((2 : Fin 28), (12 : Fin 27))] ++ ([((2 : Fin 28), (13 : Fin 27)), ((2 : Fin 28), (14 : Fin 27)), ((2 : Fin 28), (15 : Fin 27)), ((2 : Fin 28), (16 : Fin 27)), ((2 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (18 : Fin 27)), ((2 : Fin 28), (19 : Fin 27)), ((2 : Fin 28), (20 : Fin 27))] ++ ([((2 : Fin 28), (21 : Fin 27)), ((2 : Fin 28), (22 : Fin 27)), ((2 : Fin 28), (23 : Fin 27)), ((2 : Fin 28), (24 : Fin 27)), ((2 : Fin 28), (25 : Fin 27)), ((2 : Fin 28), (26 : Fin 27)), ((4 : Fin 28), (0 : Fin 27)), ((4 : Fin 28), (1 : Fin 27))] ++ ([((4 : Fin 28), (2 : Fin 27)), ((4 : Fin 28), (3 : Fin 27)), ((4 : Fin 28), (4 : Fin 27)), ((4 : Fin 28), (5 : Fin 27)), ((4 : Fin 28), (6 : Fin 27)), ((4 : Fin 28), (7 : Fin 27)), ((4 : Fin 28), (8 : Fin 27)), ((4 : Fin 28), (9 : Fin 27))] ++ ([((4 : Fin 28), (10 : Fin 27)), ((4 : Fin 28), (11 : Fin 27)), ((4 : Fin 28), (12 : Fin 27)), ((4 : Fin 28), (13 : Fin 27)), ((4 : Fin 28), (14 : Fin 27)), ((4 : Fin 28), (15 : Fin 27)), ((4 : Fin 28), (16 : Fin 27)), ((4 : Fin 28), (17 : Fin 27))] ++ ([((4 : Fin 28), (18 : Fin 27)), ((4 : Fin 28), (19 : Fin 27)), ((4 : Fin 28), (20 : Fin 27)), ((4 : Fin 28), (21 : Fin 27)), ((4 : Fin 28), (22 : Fin 27)), ((4 : Fin 28), (23 : Fin 27)), ((4 : Fin 28), (24 : Fin 27)), ((4 : Fin 28), (25 : Fin 27))] ++ ([((4 : Fin 28), (26 : Fin 27)), ((5 : Fin 28), (0 : Fin 27)), ((5 : Fin 28), (1 : Fin 27)), ((5 : Fin 28), (2 : Fin 27)), ((5 : Fin 28), (3 : Fin 27)), ((5 : Fin 28), (4 : Fin 27)), ((5 : Fin 28), (5 : Fin 27)), ((5 : Fin 28), (6 : Fin 27))] ++ ([((5 : Fin 28), (7 : Fin 27)), ((5 : Fin 28), (8 : Fin 27)), ((5 : Fin 28), (9 : Fin 27)), ((5 : Fin 28), (10 : Fin 27)), ((5 : Fin 28), (11 : Fin 27)), ((5 : Fin 28), (12 : Fin 27)), ((5 : Fin 28), (13 : Fin 27)), ((5 : Fin 28), (14 : Fin 27))] ++ ([((5 : Fin 28), (15 : Fin 27)), ((5 : Fin 28), (16 : Fin 27)), ((5 : Fin 28), (17 : Fin 27)), ((5 : Fin 28), (18 : Fin 27)), ((5 : Fin 28), (19 : Fin 27)), ((5 : Fin 28), (20 : Fin 27)), ((5 : Fin 28), (21 : Fin 27)), ((5 : Fin 28), (22 : Fin 27))] ++ ([((5 : Fin 28), (23 : Fin 27)), ((5 : Fin 28), (24 : Fin 27)), ((5 : Fin 28), (25 : Fin 27)), ((5 : Fin 28), (26 : Fin 27)), ((6 : Fin 28), (0 : Fin 27)), ((6 : Fin 28), (1 : Fin 27)), ((6 : Fin 28), (2 : Fin 27)), ((6 : Fin 28), (3 : Fin 27))] ++ ([((6 : Fin 28), (4 : Fin 27)), ((6 : Fin 28), (5 : Fin 27)), ((6 : Fin 28), (6 : Fin 27)), ((6 : Fin 28), (7 : Fin 27)), ((6 : Fin 28), (8 : Fin 27)), ((6 : Fin 28), (9 : Fin 27)), ((6 : Fin 28), (10 : Fin 27)), ((6 : Fin 28), (11 : Fin 27))] ++ ([((6 : Fin 28), (12 : Fin 27)), ((6 : Fin 28), (13 : Fin 27)), ((6 : Fin 28), (14 : Fin 27)), ((6 : Fin 28), (15 : Fin 27)), ((6 : Fin 28), (16 : Fin 27)), ((6 : Fin 28), (17 : Fin 27)), ((6 : Fin 28), (18 : Fin 27)), ((6 : Fin 28), (19 : Fin 27))] ++ ([((6 : Fin 28), (20 : Fin 27)), ((6 : Fin 28), (21 : Fin 27)), ((6 : Fin 28), (22 : Fin 27)), ((6 : Fin 28), (23 : Fin 27)), ((6 : Fin 28), (24 : Fin 27)), ((6 : Fin 28), (25 : Fin 27)), ((6 : Fin 28), (26 : Fin 27))])))))))))))))))

lemma rstep0_0 : ∀ pc ∈ ([((0 : Fin 28), (0 : Fin 27)), ((0 : Fin 28), (1 : Fin 27)), ((0 : Fin 28), (3 : Fin 27)), ((0 : Fin 28), (4 : Fin 27)), ((0 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (0 : Fin 27)), ((1 : Fin 28), (1 : Fin 27)), ((1 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_1 : ∀ pc ∈ ([((1 : Fin 28), (4 : Fin 27)), ((1 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (9 : Fin 27)), ((1 : Fin 28), (10 : Fin 27)), ((1 : Fin 28), (11 : Fin 27)), ((1 : Fin 28), (12 : Fin 27)), ((1 : Fin 28), (13 : Fin 27)), ((1 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_2 : ∀ pc ∈ ([((1 : Fin 28), (15 : Fin 27)), ((1 : Fin 28), (16 : Fin 27)), ((1 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (0 : Fin 27)), ((2 : Fin 28), (1 : Fin 27)), ((2 : Fin 28), (2 : Fin 27)), ((2 : Fin 28), (3 : Fin 27)), ((2 : Fin 28), (4 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_3 : ∀ pc ∈ ([((2 : Fin 28), (5 : Fin 27)), ((2 : Fin 28), (6 : Fin 27)), ((2 : Fin 28), (7 : Fin 27)), ((2 : Fin 28), (8 : Fin 27)), ((2 : Fin 28), (9 : Fin 27)), ((2 : Fin 28), (10 : Fin 27)), ((2 : Fin 28), (11 : Fin 27)), ((2 : Fin 28), (12 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_4 : ∀ pc ∈ ([((2 : Fin 28), (13 : Fin 27)), ((2 : Fin 28), (14 : Fin 27)), ((2 : Fin 28), (15 : Fin 27)), ((2 : Fin 28), (16 : Fin 27)), ((2 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (18 : Fin 27)), ((2 : Fin 28), (19 : Fin 27)), ((2 : Fin 28), (20 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_5 : ∀ pc ∈ ([((2 : Fin 28), (21 : Fin 27)), ((2 : Fin 28), (22 : Fin 27)), ((2 : Fin 28), (23 : Fin 27)), ((2 : Fin 28), (24 : Fin 27)), ((2 : Fin 28), (25 : Fin 27)), ((2 : Fin 28), (26 : Fin 27)), ((4 : Fin 28), (0 : Fin 27)), ((4 : Fin 28), (1 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_6 : ∀ pc ∈ ([((4 : Fin 28), (2 : Fin 27)), ((4 : Fin 28), (3 : Fin 27)), ((4 : Fin 28), (4 : Fin 27)), ((4 : Fin 28), (5 : Fin 27)), ((4 : Fin 28), (6 : Fin 27)), ((4 : Fin 28), (7 : Fin 27)), ((4 : Fin 28), (8 : Fin 27)), ((4 : Fin 28), (9 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_7 : ∀ pc ∈ ([((4 : Fin 28), (10 : Fin 27)), ((4 : Fin 28), (11 : Fin 27)), ((4 : Fin 28), (12 : Fin 27)), ((4 : Fin 28), (13 : Fin 27)), ((4 : Fin 28), (14 : Fin 27)), ((4 : Fin 28), (15 : Fin 27)), ((4 : Fin 28), (16 : Fin 27)), ((4 : Fin 28), (17 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_8 : ∀ pc ∈ ([((4 : Fin 28), (18 : Fin 27)), ((4 : Fin 28), (19 : Fin 27)), ((4 : Fin 28), (20 : Fin 27)), ((4 : Fin 28), (21 : Fin 27)), ((4 : Fin 28), (22 : Fin 27)), ((4 : Fin 28), (23 : Fin 27)), ((4 : Fin 28), (24 : Fin 27)), ((4 : Fin 28), (25 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_9 : ∀ pc ∈ ([((4 : Fin 28), (26 : Fin 27)), ((5 : Fin 28), (0 : Fin 27)), ((5 : Fin 28), (1 : Fin 27)), ((5 : Fin 28), (2 : Fin 27)), ((5 : Fin 28), (3 : Fin 27)), ((5 : Fin 28), (4 : Fin 27)), ((5 : Fin 28), (5 : Fin 27)), ((5 : Fin 28), (6 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_10 : ∀ pc ∈ ([((5 : Fin 28), (7 : Fin 27)), ((5 : Fin 28), (8 : Fin 27)), ((5 : Fin 28), (9 : Fin 27)), ((5 : Fin 28), (10 : Fin 27)), ((5 : Fin 28), (11 : Fin 27)), ((5 : Fin 28), (12 : Fin 27)), ((5 : Fin 28), (13 : Fin 27)), ((5 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_11 : ∀ pc ∈ ([((5 : Fin 28), (15 : Fin 27)), ((5 : Fin 28), (16 : Fin 27)), ((5 : Fin 28), (17 : Fin 27)), ((5 : Fin 28), (18 : Fin 27)), ((5 : Fin 28), (19 : Fin 27)), ((5 : Fin 28), (20 : Fin 27)), ((5 : Fin 28), (21 : Fin 27)), ((5 : Fin 28), (22 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_12 : ∀ pc ∈ ([((5 : Fin 28), (23 : Fin 27)), ((5 : Fin 28), (24 : Fin 27)), ((5 : Fin 28), (25 : Fin 27)), ((5 : Fin 28), (26 : Fin 27)), ((6 : Fin 28), (0 : Fin 27)), ((6 : Fin 28), (1 : Fin 27)), ((6 : Fin 28), (2 : Fin 27)), ((6 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_13 : ∀ pc ∈ ([((6 : Fin 28), (4 : Fin 27)), ((6 : Fin 28), (5 : Fin 27)), ((6 : Fin 28), (6 : Fin 27)), ((6 : Fin 28), (7 : Fin 27)), ((6 : Fin 28), (8 : Fin 27)), ((6 : Fin 28), (9 : Fin 27)), ((6 : Fin 28), (10 : Fin 27)), ((6 : Fin 28), (11 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_14 : ∀ pc ∈ ([((6 : Fin 28), (12 : Fin 27)), ((6 : Fin 28), (13 : Fin 27)), ((6 : Fin 28), (14 : Fin 27)), ((6 : Fin 28), (15 : Fin 27)), ((6 : Fin 28), (16 : Fin 27)), ((6 : Fin 28), (17 : Fin 27)), ((6 : Fin 28), (18 : Fin 27)), ((6 : Fin 28), (19 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep0_15 : ∀ pc ∈ ([((6 : Fin 28), (20 : Fin 27)), ((6 : Fin 28), (21 : Fin 27)), ((6 : Fin 28), (22 : Fin 27)), ((6 : Fin 28), (23 : Fin 27)), ((6 : Fin 28), (24 : Fin 27)), ((6 : Fin 28), (25 : Fin 27)), ((6 : Fin 28), (26 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel


lemma rstep1_0 : ∀ pc ∈ ([((0 : Fin 28), (0 : Fin 27)), ((0 : Fin 28), (1 : Fin 27)), ((0 : Fin 28), (3 : Fin 27)), ((0 : Fin 28), (4 : Fin 27)), ((0 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (0 : Fin 27)), ((1 : Fin 28), (1 : Fin 27)), ((1 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_1 : ∀ pc ∈ ([((1 : Fin 28), (4 : Fin 27)), ((1 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (9 : Fin 27)), ((1 : Fin 28), (10 : Fin 27)), ((1 : Fin 28), (11 : Fin 27)), ((1 : Fin 28), (12 : Fin 27)), ((1 : Fin 28), (13 : Fin 27)), ((1 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_2 : ∀ pc ∈ ([((1 : Fin 28), (15 : Fin 27)), ((1 : Fin 28), (16 : Fin 27)), ((1 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (0 : Fin 27)), ((2 : Fin 28), (1 : Fin 27)), ((2 : Fin 28), (2 : Fin 27)), ((2 : Fin 28), (3 : Fin 27)), ((2 : Fin 28), (4 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_3 : ∀ pc ∈ ([((2 : Fin 28), (5 : Fin 27)), ((2 : Fin 28), (6 : Fin 27)), ((2 : Fin 28), (7 : Fin 27)), ((2 : Fin 28), (8 : Fin 27)), ((2 : Fin 28), (9 : Fin 27)), ((2 : Fin 28), (10 : Fin 27)), ((2 : Fin 28), (11 : Fin 27)), ((2 : Fin 28), (12 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_4 : ∀ pc ∈ ([((2 : Fin 28), (13 : Fin 27)), ((2 : Fin 28), (14 : Fin 27)), ((2 : Fin 28), (15 : Fin 27)), ((2 : Fin 28), (16 : Fin 27)), ((2 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (18 : Fin 27)), ((2 : Fin 28), (19 : Fin 27)), ((2 : Fin 28), (20 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_5 : ∀ pc ∈ ([((2 : Fin 28), (21 : Fin 27)), ((2 : Fin 28), (22 : Fin 27)), ((2 : Fin 28), (23 : Fin 27)), ((2 : Fin 28), (24 : Fin 27)), ((2 : Fin 28), (25 : Fin 27)), ((2 : Fin 28), (26 : Fin 27)), ((4 : Fin 28), (0 : Fin 27)), ((4 : Fin 28), (1 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_6 : ∀ pc ∈ ([((4 : Fin 28), (2 : Fin 27)), ((4 : Fin 28), (3 : Fin 27)), ((4 : Fin 28), (4 : Fin 27)), ((4 : Fin 28), (5 : Fin 27)), ((4 : Fin 28), (6 : Fin 27)), ((4 : Fin 28), (7 : Fin 27)), ((4 : Fin 28), (8 : Fin 27)), ((4 : Fin 28), (9 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_7 : ∀ pc ∈ ([((4 : Fin 28), (10 : Fin 27)), ((4 : Fin 28), (11 : Fin 27)), ((4 : Fin 28), (12 : Fin 27)), ((4 : Fin 28), (13 : Fin 27)), ((4 : Fin 28), (14 : Fin 27)), ((4 : Fin 28), (15 : Fin 27)), ((4 : Fin 28), (16 : Fin 27)), ((4 : Fin 28), (17 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_8 : ∀ pc ∈ ([((4 : Fin 28), (18 : Fin 27)), ((4 : Fin 28), (19 : Fin 27)), ((4 : Fin 28), (20 : Fin 27)), ((4 : Fin 28), (21 : Fin 27)), ((4 : Fin 28), (22 : Fin 27)), ((4 : Fin 28), (23 : Fin 27)), ((4 : Fin 28), (24 : Fin 27)), ((4 : Fin 28), (25 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_9 : ∀ pc ∈ ([((4 : Fin 28), (26 : Fin 27)), ((5 : Fin 28), (0 : Fin 27)), ((5 : Fin 28), (1 : Fin 27)), ((5 : Fin 28), (2 : Fin 27)), ((5 : Fin 28), (3 : Fin 27)), ((5 : Fin 28), (4 : Fin 27)), ((5 : Fin 28), (5 : Fin 27)), ((5 : Fin 28), (6 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_10 : ∀ pc ∈ ([((5 : Fin 28), (7 : Fin 27)), ((5 : Fin 28), (8 : Fin 27)), ((5 : Fin 28), (9 : Fin 27)), ((5 : Fin 28), (10 : Fin 27)), ((5 : Fin 28), (11 : Fin 27)), ((5 : Fin 28), (12 : Fin 27)), ((5 : Fin 28), (13 : Fin 27)), ((5 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_11 : ∀ pc ∈ ([((5 : Fin 28), (15 : Fin 27)), ((5 : Fin 28), (16 : Fin 27)), ((5 : Fin 28), (17 : Fin 27)), ((5 : Fin 28), (18 : Fin 27)), ((5 : Fin 28), (19 : Fin 27)), ((5 : Fin 28), (20 : Fin 27)), ((5 : Fin 28), (21 : Fin 27)), ((5 : Fin 28), (22 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_12 : ∀ pc ∈ ([((5 : Fin 28), (23 : Fin 27)), ((5 : Fin 28), (24 : Fin 27)), ((5 : Fin 28), (25 : Fin 27)), ((5 : Fin 28), (26 : Fin 27)), ((6 : Fin 28), (0 : Fin 27)), ((6 : Fin 28), (1 : Fin 27)), ((6 : Fin 28), (2 : Fin 27)), ((6 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_13 : ∀ pc ∈ ([((6 : Fin 28), (4 : Fin 27)), ((6 : Fin 28), (5 : Fin 27)), ((6 : Fin 28), (6 : Fin 27)), ((6 : Fin 28), (7 : Fin 27)), ((6 : Fin 28), (8 : Fin 27)), ((6 : Fin 28), (9 : Fin 27)), ((6 : Fin 28), (10 : Fin 27)), ((6 : Fin 28), (11 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_14 : ∀ pc ∈ ([((6 : Fin 28), (12 : Fin 27)), ((6 : Fin 28), (13 : Fin 27)), ((6 : Fin 28), (14 : Fin 27)), ((6 : Fin 28), (15 : Fin 27)), ((6 : Fin 28), (16 : Fin 27)), ((6 : Fin 28), (17 : Fin 27)), ((6 : Fin 28), (18 : Fin 27)), ((6 : Fin 28), (19 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep1_15 : ∀ pc ∈ ([((6 : Fin 28), (20 : Fin 27)), ((6 : Fin 28), (21 : Fin 27)), ((6 : Fin 28), (22 : Fin 27)), ((6 : Fin 28), (23 : Fin 27)), ((6 : Fin 28), (24 : Fin 27)), ((6 : Fin 28), (25 : Fin 27)), ((6 : Fin 28), (26 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel


lemma rstep2_0 : ∀ pc ∈ ([((0 : Fin 28), (0 : Fin 27)), ((0 : Fin 28), (1 : Fin 27)), ((0 : Fin 28), (3 : Fin 27)), ((0 : Fin 28), (4 : Fin 27)), ((0 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (0 : Fin 27)), ((1 : Fin 28), (1 : Fin 27)), ((1 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_1 : ∀ pc ∈ ([((1 : Fin 28), (4 : Fin 27)), ((1 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (9 : Fin 27)), ((1 : Fin 28), (10 : Fin 27)), ((1 : Fin 28), (11 : Fin 27)), ((1 : Fin 28), (12 : Fin 27)), ((1 : Fin 28), (13 : Fin 27)), ((1 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_2 : ∀ pc ∈ ([((1 : Fin 28), (15 : Fin 27)), ((1 : Fin 28), (16 : Fin 27)), ((1 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (0 : Fin 27)), ((2 : Fin 28), (1 : Fin 27)), ((2 : Fin 28), (2 : Fin 27)), ((2 : Fin 28), (3 : Fin 27)), ((2 : Fin 28), (4 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_3 : ∀ pc ∈ ([((2 : Fin 28), (5 : Fin 27)), ((2 : Fin 28), (6 : Fin 27)), ((2 : Fin 28), (7 : Fin 27)), ((2 : Fin 28), (8 : Fin 27)), ((2 : Fin 28), (9 : Fin 27)), ((2 : Fin 28), (10 : Fin 27)), ((2 : Fin 28), (11 : Fin 27)), ((2 : Fin 28), (12 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_4 : ∀ pc ∈ ([((2 : Fin 28), (13 : Fin 27)), ((2 : Fin 28), (14 : Fin 27)), ((2 : Fin 28), (15 : Fin 27)), ((2 : Fin 28), (16 : Fin 27)), ((2 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (18 : Fin 27)), ((2 : Fin 28), (19 : Fin 27)), ((2 : Fin 28), (20 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_5 : ∀ pc ∈ ([((2 : Fin 28), (21 : Fin 27)), ((2 : Fin 28), (22 : Fin 27)), ((2 : Fin 28), (23 : Fin 27)), ((2 : Fin 28), (24 : Fin 27)), ((2 : Fin 28), (25 : Fin 27)), ((2 : Fin 28), (26 : Fin 27)), ((4 : Fin 28), (0 : Fin 27)), ((4 : Fin 28), (1 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_6 : ∀ pc ∈ ([((4 : Fin 28), (2 : Fin 27)), ((4 : Fin 28), (3 : Fin 27)), ((4 : Fin 28), (4 : Fin 27)), ((4 : Fin 28), (5 : Fin 27)), ((4 : Fin 28), (6 : Fin 27)), ((4 : Fin 28), (7 : Fin 27)), ((4 : Fin 28), (8 : Fin 27)), ((4 : Fin 28), (9 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_7 : ∀ pc ∈ ([((4 : Fin 28), (10 : Fin 27)), ((4 : Fin 28), (11 : Fin 27)), ((4 : Fin 28), (12 : Fin 27)), ((4 : Fin 28), (13 : Fin 27)), ((4 : Fin 28), (14 : Fin 27)), ((4 : Fin 28), (15 : Fin 27)), ((4 : Fin 28), (16 : Fin 27)), ((4 : Fin 28), (17 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_8 : ∀ pc ∈ ([((4 : Fin 28), (18 : Fin 27)), ((4 : Fin 28), (19 : Fin 27)), ((4 : Fin 28), (20 : Fin 27)), ((4 : Fin 28), (21 : Fin 27)), ((4 : Fin 28), (22 : Fin 27)), ((4 : Fin 28), (23 : Fin 27)), ((4 : Fin 28), (24 : Fin 27)), ((4 : Fin 28), (25 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_9 : ∀ pc ∈ ([((4 : Fin 28), (26 : Fin 27)), ((5 : Fin 28), (0 : Fin 27)), ((5 : Fin 28), (1 : Fin 27)), ((5 : Fin 28), (2 : Fin 27)), ((5 : Fin 28), (3 : Fin 27)), ((5 : Fin 28), (4 : Fin 27)), ((5 : Fin 28), (5 : Fin 27)), ((5 : Fin 28), (6 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_10 : ∀ pc ∈ ([((5 : Fin 28), (7 : Fin 27)), ((5 : Fin 28), (8 : Fin 27)), ((5 : Fin 28), (9 : Fin 27)), ((5 : Fin 28), (10 : Fin 27)), ((5 : Fin 28), (11 : Fin 27)), ((5 : Fin 28), (12 : Fin 27)), ((5 : Fin 28), (13 : Fin 27)), ((5 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_11 : ∀ pc ∈ ([((5 : Fin 28), (15 : Fin 27)), ((5 : Fin 28), (16 : Fin 27)), ((5 : Fin 28), (17 : Fin 27)), ((5 : Fin 28), (18 : Fin 27)), ((5 : Fin 28), (19 : Fin 27)), ((5 : Fin 28), (20 : Fin 27)), ((5 : Fin 28), (21 : Fin 27)), ((5 : Fin 28), (22 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_12 : ∀ pc ∈ ([((5 : Fin 28), (23 : Fin 27)), ((5 : Fin 28), (24 : Fin 27)), ((5 : Fin 28), (25 : Fin 27)), ((5 : Fin 28), (26 : Fin 27)), ((6 : Fin 28), (0 : Fin 27)), ((6 : Fin 28), (1 : Fin 27)), ((6 : Fin 28), (2 : Fin 27)), ((6 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_13 : ∀ pc ∈ ([((6 : Fin 28), (4 : Fin 27)), ((6 : Fin 28), (5 : Fin 27)), ((6 : Fin 28), (6 : Fin 27)), ((6 : Fin 28), (7 : Fin 27)), ((6 : Fin 28), (8 : Fin 27)), ((6 : Fin 28), (9 : Fin 27)), ((6 : Fin 28), (10 : Fin 27)), ((6 : Fin 28), (11 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_14 : ∀ pc ∈ ([((6 : Fin 28), (12 : Fin 27)), ((6 : Fin 28), (13 : Fin 27)), ((6 : Fin 28), (14 : Fin 27)), ((6 : Fin 28), (15 : Fin 27)), ((6 : Fin 28), (16 : Fin 27)), ((6 : Fin 28), (17 : Fin 27)), ((6 : Fin 28), (18 : Fin 27)), ((6 : Fin 28), (19 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep2_15 : ∀ pc ∈ ([((6 : Fin 28), (20 : Fin 27)), ((6 : Fin 28), (21 : Fin 27)), ((6 : Fin 28), (22 : Fin 27)), ((6 : Fin 28), (23 : Fin 27)), ((6 : Fin 28), (24 : Fin 27)), ((6 : Fin 28), (25 : Fin 27)), ((6 : Fin 28), (26 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel


lemma rstep3_0 : ∀ pc ∈ ([((0 : Fin 28), (0 : Fin 27)), ((0 : Fin 28), (1 : Fin 27)), ((0 : Fin 28), (3 : Fin 27)), ((0 : Fin 28), (4 : Fin 27)), ((0 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (0 : Fin 27)), ((1 : Fin 28), (1 : Fin 27)), ((1 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_1 : ∀ pc ∈ ([((1 : Fin 28), (4 : Fin 27)), ((1 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (9 : Fin 27)), ((1 : Fin 28), (10 : Fin 27)), ((1 : Fin 28), (11 : Fin 27)), ((1 : Fin 28), (12 : Fin 27)), ((1 : Fin 28), (13 : Fin 27)), ((1 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_2 : ∀ pc ∈ ([((1 : Fin 28), (15 : Fin 27)), ((1 : Fin 28), (16 : Fin 27)), ((1 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (0 : Fin 27)), ((2 : Fin 28), (1 : Fin 27)), ((2 : Fin 28), (2 : Fin 27)), ((2 : Fin 28), (3 : Fin 27)), ((2 : Fin 28), (4 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_3 : ∀ pc ∈ ([((2 : Fin 28), (5 : Fin 27)), ((2 : Fin 28), (6 : Fin 27)), ((2 : Fin 28), (7 : Fin 27)), ((2 : Fin 28), (8 : Fin 27)), ((2 : Fin 28), (9 : Fin 27)), ((2 : Fin 28), (10 : Fin 27)), ((2 : Fin 28), (11 : Fin 27)), ((2 : Fin 28), (12 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_4 : ∀ pc ∈ ([((2 : Fin 28), (13 : Fin 27)), ((2 : Fin 28), (14 : Fin 27)), ((2 : Fin 28), (15 : Fin 27)), ((2 : Fin 28), (16 : Fin 27)), ((2 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (18 : Fin 27)), ((2 : Fin 28), (19 : Fin 27)), ((2 : Fin 28), (20 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_5 : ∀ pc ∈ ([((2 : Fin 28), (21 : Fin 27)), ((2 : Fin 28), (22 : Fin 27)), ((2 : Fin 28), (23 : Fin 27)), ((2 : Fin 28), (24 : Fin 27)), ((2 : Fin 28), (25 : Fin 27)), ((2 : Fin 28), (26 : Fin 27)), ((4 : Fin 28), (0 : Fin 27)), ((4 : Fin 28), (1 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_6 : ∀ pc ∈ ([((4 : Fin 28), (2 : Fin 27)), ((4 : Fin 28), (3 : Fin 27)), ((4 : Fin 28), (4 : Fin 27)), ((4 : Fin 28), (5 : Fin 27)), ((4 : Fin 28), (6 : Fin 27)), ((4 : Fin 28), (7 : Fin 27)), ((4 : Fin 28), (8 : Fin 27)), ((4 : Fin 28), (9 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_7 : ∀ pc ∈ ([((4 : Fin 28), (10 : Fin 27)), ((4 : Fin 28), (11 : Fin 27)), ((4 : Fin 28), (12 : Fin 27)), ((4 : Fin 28), (13 : Fin 27)), ((4 : Fin 28), (14 : Fin 27)), ((4 : Fin 28), (15 : Fin 27)), ((4 : Fin 28), (16 : Fin 27)), ((4 : Fin 28), (17 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_8 : ∀ pc ∈ ([((4 : Fin 28), (18 : Fin 27)), ((4 : Fin 28), (19 : Fin 27)), ((4 : Fin 28), (20 : Fin 27)), ((4 : Fin 28), (21 : Fin 27)), ((4 : Fin 28), (22 : Fin 27)), ((4 : Fin 28), (23 : Fin 27)), ((4 : Fin 28), (24 : Fin 27)), ((4 : Fin 28), (25 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_9 : ∀ pc ∈ ([((4 : Fin 28), (26 : Fin 27)), ((5 : Fin 28), (0 : Fin 27)), ((5 : Fin 28), (1 : Fin 27)), ((5 : Fin 28), (2 : Fin 27)), ((5 : Fin 28), (3 : Fin 27)), ((5 : Fin 28), (4 : Fin 27)), ((5 : Fin 28), (5 : Fin 27)), ((5 : Fin 28), (6 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_10 : ∀ pc ∈ ([((5 : Fin 28), (7 : Fin 27)), ((5 : Fin 28), (8 : Fin 27)), ((5 : Fin 28), (9 : Fin 27)), ((5 : Fin 28), (10 : Fin 27)), ((5 : Fin 28), (11 : Fin 27)), ((5 : Fin 28), (12 : Fin 27)), ((5 : Fin 28), (13 : Fin 27)), ((5 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_11 : ∀ pc ∈ ([((5 : Fin 28), (15 : Fin 27)), ((5 : Fin 28), (16 : Fin 27)), ((5 : Fin 28), (17 : Fin 27)), ((5 : Fin 28), (18 : Fin 27)), ((5 : Fin 28), (19 : Fin 27)), ((5 : Fin 28), (20 : Fin 27)), ((5 : Fin 28), (21 : Fin 27)), ((5 : Fin 28), (22 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_12 : ∀ pc ∈ ([((5 : Fin 28), (23 : Fin 27)), ((5 : Fin 28), (24 : Fin 27)), ((5 : Fin 28), (25 : Fin 27)), ((5 : Fin 28), (26 : Fin 27)), ((6 : Fin 28), (0 : Fin 27)), ((6 : Fin 28), (1 : Fin 27)), ((6 : Fin 28), (2 : Fin 27)), ((6 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_13 : ∀ pc ∈ ([((6 : Fin 28), (4 : Fin 27)), ((6 : Fin 28), (5 : Fin 27)), ((6 : Fin 28), (6 : Fin 27)), ((6 : Fin 28), (7 : Fin 27)), ((6 : Fin 28), (8 : Fin 27)), ((6 : Fin 28), (9 : Fin 27)), ((6 : Fin 28), (10 : Fin 27)), ((6 : Fin 28), (11 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_14 : ∀ pc ∈ ([((6 : Fin 28), (12 : Fin 27)), ((6 : Fin 28), (13 : Fin 27)), ((6 : Fin 28), (14 : Fin 27)), ((6 : Fin 28), (15 : Fin 27)), ((6 : Fin 28), (16 : Fin 27)), ((6 : Fin 28), (17 : Fin 27)), ((6 : Fin 28), (18 : Fin 27)), ((6 : Fin 28), (19 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep3_15 : ∀ pc ∈ ([((6 : Fin 28), (20 : Fin 27)), ((6 : Fin 28), (21 : Fin 27)), ((6 : Fin 28), (22 : Fin 27)), ((6 : Fin 28), (23 : Fin 27)), ((6 : Fin 28), (24 : Fin 27)), ((6 : Fin 28), (25 : Fin 27)), ((6 : Fin 28), (26 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel


lemma rstep4_0 : ∀ pc ∈ ([((0 : Fin 28), (0 : Fin 27)), ((0 : Fin 28), (1 : Fin 27)), ((0 : Fin 28), (3 : Fin 27)), ((0 : Fin 28), (4 : Fin 27)), ((0 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (0 : Fin 27)), ((1 : Fin 28), (1 : Fin 27)), ((1 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_1 : ∀ pc ∈ ([((1 : Fin 28), (4 : Fin 27)), ((1 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (9 : Fin 27)), ((1 : Fin 28), (10 : Fin 27)), ((1 : Fin 28), (11 : Fin 27)), ((1 : Fin 28), (12 : Fin 27)), ((1 : Fin 28), (13 : Fin 27)), ((1 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_2 : ∀ pc ∈ ([((1 : Fin 28), (15 : Fin 27)), ((1 : Fin 28), (16 : Fin 27)), ((1 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (0 : Fin 27)), ((2 : Fin 28), (1 : Fin 27)), ((2 : Fin 28), (2 : Fin 27)), ((2 : Fin 28), (3 : Fin 27)), ((2 : Fin 28), (4 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_3 : ∀ pc ∈ ([((2 : Fin 28), (5 : Fin 27)), ((2 : Fin 28), (6 : Fin 27)), ((2 : Fin 28), (7 : Fin 27)), ((2 : Fin 28), (8 : Fin 27)), ((2 : Fin 28), (9 : Fin 27)), ((2 : Fin 28), (10 : Fin 27)), ((2 : Fin 28), (11 : Fin 27)), ((2 : Fin 28), (12 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_4 : ∀ pc ∈ ([((2 : Fin 28), (13 : Fin 27)), ((2 : Fin 28), (14 : Fin 27)), ((2 : Fin 28), (15 : Fin 27)), ((2 : Fin 28), (16 : Fin 27)), ((2 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (18 : Fin 27)), ((2 : Fin 28), (19 : Fin 27)), ((2 : Fin 28), (20 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_5 : ∀ pc ∈ ([((2 : Fin 28), (21 : Fin 27)), ((2 : Fin 28), (22 : Fin 27)), ((2 : Fin 28), (23 : Fin 27)), ((2 : Fin 28), (24 : Fin 27)), ((2 : Fin 28), (25 : Fin 27)), ((2 : Fin 28), (26 : Fin 27)), ((4 : Fin 28), (0 : Fin 27)), ((4 : Fin 28), (1 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_6 : ∀ pc ∈ ([((4 : Fin 28), (2 : Fin 27)), ((4 : Fin 28), (3 : Fin 27)), ((4 : Fin 28), (4 : Fin 27)), ((4 : Fin 28), (5 : Fin 27)), ((4 : Fin 28), (6 : Fin 27)), ((4 : Fin 28), (7 : Fin 27)), ((4 : Fin 28), (8 : Fin 27)), ((4 : Fin 28), (9 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_7 : ∀ pc ∈ ([((4 : Fin 28), (10 : Fin 27)), ((4 : Fin 28), (11 : Fin 27)), ((4 : Fin 28), (12 : Fin 27)), ((4 : Fin 28), (13 : Fin 27)), ((4 : Fin 28), (14 : Fin 27)), ((4 : Fin 28), (15 : Fin 27)), ((4 : Fin 28), (16 : Fin 27)), ((4 : Fin 28), (17 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_8 : ∀ pc ∈ ([((4 : Fin 28), (18 : Fin 27)), ((4 : Fin 28), (19 : Fin 27)), ((4 : Fin 28), (20 : Fin 27)), ((4 : Fin 28), (21 : Fin 27)), ((4 : Fin 28), (22 : Fin 27)), ((4 : Fin 28), (23 : Fin 27)), ((4 : Fin 28), (24 : Fin 27)), ((4 : Fin 28), (25 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_9 : ∀ pc ∈ ([((4 : Fin 28), (26 : Fin 27)), ((5 : Fin 28), (0 : Fin 27)), ((5 : Fin 28), (1 : Fin 27)), ((5 : Fin 28), (2 : Fin 27)), ((5 : Fin 28), (3 : Fin 27)), ((5 : Fin 28), (4 : Fin 27)), ((5 : Fin 28), (5 : Fin 27)), ((5 : Fin 28), (6 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_10 : ∀ pc ∈ ([((5 : Fin 28), (7 : Fin 27)), ((5 : Fin 28), (8 : Fin 27)), ((5 : Fin 28), (9 : Fin 27)), ((5 : Fin 28), (10 : Fin 27)), ((5 : Fin 28), (11 : Fin 27)), ((5 : Fin 28), (12 : Fin 27)), ((5 : Fin 28), (13 : Fin 27)), ((5 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_11 : ∀ pc ∈ ([((5 : Fin 28), (15 : Fin 27)), ((5 : Fin 28), (16 : Fin 27)), ((5 : Fin 28), (17 : Fin 27)), ((5 : Fin 28), (18 : Fin 27)), ((5 : Fin 28), (19 : Fin 27)), ((5 : Fin 28), (20 : Fin 27)), ((5 : Fin 28), (21 : Fin 27)), ((5 : Fin 28), (22 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_12 : ∀ pc ∈ ([((5 : Fin 28), (23 : Fin 27)), ((5 : Fin 28), (24 : Fin 27)), ((5 : Fin 28), (25 : Fin 27)), ((5 : Fin 28), (26 : Fin 27)), ((6 : Fin 28), (0 : Fin 27)), ((6 : Fin 28), (1 : Fin 27)), ((6 : Fin 28), (2 : Fin 27)), ((6 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_13 : ∀ pc ∈ ([((6 : Fin 28), (4 : Fin 27)), ((6 : Fin 28), (5 : Fin 27)), ((6 : Fin 28), (6 : Fin 27)), ((6 : Fin 28), (7 : Fin 27)), ((6 : Fin 28), (8 : Fin 27)), ((6 : Fin 28), (9 : Fin 27)), ((6 : Fin 28), (10 : Fin 27)), ((6 : Fin 28), (11 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_14 : ∀ pc ∈ ([((6 : Fin 28), (12 : Fin 27)), ((6 : Fin 28), (13 : Fin 27)), ((6 : Fin 28), (14 : Fin 27)), ((6 : Fin 28), (15 : Fin 27)), ((6 : Fin 28), (16 : Fin 27)), ((6 : Fin 28), (17 : Fin 27)), ((6 : Fin 28), (18 : Fin 27)), ((6 : Fin 28), (19 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep4_15 : ∀ pc ∈ ([((6 : Fin 28), (20 : Fin 27)), ((6 : Fin 28), (21 : Fin 27)), ((6 : Fin 28), (22 : Fin 27)), ((6 : Fin 28), (23 : Fin 27)), ((6 : Fin 28), (24 : Fin 27)), ((6 : Fin 28), (25 : Fin 27)), ((6 : Fin 28), (26 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel


lemma rstep5_0 : ∀ pc ∈ ([((0 : Fin 28), (0 : Fin 27)), ((0 : Fin 28), (1 : Fin 27)), ((0 : Fin 28), (3 : Fin 27)), ((0 : Fin 28), (4 : Fin 27)), ((0 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (0 : Fin 27)), ((1 : Fin 28), (1 : Fin 27)), ((1 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_1 : ∀ pc ∈ ([((1 : Fin 28), (4 : Fin 27)), ((1 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (9 : Fin 27)), ((1 : Fin 28), (10 : Fin 27)), ((1 : Fin 28), (11 : Fin 27)), ((1 : Fin 28), (12 : Fin 27)), ((1 : Fin 28), (13 : Fin 27)), ((1 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_2 : ∀ pc ∈ ([((1 : Fin 28), (15 : Fin 27)), ((1 : Fin 28), (16 : Fin 27)), ((1 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (0 : Fin 27)), ((2 : Fin 28), (1 : Fin 27)), ((2 : Fin 28), (2 : Fin 27)), ((2 : Fin 28), (3 : Fin 27)), ((2 : Fin 28), (4 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_3 : ∀ pc ∈ ([((2 : Fin 28), (5 : Fin 27)), ((2 : Fin 28), (6 : Fin 27)), ((2 : Fin 28), (7 : Fin 27)), ((2 : Fin 28), (8 : Fin 27)), ((2 : Fin 28), (9 : Fin 27)), ((2 : Fin 28), (10 : Fin 27)), ((2 : Fin 28), (11 : Fin 27)), ((2 : Fin 28), (12 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_4 : ∀ pc ∈ ([((2 : Fin 28), (13 : Fin 27)), ((2 : Fin 28), (14 : Fin 27)), ((2 : Fin 28), (15 : Fin 27)), ((2 : Fin 28), (16 : Fin 27)), ((2 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (18 : Fin 27)), ((2 : Fin 28), (19 : Fin 27)), ((2 : Fin 28), (20 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_5 : ∀ pc ∈ ([((2 : Fin 28), (21 : Fin 27)), ((2 : Fin 28), (22 : Fin 27)), ((2 : Fin 28), (23 : Fin 27)), ((2 : Fin 28), (24 : Fin 27)), ((2 : Fin 28), (25 : Fin 27)), ((2 : Fin 28), (26 : Fin 27)), ((4 : Fin 28), (0 : Fin 27)), ((4 : Fin 28), (1 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_6 : ∀ pc ∈ ([((4 : Fin 28), (2 : Fin 27)), ((4 : Fin 28), (3 : Fin 27)), ((4 : Fin 28), (4 : Fin 27)), ((4 : Fin 28), (5 : Fin 27)), ((4 : Fin 28), (6 : Fin 27)), ((4 : Fin 28), (7 : Fin 27)), ((4 : Fin 28), (8 : Fin 27)), ((4 : Fin 28), (9 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_7 : ∀ pc ∈ ([((4 : Fin 28), (10 : Fin 27)), ((4 : Fin 28), (11 : Fin 27)), ((4 : Fin 28), (12 : Fin 27)), ((4 : Fin 28), (13 : Fin 27)), ((4 : Fin 28), (14 : Fin 27)), ((4 : Fin 28), (15 : Fin 27)), ((4 : Fin 28), (16 : Fin 27)), ((4 : Fin 28), (17 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_8 : ∀ pc ∈ ([((4 : Fin 28), (18 : Fin 27)), ((4 : Fin 28), (19 : Fin 27)), ((4 : Fin 28), (20 : Fin 27)), ((4 : Fin 28), (21 : Fin 27)), ((4 : Fin 28), (22 : Fin 27)), ((4 : Fin 28), (23 : Fin 27)), ((4 : Fin 28), (24 : Fin 27)), ((4 : Fin 28), (25 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_9 : ∀ pc ∈ ([((4 : Fin 28), (26 : Fin 27)), ((5 : Fin 28), (0 : Fin 27)), ((5 : Fin 28), (1 : Fin 27)), ((5 : Fin 28), (2 : Fin 27)), ((5 : Fin 28), (3 : Fin 27)), ((5 : Fin 28), (4 : Fin 27)), ((5 : Fin 28), (5 : Fin 27)), ((5 : Fin 28), (6 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_10 : ∀ pc ∈ ([((5 : Fin 28), (7 : Fin 27)), ((5 : Fin 28), (8 : Fin 27)), ((5 : Fin 28), (9 : Fin 27)), ((5 : Fin 28), (10 : Fin 27)), ((5 : Fin 28), (11 : Fin 27)), ((5 : Fin 28), (12 : Fin 27)), ((5 : Fin 28), (13 : Fin 27)), ((5 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_11 : ∀ pc ∈ ([((5 : Fin 28), (15 : Fin 27)), ((5 : Fin 28), (16 : Fin 27)), ((5 : Fin 28), (17 : Fin 27)), ((5 : Fin 28), (18 : Fin 27)), ((5 : Fin 28), (19 : Fin 27)), ((5 : Fin 28), (20 : Fin 27)), ((5 : Fin 28), (21 : Fin 27)), ((5 : Fin 28), (22 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_12 : ∀ pc ∈ ([((5 : Fin 28), (23 : Fin 27)), ((5 : Fin 28), (24 : Fin 27)), ((5 : Fin 28), (25 : Fin 27)), ((5 : Fin 28), (26 : Fin 27)), ((6 : Fin 28), (0 : Fin 27)), ((6 : Fin 28), (1 : Fin 27)), ((6 : Fin 28), (2 : Fin 27)), ((6 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_13 : ∀ pc ∈ ([((6 : Fin 28), (4 : Fin 27)), ((6 : Fin 28), (5 : Fin 27)), ((6 : Fin 28), (6 : Fin 27)), ((6 : Fin 28), (7 : Fin 27)), ((6 : Fin 28), (8 : Fin 27)), ((6 : Fin 28), (9 : Fin 27)), ((6 : Fin 28), (10 : Fin 27)), ((6 : Fin 28), (11 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_14 : ∀ pc ∈ ([((6 : Fin 28), (12 : Fin 27)), ((6 : Fin 28), (13 : Fin 27)), ((6 : Fin 28), (14 : Fin 27)), ((6 : Fin 28), (15 : Fin 27)), ((6 : Fin 28), (16 : Fin 27)), ((6 : Fin 28), (17 : Fin 27)), ((6 : Fin 28), (18 : Fin 27)), ((6 : Fin 28), (19 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep5_15 : ∀ pc ∈ ([((6 : Fin 28), (20 : Fin 27)), ((6 : Fin 28), (21 : Fin 27)), ((6 : Fin 28), (22 : Fin 27)), ((6 : Fin 28), (23 : Fin 27)), ((6 : Fin 28), (24 : Fin 27)), ((6 : Fin 28), (25 : Fin 27)), ((6 : Fin 28), (26 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel


lemma rstep6_0 : ∀ pc ∈ ([((0 : Fin 28), (0 : Fin 27)), ((0 : Fin 28), (1 : Fin 27)), ((0 : Fin 28), (3 : Fin 27)), ((0 : Fin 28), (4 : Fin 27)), ((0 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (0 : Fin 27)), ((1 : Fin 28), (1 : Fin 27)), ((1 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_1 : ∀ pc ∈ ([((1 : Fin 28), (4 : Fin 27)), ((1 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (9 : Fin 27)), ((1 : Fin 28), (10 : Fin 27)), ((1 : Fin 28), (11 : Fin 27)), ((1 : Fin 28), (12 : Fin 27)), ((1 : Fin 28), (13 : Fin 27)), ((1 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_2 : ∀ pc ∈ ([((1 : Fin 28), (15 : Fin 27)), ((1 : Fin 28), (16 : Fin 27)), ((1 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (0 : Fin 27)), ((2 : Fin 28), (1 : Fin 27)), ((2 : Fin 28), (2 : Fin 27)), ((2 : Fin 28), (3 : Fin 27)), ((2 : Fin 28), (4 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_3 : ∀ pc ∈ ([((2 : Fin 28), (5 : Fin 27)), ((2 : Fin 28), (6 : Fin 27)), ((2 : Fin 28), (7 : Fin 27)), ((2 : Fin 28), (8 : Fin 27)), ((2 : Fin 28), (9 : Fin 27)), ((2 : Fin 28), (10 : Fin 27)), ((2 : Fin 28), (11 : Fin 27)), ((2 : Fin 28), (12 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_4 : ∀ pc ∈ ([((2 : Fin 28), (13 : Fin 27)), ((2 : Fin 28), (14 : Fin 27)), ((2 : Fin 28), (15 : Fin 27)), ((2 : Fin 28), (16 : Fin 27)), ((2 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (18 : Fin 27)), ((2 : Fin 28), (19 : Fin 27)), ((2 : Fin 28), (20 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_5 : ∀ pc ∈ ([((2 : Fin 28), (21 : Fin 27)), ((2 : Fin 28), (22 : Fin 27)), ((2 : Fin 28), (23 : Fin 27)), ((2 : Fin 28), (24 : Fin 27)), ((2 : Fin 28), (25 : Fin 27)), ((2 : Fin 28), (26 : Fin 27)), ((4 : Fin 28), (0 : Fin 27)), ((4 : Fin 28), (1 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_6 : ∀ pc ∈ ([((4 : Fin 28), (2 : Fin 27)), ((4 : Fin 28), (3 : Fin 27)), ((4 : Fin 28), (4 : Fin 27)), ((4 : Fin 28), (5 : Fin 27)), ((4 : Fin 28), (6 : Fin 27)), ((4 : Fin 28), (7 : Fin 27)), ((4 : Fin 28), (8 : Fin 27)), ((4 : Fin 28), (9 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_7 : ∀ pc ∈ ([((4 : Fin 28), (10 : Fin 27)), ((4 : Fin 28), (11 : Fin 27)), ((4 : Fin 28), (12 : Fin 27)), ((4 : Fin 28), (13 : Fin 27)), ((4 : Fin 28), (14 : Fin 27)), ((4 : Fin 28), (15 : Fin 27)), ((4 : Fin 28), (16 : Fin 27)), ((4 : Fin 28), (17 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_8 : ∀ pc ∈ ([((4 : Fin 28), (18 : Fin 27)), ((4 : Fin 28), (19 : Fin 27)), ((4 : Fin 28), (20 : Fin 27)), ((4 : Fin 28), (21 : Fin 27)), ((4 : Fin 28), (22 : Fin 27)), ((4 : Fin 28), (23 : Fin 27)), ((4 : Fin 28), (24 : Fin 27)), ((4 : Fin 28), (25 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_9 : ∀ pc ∈ ([((4 : Fin 28), (26 : Fin 27)), ((5 : Fin 28), (0 : Fin 27)), ((5 : Fin 28), (1 : Fin 27)), ((5 : Fin 28), (2 : Fin 27)), ((5 : Fin 28), (3 : Fin 27)), ((5 : Fin 28), (4 : Fin 27)), ((5 : Fin 28), (5 : Fin 27)), ((5 : Fin 28), (6 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_10 : ∀ pc ∈ ([((5 : Fin 28), (7 : Fin 27)), ((5 : Fin 28), (8 : Fin 27)), ((5 : Fin 28), (9 : Fin 27)), ((5 : Fin 28), (10 : Fin 27)), ((5 : Fin 28), (11 : Fin 27)), ((5 : Fin 28), (12 : Fin 27)), ((5 : Fin 28), (13 : Fin 27)), ((5 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_11 : ∀ pc ∈ ([((5 : Fin 28), (15 : Fin 27)), ((5 : Fin 28), (16 : Fin 27)), ((5 : Fin 28), (17 : Fin 27)), ((5 : Fin 28), (18 : Fin 27)), ((5 : Fin 28), (19 : Fin 27)), ((5 : Fin 28), (20 : Fin 27)), ((5 : Fin 28), (21 : Fin 27)), ((5 : Fin 28), (22 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_12 : ∀ pc ∈ ([((5 : Fin 28), (23 : Fin 27)), ((5 : Fin 28), (24 : Fin 27)), ((5 : Fin 28), (25 : Fin 27)), ((5 : Fin 28), (26 : Fin 27)), ((6 : Fin 28), (0 : Fin 27)), ((6 : Fin 28), (1 : Fin 27)), ((6 : Fin 28), (2 : Fin 27)), ((6 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_13 : ∀ pc ∈ ([((6 : Fin 28), (4 : Fin 27)), ((6 : Fin 28), (5 : Fin 27)), ((6 : Fin 28), (6 : Fin 27)), ((6 : Fin 28), (7 : Fin 27)), ((6 : Fin 28), (8 : Fin 27)), ((6 : Fin 28), (9 : Fin 27)), ((6 : Fin 28), (10 : Fin 27)), ((6 : Fin 28), (11 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_14 : ∀ pc ∈ ([((6 : Fin 28), (12 : Fin 27)), ((6 : Fin 28), (13 : Fin 27)), ((6 : Fin 28), (14 : Fin 27)), ((6 : Fin 28), (15 : Fin 27)), ((6 : Fin 28), (16 : Fin 27)), ((6 : Fin 28), (17 : Fin 27)), ((6 : Fin 28), (18 : Fin 27)), ((6 : Fin 28), (19 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep6_15 : ∀ pc ∈ ([((6 : Fin 28), (20 : Fin 27)), ((6 : Fin 28), (21 : Fin 27)), ((6 : Fin 28), (22 : Fin 27)), ((6 : Fin 28), (23 : Fin 27)), ((6 : Fin 28), (24 : Fin 27)), ((6 : Fin 28), (25 : Fin 27)), ((6 : Fin 28), (26 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel


lemma rstep7_0 : ∀ pc ∈ ([((0 : Fin 28), (0 : Fin 27)), ((0 : Fin 28), (1 : Fin 27)), ((0 : Fin 28), (3 : Fin 27)), ((0 : Fin 28), (4 : Fin 27)), ((0 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (0 : Fin 27)), ((1 : Fin 28), (1 : Fin 27)), ((1 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_1 : ∀ pc ∈ ([((1 : Fin 28), (4 : Fin 27)), ((1 : Fin 28), (5 : Fin 27)), ((1 : Fin 28), (9 : Fin 27)), ((1 : Fin 28), (10 : Fin 27)), ((1 : Fin 28), (11 : Fin 27)), ((1 : Fin 28), (12 : Fin 27)), ((1 : Fin 28), (13 : Fin 27)), ((1 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_2 : ∀ pc ∈ ([((1 : Fin 28), (15 : Fin 27)), ((1 : Fin 28), (16 : Fin 27)), ((1 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (0 : Fin 27)), ((2 : Fin 28), (1 : Fin 27)), ((2 : Fin 28), (2 : Fin 27)), ((2 : Fin 28), (3 : Fin 27)), ((2 : Fin 28), (4 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_3 : ∀ pc ∈ ([((2 : Fin 28), (5 : Fin 27)), ((2 : Fin 28), (6 : Fin 27)), ((2 : Fin 28), (7 : Fin 27)), ((2 : Fin 28), (8 : Fin 27)), ((2 : Fin 28), (9 : Fin 27)), ((2 : Fin 28), (10 : Fin 27)), ((2 : Fin 28), (11 : Fin 27)), ((2 : Fin 28), (12 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_4 : ∀ pc ∈ ([((2 : Fin 28), (13 : Fin 27)), ((2 : Fin 28), (14 : Fin 27)), ((2 : Fin 28), (15 : Fin 27)), ((2 : Fin 28), (16 : Fin 27)), ((2 : Fin 28), (17 : Fin 27)), ((2 : Fin 28), (18 : Fin 27)), ((2 : Fin 28), (19 : Fin 27)), ((2 : Fin 28), (20 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_5 : ∀ pc ∈ ([((2 : Fin 28), (21 : Fin 27)), ((2 : Fin 28), (22 : Fin 27)), ((2 : Fin 28), (23 : Fin 27)), ((2 : Fin 28), (24 : Fin 27)), ((2 : Fin 28), (25 : Fin 27)), ((2 : Fin 28), (26 : Fin 27)), ((4 : Fin 28), (0 : Fin 27)), ((4 : Fin 28), (1 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_6 : ∀ pc ∈ ([((4 : Fin 28), (2 : Fin 27)), ((4 : Fin 28), (3 : Fin 27)), ((4 : Fin 28), (4 : Fin 27)), ((4 : Fin 28), (5 : Fin 27)), ((4 : Fin 28), (6 : Fin 27)), ((4 : Fin 28), (7 : Fin 27)), ((4 : Fin 28), (8 : Fin 27)), ((4 : Fin 28), (9 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_7 : ∀ pc ∈ ([((4 : Fin 28), (10 : Fin 27)), ((4 : Fin 28), (11 : Fin 27)), ((4 : Fin 28), (12 : Fin 27)), ((4 : Fin 28), (13 : Fin 27)), ((4 : Fin 28), (14 : Fin 27)), ((4 : Fin 28), (15 : Fin 27)), ((4 : Fin 28), (16 : Fin 27)), ((4 : Fin 28), (17 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_8 : ∀ pc ∈ ([((4 : Fin 28), (18 : Fin 27)), ((4 : Fin 28), (19 : Fin 27)), ((4 : Fin 28), (20 : Fin 27)), ((4 : Fin 28), (21 : Fin 27)), ((4 : Fin 28), (22 : Fin 27)), ((4 : Fin 28), (23 : Fin 27)), ((4 : Fin 28), (24 : Fin 27)), ((4 : Fin 28), (25 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_9 : ∀ pc ∈ ([((4 : Fin 28), (26 : Fin 27)), ((5 : Fin 28), (0 : Fin 27)), ((5 : Fin 28), (1 : Fin 27)), ((5 : Fin 28), (2 : Fin 27)), ((5 : Fin 28), (3 : Fin 27)), ((5 : Fin 28), (4 : Fin 27)), ((5 : Fin 28), (5 : Fin 27)), ((5 : Fin 28), (6 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_10 : ∀ pc ∈ ([((5 : Fin 28), (7 : Fin 27)), ((5 : Fin 28), (8 : Fin 27)), ((5 : Fin 28), (9 : Fin 27)), ((5 : Fin 28), (10 : Fin 27)), ((5 : Fin 28), (11 : Fin 27)), ((5 : Fin 28), (12 : Fin 27)), ((5 : Fin 28), (13 : Fin 27)), ((5 : Fin 28), (14 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_11 : ∀ pc ∈ ([((5 : Fin 28), (15 : Fin 27)), ((5 : Fin 28), (16 : Fin 27)), ((5 : Fin 28), (17 : Fin 27)), ((5 : Fin 28), (18 : Fin 27)), ((5 : Fin 28), (19 : Fin 27)), ((5 : Fin 28), (20 : Fin 27)), ((5 : Fin 28), (21 : Fin 27)), ((5 : Fin 28), (22 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_12 : ∀ pc ∈ ([((5 : Fin 28), (23 : Fin 27)), ((5 : Fin 28), (24 : Fin 27)), ((5 : Fin 28), (25 : Fin 27)), ((5 : Fin 28), (26 : Fin 27)), ((6 : Fin 28), (0 : Fin 27)), ((6 : Fin 28), (1 : Fin 27)), ((6 : Fin 28), (2 : Fin 27)), ((6 : Fin 28), (3 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_13 : ∀ pc ∈ ([((6 : Fin 28), (4 : Fin 27)), ((6 : Fin 28), (5 : Fin 27)), ((6 : Fin 28), (6 : Fin 27)), ((6 : Fin 28), (7 : Fin 27)), ((6 : Fin 28), (8 : Fin 27)), ((6 : Fin 28), (9 : Fin 27)), ((6 : Fin 28), (10 : Fin 27)), ((6 : Fin 28), (11 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_14 : ∀ pc ∈ ([((6 : Fin 28), (12 : Fin 27)), ((6 : Fin 28), (13 : Fin 27)), ((6 : Fin 28), (14 : Fin 27)), ((6 : Fin 28), (15 : Fin 27)), ((6 : Fin 28), (16 : Fin 27)), ((6 : Fin 28), (17 : Fin 27)), ((6 : Fin 28), (18 : Fin 27)), ((6 : Fin 28), (19 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel

lemma rstep7_15 : ∀ pc ∈ ([((6 : Fin 28), (20 : Fin 27)), ((6 : Fin 28), (21 : Fin 27)), ((6 : Fin 28), (22 : Fin 27)), ((6 : Fin 28), (23 : Fin 27)), ((6 : Fin 28), (24 : Fin 27)), ((6 : Fin 28), (25 : Fin 27)), ((6 : Fin 28), (26 : Fin 27))] : List (Fin 28 × Fin 27)), ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  decide +kernel


lemma rstep0 : ∀ pc ∈ REPS, ∀ k : Fin 2,
    tabk 1 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 0 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  intro pc hpc
  unfold REPS at hpc

  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_0 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_1 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_2 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_3 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_4 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_5 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_6 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_7 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_8 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_9 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_10 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_11 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_12 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_13 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep0_14 pc h
  exact rstep0_15 pc hpc

lemma rstep1 : ∀ pc ∈ REPS, ∀ k : Fin 2,
    tabk 2 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 1 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  intro pc hpc
  unfold REPS at hpc

  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_0 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_1 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_2 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_3 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_4 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_5 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_6 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_7 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_8 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_9 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_10 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_11 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_12 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_13 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep1_14 pc h
  exact rstep1_15 pc hpc

lemma rstep2 : ∀ pc ∈ REPS, ∀ k : Fin 2,
    tabk 3 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 2 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  intro pc hpc
  unfold REPS at hpc

  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_0 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_1 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_2 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_3 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_4 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_5 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_6 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_7 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_8 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_9 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_10 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_11 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_12 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_13 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep2_14 pc h
  exact rstep2_15 pc hpc

lemma rstep3 : ∀ pc ∈ REPS, ∀ k : Fin 2,
    tabk 4 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 3 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  intro pc hpc
  unfold REPS at hpc

  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_0 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_1 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_2 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_3 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_4 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_5 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_6 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_7 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_8 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_9 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_10 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_11 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_12 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_13 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep3_14 pc h
  exact rstep3_15 pc hpc

lemma rstep4 : ∀ pc ∈ REPS, ∀ k : Fin 2,
    tabk 5 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 4 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  intro pc hpc
  unfold REPS at hpc

  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_0 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_1 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_2 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_3 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_4 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_5 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_6 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_7 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_8 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_9 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_10 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_11 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_12 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_13 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep4_14 pc h
  exact rstep4_15 pc hpc

lemma rstep5 : ∀ pc ∈ REPS, ∀ k : Fin 2,
    tabk 6 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 5 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  intro pc hpc
  unfold REPS at hpc

  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_0 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_1 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_2 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_3 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_4 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_5 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_6 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_7 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_8 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_9 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_10 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_11 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_12 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_13 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep5_14 pc h
  exact rstep5_15 pc hpc

lemma rstep6 : ∀ pc ∈ REPS, ∀ k : Fin 2,
    tabk 7 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 6 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  intro pc hpc
  unfold REPS at hpc

  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_0 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_1 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_2 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_3 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_4 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_5 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_6 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_7 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_8 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_9 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_10 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_11 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_12 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_13 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep6_14 pc h
  exact rstep6_15 pc hpc

lemma rstep7 : ∀ pc ∈ REPS, ∀ k : Fin 2,
    tabk 8 pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk 7 (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  intro pc hpc
  unfold REPS at hpc

  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_0 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_1 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_2 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_3 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_4 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_5 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_6 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_7 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_8 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_9 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_10 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_11 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_12 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_13 pc h
  rcases List.mem_append.mp hpc with h | hpc
  · exact rstep7_14 pc h
  exact rstep7_15 pc hpc

lemma rstep (t : Fin 8) : ∀ pc ∈ REPS, ∀ k : Fin 2,
    tabk t.succ pc.1 pc.2 k.val = ∑ l : Fin 27, if k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l)) ≤ 1 then
      tabk t.castSucc (csome pc.2) l (k.val + rowExc (odec pc.1) (dec pc.2) (some (dec l))) else 0 := by
  fin_cases t
  · exact rstep0
  · exact rstep1
  · exact rstep2
  · exact rstep3
  · exact rstep4
  · exact rstep5
  · exact rstep6
  · exact rstep7

lemma rep_mem : ∀ p : Fin 28, ∀ c : Fin 27, (rp p c, rc p c) ∈ REPS := by
  decide +kernel

lemma cnt_tab (t : Fin 9) : ∀ p : Fin 28, ∀ c : Fin 27, ∀ k : Fin 2,
    (cnt t.val (odec p) (dec c) k.val : ℤ) = tabk t p c k.val := by
  induction t using Fin.induction with
  | zero =>
    intro p c k
    rw [Fin.val_zero, cnt_zero, ← tab_zero]
    push_cast
    rfl
  | succ t ih =>
    intro p c k
    simp only [Fin.val_castSucc] at ih
    obtain ⟨h1, h2⟩ := rep_ok p c
    have hc : cnt (t.val + 1) (odec p) (dec c) k.val = cnt (t.val + 1) (odec (rp p c)) (dec (rc p c)) k.val := by
      rw [← h1, ← h2, cnt_perm]
    rw [Fin.val_succ, hc, tsym t p c k]
    have hs := rstep t (rp p c, rc p c) (rep_mem p c) k
    simp only at hs
    rw [hs, cnt_succ]
    push_cast
    rw [sum_row]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · have := ih (csome (rc p c)) l ⟨k.val + rowExc (odec (rp p c)) (dec (rc p c)) (some (dec l)), by omega⟩
      rw [odec_csome] at this
      exact this
    · rfl

lemma rec_base : ∀ p : Fin 28, ∀ c : Fin 27, ∀ k : Fin 2,
    tabk 8 p c k.val - 3 * tabk 7 p c k.val - tabk 6 p c k.val + 7 * tabk 5 p c k.val -
      4 * tabk 3 p c k.val = 0 := by
  decide +kernel

lemma Nvals : ∑ l : Fin 27, tabk 0 0 l 0 = 12 ∧ ∑ l : Fin 27, tabk 1 0 l 0 = 36 ∧ ∑ l : Fin 27, tabk 2 0 l 0 = 54 ∧ ∑ l : Fin 27, tabk 3 0 l 0 = 120 ∧ ∑ l : Fin 27, tabk 4 0 l 0 = 258 ∧ ∑ l : Fin 27, tabk 5 0 l 0 = 564 ∧ ∑ l : Fin 27, tabk 6 0 l 0 = 1278 ∧ ∑ l : Fin 27, tabk 7 0 l 0 = 2736 ∧ ∑ l : Fin 27, tabk 8 0 l 0 = 6018 := by
  decide +kernel

/-! ### Recurrences -/

lemma hsum (t : ℕ) (p : Fin 28) (c : Fin 27) (k : Fin 2) :
    (cnt (t + 1) (odec p) (dec c) k.val : ℤ) =
      ∑ l : Fin 27, if k.val + rowExc (odec p) (dec c) (some (dec l)) ≤ 1 then
        (cnt t (odec (csome c)) (dec l) (k.val + rowExc (odec p) (dec c) (some (dec l))) : ℤ) else 0 := by
  rw [cnt_succ]
  push_cast
  rw [sum_row]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [odec_csome]

set_option maxHeartbeats 4000000 in
lemma diffs (m : ℕ) : ∀ p : Fin 28, ∀ c : Fin 27, ∀ k : Fin 2,
    (cnt (m + 8) (odec p) (dec c) k.val : ℤ) = 3 * cnt (m + 7) (odec p) (dec c) k.val +
      cnt (m + 6) (odec p) (dec c) k.val - 7 * cnt (m + 5) (odec p) (dec c) k.val +
      4 * cnt (m + 3) (odec p) (dec c) k.val := by
  induction m with
  | zero =>
    intro p c k
    have e8 : (cnt 8 (odec p) (dec c) k.val : ℤ) = tabk 8 p c k.val := cnt_tab 8 p c k
    have e7 : (cnt 7 (odec p) (dec c) k.val : ℤ) = tabk 7 p c k.val := cnt_tab 7 p c k
    have e6 : (cnt 6 (odec p) (dec c) k.val : ℤ) = tabk 6 p c k.val := cnt_tab 6 p c k
    have e5 : (cnt 5 (odec p) (dec c) k.val : ℤ) = tabk 5 p c k.val := cnt_tab 5 p c k
    have e3 : (cnt 3 (odec p) (dec c) k.val : ℤ) = tabk 3 p c k.val := cnt_tab 3 p c k
    have hb := rec_base p c k
    simp only [Nat.zero_add]
    rw [e8, e7, e6, e5, e3]
    linarith
  | succ m ih =>
    intro p c k
    rw [show m + 1 + 8 = (m + 7) + 1 + 1 by ring, show m + 1 + 7 = (m + 6) + 1 + 1 by ring,
      show m + 1 + 6 = (m + 5) + 1 + 1 by ring, show m + 1 + 5 = (m + 4) + 1 + 1 by ring,
      show m + 1 + 3 = (m + 2) + 1 + 1 by ring]
    rw [hsum ((m + 7) + 1), hsum ((m + 6) + 1), hsum ((m + 5) + 1), hsum ((m + 4) + 1),
      hsum ((m + 2) + 1)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · have := ih (csome c) l ⟨k.val + rowExc (odec p) (dec c) (some (dec l)), by omega⟩
      simp only at this
      rw [show m + 7 + 1 = m + 8 by ring, show m + 6 + 1 = m + 7 by ring,
        show m + 5 + 1 = m + 6 by ring, show m + 4 + 1 = m + 5 by ring,
        show m + 2 + 1 = m + 3 by ring]
      exact this
    · ring

def Nn (n : ℕ) : ℤ := ∑ l : Fin 27, (cnt n none (dec l) 0 : ℤ)

lemma Nn_rec (m : ℕ) : Nn (m + 8) = 3 * Nn (m + 7) + Nn (m + 6) - 7 * Nn (m + 5) + 4 * Nn (m + 3) := by
  unfold Nn
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := diffs m 0 l 0
  rw [odec_zero] at this
  exact this

lemma Nn_tab (t : Fin 9) : Nn t.val = ∑ l : Fin 27, tabk t 0 l 0 := by
  unfold Nn
  refine Finset.sum_congr rfl fun l _ => ?_
  have := cnt_tab t 0 l 0
  rw [odec_zero] at this
  exact this

lemma a_Nn (n : ℕ) : 6 * (a (n + 1) : ℤ) = Nn n := by
  have h1 := orbit (R := n + 1) (by omega)
  rw [total_cnt] at h1
  unfold Nn
  rw [← sum_row (fun r => (cnt n none r 0 : ℤ))]
  have h2 : a (n + 1) = ((univ : Finset (Fin (n + 1) → Fin 3 → Fin 3)).filter
      (fun x => Pr x ∧ RowMajorNew x)).card := rfl
  rw [h2]
  exact_mod_cast h1.symm

lemma aval (n : ℕ) (v : ℤ) (h : Nn n = 6 * v) : (a (n + 1) : ℚ) = v := by
  have := a_Nn n
  have h' : (a (n + 1) : ℤ) = v := by omega
  exact_mod_cast h'

/-! ### Final -/

lemma Nv : Nn 0 = 12 ∧ Nn 1 = 36 ∧ Nn 2 = 54 ∧ Nn 3 = 120 ∧ Nn 4 = 258 ∧ Nn 5 = 564 ∧
    Nn 6 = 1278 ∧ Nn 7 = 2736 ∧ Nn 8 = 6018 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Nvals
  exact ⟨(Nn_tab 0).trans h0, (Nn_tab 1).trans h1, (Nn_tab 2).trans h2, (Nn_tab 3).trans h3,
    (Nn_tab 4).trans h4, (Nn_tab 5).trans h5, (Nn_tab 6).trans h6, (Nn_tab 7).trans h7,
    (Nn_tab 8).trans h8⟩

lemma av : (a 1 : ℚ) = 2 ∧ (a 2 : ℚ) = 6 ∧ (a 3 : ℚ) = 9 ∧ (a 4 : ℚ) = 20 ∧ (a 5 : ℚ) = 43 ∧
    (a 6 : ℚ) = 94 ∧ (a 7 : ℚ) = 213 ∧ (a 8 : ℚ) = 456 ∧ (a 9 : ℚ) = 1003 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Nv
  exact ⟨aval 0 2 (by rw [h0]; norm_num), aval 1 6 (by rw [h1]; norm_num),
    aval 2 9 (by rw [h2]; norm_num), aval 3 20 (by rw [h3]; norm_num),
    aval 4 43 (by rw [h4]; norm_num), aval 5 94 (by rw [h5]; norm_num),
    aval 6 213 (by rw [h6]; norm_num), aval 7 456 (by rw [h7]; norm_num),
    aval 8 1003 (by rw [h8]; norm_num)⟩

lemma drec (m : ℕ) : (a (m + 9) : ℚ) = 3 * a (m + 8) + a (m + 7) - 7 * a (m + 6) + 4 * a (m + 4) := by
  have h := Nn_rec m
  have e0 := a_Nn (m + 8)
  have e1 := a_Nn (m + 7)
  have e2 := a_Nn (m + 6)
  have e3 := a_Nn (m + 5)
  have e4 := a_Nn (m + 3)
  have : (a (m + 9) : ℤ) = 3 * a (m + 8) + a (m + 7) - 7 * a (m + 6) + 4 * a (m + 4) := by
    rw [← e0, ← e1, ← e2, ← e3, ← e4] at h
    linarith
  exact_mod_cast this

lemma arec (m : ℕ) : (a (m + 8) : ℚ) = 2 * a (m + 7) + 3 * a (m + 6) - 4 * a (m + 5) - 4 * a (m + 4) := by
  induction m with
  | zero =>
    obtain ⟨-, -, -, h4, h5, h6, h7, h8, -⟩ := av
    rw [h4, h5, h6, h7, h8]; norm_num
  | succ m ih =>
    have d := drec m
    rw [show m + 1 + 8 = m + 9 by ring, show m + 1 + 7 = m + 8 by ring, show m + 1 + 6 = m + 7 by ring,
      show m + 1 + 5 = m + 6 by ring, show m + 1 + 4 = m + 5 by ring]
    linarith

lemma closed (n : ℕ) (hn : 3 < n) : (a n : ℚ) =
    (1280 * (-1) ^ n + 31 * 2 ^ (2 + n) - 264 * (-1) ^ n * n + 33 * 2 ^ n * n) / 216 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨-, -, -, h4, h5, h6, h7, -, -⟩ := av
    rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n by omega) with rfl | rfl | rfl | rfl | h8
    · rw [h4]; norm_num
    · rw [h5]; norm_num
    · rw [h6]; norm_num
    · rw [h7]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      rw [arec m, ih (m + 7) (by omega) (by omega), ih (m + 6) (by omega) (by omega),
        ih (m + 5) (by omega) (by omega), ih (m + 4) (by omega) (by omega)]
      push_cast
      ring

open PowerSeries in
lemma generating :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 + X) ^ 2 * (1 - 2 * X) ^ 2) =
      X * (2 + 2 * X - 9 * X ^ 2 - 8 * X ^ 3 + 8 * X ^ 4 + 8 * X ^ 5 + 12 * X ^ 6) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -⟩ := av
  let S := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  change S * _ = _
  have lhs : S * ((1 + X) ^ 2 * (1 - 2 * X) ^ 2) = S - (2:ℕ) • (S * X ^ 1) - (3:ℕ) • (S * X ^ 2) +
      (4:ℕ) • (S * X ^ 3) + (4:ℕ) • (S * X ^ 4) := by
    simp only [nsmul_eq_mul]; ring
  have rhs : (X * (2 + 2 * X - 9 * X ^ 2 - 8 * X ^ 3 + 8 * X ^ 4 + 8 * X ^ 5 + 12 * X ^ 6) :
      PowerSeries ℚ) = (2:ℕ) • X ^ 1 + (2:ℕ) • X ^ 2 - (9:ℕ) • X ^ 3 - (8:ℕ) • X ^ 4 +
        (8:ℕ) • X ^ 5 + (8:ℕ) • X ^ 6 + (12:ℕ) • X ^ 7 := by
    simp only [nsmul_eq_mul]; ring
  rw [lhs, rhs]
  ext d
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, S, coeff_mk]
  by_cases hd : 8 ≤ d
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 8 := ⟨d - 8, by omega⟩
    have r := arec m
    simp only [nsmul_eq_mul, if_pos (show 1 ≤ m + 8 by omega), if_pos (show 2 ≤ m + 8 by omega),
      if_pos (show 3 ≤ m + 8 by omega), if_pos (show 4 ≤ m + 8 by omega),
      show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
      show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega,
      if_neg (show m + 8 ≠ 0 by omega), if_neg (show m + 7 ≠ 0 by omega),
      if_neg (show m + 6 ≠ 0 by omega), if_neg (show m + 5 ≠ 0 by omega),
      if_neg (show m + 4 ≠ 0 by omega), if_neg (show m + 8 ≠ 1 by omega),
      if_neg (show m + 8 ≠ 2 by omega), if_neg (show m + 8 ≠ 3 by omega),
      if_neg (show m + 8 ≠ 4 by omega), if_neg (show m + 8 ≠ 5 by omega),
      if_neg (show m + 8 ≠ 6 by omega), if_neg (show m + 8 ≠ 7 by omega)]
    norm_num
    linarith
  · interval_cases d <;> simp [h1, h2, h3, h4, h5, h6, h7] <;> norm_num

theorem result : type_of% @OMA.S_oeis_a279897.main := ⟨generating, closed⟩

end OMA.Helpers_a279897

theorem OMA.root : type_of% @OMA.S_oeis_a279897.main := OMA.Helpers_a279897.result

/-- Step H1: the corresponding conjunct of the proved root statement. -/
theorem OMA.solution : OMA.R_oeis_a279897_R1.H1 := OMA.root.1
