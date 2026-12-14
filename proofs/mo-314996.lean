import OMAStatements.S_mo_314996
import Mathlib

namespace OMA.S_mo_314996

open Function Finset
open Equiv.Perm

variable {n : ℕ}

private abbrev q0 (n : ℕ) := ∀ k : Levels n, Equiv.Perm (Layer n k)

private def q1 (n : ℕ) : q0 n →* Equiv.Perm (Configuration n) where
  toFun := Equiv.piCongrRight
  map_one' := rfl
  map_mul' _ _ := rfl

private def q2 (k : Levels n) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Layer n k) :=
  subtypePerm (σ.finsetCongr : Equiv.Perm (Finset (Fin n))) fun S => by simp [Equiv.finsetCongr_apply]

@[simp] private lemma levelAction_val (k : Levels n) (σ : Equiv.Perm (Fin n))
    (S : Layer n k) : (q2 k σ S).val = S.val.map σ.toEmbedding := rfl

private lemma q3 (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    {a : Fin n} (ha : σ a = a) : a ∈ S.map σ.toEmbedding ↔ a ∈ S := by
  rw [Finset.mem_map_equiv, show σ.symm a = a from σ.symm_apply_eq.mpr ha.symm]

private def q4 {α : Type*} (σ : Equiv.Perm α) (P : α → Prop)
    [DecidablePred P] (h : ∀ x, P (σ x) ↔ P x) : Equiv.Perm α :=
  ofSubtype (σ.subtypePerm h)

private lemma q5 {α : Type*} (σ : Equiv.Perm α) (P : α → Prop)
    [DecidablePred P] (h : ∀ x, P (σ x) ↔ P x) (x : α) :
    q4 σ P h x = if P x then σ x else x := by
  by_cases hx : P x
  · rw [q4, ofSubtype_subtypePerm_of_mem _ hx, if_pos hx]
  · rw [q4, ofSubtype_subtypePerm_of_not_mem _ hx, if_neg hx]

private def q6 (P : Finset (Fin n) → Prop) [DecidablePred P]
    (σ : Equiv.Perm (Fin n)) (h : ∀ S, P (S.map σ.toEmbedding) ↔ P S) : q0 n :=
  fun k => q4 (q2 k σ) (fun S => P S.val)
    (fun S => by simpa only [levelAction_val] using h S.val)

private lemma q7 (P : Finset (Fin n) → Prop) [DecidablePred P]
    (σ : Equiv.Perm (Fin n)) (h : ∀ S, P (S.map σ.toEmbedding) ↔ P S)
    (k : Levels n) (S : Layer n k) :
    (q6 P σ h k S).val = if P S.val then S.val.map σ.toEmbedding else S.val := by
  simp only [q6, q5]
  split <;> rfl

private lemma q8 (σ τ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    s.map (σ * τ).toEmbedding = (s.map τ.toEmbedding).map σ.toEmbedding := by
  simp [Finset.map_map, Equiv.Perm.mul_def]

private lemma q9 (s : Finset (Fin n)) : s.map (1 : Equiv.Perm (Fin n)).toEmbedding = s :=
  Finset.map_refl

private def q10 (i : Fin n) (σ : Equiv.Perm (Fin n)) (h : σ i = i) : q0 n :=
  q6 (fun S => i ∉ S) σ (fun S => not_congr (q3 σ S h))

@[simp] private lemma guardedAt_val (i : Fin n) (σ : Equiv.Perm (Fin n)) (h : σ i = i)
    (k : Levels n) (S : Layer n k) :
    (q10 i σ h k S).val = if i ∈ S.val then S.val else S.val.map σ.toEmbedding := by
  rw [q10, q7]
  by_cases hi : i ∈ S.val <;> simp [hi]

private def q11 (i : Fin n) :
    Equiv.Perm {j : Fin n // j ≠ i} →* q0 n where
  toFun σ := q10 i (ofSubtype σ) (ofSubtype_apply_of_not_mem _ (by simp))
  map_one' := by
    funext k
    apply Equiv.ext
    intro S
    apply Subtype.ext
    simp [q9]
  map_mul' σ τ := by
    funext k
    apply Equiv.ext
    intro S
    apply Subtype.ext
    change (q10 i (ofSubtype (σ * τ)) (ofSubtype_apply_of_not_mem _ (by simp)) k S).val =
      (q10 i (ofSubtype σ) (ofSubtype_apply_of_not_mem _ (by simp)) k (q10 i (ofSubtype τ) (ofSubtype_apply_of_not_mem _ (by simp)) k S)).val
    simp only [guardedAt_val, _root_.map_mul, q8]
    by_cases hi : i ∈ S.val
    · simp [hi]
    · have hf : ofSubtype τ i = i := ofSubtype_apply_of_not_mem _ (by simp)
      rw [if_neg hi, if_neg hi, if_neg (fun h => hi ((q3 _ _ hf).mp h))]

private def q12 (i a b : Fin n) (hia : i ≠ a) (hib : i ≠ b) : q0 n :=
  q10 i (Equiv.swap a b) (Equiv.swap_apply_of_ne_of_ne hia hib)

private def q13 (n : ℕ) : Set (q0 n) :=
  {p | ∃ (i a b : Fin n) (hia : i ≠ a) (hib : i ≠ b), a ≠ b ∧
    p = q12 i a b hia hib}

private def q14 (n : ℕ) : Subgroup (q0 n) :=
  Subgroup.closure (q13 n)

private lemma q15 (i a b : Fin n) (hia : i ≠ a) (hib : i ≠ b) :
    q12 i a b hia hib ∈ q14 n := by
  by_cases hab : a = b
  · subst b
    have h : q12 i a a hia hia = 1 := by
      funext k
      apply Equiv.ext
      intro S
      apply Subtype.ext
      simp [q12]
    rw [h]
    exact (q14 n).one_mem
  · exact Subgroup.subset_closure ⟨i, a, b, hia, hib, hab, rfl⟩

private lemma q16 (i : Fin n) (σ : Equiv.Perm (Fin n)) (h : σ i = i) :
    q10 i σ h ∈ q14 n := by
  have hf (x : Fin n) : σ x ≠ i ↔ x ≠ i := by
    calc
      σ x ≠ i ↔ σ x ≠ σ i := by rw [h]
      _ ↔ x ≠ i := σ.injective.ne_iff
  let τ := σ.subtypePerm (p := (· ≠ i)) hf
  have hτ : ofSubtype τ = σ := by
    apply Equiv.ext
    intro x
    by_cases hx : x ≠ i
    · exact ofSubtype_subtypePerm_of_mem hf hx
    · have hxi : x = i := not_ne_iff.mp hx
      subst x
      exact (ofSubtype_apply_of_not_mem τ hx).trans h.symm
  suffices hm : q11 i τ ∈ q14 n by
    unfold q11 at hm
    change q10 i (ofSubtype τ) (ofSubtype_apply_of_not_mem _ (by simp)) ∈ q14 n at hm
    convert hm using 1
    funext k
    apply Equiv.ext
    intro S
    apply Subtype.ext
    simp only [guardedAt_val, hτ]
  clear hτ
  induction τ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap τ a b hab hτ =>
    rw [_root_.map_mul]
    apply (q14 n).mul_mem hτ
    change q10 i (ofSubtype (Equiv.swap a b)) (ofSubtype_apply_of_not_mem _ (by simp)) ∈ q14 n
    have he := ofSubtype_swap_eq a b
    convert q15 i a.val b.val (Ne.symm a.prop) (Ne.symm b.prop) using 1
    funext k
    apply Equiv.ext
    intro S
    apply Subtype.ext
    simp only [q12, guardedAt_val, he]

private lemma q17 (n : ℕ) :
    (q14 n).map (q1 n) = Subgroup.closure (generators n) := by
  apply le_antisymm
  · rw [q14, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, a, b, hia, hib, _, rfl⟩, rfl⟩
    apply Subgroup.subset_closure
    exact ⟨i, Equiv.swap a b, Equiv.swap_apply_of_ne_of_ne hia hib, fun x k =>
      guardedAt_val i _ (Equiv.swap_apply_of_ne_of_ne hia hib) k (x k)⟩
  · rw [Subgroup.closure_le]
    rintro q ⟨i, σ, hσ, hq⟩
    refine ⟨q10 i σ hσ, q16 i σ hσ, ?_⟩
    apply Equiv.ext
    intro x
    funext k
    apply Subtype.ext
    exact (guardedAt_val i σ hσ k (x k)).trans (hq x k).symm

private def q18 {α : Type*} [DecidableEq α] (a b c : α) : Equiv.Perm α :=
  Equiv.swap a b * Equiv.swap b c

private lemma q19 {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : α) :
    q18 a b c x = if x = a then b else if x = b then c else if x = c then a else x := by
  by_cases h₁ : x = a
  · subst x
    simp [q18, Equiv.swap_apply_of_ne_of_ne hab hac]
  by_cases h₂ : x = b
  · subst x
    simp [q18, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, hab.symm]
  by_cases h₃ : x = c
  · subst x
    simp [q18, hac.symm, hbc.symm]
  simp [q18, Equiv.swap_apply_of_ne_of_ne, h₁, h₂, h₃]

private lemma q20 {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : q18 a b c ^ 3 = 1 := by
  apply Equiv.ext
  intro x
  simp only [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases h₁ : x = a
  · subst x; simp [q19 hab hac hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  by_cases h₂ : x = b
  · subst x; simp [q19 hab hac hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  by_cases h₃ : x = c
  · subst x; simp [q19 hab hac hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  simp [q19 hab hac hbc, h₁, h₂, h₃]

private lemma q21 {α : Type*} [DecidableEq α] {a b c : α} (hc : q18 a b c ^ 3 = 1) :
    q18 a b c * Equiv.swap a b * q18 a b c ^ 2 * Equiv.swap a b =
      q18 a b c ^ 2 := by
  have h : q18 a b c ^ 2 = (q18 a b c)⁻¹ :=
    eq_inv_iff_mul_eq_one.mpr (by rw [← pow_succ, hc])
  calc
    _ = q18 a b c * Equiv.swap a b * (q18 a b c)⁻¹ * Equiv.swap a b := by rw [← h]
    _ = _ := by simp [q18, pow_two, mul_assoc, Equiv.swap_inv]

private def q22 (D T S : Finset (Fin n)) : Prop :=
  ∀ x ∈ D, x ∈ S ↔ x ∈ T

private instance (D T : Finset (Fin n)) : DecidablePred (q22 D T) :=
  fun S => inferInstanceAs (Decidable (∀ x ∈ D, x ∈ S ↔ x ∈ T))

private lemma q23 (D T : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (h : ∀ x ∈ D, σ x = x) (S : Finset (Fin n)) :
    q22 D T (S.map σ.toEmbedding) ↔ q22 D T S := by
  unfold q22
  exact forall_congr' fun x => forall_congr' fun hx => iff_congr (q3 σ S (h x hx)) Iff.rfl

private lemma q24 {a b c x : Fin n} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    q18 a b c x = x := by
  simp [q18, Equiv.swap_apply_of_ne_of_ne, hxa, hxb, hxc]

private lemma q25 (i : Fin n) (σ τ : Equiv.Perm (Fin n)) (hσ : σ i = i)
    (hτ : τ i = i) :
    q10 i σ hσ * q10 i τ hτ =
      q10 i (σ * τ) (by simp [hσ, hτ]) := by
  funext k
  apply Equiv.ext
  intro S
  apply Subtype.ext
  simp only [Pi.mul_apply, Equiv.Perm.mul_apply, guardedAt_val, q8]
  by_cases hi : i ∈ S.val
  · simp only [if_pos hi]
  · simp only [if_neg hi, q3 τ _ hτ]

private def q26 (P : Finset (Fin n) → Prop) [DecidablePred P]
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  if P S then σ else 1

private lemma q27 (P : Finset (Fin n) → Prop) [DecidablePred P]
    (σ : Equiv.Perm (Fin n)) (h : ∀ S, P (S.map σ.toEmbedding) ↔ P S)
    (k : Levels n) (S : Layer n k) :
    (q6 P σ h k S).val = S.val.map (q26 P σ S.val).toEmbedding := by
  rw [q7]
  by_cases hp : P S.val <;> simp [q26, hp, q9]

private lemma q28 (P Q : Finset (Fin n) → Prop) [DecidablePred P]
    (σ : Equiv.Perm (Fin n)) (h : ∀ S, P (S.map σ.toEmbedding) ↔ P S)
    (hQ : ∀ S, Q (S.map σ.toEmbedding) ↔ Q S)
    (k : Levels n) (S : Layer n k) :
    Q (q6 P σ h k S).val ↔ Q S.val := by
  rw [q7]
  split
  · exact hQ _
  · rfl

private lemma q29 (P : Finset (Fin n) → Prop) [DecidablePred P]
    (σ : Equiv.Perm (Fin n)) {S T : Finset (Fin n)} (h : P S ↔ P T) :
    q26 P σ S = q26 P σ T := if_congr h rfl rfl

-- The commutator acts by the inverse cycle when both guard conditions hold.
-- Squaring keeps that intersection. Multiplying by the original cycle keeps its complement within P.
private lemma q30 {P Q : Finset (Fin n) → Prop} [DecidablePred P] [DecidablePred Q]
    {σ τ : Equiv.Perm (Fin n)}
    (hPσ : ∀ S, P (S.map σ.toEmbedding) ↔ P S)
    (hQσ : ∀ S, Q (S.map σ.toEmbedding) ↔ Q S)
    (hPτ : ∀ S, P (S.map τ.toEmbedding) ↔ P S)
    (hQτ : ∀ S, Q (S.map τ.toEmbedding) ↔ Q S)
    (hσ : σ ^ 3 = 1) (hτ : τ * τ = 1)
    (hword : σ * τ * σ ^ 2 * τ = σ ^ 2)
    (hp : q6 P σ hPσ ∈ q14 n) (ht : q6 Q τ hQτ ∈ q14 n) :
    q6 (fun S => P S ∧ Q S) σ (fun S => and_congr (hPσ S) (hQσ S)) ∈ q14 n ∧
    q6 (fun S => P S ∧ ¬Q S) σ (fun S => and_congr (hPσ S) (not_congr (hQσ S))) ∈
      q14 n := by
  let p := q6 P σ hPσ
  let t := q6 Q τ hQτ
  let w := p * t * p ^ 2 * t
  have hw : w ∈ q14 n :=
    (q14 n).mul_mem ((q14 n).mul_mem ((q14 n).mul_mem hp ht)
      ((q14 n).pow_mem hp _)) ht
  have hPP (k : Levels n) (S : Layer n k) : P (p k S).val ↔ P S.val :=
    q28 P P σ hPσ hPσ k S
  have hPQ (k : Levels n) (S : Layer n k) : Q (p k S).val ↔ Q S.val :=
    q28 P Q σ hPσ hQσ k S
  have hTP (k : Levels n) (S : Layer n k) : P (t k S).val ↔ P S.val :=
    q28 Q P τ hQτ hPτ k S
  have hTQ (k : Levels n) (S : Layer n k) : Q (t k S).val ↔ Q S.val :=
    q28 Q Q τ hQτ hQτ k S
  have hpv (k : Levels n) (S : Layer n k) :
      (p k S).val = S.val.map (q26 P σ S.val).toEmbedding := q27 P σ hPσ k S
  have htv (k : Levels n) (S : Layer n k) :
      (t k S).val = S.val.map (q26 Q τ S.val).toEmbedding := q27 Q τ hQτ k S
  have hwv (k : Levels n) (S : Layer n k) :
      (w k S).val = S.val.map (q26 (fun S => P S ∧ Q S) (σ ^ 2) S.val).toEmbedding := by
    simp only [w, pow_two, Pi.mul_apply, Equiv.Perm.mul_apply]
    rw [hpv, q29 P σ (hTP _ _), q29 P σ (hPP _ _),
      q29 P σ (hPP _ _), q29 P σ (hTP _ _)]
    rw [htv, q29 Q τ (hPQ _ _), q29 Q τ (hPQ _ _),
      q29 Q τ (hTQ _ _), hpv, q29 P σ (hPP _ _),
      q29 P σ (hTP _ _), hpv, q29 P σ (hTP _ _), htv]
    simp only [← q8]
    by_cases hPS : P S.val <;> by_cases hQS : Q S.val
    · simp only [q26, hPS, hQS, and_self, if_true, pow_two] at hword ⊢
      simpa only [mul_assoc] using congrArg (fun e : Equiv.Perm (Fin n) => S.val.map e.toEmbedding) hword
    · have h4 : σ * (σ * σ) = 1 := by
        rw [← pow_two σ, ← pow_succ' σ 2, hσ]
      simp [q26, hPS, hQS, h4]
    · simp [q26, hPS, hQS, hτ]
    · simp [q26, hPS, hQS]
  have hWP (k : Levels n) (S : Layer n k) : P (w k S).val ↔ P S.val := by
    simp only [w, pow_two, Pi.mul_apply, Equiv.Perm.mul_apply, hPP, hTP]
  have hWQ (k : Levels n) (S : Layer n k) : Q (w k S).val ↔ Q S.val := by
    simp only [w, pow_two, Pi.mul_apply, Equiv.Perm.mul_apply, hPQ, hTQ]
  constructor
  · convert (q14 n).mul_mem hw hw using 1
    funext k
    apply Equiv.ext
    intro S
    apply Subtype.ext
    simp only [q27, Pi.mul_apply, Equiv.Perm.mul_apply]
    rw [hwv k (w k S), q29 (fun U => P U ∧ Q U) (σ ^ 2) (and_congr (hWP k S) (hWQ k S)), hwv k S, ← q8]
    have h4 : σ ^ 2 * σ ^ 2 = σ := by
      rw [← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ, hσ, one_mul]
    by_cases h : P S.val ∧ Q S.val <;> simp [q26, h, h4]
  · convert (q14 n).mul_mem hp hw using 1
    funext k
    apply Equiv.ext
    intro S
    apply Subtype.ext
    simp only [q27, Pi.mul_apply, Equiv.Perm.mul_apply]
    rw [q29 _ _ (hWP k S), hwv, ← q8]
    have h3 : σ * σ ^ 2 = 1 := by rw [← pow_succ', hσ]
    by_cases hPS : P S.val <;> by_cases hQS : Q S.val <;>
      simp [q26, hPS, hQS, h3]

private lemma q31 {P Q : Finset (Fin n) → Prop} [DecidablePred P] [DecidablePred Q]
    {σ : Equiv.Perm (Fin n)} {hP : ∀ S, P (S.map σ.toEmbedding) ↔ P S}
    {hQ : ∀ S, Q (S.map σ.toEmbedding) ↔ Q S} (h : ∀ S, P S ↔ Q S) :
    q6 P σ hP = q6 Q σ hQ := by
  funext k
  apply Equiv.ext
  intro S
  apply Subtype.ext
  simp only [q7]
  exact if_congr (h _) rfl rfl

private lemma q32 {a b c i : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (D T : Finset (Fin n)) (hD : ∀ x ∈ D, x ≠ a ∧ x ≠ b ∧ x ≠ c) :
    q6 (fun S => i ∉ S ∧ q22 D T S) (q18 a b c)
      (fun S => and_congr (not_congr (q3 _ S (q24 hia hib hic)))
        (q23 D T _ (fun x hx => q24 (hD x hx).1
          (hD x hx).2.1 (hD x hx).2.2) S)) ∈ q14 n := by
  induction D using Finset.induction_on with
  | empty =>
    convert q16 i (q18 a b c) (q24 hia hib hic) using 1
    exact q31 (fun S => by simp [q22])
  | @insert j D hj ih =>
    have hjf := hD j (mem_insert_self _ _)
    have hDf : ∀ x ∈ D, x ≠ a ∧ x ≠ b ∧ x ≠ c :=
      fun x hx => hD x (mem_insert_of_mem hx)
    let P := fun S => i ∉ S ∧ q22 D T S
    let Q := fun (S : Finset (Fin n)) => j ∉ S
    have hPσ (S) : P (S.map (q18 a b c).toEmbedding) ↔ P S :=
      and_congr (not_congr (q3 _ S (q24 hia hib hic)))
        (q23 D T _ (fun x hx => q24 (hDf x hx).1
          (hDf x hx).2.1 (hDf x hx).2.2) S)
    have hPτ (S) : P (S.map (Equiv.swap a b).toEmbedding) ↔ P S :=
      and_congr (not_congr (q3 _ S (Equiv.swap_apply_of_ne_of_ne hia hib)))
        (q23 D T _ (fun x hx =>
          Equiv.swap_apply_of_ne_of_ne (hDf x hx).1 (hDf x hx).2.1) S)
    have hQσ (S) : Q (S.map (q18 a b c).toEmbedding) ↔ Q S :=
      not_congr (q3 _ S (q24 hjf.1 hjf.2.1 hjf.2.2))
    have hQτ (S) : Q (S.map (Equiv.swap a b).toEmbedding) ↔ Q S :=
      not_congr (q3 _ S (Equiv.swap_apply_of_ne_of_ne hjf.1 hjf.2.1))
    obtain ⟨hn, hy⟩ := q30 hPσ hQσ hPτ hQτ (q20 hab hac hbc)
      (Equiv.swap_mul_self _ _) (q21 (q20 hab hac hbc)) (ih hDf)
      (q15 j a b hjf.1 hjf.2.1)
    by_cases ht : j ∈ T
    · convert hy using 1
      apply q31
      intro S
      simp [q22, P, Q, ht]
      tauto
    · convert hn using 1
      apply q31
      intro S
      simp [q22, P, Q, ht]
      tauto


private lemma q33 (a b x : Fin n) (S : Finset (Fin n)) :
    x ∈ S.map (Equiv.swap a b).toEmbedding ↔ Equiv.swap a b x ∈ S := by
  rw [Finset.mem_map_equiv, Equiv.symm_swap]

private lemma q34 {a b : Fin n} (_hab : a ≠ b) (S : Finset (Fin n)) :
    S.map (Equiv.swap a b).toEmbedding = S ↔ (a ∈ S ↔ b ∈ S) := by
  constructor
  · intro h
    have hs := q33 a b a S
    rw [h, Equiv.swap_apply_left] at hs
    exact hs
  · intro h
    ext x
    rw [q33]
    by_cases ha : x = a
    · subst x; simpa using h.symm
    by_cases hb : x = b
    · subst x; simpa using h
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]

private lemma q35 {a b : Fin n} {S : Finset (Fin n)}
    (ha : a ∈ S) (hb : b ∉ S) :
    S.map (Equiv.swap a b).toEmbedding = insert b (S.erase a) := by
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  ext x
  rw [q33, mem_insert, mem_erase]
  by_cases hxa : x = a
  · subst x; simp [hb, hab]
  by_cases hxb : x = b
  · subst x; simp [ha]
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  simp [hxa, hxb]

private lemma q36 {i a b : Fin n} (hia : i ≠ a) (hib : i ≠ b)
    (hab : a ≠ b) (k : Levels n) (S : Layer n k) :
    S ∈ (q12 i a b hia hib k).support ↔
      i ∉ S.val ∧ ((a ∈ S.val ∧ b ∉ S.val) ∨ (b ∈ S.val ∧ a ∉ S.val)) := by
  rw [Equiv.Perm.mem_support, ← Subtype.coe_ne_coe]
  change (q10 i _ (Equiv.swap_apply_of_ne_of_ne hia hib) k S).val ≠ S.val ↔ _
  rw [guardedAt_val]
  by_cases hi : i ∈ S.val
  · simp [hi]
  · rw [if_neg hi, ne_eq, q34 hab]
    tauto

private lemma q37 {i a b : Fin n} (hia : i ≠ a) (hib : i ≠ b)
    (hab : a ≠ b) (k : Levels n) :
    (q12 i a b hia hib k).support.card = 2 * Nat.choose (n - 3) (k.val - 1) := by
  let D : Finset (Fin n) := univ \ {i, a, b}
  let U := D.powersetCard (k.val - 1)
  let p := q12 i a b hia hib k
  have hk : 1 ≤ k.val := (Finset.mem_Icc.mp k.prop).1
  have hU (s : ↥U) : i ∉ s.val ∧ a ∉ s.val ∧ b ∉ s.val ∧ s.val.card = k.val - 1 := by
    have hs := mem_powersetCard.mp s.prop
    refine ⟨?_, ?_, ?_, hs.2⟩ <;> intro h <;> have := hs.1 h <;> simp [D] at this
  let f (t : Bool × ↥U) : Layer n k :=
    ⟨insert (if t.1 then a else b) t.2.val, by
      cases t.1 <;> simp [card_insert_of_notMem, (hU t.2).2.1, (hU t.2).2.2.1,
        (hU t.2).2.2.2, Nat.sub_add_cancel hk]⟩
  have hf (t : Bool × ↥U) : f t ∈ p.support := by
    rw [q36 hia hib hab]
    cases ht : t.1 <;> simp [f, ht, hia, hib, hab, hab.symm, (hU t.2).1, (hU t.2).2.1,
      (hU t.2).2.2.1]
  let F (t : Bool × ↥U) : ↥p.support := ⟨f t, hf t⟩
  have hinj : Injective F := by
    intro ⟨t, s⟩ ⟨u, r⟩ h
    have he := congrArg (fun w : ↥p.support => w.val.val) h
    change insert (if t then a else b) s.val = insert (if u then a else b) r.val at he
    cases t <;> cases u <;> simp only [Bool.false_eq_true, ↓reduceIte] at he
    · congr 1
      apply Subtype.ext
      simpa [(hU s).2.2.1, (hU r).2.2.1] using congrArg (fun V => V.erase b) he
    · have hh := Finset.ext_iff.mp he a
      simp [hab, (hU s).2.1] at hh
    · have hh := Finset.ext_iff.mp he a
      simp [hab, (hU r).2.1] at hh
    · congr 1
      apply Subtype.ext
      simpa [(hU s).2.1, (hU r).2.1] using congrArg (fun V => V.erase a) he
  have hsurj : Surjective F := by
    intro S
    obtain ⟨hi, hm⟩ := (q36 hia hib hab k S.val).mp S.prop
    rcases hm with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have he : S.val.val.erase a ∈ U := by
        apply mem_powersetCard.mpr
        refine ⟨?_, (card_erase_of_mem ha).trans (congrArg (· - 1) S.val.prop)⟩
        intro x hx
        simp only [D, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
        have hh := mem_erase.mp hx
        exact ⟨fun e => hi (e ▸ hh.2), hh.1, fun e => hb (e ▸ hh.2)⟩
      refine ⟨(true, ⟨_, he⟩), ?_⟩
      exact Subtype.ext (Subtype.ext (insert_erase ha))
    · have he : S.val.val.erase b ∈ U := by
        apply mem_powersetCard.mpr
        refine ⟨?_, (card_erase_of_mem hb).trans (congrArg (· - 1) S.val.prop)⟩
        intro x hx
        simp only [D, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
        have hh := mem_erase.mp hx
        exact ⟨fun e => hi (e ▸ hh.2), fun e => ha (e ▸ hh.2), hh.1⟩
      refine ⟨(false, ⟨_, he⟩), ?_⟩
      exact Subtype.ext (Subtype.ext (insert_erase hb))
  have hc := Fintype.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe] at hc
  have hD : D.card = n - 3 := by
    rw [show D = univ \ {i, a, b} from rfl, Finset.card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    simp [card_insert_of_notMem, hia, hib, hab]
  simpa only [U, p, card_powersetCard, hD] using hc.symm

private def q38 (n : ℕ) (k : Levels n) : ℤˣ :=
  (-1 : ℤˣ) ^ Nat.choose (n - 3) (k.val - 1)

private lemma q39 {i a b : Fin n} (hia : i ≠ a) (hib : i ≠ b)
    (hab : a ≠ b) (k : Levels n) :
    Equiv.Perm.sign (q12 i a b hia hib k) = q38 n k := by
  have h : q12 i a b hia hib * q12 i a b hia hib = 1 := by
    rw [q12, q25]
    funext j
    apply Equiv.ext
    intro S
    apply Subtype.ext
    simp [Equiv.swap_mul_self, q9]
  have h2 : q12 i a b hia hib k ^ 2 = 1 := by
    simpa only [pow_two, Pi.mul_apply, Pi.one_apply] using congrFun h k
  rw [sign_of_pow_two_eq_one h2, card_fixedPoints, sum_cycleType,
    Nat.sub_sub_self (Finset.card_le_univ _), q37 hia hib hab,
    Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rfl

private lemma q40 {p : q0 n} (hp : p ∈ q14 n) :
    (∀ k, sign (p k) = 1) ∨ (∀ k, sign (p k) = q38 n k) := by
  induction hp using Subgroup.closure_induction with
  | mem q hq =>
    obtain ⟨i, a, b, hia, hib, hab, rfl⟩ := hq
    exact Or.inr (q39 hia hib hab)
  | one => exact Or.inl (by simp)
  | mul q r _ _ hq hr =>
    rcases hq with hq | hq <;> rcases hr with hr | hr
    · exact Or.inl (fun k => by simp [hq k, hr k])
    · exact Or.inr (fun k => by simp [hq k, hr k])
    · exact Or.inr (fun k => by simp [hq k, hr k])
    · exact Or.inl (fun k => by simp [hq k, hr k, Int.units_mul_self])
  | inv q _ hq =>
    rcases hq with hq | hq
    · exact Or.inl (fun k => by simp [hq k])
    · exact Or.inr (fun k => by simp [hq k])

private lemma q41 {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (S : Finset (Fin n)) : b ∈ S.map (q18 a b c).toEmbedding ↔ a ∈ S := by
  have h : (q18 a b c).symm b = a := by
    apply (q18 a b c).symm_apply_eq.mpr
    simp [q19 hab hac hbc]
  rw [mem_map_equiv, h]

private lemma q42 {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (S : Finset (Fin n)) : c ∈ S.map (q18 a b c).toEmbedding ↔ b ∈ S := by
  have h : (q18 a b c).symm c = b := by
    apply (q18 a b c).symm_apply_eq.mpr
    simp [q19 hab hac hbc, hab.symm]
  rw [mem_map_equiv, h]

private lemma q43 {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (S : Finset (Fin n)) : a ∈ S.map (q18 a b c).toEmbedding ↔ c ∈ S := by
  have h : (q18 a b c).symm a = c := by
    apply (q18 a b c).symm_apply_eq.mpr
    simp [q19 hab hac hbc, hac.symm, hbc.symm]
  rw [mem_map_equiv, h]

private lemma q44 {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (S : Finset (Fin n)) :
    S.map (q18 a b c).toEmbedding = S ↔
      ((a ∈ S ↔ b ∈ S) ∧ (b ∈ S ↔ c ∈ S)) := by
  constructor
  · intro h
    have hb := q41 hab hac hbc S
    have hc := q42 hab hac hbc S
    rw [h] at hb hc
    exact ⟨hb.symm, hc.symm⟩
  · rintro ⟨h1, h2⟩
    ext x
    by_cases ha : x = a
    · subst x; exact (q43 hab hac hbc S).trans (h1.trans h2).symm
    by_cases hb : x = b
    · subst x; exact (q41 hab hac hbc S).trans h1
    by_cases hc : x = c
    · subst x; exact (q42 hab hac hbc S).trans h2
    exact q3 _ _ (q24 ha hb hc)

private lemma q45 {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {S : Finset (Fin n)} (hb : b ∉ S) (hc : c ∉ S) :
    S.map (q18 a b c).toEmbedding = S.map (Equiv.swap a b).toEmbedding := by
  ext x
  rw [q33]
  by_cases hxa : x = a
  · subst x; rw [q43 hab hac hbc, Equiv.swap_apply_left]; simp [hb, hc]
  by_cases hxb : x = b
  · subst x; rw [q41 hab hac hbc, Equiv.swap_apply_right]
  by_cases hxc : x = c
  · subst x
    rw [q42 hab hac hbc, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    simp [hb, hc]
  rw [q3 _ _ (q24 hxa hxb hxc), Equiv.swap_apply_of_ne_of_ne hxa hxb]

private def q46 (a b c : Fin n) : Finset (Fin n) := univ \ {a, b, c}

private lemma q47 {a b c x : Fin n} :
    x ∈ q46 a b c ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  simp [q46, not_or]

private def q48 (a b c : Fin n) (T : Finset (Fin n)) : q0 n :=
  q6 (q22 (q46 a b c) T) (q18 a b c)
    (q23 _ _ _ (fun _ hx =>
      q24 (q47.mp hx).1 (q47.mp hx).2.1 (q47.mp hx).2.2))

private lemma q49 (a b c : Fin n) (T : Finset (Fin n))
    (k : Levels n) (S : Layer n k) :
    (q48 a b c T k S).val =
      if q22 (q46 a b c) T S.val then S.val.map (q18 a b c).toEmbedding
      else S.val :=
  q7 _ _ _ _ _

private lemma q50 {a b c i : Fin n} {T : Finset (Fin n)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hi : i ∈ q46 a b c) (hiT : i ∉ T) :
    q48 a b c T ∈ q14 n := by
  obtain ⟨hia, hib, hic⟩ := q47.mp hi
  convert q32 hab hac hbc hia hib hic (q46 a b c) T
    (fun _ hx => q47.mp hx) using 1
  exact q31 (fun S =>
    ⟨fun h => ⟨fun hS => hiT ((h i hi).mp hS), h⟩, And.right⟩)

private lemma q51 {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (T : Finset (Fin n)) (k : Levels n) (S : Layer n k) :
    q48 a b c T k S ≠ S ↔
      q22 (q46 a b c) T S.val ∧
        ¬ ((a ∈ S.val ↔ b ∈ S.val) ∧ (b ∈ S.val ↔ c ∈ S.val)) := by
  rw [← Subtype.coe_ne_coe, q49]
  by_cases h : q22 (q46 a b c) T S.val
  · rw [if_pos h, ne_eq, q44 hab hac hbc]; simp [h]
  · simp [h]

private def q52 {M : Type*} [Group M] (p q : M) : M := p * q * p⁻¹ * q⁻¹

private lemma q53 {M : Type*} [Group M] {H : Subgroup M} {p q : M}
    (hp : p ∈ H) (hq : q ∈ H) : q52 p q ∈ H :=
  H.mul_mem (H.mul_mem (H.mul_mem hp hq) (H.inv_mem hp)) (H.inv_mem hq)

private lemma q54 {α : Type*} {p q : Equiv.Perm α}
    (h : p.Disjoint q) : q52 p q = 1 := by
  unfold q52
  rw [h.commute.eq]
  group

private lemma q55 {α : Type*} [DecidableEq α] {p q : Equiv.Perm α} {s : α}
    (hp : p s ≠ s) (_hq : q s ≠ s)
    (h : ∀ x, p x ≠ x → q x ≠ x → x = s) :
    q52 p q = q18 s (p s) (q s) := by
  have hps : p (p s) ≠ p s := fun e => hp (p.injective e)
  have hqs : q (p s) = p s := by
    by_contra hn
    exact hp (h (p s) hps hn)
  let t := Equiv.swap s (p s)
  have hd : (t * p).Disjoint q := by
    intro x
    by_cases hx : q x = x
    · exact Or.inr hx
    left
    simp only [Equiv.Perm.mul_apply]
    by_cases hs : x = s
    · subst x; exact Equiv.swap_apply_right _ _
    have hf : p x = x := by
      by_contra hn
      exact hs (h x hn hx)
    rw [hf]
    exact Equiv.swap_apply_of_ne_of_ne hs (fun e => hx (e.symm ▸ hqs))
  have hc : p * q * p⁻¹ = t * q * t := by
    calc
      _ = t * ((t * p) * q) * p⁻¹ := by
        simp [t, mul_assoc, Equiv.swap_mul_self_mul]
      _ = t * (q * (t * p)) * p⁻¹ := by rw [hd.commute.eq]
      _ = _ := by group
  have hconj : q * t * q⁻¹ = Equiv.swap (q s) (p s) := by
    unfold t
    rw [Equiv.mul_swap_eq_swap_mul, hqs, mul_inv_cancel_right]
  calc
    q52 p q = t * (q * t * q⁻¹) := by
      simp only [q52, hc, mul_assoc]
    _ = _ := by rw [hconj, Equiv.swap_comm (q s), q18]

private lemma q56 {k : Levels n} {p : q0 n}
    (h : ∀ j, j ≠ k → p j = 1) : Pi.mulSingle k (p k) = p := by
  funext j
  by_cases hj : j = k
  · subst j; simp
  · rw [Pi.mulSingle_eq_of_ne hj, h j hj]

private def q57 (k : Levels n) : Subgroup (Equiv.Perm (Layer n k)) :=
  (q14 n).comap (MonoidHom.mulSingle (fun j => Equiv.Perm (Layer n j)) k)

private lemma q58 {k : Levels n} {p : Equiv.Perm (Layer n k)} :
    p ∈ q57 k ↔ Pi.mulSingle k p ∈ q14 n := Iff.rfl

-- Outside the shared target a, the two patterns jointly determine the entire subset.
private lemma q59 {k : Levels n} (hn : 5 ≤ n) (hk : k.val ≤ n - 3)
    (S : Layer n k) {a b : Fin n} (ha : a ∈ S.val) (hb : b ∉ S.val) :
    ∃ W : Layer n k, W ≠ S ∧ W ≠ q2 k (Equiv.swap a b) S ∧
      q18 S (q2 k (Equiv.swap a b) S) W ∈ q57 k := by
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  let D := S.valᶜ.erase b
  have hD : 1 < D.card := by
    have hb' : b ∈ S.valᶜ := by simpa using hb
    rw [show D = S.valᶜ.erase b from rfl, card_erase_of_mem hb', card_compl, Fintype.card_fin,
      S.prop]
    omega
  obtain ⟨c, f, hcD, hfD, hcf⟩ := one_lt_card_iff.mp hD
  have hc : c ∉ S.val := by simpa using (mem_erase.mp hcD).2
  have hf : f ∉ S.val := by simpa using (mem_erase.mp hfD).2
  have hcb := (mem_erase.mp hcD).1
  have hfb := (mem_erase.mp hfD).1
  have hac : a ≠ c := fun e => hc (e ▸ ha)
  have haf : a ≠ f := fun e => hf (e ▸ ha)
  have hsmall : ({a, b, c, f} : Finset (Fin n)).card = 4 := by
    simp [card_insert_of_notMem, hab, hac, haf, hcb.symm, hfb.symm, hcf]
  obtain ⟨d, hd⟩ : ∃ d : Fin n, d ∉ ({a, b, c, f} : Finset (Fin n)) := by
    by_contra! h
    have hh : ({a, b, c, f} : Finset (Fin n)) = univ := eq_univ_of_forall h
    rw [hh, card_univ, Fintype.card_fin] at hsmall
    omega
  simp only [mem_insert, mem_singleton, not_or] at hd
  obtain ⟨hda, hdb, hdc, hdf⟩ := hd
  let p := q48 a b c S.val
  let q := q48 a f d S.val
  have hp : p ∈ q14 n :=
    q50 hab hac hcb.symm (q47.mpr ⟨haf.symm, hfb, hcf.symm⟩) hf
  have hq : q ∈ q14 n :=
    q50 haf (Ne.symm hda) (Ne.symm hdf) (q47.mpr ⟨hab.symm, hfb.symm, (Ne.symm hdb)⟩) hb
  have hpS : p k S = q2 k (Equiv.swap a b) S := by
    apply Subtype.ext
    rw [q49, if_pos (show q22 (q46 a b c) S.val S.val from fun _ _ => Iff.rfl), levelAction_val]
    exact q45 hab hac hcb.symm hb hc
  have hpm : p k S ≠ S := (q51 hab hac hcb.symm _ _ _).mpr
    ⟨fun _ _ => Iff.rfl, fun h => hb (h.1.mp ha)⟩
  have hqm : q k S ≠ S := (q51 haf (Ne.symm hda) (Ne.symm hdf) _ _ _).mpr
    ⟨fun _ _ => Iff.rfl, fun h => hf (h.1.mp ha)⟩
  have hinter (j : Levels n) (R : Layer n j) (hR₁ : p j R ≠ R) (hR₂ : q j R ≠ R) :
      R.val = S.val := by
    obtain ⟨m₁, h₁⟩ := (q51 hab hac hcb.symm _ _ _).mp hR₁
    obtain ⟨m₂, _⟩ := (q51 haf (Ne.symm hda) (Ne.symm hdf) _ _ _).mp hR₂
    have m (x : Fin n) (hx : x ≠ a) : x ∈ R.val ↔ x ∈ S.val := by
      by_cases hxb : x = b
      · subst x; exact m₂ b (q47.mpr ⟨hx, hfb.symm, (Ne.symm hdb)⟩)
      by_cases hxc : x = c
      · subst x; exact m₂ c (q47.mpr ⟨hx, hcf, (Ne.symm hdc)⟩)
      exact m₁ x (q47.mpr ⟨hx, hxb, hxc⟩)
    have har : a ∈ R.val := by
      by_contra h
      have hbr := mt (m b hab.symm).mp hb
      have hcr := mt (m c hac.symm).mp hc
      exact h₁ ⟨iff_of_false h hbr, iff_of_false hbr hcr⟩
    ext x
    by_cases hx : x = a
    · subst x; exact iff_of_true har ha
    · exact m x hx
  let w := q52 p q
  have hw : w ∈ q14 n := q53 hp hq
  have hW : w k = q18 S (p k S) (q k S) :=
    q55 hpm hqm (fun R h₁ h₂ => Subtype.ext (hinter k R h₁ h₂))
  have hout (j : Levels n) (hj : j ≠ k) : w j = 1 := by
    apply q54
    intro R
    by_contra hn
    push Not at hn
    have hRs := hinter j R hn.1 hn.2
    exact hj (Subtype.ext (R.prop.symm.trans ((congrArg Finset.card hRs).trans S.prop)))
  have hne : q k S ≠ p k S := by
    intro e
    have qfix : q k (p k S) = p k S := by
      by_contra hq'
      have hp' : p k (p k S) ≠ p k S := fun h => hpm ((p k).injective h)
      exact hpm (Subtype.ext (hinter k _ hp' hq'))
    exact hpm ((q k).injective (e.trans qfix.symm) |>.symm)
  refine ⟨q k S, hqm, hpS ▸ hne, ?_⟩
  rw [← hpS, ← hW, q58, q56 hout]
  exact hw


private lemma q60 {k : Levels n} (P : Layer n k → Prop)
    (step : ∀ (S : Layer n k) {a b : Fin n}, a ∈ S.val → b ∉ S.val →
      P S → P (q2 k (Equiv.swap a b) S)) (T S : Layer n k) (hS : P S) : P T := by
  generalize hdist : (T.val \ S.val).card = d
  induction d using Nat.strong_induction_on generalizing S with
  | h d ih =>
    by_cases hst : S = T
    · exact hst ▸ hS
    have h₁ : ¬ S.val ⊆ T.val := fun h =>
      hst (Subtype.ext (eq_of_subset_of_card_le h (T.prop.trans S.prop.symm).le))
    have h₂ : ¬ T.val ⊆ S.val := fun h =>
      hst (Subtype.ext (eq_of_subset_of_card_le h (S.prop.trans T.prop.symm).le)).symm
    obtain ⟨a, ha⟩ := sdiff_nonempty.mpr h₁
    obtain ⟨b, hb⟩ := sdiff_nonempty.mpr h₂
    obtain ⟨haS, haT⟩ := mem_sdiff.mp ha
    obtain ⟨hbT, hbS⟩ := mem_sdiff.mp hb
    let R := q2 k (Equiv.swap a b) S
    have hR : P R := step S haS hbS hS
    have hRd : T.val \ R.val = (T.val \ S.val).erase b := by
      rw [levelAction_val, q35 haS hbS]
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase]
      by_cases hxa : x = a
      · subst x; simp [haT]
      by_cases hxb : x = b
      · subst x; simp
      simp [hxa, hxb]
    have hlt : (T.val \ R.val).card < d := by
      rw [hRd, ← hdist]
      exact card_erase_lt_of_mem hb
    exact ih _ hlt R hR rfl

private lemma q61 (k : Levels n) : Nonempty (Layer n k) := by
  have hk := (mem_Icc.mp k.prop).2
  have hle : k.val ≤ (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq hle
  exact ⟨⟨s, hs⟩⟩

private lemma q62 {k : Levels n} (S : Layer n k) :
    ∃ a b : Fin n, a ∈ S.val ∧ b ∉ S.val := by
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp k.prop
  have hcard := S.prop
  have hpos : 0 < S.val.card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp hpos
  have hpos' : 0 < S.valᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨b, hb⟩ := card_pos.mp hpos'
  exact ⟨a, b, ha, by simpa using hb⟩

private lemma q63 {α : Type*} [Fintype α] [DecidableEq α]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsThreeCycle (q18 a b c) := by
  rw [q18, Equiv.swap_comm a b]
  exact isThreeCycle_swap_mul_swap_same hab.symm hbc hac

open scoped Pointwise

-- Exchange edges give transitivity. A block with two points cannot cross a supported q18.
private lemma q64 {k : Levels n} (H : Subgroup (Equiv.Perm (Layer n k)))
    (step : ∀ (S : Layer n k) {a b : Fin n}, a ∈ S.val → b ∉ S.val →
      ∃ W : Layer n k, W ≠ S ∧ W ≠ q2 k (Equiv.swap a b) S ∧
        q18 S (q2 k (Equiv.swap a b) S) W ∈ H) :
    alternatingGroup (Layer n k) ≤ H := by
  have hex (S : Layer n k) {a b : Fin n} (ha : a ∈ S.val) (hb : b ∉ S.val) :
      S ≠ q2 k (Equiv.swap a b) S := by
    intro he
    have hab : a ≠ b := fun e => hb (e ▸ ha)
    have hm := congrArg Subtype.val he
    rw [levelAction_val] at hm
    exact hb ((q34 hab S.val).mp hm.symm |>.mp ha)
  have hprim : MulAction.IsPreprimitive H (Layer n k) := by
    refine { toIsPretransitive := ?_, isTrivialBlock_of_isBlock := ?_ }
    · refine ⟨fun S T => ?_⟩
      apply q60 (fun R => ∃ g : H, g • S = R) _ T S ⟨1, one_smul _ _⟩
      intro R a b ha hb hR
      obtain ⟨g, hg⟩ := hR
      obtain ⟨W, hW₁, hW₂, hW⟩ := step R ha hb
      let V := q2 k (Equiv.swap a b) R
      let u : H := ⟨q18 R V W, hW⟩
      use u * g
      rw [mul_smul, hg]
      change q18 R V W R = V
      rw [q19 (show R ≠ V from hex R ha hb) hW₁.symm hW₂.symm, if_pos rfl]
    · intro B hB
      by_cases he : B.Subsingleton
      · exact Or.inl he
      right
      obtain ⟨S, hS, Z, hZ, hSZ⟩ := Set.not_subsingleton_iff.mp he
      apply Set.eq_univ_of_forall
      intro T
      apply q60 (· ∈ B) _ T S hS
      intro R a b ha hb hR
      let V := q2 k (Equiv.swap a b) R
      change V ∈ B
      by_contra hV
      obtain ⟨W, hW₁, hW₂, hW⟩ := step R ha hb
      let u : H := ⟨q18 R V W, hW⟩
      have huR : u • R = V := by
        change q18 R V W R = V
        rw [q19 (show R ≠ V from hex R ha hb) hW₁.symm hW₂.symm, if_pos rfl]
      obtain ⟨C, hC, hCR⟩ : ∃ C ∈ B, C ≠ R := by
        by_cases h : S = R
        · exact ⟨Z, hZ, fun h' => hSZ (h.trans h'.symm)⟩
        · exact ⟨S, hS, h⟩
      have hCV : C ≠ V := fun e => hV (e ▸ hC)
      have huC : u • C ∈ B := by
        change q18 R V W C ∈ B
        by_cases hCW : C = W
        · rw [q19 (show R ≠ V from hex R ha hb) hW₁.symm hW₂.symm, if_neg hCR, if_neg hCV, if_pos hCW]
          exact hR
        · rw [q19 (show R ≠ V from hex R ha hb) hW₁.symm hW₂.symm, if_neg hCR, if_neg hCV, if_neg hCW]
          exact hC
      have hBu : u • B = B := hB.smul_eq_of_mem hC huC
      exact hV (huR ▸ hBu ▸ Set.smul_mem_smul_set hR)
  obtain ⟨S⟩ := q61 k
  obtain ⟨a, b, ha, hb⟩ := q62 S
  obtain ⟨W, hW₁, hW₂, hW⟩ := step S ha hb
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim
    (q63 (hex S ha hb) hW₁.symm hW₂.symm) hW

private lemma q65 {k : Levels n} (hn : 5 ≤ n) (hk : k.val ≤ n - 3) :
    alternatingGroup (Layer n k) ≤ q57 k :=
  q64 _ (fun S _ _ ha hb => q59 hn hk S ha hb)

private lemma q66 (e : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
  ext i
  simp only [mem_compl, mem_map_equiv]

private lemma q67 {k : Levels n} (hk : k.val = n - 2) (hn : 2 ≤ n)
    (S : Layer n k) {i : Fin n} (hi : i ∉ S.val) :
    ∃ x : Fin n, x ≠ i ∧ S.valᶜ = {i, x} := by
  have hi' : i ∈ S.valᶜ := mem_compl.mpr hi
  have hcard : (S.valᶜ.erase i).card = 1 := by
    rw [card_erase_of_mem hi', card_compl, Fintype.card_fin, S.prop, hk]
    omega
  obtain ⟨x, hx⟩ := card_eq_one.mp hcard
  have hxi : x ≠ i := (mem_erase.mp (hx ▸ mem_singleton_self x)).1
  refine ⟨x, hxi, ?_⟩
  rw [← hx, insert_erase hi']

-- The upper-layer cycle can move subsets in just two layers. Cancel the lower component.
set_option maxHeartbeats 2000000 in
private lemma q68 {k : Levels n} (hn : 5 ≤ n) (hk : k.val = n - 2)
    (S : Layer n k) {a b : Fin n} (ha : a ∈ S.val) (hb : b ∉ S.val) :
    ∃ W : Layer n k, W ≠ S ∧ W ≠ q2 k (Equiv.swap a b) S ∧
      q18 S (q2 k (Equiv.swap a b) S) W ∈ q57 k := by
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  obtain ⟨d, hd⟩ : (S.val.erase a).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem ha, S.prop, hk]
    omega
  obtain ⟨hda, hdS⟩ := mem_erase.mp hd
  have had : a ≠ d := hda.symm
  have hdb : d ≠ b := fun e => hb (e ▸ hdS)
  obtain ⟨i, hib, hSi'⟩ := q67 hk (by omega) S hb
  have hSi : S.valᶜ = {i, b} := hSi'.trans (by rw [Finset.pair_comm])
  have hi : i ∉ S.val := mem_compl.mp (hSi.symm ▸ mem_insert_self _ _)
  have hia : i ≠ a := fun e => hi (e.symm ▸ ha)
  have hid : i ≠ d := fun e => hi (e.symm ▸ hdS)
  let p := q48 a d b S.val
  have hp : p ∈ q14 n :=
    q50 had hab hdb (q47.mpr ⟨hia, hid, hib⟩) hi
  have hsupp (j : Levels n) (R : Layer n j) (hR : p j R ≠ R) :
      R.valᶜ ⊆ {i, a, d, b} ∧ i ∉ R.val := by
    obtain ⟨m, _⟩ := (q51 had hab hdb _ _ _).mp hR
    refine ⟨?_, fun hRi => hi ((m i (q47.mpr ⟨hia, hid, hib⟩)).mp hRi)⟩
    intro x hx
    by_contra h
    simp only [mem_insert, mem_singleton, not_or] at h
    have hxS : x ∉ S.val := fun hxS =>
      (mem_compl.mp hx) ((m x (q47.mpr ⟨h.2.1, h.2.2.1, h.2.2.2⟩)).mpr hxS)
    have := mem_compl.mpr hxS
    rw [hSi] at this
    simp [h.1, h.2.2.2] at this
  have hout (j : Levels n) (hj : j.val ≠ n - 2) (hj' : j.val ≠ n - 3) : p j = 1 := by
    apply Equiv.ext
    intro R
    change p j R = R
    by_contra hm
    obtain ⟨hm', hne⟩ := (q51 had hab hdb _ _ _).mp hm
    have hs := (hsupp j R hm).1
    have hb' : R.valᶜ ≠ {i,a,d,b} := by
      intro h
      apply hne
      have haR : a ∉ R.val := mem_compl.mp (h.symm ▸ by simp)
      have hdR : d ∉ R.val := mem_compl.mp (h.symm ▸ by simp)
      have hbR : b ∉ R.val := mem_compl.mp (h.symm ▸ by simp)
      simp [haR, hdR, hbR]
    have hcard := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hb'⟩)
    rw [card_compl, Fintype.card_fin, R.prop] at hcard
    have h4 : ({i,a,d,b} : Finset (Fin n)).card ≤ 4 := by
      calc
        _ ≤ ({a,d,b} : Finset (Fin n)).card + 1 := card_insert_le _ _
        _ ≤ (({d,b} : Finset (Fin n)).card + 1) + 1 := Nat.add_le_add_right (card_insert_le _ _) _
        _ ≤ 4 := by simpa using Nat.add_le_add_right (Nat.add_le_add_right
          (card_insert_le d ({b} : Finset (Fin n))) 1) 1
    have hle := (mem_Icc.mp j.prop).2
    omega
  have hev : ∀ j, sign (p j) = 1 := by
    apply (q40 hp).resolve_right
    intro hs
    let j : Levels n := ⟨1, mem_Icc.mpr ⟨by decide, by omega⟩⟩
    have h1 := hout j (by change 1 ≠ n - 2; omega) (by change 1 ≠ n - 3; omega)
    have hh := hs j
    rw [h1, _root_.map_one] at hh
    norm_num [q38, j] at hh
  let j : Levels n := ⟨n - 3, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hjk : j ≠ k := fun h => by
    have he := congrArg Subtype.val h
    change n - 3 = k.val at he
    omega
  have hj : p j ∈ q57 j :=
    q65 hn (Nat.le_refl _) (mem_alternatingGroup.mpr (hev j))
  let w := p * Pi.mulSingle j (p j)⁻¹
  have hw : w ∈ q14 n := (q14 n).mul_mem hp
    (q58.mp ((q57 j).inv_mem hj))
  have hwk : w k = p k := by
    simp [w, Pi.mulSingle_eq_of_ne hjk.symm]
  have hwo (l : Levels n) (hl : l ≠ k) : w l = 1 := by
    by_cases hlj : l = j
    · subst l; simp [w]
    change p l * (Pi.mulSingle j ((p j)⁻¹) : q0 n) l = 1
    rw [Pi.mulSingle_eq_of_ne hlj, mul_one]
    exact hout l (fun h => hl (Subtype.ext (h.trans hk.symm))) (fun h => hlj (Subtype.ext h))
  have hpk : p k ∈ q57 k := by
    rw [← hwk, q58, q56 hwo]
    exact hw
  have pstep (R : Layer n k) (x : Fin n) (hR : R.valᶜ = {i,x})
      (hx : x = a ∨ x = d ∨ x = b) :
      (p k R).valᶜ = {i, q18 a d b x} := by
    have hm : q22 (q46 a d b) S.val R.val := by
      intro y hy
      obtain ⟨hya, hyd, hyb⟩ := q47.mp hy
      have hxy : y ≠ x := by rcases hx with rfl | rfl | rfl <;> assumption
      rw [← not_iff_not, ← mem_compl, ← mem_compl, hR, hSi]
      simp [hxy, hyb]
    change ((q48 a d b S.val k R).val)ᶜ = _
    rw [q49, if_pos hm, q66, hR, map_insert, map_singleton]
    simp [q24 hia hid hib]
  let V := p k S
  let W := p k V
  have hV : V.valᶜ = {i,a} := by
    rw [pstep S b hSi (Or.inr (Or.inr rfl))]
    simp [q19 had hab hdb, hab.symm, hdb.symm]
  have hW : W.valᶜ = {i,d} := by
    rw [pstep V a hV (Or.inl rfl)]
    simp [q19 had hab hdb]
  have hWS : p k W = S := by
    apply Subtype.ext
    apply compl_injective
    rw [pstep W d hW (Or.inr (Or.inl rfl)), hSi]
    simp [q19 had hab hdb, had.symm]
  have hSV : S ≠ V := by
    intro h

    have he := congrArg (fun R : Layer n k => R.valᶜ) h
    rw [hSi, hV] at he
    have hm : a ∈ ({i,b} : Finset (Fin n)) := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    simp [hia.symm, hab] at hm
  have hSW : S ≠ W := by
    intro h
    have he := congrArg (fun R : Layer n k => R.valᶜ) h
    rw [hSi, hW] at he
    have hm : d ∈ ({i,b} : Finset (Fin n)) := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    simp [hid.symm, hdb] at hm
  have hVW : V ≠ W := fun h => hSW (((congrArg (p k) h).trans hWS).symm)
  have hV' : V = q2 k (Equiv.swap a b) S := by
    apply Subtype.ext
    apply compl_injective
    rw [hV, levelAction_val, q66, hSi, map_insert, map_singleton]
    simp [Equiv.swap_apply_of_ne_of_ne hia hib]
  have he : p k = q18 S V W := by
    apply Equiv.ext
    intro R
    by_cases hRS : R = S
    · subst R; simp [q19 hSV hSW hVW, V]
    by_cases hRV : R = V
    · subst R; simp [q19 hSV hSW hVW, hSV.symm, W]
    by_cases hRW : R = W
    · subst R; simp [q19 hSV hSW hVW, hSW.symm, hVW.symm, hWS]
    rw [q19 hSV hSW hVW]
    simp only [hRS, hRV, hRW, if_false]
    by_contra hR
    have hs := hsupp k R hR
    obtain ⟨x, hxi, hx⟩ := q67 hk (by omega) R hs.2
    have hx4 : x ∈ ({i,a,d,b} : Finset (Fin n)) := hs.1 (hx.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    simp only [mem_insert, mem_singleton, hxi, false_or] at hx4
    rcases hx4 with rfl | rfl | rfl
    · exact hRV (Subtype.ext (compl_injective (hx.trans hV.symm)))
    · exact hRW (Subtype.ext (compl_injective (hx.trans hW.symm)))
    · exact hRS (Subtype.ext (compl_injective (hx.trans hSi.symm)))
  refine ⟨W, hSW.symm, hV' ▸ hVW.symm, ?_⟩
  rw [← hV', ← he]
  exact hpk

private def q69 {n : ℕ} (instruction : Fin n × Fin n × Fin n) : q0 n :=
  if h : instruction.1 ≠ instruction.2.1 ∧ instruction.1 ≠ instruction.2.2 then
    q12 instruction.1 instruction.2.1 instruction.2.2 h.1 h.2
  else 1

private lemma q70 {n : ℕ} (x : Fin n × Fin n × Fin n) :
    q69 x ∈ q14 n := by
  unfold q69
  split
  · exact q15 _ _ _ _ _
  · exact (q14 n).one_mem

private def q71 {n : ℕ} (word : List (Fin n × Fin n × Fin n)) : q0 n :=
  (word.map q69).prod

private lemma q72 {n : ℕ} (word : List (Fin n × Fin n × Fin n)) :
    q71 word ∈ q14 n := by
  induction word with
  | nil => exact (q14 n).one_mem
  | cons a w ih => exact (q14 n).mul_mem (q70 a) ih

private def q73 (s : Finset (Fin n)) : ℕ := ∑ x ∈ s, 2 ^ x.val


private def q74 (k : Levels 3) (a b c : Layer 3 k) :
    List (Fin 3 × Fin 3 × Fin 3) :=
  match k.val, q73 a.val, q73 b.val, q73 c.val with
  | 1, 1, 2, 4 | 1, 2, 4, 1 | 1, 4, 1, 2 => [(0, 1, 2), (1, 0, 2)]
  | 1, 1, 4, 2 | 1, 4, 2, 1 | 1, 2, 1, 4 => [(0, 1, 2), (2, 0, 1)]
  | _, _, _, _ => []

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 800000 in
private lemma q75 :
    ∀ (k : Levels 3) (a b c : Layer 3 k), a ≠ b → a ≠ c → b ≠ c →
      ∀ (j : Levels 3) (S : Layer 3 j),
        q71 (q74 k a b c) j S = (Pi.mulSingle k (q18 a b c) : q0 3) j S := by
  decide +kernel

private lemma q76 (k : Levels 3) (a b c : Layer 3 k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : q18 a b c ∈ q57 k := by
  rw [q58]
  have he : q71 (q74 k a b c) = Pi.mulSingle k (q18 a b c) := by
    funext j
    exact Equiv.ext (q75 k a b c hab hac hbc j)
  rw [← he]
  exact q72 _


private def q77 (k : Levels 4) (a b c : Layer 4 k) :
    List (Fin 4 × Fin 4 × Fin 4) :=
  match k.val, q73 a.val, q73 b.val, q73 c.val with
  | 1, 1, 2, 4 | 1, 2, 4, 1 | 1, 4, 1, 2 => [(0, 1, 2), (3, 0, 1), (0, 1, 2), (3, 0, 1)]
  | 1, 1, 4, 2 | 1, 4, 2, 1 | 1, 2, 1, 4 => [(0, 1, 2), (3, 0, 2), (0, 1, 2), (3, 0, 2)]
  | 1, 1, 2, 8 | 1, 2, 8, 1 | 1, 8, 1, 2 => [(0, 1, 3), (2, 0, 1), (0, 1, 3), (2, 0, 1)]
  | 1, 1, 8, 2 | 1, 8, 2, 1 | 1, 2, 1, 8 => [(0, 1, 3), (2, 0, 3), (0, 1, 3), (2, 0, 3)]
  | 1, 1, 4, 8 | 1, 4, 8, 1 | 1, 8, 1, 4 => [(0, 2, 3), (1, 0, 2), (0, 2, 3), (1, 0, 2)]
  | 1, 1, 8, 4 | 1, 8, 4, 1 | 1, 4, 1, 8 => [(0, 2, 3), (1, 0, 3), (0, 2, 3), (1, 0, 3)]
  | 1, 2, 4, 8 | 1, 4, 8, 2 | 1, 8, 2, 4 => [(0, 1, 2), (2, 1, 3), (0, 1, 2), (2, 1, 3)]
  | 1, 2, 8, 4 | 1, 8, 4, 2 | 1, 4, 2, 8 => [(0, 1, 2), (1, 2, 3), (0, 1, 2), (1, 2, 3)]
  | 2, 3, 5, 6 | 2, 5, 6, 3 | 2, 6, 3, 5 => [(0, 1, 2), (3, 0, 1), (0, 1, 2), (3, 0, 2)]
  | 2, 3, 6, 5 | 2, 6, 5, 3 | 2, 5, 3, 6 => [(0, 1, 2), (3, 0, 2), (0, 1, 2), (3, 0, 1)]
  | 2, 3, 5, 9 | 2, 5, 9, 3 | 2, 9, 3, 5 => [(0, 1, 2), (1, 2, 3), (0, 1, 2), (2, 1, 3)]
  | 2, 3, 9, 5 | 2, 9, 5, 3 | 2, 5, 3, 9 => [(0, 1, 2), (2, 1, 3), (0, 1, 2), (1, 2, 3)]
  | 2, 3, 5, 10 | 2, 5, 10, 3 | 2, 10, 3, 5 => [(0, 1, 2), (1, 0, 3), (0, 1, 2), (2, 0, 3)]
  | 2, 3, 10, 5 | 2, 10, 5, 3 | 2, 5, 3, 10 => [(1, 0, 3), (0, 1, 2), (1, 0, 3), (3, 1, 2)]
  | 2, 3, 5, 12 | 2, 5, 12, 3 | 2, 12, 3, 5 => [(1, 0, 3), (0, 1, 2), (2, 0, 3), (0, 1, 2)]
  | 2, 3, 12, 5 | 2, 12, 5, 3 | 2, 5, 3, 12 => [(0, 1, 2), (1, 0, 3), (3, 1, 2), (2, 0, 3)]
  | 2, 3, 6, 9 | 2, 6, 9, 3 | 2, 9, 3, 6 => [(1, 0, 2), (0, 1, 3), (1, 0, 2), (2, 1, 3)]
  | 2, 3, 9, 6 | 2, 9, 6, 3 | 2, 6, 3, 9 => [(0, 1, 3), (1, 0, 2), (0, 1, 3), (3, 0, 2)]
  | 2, 3, 6, 10 | 2, 6, 10, 3 | 2, 10, 3, 6 => [(0, 2, 3), (1, 0, 2), (2, 0, 3), (1, 0, 2)]
  | 2, 3, 10, 6 | 2, 10, 6, 3 | 2, 6, 3, 10 => [(0, 2, 3), (1, 0, 3), (3, 0, 2), (1, 0, 3)]
  | 2, 3, 6, 12 | 2, 6, 12, 3 | 2, 12, 3, 6 => [(0, 1, 3), (1, 0, 2), (2, 1, 3), (1, 0, 2)]
  | 2, 3, 12, 6 | 2, 12, 6, 3 | 2, 6, 3, 12 => [(1, 0, 2), (0, 1, 3), (3, 0, 2), (2, 1, 3)]
  | 2, 3, 9, 10 | 2, 9, 10, 3 | 2, 10, 3, 9 => [(0, 1, 3), (2, 0, 1), (0, 1, 3), (2, 0, 3)]
  | 2, 3, 10, 9 | 2, 10, 9, 3 | 2, 9, 3, 10 => [(0, 1, 3), (2, 0, 3), (0, 1, 3), (2, 0, 1)]
  | 2, 3, 9, 12 | 2, 9, 12, 3 | 2, 12, 3, 9 => [(1, 0, 2), (0, 1, 3), (3, 0, 2), (0, 1, 3)]
  | 2, 3, 12, 9 | 2, 12, 9, 3 | 2, 9, 3, 12 => [(0, 1, 3), (1, 0, 2), (2, 1, 3), (3, 0, 2)]
  | 2, 3, 10, 12 | 2, 10, 12, 3 | 2, 12, 3, 10 => [(0, 1, 2), (1, 0, 3), (3, 1, 2), (1, 0, 3)]
  | 2, 3, 12, 10 | 2, 12, 10, 3 | 2, 10, 3, 12 => [(1, 0, 3), (0, 1, 2), (2, 0, 3), (3, 1, 2)]
  | 2, 5, 6, 9 | 2, 6, 9, 5 | 2, 9, 5, 6 => [(2, 0, 1), (0, 2, 3), (2, 0, 1), (1, 2, 3)]
  | 2, 5, 9, 6 | 2, 9, 6, 5 | 2, 6, 5, 9 => [(0, 2, 3), (2, 0, 1), (0, 2, 3), (3, 0, 1)]
  | 2, 5, 6, 10 | 2, 6, 10, 5 | 2, 10, 5, 6 => [(0, 2, 3), (2, 0, 1), (1, 2, 3), (2, 0, 1)]
  | 2, 5, 10, 6 | 2, 10, 6, 5 | 2, 6, 5, 10 => [(2, 0, 1), (0, 2, 3), (3, 0, 1), (1, 2, 3)]
  | 2, 5, 6, 12 | 2, 6, 12, 5 | 2, 12, 5, 6 => [(0, 1, 3), (2, 0, 1), (1, 0, 3), (2, 0, 1)]
  | 2, 5, 12, 6 | 2, 12, 6, 5 | 2, 6, 5, 12 => [(0, 1, 3), (2, 0, 3), (3, 0, 1), (2, 0, 3)]
  | 2, 5, 9, 10 | 2, 9, 10, 5 | 2, 10, 5, 9 => [(2, 0, 1), (0, 2, 3), (3, 0, 1), (0, 2, 3)]
  | 2, 5, 10, 9 | 2, 10, 9, 5 | 2, 9, 5, 10 => [(0, 2, 3), (2, 0, 1), (1, 2, 3), (3, 0, 1)]
  | 2, 5, 9, 12 | 2, 9, 12, 5 | 2, 12, 5, 9 => [(0, 2, 3), (1, 0, 2), (0, 2, 3), (1, 0, 3)]
  | 2, 5, 12, 9 | 2, 12, 9, 5 | 2, 9, 5, 12 => [(0, 2, 3), (1, 0, 3), (0, 2, 3), (1, 0, 2)]
  | 2, 5, 10, 12 | 2, 10, 12, 5 | 2, 12, 5, 10 => [(1, 0, 3), (0, 1, 2), (1, 0, 3), (0, 1, 2)]
  | 2, 5, 12, 10 | 2, 12, 10, 5 | 2, 10, 5, 12 => [(0, 1, 2), (1, 0, 3), (0, 1, 2), (1, 0, 3)]
  | 2, 6, 9, 10 | 2, 9, 10, 6 | 2, 10, 6, 9 => [(0, 2, 3), (2, 0, 1), (0, 2, 3), (2, 0, 1)]
  | 2, 6, 10, 9 | 2, 10, 9, 6 | 2, 9, 6, 10 => [(2, 0, 1), (0, 2, 3), (2, 0, 1), (0, 2, 3)]
  | 2, 6, 9, 12 | 2, 9, 12, 6 | 2, 12, 6, 9 => [(0, 1, 3), (1, 0, 2), (0, 1, 3), (1, 0, 2)]
  | 2, 6, 12, 9 | 2, 12, 9, 6 | 2, 9, 6, 12 => [(1, 0, 2), (0, 1, 3), (1, 0, 2), (0, 1, 3)]
  | 2, 6, 10, 12 | 2, 10, 12, 6 | 2, 12, 6, 10 => [(0, 1, 2), (1, 2, 3), (0, 1, 3), (1, 2, 3)]
  | 2, 6, 12, 10 | 2, 12, 10, 6 | 2, 10, 6, 12 => [(0, 1, 2), (2, 1, 3), (0, 2, 3), (2, 1, 3)]
  | 2, 9, 10, 12 | 2, 10, 12, 9 | 2, 12, 9, 10 => [(0, 1, 2), (3, 0, 1), (1, 0, 2), (3, 0, 1)]
  | 2, 9, 12, 10 | 2, 12, 10, 9 | 2, 10, 9, 12 => [(0, 1, 2), (3, 0, 2), (2, 0, 1), (3, 0, 2)]
  | _, _, _, _ => []

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 800000 in
private lemma q78 :
    ∀ (k : Levels 4) (a b c : Layer 4 k), a ≠ b → a ≠ c → b ≠ c →
      ∀ (j : Levels 4) (S : Layer 4 j),
        q71 (q77 k a b c) j S = (Pi.mulSingle k (q18 a b c) : q0 4) j S := by
  decide +kernel

private lemma q79 (k : Levels 4) (a b c : Layer 4 k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : q18 a b c ∈ q57 k := by
  rw [q58]
  have he : q71 (q77 k a b c) = Pi.mulSingle k (q18 a b c) := by
    funext j
    exact Equiv.ext (q78 k a b c hab hac hbc j)
  rw [← he]
  exact q72 _


private lemma q80 {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (Equiv.Perm α))
    (h : ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c → q18 a b c ∈ H) :
    alternatingGroup α ≤ H := by
  rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro g hg
  change IsThreeCycle g at hg
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hg.card_support]; decide)
  have ha' := hg.nodup_iff_mem_support.mpr ha
  have hp : a ≠ g a ∧ a ≠ g (g a) ∧ g a ≠ g (g a) := by simpa [and_assoc] using ha'
  rw [hg.eq_swap_mul_swap_iff_mem_support.mpr ha]
  exact h _ _ _ hp.1 hp.2.1 hp.2.2

private lemma q81 (k : Levels n) : alternatingGroup (Layer n k) ≤ q57 k := by
  by_cases hn : n ≥ 5
  · by_cases hk : k.val ≤ n - 3
    · exact q65 hn hk
    have hk' : k.val = n - 2 := by
      have := (mem_Icc.mp k.prop).2
      omega
    exact q64 _ (fun S _ _ ha hb => q68 hn hk' S ha hb)
  · have hk := mem_Icc.mp k.prop
    have hcases : n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl
    · exact q80 _ (q76 k)
    · exact q80 _ (q79 k)

private lemma q82 (p : q0 n) (h : ∀ k, sign (p k) = 1) :
    p ∈ q14 n := by
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro k
  exact q58.mp (q81 k (mem_alternatingGroup.mpr (h k)))

private lemma q83 (p : q0 n) (h : ∀ k, sign (p k) = q38 n k) :
    p ∈ q14 n := by
  by_cases hn : 3 ≤ n
  · let i : Fin n := ⟨0, by omega⟩
    let a : Fin n := ⟨1, by omega⟩
    let b : Fin n := ⟨2, by omega⟩
    have hia : i ≠ a := fun he => Nat.zero_ne_one (congrArg Fin.val he)
    have hib : i ≠ b := fun he => (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val he)
    have hab : a ≠ b := fun he => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val he)
    let t := q12 i a b hia hib
    have ht : t ∈ q14 n := q15 i a b hia hib
    have hs (k : Levels n) : sign (t k) = q38 n k := q39 hia hib hab k
    have he (k : Levels n) : sign ((p * t⁻¹) k) = 1 := by simp [h k, hs k]
    simpa only [inv_mul_cancel_right] using (q14 n).mul_mem (q82 _ he) ht
  · suffices p = 1 by rw [this]; exact (q14 n).one_mem
    funext k
    have hk := mem_Icc.mp k.prop
    omega

theorem q84 (n : ℕ) (q : Equiv.Perm (Configuration n)) :
    q ∈ Subgroup.closure (generators n) ↔
    ∃ p : ∀ k : Levels n, Equiv.Perm (Layer n k),
      Equiv.piCongrRight p = q ∧
        ((∀ k, Equiv.Perm.sign (p k) = 1) ∨
         (∀ k, Equiv.Perm.sign (p k) =
           (-1 : ℤˣ) ^ Nat.choose (n - 3) (k.val - 1))) := by
  rw [← q17]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, rfl, q40 hp⟩
  · rintro ⟨p, rfl, hp⟩
    refine ⟨p, ?_, rfl⟩
    exact hp.elim (q82 p) (q83 p)
end OMA.S_mo_314996

theorem OMA.solution : type_of% @OMA.S_mo_314996.main := OMA.S_mo_314996.q84
