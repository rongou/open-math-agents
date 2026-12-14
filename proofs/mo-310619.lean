import OMAStatements.S_mo_310619

/-
Crux (aggregation of R-polynomials).
For every type S, finite group W, Coxeter matrix M on S, Coxeter system cs : CoxeterSystem M W
with IsCrystallographic M, subset I : Set S, ordinary : KLFamily cs ∅,
parabolic : KLFamily cs I, and wI ∈ parabolicSubgroup cs I such that
∀ t ∈ parabolicSubgroup cs I, cs.length t ≤ cs.length wI, one has
∀ y z : W, IsMinimalRep cs I y → IsMinimalRep cs I z →
∀ r : parabolicSubgroup cs I,
  (∑ t : parabolicSubgroup cs I, ordinary.R (r.val * y) (t.val * z)) =
    Polynomial.X ^ (cs.length wI - cs.length r.val) * parabolic.R y z.
-/

open OMA.S_mo_310619
open scoped BigOperators

namespace OMA
section
variable {S W : Type*} [Group W] {M : CoxeterMatrix S}
variable (cs : CoxeterSystem M W)

private def signedSimple [DecidableEq W] (i : S) : Equiv.Perm (W × ZMod 2) where
  toFun x := (cs.simple i * x.1 * cs.simple i, x.2 + if x.1 = cs.simple i then 1 else 0)
  invFun x := (cs.simple i * x.1 * cs.simple i, x.2 + if x.1 = cs.simple i then 1 else 0)
  left_inv x := by
    have h : cs.simple i * x.1 * cs.simple i = cs.simple i ↔ x.1 = cs.simple i := by
      constructor
      · intro he
        have h₁ := congrArg (· * cs.simple i) he
        simp only [cs.simple_mul_simple_cancel_right, cs.simple_mul_simple_self] at h₁
        have h₂ := congrArg (cs.simple i * ·) h₁
        simpa only [cs.simple_mul_simple_cancel_left, mul_one] using h₂
      · intro he
        rw [he, cs.simple_mul_simple_cancel_right]
    ext <;> dsimp
    · simp [mul_assoc]
    · rw [if_congr h rfl rfl]
      split_ifs <;> simp [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
  right_inv x := by
    have h : cs.simple i * x.1 * cs.simple i = cs.simple i ↔ x.1 = cs.simple i := by
      constructor
      · intro he
        have h₁ := congrArg (· * cs.simple i) he
        simp only [cs.simple_mul_simple_cancel_right, cs.simple_mul_simple_self] at h₁
        have h₂ := congrArg (cs.simple i * ·) h₁
        simpa only [cs.simple_mul_simple_cancel_left, mul_one] using h₂
      · intro he
        rw [he, cs.simple_mul_simple_cancel_right]
    ext <;> dsimp
    · simp [mul_assoc]
    · rw [if_congr h rfl rfl]
      split_ifs <;> simp [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]

private def signedWord [DecidableEq W] : List S → Equiv.Perm (W × ZMod 2)
  | [] => 1
  | i :: a => signedSimple cs i * signedWord a

private theorem signedWord_fst [DecidableEq W] (a : List S) (x : W × ZMod 2) :
    (signedWord cs a x).1 = cs.wordProd a * x.1 * (cs.wordProd a)⁻¹ := by
  induction a with
  | nil => simp [signedWord]
  | cons i a ih =>
    change cs.simple i * (signedWord cs a x).1 * cs.simple i = _
    rw [ih, cs.wordProd_cons, mul_inv_rev, cs.inv_simple]
    group

private theorem signedWord_snd [DecidableEq W] (a : List S) (x : W × ZMod 2) :
    (signedWord cs a x).2 =
      x.2 + ((cs.leftInvSeq a).count (signedWord cs a x).1 : ZMod 2) := by
  induction a with
  | nil => simp [signedWord]
  | cons i a ih =>
    let z := signedWord cs a x
    have hz : (signedWord cs (i :: a) x).1 = MulAut.conj (cs.simple i) z.1 := by
      change cs.simple i * z.1 * cs.simple i = _
      simp [MulAut.conj_apply]
    have he : MulAut.conj (cs.simple i) z.1 = cs.simple i ↔ z.1 = cs.simple i := by
      have hf : MulAut.conj (cs.simple i) (cs.simple i) = cs.simple i := by
        simp [MulAut.conj_apply]
      conv_lhs => rhs; rw [← hf]
      exact (MulAut.conj (cs.simple i)).injective.eq_iff
    change z.2 + (if z.1 = cs.simple i then 1 else 0) = _
    rw [ih, hz]
    change _ = x.2 + (((cs.simple i :: (cs.leftInvSeq a).map
      (MulAut.conj (cs.simple i))).count (MulAut.conj (cs.simple i) z.1) : ℕ) : ZMod 2)
    simp only [List.count_cons, List.count_map_of_injective _ _
      (MulAut.conj (cs.simple i)).injective, beq_iff_eq, (show cs.simple i = MulAut.conj (cs.simple i) z.1 ↔
        MulAut.conj (cs.simple i) z.1 = cs.simple i from eq_comm), he, Nat.cast_add]
    change x.2 + ((cs.leftInvSeq a).count z.1 : ZMod 2) + _ = _
    split_ifs <;> push_cast <;> abel

private theorem signedWord_even [DecidableEq W] (i j : S) (n : ℕ) :
    signedWord cs (CoxeterSystem.alternatingWord i j (2 * n)) =
      (signedSimple cs i * signedSimple cs j) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
    simp [signedWord, ih, pow_succ', mul_assoc]

private theorem leftInvSeq_relation (i j : S) :
    cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j)) =
      (cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j))).take (M i j) ++
      (cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j))).take (M i j) := by
  let a := cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j))
  have ha : a.length = 2 * M i j := by simp [a]
  have ht : (a.take (M i j)).length = M i j := by simp [ha]; omega
  change a = a.take (M i j) ++ a.take (M i j)
  apply List.ext_getElem (by simp [ha, ht]; omega)
  intro k hk hk'
  by_cases h : k < M i j
  · rw [List.getElem_append_left (by simpa [ht] using h), List.getElem_take]
  · rw [List.getElem_append_right (by simpa [ht] using Nat.le_of_not_gt h),
      List.getElem_take]
    simp only [ht]
    have hk₁ : k < 2 * M i j := ha ▸ hk
    have hk₂ : k - M i j < 2 * M i j := by omega
    change (cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j)))[k] =
      (cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j)))[k - M i j]
    rw [cs.getElem_leftInvSeq_alternatingWord i j (M i j) k hk₁,
      cs.getElem_leftInvSeq_alternatingWord i j (M i j) (k - M i j) hk₂]
    simp only [cs.prod_alternatingWord_eq_mul_pow]
    have he (a : ℕ) : ¬ Even (2 * a + 1) := by
      rintro ⟨b, hb⟩
      omega
    simp only [he, if_false, show ∀ a : ℕ, (2 * a + 1) / 2 = a by omega]
    congr 1
    calc
      (cs.simple j * cs.simple i) ^ k =
          (cs.simple j * cs.simple i) ^ (k - M i j + M i j) := by congr 1; omega
      _ = (cs.simple j * cs.simple i) ^ (k - M i j) := by
        rw [pow_add, M.symmetric i j, cs.simple_mul_simple_pow, mul_one]

private theorem signedLiftable [DecidableEq W] :
    M.IsLiftable (signedSimple cs) := by
  intro i j
  rw [← signedWord_even]
  apply Equiv.ext
  intro x
  apply Prod.ext
  · rw [signedWord_fst, cs.prod_alternatingWord_eq_mul_pow]
    simp [cs.simple_mul_simple_pow]
  · rw [signedWord_snd, leftInvSeq_relation, List.count_append, Nat.cast_add]
    rw [← two_mul]
    simp only [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]
    rfl

private def signedAct [DecidableEq W] : W →* Equiv.Perm (W × ZMod 2) :=
  cs.lift ⟨signedSimple cs, signedLiftable cs⟩

private theorem signedAct_word [DecidableEq W] (a : List S) :
    signedAct cs (cs.wordProd a) = signedWord cs a := by
  induction a with
  | nil => simp [signedWord]
  | cons i a ih =>
    rw [cs.wordProd_cons, map_mul, ih]
    simp [signedAct, signedWord]

private theorem signedAct_simple [DecidableEq W] (i : S) :
    signedAct cs (cs.simple i) = signedSimple cs i := cs.lift_apply_simple _ _

private theorem signedAct_fst [DecidableEq W] (w : W) (x : W × ZMod 2) :
    (signedAct cs w x).1 = w * x.1 * w⁻¹ := by
  obtain ⟨a, rfl⟩ := cs.wordProd_surjective w
  rw [signedAct_word, signedWord_fst]

private theorem reflect_sign [DecidableEq W] {t : W} (ht : cs.IsReflection t) (b : ZMod 2) :
    signedAct cs t (t, b) = (t, b + 1) := by
  obtain ⟨w, i, rfl⟩ := ht
  set t := w * cs.simple i * w⁻¹
  let x := signedAct cs w⁻¹ (t, b)
  have hx : x.1 = cs.simple i := by
    dsimp [x]
    rw [signedAct_fst]
    dsimp [t]
    group
  have hflip : signedAct cs (cs.simple i) x = (x.1, x.2 + 1) := by
    rw [signedAct_simple]
    apply Prod.ext
    · change cs.simple i * x.1 * cs.simple i = x.1
      simp [hx]
    · change x.2 + (if x.1 = cs.simple i then 1 else 0) = x.2 + 1
      rw [if_pos hx]
  have hadd (v : W) (a : W × ZMod 2) :
      signedAct cs v (a.1, a.2 + 1) = ((signedAct cs v a).1, (signedAct cs v a).2 + 1) := by
    obtain ⟨l, rfl⟩ := cs.wordProd_surjective v
    rw [signedAct_word]
    apply Prod.ext
    · simp only [signedWord_fst]
    · simp only [signedWord_snd, signedWord_fst]
      abel
  have hback : signedAct cs w x = (t, b) := by
    change (signedAct cs w * signedAct cs w⁻¹) (t, b) = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  change signedAct cs (w * cs.simple i * w⁻¹) (t, b) = _
  simp only [map_mul, Equiv.Perm.mul_apply]
  change signedAct cs w (signedAct cs (cs.simple i) x) = _
  rw [hflip, hadd, hback]

private theorem signedAct_inv_snd [DecidableEq W] (a : List S) (t : W) (b : ZMod 2) :
    (signedAct cs (cs.wordProd a)⁻¹ (t, b)).2 = b + ((cs.leftInvSeq a).count t : ZMod 2) := by
  let x := signedAct cs (cs.wordProd a)⁻¹ (t, b)
  have hx : signedAct cs (cs.wordProd a) x = (t, b) := by
    change (signedAct cs (cs.wordProd a) * signedAct cs (cs.wordProd a)⁻¹) (t, b) = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have h := signedWord_snd cs a x
  rw [← signedAct_word, hx] at h
  change x.2 = _
  change b = x.2 + _ at h
  rw [h, add_assoc, ← two_mul]
  simp only [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]

private theorem sign_shortens [DecidableEq W] {w t : W}
    (h : (signedAct cs w⁻¹ (t, 0)).2 ≠ 0) :
    cs.length (t * w) < cs.length w := by
  obtain ⟨a, ha, rfl⟩ := cs.exists_isReduced w
  rw [signedAct_inv_snd, zero_add] at h
  have hm : t ∈ cs.leftInvSeq a := by
    by_contra hn
    rw [List.count_eq_zero.mpr hn, Nat.cast_zero] at h
    exact h rfl
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hm
  rw [← List.getD_eq_getElem _ 1 hk] at he
  rw [← he, cs.getD_leftInvSeq_mul_wordProd, ha.eq]
  have hka : k < a.length := by simpa using hk
  have hl := cs.length_wordProd_le (a.eraseIdx k)
  rw [List.length_eraseIdx, if_pos hka] at hl
  omega

private theorem exchange_left {a : List S} {t : W} (ht : cs.IsReflection t)
    (h : cs.length (t * cs.wordProd a) < cs.length (cs.wordProd a)) :
    ∃ k < a.length, t * cs.wordProd a = cs.wordProd (a.eraseIdx k) := by
  classical
  have hn : (signedAct cs (cs.wordProd a)⁻¹ (t, 0)).2 ≠ 0 := by
    intro hzero
    have hone : (signedAct cs (t * cs.wordProd a)⁻¹ (t, 1)).2 = 0 := by
      rw [mul_inv_rev, ht.inv, map_mul, Equiv.Perm.mul_apply, reflect_sign cs ht]
      simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using hzero
    obtain ⟨b, _, hb⟩ := cs.exists_isReduced (t * cs.wordProd a)
    rw [hb, signedAct_inv_snd] at hone
    have hne : (signedAct cs (t * cs.wordProd a)⁻¹ (t, 0)).2 ≠ 0 := by
      rw [hb, signedAct_inv_snd, zero_add]
      intro hz
      rw [hz, add_zero] at hone
      exact one_ne_zero hone
    have hh := sign_shortens cs hne
    rw [← mul_assoc, ht.mul_self, one_mul] at hh
    omega
  rw [signedAct_inv_snd, zero_add] at hn
  have hm : t ∈ cs.leftInvSeq a := by
    by_contra ha
    rw [List.count_eq_zero.mpr ha, Nat.cast_zero] at hn
    exact hn rfl
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm
  rw [← List.getD_eq_getElem _ 1 hk] at hget
  exact ⟨k, by simpa using hk, by rw [← hget, cs.getD_leftInvSeq_mul_wordProd]⟩


private theorem reduced_cons_iff (i : S) (a : List S) :
    cs.IsReduced (i :: a) ↔ cs.IsReduced a ∧ ¬ cs.IsLeftDescent (cs.wordProd a) i := by
  constructor
  · intro h
    have ha := h.drop 1
    change cs.IsReduced a at ha
    refine ⟨ha, (cs.not_isLeftDescent_iff).mpr ?_⟩
    simpa only [CoxeterSystem.IsReduced, cs.wordProd_cons, List.length_cons, ha.eq] using h
  · rintro ⟨ha, hi⟩
    change cs.length (cs.simple i * cs.wordProd a) = a.length + 1
    rw [(cs.not_isLeftDescent_iff).mp hi, ha.eq]

private theorem reduced_concat_iff (a : List S) (i : S) :
    cs.IsReduced (a.concat i) ↔ cs.IsReduced a ∧ ¬ cs.IsRightDescent (cs.wordProd a) i := by
  constructor
  · intro h
    have ha := h.take a.length
    rw [List.concat_eq_append, List.take_left] at ha
    refine ⟨ha, (cs.not_isRightDescent_iff).mpr ?_⟩
    simpa only [CoxeterSystem.IsReduced, cs.wordProd_concat, List.length_concat, ha.eq] using h
  · rintro ⟨ha, hi⟩
    change cs.length (cs.wordProd (a.concat i)) = (a.concat i).length
    rw [cs.wordProd_concat, (cs.not_isRightDescent_iff).mp hi, ha.eq, List.length_concat]

private theorem reduced_subword (a : List S) :
    ∃ b : List S, b.Sublist a ∧ cs.IsReduced b ∧ cs.wordProd b = cs.wordProd a := by
  induction a with
  | nil => exact ⟨[], List.Sublist.refl _, by simp [CoxeterSystem.IsReduced], rfl⟩
  | cons i a ih =>
    obtain ⟨b, hsub, hb, hprod⟩ := ih
    by_cases h : cs.IsLeftDescent (cs.wordProd b) i
    · obtain ⟨k, hk, he⟩ := exchange_left cs (cs.isReflection_simple i) h
      refine ⟨b.eraseIdx k, ((List.eraseIdx_sublist _ _).trans hsub).cons _, ?_, ?_⟩
      · have hlen := (cs.isLeftDescent_iff.mp h)
        rw [he, hb.eq] at hlen
        unfold CoxeterSystem.IsReduced
        rw [List.length_eraseIdx, if_pos hk]
        omega
      · rw [← he, hprod, cs.wordProd_cons]
    · exact ⟨i :: b, hsub.cons₂ _, (reduced_cons_iff cs i b).2 ⟨hb, h⟩,
        by rw [cs.wordProd_cons, cs.wordProd_cons, hprod]⟩

private def reflectionStep (x y : W) : Prop :=
  ∃ t, cs.IsReflection t ∧ x = t * y ∧ cs.length x < cs.length y

private theorem step_simple {x : W} {i : S} (h : ¬ cs.IsLeftDescent x i) :
    reflectionStep cs x (cs.simple i * x) :=
  ⟨cs.simple i, cs.isReflection_simple i, (cs.simple_mul_simple_cancel_left i).symm,
    by rw [cs.not_isLeftDescent_iff.mp h]; omega⟩

private theorem cross_left {x y t : W} {i : S} (ht : cs.IsReflection t)
    (he : x = t * y) (hly : cs.length x + 1 = cs.length y)
    (hx : ¬ cs.IsLeftDescent x i) (hy : cs.IsLeftDescent y i) :
    x = cs.simple i * y := by
  obtain ⟨b, hb, hp⟩ := cs.exists_isReduced (cs.simple i * y)
  have hp' : cs.wordProd (i :: b) = y := by
    rw [cs.wordProd_cons, ← hp, cs.simple_mul_simple_cancel_left]
  have hl := cs.isLeftDescent_iff.mp hy
  rw [hp, hb.eq] at hl
  obtain ⟨k, hk, hdel⟩ := exchange_left cs (a := i :: b) ht (by rw [hp', ← he]; omega)
  rw [hp', ← he] at hdel
  cases k with
  | zero => simpa [← hp] using hdel
  | succ k =>
    have hkb : k < b.length := by simpa using hk
    have hprod : x = cs.simple i * cs.wordProd (b.eraseIdx k) := by
      simpa only [List.eraseIdx_cons_succ, cs.wordProd_cons] using hdel
    have hshort := cs.length_wordProd_le (b.eraseIdx k)
    rw [List.length_eraseIdx, if_pos hkb] at hshort
    have hcancel : cs.simple i * x = cs.wordProd (b.eraseIdx k) := by
      rw [hprod, cs.simple_mul_simple_cancel_left]
    have hh := cs.not_isLeftDescent_iff.mp hx
    rw [hcancel] at hh
    omega

private noncomputable def leftUp (i : S) (x : W) : W := by
  classical
  exact if cs.IsLeftDescent x i then x else cs.simple i * x

private theorem step_leftUp (i : S) {x y : W} (h : reflectionStep cs x y) :
    Relation.ReflTransGen (reflectionStep cs) (leftUp cs i x) (leftUp cs i y) := by
  classical
  obtain ⟨t, ht, he, hlen⟩ := h
  have hconj := ht.conj (cs.simple i)
  have he' : cs.simple i * x = (cs.simple i * t * (cs.simple i)⁻¹) * (cs.simple i * y) := by
    rw [he]
    group
  by_cases hx : cs.IsLeftDescent x i <;> by_cases hy : cs.IsLeftDescent y i
  · simpa [leftUp, hx, hy] using Relation.ReflTransGen.single (show reflectionStep cs x y from
      ⟨t, ht, he, hlen⟩)
  · simpa [leftUp, hx, hy] using
      (Relation.ReflTransGen.single (show reflectionStep cs x y from ⟨t, ht, he, hlen⟩)).tail
        (step_simple cs hy)
  · rw [leftUp, if_neg hx, leftUp, if_pos hy]
    have hx' := cs.not_isLeftDescent_iff.mp hx
    have hy' := cs.isLeftDescent_iff.mp hy
    by_cases hshort : cs.length (cs.simple i * x) < cs.length (cs.simple i * y)
    · exact (Relation.ReflTransGen.single ⟨_, hconj, he', hshort⟩).tail
        (by
          have hy'' := cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hy
          simpa using step_simple cs hy'')
    · have hne := hconj.length_mul_right_ne (cs.simple i * y)
      rw [← he'] at hne
      have hcross := cross_left cs ht he (by omega) hx hy
      rw [hcross, cs.simple_mul_simple_cancel_left]
  · rw [leftUp, if_neg hx, leftUp, if_neg hy]
    have hx' := cs.not_isLeftDescent_iff.mp hx
    have hy' := cs.not_isLeftDescent_iff.mp hy
    exact Relation.ReflTransGen.single ⟨_, hconj, he', by omega⟩

private theorem chain_leftUp (i : S) {x y : W}
    (h : Relation.ReflTransGen (reflectionStep cs) x y) :
    Relation.ReflTransGen (reflectionStep cs) (leftUp cs i x) (leftUp cs i y) := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.trans (step_leftUp cs i hab)

private theorem subword_chain {a b : List S} (ha : cs.IsReduced a) (hb : cs.IsReduced b)
    (h : a.Sublist b) : Relation.ReflTransGen (reflectionStep cs) (cs.wordProd a) (cs.wordProd b) := by
  induction b generalizing a with
  | nil =>
    have : a = [] := List.sublist_nil.mp h
    subst a
    exact .refl
  | cons i b ih =>
    obtain ⟨hb, hbi⟩ := (reduced_cons_iff cs i b).mp hb
    rw [cs.wordProd_cons]
    rcases List.sublist_cons_iff.mp h with hh | ⟨a, rfl, hh⟩
    · exact (ih ha hb hh).tail (step_simple cs hbi)
    · obtain ⟨ha, hai⟩ := (reduced_cons_iff cs i a).mp ha
      simpa only [leftUp, if_neg hai, if_neg hbi, cs.wordProd_cons] using
        chain_leftUp cs i (ih ha hb hh)

private theorem chain_subword {x y : W} (h : Relation.ReflTransGen (reflectionStep cs) x y)
    (b : List S) (hb : cs.IsReduced b) (hp : cs.wordProd b = y) :
    ∃ a : List S, cs.IsReduced a ∧ cs.wordProd a = x ∧ a.Sublist b := by
  induction h generalizing b with
  | refl => exact ⟨b, hb, hp, List.Sublist.refl _⟩
  | tail hxy hyz ih =>
    obtain ⟨t, ht, he, hlen⟩ := hyz
    obtain ⟨k, _, hd⟩ := exchange_left cs (a := b) ht (by rw [hp, ← he]; exact hlen)
    obtain ⟨c, hcb, hc, hpc⟩ := reduced_subword cs (b.eraseIdx k)
    rw [← hd, hp, ← he] at hpc
    obtain ⟨a, ha, hpa, hac⟩ := ih c hc hpc
    exact ⟨a, ha, hpa, hac.trans (hcb.trans (List.eraseIdx_sublist _ _))⟩

private theorem bruhat_subword {x y : W} (h : BruhatLE cs x y)
    (b : List S) (hb : cs.IsReduced b) (hp : cs.wordProd b = y) :
    ∃ a : List S, cs.IsReduced a ∧ cs.wordProd a = x ∧ a.Sublist b := by
  obtain ⟨a, c, ha, hc, rfl, rfl, hac⟩ := h
  exact chain_subword cs (subword_chain cs ha hc hac) b hb hp

private theorem bruhat_trans {x y z : W} (hx : BruhatLE cs x y) (hy : BruhatLE cs y z) :
    BruhatLE cs x z := by
  obtain ⟨b, c, hb, hc, hby, hcz, hbc⟩ := hy
  obtain ⟨a, ha, hax, hab⟩ := bruhat_subword cs hx b hb hby
  exact ⟨a, c, ha, hc, hax, hcz, hab.trans hbc⟩

private theorem bruhat_length {x y : W} (h : BruhatLE cs x y) :
    cs.length x ≤ cs.length y := by
  obtain ⟨a, b, ha, hb, rfl, rfl, hab⟩ := h
  rw [ha.eq, hb.eq]
  exact hab.length_le

private theorem bruhat_eq_of_length {x y : W} (h : BruhatLE cs x y)
    (he : cs.length x = cs.length y) : x = y := by
  obtain ⟨a, b, ha, hb, rfl, rfl, hab⟩ := h
  rw [ha.eq, hb.eq] at he
  rw [hab.eq_of_length he]

private theorem bruhat_refl (x : W) : BruhatLE cs x x := by
  obtain ⟨a, ha, rfl⟩ := cs.exists_isReduced x
  exact ⟨a, a, ha, ha, rfl, rfl, List.Sublist.refl _⟩

private theorem bruhat_right_const {x y : W} {i : S} (hy : cs.IsRightDescent y i)
    (hx : cs.IsRightDescent x i) :
    BruhatLE cs x y ↔ BruhatLE cs (x * cs.simple i) (y * cs.simple i) := by
  obtain ⟨b, hb, hbp⟩ := cs.exists_isReduced (y * cs.simple i)
  have hby : cs.wordProd (b.concat i) = y := by
    rw [cs.wordProd_concat, ← hbp, cs.simple_mul_simple_cancel_right]
  have hb' : cs.IsReduced (b.concat i) := (reduced_concat_iff cs b i).mpr
    ⟨hb, hbp ▸ cs.isRightDescent_iff_not_isRightDescent_mul.mp hy⟩
  constructor
  · intro h
    obtain ⟨a, ha, hap, hab⟩ := bruhat_subword cs h (b.concat i) hb' hby
    obtain ⟨c, d, rfl, hcb, hd⟩ := List.sublist_append_iff.mp (by simpa using hab)
    rcases List.sublist_singleton.mp hd with rfl | rfl
    · simp only [List.append_nil] at ha hap
      obtain ⟨k, hk, he⟩ := exchange_left cs
        (a := c) (t := x * cs.simple i * x⁻¹) (by
          exact (cs.isReflection_simple i).conj x) (by
          rw [hap, show x * cs.simple i * x⁻¹ * x = x * cs.simple i by group]
          exact hx)
      rw [hap, show x * cs.simple i * x⁻¹ * x = x * cs.simple i by group] at he
      obtain ⟨f, hf, hred, hfp⟩ := reduced_subword cs (c.eraseIdx k)
      exact ⟨f, b, hred, hb, hfp.trans he.symm, hbp.symm,
        hf.trans ((List.eraseIdx_sublist _ _).trans hcb)⟩
    · have ha' : cs.IsReduced (c.concat i) := by simpa using ha
      have hpc : cs.wordProd c = x * cs.simple i := by
        rw [← hap, ← List.concat_eq_append, cs.wordProd_concat]
        exact (cs.simple_mul_simple_cancel_right i).symm
      exact ⟨c, b, ((reduced_concat_iff cs c i).mp ha').1, hb, hpc, hbp.symm, hcb⟩
  · intro h
    obtain ⟨a, ha, hap, hab⟩ := bruhat_subword cs h b hb hbp.symm
    refine ⟨a.concat i, b.concat i, (reduced_concat_iff cs a i).2 ⟨ha, ?_⟩,
      hb', ?_, hby, ?_⟩
    · rw [hap]
      exact cs.isRightDescent_iff_not_isRightDescent_mul.mp hx
    · rw [cs.wordProd_concat, hap, cs.simple_mul_simple_cancel_right]
    · simpa using hab.append_right [i]

private theorem bruhat_right_ascent {x y : W} {i : S} (hy : cs.IsRightDescent y i)
    (hx : ¬ cs.IsRightDescent x i) :
    BruhatLE cs x y ↔ BruhatLE cs x (y * cs.simple i) := by
  obtain ⟨b, hb, hbp⟩ := cs.exists_isReduced (y * cs.simple i)
  have hby : cs.wordProd (b.concat i) = y := by
    rw [cs.wordProd_concat, ← hbp, cs.simple_mul_simple_cancel_right]
  have hb' : cs.IsReduced (b.concat i) := (reduced_concat_iff cs b i).mpr
    ⟨hb, hbp ▸ cs.isRightDescent_iff_not_isRightDescent_mul.mp hy⟩
  constructor
  · intro h
    obtain ⟨a, ha, hap, hab⟩ := bruhat_subword cs h (b.concat i) hb' hby
    obtain ⟨c, d, rfl, hcb, hd⟩ := List.sublist_append_iff.mp (by simpa using hab)
    rcases List.sublist_singleton.mp hd with rfl | rfl
    · simp only [List.append_nil] at ha hap
      exact ⟨c, b, ha, hb, hap, hbp.symm, hcb⟩
    · have ha' : cs.IsReduced (c.concat i) := by simpa using ha
      have hpc : cs.wordProd c = x * cs.simple i := by
        rw [← hap, ← List.concat_eq_append, cs.wordProd_concat, cs.simple_mul_simple_cancel_right]
      have hn := ((reduced_concat_iff cs c i).mp ha').2
      rw [hpc] at hn
      exact False.elim (hn (not_not.mp (mt cs.isRightDescent_iff_not_isRightDescent_mul.mpr hx)))
  · intro h
    obtain ⟨a, ha, hap, hab⟩ := bruhat_subword cs h b hb hbp.symm
    exact ⟨a, b.concat i, ha, hb', hap, hby,
      by simpa using hab.trans (List.sublist_append_left b [i])⟩

variable {I : Set S}

private theorem simple_mem_parabolic {i : S} (hi : i ∈ I) :
    cs.simple i ∈ parabolicSubgroup cs I :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

private theorem word_mem_parabolic {a : List S} (ha : ∀ i ∈ a, i ∈ I) :
    cs.wordProd a ∈ parabolicSubgroup cs I := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [cs.wordProd_cons]
    exact (parabolicSubgroup cs I).mul_mem (simple_mem_parabolic cs (ha i (by simp)))
      (ih (fun j hj => ha j (by simp [hj])))

private theorem parabolic_word {r : W} (hr : r ∈ parabolicSubgroup cs I) :
    ∃ a : List S, cs.wordProd a = r ∧ ∀ i ∈ a, i ∈ I := by
  apply Subgroup.closure_induction (p := fun x _ => ∃ a : List S,
    cs.wordProd a = x ∧ ∀ i ∈ a, i ∈ I) _ _ _ _ hr
  · rintro x ⟨i, hi, rfl⟩
    exact ⟨[i], by simp, by simpa using hi⟩
  · exact ⟨[], by simp, by simp⟩
  · rintro x y _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a ++ b, cs.wordProd_append _ _, fun i hi => (List.mem_append.mp hi).elim (ha i) (hb i)⟩
  · rintro x _ ⟨a, rfl, ha⟩
    exact ⟨a.reverse, by simp, by simpa using ha⟩

private theorem parabolic_reduced_word {r : W} (hr : r ∈ parabolicSubgroup cs I) :
    ∃ a : List S, cs.IsReduced a ∧ cs.wordProd a = r ∧ ∀ i ∈ a, i ∈ I := by
  obtain ⟨a, rfl, ha⟩ := parabolic_word cs hr
  obtain ⟨b, hab, hb, hp⟩ := reduced_subword cs a
  exact ⟨b, hb, hp, fun i hi => ha i (hab.subset hi)⟩

private theorem parabolic_lower {u v : W} (h : BruhatLE cs u v)
    (hv : v ∈ parabolicSubgroup cs I) : u ∈ parabolicSubgroup cs I := by
  obtain ⟨a, ha, hp, hI⟩ := parabolic_reduced_word cs hv
  obtain ⟨b, _, rfl, hb⟩ := bruhat_subword cs h a ha hp
  exact word_mem_parabolic cs (fun i hi => hI i (hb.subset hi))

private theorem parabolic_minimum (w : W) :
    ∃ r : parabolicSubgroup cs I, ∀ t : parabolicSubgroup cs I,
      cs.length ((r : W) * w) ≤ cs.length ((t : W) * w) := by
  classical
  have he : ∃ n, ∃ r : parabolicSubgroup cs I, cs.length ((r : W) * w) = n :=
    ⟨cs.length w, 1, by simp⟩
  obtain ⟨r, hr⟩ := Nat.find_spec he
  exact ⟨r, fun t => hr ▸ Nat.find_min' he ⟨t, rfl⟩⟩

private theorem length_parabolic_mul_of_minimum {y : W}
    (hy : ∀ r ∈ parabolicSubgroup cs I, cs.length y ≤ cs.length (r * y))
    {r : W} (hr : r ∈ parabolicSubgroup cs I) :
    cs.length (r * y) = cs.length r + cs.length y := by
  obtain ⟨a, ha, rfl, hI⟩ := parabolic_reduced_word cs hr
  obtain ⟨b, hb, hby⟩ := cs.exists_isReduced y
  suffices h : cs.IsReduced (a ++ b) by
    simpa only [CoxeterSystem.IsReduced, cs.wordProd_append, List.length_append,
      ha.eq, hby, hb.eq] using h
  clear hr
  induction a with
  | nil => simpa using hb
  | cons i a ih =>
    obtain ⟨ha', hia⟩ := (reduced_cons_iff cs i a).mp ha
    have hab := ih ha' (fun j hj => hI j (by simp [hj]))
    apply (reduced_cons_iff cs i (a ++ b)).2
    refine ⟨hab, ?_⟩
    intro hd
    obtain ⟨k, hk, he⟩ := exchange_left cs (cs.isReflection_simple i) hd
    rw [cs.wordProd_append, ← hby] at he
    by_cases hka : k < a.length
    · rw [List.eraseIdx_append_of_lt_length hka, cs.wordProd_append, ← hby, ← mul_assoc,
        mul_left_inj] at he
      have hshort := cs.length_wordProd_le (a.eraseIdx k)
      rw [List.length_eraseIdx, if_pos hka, ← he, cs.not_isLeftDescent_iff.mp hia, ha'.eq] at hshort
      omega
    · have hkb : k - a.length < b.length := by simp at hk; omega
      rw [List.eraseIdx_append_of_length_le (Nat.le_of_not_gt hka), cs.wordProd_append] at he
      let t := (cs.wordProd a)⁻¹ * cs.simple i * cs.wordProd a
      have hma : cs.wordProd a ∈ parabolicSubgroup cs I :=
        word_mem_parabolic cs fun j hj => hI j (by simp [hj])
      have hmt : t ∈ parabolicSubgroup cs I := (parabolicSubgroup cs I).mul_mem
        ((parabolicSubgroup cs I).mul_mem ((parabolicSubgroup cs I).inv_mem hma)
          (simple_mem_parabolic cs (hI i (by simp)))) hma
      have he' : t * y = cs.wordProd (b.eraseIdx (k - a.length)) := by
        dsimp [t]
        rw [mul_assoc, mul_assoc, he, ← mul_assoc, inv_mul_cancel, one_mul]
      have hl := hy t hmt
      have hs := cs.length_wordProd_le (b.eraseIdx (k - a.length))
      rw [List.length_eraseIdx, if_pos hkb] at hs
      rw [he', hby, hb.eq] at hl
      omega

private theorem parabolic_decompose (w : W) :
    ∃ r : parabolicSubgroup cs I, ∃ y : W,
      IsMinimalRep cs I y ∧ (r : W) * y = w ∧
      ∀ t ∈ parabolicSubgroup cs I, cs.length y ≤ cs.length (t * y) := by
  obtain ⟨a, ha⟩ := parabolic_minimum (I := I) cs w
  let y := (a : W) * w
  have hy : ∀ t ∈ parabolicSubgroup cs I, cs.length y ≤ cs.length (t * y) := by
    intro t ht
    simpa only [Subgroup.coe_mul, mul_assoc] using ha (⟨t, ht⟩ * a)
  refine ⟨a⁻¹, y, fun i hi => ?_, by simp [y], hy⟩
  exact lt_of_le_of_ne (hy _ (simple_mem_parabolic cs hi)) (cs.length_simple_mul_ne y i).symm

private theorem length_parabolic_mul {y : W} (hy : IsMinimalRep cs I y)
    {r : W} (hr : r ∈ parabolicSubgroup cs I) :
    cs.length (r * y) = cs.length r + cs.length y := by
  obtain ⟨a, z, _, haz, hz⟩ := parabolic_decompose (I := I) cs y
  suffices h : (a : W) = 1 by
    have : z = y := by simpa [h] using haz
    subst z
    exact length_parabolic_mul_of_minimum cs hz hr
  obtain ⟨l, hl, hp, hI⟩ := parabolic_reduced_word cs a.property
  cases l with
  | nil => simpa using hp.symm
  | cons i l =>
    exfalso
    have hprod : y = cs.simple i * (cs.wordProd l * z) := by
      rw [← haz, ← hp, cs.wordProd_cons, mul_assoc]
    have hs : cs.simple i * y = cs.wordProd l * z := by
      rw [hprod, cs.simple_mul_simple_cancel_left]
    have hyi := hy i (hI i (by simp))
    have hm : cs.wordProd l ∈ parabolicSubgroup cs I :=
      word_mem_parabolic cs fun j hj => hI j (by simp [hj])
    rw [hs, length_parabolic_mul_of_minimum cs hz hm, ← haz,
      length_parabolic_mul_of_minimum cs hz a.property, ← hp, hl.eq,
      ((reduced_cons_iff cs i l).mp hl).1.eq, List.length_cons] at hyi
    omega

private theorem parabolic_unique {x y : W} {r t : parabolicSubgroup cs I}
    (hx : IsMinimalRep cs I x) (hy : IsMinimalRep cs I y)
    (h : (r : W) * x = (t : W) * y) : r = t ∧ x = y := by
  have hxy : x = ((r⁻¹ * t : parabolicSubgroup cs I) : W) * y := by
    simp only [Subgroup.coe_inv, Subgroup.coe_mul, mul_assoc, ← h, inv_mul_cancel_left]
  have hyx : y = ((t⁻¹ * r : parabolicSubgroup cs I) : W) * x := by
    simp only [Subgroup.coe_inv, Subgroup.coe_mul, mul_assoc, h, inv_mul_cancel_left]
  have h₁ := length_parabolic_mul cs hy (r⁻¹ * t).property
  have h₂ := length_parabolic_mul cs hx (t⁻¹ * r).property
  rw [← hxy] at h₁
  rw [← hyx] at h₂
  have hl : cs.length ((r⁻¹ * t : parabolicSubgroup cs I) : W) = 0 := by omega
  rw [cs.length_eq_zero_iff, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_eq_one] at hl
  have hr : r = t := Subtype.ext hl
  subst t
  exact ⟨rfl, mul_left_cancel h⟩

private theorem minimal_one : IsMinimalRep cs I (1 : W) := by
  intro i _
  simp

private theorem minimal_right_step {y : W} (hy : IsMinimalRep cs I y) (i : S) :
    IsMinimalRep cs I (y * cs.simple i) ∨
      ∃ j ∈ I, y * cs.simple i = cs.simple j * y := by
  classical
  by_cases h : IsMinimalRep cs I (y * cs.simple i)
  · exact Or.inl h
  · right
    unfold IsMinimalRep at h
    push_neg at h
    obtain ⟨j, hj, hj'⟩ := h
    have hd : cs.IsLeftDescent (y * cs.simple i) j :=
      lt_of_le_of_ne hj' (cs.length_simple_mul_ne _ _)
    have hi : ¬ cs.IsRightDescent y i := by
      intro hi
      have hjy := hy j hj
      have h₁ := cs.isRightDescent_iff.mp hi
      have h₂ := cs.length_le_length_mul_add_right (cs.simple j * y) (cs.simple i)
      rw [cs.length_simple, mul_assoc] at h₂
      unfold CoxeterSystem.IsLeftDescent at hd
      omega
    have hlen := cs.not_isRightDescent_iff.mp hi
    have hh : ¬ cs.IsLeftDescent y j := not_lt.mpr (le_of_lt (hy j hj))
    have href : cs.IsReflection (y * cs.simple i * y⁻¹) := (cs.isReflection_simple i).conj y
    have hcross := cross_left cs (x := y) (y := y * cs.simple i) href
      (by rw [mul_assoc (y * cs.simple i) y⁻¹, ← mul_assoc y⁻¹ y,
        inv_mul_cancel, one_mul, cs.simple_mul_simple_cancel_right])
      hlen.symm hh hd
    exact ⟨j, hj, (congrArg (cs.simple j * ·) hcross).trans (cs.simple_mul_simple_cancel_left j) |>.symm⟩

private theorem minimal_right_descent {y : W} (hy : IsMinimalRep cs I y) {i : S}
    (hi : cs.IsRightDescent y i) : IsMinimalRep cs I (y * cs.simple i) := by
  rcases minimal_right_step cs hy i with h | ⟨j, hj, he⟩
  · exact h
  · unfold CoxeterSystem.IsRightDescent at hi
    rw [he] at hi
    exact False.elim (Nat.not_lt_of_ge (hy j hj).le hi)

private theorem parabolic_all_le {a : W} (ha : ∀ i ∈ I, cs.IsRightDescent a i)
    {r : W} (hr : r ∈ parabolicSubgroup cs I) : BruhatLE cs r a := by
  obtain ⟨l, hl, rfl, hI⟩ := parabolic_reduced_word cs hr
  clear hr
  induction l using List.reverseRecOn with
  | nil =>
    obtain ⟨b, hb, rfl⟩ := cs.exists_isReduced a
    exact ⟨[], b, by simp [CoxeterSystem.IsReduced], hb, rfl, rfl, List.nil_sublist _⟩
  | append_singleton l i ih =>
    have hd : cs.IsReduced (l.concat i) := by simpa using hl
    obtain ⟨hred, hi⟩ := (reduced_concat_iff cs l i).mp hd
    have h₁ := ih hred (fun j hj => hI j (by simp [hj]))
    have h₂ := ha i (hI i (by simp))
    have h₃ : cs.IsRightDescent (cs.wordProd l * cs.simple i) i :=
      not_not.mp (mt cs.isRightDescent_iff_not_isRightDescent_mul.mpr hi)
    have he := (bruhat_right_ascent cs h₂ hi).mp h₁
    rw [← List.concat_eq_append, cs.wordProd_concat]
    apply (bruhat_right_const cs h₂ h₃).mpr
    simpa using he

private theorem parabolic_longest_descents {a : W}
    (ha : a ∈ parabolicSubgroup cs I)
    (hmax : ∀ x ∈ parabolicSubgroup cs I, cs.length x ≤ cs.length a) :
    ∀ i ∈ I, cs.IsRightDescent a i := by
  intro i hi
  have h := hmax _ ((parabolicSubgroup cs I).mul_mem ha (simple_mem_parabolic cs hi))
  exact lt_of_le_of_ne h (cs.length_mul_simple_ne _ _)

private theorem parabolic_shorter {a r : W} (ha : a ∈ parabolicSubgroup cs I)
    (hmax : ∀ x ∈ parabolicSubgroup cs I, cs.length x ≤ cs.length a)
    (hr : r ∈ parabolicSubgroup cs I) (hne : r ≠ a) : cs.length r < cs.length a := by
  have h := parabolic_all_le cs (parabolic_longest_descents cs ha hmax) hr
  exact lt_of_le_of_ne (hmax r hr) (fun he => hne (bruhat_eq_of_length cs h he))

private theorem bruhat_right_step {x : W} {i : S} (h : ¬ cs.IsRightDescent x i) :
    BruhatLE cs x (x * cs.simple i) := by
  obtain ⟨a, ha, rfl⟩ := cs.exists_isReduced x
  exact ⟨a, a.concat i, ha, (reduced_concat_iff cs a i).mpr ⟨ha, h⟩,
    rfl, cs.wordProd_concat _ _, by simpa using List.sublist_append_left a [i]⟩

private theorem minimal_empty (x : W) : IsMinimalRep cs ∅ x := by
  intro i hi
  exact False.elim hi

variable [Fintype W]

private theorem R_both_descents (K : KLFamily cs I) {u v : W} {i : S}
    (hu : IsMinimalRep cs I u) (hv : IsMinimalRep cs I v)
    (hd : cs.IsRightDescent v i) (hc : cs.IsRightDescent u i) :
    K.R u v = K.R (u * cs.simple i) (v * cs.simple i) := by
  classical
  by_cases h : BruhatLE cs u v
  · by_cases he : u = v
    · subst u
      rw [K.R_diag _ hv, K.R_diag _ (minimal_right_descent cs hv hd)]
    · exact K.R_descent u v i ⟨hu, hv, h⟩ he hd hc
  · rw [K.R_zero _ _ (fun hh => h hh.2.2),
      K.R_zero _ _ (fun hh => h ((bruhat_right_const cs hd hc).mpr hh.2.2))]

private theorem R_left_ascent (K : KLFamily cs I) {u v : W} {i : S}
    (hu : IsMinimalRep cs I u) (hv : IsMinimalRep cs I v)
    (hd : cs.IsRightDescent v i) (hc : ¬ cs.IsRightDescent u i)
    (hm : IsMinimalRep cs I (u * cs.simple i)) :
    K.R u v = (Polynomial.X - 1) * K.R u (v * cs.simple i) +
      Polynomial.X * K.R (u * cs.simple i) (v * cs.simple i) := by
  classical
  by_cases h : BruhatLE cs u v
  · exact K.R_ascent u v i ⟨hu, hv, h⟩ (fun he => hc (he ▸ hd)) hd hc hm
  · have hvs := bruhat_right_step cs (cs.isRightDescent_iff_not_isRightDescent_mul.mp hd)
    rw [cs.simple_mul_simple_cancel_right] at hvs
    rw [K.R_zero _ _ (fun hh => h hh.2.2),
      K.R_zero u _ (fun hh => h (bruhat_trans cs hh.2.2 hvs)),
      K.R_zero (u * cs.simple i) _ (fun hh =>
        h (bruhat_trans cs (bruhat_right_step cs hc) (bruhat_trans cs hh.2.2 hvs)))]
    simp

private theorem R_leaves_quotient (K : KLFamily cs I) {u v : W} {i : S}
    (hu : IsMinimalRep cs I u) (hv : IsMinimalRep cs I v)
    (hd : cs.IsRightDescent v i) (hc : ¬ cs.IsRightDescent u i)
    (hm : ¬ IsMinimalRep cs I (u * cs.simple i)) :
    K.R u v = Polynomial.X * K.R u (v * cs.simple i) := by
  classical
  by_cases h : BruhatLE cs u v
  · exact K.R_outside u v i ⟨hu, hv, h⟩ (fun he => hc (he ▸ hd)) hd hc hm
  · rw [K.R_zero _ _ (fun hh => h hh.2.2),
      K.R_zero u _ (fun hh => h ((bruhat_right_ascent cs hd hc).mpr hh.2.2)), mul_zero]

private theorem rep_mul_descent {y : W} (hy : IsMinimalRep cs I y)
    {i : S} (hyi : IsMinimalRep cs I (y * cs.simple i)) (r : parabolicSubgroup cs I) :
    cs.IsRightDescent ((r : W) * y) i ↔ cs.IsRightDescent y i := by
  unfold CoxeterSystem.IsRightDescent
  rw [mul_assoc, length_parabolic_mul cs hyi r.property, length_parabolic_mul cs hy r.property]
  omega

open scoped Classical in
private theorem sum_pairs {A : Type*} [Fintype A] {B : Type*} [AddCommMonoid B]
    (e : A ≃ A) (p : A → Prop) (hp : ∀ a, p (e a) ↔ ¬ p a)
    (f : A → B) :
    (∑ a, f a) = ∑ a, if p a then f a + f (e a) else 0 := by
  classical
  have hr : (∑ a, if p a then f (e a) else 0) = ∑ a, if p a then 0 else f a := by
    apply Fintype.sum_equiv e
    intro a
    by_cases h : p a <;> simp [h, hp]
  calc
    (∑ a, f a) = (∑ a, if p a then f a else 0) + ∑ a, if p a then 0 else f a := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : p a <;> simp [h]
    _ = _ := by
      rw [← hr, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : p a <;> simp [h]

open scoped Classical in
private theorem ordinary_sum_step (K : KLFamily cs ∅) (r : parabolicSubgroup cs I)
    {i : S} (hi : i ∈ I) (hr : ¬ cs.IsRightDescent (r : W) i) :
    (∑ t : parabolicSubgroup cs I, K.R (r : W) (t : W)) =
      Polynomial.X * ∑ t : parabolicSubgroup cs I, K.R ((r : W) * cs.simple i) (t : W) := by
  classical
  let s : parabolicSubgroup cs I := ⟨cs.simple i, simple_mem_parabolic cs hi⟩
  let e := Equiv.mulRight s
  have hp (t : parabolicSubgroup cs I) :
      (¬ cs.IsRightDescent ((e t : parabolicSubgroup cs I) : W) i) ↔
        ¬ (¬ cs.IsRightDescent (t : W) i) := by
    change (¬ cs.IsRightDescent ((t : W) * cs.simple i) i) ↔ _
    exact cs.isRightDescent_iff_not_isRightDescent_mul.symm.trans not_not.symm
  rw [sum_pairs e (fun t => ¬ cs.IsRightDescent (t : W) i) hp (fun t => K.R (r : W) (t : W)),
    sum_pairs e (fun t => ¬ cs.IsRightDescent (t : W) i) hp (fun t => K.R ((r : W) * cs.simple i) (t : W)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : cs.IsRightDescent (t : W) i
  · simp [ht]
  · simp only [ht, not_false_eq_true, if_true]
    change K.R (r : W) (t : W) + K.R (r : W) ((t : W) * cs.simple i) =
      Polynomial.X * (K.R ((r : W) * cs.simple i) (t : W) +
        K.R ((r : W) * cs.simple i) ((t : W) * cs.simple i))
    have htd : cs.IsRightDescent ((t : W) * cs.simple i) i :=
      not_not.mp (mt cs.isRightDescent_iff_not_isRightDescent_mul.mpr ht)
    have hrd : cs.IsRightDescent ((r : W) * cs.simple i) i :=
      not_not.mp (mt cs.isRightDescent_iff_not_isRightDescent_mul.mpr hr)
    rw [R_left_ascent cs K (minimal_empty cs _) (minimal_empty cs _) htd hr (minimal_empty cs _),
      R_both_descents cs K (minimal_empty cs _) (minimal_empty cs _) htd hrd]
    simp only [cs.simple_mul_simple_cancel_right]
    ring

open scoped Classical in
private theorem ordinary_sum_parabolic (K : KLFamily cs ∅) {wI : W}
    (hwI : wI ∈ parabolicSubgroup cs I)
    (hmax : ∀ x ∈ parabolicSubgroup cs I, cs.length x ≤ cs.length wI)
    (r : parabolicSubgroup cs I) :
    (∑ t : parabolicSubgroup cs I, K.R (r : W) (t : W)) =
      Polynomial.X ^ (cs.length wI - cs.length (r : W)) := by
  classical
  generalize hn : cs.length wI - cs.length (r : W) = n
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    by_cases he : (r : W) = wI
    · simp only [he, Nat.sub_self] at hn
      subst n
      rw [Finset.sum_eq_single r]
      · rw [K.R_diag _ (minimal_empty cs _), pow_zero]
      · intro t _ ht
        apply K.R_zero
        intro hc
        have hl := bruhat_length cs hc.2.2
        have hz := hmax t t.property
        rw [← he] at hz
        exact ht (Subtype.ext (bruhat_eq_of_length cs hc.2.2 (by omega)).symm)
      · simp
    · have hshort := parabolic_shorter cs hwI hmax r.property he
      have hex : ∃ i ∈ I, ¬ cs.IsRightDescent (r : W) i := by
        by_contra hh
        push_neg at hh
        have := bruhat_length cs (parabolic_all_le cs hh hwI)
        omega
      obtain ⟨i, hi, hri⟩ := hex
      let r' : parabolicSubgroup cs I := r * ⟨cs.simple i, simple_mem_parabolic cs hi⟩
      have hl : cs.length (r' : W) = cs.length (r : W) + 1 := cs.not_isRightDescent_iff.mp hri
      rw [ordinary_sum_step cs K r hi hri]
      change Polynomial.X * (∑ t : parabolicSubgroup cs I, K.R (r' : W) (t : W)) = _
      rw [ih _ (by omega) r' rfl, ← pow_succ']
      congr 1
      omega

private theorem minimal_mem_parabolic {y : W} (hy : IsMinimalRep cs I y)
    (hm : y ∈ parabolicSubgroup cs I) : y = 1 := by
  have hl := length_parabolic_mul cs hy ((parabolicSubgroup cs I).inv_mem hm)
  rw [inv_mul_cancel, cs.length_inv, cs.length_one] at hl
  exact cs.length_eq_zero_iff.mp (by omega)

open scoped Classical in
private theorem aggregate_R (ordinary : KLFamily cs ∅) (parabolic : KLFamily cs I)
    {wI : W} (hwI : wI ∈ parabolicSubgroup cs I)
    (hmax : ∀ x ∈ parabolicSubgroup cs I, cs.length x ≤ cs.length wI)
    {y z : W} (hy : IsMinimalRep cs I y) (hz : IsMinimalRep cs I z)
    (r : parabolicSubgroup cs I) :
    (∑ t : parabolicSubgroup cs I, ordinary.R ((r : W) * y) ((t : W) * z)) =
      Polynomial.X ^ (cs.length wI - cs.length (r : W)) * parabolic.R y z := by
  classical
  generalize hn : cs.length z = n
  induction n using Nat.strong_induction_on generalizing z y r with
  | h n ih =>
    by_cases he : z = 1
    · subst z
      by_cases hey : y = 1
      · subst y
        simpa [parabolic.R_diag 1 hy] using ordinary_sum_parabolic cs ordinary hwI hmax r
      · rw [parabolic.R_zero _ _ (fun h =>
          hey (minimal_mem_parabolic cs hy (parabolic_lower cs h.2.2 (one_mem _)))), mul_zero]
        apply Finset.sum_eq_zero
        intro t _
        simp only [mul_one]
        apply ordinary.R_zero
        intro h
        have hm := parabolic_lower cs h.2.2 t.property
        have hh := (parabolicSubgroup cs I).mul_mem ((parabolicSubgroup cs I).inv_mem r.property) hm
        rw [inv_mul_cancel_left] at hh
        exact hey (minimal_mem_parabolic cs hy hh)
    · obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one he
      have hn' : cs.length (z * cs.simple i) < n := hn ▸ hi
      have hzi := minimal_right_descent cs hz hi
      have htd (t : parabolicSubgroup cs I) : cs.IsRightDescent ((t : W) * z) i :=
        (rep_mul_descent cs hz hzi t).mpr hi
      have ih' {y' : W} (hy' : IsMinimalRep cs I y') (r' : parabolicSubgroup cs I) :=
        ih _ hn' hy' hzi r' rfl
      rcases minimal_right_step cs hy i with hyi | ⟨j, hj, hji⟩
      · by_cases h : cs.IsRightDescent y i
        · rw [R_both_descents cs parabolic hy hz hi h]
          conv_lhs =>
            enter [2, t]
            rw [R_both_descents cs ordinary (minimal_empty cs _) (minimal_empty cs _) (htd t)
              ((rep_mul_descent cs hy hyi r).mpr h), mul_assoc, mul_assoc]
          exact ih' hyi r
        · rw [R_left_ascent cs parabolic hy hz hi h hyi]
          conv_lhs =>
            enter [2, t]
            rw [R_left_ascent cs ordinary (minimal_empty cs _) (minimal_empty cs _) (htd t)
              (mt (rep_mul_descent cs hy hyi r).mp h) (minimal_empty cs _), mul_assoc, mul_assoc]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih' hy r, ih' hyi r]
          ring
      · have hi' : ¬ cs.IsRightDescent y i := by
          unfold CoxeterSystem.IsRightDescent
          rw [hji]
          exact not_lt.mpr (le_of_lt (hy j hj))
        have hnmin : ¬ IsMinimalRep cs I (y * cs.simple i) := by
          rw [hji]
          intro h
          have ht := h j hj
          rw [cs.simple_mul_simple_cancel_left] at ht
          exact Nat.not_lt_of_ge (hy j hj).le ht
        rw [R_leaves_quotient cs parabolic hy hz hi hi' hnmin]
        let r' : parabolicSubgroup cs I := r * ⟨cs.simple j, simple_mem_parabolic cs hj⟩
        have hrr : (r : W) * y * cs.simple i = (r' : W) * y := by
          rw [mul_assoc, hji]
          exact (mul_assoc _ _ _).symm
        have hlr := length_parabolic_mul cs hy r.property
        have hlr' := length_parabolic_mul cs hy r'.property
        have hm := hmax r r.property
        have hm' := hmax r' r'.property
        by_cases hd : cs.IsRightDescent ((r : W) * y) i
        · have hlen := cs.isRightDescent_iff.mp hd
          rw [hrr, hlr, hlr'] at hlen
          conv_lhs =>
            enter [2, t]
            rw [R_both_descents cs ordinary (minimal_empty cs _) (minimal_empty cs _) (htd t) hd,
              hrr, mul_assoc]
          rw [ih' hy r', show cs.length wI - cs.length (r' : W) =
            cs.length wI - cs.length (r : W) + 1 by omega, pow_succ']
          ring
        · have hlen := cs.not_isRightDescent_iff.mp hd
          rw [hrr, hlr, hlr'] at hlen
          conv_lhs =>
            enter [2, t]
            rw [R_left_ascent cs ordinary (minimal_empty cs _) (minimal_empty cs _) (htd t) hd
              (minimal_empty cs _), hrr, mul_assoc]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih' hy r, ih' hy r']
          rw [show cs.length wI - cs.length (r : W) =
            cs.length wI - cs.length (r' : W) + 1 by omega, pow_succ']
          ring

private noncomputable def parabolic_equiv :
    {y : W // IsMinimalRep cs I y} × parabolicSubgroup cs I ≃ W := by
  classical
  apply Equiv.ofBijective (fun p => (p.2 : W) * (p.1 : W))
  constructor
  · intro p q h
    obtain ⟨h₂, h₁⟩ := parabolic_unique cs p.1.property q.1.property h
    exact Prod.ext (Subtype.ext h₁) h₂
  · intro x
    obtain ⟨r, y, hy, hp, _⟩ := parabolic_decompose (I := I) cs x
    exact ⟨(⟨y, hy⟩, r), hp⟩

private theorem global_reflect (K : KLFamily cs I) (u v : W) :
    Polynomial.reflect (cs.length v - cs.length u) (K.P u v) =
      ∑ t : W, K.R u t * K.P t v := by
  classical
  by_cases h : QuotientBruhatLE cs I u v
  · rw [K.P_reflect u v h, intervalSum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : QuotientBruhatLE cs I u t ∧ QuotientBruhatLE cs I t v
    · simp [ht]
    · rw [if_neg ht]
      by_cases hu : QuotientBruhatLE cs I u t
      · rw [K.P_zero _ _ (fun hh => ht ⟨hu, hh⟩), mul_zero]
      · rw [K.R_zero _ _ hu, zero_mul]
  · rw [K.P_zero _ _ h, Polynomial.reflect_zero]
    symm
    apply Finset.sum_eq_zero
    intro t _
    by_cases hu : QuotientBruhatLE cs I u t
    · rw [K.P_zero _ _ (fun hv => h ⟨hu.1, hv.2.1, bruhat_trans cs hu.2.2 hv.2.2⟩), mul_zero]
    · rw [K.R_zero _ _ hu, zero_mul]

open scoped Classical in
private theorem sum_minimal (K : KLFamily cs I) (u v : W) :
    (∑ t : {y : W // IsMinimalRep cs I y}, K.R u t * K.P t v) =
      ∑ t : W, K.R u t * K.P t v := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (IsMinimalRep cs I)) (fun x => by simp)
    (fun x => K.R u x * K.P x v)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : IsMinimalRep cs I t
  · rw [if_pos ht]
  · rw [if_neg ht, K.R_zero _ _ (fun h => ht h.2.1), zero_mul]

private theorem reflect_shift (f : Polynomial ℤ) {d : ℕ} (hf : f.natDegree ≤ d) (a : ℕ) :
    Polynomial.reflect (d + a) f = Polynomial.X ^ a * Polynomial.reflect d f := by
  have h := Polynomial.reflect_mul (F := d) (G := a) f (1 : Polynomial ℤ) hf (by simp)
  simpa [mul_comm] using h

private theorem reflect_low_unique {d : ℕ} {f g : Polynomial ℤ}
    (hf : 2 * f.natDegree < d) (hg : 2 * g.natDegree < d)
    (h : Polynomial.reflect d f - Polynomial.reflect d g = f - g) : f = g := by
  ext k
  by_cases hk : 2 * k < d
  · have hh := congrArg (fun p : Polynomial ℤ => p.coeff k) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_reflect,
      Polynomial.revAt_le (show k ≤ d by omega)] at hh
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (show f.natDegree < d - k by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (show g.natDegree < d - k by omega),
      sub_self] at hh
    exact sub_eq_zero.mp hh.symm
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (show f.natDegree < k by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (show g.natDegree < k by omega)]

private theorem ordinary_column_unique (K : KLFamily cs ∅) (v : W)
    (F : W → Polynomial ℤ)
    (he : ∀ u, cs.length v ≤ cs.length u → F u = K.P u v)
    (hdeg : ∀ u, cs.length u < cs.length v →
      2 * (F u).natDegree < cs.length v - cs.length u)
    (href : ∀ u, Polynomial.reflect (cs.length v - cs.length u) (F u) =
      ∑ t : W, K.R u t * F t) : ∀ u, F u = K.P u v := by
  classical
  intro u
  generalize hn : cs.length v - cs.length u = n
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    by_cases h : cs.length v ≤ cs.length u
    · exact he u h
    have hlt : cs.length u < cs.length v := Nat.lt_of_not_ge h
    have hf := hdeg u hlt
    have hg : 2 * (K.P u v).natDegree < cs.length v - cs.length u := by
      by_cases hb : QuotientBruhatLE cs ∅ u v
      · exact K.P_degree _ _ hb (fun hp => by rw [hp] at hlt; omega)
      · rw [K.P_zero _ _ hb, Polynomial.natDegree_zero]
        omega
    apply reflect_low_unique hf hg
    rw [href u, global_reflect cs K u v, ← Finset.sum_sub_distrib, Finset.sum_eq_single u]
    · rw [K.R_diag u (minimal_empty cs u), one_mul, one_mul]
    · intro t _ ht
      by_cases hb : BruhatLE cs u t
      · have hl := bruhat_length cs hb
        have hne : cs.length u ≠ cs.length t := fun h' => ht (bruhat_eq_of_length cs hb h').symm
        rw [ih _ (by omega) t rfl, sub_self]
      · rw [K.R_zero _ _ (fun h' => hb h'.2.2), zero_mul, zero_mul, sub_self]
    · simp

private theorem compare_columns (ordinary : KLFamily cs ∅) (parabolic : KLFamily cs I)
    {wI : W} (hwI : wI ∈ parabolicSubgroup cs I)
    (hmax : ∀ t ∈ parabolicSubgroup cs I, cs.length t ≤ cs.length wI)
    {y w : W} (hy : IsMinimalRep cs I y) (hw : IsMinimalRep cs I w)
    (r : parabolicSubgroup cs I) :
    parabolic.P y w = ordinary.P ((r : W) * y) (wI * w) := by
  classical
  let Q := {z : W // IsMinimalRep cs I z}
  let H := parabolicSubgroup cs I
  let e : Q × H ≃ W := parabolic_equiv cs
  let v := wI * w
  let F : W → Polynomial ℤ := fun u => parabolic.P ((e.symm u).1 : W) w
  have he (z : Q) (t : H) : e (z, t) = (t : W) * (z : W) := rfl
  have hF (z : Q) (t : H) : F ((t : W) * (z : W)) = parabolic.P z w := by
    change parabolic.P ((e.symm (e (z, t))).1 : W) w = _
    rw [e.symm_apply_apply]
  have hv : cs.length v = cs.length wI + cs.length w := length_parabolic_mul cs hw hwI
  have hlen (z : Q) (t : H) :
      cs.length ((t : W) * (z : W)) = cs.length (t : W) + cs.length (z : W) :=
    length_parabolic_mul cs z.property t.property
  have hFreflect : ∀ u, Polynomial.reflect (cs.length v - cs.length u) (F u) =
      ∑ b : W, ordinary.R u b * F b := by
    intro u
    obtain ⟨⟨z, t⟩, rfl⟩ := e.surjective u
    rw [he, hF]
    have hsum : (∑ b : W, ordinary.R ((t : W) * (z : W)) b * F b) =
        Polynomial.X ^ (cs.length wI - cs.length (t : W)) *
          (∑ b : W, parabolic.R z b * parabolic.P b w) := by
      calc
        _ = ∑ p : Q × H, ordinary.R ((t : W) * (z : W)) (e p) * F (e p) :=
          (Fintype.sum_equiv e (fun p => ordinary.R _ (e p) * F (e p))
            (fun b => ordinary.R _ b * F b) (fun _ => rfl)).symm
        _ = ∑ a : Q, (∑ b : H, ordinary.R ((t : W) * (z : W)) ((b : W) * (a : W))) *
            parabolic.P a w := by
          rw [Fintype.sum_prod_type]
          simp only [he, hF, Finset.sum_mul]
        _ = Polynomial.X ^ (cs.length wI - cs.length (t : W)) *
            ∑ a : Q, parabolic.R z a * parabolic.P a w := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [aggregate_R cs ordinary parabolic hwI hmax z.property a.property, mul_assoc]
        _ = _ := by rw [sum_minimal]
    rw [hsum, ← global_reflect cs parabolic]
    by_cases hb : QuotientBruhatLE cs I (z : W) w
    · have hz := bruhat_length cs hb.2.2
      have ht := hmax t t.property
      have hd : (parabolic.P z w).natDegree ≤ cs.length w - cs.length (z : W) := by
        by_cases hzw : (z : W) = w
        · rw [hzw, parabolic.P_diag _ hw, Polynomial.natDegree_one]
          omega
        · have hp := parabolic.P_degree _ _ hb hzw
          omega
      rw [hv, hlen, show cs.length wI + cs.length w - (cs.length (t : W) + cs.length (z : W)) =
        (cs.length w - cs.length (z : W)) + (cs.length wI - cs.length (t : W)) by omega]
      exact reflect_shift _ hd _
    · rw [parabolic.P_zero _ _ hb, Polynomial.reflect_zero, Polynomial.reflect_zero, mul_zero]
  have hFdeg : ∀ u, cs.length u < cs.length v →
      2 * (F u).natDegree < cs.length v - cs.length u := by
    intro u
    obtain ⟨⟨z, t⟩, rfl⟩ := e.surjective u
    rw [he, hF, hlen, hv]
    intro hlt
    by_cases hb : QuotientBruhatLE cs I (z : W) w
    · have ht := hmax t t.property
      by_cases hzw : (z : W) = w
      · rw [show parabolic.P z w = 1 by rw [hzw, parabolic.P_diag _ hw],
          Polynomial.natDegree_one]
        omega
      · have hp := parabolic.P_degree _ _ hb hzw
        omega
    · rw [parabolic.P_zero _ _ hb, Polynomial.natDegree_zero]
      omega
  have hFtop : ∀ u, cs.length v ≤ cs.length u → F u = ordinary.P u v := by
    intro u
    obtain ⟨⟨z, t⟩, rfl⟩ := e.surjective u
    rw [he, hF]
    intro hge
    have ht := hmax t t.property
    rw [hv, hlen] at hge
    by_cases hb : QuotientBruhatLE cs I (z : W) w
    · have hl := bruhat_length cs hb.2.2
      have hzw := bruhat_eq_of_length cs hb.2.2 (by omega)
      have htw : (t : W) = wI := by
        by_contra hh
        have hs := parabolic_shorter cs hwI hmax t.property hh
        omega
      rw [hzw, htw, parabolic.P_diag _ hw]
      exact (ordinary.P_diag v (minimal_empty cs _)).symm
    · rw [parabolic.P_zero _ _ hb]
      symm
      apply ordinary.P_zero
      intro hc
      have hl := bruhat_length cs hc.2.2
      rw [hv, hlen] at hl
      have htw := bruhat_eq_of_length cs hc.2.2 (by rw [hv, hlen]; omega)
      obtain ⟨_, hzw⟩ := parabolic_unique cs z.property hw
        (r := t) (t := ⟨wI, hwI⟩) htw
      apply hb
      refine ⟨z.property, hw, ?_⟩
      rw [← hzw]
      exact bruhat_refl cs _
  simpa only [hF (⟨y, hy⟩ : Q) r] using
    ordinary_column_unique cs ordinary v F hFtop hFdeg hFreflect ((r : W) * y)

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_310619.main := by
  intro S W _ M _ cs _ I ordinary parabolic wI hwI hmax y w hy hw r hr
  exact OMA.compare_columns cs ordinary parabolic hwI hmax hy hw ⟨r, hr⟩
