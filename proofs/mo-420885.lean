import OMAStatements.S_mo_420885

open Finset OMA.S_mo_420885 OMA.S_mo_420885.SubsetProductTransfer OMA.S_mo_420885.MatrixCollisionCounts

namespace OMA.CollisionProof

lemma sumSnoc {A V : Type*} [Fintype A] [AddCommMonoid V] {k : ℕ} (f : (Fin (k+1) → A) → V) :
    ∑ a, f a = ∑ a : Fin k → A, ∑ s : A, f (Fin.snoc a s) := by
  let e := Fin.snocEquiv (fun _ : Fin (k+1) => A)
  calc
    _ = ∑ p : A × (Fin k → A), f (Fin.snoc p.2 p.1) := Fintype.sum_equiv e.symm _ _ (by simp [e])
    _ = _ := by rw [← univ_product_univ, sum_product, sum_comm]

@[simp] lemma wordSnoc {A : Type*} [Monoid A] {k : ℕ} (a : Fin k → A) (w : Fin k → Bool) (s : A) (b : Bool) :
    wordProduct (Fin.snoc a s) (Fin.snoc w b) = if b then wordProduct a w * s else wordProduct a w := by simp [wordProduct]

@[simp] lemma wordByLast {A : Type*} [Monoid A] {k : ℕ} (a : Fin (k+1) → A) (w : Fin k → Bool) (b : Bool) :
    wordProduct a (Fin.snoc w b) = if b then wordProduct (Fin.init a) w * a (Fin.last k) else wordProduct (Fin.init a) w := by simp [wordProduct]

def bump (P : Prop) [Decidable P] : ℚ := if P then 1 else 0

lemma sumBumpFilter {V : Type*} [Fintype V] (p : V → Prop) [DecidablePred p] :
    (∑ v, bump (p v)) = ((univ.filter p).card : ℚ) := by
  unfold bump
  rw [← sum_filter, sum_const, nsmul_one]

lemma sumBump {V : Type*} [Fintype V] (p : V → Prop) [DecidablePred p] :
    (∑ v, bump (p v)) = (Nat.card {v // p v} : ℚ) := by
  rw [sumBumpFilter, Nat.card_eq_fintype_card, Fintype.card_subtype]

section Transfer
variable {A : Type*} [Monoid A] [DecidableEq A]

lemma profZero (a : Fin 0 → A) :
    (fun z => cap (SubsetProductTransfer.multiplicity a z)) = empty A := by
  funext z
  by_cases h : z = 1 <;> simp [SubsetProductTransfer.multiplicity, wordProduct, empty, cap, h, eq_comm]

variable [Fintype A] {k : ℕ}

lemma multSnoc (a : Fin k → A) (s z : A) :
    SubsetProductTransfer.multiplicity (Fin.snoc a s) z = SubsetProductTransfer.multiplicity a z +
      ∑ b ∈ univ.filter (fun b : A => b*s=z), SubsetProductTransfer.multiplicity a b := by
  unfold SubsetProductTransfer.multiplicity
  rw [sumSnoc]
  simp only [Fintype.sum_bool, wordSnoc, Bool.false_eq_true, if_false, if_true]
  rw [sum_add_distrib, add_comm (∑ w : Fin k → Bool, if wordProduct a w * s = z then 1 else 0),
    sum_comm (s := univ.filter _)]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [sum_ite_eq]
  simp

lemma minCaps (a b : ℕ) : min 2 (min 2 a + min 2 b) = min 2 (a+b) := by omega

lemma sumCaps {V : Type*} (s : Finset V) (f : V → ℕ) :
    min 2 (∑ b ∈ s, min 2 (f b)) = min 2 (∑ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s h ih =>
    simp only [sum_insert h]
    calc
      _ = min 2 (min 2 (f b) + min 2 (∑ j ∈ s, min 2 (f j))) := by omega
      _ = _ := by rw [ih, minCaps]

def prof (a : Fin k → A) : Profile A := fun z => cap (SubsetProductTransfer.multiplicity a z)

lemma profSnoc (a : Fin k → A) (s : A) : prof (Fin.snoc a s) = advance (prof a) s := by
  funext z
  apply Fin.ext
  simp only [prof, advance, cap, multSnoc]
  rw [← minCaps (SubsetProductTransfer.multiplicity a z), ← sumCaps]
  omega

lemma profHits (a : Fin k → A) : stateHits (prof a) = hits a := by
  unfold stateHits hits
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  change cap (SubsetProductTransfer.multiplicity a z) = 2 ↔ 2 ≤ SubsetProductTransfer.multiplicity a z
  rw [Fin.ext_iff]
  change min 2 (SubsetProductTransfer.multiplicity a z) = 2 ↔ 2 ≤ SubsetProductTransfer.multiplicity a z
  omega

lemma transferSum (k : ℕ) (g : Profile A → ℚ) :
    ∑ a : Fin k → A, g (prof a) = ∑ c : Profile A, (weight k c : ℚ) * g c := by
  classical
  induction k generalizing g with
  | zero =>
    simp [weight, Nat.cast_ite, ite_mul, sum_ite_eq]
    exact congrArg g (profZero _)
  | succ k ih =>
    rw [sumSnoc]
    simp_rw [profSnoc]
    rw [ih (fun c => ∑ s : A, g (advance c s))]
    simp only [weight, Nat.cast_sum, Nat.cast_mul, transition, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, sum_mul, mul_sum]
    rw [sum_comm (s := (univ : Finset (Profile A))) (t := (univ : Finset (Profile A)))]
    apply sum_congr rfl
    intro c _
    rw [sum_comm (s := (univ : Finset (Profile A)))]
    apply sum_congr rfl
    intro s _
    simp [ite_mul, mul_ite, sum_ite_eq]

lemma transferHits (k : ℕ) (g : ℕ → ℚ) :
    ∑ a : Fin k → A, g (hits a) = ∑ c : Profile A, (weight k c : ℚ) * g (stateHits c) := by
  simpa only [profHits] using (transferSum k (fun c : Profile A => g (stateHits c)))
end Transfer

section Saturation
variable {A : Type*} [Monoid A]

lemma wordFalse {k : ℕ} (a : Fin k → A) : wordProduct a (fun _ => false) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change wordProduct (Fin.init a) (fun _ => false) = 1
    exact ih (Fin.init a)

lemma wordExists {k : ℕ} (a : Fin k → A) (z : A) (hz : z ∈ Set.range a) : ∃ w, wordProduct a w = z := by
  induction k with
  | zero => obtain ⟨i, _⟩ := hz; exact i.elim0
  | succ k ih =>
    rw [← Fin.snoc_init_self a, Fin.range_snoc, Set.mem_insert_iff] at hz
    rcases hz with hz | hz
    · exact ⟨Fin.snoc (fun _ => false) true, by simp [wordFalse, hz]⟩
    · obtain ⟨w, hw⟩ := ih _ hz
      exact ⟨Fin.snoc w false, by simp [hw]⟩

lemma wordTwice {k : ℕ} (a : Fin k → A) (z : A) (hz : z ∈ Set.range a) (ho : 1 ∈ Set.range a) :
    ∃ u v, wordProduct a u = z ∧ wordProduct a v = z ∧ u ≠ v := by
  induction k generalizing z with
  | zero => obtain ⟨i, _⟩ := hz; exact i.elim0
  | succ k ih =>
    rw [← Fin.snoc_init_self a, Fin.range_snoc, Set.mem_insert_iff] at hz ho
    rcases hz with hz | hz <;> rcases ho with ho | ho
    · exact ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true,
        by simp [wordFalse, hz, ← ho], by simp [wordFalse, hz], by simp⟩
    · obtain ⟨u, v, hu, hv, huv⟩ := ih _ 1 ho ho
      exact ⟨Fin.snoc u true, Fin.snoc v true, by simp [hu, hz], by simp [hv, hz], by simp [huv]⟩
    · obtain ⟨w, hw⟩ := wordExists _ _ hz
      exact ⟨Fin.snoc w false, Fin.snoc w true, by simp [hw], by simp [hw, ← ho], by simp⟩
    · obtain ⟨u, v, hu, hv, huv⟩ := ih _ _ hz ho
      exact ⟨Fin.snoc u false, Fin.snoc v false, by simp [hu], by simp [hv], by simp [huv]⟩

lemma hitsFull [Fintype A] [DecidableEq A] {k : ℕ} (a : Fin k → A) (h : ∀ z, z ∈ Set.range a) : hits a = Fintype.card A := by
  unfold hits
  have he (z : A) : 2 ≤ SubsetProductTransfer.multiplicity a z := by
    obtain ⟨u, v, hu, hv, huv⟩ := wordTwice a z (h z) (h 1)
    unfold SubsetProductTransfer.multiplicity
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact one_lt_card_iff.mpr ⟨u, v, by simp [hu], by simp [hv], huv⟩
  rw [filter_true_of_mem (fun z _ => he z), card_univ]
end Saturation

lemma missingCard {A : Type*} [Fintype A] [DecidableEq A] (k : ℕ) (z : A) :
    (univ.filter (fun a : Fin k → A => z ∉ Set.range a)).card = (Fintype.card A - 1)^k := by
  classical
  have e : {a : Fin k → A // z ∉ Set.range a} ≃ (Fin k → {s : A // s ≠ z}) :=
    { toFun := fun a i => ⟨a.val i, fun h => a.property ⟨i,h⟩⟩
      invFun := fun a => ⟨fun i => a i, fun ⟨i,h⟩ => (a i).property h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

lemma saturationBound (A : Type*) [Monoid A] [Fintype A] [DecidableEq A] (k : ℕ) :
    ((univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card : ℚ) /
      (Fintype.card A)^k ≤ (Fintype.card A : ℚ)*(1-1/(Fintype.card A : ℚ))^k := by
  classical
  have hc : (univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card ≤ Fintype.card A * (Fintype.card A - 1)^k := by
    calc
      _ ≤ (univ.biUnion (fun z : A => univ.filter (fun a : Fin k → A => z ∉ Set.range a))).card := by
        apply card_le_card
        intro a ha
        simp only [mem_filter, mem_univ, true_and, mem_biUnion] at ha ⊢
        by_contra! h
        exact (Nat.ne_of_lt ha) (hitsFull a h)
      _ ≤ ∑ z : A, (univ.filter (fun a : Fin k → A => z ∉ Set.range a)).card := card_biUnion_le
      _ = _ := by simp_rw [missingCard]; simp
  have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨1⟩
  have hq : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  have he : 1 - 1 / (Fintype.card A : ℚ) = ((Fintype.card A : ℚ) - 1) / Fintype.card A := by field_simp
  rw [he, div_pow, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub hpos, ← Nat.cast_pow, ← Nat.cast_mul]
  exact_mod_cast hc

section Group
variable {H : Type*} [Group H] [Fintype H] [DecidableEq H]

lemma groupOne (x y : H) : (∑ s : H, if x*s=y then (1:ℕ) else 0) = 1 := by
  have he (s : H) : x*s=y ↔ x⁻¹*y=s := by
    rw [inv_mul_eq_iff_eq_mul]
    exact eq_comm
  calc
    _ = ∑ s : H, if x⁻¹*y=s then (1:ℕ) else 0 := sum_congr rfl (fun s _ => if_congr (he s) rfl rfl)
    _ = _ := by simp [sum_ite_eq]

lemma groupMatches {k : ℕ} (u v : Fin k → Bool) (h : u ≠ v) :
    SubsetGroup.pairMatches (G:=H) u v * Fintype.card H = (Fintype.card H)^k := by
  induction k with
  | zero => exact False.elim (h (Subsingleton.elim ..))
  | succ k ih =>
    rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v] at h ⊢
    unfold SubsetGroup.pairMatches
    rw [sumSnoc]
    simp only [wordSnoc]
    cases hu : u (Fin.last k) <;> cases hv : v (Fin.last k) <;>
      simp only [hu, hv, Bool.false_eq_true, if_false, if_true, mul_right_cancel_iff] at h ⊢
    · have hi := ih (Fin.init u) (Fin.init v) (by simpa [Fin.snoc_inj] using h)
      unfold SubsetGroup.pairMatches at hi
      simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
      rw [mul_assoc, hi, pow_succ, mul_comm]
    · have he (x y : H) (s : H) : x = y*s ↔ y⁻¹*x = s := by rw [inv_mul_eq_iff_eq_mul]
      simp only [he, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, mul_one, Fintype.card_fun, Fintype.card_fin, pow_succ]
    · simp only [groupOne, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, mul_one, Fintype.card_fun, Fintype.card_fin, pow_succ]
    · have hi := ih (Fin.init u) (Fin.init v) (by simpa [Fin.snoc_inj] using h)
      unfold SubsetGroup.pairMatches at hi
      simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
      rw [mul_assoc, hi, pow_succ, mul_comm]
end Group

section Rank
variable {F : Type*} [Field F] [Fintype F]

lemma subCard {n : ℕ} (p : Submodule F (Fin n → F)) : Nat.card p = Fintype.card F ^ Module.finrank F p := by
  simpa [Nat.card_eq_fintype_card] using (Module.natCard_eq_pow_finrank (K := F) (V := p))

lemma weightedSpan {n : ℕ} (t : ℕ) (f : ℕ → ℕ) (p : Submodule F (Fin n → F)) :
    (∑ a : Fin t → (Fin n → F), f (Module.finrank F ↥(p ⊔ Submodule.span F (Set.range a)))) =
      rankRec (Fintype.card F) n f t (Module.finrank F p) := by
  classical
  induction t generalizing p with
  | zero =>
    calc
      _ = ∑ _a : Fin 0 → (Fin n → F), f (Module.finrank F p) := by
        apply sum_congr rfl
        intro a _
        have hr : Set.range a = ∅ := by ext x; simp
        apply congrArg (fun q : Submodule F (Fin n → F) => f (Module.finrank F q))
        rw [hr, Submodule.span_empty, sup_bot_eq]
      _ = _ := by simp [rankRec]
  | succ t ih =>
    rw [sumSnoc, sum_comm, rankRec]
    let g := rankRec (Fintype.card F) n f t
    have he (s : Fin n → F) :
        (∑ a : Fin t → (Fin n → F), f (Module.finrank F ↥(p ⊔ Submodule.span F (Set.range (Fin.snoc a s))))) =
          g (Module.finrank F ↥(p ⊔ Submodule.span F {s})) := by
      dsimp only [g]
      rw [← ih (p ⊔ Submodule.span F {s})]
      apply sum_congr rfl
      intro a _
      have h : p ⊔ Submodule.span F (Set.range (Fin.snoc a s)) = (p ⊔ Submodule.span F {s}) ⊔ Submodule.span F (Set.range a) := by
        rw [Fin.range_snoc, Set.insert_eq, Submodule.span_union, sup_assoc]
      rw [h]
    simp_rw [he]
    have hc : ((univ : Finset (Fin n → F)).filter (fun s => s ∈ p)).card = Fintype.card F ^ Module.finrank F p := by
      rw [← subCard p]
      let : Fintype p := Subtype.fintype _
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc' : ((univ : Finset (Fin n → F)).filter (fun s => s ∉ p)).card = Fintype.card F ^ n - Fintype.card F ^ Module.finrank F p := by
      have hh := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin n → F))) (p := fun s => s ∈ p) (fun _ => (1:ℕ))
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_univ, Fintype.card_fun, Fintype.card_fin] at hh
      rw [hc] at hh
      omega
    rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun s : Fin n → F => s ∈ p)]
    have h (s : Fin n → F) (hs : s ∈ p) : p ⊔ Submodule.span F {s} = p := sup_eq_left.mpr (Submodule.span_le.mpr (by simpa using hs))
    rw [sum_congr rfl (fun s hs => congrArg (fun q : Submodule F (Fin n → F) => g (Module.finrank F q)) (h s (mem_filter.mp hs).2)),
      sum_congr rfl (fun s hs => congrArg g (Submodule.finrank_sup_span_singleton (mem_filter.mp hs).2))]
    simp [hc, hc', g]

lemma zeroPairRank (n : ℕ) : T F n = rankRec (Fintype.card F) n (fun r => Fintype.card F ^ (n*(n-r))) n 0 := by
  classical
  let V := Fin n → F
  have h (a : Mat F n) : Nat.card {b : Mat F n // a*b=0} = Fintype.card F ^ (n*(n-Module.finrank F (Submodule.span F (Set.range a.col)))) := by
    let p := a.mulVecLin.ker
    have hc (b : Mat F n) : a*b=0 ↔ ∀ j, b.col j ∈ p := by
      simp only [p, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]
      constructor
      · intro h j i
        simpa [Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, Matrix.col] using congrFun (congrFun h i) j
      · intro h
        ext i j
        simpa [Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, Matrix.col] using h j i
    let e : {b : Mat F n // a*b=0} ≃ (Fin n → p) :=
      { toFun := fun b j => ⟨b.val.col j, (hc _).mp b.property j⟩
        invFun := fun w => ⟨Matrix.of (fun i j => (w j).val i), (hc _).mpr (fun j => (w j).property)⟩
        left_inv := fun b => rfl
        right_inv := fun w => rfl }
    have hr := a.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.range_mulVecLin, Module.finrank_fin_fun] at hr
    have hp : Module.finrank F p = n - Module.finrank F (Submodule.span F (Set.range a.col)) := by
      dsimp only [p]
      omega
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, subCard, hp, ← pow_mul]
    congr 1
    exact Nat.mul_comm ..
  let e : ZeroPairs (Mat F n) ≃ (a : Mat F n) × {b : Mat F n // a*b=0} :=
    { toFun := fun x => ⟨x.val.1, x.val.2, x.property⟩
      invFun := fun x => ⟨(x.1, x.2.val), x.2.property⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  unfold T
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [h]
  let he : Mat F n ≃ (Fin n → V) := ⟨Matrix.col, fun a => Matrix.of fun i j => a j i, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.sum_equiv he _ (fun a => Fintype.card F ^ (n*(n-Module.finrank F (Submodule.span F (Set.range a))))) (by intro; rfl)]
  let f := fun r => Fintype.card F ^ (n*(n-r))
  calc
    _ = ∑ a : Fin n → V, f (Module.finrank F ↥((⊥ : Submodule F V) ⊔ Submodule.span F (Set.range a))) := by
      apply sum_congr rfl
      intro a _
      exact congrArg (fun p : Submodule F V => f (Module.finrank F p)) (bot_sup_eq _).symm
    _ = _ := by simpa only [finrank_bot] using (weightedSpan n f (⊥ : Submodule F V))

lemma unitsRank (n : ℕ) : G F n = ∏ j : Fin n, (Fintype.card F ^ n - Fintype.card F ^ j.val) := by
  simpa [G] using (Matrix.card_GL_field (𝔽 := F) n)
end Rank

section Factors
variable {A : Type*} [Monoid A] [DecidableEq A]

def hitVal (x y : A) : ℚ := bump (x=1 ∨ y=1 ∨ x*y=1) + bump (x≠1 ∧ (x=y ∨ x*y=x)) + bump (y≠1 ∧ x≠y ∧ x*y=y)

lemma pairHits [Fintype A] (a : Fin 0 → A) (x y : A) : (hits (Fin.snoc (Fin.snoc a x) y) : ℚ) = hitVal x y := by
  rw [hits, ← sumBumpFilter]
  unfold SubsetProductTransfer.multiplicity hitVal
  simp_rw [sumSnoc (k := 1), sumSnoc (k := 0)]
  simp only [Fintype.sum_bool, Fintype.sum_unique]
  simp only [wordSnoc]
  simp only [Bool.false_eq_true, if_false, if_true, wordProduct, one_mul]
  let p := x=1 ∨ y=1 ∨ x*y=1
  let q := x≠1 ∧ (x=y ∨ x*y=x)
  let r := y≠1 ∧ x≠y ∧ x*y=y
  change _ = bump p + bump q + bump r
  have hs (o : A) (P : Prop) [Decidable P] : (∑ z : A, if o=z ∧ P then (1:ℚ) else 0) = bump P := by
    simp [bump, ite_and, sum_ite_eq]
  rw [← hs 1 p, ← hs x q, ← hs y r, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  dsimp only [p,q,r,bump]
  by_cases ho : (1:A)=z <;> by_cases hx : x=z <;> by_cases hy : y=z <;> by_cases hw : x*y=z <;>
    simp_all <;> grind

lemma hitValFirst (x y : A) : hitVal x y =
    bump (x=1) + bump (y=1) + bump (x*y=1) + bump (x=y) + bump (x*y=x) + bump (x*y=y)
      - 2*bump (x=y ∧ x*x=x) - 3*bump (x=1 ∧ y=1) := by
  by_cases hx : x=1 <;> by_cases hy : y=1
  · norm_num [hitVal, bump, hx, hy]
  · simp [hitVal, bump, hx, hy, Ne.symm hy]
  · simp [hitVal, bump, hx, hy]
  · by_cases he : x=y
    · subst y
      by_cases h : x*x=x
      · norm_num [hitVal, bump, hx, h]
      · by_cases g : x*x=1 <;> norm_num [hitVal, bump, hx, Ne.symm hx, h, g]
    · by_cases h₁ : x*y=1 <;> by_cases h₂ : x*y=x <;> by_cases h₃ : x*y=y <;> simp_all [hitVal, bump]

lemma hitValSecond (x y : A) : hitVal x y ^ 2 = hitVal x y +
    2 * (bump (x=1) + bump (y=1) + bump (x=y ∧ x*x=1) - 3*bump (x=1 ∧ y=1)) := by
  by_cases hx : x=1 <;> by_cases hy : y=1
  · norm_num [hitVal, bump, hx, hy]
  · norm_num [hitVal, bump, hx, hy, Ne.symm hy]
  · norm_num [hitVal, bump, hx, hy]
  · by_cases he : x=y
    · subst y
      by_cases g : x*x=1 <;> norm_num [hitVal, bump, hx, g]
    · by_cases h₁ : x*y=1 <;> by_cases h₂ : x*y=x <;> by_cases h₃ : x*y=y <;> simp_all [hitVal, bump]
end Factors

lemma doubleBump {R : Type*} [Fintype R] (p : R × R → Prop) [DecidablePred p] :
    (∑ x : R, ∑ y : R, bump (p (x,y))) = (Nat.card {v // p v} : ℚ) := by
  rw [← sum_product (f := fun v : R × R => bump (p v)), univ_product_univ, sumBump]

lemma diagBump {R : Type*} [Fintype R] [DecidableEq R] (p : R → Prop) [DecidablePred p] :
    (∑ x : R, ∑ y : R, bump (x=y ∧ p x)) = (Nat.card {v // p v} : ℚ) := by
  calc
    _ = ∑ x : R, bump (p x) := by
      apply sum_congr rfl
      intro x _
      by_cases h : p x <;> simp [bump, h, sum_ite_eq]
    _ = _ := sumBump p

section Counts
variable {R : Type*} [Ring R] [Fintype R] [DecidableEq R]

lemma countUnits : (∑ x : R, ∑ y : R, bump (x*y=1)) = (Nat.card Rˣ : ℚ) := by
  rw [doubleBump (fun p : R × R => p.1*p.2=1)]
  congr 1
  exact Nat.card_congr {
    toFun := fun p => ⟨p.val.1,p.val.2,p.property,mul_eq_one_comm.mp p.property⟩
    invFun := fun u => ⟨(u.val,u.inv),u.val_inv⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

lemma countAbsorbRight : (∑ x : R, ∑ y : R, bump (x*y=x)) = (Nat.card (ZeroPairs R) : ℚ) := by
  rw [doubleBump (fun p : R × R => p.1*p.2=p.1)]
  congr 1
  apply Nat.card_congr ((Equiv.prodCongr (Equiv.refl R) (Equiv.subRight (1:R))).subtypeEquiv _)
  intro p
  change p.1 * p.2 = p.1 ↔ p.1 * (p.2 - 1) = 0
  rw [mul_sub, mul_one, sub_eq_zero]

lemma countAbsorbLeft : (∑ x : R, ∑ y : R, bump (x*y=y)) = (Nat.card (ZeroPairs R) : ℚ) := by
  rw [doubleBump (fun p : R × R => p.1*p.2=p.2)]
  congr 1
  apply Nat.card_congr ((Equiv.prodCongr (Equiv.subRight (1:R)) (Equiv.refl R)).subtypeEquiv _)
  intro p
  change p.1 * p.2 = p.2 ↔ (p.1 - 1) * p.2 = 0
  rw [sub_mul, one_mul, sub_eq_zero]

lemma countFirstUnit : (∑ x : R, ∑ _y : R, bump (x=1)) = (Fintype.card R : ℚ) := by
  rw [sum_comm]
  simp [bump, sum_ite_eq']

lemma countLastUnit : (∑ _x : R, ∑ y : R, bump (y=1)) = (Fintype.card R : ℚ) := by simp [bump, sum_ite_eq']

lemma countBothUnits : (∑ x : R, ∑ y : R, bump (x=1 ∧ y=1)) = 1 := by simp [bump, ite_and, sum_ite_eq']
end Counts

lemma countEqual {R : Type*} [Fintype R] [DecidableEq R] :
    (∑ x : R, ∑ y : R, bump (x=y)) = (Fintype.card R : ℚ) := by simp [bump, sum_ite_eq]

lemma centeredSums {V : Type*} [Fintype V] (f : V → ℚ) (m s : ℚ)
    (hm : (∑ v, f v) = m*s) (hs : (Fintype.card V : ℚ) = s) (hn : s ≠ 0) :
    (∑ v, (f v - m)^2)/s = (∑ v, f v ^ 2)/s - m^2 := by
  have hp : (∑ v, (f v-m)^2) = ∑ v, ((f v)^2 - (2*m)*f v + m^2) := by
    apply sum_congr rfl
    intro v _
    ring
  rw [hp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, hm, hs]
  field_simp
  ring

lemma matrixCard {F : Type*} [Fintype F] (n : ℕ) : (Fintype.card (Mat F n) : ℚ) = (Fintype.card F)^(n*n) := by
  let e : Mat F n ≃ (Fin n → Fin n → F) := ⟨fun a i j => a i j, Matrix.of, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_mul]

lemma twoFactor {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    let M : ℚ := (Fintype.card F)^(n*n)
    let μ := (3*M+G F n+2*T F n-2*D F n-3)/M^2
    (∑ a : Fin 2 → Mat F n, (hits a : ℚ))/M^2 = μ ∧
    (∑ a : Fin 2 → Mat F n, ((hits a : ℚ)-μ)^2)/M^2 =
      (7*M+G F n+2*J F n+2*T F n-2*D F n-9)/M^2-μ^2 := by
  dsimp only
  let A := Mat F n
  let M : ℚ := (Fintype.card F)^(n*n)
  let P : ℚ := 3*M+G F n+2*T F n-2*D F n-3
  let Q : ℚ := 7*M+G F n+2*J F n+2*T F n-2*D F n-9
  have cm : (Fintype.card A : ℚ) = M := matrixCard n
  have cf (g : ℚ → ℚ) : ∑ a : Fin 2 → A, g (hits a) = ∑ x : A, ∑ y : A, g (hitVal x y) := by
    rw [sumSnoc (k:=1), sumSnoc (k:=0)]
    simp only [pairHits, Fintype.sum_unique]
  have hp : (∑ x : A, ∑ y : A, hitVal x y) = P := by
    simp only [hitValFirst, sum_add_distrib, sum_sub_distrib, ← mul_sum, countFirstUnit, countLastUnit,
      countEqual, countUnits, countAbsorbRight, countAbsorbLeft, countBothUnits, diagBump (fun x : A => x*x=x), cm]
    unfold P T D G
    ring
  have hq : (∑ x : A, ∑ y : A, hitVal x y ^ 2) = Q := by
    simp only [hitValSecond, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp, countFirstUnit, countLastUnit,
      countBothUnits, diagBump (fun x : A => x*x=1), cm]
    unfold Q P J
    ring
  have hs : (Fintype.card (Fin 2 → A) : ℚ) = M^2 := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, cm]
  have hM : M ^ 2 ≠ 0 := by
    have : Nonempty A := ⟨1⟩
    rw [← hs]
    positivity
  change (∑ a : Fin 2 → A, (hits a : ℚ))/M^2 = P/M^2 ∧
    (∑ a : Fin 2 → A, ((hits a : ℚ)-P/M^2)^2)/M^2 = Q/M^2-(P/M^2)^2
  have h1 : (∑ a : Fin 2 → A, (hits a : ℚ)) = P := (cf id).trans hp
  have h2 : (∑ a : Fin 2 → A, (hits a : ℚ)^2) = Q := (cf (fun x => x ^ 2)).trans hq
  have hv : (∑ a : Fin 2 → A, (hits a : ℚ)) = P/M^2 * M^2 := by rw [h1, div_mul_cancel₀ _ hM]
  exact ⟨by rw [h1], by rw [centeredSums (fun a : Fin 2 → A => (hits a : ℚ)) _ _ hv hs hM, h2]⟩

end OMA.CollisionProof

open OMA.CollisionProof

theorem OMA.solution : type_of% @OMA.S_mo_420885.main := by
  intro F _ _ _ n k
  dsimp only
  let A := Mat F n
  have hm : (∑ a : Fin k → A, (hits a : ℚ)) / (Fintype.card A)^k = transferMean A k := by
    unfold transferMean
    rw [transferHits k (fun j => (j : ℚ))]
  refine ⟨?_, hm, ?_, saturationBound A k, twoFactor n, zeroPairRank n, unitsRank n, ?_⟩
  · intro j
    congr 1
    rw [← sumBumpFilter, transferHits k (fun t => bump (t=j))]
    simp only [bump, mul_ite, mul_one, mul_zero, ← sum_filter]
  · rw [hm]
    rw [transferHits k (fun j => ((j : ℚ) - transferMean A k)^2)]
  · intro u v h
    exact groupMatches u v h