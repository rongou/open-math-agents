import OMAReductions.R_LatinSquare_growthRateZn_R1_H1_R2

/-!
# Major-arc limit for `LatinSquare.growthRateZn.R1.H1.R2.H1`

Proves the fixed-cutoff major-arc Fourier limit for odd `n` via shift invariance,
a recursive drop/merge trace expansion of the injective character sum on `Fin k`,
and exact solution counting for matching vs non-matching trace triples.
-/

-- Step LatinSquare.growthRateZn.R1.H1.R2.H1: hypothesis H1 of reduction LatinSquare.growthRateZn.R1.H1.R2
-- Credit: @Zac0dev

namespace OMA.Proof_LatinSquare_growthRateZn_R1_H1_R2_H1

open Filter Finset Function
open scoped BigOperators Topology

private noncomputable def coeff (n : ℕ) [NeZero n] (ξ : Fin n → ZMod n) : ℂ :=
  ∑ π : Fin n ≃ ZMod n, ∏ i, ZMod.stdAddChar (ξ i * π i)

private lemma prod_stdAddChar {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι) (f : ι → ZMod n) :
    (∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ)) = ZMod.stdAddChar (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, AddChar.map_add_eq_mul, ih]

private lemma scalar_orth {n : ℕ} [NeZero n] (t : ZMod n) :
    (∑ a : ZMod n, (ZMod.stdAddChar (a * t) : ℂ)) = if t = 0 then (n : ℂ) else 0 := by
  by_cases h : t = 0
  · simp [h, ZMod.card]
  · rw [if_neg h]
    simpa only [AddChar.mulShift_apply, mul_comm _ t] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

private lemma sum_zmod_eq_zero_of_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    (∑ x : ZMod n, x) = 0 := by
  have h2 : (2 : ZMod n) * (∑ x : ZMod n, x) = 0 := by
    rw [two_mul]
    have hneg : (∑ x : ZMod n, x) = ∑ x : ZMod n, (-x) :=
      Fintype.sum_equiv (Equiv.neg (ZMod n)) (fun x => x) (fun x => -x) (fun x => (neg_neg x).symm)
    conv_lhs => arg 2; rw [hneg]
    rw [← Finset.sum_add_distrib]
    simp
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
  have hu : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop
  exact hu.mul_right_eq_zero.mp h2

private lemma coeff_add_const {n : ℕ} [NeZero n] (hodd : Odd n) (a : ZMod n)
    (η : Fin n → ZMod n) :
    coeff n (fun i => a + η i) = coeff n η := by
  unfold coeff
  refine Finset.sum_congr rfl fun π _ => ?_
  have h1 : (∏ i : Fin n, (ZMod.stdAddChar ((a + η i) * π i) : ℂ)) =
      (∏ i : Fin n, (ZMod.stdAddChar (a * π i) : ℂ)) *
        (∏ i : Fin n, (ZMod.stdAddChar (η i * π i) : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [add_mul, AddChar.map_add_eq_mul]
  rw [h1, prod_stdAddChar, ← Finset.mul_sum]
  have hsum : (∑ i : Fin n, π i) = 0 := by
    rw [Fintype.sum_equiv π _ (fun x => x) (fun _ => rfl)]
    exact sum_zmod_eq_zero_of_odd hodd
  rw [hsum, mul_zero, AddChar.map_zero_eq_one, one_mul]

private lemma unique_shift {n M : ℕ} (hn : 4 * M < n) (ξ : Fin n → ZMod n)
    {a b : ZMod n}
    (ha : (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M)
    (hb : (Finset.univ.filter fun i => ξ i ≠ b).card ≤ 2 * M) :
    a = b := by
  by_contra hab
  have hsub : (Finset.univ : Finset (Fin n)) ⊆
      (Finset.univ.filter fun i => ξ i ≠ a) ∪ (Finset.univ.filter fun i => ξ i ≠ b) := by
    intro i _
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : ξ i = a
    · right; exact ⟨Finset.mem_univ _, fun h' => hab (h.symm.trans h')⟩
    · left; exact ⟨Finset.mem_univ _, h⟩
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- The injective-tuple character sum on `Fin k`. -/
private noncomputable def injSum (n : ℕ) [NeZero n] (k : ℕ) (v : Fin k → ZMod n) : ℂ :=
  ∑ f : {f : Fin k → ZMod n // Function.Injective f}, ∏ i : Fin k, ZMod.stdAddChar (v i * f.1 i)

private lemma coeff_eq_factorial_mul_injSum {n : ℕ} [NeZero n] (k : ℕ) (S : Finset (Fin n))
    (hS : S.card = k) (e : Fin k ≃ S) (η : Fin n → ZMod n)
    (hsupp : ∀ i, i ∉ S → η i = 0) :
    coeff n η = ((n - k).factorial : ℂ) * injSum n k (fun i => η (e i).1) := by
  classical
  unfold coeff injSum
  let res : (Fin n ≃ ZMod n) → {f : Fin k → ZMod n // Function.Injective f} :=
    fun π => ⟨fun i => π (e i).1, π.injective.comp (Subtype.val_injective.comp e.injective)⟩
  have hval : ∀ π : Fin n ≃ ZMod n,
      (∏ i : Fin n, (ZMod.stdAddChar (η i * π i) : ℂ)) =
        ∏ i : Fin k, (ZMod.stdAddChar (η (e i).1 * (res π).1 i) : ℂ) := by
    intro π
    have h1 : (∏ i : Fin n, (ZMod.stdAddChar (η i * π i) : ℂ)) =
        ∏ i ∈ S, (ZMod.stdAddChar (η i * π i) : ℂ) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ S) ?_
      intro i _ hi
      rw [hsupp i hi, zero_mul, AddChar.map_zero_eq_one]
    rw [h1, ← Finset.prod_attach S]
    exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
  trans ∑ f : {f : Fin k → ZMod n // Function.Injective f},
      ∑ π ∈ Finset.univ.filter (fun π => res π = f),
        ∏ i : Fin k, (ZMod.stdAddChar (η (e i).1 * f.1 i) : ℂ)
  · rw [← Finset.sum_fiberwise_of_maps_to (g := res) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun f _ => ?_
    refine Finset.sum_congr rfl fun π hπ => ?_
    rw [Finset.mem_filter] at hπ
    rw [hval π, hπ.2]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    let T : Finset (ZMod n) := Finset.univ.image f.1
    have hTcard : T.card = k := by
      rw [Finset.card_image_of_injective _ f.2, Finset.card_univ, Fintype.card_fin]
    let eFT : Fin k ≃ T :=
      Equiv.ofBijective (fun i => ⟨f.1 i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
        ⟨fun i j h => f.2 (congrArg Subtype.val h),
         fun ⟨y, hy⟩ => by
           rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
           exact ⟨i, rfl⟩⟩
    let eST : S ≃ T := e.symm.trans eFT
    have heST_val : ∀ x : S, (eST x).1 = f.1 (e.symm x) := fun _ => rfl
    have heST : ∀ i : Fin k, (eST (e i)).1 = f.1 i := by
      intro i
      rw [heST_val, Equiv.symm_apply_apply]
    let fiberEquiv : {π : Fin n ≃ ZMod n // res π = f} ≃ ({x : Fin n // x ∉ S} ≃ {y : ZMod n // y ∉ T}) :=
      { toFun := fun ⟨π, hπ⟩ =>
          { toFun := fun ⟨x, hx⟩ => ⟨π x, by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
              have hEq : π (e i).1 = π x := by
                have := congrArg (fun g => g.1 i) hπ
                exact this.trans hi
              exact hx (π.injective hEq ▸ (e i).2)⟩
            invFun := fun ⟨y, hy⟩ => ⟨π.symm y, by
              intro hmem
              have hEq : (e (e.symm ⟨π.symm y, hmem⟩)).1 = π.symm y := by simp
              have hEq2 : f.1 (e.symm ⟨π.symm y, hmem⟩) = y := by
                have h1 := congrArg (fun g => g.1 (e.symm ⟨π.symm y, hmem⟩)) hπ
                have h2 : π (e (e.symm ⟨π.symm y, hmem⟩)).1 = y := by rw [hEq, π.apply_symm_apply]
                exact h1.symm.trans h2
              exact hy (Finset.mem_image.mpr ⟨e.symm ⟨π.symm y, hmem⟩, Finset.mem_univ _, hEq2⟩)⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (π.symm_apply_apply x)
            right_inv := fun ⟨y, _⟩ => Subtype.ext (π.apply_symm_apply y) }
        invFun := fun ψ =>
          ⟨{ toFun := fun x => if hx : x ∈ S then (eST ⟨x, hx⟩).1 else (ψ ⟨x, hx⟩).1
             invFun := fun y => if hy : y ∈ T then (eST.symm ⟨y, hy⟩).1 else (ψ.symm ⟨y, hy⟩).1
             left_inv := fun x => by
               by_cases hx : x ∈ S
               · simp [hx, (eST ⟨x, hx⟩).2]
               · simp [hx, (ψ ⟨x, hx⟩).2]
             right_inv := fun y => by
               by_cases hy : y ∈ T
               · simp [hy, (eST.symm ⟨y, hy⟩).2]
               · simp [hy, (ψ.symm ⟨y, hy⟩).2] },
           by
             apply Subtype.ext; funext i
             simp [res, (e i).2, heST i]⟩
        left_inv := fun ⟨π, hπ⟩ => by
          apply Subtype.ext; apply Equiv.ext; intro x
          by_cases hx : x ∈ S
          · simp only [Equiv.coe_fn_mk, hx, dite_true]
            rw [heST_val]
            have h1 := congrArg (fun g => g.1 (e.symm ⟨x, hx⟩)) hπ
            have h2 : (e (e.symm ⟨x, hx⟩)).1 = x := by simp
            simpa [res, h2] using h1.symm
          · simp [hx]
        right_inv := fun ψ => by
          apply Equiv.ext; rintro ⟨x, hx⟩
          apply Subtype.ext
          simp [hx] }
    have hcard_fiber : (Finset.univ.filter fun π : Fin n ≃ ZMod n => res π = f).card = (n - k).factorial := by
      rw [← Fintype.card_subtype, Fintype.card_congr fiberEquiv]
      have c1 : Fintype.card {x : Fin n // x ∉ S} = n - k := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
      have c2 : Fintype.card {y : ZMod n // y ∉ T} = n - k := by
        rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_coe, hTcard]
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (c1.trans c2.symm)), c1]
    exact_mod_cast hcard_fiber

/-- Merging the 0-th coordinate into coordinate `p.succ`. -/
private def mergeVec {α : Type*} [Add α] {k : ℕ} (v : Fin (k + 1) → α) (p : Fin k) : Fin k → α :=
  Function.update (Fin.tail v) p (v p.succ + v 0)

private lemma injSum_zero {n : ℕ} [NeZero n] (v : Fin 0 → ZMod n) : injSum n 0 v = 1 := by
  unfold injSum
  let : Unique {f : Fin 0 → ZMod n // Function.Injective f} :=
    { default := ⟨Fin.elim0, fun i => i.elim0⟩
      uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun i => i.elim0) }
  rw [Fintype.sum_unique]
  simp

private lemma injSum_succ {n : ℕ} [NeZero n] {k : ℕ} (v : Fin (k + 1) → ZMod n) :
    injSum n (k + 1) v =
      (if v 0 = 0 then (n : ℂ) else 0) * injSum n k (Fin.tail v) -
        ∑ p : Fin k, injSum n k (mergeVec v p) := by
  classical
  unfold injSum
  let E := {f : Fin (k + 1) → ZMod n // Function.Injective f}
  let F := {g : Fin k → ZMod n // Function.Injective g}
  let splitEquiv : E ≃ (g : F) × {x : ZMod n // ∀ i : Fin k, x ≠ g.1 i} :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨⟨Fin.tail f, fun i j h => Fin.succ_injective _ (hf h)⟩,
         ⟨f 0, fun i h => Fin.succ_ne_zero i (hf h.symm)⟩⟩
      invFun := fun ⟨⟨g, hg⟩, ⟨x, hx⟩⟩ =>
        ⟨Fin.cons x g, by
          intro i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · intro _; rfl
          · intro hij; exact absurd hij (hx j')
          · intro hij; exact absurd hij.symm (hx i')
          · intro hij; exact congrArg Fin.succ (hg hij)⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (by ext i; exact Fin.cases rfl (fun _ => rfl) i)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.sum_equiv splitEquiv _ (fun p =>
      (ZMod.stdAddChar (v 0 * p.2.1) : ℂ) * ∏ i : Fin k, ZMod.stdAddChar (v i.succ * p.1.1 i))]
  · rw [Fintype.sum_sigma]
    have hinner : ∀ g : F,
        (∑ x : {x : ZMod n // ∀ i : Fin k, x ≠ g.1 i},
          (ZMod.stdAddChar (v 0 * x.1) : ℂ) * ∏ i : Fin k, ZMod.stdAddChar (v i.succ * g.1 i)) =
        ((if v 0 = 0 then (n : ℂ) else 0) * ∏ i : Fin k, ZMod.stdAddChar (Fin.tail v i * g.1 i)) -
          ∑ p : Fin k, ∏ i : Fin k, ZMod.stdAddChar (mergeVec v p i * g.1 i) := by
      intro g
      rw [← Finset.sum_mul]
      let img : Finset (ZMod n) := Finset.univ.image g.1
      have hsum_compl :
          (∑ x : {x : ZMod n // ∀ i : Fin k, x ≠ g.1 i}, (ZMod.stdAddChar (v 0 * x.1) : ℂ)) =
          (∑ x : ZMod n, (ZMod.stdAddChar (v 0 * x) : ℂ)) - ∑ p : Fin k, (ZMod.stdAddChar (v 0 * g.1 p) : ℂ) := by
        have h1 : (∑ x : {x : ZMod n // ∀ i : Fin k, x ≠ g.1 i}, (ZMod.stdAddChar (v 0 * x.1) : ℂ)) =
            ∑ x ∈ Finset.univ.filter (fun x : ZMod n => x ∉ img), (ZMod.stdAddChar (v 0 * x) : ℂ) := by
          exact (Finset.sum_subtype (Finset.univ.filter (fun x : ZMod n => x ∉ img))
            (p := fun x => ∀ i : Fin k, x ≠ g.1 i)
            (fun x => by simp [img, eq_comm])
            (fun x => (ZMod.stdAddChar (v 0 * x) : ℂ))).symm
        have h2 : (∑ x ∈ img, (ZMod.stdAddChar (v 0 * x) : ℂ)) =
            ∑ p : Fin k, (ZMod.stdAddChar (v 0 * g.1 p) : ℂ) := by
          rw [Finset.sum_image (fun a _ b _ h => g.2 h)]
        have h3 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod n)) (· ∈ img)
          (fun x => (ZMod.stdAddChar (v 0 * x) : ℂ))
        have h4 : Finset.univ.filter (fun x : ZMod n => x ∈ img) = img := by ext x; simp
        rw [h4, h2] at h3
        rw [h1]
        exact eq_sub_of_add_eq' h3
      rw [hsum_compl]
      have horth : (∑ x : ZMod n, (ZMod.stdAddChar (v 0 * x) : ℂ)) = if v 0 = 0 then (n : ℂ) else 0 := by
        simpa only [mul_comm (v 0)] using scalar_orth (v 0)
      rw [horth, sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
        ← Finset.mul_prod_erase Finset.univ (fun i => (ZMod.stdAddChar (mergeVec v p i * g.1 i) : ℂ)) (Finset.mem_univ p)]
      have hrest : (∏ i ∈ Finset.univ.erase p, (ZMod.stdAddChar (v i.succ * g.1 i) : ℂ)) =
          ∏ i ∈ Finset.univ.erase p, (ZMod.stdAddChar (mergeVec v p i * g.1 i) : ℂ) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ p := Finset.ne_of_mem_erase hi
        simp [mergeVec, Function.update_of_ne hne, Fin.tail]
      rw [← mul_assoc, hrest]
      congr 1
      simp only [mergeVec, Function.update_self, add_mul, AddChar.map_add_eq_mul, mul_comm]
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  · rintro ⟨f, hf⟩
    exact Fin.prod_univ_succ (fun i => (ZMod.stdAddChar (v i * f i) : ℂ))

/-- Inductive traces of recursive drop/merge operations on `Fin k`. -/
private inductive Trace : ℕ → Type
  | nil : Trace 0
  | drop {k : ℕ} (τ : Trace k) : Trace (k + 1)
  | merge {k : ℕ} (p : Fin k) (τ : Trace k) : Trace (k + 1)

private def traceZeroEquiv : Trace 0 ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => .nil
  left_inv := fun t => by cases t; rfl
  right_inv := fun u => by cases u; rfl

private def traceSuccEquiv (k : ℕ) : Trace (k + 1) ≃ Option (Fin k) × Trace k where
  toFun
    | .drop τ => (none, τ)
    | .merge p τ => (some p, τ)
  invFun
    | (none, τ) => .drop τ
    | (some p, τ) => .merge p τ
  left_inv := fun t => by cases t <;> rfl
  right_inv := fun x => by rcases x with ⟨_ | _, _⟩ <;> rfl

private instance instFintypeTrace : ∀ k, Fintype (Trace k)
  | 0 => Fintype.ofEquiv Unit traceZeroEquiv.symm
  | k + 1 =>
    letI := instFintypeTrace k
    Fintype.ofEquiv (Option (Fin k) × Trace k) (traceSuccEquiv k).symm

private instance instDecidableEqTrace : ∀ k, DecidableEq (Trace k)
  | 0 => traceZeroEquiv.decidableEq
  | k + 1 =>
    letI := instDecidableEqTrace k
    (traceSuccEquiv k).decidableEq

private instance instUniqueTraceZero : Unique (Trace 0) where
  default := .nil
  uniq := fun t => by cases t; rfl

private lemma sum_trace_succ {α : Type*} [AddCommMonoid α] {k : ℕ} (f : Trace (k + 1) → α) :
    (∑ τ : Trace (k + 1), f τ) =
      (∑ τ : Trace k, f (.drop τ)) + ∑ p : Fin k, ∑ τ : Trace k, f (.merge p τ) := by
  rw [Fintype.sum_equiv (traceSuccEquiv k) f (fun x => f ((traceSuccEquiv k).symm x))
    (fun t => by simp)]
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  rfl

private def drops : ∀ {k}, Trace k → ℕ
  | 0, .nil => 0
  | _ + 1, .drop τ => drops τ + 1
  | _ + 1, .merge _ τ => drops τ

private def merges : ∀ {k}, Trace k → ℕ
  | 0, .nil => 0
  | _ + 1, .drop τ => merges τ
  | _ + 1, .merge _ τ => merges τ + 1

private lemma drops_add_merges : ∀ {k} (τ : Trace k), drops τ + merges τ = k
  | 0, .nil => rfl
  | _ + 1, .drop τ => by simp only [drops, merges]; have := drops_add_merges τ; omega
  | _ + 1, .merge _ τ => by simp only [drops, merges]; have := drops_add_merges τ; omega

private def blk : ∀ {k} (τ : Trace k), Fin k → Fin (drops τ)
  | 0, .nil, i => i.elim0
  | _ + 1, .drop τ, i => Fin.cases (Fin.last (drops τ)) (fun j => (blk τ j).castSucc) i
  | _ + 1, .merge p τ, i => Fin.cases (blk τ p) (fun j => blk τ j) i

@[simp] private lemma blk_drop_zero {k : ℕ} (τ : Trace k) :
    blk (.drop τ) 0 = Fin.last (drops τ) := rfl

@[simp] private lemma blk_drop_succ {k : ℕ} (τ : Trace k) (j : Fin k) :
    blk (.drop τ) j.succ = (blk τ j).castSucc := rfl

@[simp] private lemma blk_merge_zero {k : ℕ} (p : Fin k) (τ : Trace k) :
    blk (.merge p τ) 0 = blk τ p := rfl

@[simp] private lemma blk_merge_succ {k : ℕ} (p : Fin k) (τ : Trace k) (j : Fin k) :
    blk (.merge p τ) j.succ = blk τ j := rfl

private def blockFinset {k : ℕ} (τ : Trace k) (b : Fin (drops τ)) : Finset (Fin k) :=
  Finset.univ.filter fun i => blk τ i = b

private def valid {n k : ℕ} (τ : Trace k) (v : Fin k → ZMod n) : Prop :=
  ∀ b : Fin (drops τ), ∑ i ∈ blockFinset τ b, v i = 0

private instance instDecidableValid {n k : ℕ} (τ : Trace k) (v : Fin k → ZMod n) :
    Decidable (valid τ v) := by
  unfold valid
  infer_instance

private lemma sum_blockFinset_drop_last {α : Type*} [AddCommMonoid α] {k : ℕ} (τ : Trace k)
    (v : Fin (k + 1) → α) :
    (∑ i ∈ blockFinset (.drop τ) (Fin.last (drops τ)), v i) = v 0 := by
  have hset : blockFinset (.drop τ) (Fin.last (drops τ)) = {0} := by
    ext i
    simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · simp only [blk_drop_succ, Fin.succ_ne_zero, iff_false]
      exact Fin.castSucc_ne_last _
  rw [hset, Finset.sum_singleton]

private lemma sum_blockFinset_drop_castSucc {α : Type*} [AddCommMonoid α] {k : ℕ} (τ : Trace k)
    (v : Fin (k + 1) → α) (b : Fin (drops τ)) :
    (∑ i ∈ blockFinset (.drop τ) b.castSucc, v i) =
      ∑ j ∈ blockFinset τ b, Fin.tail v j := by
  have hset : blockFinset (.drop τ) b.castSucc =
      (blockFinset τ b).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
    ext i
    simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [blk_drop_zero, Fin.succ_ne_zero, and_false, exists_false, iff_false]
      exact (Fin.castSucc_ne_last b).symm
    · simp only [blk_drop_succ, Fin.succ_inj, exists_eq_right]
      exact Fin.castSucc_inj
  rw [hset, Finset.sum_map]
  rfl

private lemma sum_blockFinset_merge {α : Type*} [AddCommMonoid α] {k : ℕ} (p : Fin k) (τ : Trace k)
    (v : Fin (k + 1) → α) (b : Fin (drops (.merge p τ))) :
    (∑ i ∈ blockFinset (.merge p τ) b, v i) =
      ∑ j ∈ blockFinset τ b, mergeVec v p j := by
  have hmap : ∀ j : Fin k, j.succ ∈ blockFinset (.merge p τ) b ↔ j ∈ blockFinset τ b := by
    intro j
    simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and, blk_merge_succ]
    rfl
  by_cases hpb : blk τ p = b
  · have h0 : (0 : Fin (k + 1)) ∈ blockFinset (.merge p τ) b := by
      simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and, blk_merge_zero]
      exact hpb
    have hp : p ∈ blockFinset τ b := by
      simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpb
    have hset : (blockFinset (.merge p τ) b).erase 0 =
        (blockFinset τ b).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine Fin.cases (by simp) (fun j => ?_) i
      simp [hmap]
    rw [← Finset.add_sum_erase _ _ h0, hset, Finset.sum_map]
    rw [← Finset.add_sum_erase _ _ hp]
    rw [← Finset.add_sum_erase (blockFinset τ b) (mergeVec v p) hp]
    have hrest : (∑ j ∈ (blockFinset τ b).erase p, v j.succ) =
        ∑ j ∈ (blockFinset τ b).erase p, mergeVec v p j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ p := Finset.ne_of_mem_erase hj
      simp [mergeVec, Function.update_of_ne hne, Fin.tail]
    simp only [Function.Embedding.coeFn_mk, mergeVec, Function.update_self]
    rw [hrest]
    simp only [mergeVec]
    rw [← add_assoc, add_comm (v 0) (v p.succ)]
  · have h0 : (0 : Fin (k + 1)) ∉ blockFinset (.merge p τ) b := by
      simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and, blk_merge_zero]
      exact hpb
    have hset : blockFinset (.merge p τ) b =
        (blockFinset τ b).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext i
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      refine Fin.cases (by simp [h0]) (fun j => ?_) i
      simp [hmap]
    rw [hset, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ p := by
      intro h; subst h
      simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hpb hj
    simp [mergeVec, Function.update_of_ne hne, Fin.tail]

private lemma valid_drop_iff {n k : ℕ} (τ : Trace k) (v : Fin (k + 1) → ZMod n) :
    valid (.drop τ) v ↔ v 0 = 0 ∧ valid τ (Fin.tail v) := by
  unfold valid
  constructor
  · intro h
    refine ⟨?_, fun b => ?_⟩
    · simpa [sum_blockFinset_drop_last] using h (Fin.last (drops τ))
    · simpa [sum_blockFinset_drop_castSucc] using h b.castSucc
  · rintro ⟨h0, ht⟩ b
    refine Fin.lastCases ?_ (fun b' => ?_) b
    · rwa [sum_blockFinset_drop_last]
    · rw [sum_blockFinset_drop_castSucc]; exact ht b'

private lemma valid_merge_iff {n k : ℕ} (p : Fin k) (τ : Trace k) (v : Fin (k + 1) → ZMod n) :
    valid (.merge p τ) v ↔ valid τ (mergeVec v p) := by
  unfold valid
  refine forall_congr' fun b => ?_
  rw [sum_blockFinset_merge]

/-- Integer version of the injective character sum via trace expansion. -/
private def injSumInt (n k : ℕ) (v : Fin k → ZMod n) : ℤ :=
  ∑ τ : Trace k, if valid τ v then (-1 : ℤ) ^ merges τ * (n : ℤ) ^ drops τ else 0

private lemma injSum_eq_int {n : ℕ} [NeZero n] :
    ∀ {k : ℕ} (v : Fin k → ZMod n), injSum n k v = (injSumInt n k v : ℂ) := by
  intro k
  induction k with
  | zero =>
    intro v
    rw [injSum_zero]
    unfold injSumInt
    rw [Fintype.sum_unique]
    have hvalid : valid Trace.nil v := fun b => b.elim0
    simp [default, drops, merges, hvalid]
  | succ k ih =>
    intro v
    rw [injSum_succ, ih (Fin.tail v)]
    simp_rw [ih]
    unfold injSumInt
    rw [sum_trace_succ]
    push_cast
    rw [sub_eq_add_neg]
    congr 1
    · by_cases hv0 : v 0 = 0
      · rw [if_pos hv0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hiff : valid (.drop τ) v ↔ valid τ (Fin.tail v) := by
          rw [valid_drop_iff]; simp [hv0]
        by_cases h : valid τ (Fin.tail v)
        · rw [if_pos h, if_pos (hiff.mpr h)]
          simp only [drops, merges, pow_succ]
          ring
        · rw [if_neg h, if_neg (mt hiff.mp h), mul_zero]
      · rw [if_neg hv0, zero_mul]
        symm
        refine Finset.sum_eq_zero fun τ _ => ?_
        have h : ¬ valid (.drop τ) v := by rw [valid_drop_iff]; exact fun h' => hv0 h'.1
        rw [if_neg h]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hiff : valid (.merge p τ) v ↔ valid τ (mergeVec v p) := valid_merge_iff p τ v
      by_cases h : valid τ (mergeVec v p)
      · rw [if_pos h, if_pos (hiff.mpr h)]
        simp only [drops, merges, pow_succ]
        ring
      · rw [if_neg h, if_neg (mt hiff.mp h)]; simp

private lemma injSumInt_neg {n k : ℕ} (v : Fin k → ZMod n) :
    injSumInt n k (-v) = injSumInt n k v := by
  unfold injSumInt
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hiff : valid τ (-v) ↔ valid τ v := by
    unfold valid
    refine forall_congr' fun b => ?_
    simp [Finset.sum_neg_distrib]
  simp [hiff]

private lemma blockFinset_nonempty : ∀ {k} (τ : Trace k) (b : Fin (drops τ)), (blockFinset τ b).Nonempty
  | 0, .nil, b => b.elim0
  | _ + 1, .drop τ, b => by
    refine Fin.lastCases ?_ (fun b' => ?_) b
    · exact ⟨0, by simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and, blk_drop_zero]; rfl⟩
    · obtain ⟨j, hj⟩ := blockFinset_nonempty τ b'
      exact ⟨j.succ, by
        simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and, blk_drop_succ] at hj ⊢
        exact congrArg Fin.castSucc hj⟩
  | _ + 1, .merge _ τ, b => by
    obtain ⟨j, hj⟩ := blockFinset_nonempty τ b
    exact ⟨j.succ, by
      simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and, blk_merge_succ] at hj ⊢
      exact hj⟩

private lemma sum_card_blockFinset {k : ℕ} (τ : Trace k) :
    (∑ b : Fin (drops τ), (blockFinset τ b).card) = k := by
  have h := Finset.card_eq_sum_card_fiberwise (f := blk τ) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simpa [blockFinset] using h.symm

/-- Weighted block size for a weight vector `w : Fin k → ℕ`. -/
private def wBlockSize {k : ℕ} (w : Fin k → ℕ) (τ : Trace k) (b : Fin (drops τ)) : ℕ :=
  ∑ i ∈ blockFinset τ b, w i

/-- A trace that pairs up weight-1 slots into weight-2 slots and drops only weight-2 slots. -/
private def GoodTrace : ∀ {k : ℕ}, (Fin k → ℕ) → Trace k → Prop
  | 0, _, .nil => True
  | _ + 1, w, .drop τ => w 0 = 2 ∧ GoodTrace (Fin.tail w) τ
  | _ + 1, w, .merge p τ => w 0 = 1 ∧ w p.succ = 1 ∧ GoodTrace (Function.update (Fin.tail w) p 2) τ

private instance instDecidableGoodTrace : ∀ {k : ℕ} (w : Fin k → ℕ) (τ : Trace k), Decidable (GoodTrace w τ)
  | 0, _, .nil => isTrue trivial
  | _ + 1, w, .drop τ =>
    letI := instDecidableGoodTrace (Fin.tail w) τ
    inferInstanceAs (Decidable (w 0 = 2 ∧ GoodTrace (Fin.tail w) τ))
  | _ + 1, w, .merge p τ =>
    letI := instDecidableGoodTrace (Function.update (Fin.tail w) p 2) τ
    inferInstanceAs (Decidable (w 0 = 1 ∧ w p.succ = 1 ∧ GoodTrace (Function.update (Fin.tail w) p 2) τ))

private lemma goodTrace_iff_wBlockSize :
    ∀ {k : ℕ} (w : Fin k → ℕ) (_hw : ∀ i, w i = 1 ∨ w i = 2) (τ : Trace k),
      (∀ b : Fin (drops τ), wBlockSize w τ b = 2) ↔ GoodTrace w τ
  | 0, _, _, .nil => by simp [GoodTrace, drops]
  | k + 1, w, hw, .drop τ => by
    have htail : ∀ i : Fin k, Fin.tail w i = 1 ∨ Fin.tail w i = 2 := fun i => hw i.succ
    change (∀ b : Fin (drops (.drop τ)), wBlockSize w (.drop τ) b = 2) ↔
      w 0 = 2 ∧ GoodTrace (Fin.tail w) τ
    rw [← goodTrace_iff_wBlockSize (Fin.tail w) htail τ]
    constructor
    · intro h
      refine ⟨?_, fun b => ?_⟩
      · simpa [wBlockSize, sum_blockFinset_drop_last] using h (Fin.last (drops τ))
      · simpa [wBlockSize, sum_blockFinset_drop_castSucc] using h b.castSucc
    · rintro ⟨h0, ht⟩ b
      refine Fin.lastCases ?_ (fun b' => ?_) b
      · simpa [wBlockSize, sum_blockFinset_drop_last] using h0
      · simpa [wBlockSize, sum_blockFinset_drop_castSucc] using ht b'
  | k + 1, w, hw, .merge p τ => by
    change (∀ b : Fin (drops (.merge p τ)), wBlockSize w (.merge p τ) b = 2) ↔
      w 0 = 1 ∧ w p.succ = 1 ∧ GoodTrace (Function.update (Fin.tail w) p 2) τ
    constructor
    · intro h
      have hp_mem : p ∈ blockFinset τ (blk τ p) := by simp [blockFinset]
      have hsum : wBlockSize w (.merge p τ) (blk τ p) =
          ∑ j ∈ blockFinset τ (blk τ p), mergeVec w p j := sum_blockFinset_merge p τ w (blk τ p)
      have hle : mergeVec w p p ≤ ∑ j ∈ blockFinset τ (blk τ p), mergeVec w p j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp_mem
      have h2 : w p.succ + w 0 ≤ 2 := by
        have := h (blk τ p)
        rw [hsum] at this
        simpa [mergeVec] using hle.trans_eq this
      have hw0 := hw 0
      have hwp := hw p.succ
      have hw01 : w 0 = 1 := by omega
      have hwp1 : w p.succ = 1 := by omega
      have hmv : mergeVec w p = Function.update (Fin.tail w) p 2 := by
        unfold mergeVec; rw [hwp1, hw01]
      have hw' : ∀ i : Fin k, Function.update (Fin.tail w) p 2 i = 1 ∨
          Function.update (Fin.tail w) p 2 i = 2 := by
        intro i
        by_cases hip : i = p
        · right; simp [hip]
        · rw [Function.update_of_ne hip]; exact hw i.succ
      refine ⟨hw01, hwp1, (goodTrace_iff_wBlockSize _ hw' τ).mp ?_⟩
      intro b
      have hb := h b
      have hbm := sum_blockFinset_merge p τ w b
      unfold wBlockSize at hb ⊢
      rw [hbm, hmv] at hb
      exact hb
    · rintro ⟨hw01, hwp1, hgt⟩ b
      have hw' : ∀ i : Fin k, Function.update (Fin.tail w) p 2 i = 1 ∨
          Function.update (Fin.tail w) p 2 i = 2 := by
        intro i
        by_cases hip : i = p
        · right; simp [hip]
        · rw [Function.update_of_ne hip]; exact hw i.succ
      have hmv : mergeVec w p = Function.update (Fin.tail w) p 2 := by
        unfold mergeVec; rw [hwp1, hw01]
      have hb := (goodTrace_iff_wBlockSize _ hw' τ).mpr hgt b
      have hbm := sum_blockFinset_merge p τ w b
      unfold wBlockSize at hb ⊢
      rw [hbm, hmv]
      exact hb

private lemma goodTrace_unique_of_same_blk :
    ∀ {k : ℕ} (w : Fin k → ℕ) (_hw : ∀ i, w i = 1 ∨ w i = 2) (τ₁ τ₂ : Trace k),
      GoodTrace w τ₁ → GoodTrace w τ₂ →
      (∀ x y : Fin k, blk τ₁ x = blk τ₁ y ↔ blk τ₂ x = blk τ₂ y) →
      τ₁ = τ₂
  | 0, _, _, .nil, .nil, _, _, _ => rfl
  | k + 1, w, hw, .drop τ₁, .drop τ₂, h1, h2, hblk => by
    have htail : ∀ i : Fin k, Fin.tail w i = 1 ∨ Fin.tail w i = 2 := fun i => hw i.succ
    have hsub : ∀ x y : Fin k, blk τ₁ x = blk τ₁ y ↔ blk τ₂ x = blk τ₂ y := by
      intro x y
      have h := hblk x.succ y.succ
      simp only [blk_drop_succ] at h
      exact ⟨fun h1 => Fin.castSucc_injective _ (h.mp (congrArg Fin.castSucc h1)),
        fun h2 => Fin.castSucc_injective _ (h.mpr (congrArg Fin.castSucc h2))⟩
    exact congrArg Trace.drop (goodTrace_unique_of_same_blk (Fin.tail w) htail τ₁ τ₂ h1.2 h2.2 hsub)
  | _ + 1, w, _, .drop _, .merge _ _, h1, h2, _ => by
    exact absurd (h1.1.symm.trans h2.1) (by decide)
  | _ + 1, w, _, .merge _ _, .drop _, h1, h2, _ => by
    exact absurd (h1.1.symm.trans h2.1) (by decide)
  | k + 1, w, hw, .merge p₁ τ₁, .merge p₂ τ₂, h1, h2, hblk => by
    have hsame : blk τ₂ p₂ = blk τ₂ p₁ := by
      have h0p : blk (.merge p₁ τ₁) 0 = blk (.merge p₁ τ₁) p₁.succ := rfl
      exact (hblk 0 p₁.succ).mp h0p
    have hw' : ∀ i : Fin k, Function.update (Fin.tail w) p₂ 2 i = 1 ∨
        Function.update (Fin.tail w) p₂ 2 i = 2 := by
      intro i
      by_cases hip : i = p₂
      · right; simp [hip]
      · rw [Function.update_of_ne hip]; exact hw i.succ
    have hwb := (goodTrace_iff_wBlockSize _ hw' τ₂).mpr h2.2.2 (blk τ₂ p₂)
    have hp12 : p₁ = p₂ := by
      by_contra hne
      have hp1m : p₁ ∈ blockFinset τ₂ (blk τ₂ p₂) := by simp [blockFinset, hsame]
      have hp2m : p₂ ∈ blockFinset τ₂ (blk τ₂ p₂) := by simp [blockFinset]
      have hpair : ({p₁, p₂} : Finset (Fin k)) ⊆ blockFinset τ₂ (blk τ₂ p₂) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := Function.update (Fin.tail w) p₂ 2) hpair
      rw [Finset.sum_pair hne] at hle
      have hw1 : 1 ≤ Function.update (Fin.tail w) p₂ 2 p₁ := by
        rcases hw' p₁ with h | h <;> omega
      have hw2 : Function.update (Fin.tail w) p₂ 2 p₂ = 2 := by simp
      change wBlockSize (Function.update (Fin.tail w) p₂ 2) τ₂ (blk τ₂ p₂) = 2 at hwb
      unfold wBlockSize at hwb
      omega
    subst hp12
    have hsub : ∀ x y : Fin k, blk τ₁ x = blk τ₁ y ↔ blk τ₂ x = blk τ₂ y := by
      intro x y
      have h := hblk x.succ y.succ
      simp only [blk_merge_succ] at h
      exact h
    exact congrArg (Trace.merge p₁)
      (goodTrace_unique_of_same_blk _ hw' τ₁ τ₂ h1.2.2 h2.2.2 hsub)

/-- Double factorial counting of `GoodTrace` via the number of weight-1 slots. -/
private def doubleFact : ℕ → ℕ
  | 0 => 1
  | j + 1 => (2 * j + 1) * doubleFact j

private lemma doubleFact_mul_eq_factorial (j : ℕ) :
    doubleFact j * (2 ^ j * j.factorial) = (2 * j).factorial := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, doubleFact, pow_succ, Nat.factorial_succ]
    calc
      (2 * j + 1) * doubleFact j * (2 ^ j * 2 * ((j + 1) * j.factorial))
        = (2 * j + 1 + 1) * ((2 * j + 1) * (doubleFact j * (2 ^ j * j.factorial))) := by ring
      _ = (2 * j + 1 + 1) * ((2 * j + 1) * (2 * j).factorial) := by rw [ih]

private lemma card_goodTrace :
    ∀ {k : ℕ} (w : Fin k → ℕ) (_hw : ∀ i, w i = 1 ∨ w i = 2),
      (Finset.univ.filter (GoodTrace w)).card =
        if (Finset.univ.filter fun i => w i = 1).card % 2 = 0 then
          doubleFact ((Finset.univ.filter fun i => w i = 1).card / 2)
        else 0 := by
  intro k
  induction k with
  | zero =>
    intro w _
    have hgt : ∀ τ : Trace 0, GoodTrace w τ := fun τ => by cases τ; trivial
    have hfilt : (Finset.univ.filter (GoodTrace w)) = Finset.univ := by
      ext τ; simp [hgt τ]
    rw [hfilt, Finset.card_univ, Fintype.card_unique]
    simp [doubleFact]
  | succ k ih =>
    intro w hw
    have htail_w : ∀ i : Fin k, Fin.tail w i = 1 ∨ Fin.tail w i = 2 := fun i => hw i.succ
    have hones_tail : (Finset.univ.filter fun i : Fin (k + 1) => w i = 1).card =
        (if w 0 = 1 then 1 else 0) + (Finset.univ.filter fun i : Fin k => Fin.tail w i = 1).card := by
      have h1 : (Finset.univ.filter fun i : Fin (k + 1) => w i = 1) =
          (if w 0 = 1 then {0} else ∅) ∪
            (Finset.univ.filter fun i : Fin k => Fin.tail w i = 1).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · by_cases h0 : w 0 = 1 <;> simp [h0]
        · by_cases h0 : w 0 = 1 <;>
            (simp only [h0, ite_true, ite_false, Finset.mem_union, Finset.mem_singleton,
              Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Function.Embedding.coeFn_mk, Fin.succ_ne_zero, false_or, Fin.succ_inj,
              exists_eq_right]; rfl)
      rw [h1, Finset.card_union_of_disjoint]
      · rw [Finset.card_map]
        by_cases h0 : w 0 = 1 <;> simp [h0]
      · by_cases h0 : w 0 = 1 <;> simp [h0]
    rcases hw 0 with h01 | h02
    · have hsplit : (Finset.univ.filter (GoodTrace w)).card =
          ∑ p ∈ Finset.univ.filter (fun p : Fin k => Fin.tail w p = 1),
            (Finset.univ.filter (GoodTrace (Function.update (Fin.tail w) p 2))).card := by
        rw [Finset.card_filter, sum_trace_succ]
        have hnone : (∑ τ : Trace k, if GoodTrace w (.drop τ) then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun τ _ => ?_
          have : ¬ GoodTrace w (.drop τ) := fun h => by have := h.1; omega
          simp [this]
        rw [hnone, zero_add]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
          (fun p => Fin.tail w p = 1)]
        have hzero : (∑ p ∈ Finset.univ.filter (fun p : Fin k => ¬ Fin.tail w p = 1),
            ∑ τ : Trace k, if GoodTrace w (.merge p τ) then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun τ _ => ?_
          have hne : Fin.tail w p ≠ 1 := (Finset.mem_filter.mp hp).2
          have : ¬ GoodTrace w (.merge p τ) := fun h => hne h.2.1
          simp [this]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp1 : w p.succ = 1 := (Finset.mem_filter.mp hp).2
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp [GoodTrace, h01, hp1]
      rw [hsplit]
      set t := (Finset.univ.filter fun i : Fin k => Fin.tail w i = 1).card with ht_def
      have htot : (Finset.univ.filter fun i : Fin (k + 1) => w i = 1).card = t + 1 := by
        rw [hones_tail, if_pos h01, add_comm]
      have hterm : ∀ p ∈ Finset.univ.filter (fun p : Fin k => Fin.tail w p = 1),
          (Finset.univ.filter (GoodTrace (Function.update (Fin.tail w) p 2))).card =
            if (t - 1) % 2 = 0 then doubleFact ((t - 1) / 2) else 0 := by
        intro p hp
        have hw' : ∀ i : Fin k, Function.update (Fin.tail w) p 2 i = 1 ∨
            Function.update (Fin.tail w) p 2 i = 2 := by
          intro i
          by_cases hip : i = p
          · right; simp [hip]
          · rw [Function.update_of_ne hip]; exact hw i.succ
        rw [ih _ hw']
        have hcard' : (Finset.univ.filter fun i : Fin k => Function.update (Fin.tail w) p 2 i = 1).card = t - 1 := by
          have hfilt : (Finset.univ.filter fun i : Fin k => Function.update (Fin.tail w) p 2 i = 1) =
              (Finset.univ.filter fun i : Fin k => Fin.tail w i = 1).erase p := by
            ext i
            by_cases hip : i = p
            · simp [hip]
            · simp [hip]
          rw [hfilt, Finset.card_erase_of_mem hp]
        rw [hcard']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ← ht_def, htot]
      rcases Nat.even_or_odd t with ⟨j, hteq⟩ | ⟨j, hteq⟩
      · rw [hteq]
        have h1 : ¬ (j + j + 1) % 2 = 0 := by omega
        by_cases hj : j = 0
        · subst hj; simp
        · have h2 : ¬ (j + j - 1) % 2 = 0 := by omega
          simp [h1, h2]
      · rw [hteq]
        have h1 : (2 * j + 1 + 1) % 2 = 0 := by omega
        have h2 : (2 * j + 1 - 1) % 2 = 0 := by omega
        have h3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
        have h4 : (2 * j + 1 - 1) / 2 = j := by omega
        rw [if_pos h1, if_pos h2, h3, h4, doubleFact]
    · have hsplit : (Finset.univ.filter (GoodTrace w)).card =
          (Finset.univ.filter (GoodTrace (Fin.tail w))).card := by
        rw [Finset.card_filter, Finset.card_filter, sum_trace_succ]
        have hsome : (∑ p : Fin k, ∑ τ : Trace k, if GoodTrace w (.merge p τ) then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun τ _ => ?_
          have : ¬ GoodTrace w (.merge p τ) := fun h => by have := h.1; omega
          simp [this]
        rw [hsome, add_zero]
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp [GoodTrace, h02]
      rw [hsplit, ih (Fin.tail w) htail_w, hones_tail]
      have hne : w 0 ≠ 1 := by omega
      simp [hne]

/-- A trace whose blocks all have cardinality 2. -/
private def IsMatchingTrace {k : ℕ} (τ : Trace k) : Prop :=
  ∀ b : Fin (drops τ), (blockFinset τ b).card = 2

private instance instDecidableIsMatchingTrace {k : ℕ} (τ : Trace k) : Decidable (IsMatchingTrace τ) := by
  unfold IsMatchingTrace
  infer_instance

private lemma isMatchingTrace_iff_goodTrace {k : ℕ} (τ : Trace k) :
    IsMatchingTrace τ ↔ GoodTrace (fun _ : Fin k => 1) τ := by
  have h1 : ∀ b : Fin (drops τ), wBlockSize (fun _ : Fin k => 1) τ b = (blockFinset τ b).card := by
    intro b; simp [wBlockSize]
  have hiff := goodTrace_iff_wBlockSize (fun _ : Fin k => 1) (fun _ => Or.inl rfl) τ
  simpa [IsMatchingTrace, h1] using hiff

private lemma drops_of_isMatchingTrace {k : ℕ} {τ : Trace k} (h : IsMatchingTrace τ) :
    2 * drops τ = k := by
  have hsum := sum_card_blockFinset τ
  have h' : ∀ b : Fin (drops τ), (blockFinset τ b).card = 2 := h
  simp_rw [h'] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma merges_of_isMatchingTrace {k : ℕ} {τ : Trace k} (h : IsMatchingTrace τ) :
    2 * merges τ = k := by
  have h1 := drops_of_isMatchingTrace h
  have h2 := drops_add_merges τ
  omega

private lemma card_matchingTraces (j : ℕ) :
    (Finset.univ.filter (@IsMatchingTrace (2 * j))).card = doubleFact j := by
  have hfilt : (Finset.univ.filter (@IsMatchingTrace (2 * j))) =
      Finset.univ.filter (GoodTrace (fun _ : Fin (2 * j) => 1)) := by
    ext τ; simp [isMatchingTrace_iff_goodTrace]
  rw [hfilt, card_goodTrace _ (fun _ => Or.inl rfl)]
  have hones : (Finset.univ.filter fun _ : Fin (2 * j) => (1 : ℕ) = 1).card = 2 * j := by simp
  rw [hones]
  have h1 : (2 * j) % 2 = 0 := by omega
  have h2 : (2 * j) / 2 = j := by omega
  rw [if_pos h1, h2]

private lemma matchingTrace_unique_of_same_blk {k : ℕ} {τ₁ τ₂ : Trace k}
    (h1 : IsMatchingTrace τ₁) (h2 : IsMatchingTrace τ₂)
    (hblk : ∀ x y : Fin k, blk τ₁ x = blk τ₁ y ↔ blk τ₂ x = blk τ₂ y) :
    τ₁ = τ₂ :=
  goodTrace_unique_of_same_blk (fun _ => 1) (fun _ => Or.inl rfl) τ₁ τ₂
    ((isMatchingTrace_iff_goodTrace τ₁).mp h1)
    ((isMatchingTrace_iff_goodTrace τ₂).mp h2) hblk

private lemma exists_diff_pair_of_ne_matching {k : ℕ} {τ₁ τ₂ : Trace k}
    (h1 : IsMatchingTrace τ₁) (h2 : IsMatchingTrace τ₂) (hne : τ₁ ≠ τ₂) :
    ∃ a c : Fin k, a ≠ c ∧ blk τ₂ a = blk τ₂ c ∧ blk τ₁ a ≠ blk τ₁ c := by
  by_contra hall
  push Not at hall
  apply hne
  apply matchingTrace_unique_of_same_blk h1 h2
  intro x y
  constructor
  · intro hxy
    by_cases heq : x = y
    · subst heq; rfl
    · have hcard2 : (blockFinset τ₂ (blk τ₂ x)).card = 2 := h2 (blk τ₂ x)
      have hx2 : x ∈ blockFinset τ₂ (blk τ₂ x) := by simp [blockFinset]
      have hcard_er : ((blockFinset τ₂ (blk τ₂ x)).erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hx2, hcard2]
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((blockFinset τ₂ (blk τ₂ x)).erase x).card)
      have hzx : z ≠ x := Finset.ne_of_mem_erase hz
      have hblk2 : blk τ₂ z = blk τ₂ x := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2
      have hblk1 : blk τ₁ x = blk τ₁ z := hall x z hzx.symm hblk2.symm
      have hcard1 : (blockFinset τ₁ (blk τ₁ x)).card = 2 := h1 (blk τ₁ x)
      have hx1 : x ∈ blockFinset τ₁ (blk τ₁ x) := by simp [blockFinset]
      have hcard_er1 : ((blockFinset τ₁ (blk τ₁ x)).erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hx1, hcard1]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard_er1
      have hy_mem : y ∈ (blockFinset τ₁ (blk τ₁ x)).erase x :=
        Finset.mem_erase.mpr ⟨Ne.symm heq, by simp [blockFinset, hxy.symm]⟩
      have hz_mem : z ∈ (blockFinset τ₁ (blk τ₁ x)).erase x :=
        Finset.mem_erase.mpr ⟨hzx, by simp [blockFinset, hblk1.symm]⟩
      rw [hw, Finset.mem_singleton] at hy_mem hz_mem
      rw [hy_mem, ← hz_mem, hblk2]
  · intro hxy
    by_cases heq : x = y
    · subst heq; rfl
    · exact hall x y heq hxy

/-- Cardinality upper bound on solutions to `valid τ v`. -/
private lemma card_valid_le {n : ℕ} [NeZero n] {k : ℕ} (τ : Trace k) :
    (Finset.univ.filter (valid (n := n) τ)).card ≤ n ^ (k - drops τ) := by
  let rep : Fin (drops τ) → Fin k := fun b => (blockFinset_nonempty τ b).choose
  have hrep : ∀ b, blk τ (rep b) = b := fun b =>
    (Finset.mem_filter.mp (blockFinset_nonempty τ b).choose_spec).2
  have hrep_inj : Function.Injective rep := fun b₁ b₂ h => by
    rw [← hrep b₁, ← hrep b₂, h]
  let R : Finset (Fin k) := Finset.univ.image rep
  have hRcard : R.card = drops τ := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_fin]
  let restrict : {v : Fin k → ZMod n // valid τ v} → ({i : Fin k // i ∉ R} → ZMod n) :=
    fun v i => v.1 i.1
  have hinj : Function.Injective restrict := by
    intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
    apply Subtype.ext; funext i
    by_cases hi : i ∈ R
    · rcases Finset.mem_image.mp hi with ⟨b, _, rfl⟩
      have hm : rep b ∈ blockFinset τ b := by simp [blockFinset, hrep b]
      have h1 := hv₁ b
      have h2 := hv₂ b
      rw [← Finset.add_sum_erase _ _ hm] at h1 h2
      have hsum : (∑ j ∈ (blockFinset τ b).erase (rep b), v₁ j) =
          ∑ j ∈ (blockFinset τ b).erase (rep b), v₂ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjnotR : j ∉ R := by
          intro hjR
          rcases Finset.mem_image.mp hjR with ⟨b', _, rfl⟩
          have hbb : b' = b := (hrep b').symm.trans (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
          subst hbb
          exact Finset.ne_of_mem_erase hj rfl
        exact congrFun h ⟨j, hjnotR⟩
      rw [hsum] at h1
      exact add_right_cancel (h1.trans h2.symm)
    · exact congrFun h ⟨i, hi⟩
  calc
    (Finset.univ.filter (valid (n := n) τ)).card
      = Fintype.card {v : Fin k → ZMod n // valid τ v} := (Fintype.card_subtype _).symm
    _ ≤ Fintype.card ({i : Fin k // i ∉ R} → ZMod n) := Fintype.card_le_of_injective restrict hinj
    _ = n ^ Fintype.card {i : Fin k // i ∉ R} := by simp [ZMod.card]
    _ = n ^ (k - drops τ) := by
        congr 1
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hRcard]

/-- Cardinality upper bound on solutions to two distinct matching traces (for general `k`). -/
private lemma card_valid_inter_le_of_ne_matching {n : ℕ} [NeZero n] {k : ℕ}
    {τ₁ τ₂ : Trace k} (h1 : IsMatchingTrace τ₁) (h2 : IsMatchingTrace τ₂) (hne : τ₁ ≠ τ₂) :
    (Finset.univ.filter (fun v : Fin k → ZMod n => valid τ₁ v ∧ valid τ₂ v)).card ≤ n ^ (drops τ₁ - 1) := by
  obtain ⟨a, c, hac, h2ac, h1ac⟩ := exists_diff_pair_of_ne_matching h1 h2 hne
  have h2d1 : 2 * drops τ₁ = k := drops_of_isMatchingTrace h1
  have hex_rep : ∀ b : Fin (drops τ₁), ∃ x ∈ blockFinset τ₁ b, x ≠ a ∧ x ≠ c := by
    intro b
    have hcb : (blockFinset τ₁ b).card = 2 := h1 b
    by_cases ha : a ∈ blockFinset τ₁ b
    · have hca : c ∉ blockFinset τ₁ b := fun hc =>
        h1ac ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm)
      have hpos : 0 < ((blockFinset τ₁ b).erase a).card := by
        rw [Finset.card_erase_of_mem ha, hcb]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, Finset.mem_of_mem_erase hx, Finset.ne_of_mem_erase hx,
        fun h => hca (h ▸ Finset.mem_of_mem_erase hx)⟩
    · by_cases hc : c ∈ blockFinset τ₁ b
      · have hpos : 0 < ((blockFinset τ₁ b).erase c).card := by
          rw [Finset.card_erase_of_mem hc, hcb]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x, Finset.mem_of_mem_erase hx, fun h => ha (h ▸ Finset.mem_of_mem_erase hx),
          Finset.ne_of_mem_erase hx⟩
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (blockFinset τ₁ b).card)
        exact ⟨x, hx, fun h => ha (h ▸ hx), fun h => hc (h ▸ hx)⟩
  let rep : Fin (drops τ₁) → Fin k := fun b => (hex_rep b).choose
  have hrep_mem : ∀ b, rep b ∈ blockFinset τ₁ b := fun b => (hex_rep b).choose_spec.1
  have hrep_blk : ∀ b, blk τ₁ (rep b) = b := fun b => (Finset.mem_filter.mp (hrep_mem b)).2
  have hrep_nea : ∀ b, rep b ≠ a := fun b => (hex_rep b).choose_spec.2.1
  have hrep_nec : ∀ b, rep b ≠ c := fun b => (hex_rep b).choose_spec.2.2
  have hrep_inj : Function.Injective rep := fun b₁ b₂ h => by
    rw [← hrep_blk b₁, ← hrep_blk b₂, h]
  let R : Finset (Fin k) := Finset.univ.image rep
  have haR : a ∉ R := by
    intro h; rcases Finset.mem_image.mp h with ⟨b, _, hb⟩; exact hrep_nea b hb
  have hcR : c ∉ R := by
    intro h; rcases Finset.mem_image.mp h with ⟨b, _, hb⟩; exact hrep_nec b hb
  let R' : Finset (Fin k) := insert c R
  have hR'card : R'.card = drops τ₁ + 1 := by
    rw [Finset.card_insert_of_notMem hcR, Finset.card_image_of_injective _ hrep_inj,
      Finset.card_univ, Fintype.card_fin]
  have hblk2_eq : blockFinset τ₂ (blk τ₂ a) = {a, c} := by
    have hsub : ({a, c} : Finset (Fin k)) ⊆ blockFinset τ₂ (blk τ₂ a) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [blockFinset]
      · simp [blockFinset, h2ac]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [h2 (blk τ₂ a), Finset.card_pair hac])).symm
  let restrict : {v : Fin k → ZMod n // valid τ₁ v ∧ valid τ₂ v} →
      ({i : Fin k // i ∉ R'} → ZMod n) := fun v i => v.1 i.1
  have hinj : Function.Injective restrict := by
    intro ⟨v₁, hv₁₁, hv₁₂⟩ ⟨v₂, hv₂₁, hv₂₂⟩ h
    have ha_not : a ∉ R' := by simp [R', haR, hac]
    have hva : v₁ a = v₂ a := congrFun h ⟨a, ha_not⟩
    have hvc : v₁ c = v₂ c := by
      have e1 := hv₁₂ (blk τ₂ a)
      have e2 := hv₂₂ (blk τ₂ a)
      rw [hblk2_eq, Finset.sum_pair hac] at e1 e2
      rw [hva] at e1
      exact add_left_cancel (e1.trans e2.symm)
    have hnotR : ∀ i, i ∉ R → v₁ i = v₂ i := by
      intro i hiR
      by_cases hic : i = c
      · rw [hic]; exact hvc
      · exact congrFun h ⟨i, by simp [R', hiR, hic]⟩
    apply Subtype.ext; funext i
    by_cases hiR : i ∈ R
    · rcases Finset.mem_image.mp hiR with ⟨b, _, rfl⟩
      have hm : rep b ∈ blockFinset τ₁ b := hrep_mem b
      have e1 := hv₁₁ b
      have e2 := hv₂₁ b
      rw [← Finset.add_sum_erase _ _ hm] at e1 e2
      have hsum : (∑ x ∈ (blockFinset τ₁ b).erase (rep b), v₁ x) =
          ∑ x ∈ (blockFinset τ₁ b).erase (rep b), v₂ x := by
        refine Finset.sum_congr rfl fun x hx => hnotR x ?_
        intro hxR
        rcases Finset.mem_image.mp hxR with ⟨b', _, rfl⟩
        have hbb : b' = b := (hrep_blk b').symm.trans (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
        subst hbb
        exact Finset.ne_of_mem_erase hx rfl
      rw [hsum] at e1
      exact add_right_cancel (e1.trans e2.symm)
    · exact hnotR i hiR
  calc
    (Finset.univ.filter (fun v : Fin k → ZMod n => valid τ₁ v ∧ valid τ₂ v)).card
      = Fintype.card {v : Fin k → ZMod n // valid τ₁ v ∧ valid τ₂ v} := (Fintype.card_subtype _).symm
    _ ≤ Fintype.card ({i : Fin k // i ∉ R'} → ZMod n) := Fintype.card_le_of_injective restrict hinj
    _ = n ^ Fintype.card {i : Fin k // i ∉ R'} := by simp [ZMod.card]
    _ = n ^ (drops τ₁ - 1) := by
        congr 1
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hR'card]
        omega

/-- Exact number of nonzero solutions for a single matching trace: `(n - 1) ^ (drops τ)`. -/
private lemma card_nonzero_valid_matching {n : ℕ} [NeZero n] {k : ℕ}
    {τ : Trace k} (h : IsMatchingTrace τ) :
    (Finset.univ.filter (fun v : Fin k → ZMod n => (∀ i, v i ≠ 0) ∧ valid τ v)).card =
      (n - 1) ^ (drops τ) := by
  let rep : Fin (drops τ) → Fin k := fun b => (blockFinset_nonempty τ b).choose
  have hrep_mem : ∀ b, rep b ∈ blockFinset τ b := fun b => (blockFinset_nonempty τ b).choose_spec
  have hrep_blk : ∀ b, blk τ (rep b) = b := fun b => (Finset.mem_filter.mp (hrep_mem b)).2
  have hpair_eq : ∀ b, ∃ other, other ≠ rep b ∧ blockFinset τ b = {rep b, other} := by
    intro b
    have hcard : ((blockFinset τ b).erase (rep b)).card = 1 := by
      rw [Finset.card_erase_of_mem (hrep_mem b), h b]
    obtain ⟨o, ho⟩ := Finset.card_eq_one.mp hcard
    have hne : o ≠ rep b := by
      have : o ∈ (blockFinset τ b).erase (rep b) := by rw [ho]; exact Finset.mem_singleton_self o
      exact Finset.ne_of_mem_erase this
    refine ⟨o, hne, ?_⟩
    rw [← Finset.insert_erase (hrep_mem b), ho]
  let eSol : {v : Fin k → ZMod n // (∀ i, v i ≠ 0) ∧ valid τ v} ≃
      (Fin (drops τ) → {x : ZMod n // x ≠ 0}) :=
    { toFun := fun ⟨v, hnz, _⟩ b => ⟨v (rep b), hnz (rep b)⟩
      invFun := fun g =>
        ⟨fun i => if i = rep (blk τ i) then (g (blk τ i)).1 else -(g (blk τ i)).1,
         ⟨fun i => by
            dsimp only
            by_cases hi : i = rep (blk τ i)
            · rw [if_pos hi]; exact (g (blk τ i)).2
            · rw [if_neg hi]; exact neg_ne_zero.mpr (g (blk τ i)).2,
          fun b => by
            obtain ⟨o, hne, heq⟩ := hpair_eq b
            have hob : blk τ o = b := by
              have : o ∈ blockFinset τ b := by rw [heq]; simp
              exact (Finset.mem_filter.mp this).2
            rw [heq, Finset.sum_pair hne.symm]
            rw [hrep_blk b, if_pos rfl, hob, if_neg hne]
            exact add_neg_cancel _⟩⟩
      left_inv := fun ⟨v, _, hv⟩ => by
        apply Subtype.ext; funext i
        dsimp only
        by_cases hi : i = rep (blk τ i)
        · rw [if_pos hi, ← hi]
        · rw [if_neg hi]
          obtain ⟨o, hne, heq⟩ := hpair_eq (blk τ i)
          have him : i ∈ blockFinset τ (blk τ i) := by simp [blockFinset]
          rw [heq, Finset.mem_insert, Finset.mem_singleton] at him
          have hio : i = o := him.resolve_left hi
          have hsum := hv (blk τ i)
          rw [heq, Finset.sum_pair hne.symm, ← hio] at hsum
          exact (eq_neg_of_add_eq_zero_right hsum).symm
      right_inv := fun g => by
        funext b; apply Subtype.ext
        change (if rep b = rep (blk τ (rep b)) then (g (blk τ (rep b))).1 else -(g (blk τ (rep b))).1) = (g b).1
        rw [hrep_blk b, if_pos rfl] }
  rw [← Fintype.card_subtype, Fintype.card_congr eSol]
  have hcard_nz : Fintype.card {x : ZMod n // x ≠ 0} = n - 1 := by
    rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
  simp [hcard_nz]

/-- No nonzero solutions exist if a trace has a singleton block. -/
private lemma card_nonzero_valid_eq_zero_of_singleton {n : ℕ} [NeZero n] {k : ℕ}
    {τ : Trace k} (b : Fin (drops τ)) (hb : (blockFinset τ b).card = 1) :
    ∀ v : Fin k → ZMod n, (∀ i, v i ≠ 0) → ¬ valid τ v := by
  intro v hnz hv
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hb
  have h0 := hv b
  rw [ha, Finset.sum_singleton] at h0
  exact hnz a h0

/-- For fixed `k`, the prefactor `n.choose k * n ^ (2 * k) / (n.descFactorial k) ^ 3 → 1 / k!`. -/
private lemma tendsto_prefactor (k : ℕ) :
    Tendsto (fun n : ℕ => ((n.choose k : ℝ) * (n : ℝ) ^ (2 * k)) / ((n.descFactorial k : ℝ) ^ 3))
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  have hdesc : Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hratio : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop (k + 1)] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        rw [Nat.cast_sub (by omega : k ≤ n)]
        field_simp [hn0]
      have hprod := ih.mul hratio
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      field_simp [hn0]
  have hcube : Tendsto (fun n : ℕ => ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) ^ 2) atTop (𝓝 (1 ^ 2)) :=
    hdesc.pow 2
  rw [one_pow] at hcube
  have hinv : Tendsto (fun n : ℕ => (1 / (k.factorial : ℝ)) / (((n.descFactorial k : ℝ) / (n : ℝ) ^ k) ^ 2))
      atTop (𝓝 ((1 / (k.factorial : ℝ)) / 1)) :=
    tendsto_const_nhds.div hcube one_ne_zero
  rw [div_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hd0 : (n.descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : k ≤ n)).ne'
  have hchoose : (n.choose k : ℝ) = (n.descFactorial k : ℝ) / (k.factorial : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n k
    have h' : (n.descFactorial k : ℝ) = (k.factorial : ℝ) * (n.choose k : ℝ) := by exact_mod_cast h
    field_simp [hk0]; linarith
  rw [hchoose]
  have hpow : (n : ℝ) ^ (2 * k) = ((n : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [hpow]
  field_simp [hn0, hk0, hd0]

/-- Limit of the normalized triple-trace sum for a fixed `k`. -/
private lemma tendsto_triple_term (k : ℕ) (τ₁ τ₂ τ₃ : Trace k) :
    Tendsto (fun n : ℕ =>
      if hn : n = 0 then (0 : ℝ) else
        letI : NeZero n := ⟨hn⟩
        ((-1 : ℝ) ^ (merges τ₁ + merges τ₂ + merges τ₃)) *
          (n : ℝ) ^ (drops τ₁ + drops τ₂ + drops τ₃) / (n : ℝ) ^ (2 * k) *
          ((Finset.univ.filter (fun v : Fin k → ZMod n =>
            (∀ i, v i ≠ 0) ∧ valid τ₁ v ∧ valid τ₂ v ∧ valid τ₃ v)).card : ℝ))
      atTop
      (𝓝 (if IsMatchingTrace τ₁ ∧ τ₁ = τ₂ ∧ τ₂ = τ₃ then (-1 : ℝ) ^ (k / 2) else 0)) := by
  by_cases hdiag : IsMatchingTrace τ₁ ∧ τ₁ = τ₂ ∧ τ₂ = τ₃
  · rw [if_pos hdiag]
    rcases hdiag with ⟨hm1, rfl, rfl⟩
    have h2d : 2 * drops τ₁ = k := drops_of_isMatchingTrace hm1
    have h2m : 2 * merges τ₁ = k := merges_of_isMatchingTrace hm1
    have hdiv : k / 2 = drops τ₁ := by omega
    have hmj : merges τ₁ = drops τ₁ := by omega
    have hsign : (-1 : ℝ) ^ (merges τ₁ + merges τ₁ + merges τ₁) = (-1 : ℝ) ^ (drops τ₁) := by
      rw [hmj, show drops τ₁ + drops τ₁ + drops τ₁ = 2 * drops τ₁ + drops τ₁ by omega, pow_add, pow_mul]
      norm_num
    have hpow_lim : Tendsto (fun n : ℕ => (-1 : ℝ) ^ (drops τ₁) * ((1 : ℝ) - 1 / (n : ℝ)) ^ (drops τ₁)) atTop
        (𝓝 ((-1 : ℝ) ^ (drops τ₁) * (1 - 0) ^ (drops τ₁))) :=
      tendsto_const_nhds.mul
        ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow (drops τ₁))
    rw [sub_zero, one_pow, mul_one, ← hdiv] at hpow_lim
    refine hpow_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    rw [dif_neg hn0]
    let : NeZero n := ⟨hn0⟩
    have hcard : (Finset.univ.filter (fun v : Fin k → ZMod n =>
        (∀ i, v i ≠ 0) ∧ valid τ₁ v ∧ valid τ₁ v ∧ valid τ₁ v)).card = (n - 1) ^ (drops τ₁) := by
      have hfeq : (Finset.univ.filter (fun v : Fin k → ZMod n =>
          (∀ i, v i ≠ 0) ∧ valid τ₁ v ∧ valid τ₁ v ∧ valid τ₁ v)) =
          Finset.univ.filter (fun v : Fin k → ZMod n => (∀ i, v i ≠ 0) ∧ valid τ₁ v) := by
        ext v; simp [and_self]
      rw [hfeq]
      exact card_nonzero_valid_matching hm1
    rw [hcard, hsign]
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [Nat.cast_pow, hsub]
    have hexp1 : drops τ₁ + drops τ₁ + drops τ₁ = 3 * drops τ₁ := by omega
    have hexp2 : 2 * k = 4 * drops τ₁ := by omega
    rw [hexp1, hexp2]
    have hfrac : (1 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hnr]
    rw [hfrac, div_pow]
    have hpow4 : (n : ℝ) ^ (4 * drops τ₁) = (n : ℝ) ^ (3 * drops τ₁) * (n : ℝ) ^ (drops τ₁) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow4, hdiv]
    field_simp [hnr]
  · rw [if_neg hdiag]
    have habs_bound : ∀ n : ℕ, 1 ≤ n →
        |if hn : n = 0 then (0 : ℝ) else
          letI : NeZero n := ⟨hn⟩
          ((-1 : ℝ) ^ (merges τ₁ + merges τ₂ + merges τ₃)) *
            (n : ℝ) ^ (drops τ₁ + drops τ₂ + drops τ₃) / (n : ℝ) ^ (2 * k) *
            ((Finset.univ.filter (fun v : Fin k → ZMod n =>
              (∀ i, v i ≠ 0) ∧ valid τ₁ v ∧ valid τ₂ v ∧ valid τ₃ v)).card : ℝ)| ≤ 1 / (n : ℝ) := by
      intro n hn
      have hn0 : n ≠ 0 := by omega
      rw [dif_neg hn0]
      let : NeZero n := ⟨hn0⟩
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      by_cases hsing : (∃ b, (blockFinset τ₁ b).card = 1) ∨
          (∃ b, (blockFinset τ₂ b).card = 1) ∨ (∃ b, (blockFinset τ₃ b).card = 1)
      · have hcard0 : (Finset.univ.filter (fun v : Fin k → ZMod n =>
            (∀ i, v i ≠ 0) ∧ valid τ₁ v ∧ valid τ₂ v ∧ valid τ₃ v)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ ⟨hnz, hv1, hv2, hv3⟩
          rcases hsing with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩
          · exact card_nonzero_valid_eq_zero_of_singleton b hb v hnz hv1
          · exact card_nonzero_valid_eq_zero_of_singleton b hb v hnz hv2
          · exact card_nonzero_valid_eq_zero_of_singleton b hb v hnz hv3
        rw [hcard0, Nat.cast_zero, mul_zero]
        positivity
      · push Not at hsing
        rcases hsing with ⟨hns1, hns2, hns3⟩
        have hge2 : ∀ (τ : Trace k), (∀ b, (blockFinset τ b).card ≠ 1) →
            (∀ b, 2 ≤ (blockFinset τ b).card) ∧ 2 * drops τ ≤ k := by
          intro τ hns
          have h2 : ∀ b, 2 ≤ (blockFinset τ b).card := by
            intro b
            have hpos := Finset.card_pos.mpr (blockFinset_nonempty τ b)
            have hne1 := hns b
            omega
          refine ⟨h2, ?_⟩
          have hsum := sum_card_blockFinset τ
          have hle := Finset.sum_le_sum (s := Finset.univ) (fun b _ => h2 b)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
          omega
        obtain ⟨hb1, hd1⟩ := hge2 τ₁ hns1
        obtain ⟨hb2, hd2⟩ := hge2 τ₂ hns2
        obtain ⟨hb3, hd3⟩ := hge2 τ₃ hns3
        have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hbound_of_exp : ∀ E : ℕ,
            (Finset.univ.filter (fun v : Fin k → ZMod n =>
              (∀ i, v i ≠ 0) ∧ valid τ₁ v ∧ valid τ₂ v ∧ valid τ₃ v)).card ≤ n ^ E →
            drops τ₁ + drops τ₂ + drops τ₃ + E + 1 ≤ 2 * k →
            (n : ℝ) ^ (drops τ₁ + drops τ₂ + drops τ₃) / (n : ℝ) ^ (2 * k) *
              ((Finset.univ.filter (fun v : Fin k → ZMod n =>
                (∀ i, v i ≠ 0) ∧ valid τ₁ v ∧ valid τ₂ v ∧ valid τ₃ v)).card : ℝ) ≤ 1 / (n : ℝ) := by
          intro E hcardE hexp
          have hcR : ((Finset.univ.filter (fun v : Fin k → ZMod n =>
              (∀ i, v i ≠ 0) ∧ valid τ₁ v ∧ valid τ₂ v ∧ valid τ₃ v)).card : ℝ) ≤ (n : ℝ) ^ E := by
            exact_mod_cast hcardE
          calc
            (n : ℝ) ^ (drops τ₁ + drops τ₂ + drops τ₃) / (n : ℝ) ^ (2 * k) *
                ((Finset.univ.filter _).card : ℝ)
              ≤ (n : ℝ) ^ (drops τ₁ + drops τ₂ + drops τ₃) / (n : ℝ) ^ (2 * k) * (n : ℝ) ^ E := by
                gcongr
            _ = (n : ℝ) ^ (drops τ₁ + drops τ₂ + drops τ₃ + E) / (n : ℝ) ^ (2 * k) := by
                rw [div_mul_eq_mul_div, ← pow_add]
            _ ≤ 1 / (n : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) hnr, one_mul, ← pow_succ]
                exact pow_le_pow_right₀ (by exact_mod_cast hn) hexp
        by_cases hall2 : 2 * drops τ₁ = k ∧ 2 * drops τ₂ = k ∧ 2 * drops τ₃ = k
        · have hm_of_eq : ∀ (τ : Trace k), (∀ b, 2 ≤ (blockFinset τ b).card) →
              2 * drops τ = k → IsMatchingTrace τ := by
            intro τ h2 heq b
            by_contra hne2
            have hgt : 3 ≤ (blockFinset τ b).card := by have := h2 b; omega
            have hsum := sum_card_blockFinset τ
            have hle : ∑ b' ∈ Finset.univ.erase b, 2 ≤ ∑ b' ∈ Finset.univ.erase b, (blockFinset τ b').card :=
              Finset.sum_le_sum fun b' _ => h2 b'
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hsum
            have hdpos : 1 ≤ drops τ := by have := b.isLt; omega
            omega
          have hm1 : IsMatchingTrace τ₁ := hm_of_eq τ₁ hb1 hall2.1
          have hm2 : IsMatchingTrace τ₂ := hm_of_eq τ₂ hb2 hall2.2.1
          have hm3 : IsMatchingTrace τ₃ := hm_of_eq τ₃ hb3 hall2.2.2
          have hne12_or_23 : τ₁ ≠ τ₂ ∨ τ₂ ≠ τ₃ := by
            by_contra h
            push Not at h
            exact hdiag ⟨hm1, h.1, h.2⟩
          have hj1 : 1 ≤ drops τ₁ := by
            by_contra hj0
            have hk0 : k = 0 := by omega
            subst hk0
            exact hdiag ⟨hm1, Subsingleton.elim τ₁ τ₂, Subsingleton.elim τ₂ τ₃⟩
          have hd12 : drops τ₁ = drops τ₂ := by omega
          have hcard_inter : (Finset.univ.filter (fun v : Fin k → ZMod n =>
              (∀ i, v i ≠ 0) ∧ valid τ₁ v ∧ valid τ₂ v ∧ valid τ₃ v)).card ≤ n ^ (drops τ₁ - 1) := by
            rcases hne12_or_23 with hne12 | hne23
            · refine (Finset.card_le_card (t := Finset.univ.filter (fun v : Fin k → ZMod n =>
                valid τ₁ v ∧ valid τ₂ v)) (fun v hv => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                  exact ⟨hv.2.1, hv.2.2.1⟩)).trans ?_
              exact card_valid_inter_le_of_ne_matching hm1 hm2 hne12
            · refine (Finset.card_le_card (t := Finset.univ.filter (fun v : Fin k → ZMod n =>
                valid τ₂ v ∧ valid τ₃ v)) (fun v hv => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                  exact ⟨hv.2.2.1, hv.2.2.2⟩)).trans ?_
              rw [hd12]
              exact card_valid_inter_le_of_ne_matching hm2 hm3 hne23
          exact hbound_of_exp (drops τ₁ - 1) hcard_inter (by omega)
        · have hle1 : (Finset.univ.filter (fun v : Fin k → ZMod n =>
              (∀ i, v i ≠ 0) ∧ valid τ₁ v ∧ valid τ₂ v ∧ valid τ₃ v)).card ≤ n ^ (k - drops τ₁) :=
            (Finset.card_le_card (fun v hv => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              exact hv.2.1)).trans (card_valid_le τ₁)
          have hle2 : (Finset.univ.filter (fun v : Fin k → ZMod n =>
              (∀ i, v i ≠ 0) ∧ valid τ₁ v ∧ valid τ₂ v ∧ valid τ₃ v)).card ≤ n ^ (k - drops τ₂) :=
            (Finset.card_le_card (fun v hv => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              exact hv.2.2.1)).trans (card_valid_le τ₂)
          by_cases h23 : drops τ₂ + drops τ₃ < k
          · exact hbound_of_exp (k - drops τ₁) hle1 (by omega)
          · exact hbound_of_exp (k - drops τ₂) hle2 (by omega)
    have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun n : ℕ => -((1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using hzero.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hzero ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact neg_le_of_abs_le (habs_bound n hn)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact le_of_abs_le (habs_bound n hn)

/-- For fixed `k`, the normalized `k`-support contribution converges to `(-1/2)^(k/2)/(k/2)!` (if `k` even) or `0` (if `k` odd). -/
private lemma tendsto_fixed_k (k : ℕ) :
    Tendsto (fun n : ℕ =>
      if hn : n = 0 then (0 : ℝ) else
        letI : NeZero n := ⟨hn⟩
        ((n.choose k : ℝ) / ((n.descFactorial k : ℝ) ^ 3)) *
          ∑ v ∈ Finset.univ.filter (fun v : Fin k → ZMod n => ∀ i, v i ≠ 0),
            ((injSumInt n k v : ℝ) ^ 3))
      atTop
      (𝓝 (if k % 2 = 0 then (-(1 / 2) : ℝ) ^ (k / 2) / ((k / 2).factorial : ℝ) else 0)) := by
  have hsum_lim : Tendsto (fun n : ℕ =>
      ∑ t : Trace k × Trace k × Trace k,
        if hn : n = 0 then (0 : ℝ) else
          letI : NeZero n := ⟨hn⟩
          ((-1 : ℝ) ^ (merges t.1 + merges t.2.1 + merges t.2.2)) *
            (n : ℝ) ^ (drops t.1 + drops t.2.1 + drops t.2.2) / (n : ℝ) ^ (2 * k) *
            ((Finset.univ.filter (fun v : Fin k → ZMod n =>
              (∀ i, v i ≠ 0) ∧ valid t.1 v ∧ valid t.2.1 v ∧ valid t.2.2 v)).card : ℝ))
      atTop
      (𝓝 (∑ t : Trace k × Trace k × Trace k,
        if IsMatchingTrace t.1 ∧ t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (-1 : ℝ) ^ (k / 2) else 0)) :=
    tendsto_finsetSum Finset.univ fun t _ => tendsto_triple_term k t.1 t.2.1 t.2.2
  have hprod_lim := (tendsto_prefactor k).mul hsum_lim
  have hlim_eq : (1 / (k.factorial : ℝ)) *
      (∑ t : Trace k × Trace k × Trace k,
        if IsMatchingTrace t.1 ∧ t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (-1 : ℝ) ^ (k / 2) else 0) =
      if k % 2 = 0 then (-(1 / 2) : ℝ) ^ (k / 2) / ((k / 2).factorial : ℝ) else 0 := by
    have hdiag_sum :
        (∑ t : Trace k × Trace k × Trace k,
          if IsMatchingTrace t.1 ∧ t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (-1 : ℝ) ^ (k / 2) else 0) =
        ((Finset.univ.filter (@IsMatchingTrace k)).card : ℝ) * (-1 : ℝ) ^ (k / 2) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hinner : ∀ τ₁ : Trace k,
          (∑ τ₂ : Trace k, ∑ τ₃ : Trace k,
            if IsMatchingTrace τ₁ ∧ τ₁ = τ₂ ∧ τ₂ = τ₃ then (-1 : ℝ) ^ (k / 2) else 0) =
          if IsMatchingTrace τ₁ then (-1 : ℝ) ^ (k / 2) else 0 := by
        intro τ₁
        by_cases h1 : IsMatchingTrace τ₁
        · rw [if_pos h1]
          rw [Finset.sum_eq_single τ₁]
          · rw [Finset.sum_eq_single τ₁]
            · simp [h1]
            · intro τ₃ _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro τ₂ _ hne
            refine Finset.sum_eq_zero fun τ₃ _ => ?_
            simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg h1]
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h1]
      simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hdiag_sum]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hkj : j + j = 2 * j := by omega
      rw [hkj]
      have hev : (2 * j) % 2 = 0 := by omega
      have hdiv : (2 * j) / 2 = j := by omega
      rw [if_pos hev, hdiv, card_matchingTraces j]
      have hdf : (doubleFact j : ℝ) * ((2 : ℝ) ^ j * (j.factorial : ℝ)) = ((2 * j).factorial : ℝ) := by
        exact_mod_cast doubleFact_mul_eq_factorial j
      have hj0 : (j.factorial : ℝ) ≠ 0 := by positivity
      have h20 : (2 : ℝ) ^ j ≠ 0 := by positivity
      have hdf0 : (doubleFact j : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hdf
        exact (by positivity : ((2 * j).factorial : ℝ) ≠ 0) hdf.symm
      have hneg2 : (-(1 / 2) : ℝ) ^ j = (-1 : ℝ) ^ j / (2 : ℝ) ^ j := by
        rw [show (-(1 / 2) : ℝ) = (-1 : ℝ) / 2 by ring, div_pow]
      rw [hneg2, ← hdf]
      field_simp [hj0, h20, hdf0]
    · have hodd : ¬ (2 * j + 1) % 2 = 0 := by omega
      rw [if_neg hodd]
      have hcard0 : (Finset.univ.filter (@IsMatchingTrace (2 * j + 1))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro τ _ h
        have := drops_of_isMatchingTrace h
        omega
      rw [hcard0]; simp
  rw [hlim_eq] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  simp_rw [dif_neg hn0]
  let : NeZero n := ⟨hn0⟩
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hexpand :
      (∑ v ∈ Finset.univ.filter (fun v : Fin k → ZMod n => ∀ i, v i ≠ 0), ((injSumInt n k v : ℝ) ^ 3)) /
        (n : ℝ) ^ (2 * k) =
      ∑ t : Trace k × Trace k × Trace k,
        ((-1 : ℝ) ^ (merges t.1 + merges t.2.1 + merges t.2.2)) *
          (n : ℝ) ^ (drops t.1 + drops t.2.1 + drops t.2.2) / (n : ℝ) ^ (2 * k) *
          ((Finset.univ.filter (fun v : Fin k → ZMod n =>
            (∀ i, v i ≠ 0) ∧ valid t.1 v ∧ valid t.2.1 v ∧ valid t.2.2 v)).card : ℝ) := by
    have hterm_v : ∀ v : Fin k → ZMod n,
        ((injSumInt n k v : ℝ) ^ 3) =
        ∑ t : Trace k × Trace k × Trace k,
          if valid t.1 v ∧ valid t.2.1 v ∧ valid t.2.2 v then
            ((-1 : ℝ) ^ (merges t.1 + merges t.2.1 + merges t.2.2)) *
              (n : ℝ) ^ (drops t.1 + drops t.2.1 + drops t.2.2)
          else 0 := by
      intro v
      let f : Trace k → ℝ := fun τ => if valid τ v then (-1 : ℝ) ^ merges τ * (n : ℝ) ^ drops τ else 0
      have hcast : (injSumInt n k v : ℝ) = ∑ τ : Trace k, f τ := by
        unfold injSumInt; push_cast; rfl
      rw [hcast, show (∑ τ : Trace k, f τ) ^ 3 =
        (∑ τ₁ : Trace k, f τ₁) * ((∑ τ₂ : Trace k, f τ₂) * (∑ τ₃ : Trace k, f τ₃)) by ring]
      rw [Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ₃ _ => ?_
      dsimp only [f]
      by_cases h1 : valid τ₁ v <;> by_cases h2 : valid τ₂ v <;> by_cases h3 : valid τ₃ v
      · simp only [h1, h2, h3, and_self, ite_true, pow_add]
        ring
      all_goals simp [h1, h2, h3]
    simp_rw [hterm_v]
    rw [Finset.sum_div]
    simp_rw [Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_div]
    have hfeq : (Finset.univ.filter (fun v : Fin k → ZMod n => ∀ i, v i ≠ 0)).filter
        (fun v => valid t.1 v ∧ valid t.2.1 v ∧ valid t.2.2 v) =
        Finset.univ.filter (fun v : Fin k → ZMod n =>
          (∀ i, v i ≠ 0) ∧ valid t.1 v ∧ valid t.2.1 v ∧ valid t.2.2 v) := by
      ext v; simp
    have hfilt : (∑ v ∈ Finset.univ.filter (fun v : Fin k → ZMod n => ∀ i, v i ≠ 0),
        if valid t.1 v ∧ valid t.2.1 v ∧ valid t.2.2 v then
          ((-1 : ℝ) ^ (merges t.1 + merges t.2.1 + merges t.2.2)) *
            (n : ℝ) ^ (drops t.1 + drops t.2.1 + drops t.2.2)
        else 0) =
        ((Finset.univ.filter (fun v : Fin k → ZMod n =>
          (∀ i, v i ≠ 0) ∧ valid t.1 v ∧ valid t.2.1 v ∧ valid t.2.2 v)).card : ℝ) *
        (((-1 : ℝ) ^ (merges t.1 + merges t.2.1 + merges t.2.2)) *
          (n : ℝ) ^ (drops t.1 + drops t.2.1 + drops t.2.2)) := by
      rw [← Finset.sum_filter, hfeq, Finset.sum_const, nsmul_eq_mul]
    rw [hfilt]
    ring
  rw [← hexpand]
  field_simp [hnr]

/-- Exact collapse of the major-arc sum for odd `n > 4 * M`. -/
private lemma major_arc_collapse {n M : ℕ} [NeZero n] (hodd : Odd n) (hn : 4 * M < n) :
    (∑ ξ : Fin n → ZMod n,
      if ∃ a : ZMod n, (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M then
        (coeff n ξ ^ 2 * coeff n (-ξ)).re / (n.factorial : ℝ) ^ 3
      else 0) / (n : ℝ) =
    ∑ k ∈ Finset.range (2 * M + 1),
      ((n.choose k : ℝ) / ((n.descFactorial k : ℝ) ^ 3)) *
        ∑ v ∈ Finset.univ.filter (fun v : Fin k → ZMod n => ∀ i, v i ≠ 0),
          ((injSumInt n k v : ℝ) ^ 3) := by
  classical
  let A := {ξ : Fin n → ZMod n // ∃ a : ZMod n, (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M}
  let B := ZMod n × {η : Fin n → ZMod n // (Finset.univ.filter fun i => η i ≠ 0).card ≤ 2 * M}
  let eAB : B ≃ A :=
    { toFun := fun ⟨a, ⟨η, hη⟩⟩ =>
        ⟨fun i => a + η i, ⟨a, by
          convert hη using 2; ext i; simp⟩⟩
      invFun := fun ⟨ξ, hξ⟩ =>
        ⟨hξ.choose, ⟨fun i => ξ i - hξ.choose, by
          convert hξ.choose_spec using 2; ext i; simp [sub_eq_zero]⟩⟩
      left_inv := fun ⟨a, ⟨η, hη⟩⟩ => by
        let hEx : ∃ a' : ZMod n, (Finset.univ.filter fun i => a + η i ≠ a').card ≤ 2 * M :=
          ⟨a, by convert hη using 2; ext i; simp⟩
        have huniq : hEx.choose = a :=
          unique_shift hn (fun i => a + η i) hEx.choose_spec (by convert hη using 2; ext i; simp)
        apply Prod.ext
        · exact huniq
        · apply Subtype.ext; funext i; simp [huniq]
      right_inv := fun ⟨ξ, _⟩ => by
        apply Subtype.ext; funext i; simp }
  have hstep1 :
      (∑ ξ : Fin n → ZMod n,
        if ∃ a : ZMod n, (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M then
          (coeff n ξ ^ 2 * coeff n (-ξ)).re / (n.factorial : ℝ) ^ 3
        else 0) / (n : ℝ) =
      ∑ η : {η : Fin n → ZMod n // (Finset.univ.filter fun i => η i ≠ 0).card ≤ 2 * M},
        (coeff n η.1 ^ 2 * coeff n (-η.1)).re / (n.factorial : ℝ) ^ 3 := by
    rw [← Finset.sum_filter]
    have hsub1 : (∑ ξ ∈ Finset.univ.filter (fun ξ : Fin n → ZMod n =>
        ∃ a : ZMod n, (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M),
        (coeff n ξ ^ 2 * coeff n (-ξ)).re / (n.factorial : ℝ) ^ 3) =
        ∑ ξ : A, (coeff n ξ.1 ^ 2 * coeff n (-ξ.1)).re / (n.factorial : ℝ) ^ 3 :=
      Finset.sum_subtype (Finset.univ.filter (fun ξ : Fin n → ZMod n =>
        ∃ a : ZMod n, (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M))
        (p := fun ξ : Fin n → ZMod n => ∃ a : ZMod n, (Finset.univ.filter fun i => ξ i ≠ a).card ≤ 2 * M)
        (fun _ => by simp)
        (fun ξ => (coeff n ξ ^ 2 * coeff n (-ξ)).re / (n.factorial : ℝ) ^ 3)
    rw [hsub1]
    rw [Fintype.sum_equiv eAB.symm _ (fun b =>
      (coeff n b.2.1 ^ 2 * coeff n (-b.2.1)).re / (n.factorial : ℝ) ^ 3)]
    · rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
      field_simp [hnr]
    · intro x
      have hx : x.1 = fun i => (eAB.symm x).1 + (eAB.symm x).2.1 i := by
        have := congrArg Subtype.val (eAB.apply_symm_apply x)
        exact this.symm
      have hneg : -x.1 = fun i => -(eAB.symm x).1 + (-(eAB.symm x).2.1) i := by
        funext i; rw [Pi.neg_apply, Pi.neg_apply, hx]; ring
      rw [hx, coeff_add_const hodd, ← hx, hneg, coeff_add_const hodd]
  rw [hstep1]
  have hsub2 : (∑ η : {η : Fin n → ZMod n // (Finset.univ.filter fun i => η i ≠ 0).card ≤ 2 * M},
      (coeff n η.1 ^ 2 * coeff n (-η.1)).re / (n.factorial : ℝ) ^ 3) =
      ∑ η ∈ Finset.univ.filter (fun η : Fin n → ZMod n => (Finset.univ.filter fun i => η i ≠ 0).card ≤ 2 * M),
        (coeff n η ^ 2 * coeff n (-η)).re / (n.factorial : ℝ) ^ 3 :=
    (Finset.sum_subtype (Finset.univ.filter (fun η : Fin n → ZMod n => (Finset.univ.filter fun i => η i ≠ 0).card ≤ 2 * M))
      (p := fun η : Fin n → ZMod n => (Finset.univ.filter fun i => η i ≠ 0).card ≤ 2 * M)
      (fun _ => by simp)
      (fun η => (coeff n η ^ 2 * coeff n (-η)).re / (n.factorial : ℝ) ^ 3)).symm
  rw [hsub2]
  let supp (η : Fin n → ZMod n) : Finset (Fin n) := Finset.univ.filter fun i => η i ≠ 0
  have hgroup :
      (∑ η ∈ Finset.univ.filter (fun η : Fin n → ZMod n => (supp η).card ≤ 2 * M),
        (coeff n η ^ 2 * coeff n (-η)).re / (n.factorial : ℝ) ^ 3) =
      ∑ k ∈ Finset.range (2 * M + 1),
        ∑ S ∈ Finset.univ.powersetCard k,
          ∑ η ∈ Finset.univ.filter (fun η : Fin n → ZMod n => supp η = S),
            (coeff n η ^ 2 * coeff n (-η)).re / (n.factorial : ℝ) ^ 3 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun η => (supp η).card)
      (t := Finset.range (2 * M + 1)) (fun η hη => by
        rw [Finset.mem_range]; have := (Finset.mem_filter.mp hη).2; omega)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := supp) (t := Finset.univ.powersetCard k)
      (fun η hη => by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hη).2⟩)]
    refine Finset.sum_congr rfl fun S hS => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext η
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.mem_range] at hk
    constructor
    · rintro ⟨⟨_, _⟩, rfl⟩; rfl
    · rintro rfl; exact ⟨⟨by omega, hS.2⟩, rfl⟩
  rw [hgroup]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by rw [Finset.mem_range] at hk; omega
  have hS_const : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∑ η ∈ Finset.univ.filter (fun η : Fin n → ZMod n => supp η = S),
        (coeff n η ^ 2 * coeff n (-η)).re / (n.factorial : ℝ) ^ 3) =
      (1 / ((n.descFactorial k : ℝ) ^ 3)) *
        ∑ v ∈ Finset.univ.filter (fun v : Fin k → ZMod n => ∀ i, v i ≠ 0),
          ((injSumInt n k v : ℝ) ^ 3) := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    let eη : {η : Fin n → ZMod n // supp η = S} ≃ {v : Fin k → ZMod n // ∀ i, v i ≠ 0} :=
      { toFun := fun ⟨η, hη⟩ => ⟨fun i => η (e i).1, fun i => by
          have : (e i).1 ∈ supp η := by rw [hη]; exact (e i).2
          exact (Finset.mem_filter.mp this).2⟩
        invFun := fun ⟨v, hv⟩ =>
          ⟨fun j => if hj : j ∈ S then v (e.symm ⟨j, hj⟩) else 0, by
            ext j
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hj : j ∈ S
            · simp [hj, hv]
            · simp [hj]⟩
        left_inv := fun ⟨η, hη⟩ => by
          apply Subtype.ext; funext j
          by_cases hj : j ∈ S
          · simp [hj]
          · simp only [hj, dite_false]
            have : j ∉ supp η := by rw [hη]; exact hj
            exact (by simpa [supp] using this : η j = 0).symm
        right_inv := fun ⟨v, _⟩ => by
          apply Subtype.ext; funext i
          simp [(e i).2] }
    have hsub3 : (∑ η ∈ Finset.univ.filter (fun η : Fin n → ZMod n => supp η = S),
        (coeff n η ^ 2 * coeff n (-η)).re / (n.factorial : ℝ) ^ 3) =
        ∑ η : {η : Fin n → ZMod n // supp η = S},
          (coeff n η.1 ^ 2 * coeff n (-η.1)).re / (n.factorial : ℝ) ^ 3 :=
      Finset.sum_subtype (Finset.univ.filter (fun η : Fin n → ZMod n => supp η = S))
        (p := fun η : Fin n → ZMod n => supp η = S)
        (fun _ => by simp)
        (fun η => (coeff n η ^ 2 * coeff n (-η)).re / (n.factorial : ℝ) ^ 3)
    rw [hsub3]
    rw [Fintype.sum_equiv eη _ (fun v => (1 / ((n.descFactorial k : ℝ) ^ 3)) * ((injSumInt n k v.1 : ℝ) ^ 3))]
    · rw [← Finset.mul_sum]
      congr 1
      exact (Finset.sum_subtype (Finset.univ.filter (fun v : Fin k → ZMod n => ∀ i, v i ≠ 0))
        (p := fun v : Fin k → ZMod n => ∀ i, v i ≠ 0)
        (fun _ => by simp)
        (fun v => ((injSumInt n k v : ℝ) ^ 3))).symm
    · intro ⟨η, hη⟩
      have hsupp : ∀ i, i ∉ S → η i = 0 := fun i hi => by
        have : i ∉ supp η := by rw [hη]; exact hi
        simpa [supp] using this
      have hsupp_neg : ∀ i, i ∉ S → (-η) i = 0 := fun i hi => by
        simp [hsupp i hi]
      have hc1 := coeff_eq_factorial_mul_injSum k S hScard e η hsupp
      have hc2 := coeff_eq_factorial_mul_injSum k S hScard e (-η) hsupp_neg
      have hv_pos : (fun i => η (e i).1) = (eη ⟨η, hη⟩).1 := rfl
      have hv_neg : (fun i => (-η) (e i).1) = -(eη ⟨η, hη⟩).1 := rfl
      rw [hv_pos, injSum_eq_int] at hc1
      rw [hv_neg, injSum_eq_int, injSumInt_neg] at hc2
      change (coeff n η ^ 2 * coeff n (-η)).re / (n.factorial : ℝ) ^ 3 = _
      rw [hc1, hc2]
      set z : ℝ := ((n - k).factorial : ℝ) * (injSumInt n k (eη ⟨η, hη⟩).1 : ℝ)
      have hzC : (((n - k).factorial : ℂ) * (injSumInt n k (eη ⟨η, hη⟩).1 : ℂ)) = (z : ℂ) := by
        simp [z]
      rw [hzC]
      have hre : ((z : ℂ) ^ 2 * (z : ℂ)).re = z ^ 3 := by
        rw [show (z : ℂ) ^ 2 * (z : ℂ) = ((z ^ 3 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      rw [hre]
      dsimp only [z]
      have hfac : (n.factorial : ℝ) = ((n - k).factorial : ℝ) * (n.descFactorial k : ℝ) := by
        exact_mod_cast (Nat.factorial_mul_descFactorial hkn).symm
      have hnk0 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
      have hd0 : (n.descFactorial k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_pos.mpr hkn).ne'
      rw [hfac, mul_pow, mul_pow]
      field_simp [hnk0, hd0]
  rw [Finset.sum_congr rfl hS_const, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end OMA.Proof_LatinSquare_growthRateZn_R1_H1_R2_H1

theorem OMA.solution : OMA.R_LatinSquare_growthRateZn_R1_H1_R2.H1 := by
  open Filter Finset in
  open scoped BigOperators Topology in
  open OMA.Proof_LatinSquare_growthRateZn_R1_H1_R2_H1 in
  intro M
  have hsum : Tendsto (fun n : ℕ =>
      ∑ k ∈ Finset.range (2 * M + 1),
        if hn : n = 0 then (0 : ℝ) else
          letI : NeZero n := ⟨hn⟩
          ((n.choose k : ℝ) / ((n.descFactorial k : ℝ) ^ 3)) *
            ∑ v ∈ Finset.univ.filter (fun v : Fin k → ZMod n => ∀ i, v i ≠ 0),
              ((injSumInt n k v : ℝ) ^ 3))
      atTop
      (𝓝 (∑ k ∈ Finset.range (2 * M + 1),
        if k % 2 = 0 then (-(1 / 2) : ℝ) ^ (k / 2) / ((k / 2).factorial : ℝ) else 0)) :=
    tendsto_finsetSum _ fun k _ => tendsto_fixed_k k
  have hlim_eq :
      (∑ k ∈ Finset.range (2 * M + 1),
        if k % 2 = 0 then (-(1 / 2) : ℝ) ^ (k / 2) / ((k / 2).factorial : ℝ) else 0) =
      ∑ j ∈ Finset.range (M + 1), (-(1 / 2) : ℝ) ^ j / (j.factorial : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_filter] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro k _; rfl
  rw [hlim_eq] at hsum
  have hsum_odd := hsum.mono_left (inf_le_left : atTop ⊓ principal {n : ℕ | Odd n} ≤ atTop)
  have hgt : ∀ᶠ n : ℕ in atTop ⊓ principal {n : ℕ | Odd n}, 4 * M < n :=
    (inf_le_left : atTop ⊓ principal {n : ℕ | Odd n} ≤ atTop) (eventually_gt_atTop (4 * M))
  refine hsum_odd.congr' ?_
  filter_upwards [eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h), hgt] with n hodd hn
  have hn0 : n ≠ 0 := by omega
  let : NeZero n := ⟨hn0⟩
  simp only [dif_neg hn0]
  exact (major_arc_collapse hodd hn).symm
