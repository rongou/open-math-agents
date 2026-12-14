import OMAStatements.S_arxiv_2605_18116
import Mathlib

-- Reduction arxiv-2605.18116.R1 of Weakly Noetherian Lie Algebra and the Sierra-Walton Conjecture
-- Credit: @minimumnz
-- Following Amayo-Stewart (1974) and Olivier Mathieu (arXiv:2605.18116, Sections 3.1-3.3 and Lemma 44):
-- 1. Unconditional universe descent from (Type u, Type v) to (Type 0, Type 0) via an N-indexed
--    countable Lowenheim-Skolem closure over MonoidAlgebra K (FreeMonoid L) and Shrink.{0}.
-- 2. Unconditional proofs of UEA surjectivity on Lie quotients, Sierra-Walton for all abelian
--    Lie algebras via upper-triangular endomorphisms of K x A, finite-dimensionality of solvable
--    Lie algebras (Mathieu Lemma 9(e)), ACC on Lie ideals, and Mathieu Lemma 44 reducing the
--    conjecture to Type-0 non-solvable just-infinite Lie algebras.

namespace OMA.R_arxiv_2605_18116_R1

def H1 : Prop :=
  (∀ (K : Type) (L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L],
    Function.Injective (UniversalEnvelopingAlgebra.ι K (L := L))) ∧
  (∀ (K : Type) (L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L],
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) →
    ∀ (H : LieSubalgebra K L), IsNoetherianRing (UniversalEnvelopingAlgebra K H))

def H2 : Prop :=
  ∀ (K : Type) (L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L],
    ¬ LieAlgebra.IsSolvable L →
    (∀ (I : LieIdeal K L), I ≠ ⊥ → Module.Finite K (L ⧸ I)) →
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) →
    Module.Finite K L

lemma countable_finsupp (α β : Type*) [Countable α] [Countable β] [Zero β] :
    Countable (α →₀ β) := by
  classical
  have : Countable (Finset (α × β)) := inferInstance
  let f : (α →₀ β) → Finset (α × β) := fun g => g.support.image (fun a => (a, g a))
  have hf : Function.Injective f := by
    intro g₁ g₂ h
    ext a
    by_cases ha : a ∈ g₁.support
    · have hmem : (a, g₁ a) ∈ f g₁ := Finset.mem_image_of_mem _ ha
      rw [h] at hmem
      rcases Finset.mem_image.mp hmem with ⟨a', _, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, hval⟩
      exact hval.symm
    · simp only [Finsupp.mem_support_iff, not_not] at ha
      by_cases ha2 : a ∈ g₂.support
      · have hmem : (a, g₂ a) ∈ f g₂ := Finset.mem_image_of_mem _ ha2
        rw [← h] at hmem
        rcases Finset.mem_image.mp hmem with ⟨a', ha', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, _⟩
        exact False.elim (Finsupp.mem_support_iff.mp ha' ha)
      · simp only [Finsupp.mem_support_iff, not_not] at ha2
        rw [ha, ha2]
  exact hf.countable

lemma countable_monoidAlgebra (R G : Type*) [Semiring R] [Countable R] [Countable G] :
    Countable (MonoidAlgebra R G) := by
  haveI : Countable (G →₀ R) := countable_finsupp G R
  exact Function.Injective.countable (f := MonoidAlgebra.coeff)
    (fun x y h => by cases x; cases y; cases h; rfl)

lemma countable_freeMonoid (α : Type*) [Countable α] : Countable (FreeMonoid α) :=
  FreeMonoid.toList.injective.countable

lemma countable_subfield_closure {K : Type*} [Field K] (S : Set K) (hS : S.Countable) :
    (Subfield.closure S : Set K).Countable := by
  classical
  let step : Set K → Set K := fun X =>
    X ∪ {0, 1} ∪ (fun p : K × K => p.1 + p.2) '' (X ×ˢ X) ∪
      (fun p : K × K => p.1 * p.2) '' (X ×ˢ X) ∪
      (fun x : K => -x) '' X ∪ (fun x : K => x⁻¹) '' X
  have hstep_cnt : ∀ X : Set K, X.Countable → (step X).Countable := by
    intro X hX
    refine ((((hX.union (by simp)).union ((hX.prod hX).image _)).union
      ((hX.prod hX).image _)).union (hX.image _)).union (hX.image _)
  let U : Set K := ⋃ n : ℕ, step^[n] S
  have hU_cnt : U.Countable := Set.countable_iUnion fun n => by
    induction n with
    | zero => simpa using hS
    | succ n ih => simpa [Function.iterate_succ_apply'] using hstep_cnt _ ih
  have hmono : ∀ n : ℕ, step^[n] S ⊆ step^[n + 1] S := by
    intro n x hx
    rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hmono_le : ∀ {m n : ℕ}, m ≤ n → step^[m] S ⊆ step^[n] S := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  let Ufield : Subfield K :=
    { carrier := U
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inl (Or.inr ⟨(a, b), ⟨hmono_le (le_max_left m n) ha,
          hmono_le (le_max_right m n) hb⟩, rfl⟩))
      one_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, b), ⟨hmono_le (le_max_left m n) ha,
          hmono_le (le_max_right m n) hb⟩, rfl⟩)))
      zero_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))⟩
      neg_mem' := fun {a} ha => by
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
      inv_mem' := fun {a} ha => by
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inr ⟨a, ha, rfl⟩ }
  have hle : Subfield.closure S ≤ Ufield :=
    Subfield.closure_le.mpr (fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩)
  exact hU_cnt.mono hle

lemma countable_lieSpan {R L : Type*} [CommRing R] [Countable R] [LieRing L] [LieAlgebra R L]
    (T : Set L) (hT : T.Countable) :
    (LieSubalgebra.lieSpan R L T : Set L).Countable := by
  classical
  let step : Set L → Set L := fun X =>
    X ∪ {0} ∪ (fun p : L × L => p.1 + p.2) '' (X ×ˢ X) ∪
      (fun p : R × L => p.1 • p.2) '' ((Set.univ : Set R) ×ˢ X) ∪
      (fun p : L × L => ⁅p.1, p.2⁆) '' (X ×ˢ X)
  have hR : (Set.univ : Set R).Countable := Set.countable_univ
  have hstep_cnt : ∀ X : Set L, X.Countable → (step X).Countable := by
    intro X hX
    refine (((hX.union (by simp)).union ((hX.prod hX).image _)).union
      ((hR.prod hX).image _)).union ((hX.prod hX).image _)
  let U : Set L := ⋃ n : ℕ, step^[n] T
  have hU_cnt : U.Countable := Set.countable_iUnion fun n => by
    induction n with
    | zero => simpa using hT
    | succ n ih => simpa [Function.iterate_succ_apply'] using hstep_cnt _ ih
  have hmono : ∀ n : ℕ, step^[n] T ⊆ step^[n + 1] T := by
    intro n x hx
    rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hmono_le : ∀ {m n : ℕ}, m ≤ n → step^[m] T ⊆ step^[n] T := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  let Usub : LieSubalgebra R L :=
    { carrier := U
      add_mem' := fun {a b} ha hb => by
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inl (Or.inr ⟨(a, b), ⟨hmono_le (le_max_left m n) ha,
          hmono_le (le_max_right m n) hb⟩, rfl⟩))
      zero_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inr rfl)))⟩
      smul_mem' := fun c {a} ha => by
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inr ⟨(c, a), ⟨Set.mem_univ c, ha⟩, rfl⟩)
      lie_mem' := fun {a b} ha hb => by
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inr ⟨(a, b), ⟨hmono_le (le_max_left m n) ha,
          hmono_le (le_max_right m n) hb⟩, rfl⟩ }
  have hle : LieSubalgebra.lieSpan R L T ≤ Usub :=
    LieSubalgebra.lieSpan_le.mpr (fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩)
  exact hU_cnt.mono hle

lemma list_sum_neg {α : Type*} [AddCommGroup α] (l : List α) :
    (l.map fun x => -x).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons h tl ih => simp [ih, add_comm]

lemma list_mul_sum {α : Type*} [NonUnitalNonAssocSemiring α] (u : α) (l : List α) :
    (l.map fun x => u * x).sum = u * l.sum := by
  induction l with
  | nil => simp
  | cons h tl ih => simp [mul_add, ih]

lemma list_sum_mul {α : Type*} [NonUnitalNonAssocSemiring α] (l : List α) (v : α) :
    (l.map fun x => x * v).sum = l.sum * v := by
  induction l with
  | nil => simp
  | cons h tl ih => simp [add_mul, ih]

lemma exists_monoidAlgebra_presentation (R : Type*) (L : Type*)
    [CommRing R] [LieRing L] [LieAlgebra R L] :
    ∃ ψ : MonoidAlgebra R (FreeMonoid L) →ₐ[R] UniversalEnvelopingAlgebra R L,
      Function.Surjective ψ ∧
      (∀ x : L, ψ (MonoidAlgebra.of R (FreeMonoid L) (FreeMonoid.of x)) =
        UniversalEnvelopingAlgebra.ι R x) ∧
      (∀ z : MonoidAlgebra R (FreeMonoid L), ψ z = 0 ↔
        ∃ (la : List (MonoidAlgebra R (FreeMonoid L) × L × L × MonoidAlgebra R (FreeMonoid L)))
          (ls : List (MonoidAlgebra R (FreeMonoid L) × R × L × MonoidAlgebra R (FreeMonoid L)))
          (ll : List (MonoidAlgebra R (FreeMonoid L) × L × L × MonoidAlgebra R (FreeMonoid L))),
          z = (la.map fun t => t.1 *
                (MonoidAlgebra.of R _ (FreeMonoid.of (t.2.1 + t.2.2.1)) -
                  MonoidAlgebra.of R _ (FreeMonoid.of t.2.1) -
                  MonoidAlgebra.of R _ (FreeMonoid.of t.2.2.1)) * t.2.2.2).sum +
              (ls.map fun t => t.1 *
                (MonoidAlgebra.of R _ (FreeMonoid.of (t.2.1 • t.2.2.1)) -
                  t.2.1 • MonoidAlgebra.of R _ (FreeMonoid.of t.2.2.1)) * t.2.2.2).sum +
              (ll.map fun t => t.1 *
                (MonoidAlgebra.of R _ (FreeMonoid.of ⁅t.2.1, t.2.2.1⁆) -
                  (MonoidAlgebra.of R _ (FreeMonoid.of t.2.1) *
                    MonoidAlgebra.of R _ (FreeMonoid.of t.2.2.1) -
                   MonoidAlgebra.of R _ (FreeMonoid.of t.2.2.1) *
                    MonoidAlgebra.of R _ (FreeMonoid.of t.2.1))) * t.2.2.2).sum) := by
  let W := MonoidAlgebra R (FreeMonoid L)
  let e : L → W := fun x => MonoidAlgebra.of R (FreeMonoid L) (FreeMonoid.of x)
  let ψ : W →ₐ[R] UniversalEnvelopingAlgebra R L :=
    MonoidAlgebra.lift R (UniversalEnvelopingAlgebra R L) (FreeMonoid L)
      (FreeMonoid.lift (UniversalEnvelopingAlgebra.ι R))
  have hψe : ∀ x : L, ψ (e x) = UniversalEnvelopingAlgebra.ι R x := by
    intro x
    change MonoidAlgebra.lift R (UniversalEnvelopingAlgebra R L) (FreeMonoid L)
      (FreeMonoid.lift (UniversalEnvelopingAlgebra.ι R))
      (MonoidAlgebra.of R (FreeMonoid L) (FreeMonoid.of x)) = _
    rw [MonoidAlgebra.lift_of, FreeMonoid.lift_eval_of]
  have hsurj : Function.Surjective ψ := by
    suffices htop : ψ.range = ⊤ by
      intro y
      have hy : y ∈ ψ.range := by rw [htop]; trivial
      rcases hy with ⟨w, rfl⟩
      exact ⟨w, rfl⟩
    letI : LieRing ψ.range := LieRing.ofAssociativeRing
    letI : LieAlgebra R ψ.range := LieAlgebra.ofAssociativeAlgebra
    letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
    letI : LieAlgebra R (UniversalEnvelopingAlgebra R L) := LieAlgebra.ofAssociativeAlgebra
    let g : L →ₗ⁅R⁆ ψ.range :=
      { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι R x, ⟨e x, hψe x⟩⟩
        map_add' := fun x y => Subtype.ext (map_add (UniversalEnvelopingAlgebra.ι R) x y)
        map_smul' := fun c x => Subtype.ext (map_smul (UniversalEnvelopingAlgebra.ι R) c x)
        map_lie' := fun {x y} => Subtype.ext (LieHom.map_lie (UniversalEnvelopingAlgebra.ι R) x y) }
    let S : UniversalEnvelopingAlgebra R L →ₐ[R] ψ.range := UniversalEnvelopingAlgebra.lift R g
    have hcomp : ψ.range.val.comp S = AlgHom.id R (UniversalEnvelopingAlgebra R L) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      simp [S, g]
    rw [eq_top_iff]
    intro y _
    have hy : (ψ.range.val.comp S) y = y := by rw [hcomp]; rfl
    rw [← hy]
    exact (S y).2
  let termA : (W × L × L × W) → W := fun t =>
    t.1 * (e (t.2.1 + t.2.2.1) - e t.2.1 - e t.2.2.1) * t.2.2.2
  let termS : (W × R × L × W) → W := fun t =>
    t.1 * (e (t.2.1 • t.2.2.1) - t.2.1 • e t.2.2.1) * t.2.2.2
  let termL : (W × L × L × W) → W := fun t =>
    t.1 * (e ⁅t.2.1, t.2.2.1⁆ - (e t.2.1 * e t.2.2.1 - e t.2.2.1 * e t.2.1)) * t.2.2.2
  let P : W → Prop := fun z =>
    ∃ (la : List (W × L × L × W)) (ls : List (W × R × L × W)) (ll : List (W × L × L × W)),
      z = (la.map termA).sum + (ls.map termS).sum + (ll.map termL).sum
  have hP_zero : P 0 := ⟨[], [], [], by simp⟩
  have hP_add : ∀ {z₁ z₂}, P z₁ → P z₂ → P (z₁ + z₂) := by
    rintro z₁ z₂ ⟨la₁, ls₁, ll₁, rfl⟩ ⟨la₂, ls₂, ll₂, rfl⟩
    refine ⟨la₁ ++ la₂, ls₁ ++ ls₂, ll₁ ++ ll₂, ?_⟩
    simp only [List.map_append, List.sum_append]
    abel
  have hP_neg : ∀ {z}, P z → P (-z) := by
    rintro z ⟨la, ls, ll, rfl⟩
    refine ⟨la.map (fun t => (-t.1, t.2)), ls.map (fun t => (-t.1, t.2)),
      ll.map (fun t => (-t.1, t.2)), ?_⟩
    have ha : (la.map (fun t => (-t.1, t.2))).map termA = (la.map termA).map (fun x => -x) := by
      rw [List.map_map, List.map_map]; refine List.map_congr_left fun t _ => ?_
      dsimp [termA]; rw [neg_mul, neg_mul]
    have hs : (ls.map (fun t => (-t.1, t.2))).map termS = (ls.map termS).map (fun x => -x) := by
      rw [List.map_map, List.map_map]; refine List.map_congr_left fun t _ => ?_
      dsimp [termS]; rw [neg_mul, neg_mul]
    have hl : (ll.map (fun t => (-t.1, t.2))).map termL = (ll.map termL).map (fun x => -x) := by
      rw [List.map_map, List.map_map]; refine List.map_congr_left fun t _ => ?_
      dsimp [termL]; rw [neg_mul, neg_mul]
    rw [ha, hs, hl, list_sum_neg, list_sum_neg, list_sum_neg]
    abel
  have hP_mul_left : ∀ (u : W) {z}, P z → P (u * z) := by
    rintro u z ⟨la, ls, ll, rfl⟩
    refine ⟨la.map (fun t => (u * t.1, t.2)), ls.map (fun t => (u * t.1, t.2)),
      ll.map (fun t => (u * t.1, t.2)), ?_⟩
    have ha : ((la.map (fun t => (u * t.1, t.2))).map termA).sum = u * (la.map termA).sum := by
      rw [← list_mul_sum, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun t _ => ?_; dsimp [termA]; simp only [mul_assoc]
    have hs : ((ls.map (fun t => (u * t.1, t.2))).map termS).sum = u * (ls.map termS).sum := by
      rw [← list_mul_sum, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun t _ => ?_; dsimp [termS]; simp only [mul_assoc]
    have hl : ((ll.map (fun t => (u * t.1, t.2))).map termL).sum = u * (ll.map termL).sum := by
      rw [← list_mul_sum, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun t _ => ?_; dsimp [termL]; simp only [mul_assoc]
    rw [ha, hs, hl, mul_add, mul_add]
  have hP_mul_right : ∀ (v : W) {z}, P z → P (z * v) := by
    rintro v z ⟨la, ls, ll, rfl⟩
    refine ⟨la.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2 * v)),
      ls.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2 * v)),
      ll.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2 * v)), ?_⟩
    have ha : ((la.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2 * v))).map termA).sum =
        (la.map termA).sum * v := by
      rw [← list_sum_mul, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun t _ => ?_; dsimp [termA]; simp only [mul_assoc]
    have hs : ((ls.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2 * v))).map termS).sum =
        (ls.map termS).sum * v := by
      rw [← list_sum_mul, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun t _ => ?_; dsimp [termS]; simp only [mul_assoc]
    have hl : ((ll.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2 * v))).map termL).sum =
        (ll.map termL).sum * v := by
      rw [← list_sum_mul, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun t _ => ?_; dsimp [termL]; simp only [mul_assoc]
    rw [ha, hs, hl, add_mul, add_mul]
  let c : RingCon W :=
    { r := fun x y => P (x - y)
      iseqv :=
        { refl := fun x => by simpa only [sub_self] using hP_zero
          symm := fun {x y} h => by simpa only [neg_sub] using hP_neg h
          trans := fun {x y z} h₁ h₂ => by
            have := hP_add h₁ h₂
            rwa [sub_add_sub_cancel] at this }
      add' := fun {w x y z} h₁ h₂ => by
        have h := hP_add h₁ h₂
        have eq1 : (w + y) - (x + z) = (w - x) + (y - z) := by abel
        rwa [← eq1] at h
      mul' := fun {w x y z} h₁ h₂ => by
        have h := hP_add (hP_mul_right y h₁) (hP_mul_left x h₂)
        rwa [sub_mul, mul_sub, sub_add_sub_cancel] at h }
  refine ⟨ψ, hsurj, hψe, fun z => ⟨?_, ?_⟩⟩
  · intro hψz
    let Q := c.Quotient
    let mkQ : W →ₐ[R] Q := c.mkₐ R
    letI : LieRing Q := LieRing.ofAssociativeRing
    letI : LieAlgebra R Q := LieAlgebra.ofAssociativeAlgebra
    have hmk_eq : ∀ x y : W, mkQ x = mkQ y ↔ P (x - y) := fun x y => Quotient.eq
    let qLie : L →ₗ⁅R⁆ Q :=
      { toFun := fun x => mkQ (e x)
        map_add' := fun x y => by
          rw [← map_add, hmk_eq]
          refine ⟨[(1, x, y, 1)], [], [], ?_⟩
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, termA,
            one_mul, mul_one]
          abel
        map_smul' := fun r x => by
          rw [RingHom.id_apply, ← map_smul, hmk_eq]
          refine ⟨[], [(1, r, x, 1)], [], ?_⟩
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
            termS, one_mul, mul_one]
        map_lie' := fun {x y} => by
          change mkQ (e ⁅x, y⁆) = mkQ (e x) * mkQ (e y) - mkQ (e y) * mkQ (e x)
          rw [← map_mul mkQ (e x) (e y), ← map_mul mkQ (e y) (e x), ← map_sub mkQ, hmk_eq]
          refine ⟨[], [], [(1, x, y, 1)], ?_⟩
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
            termL, one_mul, mul_one] }
    let Φ : UniversalEnvelopingAlgebra R L →ₐ[R] Q := UniversalEnvelopingAlgebra.lift R qLie
    have hΦψ : Φ.comp ψ = mkQ := by
      apply MonoidAlgebra.algHom_ext'
      · apply FreeMonoid.lift.symm.injective
        ext x
        change Φ (ψ (e x)) = mkQ (e x)
        rw [hψe x]
        exact UniversalEnvelopingAlgebra.lift_ι_apply R qLie x
      · ext
    have h0 : mkQ z = mkQ 0 := by
      rw [← hΦψ, AlgHom.comp_apply, hψz, map_zero, map_zero]
    simpa only [sub_zero] using (hmk_eq z 0).mp h0
  · rintro ⟨la, ls, ll, rfl⟩
    letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
    letI : LieAlgebra R (UniversalEnvelopingAlgebra R L) := LieAlgebra.ofAssociativeAlgebra
    have hA0 : ∀ t : W × L × L × W, ψ (termA t) = 0 := by
      intro t
      dsimp [termA]
      rw [map_mul, map_mul, map_sub, map_sub, hψe, hψe, hψe, map_add, sub_sub, sub_self,
        mul_zero, zero_mul]
    have hS0 : ∀ t : W × R × L × W, ψ (termS t) = 0 := by
      intro t
      dsimp [termS]
      rw [map_mul, map_mul, map_sub, map_smul, hψe, hψe, map_smul, sub_self, mul_zero, zero_mul]
    have hL0 : ∀ t : W × L × L × W, ψ (termL t) = 0 := by
      intro t
      dsimp [termL]
      rw [map_mul, map_mul, map_sub, map_sub, map_mul, map_mul, hψe, hψe, hψe, LieHom.map_lie,
        LieRing.of_associative_ring_bracket, sub_self, mul_zero, zero_mul]
    rw [map_add, map_add, map_list_sum, map_list_sum, map_list_sum,
      List.map_map, List.map_map, List.map_map]
    have z1 : (la.map (ψ ∘ termA)).sum = 0 := by
      induction la with | nil => rfl | cons h tl ih => simp only [List.map_cons, List.sum_cons,
        Function.comp_apply, hA0 h, zero_add, ih]
    have z2 : (ls.map (ψ ∘ termS)).sum = 0 := by
      induction ls with | nil => rfl | cons h tl ih => simp only [List.map_cons, List.sum_cons,
        Function.comp_apply, hS0 h, zero_add, ih]
    have z3 : (ll.map (ψ ∘ termL)).sum = 0 := by
      induction ll with | nil => rfl | cons h tl ih => simp only [List.map_cons, List.sum_cons,
        Function.comp_apply, hL0 h, zero_add, ih]
    rw [z1, z2, z3, add_zero, add_zero]

lemma embedW_props {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (F : Subfield K) {S : Type*} [SetLike S L] (M : S) :
    let W_FM := MonoidAlgebra F (FreeMonoid M)
    let W_KL := MonoidAlgebra K (FreeMonoid L)
    let embedW : W_FM →+* W_KL :=
      (MonoidAlgebra.mapDomainRingHom K (FreeMonoid.map (Subtype.val : M → L))).comp
        (MonoidAlgebra.mapRingHom (FreeMonoid M) F.subtype)
    Function.Injective embedW ∧
      (∀ (x : M), embedW (MonoidAlgebra.of F (FreeMonoid M) (FreeMonoid.of x)) =
        MonoidAlgebra.of K (FreeMonoid L) (FreeMonoid.of x.1)) ∧
      (∀ (r : F) (w : W_FM), embedW (r • w) = r.1 • embedW w) ∧
      (∀ w : W_KL,
        (∀ l ∈ w.coeff.support, w.coeff l ∈ F) →
        (∀ l ∈ w.coeff.support, ∀ x ∈ FreeMonoid.toList l, x ∈ M) →
        w ∈ Set.range embedW) := by
  intro W_FM W_KL embedW
  have hinj_map : Function.Injective (FreeMonoid.map (Subtype.val : M → L)) := by
    intro a b h
    apply FreeMonoid.toList.injective
    have hlist : (FreeMonoid.toList a).map Subtype.val = (FreeMonoid.toList b).map Subtype.val :=
      congrArg FreeMonoid.toList h
    exact List.map_injective_iff.mpr Subtype.val_injective hlist
  have hsingle : ∀ (m : FreeMonoid M) (c : F),
      embedW (MonoidAlgebra.single m c) =
        MonoidAlgebra.single (FreeMonoid.map Subtype.val m) (c : K) := by
    intro m c
    change MonoidAlgebra.mapDomain (FreeMonoid.map Subtype.val)
      ((MonoidAlgebra.mapRingHom (FreeMonoid M) F.subtype) (MonoidAlgebra.single m c)) = _
    have hm1 : (MonoidAlgebra.mapRingHom (FreeMonoid M) F.subtype) (MonoidAlgebra.single m c) =
        MonoidAlgebra.single m (c : K) := by
      simp [MonoidAlgebra.mapRingHom]
    rw [hm1, MonoidAlgebra.mapDomain_single]
  have hsmul_eq : ∀ (r : F) (x : W_FM), embedW (r • x) = (r : K) • embedW x := by
    intro r x
    rw [Algebra.smul_def, map_mul, show algebraMap F W_FM r = MonoidAlgebra.single 1 r from rfl,
      hsingle 1 r, map_one, show MonoidAlgebra.single (1 : FreeMonoid L) (r : K) =
        algebraMap K W_KL (r : K) from rfl, ← Algebra.smul_def]
  have hcoeff : ∀ (w : W_FM) (m : FreeMonoid M),
      (embedW w).coeff (FreeMonoid.map Subtype.val m) = (w.coeff m : K) := by
    intro w m
    induction w using MonoidAlgebra.induction_on with
    | of m' =>
        classical
        change (embedW (MonoidAlgebra.single m' 1)).coeff _ = _
        rw [hsingle]
        by_cases hm : m' = m
        · subst hm; simp [MonoidAlgebra.coeff_single]
        · have hne : FreeMonoid.map Subtype.val m' ≠ FreeMonoid.map Subtype.val m :=
            fun h => hm (hinj_map h)
          rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, Finsupp.single_apply, if_neg hm, if_neg hne, ZeroMemClass.coe_zero]
    | add x y ihx ihy =>
        rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
          Finsupp.add_apply, Finsupp.add_apply, ihx, ihy, Subfield.coe_add]
    | smul r x ihx =>
        rw [hsmul_eq, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul,
          Finsupp.smul_apply, Finsupp.smul_apply, ihx]
        rfl
  refine ⟨?_, ?_, hsmul_eq, ?_⟩
  · intro w₁ w₂ h
    apply MonoidAlgebra.coeff_injective
    ext m
    exact (hcoeff w₁ m).symm.trans
      ((congrArg (fun z => z.coeff (FreeMonoid.map Subtype.val m)) h).trans (hcoeff w₂ m))
  · intro x
    change embedW (MonoidAlgebra.single (FreeMonoid.of x) 1) =
      MonoidAlgebra.single (FreeMonoid.of x.1) 1
    rw [hsingle]
    rfl
  · intro w hsc hvc
    suffices hw : w ∈ embedW.range by exact hw
    have has_sum : w = ∑ l ∈ w.coeff.support, MonoidAlgebra.single l (w.coeff l) := by
      apply MonoidAlgebra.coeff_injective
      rw [MonoidAlgebra.coeff_sum]
      conv_lhs => rw [← Finsupp.sum_single w.coeff]
      rfl
    rw [has_sum]
    refine Subring.sum_mem embedW.range fun l hl => ?_
    have hc : w.coeff l ∈ F := hsc l hl
    have hxl : ∀ x ∈ FreeMonoid.toList l, x ∈ M := hvc l hl
    have hsing_split : MonoidAlgebra.single l (w.coeff l) =
        MonoidAlgebra.single (1 : FreeMonoid L) (w.coeff l) *
          MonoidAlgebra.of K (FreeMonoid L) l := by
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
    rw [hsing_split]
    refine Subring.mul_mem embedW.range ?_ ?_
    · exact ⟨MonoidAlgebra.single 1 ⟨w.coeff l, hc⟩, by rw [hsingle, map_one]⟩
    · have hlist_mem : ∀ xs : List L, (∀ x ∈ xs, x ∈ M) →
          MonoidAlgebra.of K (FreeMonoid L) (FreeMonoid.ofList xs) ∈ embedW.range := by
        intro xs
        induction xs with
        | nil =>
            intro _
            change MonoidAlgebra.of K (FreeMonoid L) 1 ∈ embedW.range
            rw [map_one]
            exact Subring.one_mem _
        | cons x tl ih =>
            intro hxs
            have hxM : x ∈ M := hxs x List.mem_cons_self
            have htlM : ∀ y ∈ tl, y ∈ M := fun y hy => hxs y (List.mem_cons_of_mem x hy)
            have hcons : FreeMonoid.ofList (x :: tl) =
                FreeMonoid.of x * FreeMonoid.ofList tl := rfl
            rw [hcons, map_mul]
            refine Subring.mul_mem embedW.range ?_ (ih htlM)
            exact ⟨MonoidAlgebra.of F (FreeMonoid M) (FreeMonoid.of ⟨x, hxM⟩), by
              change embedW (MonoidAlgebra.single (FreeMonoid.of ⟨x, hxM⟩) 1) = _
              rw [hsingle]; rfl⟩
      simpa only [FreeMonoid.ofList_toList] using hlist_mem (FreeMonoid.toList l) hxl

lemma lieSpan_mono_subfield {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {F₁ F₂ : Subfield K} (hF : F₁ ≤ F₂) {T₁ T₂ : Set L} (hT : T₁ ⊆ T₂) :
    letI : LieAlgebra F₁ L := { lie_smul := fun c x y => lie_smul c.1 x y }
    letI : LieAlgebra F₂ L := { lie_smul := fun c x y => lie_smul c.1 x y }
    (LieSubalgebra.lieSpan F₁ L T₁ : Set L) ⊆ (LieSubalgebra.lieSpan F₂ L T₂ : Set L) := by
  letI : LieAlgebra F₁ L := { lie_smul := fun c x y => lie_smul c.1 x y }
  letI : LieAlgebra F₂ L := { lie_smul := fun c x y => lie_smul c.1 x y }
  intro x hx
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem u hu => exact LieSubalgebra.subset_lieSpan (hT hu)
  | zero => exact (LieSubalgebra.lieSpan F₂ L T₂).zero_mem
  | add u v _ _ hu hv => exact (LieSubalgebra.lieSpan F₂ L T₂).add_mem hu hv
  | smul c u _ hu =>
      change (⟨c.1, hF c.2⟩ : F₂) • u ∈ LieSubalgebra.lieSpan F₂ L T₂
      exact (LieSubalgebra.lieSpan F₂ L T₂).smul_mem ⟨c.1, hF c.2⟩ hu
  | lie u v _ _ hu hv => exact (LieSubalgebra.lieSpan F₂ L T₂).lie_mem hu hv

lemma shrink_to_type0 (F : Type*) (M : Type*) [Field F] [CharZero F] [Countable F]
    [LieRing M] [LieAlgebra F M] [Countable M]
    (hNoeth : IsNoetherianRing (UniversalEnvelopingAlgebra F M))
    (hNotFin : ¬ Module.Finite F M) :
    ∃ (K₀ : Type) (L₀ : Type) (_ : Field K₀) (_ : CharZero K₀)
      (_ : LieRing L₀) (_ : LieAlgebra K₀ L₀),
      IsNoetherianRing (UniversalEnvelopingAlgebra K₀ L₀) ∧ ¬ Module.Finite K₀ L₀ := by
  classical
  let K₀ : Type := Shrink.{0} F
  let L₀ : Type := Shrink.{0} M
  let eKR : K₀ ≃+* F := (Shrink.algEquiv.{0} ℤ F).toRingEquiv
  let eLM : L₀ ≃ₗ[F] M := Shrink.linearEquiv.{0} F M
  haveI czK₀ : CharZero K₀ := ⟨fun a b h => by
    have h1 : eKR (a : K₀) = eKR (b : K₀) := congrArg eKR h
    rw [map_natCast, map_natCast] at h1
    exact Nat.cast_injective h1⟩
  let lrL₀ : LieRing L₀ := eLM.toAddEquiv.lieRing
  letI : LieRing L₀ := lrL₀
  letI : LieAlgebra F L₀ := eLM.lieAlgebra
  let eLie : L₀ ≃ₗ⁅F⁆ M := eLM.lieEquiv F
  let modK₀ : Module K₀ L₀ := Module.compHom L₀ eKR.toRingHom
  let laK₀ : LieAlgebra K₀ L₀ :=
    letI : Module K₀ L₀ := modK₀
    { toModule := modK₀
      lie_smul := fun c x y => by
        change ⁅x, (eKR c : F) • y⁆ = (eKR c : F) • ⁅x, y⁆
        exact lie_smul (eKR c) x y }
  letI : Module K₀ L₀ := modK₀
  letI : LieAlgebra K₀ L₀ := laK₀
  let U₀ := UniversalEnvelopingAlgebra K₀ L₀
  have hNoeth₀ : IsNoetherianRing U₀ := by
    letI : Algebra F U₀ := RingHom.toAlgebra' ((algebraMap K₀ U₀).comp eKR.symm.toRingHom)
      (fun c x => Algebra.commutes (eKR.symm c) x)
    letI : LieRing U₀ := LieRing.ofAssociativeRing
    letI : LieAlgebra K₀ U₀ := LieAlgebra.ofAssociativeAlgebra
    letI : LieAlgebra F U₀ :=
      { lie_smul := fun c x y => by
          change ⁅x, algebraMap K₀ U₀ (eKR.symm c) * y⁆ =
            algebraMap K₀ U₀ (eKR.symm c) * ⁅x, y⁆
          rw [← Algebra.smul_def, ← Algebra.smul_def]
          exact lie_smul (eKR.symm c) x y }
    let gLie : M →ₗ⁅F⁆ U₀ :=
      { toFun := fun m => UniversalEnvelopingAlgebra.ι K₀ (eLie.symm m)
        map_add' := fun x y => by
          change UniversalEnvelopingAlgebra.ι K₀ (eLM.symm (x + y)) = _
          rw [map_add, map_add]
          rfl
        map_smul' := fun c x => by
          rw [RingHom.id_apply]
          have hsm : eLie.symm (c • x) = (eKR.symm c : K₀) • eLie.symm x := by
            change eLM.symm (c • x) = eKR (eKR.symm c) • eLM.symm x
            rw [eKR.apply_symm_apply, map_smul]
          rw [hsm, map_smul, Algebra.smul_def]
          rfl
        map_lie' := fun {x y} => by
          rw [eLie.symm.map_lie, LieHom.map_lie (UniversalEnvelopingAlgebra.ι K₀)] }
    let Φ : UniversalEnvelopingAlgebra F M →ₐ[F] U₀ := UniversalEnvelopingAlgebra.lift F gLie
    have hΦ_surj : Function.Surjective Φ.toRingHom := by
      let Ssub : Subalgebra K₀ U₀ :=
        { carrier := Set.range Φ
          mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul Φ a b⟩
          one_mem' := ⟨1, map_one Φ⟩
          add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add Φ a b⟩
          zero_mem' := ⟨0, map_zero Φ⟩
          algebraMap_mem' := fun c => by
            refine ⟨algebraMap F (UniversalEnvelopingAlgebra F M) (eKR c), ?_⟩
            rw [AlgHom.commutes]
            change algebraMap K₀ U₀ (eKR.symm (eKR c)) = algebraMap K₀ U₀ c
            rw [eKR.symm_apply_apply] }
      letI : LieRing Ssub := LieRing.ofAssociativeRing
      letI : LieAlgebra K₀ Ssub := LieAlgebra.ofAssociativeAlgebra
      have hι_mem : ∀ x : L₀, UniversalEnvelopingAlgebra.ι K₀ x ∈ Ssub := by
        intro x
        refine ⟨UniversalEnvelopingAlgebra.ι F (eLie x), ?_⟩
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        change UniversalEnvelopingAlgebra.ι K₀ (eLie.symm (eLie x)) = _
        rw [eLie.symm_apply_apply]
      let hS : L₀ →ₗ⁅K₀⁆ Ssub :=
        { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι K₀ x, hι_mem x⟩
          map_add' := fun x y => Subtype.ext (map_add (UniversalEnvelopingAlgebra.ι K₀) x y)
          map_smul' := fun c x => Subtype.ext (map_smul (UniversalEnvelopingAlgebra.ι K₀) c x)
          map_lie' := fun {x y} => Subtype.ext (LieHom.map_lie (UniversalEnvelopingAlgebra.ι K₀) x y) }
      let ψS : U₀ →ₐ[K₀] Ssub := UniversalEnvelopingAlgebra.lift K₀ hS
      have hcomp : Ssub.val.comp ψS = AlgHom.id K₀ U₀ := by
        apply UniversalEnvelopingAlgebra.hom_ext
        apply LieHom.ext
        intro x
        change Ssub.val (ψS (UniversalEnvelopingAlgebra.ι K₀ x)) = UniversalEnvelopingAlgebra.ι K₀ x
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        rfl
      intro u
      have hu : (Ssub.val.comp ψS) u = u := by rw [hcomp]; rfl
      have hmem : u ∈ Ssub := by rw [← hu]; exact (ψS u).2
      exact hmem
    exact isNoetherianRing_of_surjective _ _ Φ.toRingHom hΦ_surj
  have hNotFin₀ : ¬ Module.Finite K₀ L₀ := by
    intro hfin₀
    obtain ⟨s, hs⟩ := @Module.Finite.fg_top K₀ L₀ _ _ modK₀ hfin₀
    apply hNotFin
    refine Module.Finite.of_surjective
      (Fintype.linearCombination F (fun g : s => eLM g.1)) ?_
    intro m
    have hm_top : eLM.symm m ∈ (⊤ : Submodule K₀ L₀) := trivial
    rw [← hs] at hm_top
    have hspan : ∀ z ∈ Submodule.span K₀ (s : Set L₀),
        ∃ c : s → F, eLM z = ∑ g : s, c g • eLM g.1 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · intro x hx
        refine ⟨fun g => if g.1 = x then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp
        · intro g _ hne
          have hne' : g.1 ≠ x := fun h => hne (Subtype.ext h)
          simp [hne']
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · exact ⟨0, by simp⟩
      · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
        refine ⟨cx + cy, ?_⟩
        rw [map_add, hcx, hcy, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Pi.add_apply, add_smul]
      · rintro c x _ ⟨cx, hcx⟩
        refine ⟨fun g => eKR c * cx g, ?_⟩
        have hsm : eLM (c • x) = (eKR c : F) • eLM x := by
          change eLM ((eKR c : F) • x) = (eKR c : F) • eLM x
          exact map_smul eLM (eKR c) x
        rw [hsm, hcx, Finset.smul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [mul_smul]
    obtain ⟨c, hc⟩ := hspan _ hm_top
    refine ⟨c, ?_⟩
    rw [Fintype.linearCombination_apply, ← hc, eLM.apply_symm_apply]
  exact ⟨K₀, L₀, inferInstance, czK₀, lrL₀, laK₀, hNoeth₀, hNotFin₀⟩

lemma descent_to_type0 {K : Type*} {L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    (hNoeth : IsNoetherianRing (UniversalEnvelopingAlgebra K L))
    (hInf : ¬ Module.Finite K L) :
    ∃ (K₀ : Type) (L₀ : Type) (_ : Field K₀) (_ : CharZero K₀)
      (_ : LieRing L₀) (_ : LieAlgebra K₀ L₀),
      IsNoetherianRing (UniversalEnvelopingAlgebra K₀ L₀) ∧ ¬ Module.Finite K₀ L₀ := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  have hInfIdx : Infinite (Module.Basis.ofVectorSpaceIndex K L) := by
    rw [← not_finite_iff_infinite]
    intro hfin
    haveI : Finite (Module.Basis.ofVectorSpaceIndex K L) := hfin
    exact hInf (Module.Finite.of_basis b)
  let emb := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex K L)
  let v : ℕ → L := fun n => b (emb n)
  have hv_li : LinearIndependent K v := b.linearIndependent.comp emb emb.injective
  obtain ⟨ψKL, hsurjKL, hψeKL, hkerKL⟩ := exists_monoidAlgebra_presentation K L
  let W_KL := MonoidAlgebra K (FreeMonoid L)
  let scW : W_KL → Finset K := fun w => w.coeff.support.image (fun l => w.coeff l)
  let vcW : W_KL → Finset L := fun w => w.coeff.support.biUnion (fun l => (FreeMonoid.toList l).toFinset)
  have hmem_scW : ∀ (w : W_KL), ∀ l ∈ w.coeff.support, w.coeff l ∈ scW w :=
    fun w l hl => Finset.mem_image_of_mem _ hl
  have hmem_vcW : ∀ (w : W_KL), ∀ l ∈ w.coeff.support, ∀ x ∈ FreeMonoid.toList l, x ∈ vcW w := by
    intro w l hl x hx
    exact Finset.mem_biUnion.mpr ⟨l, hl, List.mem_toFinset.mpr hx⟩
  -- Pre-choose witnesses in W_KL once and for all!
  let TupKL := Σ m : ℕ, (Fin m → W_KL) × W_KL
  let SolvableKL : TupKL → Prop := fun q =>
    ∃ u : Fin q.1 → W_KL, ψKL (q.2.2 - ∑ i : Fin q.1, u i * q.2.1 i) = 0
  let uWit : ∀ q : TupKL, SolvableKL q → (Fin q.1 → W_KL) := fun q h => Classical.choose h
  let hzWit : ∀ (q : TupKL) (h : SolvableKL q), _ :=
    fun q h => (hkerKL _).mp (Classical.choose_spec h)
  let laWit : ∀ (q : TupKL) (h : SolvableKL q), List (W_KL × L × L × W_KL) :=
    fun q h => Classical.choose (hzWit q h)
  let lsWit : ∀ (q : TupKL) (h : SolvableKL q), List (W_KL × K × L × W_KL) :=
    fun q h => Classical.choose (Classical.choose_spec (hzWit q h))
  let llWit : ∀ (q : TupKL) (h : SolvableKL q), List (W_KL × L × L × W_KL) :=
    fun q h => Classical.choose (Classical.choose_spec (Classical.choose_spec (hzWit q h)))
  have hWit_eq : ∀ (q : TupKL) (h : SolvableKL q),
      q.2.2 - ∑ i : Fin q.1, uWit q h i * q.2.1 i =
        ((laWit q h).map fun t => t.1 *
          (MonoidAlgebra.of K _ (FreeMonoid.of (t.2.1 + t.2.2.1)) -
            MonoidAlgebra.of K _ (FreeMonoid.of t.2.1) -
            MonoidAlgebra.of K _ (FreeMonoid.of t.2.2.1)) * t.2.2.2).sum +
        ((lsWit q h).map fun t => t.1 *
          (MonoidAlgebra.of K _ (FreeMonoid.of (t.2.1 • t.2.2.1)) -
            t.2.1 • MonoidAlgebra.of K _ (FreeMonoid.of t.2.2.1)) * t.2.2.2).sum +
        ((llWit q h).map fun t => t.1 *
          (MonoidAlgebra.of K _ (FreeMonoid.of ⁅t.2.1, t.2.2.1⁆) -
            (MonoidAlgebra.of K _ (FreeMonoid.of t.2.1) *
              MonoidAlgebra.of K _ (FreeMonoid.of t.2.2.1) -
             MonoidAlgebra.of K _ (FreeMonoid.of t.2.2.1) *
              MonoidAlgebra.of K _ (FreeMonoid.of t.2.1))) * t.2.2.2).sum :=
    fun q h => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hzWit q h)))
  let witSc : ∀ (q : TupKL), SolvableKL q → Finset K := fun q h =>
    (Finset.univ : Finset (Fin q.1)).biUnion (fun i => scW (uWit q h i)) ∪
      (laWit q h).toFinset.biUnion (fun t => scW t.1 ∪ scW t.2.2.2) ∪
      (lsWit q h).toFinset.biUnion (fun t => insert t.2.1 (scW t.1 ∪ scW t.2.2.2)) ∪
      (llWit q h).toFinset.biUnion (fun t => scW t.1 ∪ scW t.2.2.2)
  let witVc : ∀ (q : TupKL), SolvableKL q → Finset L := fun q h =>
    (Finset.univ : Finset (Fin q.1)).biUnion (fun i => vcW (uWit q h i)) ∪
      (laWit q h).toFinset.biUnion (fun t => insert t.2.1 (insert t.2.2.1 (vcW t.1 ∪ vcW t.2.2.2))) ∪
      (lsWit q h).toFinset.biUnion (fun t => insert t.2.2.1 (vcW t.1 ∪ vcW t.2.2.2)) ∪
      (llWit q h).toFinset.biUnion (fun t => insert t.2.1 (insert t.2.2.1 (vcW t.1 ∪ vcW t.2.2.2)))
  let inFM : Set K → Set L → TupKL → Prop := fun X Y q =>
    (∀ i : Fin q.1, (scW (q.2.1 i) : Set K) ⊆ X ∧ (vcW (q.2.1 i) : Set L) ⊆ Y) ∧
      (scW q.2.2 : Set K) ⊆ X ∧ (vcW q.2.2 : Set L) ⊆ Y
  let step : Set K × Set L → Set K × Set L := fun p =>
    let F : Subfield K := Subfield.closure p.1
    letI : LieAlgebra F L := { lie_smul := fun c x y => lie_smul c.1 x y }
    let M : LieSubalgebra F L := LieSubalgebra.lieSpan F L p.2
    (p.1 ∪ ⋃ (q : TupKL) (_ : inFM F M q) (hq : SolvableKL q), (witSc q hq : Set K),
     p.2 ∪ ⋃ (q : TupKL) (_ : inFM F M q) (hq : SolvableKL q), (witVc q hq : Set L))
  have hstep_cnt : ∀ p : Set K × Set L, p.1.Countable → p.2.Countable →
      (step p).1.Countable ∧ (step p).2.Countable := by
    intro p hp1 hp2
    let F : Subfield K := Subfield.closure p.1
    haveI : Countable F := (countable_subfield_closure p.1 hp1).to_subtype
    letI : LieAlgebra F L := { lie_smul := fun c x y => lie_smul c.1 x y }
    let M : LieSubalgebra F L := LieSubalgebra.lieSpan F L p.2
    haveI : Countable M := (countable_lieSpan p.2 hp2).to_subtype
    haveI : Countable (FreeMonoid M) := countable_freeMonoid M
    let W_FM := MonoidAlgebra F (FreeMonoid M)
    haveI : Countable W_FM := countable_monoidAlgebra F (FreeMonoid M)
    let embedW : W_FM →+* W_KL :=
      (MonoidAlgebra.mapDomainRingHom K (FreeMonoid.map (Subtype.val : M → L))).comp
        (MonoidAlgebra.mapRingHom (FreeMonoid M) F.subtype)
    have hembed := (embedW_props F M).2.2.2
    let liftTup : (Σ m : ℕ, (Fin m → W_FM) × W_FM) → TupKL :=
      fun r => ⟨r.1, (fun i => embedW (r.2.1 i), embedW r.2.2)⟩
    have hsub_range : { q : TupKL | inFM F M q } ⊆ Set.range liftTup := by
      intro q hq
      have ha : ∀ i : Fin q.1, ∃ a₀ : W_FM, embedW a₀ = q.2.1 i := fun i =>
        hembed (q.2.1 i)
          (fun l hl => (hq.1 i).1 (hmem_scW _ l hl))
          (fun l hl x hx => (hq.1 i).2 (hmem_vcW _ l hl x hx))
      choose a₀ ha₀ using ha
      obtain ⟨b₀, hb₀⟩ := hembed q.2.2
        (fun l hl => hq.2.1 (hmem_scW _ l hl))
        (fun l hl x hx => hq.2.2 (hmem_vcW _ l hl x hx))
      refine ⟨⟨q.1, (a₀, b₀)⟩, ?_⟩
      cases q with
      | mk m pair =>
          cases pair with
          | mk fa fb =>
              dsimp [liftTup] at ha₀ hb₀ ⊢
              congr
              · funext i; exact ha₀ i
    haveI : Countable (Σ m : ℕ, (Fin m → W_FM) × W_FM) := inferInstance
    have hcnt_dom : { q : TupKL | inFM F M q }.Countable :=
      (Set.countable_range liftTup).mono hsub_range
    constructor
    · exact hp1.union (hcnt_dom.biUnion fun q _ =>
        Set.countable_iUnion fun hq => Finset.countable_toSet (witSc q hq))
    · exact hp2.union (hcnt_dom.biUnion fun q _ =>
        Set.countable_iUnion fun hq => Finset.countable_toSet (witVc q hq))
  let seq : ℕ → Set K × Set L := fun n => step^[n] (∅, Set.range v)
  have hseq_cnt : ∀ n : ℕ, (seq n).1.Countable ∧ (seq n).2.Countable := by
    intro n
    induction n with
    | zero => exact ⟨Set.countable_empty, Set.countable_range v⟩
    | succ n ih =>
        simpa only [seq, Function.iterate_succ_apply'] using hstep_cnt (seq n) ih.1 ih.2
  have hseq_mono1 : ∀ n : ℕ, (seq n).1 ⊆ (seq (n + 1)).1 ∧ (seq n).2 ⊆ (seq (n + 1)).2 := by
    intro n
    simp only [seq, Function.iterate_succ_apply']
    exact ⟨Set.subset_union_left, Set.subset_union_left⟩
  have hseq_mono : ∀ {m n : ℕ}, m ≤ n → (seq m).1 ⊆ (seq n).1 ∧ (seq m).2 ⊆ (seq n).2 := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    | step _ ih => exact ⟨ih.1.trans (hseq_mono1 _).1, ih.2.trans (hseq_mono1 _).2⟩
  let Fn : ℕ → Subfield K := fun n => Subfield.closure (seq n).1
  have hFn_mono : ∀ {m n : ℕ}, m ≤ n → Fn m ≤ Fn n :=
    fun hmn => Subfield.closure_mono (hseq_mono hmn).1
  let Finf : Subfield K := Subfield.closure (⋃ n : ℕ, (seq n).1)
  have hFinf_cnt : (Finf : Set K).Countable :=
    countable_subfield_closure _ (Set.countable_iUnion fun n => (hseq_cnt n).1)
  haveI : Countable Finf := hFinf_cnt.to_subtype
  have hFinf_union : ∀ c ∈ Finf, ∃ n : ℕ, c ∈ Fn n := by
    let Uf : Subfield K :=
      { carrier := ⋃ n : ℕ, (Fn n : Set K)
        mul_mem' := fun {a b} ha hb => by
          obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
          obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
          exact Set.mem_iUnion.mpr ⟨max m n,
            (Fn (max m n)).mul_mem (hFn_mono (le_max_left m n) ha)
              (hFn_mono (le_max_right m n) hb)⟩
        one_mem' := Set.mem_iUnion.mpr ⟨0, (Fn 0).one_mem⟩
        add_mem' := fun {a b} ha hb => by
          obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
          obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
          exact Set.mem_iUnion.mpr ⟨max m n,
            (Fn (max m n)).add_mem (hFn_mono (le_max_left m n) ha)
              (hFn_mono (le_max_right m n) hb)⟩
        zero_mem' := Set.mem_iUnion.mpr ⟨0, (Fn 0).zero_mem⟩
        neg_mem' := fun {a} ha => by
          obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
          exact Set.mem_iUnion.mpr ⟨m, (Fn m).neg_mem ha⟩
        inv_mem' := fun {a} ha => by
          obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
          exact Set.mem_iUnion.mpr ⟨m, (Fn m).inv_mem ha⟩ }
    have hle : Finf ≤ Uf := Subfield.closure_le.mpr fun x hx => by
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨n, Subfield.subset_closure hxn⟩
    intro c hc
    exact Set.mem_iUnion.mp (hle hc)
  letI : LieAlgebra Finf L := { lie_smul := fun c x y => lie_smul c.1 x y }
  let Minf : LieSubalgebra Finf L := LieSubalgebra.lieSpan Finf L (⋃ n : ℕ, (seq n).2)
  have hMinf_cnt : (Minf : Set L).Countable :=
    countable_lieSpan _ (Set.countable_iUnion fun n => (hseq_cnt n).2)
  haveI : Countable Minf := hMinf_cnt.to_subtype
  let Mn_set : ℕ → Set L := fun n =>
    letI : LieAlgebra (Fn n) L := { lie_smul := fun c x y => lie_smul c.1 x y }
    (LieSubalgebra.lieSpan (Fn n) L (seq n).2 : Set L)
  have hMn_mono : ∀ {m n : ℕ}, m ≤ n → Mn_set m ⊆ Mn_set n :=
    fun hmn => lieSpan_mono_subfield (hFn_mono hmn) (hseq_mono hmn).2
  have hMinf_union : ∀ x ∈ Minf, ∃ n : ℕ, x ∈ Mn_set n := by
    let Um : LieSubalgebra Finf L :=
      { carrier := ⋃ n : ℕ, Mn_set n
        add_mem' := fun {a b} ha hb => by
          obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
          obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
          let k := max m n
          letI : LieAlgebra (Fn k) L := { lie_smul := fun c x y => lie_smul c.1 x y }
          exact Set.mem_iUnion.mpr ⟨k,
            (LieSubalgebra.lieSpan (Fn k) L (seq k).2).add_mem
              (hMn_mono (le_max_left m n) ha) (hMn_mono (le_max_right m n) hb)⟩
        zero_mem' := by
          letI : LieAlgebra (Fn 0) L := { lie_smul := fun c x y => lie_smul c.1 x y }
          exact Set.mem_iUnion.mpr ⟨0, (LieSubalgebra.lieSpan (Fn 0) L (seq 0).2).zero_mem⟩
        smul_mem' := fun c {a} ha => by
          obtain ⟨m, hc⟩ := hFinf_union c.1 c.2
          obtain ⟨n, ha⟩ := Set.mem_iUnion.mp ha
          let k := max m n
          letI : LieAlgebra (Fn k) L := { lie_smul := fun c x y => lie_smul c.1 x y }
          have hck : c.1 ∈ Fn k := hFn_mono (le_max_left m n) hc
          have hak : a ∈ Mn_set k := hMn_mono (le_max_right m n) ha
          change (⟨c.1, hck⟩ : Fn k) • a ∈ ⋃ n : ℕ, Mn_set n
          exact Set.mem_iUnion.mpr ⟨k,
            (LieSubalgebra.lieSpan (Fn k) L (seq k).2).smul_mem ⟨c.1, hck⟩ hak⟩
        lie_mem' := fun {a b} ha hb => by
          obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
          obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
          let k := max m n
          letI : LieAlgebra (Fn k) L := { lie_smul := fun c x y => lie_smul c.1 x y }
          exact Set.mem_iUnion.mpr ⟨k,
            (LieSubalgebra.lieSpan (Fn k) L (seq k).2).lie_mem
              (hMn_mono (le_max_left m n) ha) (hMn_mono (le_max_right m n) hb)⟩ }
    have hle : Minf ≤ Um := LieSubalgebra.lieSpan_le.mpr fun x hx => by
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
      letI : LieAlgebra (Fn n) L := { lie_smul := fun c x y => lie_smul c.1 x y }
      exact Set.mem_iUnion.mpr ⟨n, LieSubalgebra.subset_lieSpan hxn⟩
    intro x hx
    exact Set.mem_iUnion.mp (hle hx)
  have hMinf_not_fin : ¬ Module.Finite Finf Minf := by
    intro hfin
    haveI : Module.Finite Finf Minf := hfin
    have hv_in : ∀ n : ℕ, v n ∈ Minf := fun n =>
      LieSubalgebra.subset_lieSpan (Set.mem_iUnion.mpr ⟨0, ⟨n, rfl⟩⟩)
    let vM : ℕ → Minf := fun n => ⟨v n, hv_in n⟩
    have hvM_li : LinearIndependent Finf vM := by
      rw [linearIndependent_iff']
      intro s g hsum i hi
      have hsumK : ∑ j ∈ s, (g j : K) • v j = 0 := by
        have hval := congrArg (Subtype.val : Minf → L) hsum
        rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] at hval
        exact hval
      exact Subtype.ext (linearIndependent_iff'.mp hv_li s (fun j => (g j : K)) hsumK i hi)
    have hfin_nat : Finite ℕ := LinearIndependent.finite hvM_li
    exact Infinite.not_finite hfin_nat
  -- Prove IsNoetherianRing (UniversalEnvelopingAlgebra Finf Minf)
  let U_inf := UniversalEnvelopingAlgebra Finf Minf
  let U_KL := UniversalEnvelopingAlgebra K L
  letI : Algebra Finf U_KL := RingHom.toAlgebra' ((algebraMap K U_KL).comp Finf.subtype)
    (fun c x => Algebra.commutes c.1 x)
  letI : LieRing U_KL := LieRing.ofAssociativeRing
  letI : LieAlgebra K U_KL := LieAlgebra.ofAssociativeAlgebra
  letI : LieAlgebra Finf U_KL := { lie_smul := fun c x y => lie_smul c.1 x y }
  let jLie : Minf →ₗ⁅Finf⁆ U_KL :=
    { toFun := fun x => UniversalEnvelopingAlgebra.ι K x.1
      map_add' := fun x y => map_add (UniversalEnvelopingAlgebra.ι K) x.1 y.1
      map_smul' := fun c x => by
        change UniversalEnvelopingAlgebra.ι K (c.1 • x.1) =
          algebraMap K U_KL c.1 * UniversalEnvelopingAlgebra.ι K x.1
        rw [map_smul, Algebra.smul_def]
      map_lie' := fun {x y} => LieHom.map_lie (UniversalEnvelopingAlgebra.ι K) x.1 y.1 }
  let embedU : U_inf →ₐ[Finf] U_KL := UniversalEnvelopingAlgebra.lift Finf jLie
  obtain ⟨ψInf, hsurjInf, hψeInf, hkerInf⟩ := exists_monoidAlgebra_presentation Finf Minf
  let W_inf := MonoidAlgebra Finf (FreeMonoid Minf)
  let embedW_inf : W_inf →+* W_KL :=
    (MonoidAlgebra.mapDomainRingHom K (FreeMonoid.map (Subtype.val : Minf → L))).comp
      (MonoidAlgebra.mapRingHom (FreeMonoid Minf) Finf.subtype)
  have hEW_inf := embedW_props Finf Minf
  have hcompat : ∀ w : W_inf, embedU (ψInf w) = ψKL (embedW_inf w) := by
    intro w
    induction w using MonoidAlgebra.induction_on with
    | of m =>
        have hm : ∀ xs : List Minf,
            embedU (ψInf (MonoidAlgebra.of Finf (FreeMonoid Minf) (FreeMonoid.ofList xs))) =
              ψKL (embedW_inf (MonoidAlgebra.of Finf (FreeMonoid Minf) (FreeMonoid.ofList xs))) := by
          intro xs
          induction xs with
          | nil =>
              change embedU (ψInf 1) = ψKL (embedW_inf 1)
              simp only [map_one]
          | cons x tl ih =>
              have hcons : FreeMonoid.ofList (x :: tl) =
                  FreeMonoid.of x * FreeMonoid.ofList tl := rfl
              rw [hcons, map_mul, map_mul, map_mul, map_mul, map_mul,
                hψeInf x, ih, hEW_inf.2.1 x, hψeKL x.1]
              congr 1
              exact UniversalEnvelopingAlgebra.lift_ι_apply Finf jLie x
        simpa only [FreeMonoid.ofList_toList] using hm (FreeMonoid.toList m)
    | add x y ihx ihy =>
        rw [map_add, map_add, map_add, map_add, ihx, ihy]
    | smul r x ihx =>
        rw [map_smul, map_smul, hEW_inf.2.2.1 r x, map_smul, ihx]
        change algebraMap K U_KL r.1 * ψKL (embedW_inf x) = r.1 • ψKL (embedW_inf x)
        rw [Algebra.smul_def]
  have hEW_sc_vc : ∀ w : W_inf,
      (scW (embedW_inf w) : Set K) ⊆ Finf ∧ (vcW (embedW_inf w) : Set L) ⊆ Minf := by
    intro w
    induction w using MonoidAlgebra.induction_on with
    | of m =>
        -- easier: use support of embedW_inf directly! Wait: embedW_inf (single m 1) = single (map val m) 1!
        have hs : embedW_inf (MonoidAlgebra.of Finf (FreeMonoid Minf) m) =
            MonoidAlgebra.single (FreeMonoid.map Subtype.val m) 1 := by
          change MonoidAlgebra.mapDomain (FreeMonoid.map Subtype.val)
            ((MonoidAlgebra.mapRingHom (FreeMonoid Minf) Finf.subtype)
              (MonoidAlgebra.single m 1)) = _
          have hm1 : (MonoidAlgebra.mapRingHom (FreeMonoid Minf) Finf.subtype)
              (MonoidAlgebra.single m 1) = MonoidAlgebra.single m (1 : K) := by
            simp [MonoidAlgebra.mapRingHom]
          rw [hm1, MonoidAlgebra.mapDomain_single]
        rw [hs]
        constructor
        · intro c hc
          rcases Finset.mem_image.mp hc with ⟨l, hl, rfl⟩
          have hl' : l = FreeMonoid.map Subtype.val m :=
            Finsupp.support_single_subset hl |> Finset.mem_singleton.mp
          subst hl'
          rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
          exact Finf.one_mem
        · intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨l, hl, hxl⟩
          have hl' : l = FreeMonoid.map Subtype.val m :=
            Finsupp.support_single_subset hl |> Finset.mem_singleton.mp
          subst hl'
          have hxl' : x ∈ (FreeMonoid.toList m).map Subtype.val :=
            List.mem_toFinset.mp hxl
          rcases List.mem_map.mp hxl' with ⟨y, _, rfl⟩
          exact y.2
    | add x y ihx ihy =>
        constructor
        · intro c hc
          rcases Finset.mem_image.mp hc with ⟨l, hl, rfl⟩
          rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply]
          by_cases hx0 : (embedW_inf x).coeff l = 0
          · rw [hx0, zero_add]
            have hly : l ∈ (embedW_inf y).coeff.support := by
              rw [map_add, MonoidAlgebra.coeff_add] at hl
              rcases Finset.mem_union.mp (Finsupp.support_add hl) with hlx | hly
              · exact False.elim ((Finsupp.mem_support_iff.mp hlx) hx0)
              · exact hly
            exact ihy.1 (hmem_scW _ l hly)
          · by_cases hy0 : (embedW_inf y).coeff l = 0
            · rw [hy0, add_zero]
              exact ihx.1 (hmem_scW _ l (Finsupp.mem_support_iff.mpr hx0))
            · exact Finf.add_mem
                (ihx.1 (hmem_scW _ l (Finsupp.mem_support_iff.mpr hx0)))
                (ihy.1 (hmem_scW _ l (Finsupp.mem_support_iff.mpr hy0)))
        · intro z hz
          rcases Finset.mem_biUnion.mp hz with ⟨l, hl, hzl⟩
          rw [map_add, MonoidAlgebra.coeff_add] at hl
          rcases Finset.mem_union.mp (Finsupp.support_add hl) with hlx | hly
          · exact ihx.2 (hmem_vcW _ l hlx z (List.mem_toFinset.mp hzl))
          · exact ihy.2 (hmem_vcW _ l hly z (List.mem_toFinset.mp hzl))
    | smul r x ihx =>
        rw [hEW_inf.2.2.1 r x]
        constructor
        · intro c hc
          rcases Finset.mem_image.mp hc with ⟨l, hl, rfl⟩
          rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
          have hlx : l ∈ (embedW_inf x).coeff.support := by
            rw [MonoidAlgebra.coeff_smul] at hl
            exact Finsupp.support_smul hl
          exact Finf.mul_mem r.2 (ihx.1 (hmem_scW _ l hlx))
        · intro z hz
          rcases Finset.mem_biUnion.mp hz with ⟨l, hl, hzl⟩
          rw [MonoidAlgebra.coeff_smul] at hl
          exact ihx.2 (hmem_vcW _ l (Finsupp.support_smul hl) z (List.mem_toFinset.mp hzl))
  have hNoeth_inf : IsNoetherianRing U_inf := by
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    by_contra hnotFG
    have hex_next : ∀ (m : ℕ) (f : Fin m → U_inf), (∀ i, f i ∈ I) →
        ∃ y : U_inf, y ∈ I ∧ y ∉ Ideal.span (Set.range f) := by
      intro m f hfI
      by_contra hall
      push_neg at hall
      have hle : I ≤ Ideal.span (Set.range f) := fun y hy => hall y hy
      have heq : Ideal.span (Set.range f) = I :=
        le_antisymm (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hfI i)) hle
      exact hnotFG (heq ▸ Submodule.fg_span (Set.finite_range f))
    let build : ∀ m : ℕ, { f : Fin m → U_inf //
        (∀ i : Fin m, f i ∈ I) ∧
        (∀ i : Fin m, f i ∉ Ideal.span (Set.range fun j : Fin i.1 => f ⟨j.1, j.2.trans i.2⟩)) } :=
      Nat.rec ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩ fun m prev =>
        let hex := hex_next m prev.1 prev.2.1
        let y : U_inf := Classical.choose hex
        let hy := Classical.choose_spec hex
        let sn : Fin (m + 1) → U_inf := fun i =>
          if h : i.1 < m then prev.1 ⟨i.1, h⟩ else y
        ⟨sn, ⟨fun i => by
          dsimp [sn]
          split_ifs with h
          · exact prev.2.1 ⟨i.1, h⟩
          · exact hy.1,
          fun i => by
          by_cases hi : i.1 < m
          · have hprev := prev.2.2 ⟨i.1, hi⟩
            have hsn_i : sn i = prev.1 ⟨i.1, hi⟩ := dif_pos hi
            have hrange_eq : (Set.range fun k : Fin i.1 => sn ⟨k.1, k.2.trans i.2⟩) =
                (Set.range fun k : Fin i.1 => prev.1 ⟨k.1, k.2.trans hi⟩) := by
              ext z; constructor
              · rintro ⟨k, rfl⟩
                refine ⟨k, ?_⟩
                dsimp only [sn]
                rw [dif_pos (k.2.trans hi)]
              · rintro ⟨k, rfl⟩
                refine ⟨k, ?_⟩
                dsimp only [sn]
                rw [dif_pos (k.2.trans hi)]
            rw [hsn_i, hrange_eq]
            exact hprev
          · have him : i.1 = m := by omega
            have hsn_i : sn i = y := dif_neg hi
            have hrange_eq : (Set.range fun k : Fin i.1 => sn ⟨k.1, k.2.trans i.2⟩) =
                Set.range prev.1 := by
              ext z; constructor
              · rintro ⟨k, rfl⟩
                have hkm : k.1 < m := by omega
                refine ⟨⟨k.1, hkm⟩, ?_⟩
                dsimp only [sn]
                rw [dif_pos hkm]
              · rintro ⟨k, rfl⟩
                have hki : k.1 < i.1 := by omega
                refine ⟨⟨k.1, hki⟩, ?_⟩
                dsimp only [sn]
                rw [dif_pos k.2]
            rw [hsn_i, hrange_eq]
            exact hy.2⟩⟩
    let xSeq : ℕ → U_inf := fun m => (build (m + 1)).1 (Fin.last m)
    have hxSeq_consistent : ∀ (m k : ℕ) (hk : k < m),
        (build m).1 ⟨k, hk⟩ = xSeq k := by
      intro m
      induction m with
      | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
      | succ m ih =>
          intro k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · change (if h : k < m then (build m).1 ⟨k, h⟩ else _) = xSeq k
            rw [dif_pos hlt]
            exact ih k hlt
          · rfl
    have hxSeq_not_mem : ∀ m : ℕ,
        xSeq m ∉ Ideal.span (Set.range fun j : Fin m => xSeq j.1) := by
      intro m
      have hprop := (build (m + 1)).2.2 (Fin.last m)
      have hr : (Set.range fun j : Fin (Fin.last m).1 =>
          (build (m + 1)).1 ⟨j.1, j.2.trans (Fin.last m).2⟩) =
          (Set.range fun j : Fin m => xSeq j.1) := by
        ext z; constructor
        · rintro ⟨j, rfl⟩
          exact ⟨j, (hxSeq_consistent (m + 1) j.1 (j.2.trans (Nat.lt_succ_self m))).symm⟩
        · rintro ⟨j, rfl⟩
          exact ⟨j, hxSeq_consistent (m + 1) j.1 (j.2.trans (Nat.lt_succ_self m))⟩
      rwa [hr] at hprop
    let Jchain : ℕ →o Ideal U_KL :=
      { toFun := fun m => Ideal.span ((Finset.range m).image (fun i => embedU (xSeq i)) : Set U_KL)
        monotone' := fun m₁ m₂ h =>
          Ideal.span_mono (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono h))) }
    obtain ⟨M, hM⟩ := monotone_stabilizes_iff_noetherian.mpr hNoeth Jchain
    have hmemM : embedU (xSeq M) ∈ Jchain M := by
      rw [hM (M + 1) (Nat.le_succ M)]
      exact Ideal.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self M))))
    have hlin_comb : ∀ z ∈ Jchain M, ∃ u' : Fin M → U_KL,
        z = ∑ i : Fin M, u' i * embedU (xSeq i.1) := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · intro y hy
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨k, hk, rfl⟩
        let kFin : Fin M := ⟨k, Finset.mem_range.mp hk⟩
        refine ⟨fun i => if i = kFin then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single kFin]
        · simp [kFin]
        · intro i _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ kFin))
      · exact ⟨0, by simp⟩
      · rintro y₁ y₂ _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
        refine ⟨u₁ + u₂, ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [add_mul]
      · rintro r y _ ⟨u₁, rfl⟩
        refine ⟨fun i => r * u₁ i, ?_⟩
        rw [smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc]
    obtain ⟨u', hu'⟩ := hlin_comb _ hmemM
    let wInf : ℕ → W_inf := fun k => Classical.choose (hsurjInf (xSeq k))
    have hwInf : ∀ k : ℕ, ψInf (wInf k) = xSeq k := fun k => Classical.choose_spec (hsurjInf (xSeq k))
    let uKL : Fin M → W_KL := fun i => Classical.choose (hsurjKL (u' i))
    have huKL : ∀ i : Fin M, ψKL (uKL i) = u' i := fun i => Classical.choose_spec (hsurjKL (u' i))
    let q₀ : TupKL := ⟨M, (fun i => embedW_inf (wInf i.1), embedW_inf (wInf M))⟩
    have hsolv₀ : SolvableKL q₀ := by
      refine ⟨uKL, ?_⟩
      dsimp [q₀]
      rw [map_sub, map_sum]
      have hsum_eq : (∑ x : Fin M, ψKL (uKL x * embedW_inf (wInf x.1))) =
          ∑ x : Fin M, u' x * embedU (xSeq x.1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, huKL i, ← hcompat (wInf i.1), hwInf]
      rw [hsum_eq, ← hcompat (wInf M), hwInf M, hu', sub_self]
    -- Find common stage N where all scalars & vectors of q₀ live!
    let allSc : Finset K :=
      scW q₀.2.2 ∪ (Finset.univ : Finset (Fin M)).biUnion (fun i => scW (q₀.2.1 i))
    let allVc : Finset L :=
      vcW q₀.2.2 ∪ (Finset.univ : Finset (Fin M)).biUnion (fun i => vcW (q₀.2.1 i))
    have hallSc_inf : ∀ c ∈ allSc, c ∈ Finf := by
      intro c hc
      rcases Finset.mem_union.mp hc with hc1 | hc2
      · exact (hEW_sc_vc (wInf M)).1 hc1
      · rcases Finset.mem_biUnion.mp hc2 with ⟨i, _, hci⟩
        exact (hEW_sc_vc (wInf i.1)).1 hci
    have hallVc_inf : ∀ x ∈ allVc, x ∈ Minf := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact (hEW_sc_vc (wInf M)).2 hx1
      · rcases Finset.mem_biUnion.mp hx2 with ⟨i, _, hxi⟩
        exact (hEW_sc_vc (wInf i.1)).2 hxi
    choose nSc hnSc using fun c : allSc => hFinf_union c.1 (hallSc_inf c.1 c.2)
    choose nVc hnVc using fun x : allVc => hMinf_union x.1 (hallVc_inf x.1 x.2)
    let N : ℕ := allSc.attach.sup nSc ⊔ allVc.attach.sup nVc
    have hinFM_N : inFM (Fn N) (Mn_set N) q₀ := by
      refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
      · intro c hc
        have hmem : c ∈ allSc := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩)
        exact hFn_mono (le_trans (Finset.le_sup (f := nSc) (Finset.mem_attach _ ⟨c, hmem⟩)) le_sup_left)
          (hnSc ⟨c, hmem⟩)
      · intro x hx
        have hmem : x ∈ allVc := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
        exact hMn_mono (le_trans (Finset.le_sup (f := nVc) (Finset.mem_attach _ ⟨x, hmem⟩)) le_sup_right)
          (hnVc ⟨x, hmem⟩)
      · intro c hc
        have hmem : c ∈ allSc := Finset.mem_union_left _ hc
        exact hFn_mono (le_trans (Finset.le_sup (f := nSc) (Finset.mem_attach _ ⟨c, hmem⟩)) le_sup_left)
          (hnSc ⟨c, hmem⟩)
      · intro x hx
        have hmem : x ∈ allVc := Finset.mem_union_left _ hx
        exact hMn_mono (le_trans (Finset.le_sup (f := nVc) (Finset.mem_attach _ ⟨x, hmem⟩)) le_sup_right)
          (hnVc ⟨x, hmem⟩)
    have hwitSc_inf : (witSc q₀ hsolv₀ : Set K) ⊆ Finf := by
      intro c hc
      apply Subfield.subset_closure
      refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
      simp only [seq, Function.iterate_succ_apply']
      exact Or.inr (Set.mem_iUnion.mpr ⟨q₀, Set.mem_iUnion.mpr ⟨hinFM_N, Set.mem_iUnion.mpr ⟨hsolv₀, hc⟩⟩⟩)
    have hwitVc_inf : (witVc q₀ hsolv₀ : Set L) ⊆ Minf := by
      intro x hx
      apply LieSubalgebra.subset_lieSpan
      refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
      simp only [seq, Function.iterate_succ_apply']
      exact Or.inr (Set.mem_iUnion.mpr ⟨q₀, Set.mem_iUnion.mpr ⟨hinFM_N, Set.mem_iUnion.mpr ⟨hsolv₀, hx⟩⟩⟩)
    -- Lift uWit, laWit, lsWit, llWit back to W_inf!
    have hu_lift : ∀ i : Fin M, ∃ u₀ : W_inf, embedW_inf u₀ = uWit q₀ hsolv₀ i := by
      intro i
      refine hEW_inf.2.2.2 (uWit q₀ hsolv₀ i) (fun l hl => hwitSc_inf ?_) (fun l hl x hx => hwitVc_inf ?_)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem_scW _ l hl⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem_vcW _ l hl x hx⟩)))
    choose u₀ hu₀ using hu_lift
    have hla_lift : ∀ t : {x // x ∈ laWit q₀ hsolv₀},
        ∃ t₀ : W_inf × Minf × Minf × W_inf,
          embedW_inf t₀.1 = t.1.1 ∧ t₀.2.1.1 = t.1.2.1 ∧ t₀.2.2.1.1 = t.1.2.2.1 ∧
            embedW_inf t₀.2.2.2 = t.1.2.2.2 := by
      intro ⟨t, ht⟩
      have ht_fin : t ∈ (laWit q₀ hsolv₀).toFinset := List.mem_toFinset.mpr ht
      have hsc1 : ∀ l ∈ t.1.coeff.support, t.1.coeff l ∈ Finf := fun l hl => hwitSc_inf <|
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_union_left _ (hmem_scW _ l hl)⟩)))
      have hvc1 : ∀ l ∈ t.1.coeff.support, ∀ x ∈ FreeMonoid.toList l, x ∈ Minf := fun l hl x hx => hwitVc_inf <|
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (hmem_vcW _ l hl x hx)))⟩)))
      have hsc2 : ∀ l ∈ t.2.2.2.coeff.support, t.2.2.2.coeff l ∈ Finf := fun l hl => hwitSc_inf <|
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_union_right _ (hmem_scW _ l hl)⟩)))
      have hvc2 : ∀ l ∈ t.2.2.2.coeff.support, ∀ x ∈ FreeMonoid.toList l, x ∈ Minf := fun l hl x hx => hwitVc_inf <|
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (hmem_vcW _ l hl x hx)))⟩)))
      have hx1 : t.2.1 ∈ Minf := hwitVc_inf <|
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_self _ _⟩)))
      have hx2 : t.2.2.1 ∈ Minf := hwitVc_inf <|
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)))
      obtain ⟨w₁, hw₁⟩ := hEW_inf.2.2.2 t.1 hsc1 hvc1
      obtain ⟨w₂, hw₂⟩ := hEW_inf.2.2.2 t.2.2.2 hsc2 hvc2
      exact ⟨(w₁, ⟨t.2.1, hx1⟩, ⟨t.2.2.1, hx2⟩, w₂), hw₁, rfl, rfl, hw₂⟩
    choose fa₀ hfa₀ using hla_lift
    have hls_lift : ∀ t : {x // x ∈ lsWit q₀ hsolv₀},
        ∃ t₀ : W_inf × Finf × Minf × W_inf,
          embedW_inf t₀.1 = t.1.1 ∧ t₀.2.1.1 = t.1.2.1 ∧ t₀.2.2.1.1 = t.1.2.2.1 ∧
            embedW_inf t₀.2.2.2 = t.1.2.2.2 := by
      intro ⟨t, ht⟩
      have ht_fin : t ∈ (lsWit q₀ hsolv₀).toFinset := List.mem_toFinset.mpr ht
      have hsc1 : ∀ l ∈ t.1.coeff.support, t.1.coeff l ∈ Finf := fun l hl => hwitSc_inf <|
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_of_mem (Finset.mem_union_left _ (hmem_scW _ l hl))⟩))
      have hvc1 : ∀ l ∈ t.1.coeff.support, ∀ x ∈ FreeMonoid.toList l, x ∈ Minf := fun l hl x hx => hwitVc_inf <|
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_of_mem (Finset.mem_union_left _ (hmem_vcW _ l hl x hx))⟩))
      have hsc2 : ∀ l ∈ t.2.2.2.coeff.support, t.2.2.2.coeff l ∈ Finf := fun l hl => hwitSc_inf <|
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_of_mem (Finset.mem_union_right _ (hmem_scW _ l hl))⟩))
      have hvc2 : ∀ l ∈ t.2.2.2.coeff.support, ∀ x ∈ FreeMonoid.toList l, x ∈ Minf := fun l hl x hx => hwitVc_inf <|
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_of_mem (Finset.mem_union_right _ (hmem_vcW _ l hl x hx))⟩))
      have hr : t.2.1 ∈ Finf := hwitSc_inf <|
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_self _ _⟩))
      have hx : t.2.2.1 ∈ Minf := hwitVc_inf <|
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_self _ _⟩))
      obtain ⟨w₁, hw₁⟩ := hEW_inf.2.2.2 t.1 hsc1 hvc1
      obtain ⟨w₂, hw₂⟩ := hEW_inf.2.2.2 t.2.2.2 hsc2 hvc2
      exact ⟨(w₁, ⟨t.2.1, hr⟩, ⟨t.2.2.1, hx⟩, w₂), hw₁, rfl, rfl, hw₂⟩
    choose fs₀ hfs₀ using hls_lift
    have hll_lift : ∀ t : {x // x ∈ llWit q₀ hsolv₀},
        ∃ t₀ : W_inf × Minf × Minf × W_inf,
          embedW_inf t₀.1 = t.1.1 ∧ t₀.2.1.1 = t.1.2.1 ∧ t₀.2.2.1.1 = t.1.2.2.1 ∧
            embedW_inf t₀.2.2.2 = t.1.2.2.2 := by
      intro ⟨t, ht⟩
      have ht_fin : t ∈ (llWit q₀ hsolv₀).toFinset := List.mem_toFinset.mpr ht
      have hsc1 : ∀ l ∈ t.1.coeff.support, t.1.coeff l ∈ Finf := fun l hl => hwitSc_inf <|
        Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_union_left _ (hmem_scW _ l hl)⟩)
      have hvc1 : ∀ l ∈ t.1.coeff.support, ∀ x ∈ FreeMonoid.toList l, x ∈ Minf := fun l hl x hx => hwitVc_inf <|
        Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (hmem_vcW _ l hl x hx)))⟩)
      have hsc2 : ∀ l ∈ t.2.2.2.coeff.support, t.2.2.2.coeff l ∈ Finf := fun l hl => hwitSc_inf <|
        Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_union_right _ (hmem_scW _ l hl)⟩)
      have hvc2 : ∀ l ∈ t.2.2.2.coeff.support, ∀ x ∈ FreeMonoid.toList l, x ∈ Minf := fun l hl x hx => hwitVc_inf <|
        Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (hmem_vcW _ l hl x hx)))⟩)
      have hx1 : t.2.1 ∈ Minf := hwitVc_inf <|
        Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_self _ _⟩)
      have hx2 : t.2.2.1 ∈ Minf := hwitVc_inf <|
        Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, ht_fin, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)
      obtain ⟨w₁, hw₁⟩ := hEW_inf.2.2.2 t.1 hsc1 hvc1
      obtain ⟨w₂, hw₂⟩ := hEW_inf.2.2.2 t.2.2.2 hsc2 hvc2
      exact ⟨(w₁, ⟨t.2.1, hx1⟩, ⟨t.2.2.1, hx2⟩, w₂), hw₁, rfl, rfl, hw₂⟩
    choose fl₀ hfl₀ using hll_lift
    let la₀ := (laWit q₀ hsolv₀).attach.map fa₀
    let ls₀ := (lsWit q₀ hsolv₀).attach.map fs₀
    let ll₀ := (llWit q₀ hsolv₀).attach.map fl₀
    have hψInf_zero : ψInf (wInf M - ∑ i : Fin M, u₀ i * wInf i.1) = 0 := by
      rw [hkerInf]
      refine ⟨la₀, ls₀, ll₀, hEW_inf.1 ?_⟩
      rw [map_sub, map_sum, map_add, map_add, map_list_sum, map_list_sum, map_list_sum]
      have hsum_lhs : (∑ x : Fin M, embedW_inf (u₀ x * wInf x.1)) =
          ∑ x : Fin M, uWit q₀ hsolv₀ x * q₀.2.1 x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hu₀ i]
      rw [hsum_lhs]
      change q₀.2.2 - ∑ x : Fin M, uWit q₀ hsolv₀ x * q₀.2.1 x = _
      rw [hWit_eq q₀ hsolv₀]
      have hmap_a : (la₀.map fun t => t.1 *
            (MonoidAlgebra.of Finf _ (FreeMonoid.of (t.2.1 + t.2.2.1)) -
              MonoidAlgebra.of Finf _ (FreeMonoid.of t.2.1) -
              MonoidAlgebra.of Finf _ (FreeMonoid.of t.2.2.1)) * t.2.2.2).map embedW_inf =
          (laWit q₀ hsolv₀).map fun t => t.1 *
            (MonoidAlgebra.of K _ (FreeMonoid.of (t.2.1 + t.2.2.1)) -
              MonoidAlgebra.of K _ (FreeMonoid.of t.2.1) -
              MonoidAlgebra.of K _ (FreeMonoid.of t.2.2.1)) * t.2.2.2 := by
        dsimp only [la₀]
        conv_rhs => rw [← List.attach_map_subtype_val (laWit q₀ hsolv₀)]
        rw [List.map_map, List.map_map, List.map_map]
        refine List.map_congr_left fun t _ => ?_
        rcases hfa₀ t with ⟨h1, h2, h3, h4⟩
        simp only [Function.comp_apply, map_mul, map_sub]
        rw [h1, h4, hEW_inf.2.1, hEW_inf.2.1, hEW_inf.2.1]
        change _ * (MonoidAlgebra.of K _ (FreeMonoid.of ((fa₀ t).2.1.1 + (fa₀ t).2.2.1.1)) - _ - _) * _ = _
        rw [h2, h3]
      have hmap_s : (ls₀.map fun t => t.1 *
            (MonoidAlgebra.of Finf _ (FreeMonoid.of (t.2.1 • t.2.2.1)) -
              t.2.1 • MonoidAlgebra.of Finf _ (FreeMonoid.of t.2.2.1)) * t.2.2.2).map embedW_inf =
          (lsWit q₀ hsolv₀).map fun t => t.1 *
            (MonoidAlgebra.of K _ (FreeMonoid.of (t.2.1 • t.2.2.1)) -
              t.2.1 • MonoidAlgebra.of K _ (FreeMonoid.of t.2.2.1)) * t.2.2.2 := by
        dsimp only [ls₀]
        conv_rhs => rw [← List.attach_map_subtype_val (lsWit q₀ hsolv₀)]
        rw [List.map_map, List.map_map, List.map_map]
        refine List.map_congr_left fun t _ => ?_
        rcases hfs₀ t with ⟨h1, h2, h3, h4⟩
        simp only [Function.comp_apply, map_mul, map_sub]
        rw [h1, h4, hEW_inf.2.2.1, hEW_inf.2.1, hEW_inf.2.1]
        change _ * (MonoidAlgebra.of K _ (FreeMonoid.of ((fs₀ t).2.1.1 • (fs₀ t).2.2.1.1)) -
          (fs₀ t).2.1.1 • _) * _ = _
        rw [h2, h3]
      have hmap_l : (ll₀.map fun t => t.1 *
            (MonoidAlgebra.of Finf _ (FreeMonoid.of ⁅t.2.1, t.2.2.1⁆) -
              (MonoidAlgebra.of Finf _ (FreeMonoid.of t.2.1) *
                MonoidAlgebra.of Finf _ (FreeMonoid.of t.2.2.1) -
               MonoidAlgebra.of Finf _ (FreeMonoid.of t.2.2.1) *
                MonoidAlgebra.of Finf _ (FreeMonoid.of t.2.1))) * t.2.2.2).map embedW_inf =
          (llWit q₀ hsolv₀).map fun t => t.1 *
            (MonoidAlgebra.of K _ (FreeMonoid.of ⁅t.2.1, t.2.2.1⁆) -
              (MonoidAlgebra.of K _ (FreeMonoid.of t.2.1) *
                MonoidAlgebra.of K _ (FreeMonoid.of t.2.2.1) -
               MonoidAlgebra.of K _ (FreeMonoid.of t.2.2.1) *
                MonoidAlgebra.of K _ (FreeMonoid.of t.2.1))) * t.2.2.2 := by
        dsimp only [ll₀]
        conv_rhs => rw [← List.attach_map_subtype_val (llWit q₀ hsolv₀)]
        rw [List.map_map, List.map_map, List.map_map]
        refine List.map_congr_left fun t _ => ?_
        rcases hfl₀ t with ⟨h1, h2, h3, h4⟩
        simp only [Function.comp_apply, map_mul, map_sub]
        rw [h1, h4, hEW_inf.2.1, hEW_inf.2.1, hEW_inf.2.1]
        change _ * (MonoidAlgebra.of K _ (FreeMonoid.of ⁅(fl₀ t).2.1.1, (fl₀ t).2.2.1.1⁆) - _) * _ = _
        rw [h2, h3]
      rw [hmap_a, hmap_s, hmap_l]
    have hxM_eq : xSeq M = ∑ i : Fin M, ψInf (u₀ i) * xSeq i.1 := by
      rw [map_sub, map_sum, hwInf M] at hψInf_zero
      have hs : (∑ x : Fin M, ψInf (u₀ x * wInf x.1)) = ∑ x : Fin M, ψInf (u₀ x) * xSeq x.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hwInf]
      rw [hs] at hψInf_zero
      exact sub_eq_zero.mp hψInf_zero
    have hxM_in : xSeq M ∈ Ideal.span (Set.range fun j : Fin M => xSeq j.1) := by
      rw [hxM_eq]
      refine Submodule.sum_mem _ fun i _ => ?_
      change ψInf (u₀ i) • xSeq i.1 ∈ _
      exact Submodule.smul_mem _ _ (Ideal.subset_span ⟨i, rfl⟩)
    exact hxSeq_not_mem M hxM_in
  exact shrink_to_type0 Finf Minf hNoeth_inf hMinf_not_fin

lemma exists_uea_map {K : Type*} {L₁ L₂ : Type*} [CommRing K]
    [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (f : L₁ →ₗ⁅K⁆ L₂) :
    ∃ F : UniversalEnvelopingAlgebra K L₁ →ₐ[K] UniversalEnvelopingAlgebra K L₂,
      (∀ x : L₁, F (UniversalEnvelopingAlgebra.ι K x) = UniversalEnvelopingAlgebra.ι K (f x)) ∧
      (Function.Surjective f → Function.Surjective F) := by
  letI : LieRing (UniversalEnvelopingAlgebra K L₂) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (UniversalEnvelopingAlgebra K L₂) := LieAlgebra.ofAssociativeAlgebra
  let F : UniversalEnvelopingAlgebra K L₁ →ₐ[K] UniversalEnvelopingAlgebra K L₂ :=
    UniversalEnvelopingAlgebra.lift K ((UniversalEnvelopingAlgebra.ι K).comp f)
  refine ⟨F, fun x => by simp [F], fun hf => ?_⟩
  suffices htop : F.range = ⊤ by
    intro y
    have hy : y ∈ F.range := by rw [htop]; trivial
    rcases hy with ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  have hmem : ∀ x : L₂, UniversalEnvelopingAlgebra.ι K x ∈ F.range := by
    intro x
    obtain ⟨x₁, rfl⟩ := hf x
    exact ⟨UniversalEnvelopingAlgebra.ι K x₁, by simp [F]⟩
  letI : LieRing F.range := LieRing.ofAssociativeRing
  letI : LieAlgebra K F.range := LieAlgebra.ofAssociativeAlgebra
  let g : L₂ →ₗ⁅K⁆ F.range :=
    { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι K x, hmem x⟩
      map_add' := fun x y => Subtype.ext (map_add (UniversalEnvelopingAlgebra.ι K) x y)
      map_smul' := fun c x => Subtype.ext (map_smul (UniversalEnvelopingAlgebra.ι K) c x)
      map_lie' := fun {x y} => Subtype.ext (LieHom.map_lie (UniversalEnvelopingAlgebra.ι K) x y) }
  let S : UniversalEnvelopingAlgebra K L₂ →ₐ[K] F.range := UniversalEnvelopingAlgebra.lift K g
  have hcomp : F.range.val.comp S = AlgHom.id K (UniversalEnvelopingAlgebra K L₂) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    simp [S, g]
  rw [eq_top_iff]
  intro y _
  have hy : (F.range.val.comp S) y = y := by rw [hcomp]; rfl
  rw [← hy]
  exact (S y).2

lemma isNoetherian_uea_of_surjective {K : Type*} {L₁ L₂ : Type*} [CommRing K]
    [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (f : L₁ →ₗ⁅K⁆ L₂) (hf : Function.Surjective f)
    (hN : IsNoetherianRing (UniversalEnvelopingAlgebra K L₁)) :
    IsNoetherianRing (UniversalEnvelopingAlgebra K L₂) := by
  obtain ⟨F, _, hsurj⟩ := exists_uea_map f
  exact isNoetherianRing_of_surjective _ _ F.toRingHom (hsurj hf)

lemma finite_of_isLieAbelian_of_noetherian {K : Type*} {A : Type*} [Field K]
    [LieRing A] [LieAlgebra K A] [IsLieAbelian A]
    (hN : IsNoetherianRing (UniversalEnvelopingAlgebra K A)) :
    Module.Finite K A := by
  classical
  letI : LieRing (Module.End K (K × A)) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (Module.End K (K × A)) := LieAlgebra.ofAssociativeAlgebra
  let f : A →ₗ⁅K⁆ Module.End K (K × A) :=
    { toFun := fun a => LinearMap.prod 0 ((LinearMap.fst K K A).smulRight a)
      map_add' := fun x y => by
        apply LinearMap.ext; rintro ⟨r, m⟩; ext <;> simp [smul_add]
      map_smul' := fun c x => by
        apply LinearMap.ext; rintro ⟨r, m⟩; ext
        · simp
        · simp [smul_comm r c x]
      map_lie' := fun {x y} => by
        rw [trivial_lie_zero A A x y]
        apply LinearMap.ext; rintro ⟨r, m⟩; ext <;> simp [LieRing.of_associative_ring_bracket] }
  let Φ : UniversalEnvelopingAlgebra K A →ₐ[K] Module.End K (K × A) :=
    UniversalEnvelopingAlgebra.lift K f
  let B : Subalgebra K (Module.End K (K × A)) :=
    { carrier := {T | ∀ (r : K) (m : A),
        T (r, m) = ((T (1, 0)).1 * r, (T (1, 0)).1 • m + r • (T (1, 0)).2)}
      mul_mem' := fun {T₁ T₂} h₁ h₂ r m => by
        change T₁ (T₂ (r, m)) = ((T₁ (T₂ (1, 0))).1 * r,
          (T₁ (T₂ (1, 0))).1 • m + r • (T₁ (T₂ (1, 0))).2)
        have h20 : T₂ (1, 0) = ((T₂ (1, 0)).1, (T₂ (1, 0)).2) := by ext <;> rfl
        rw [h₂ r m, h₁ ((T₂ (1, 0)).1 * r) ((T₂ (1, 0)).1 • m + r • (T₂ (1, 0)).2)]
        conv_rhs => rw [h20, h₁ ((T₂ (1, 0)).1) ((T₂ (1, 0)).2)]
        ext
        · simp [mul_assoc]
        · simp only [Prod.snd_add, smul_add, mul_smul, zero_smul, add_zero, mul_one]
          rw [smul_comm ((T₁ (1, 0)).1) r ((T₂ (1, 0)).2),
            smul_comm ((T₂ (1, 0)).1) r ((T₁ (1, 0)).2), add_assoc]
      one_mem' := fun r m => by simp
      add_mem' := fun {T₁ T₂} h₁ h₂ r m => by
        change T₁ (r, m) + T₂ (r, m) = _
        rw [h₁ r m, h₂ r m]
        ext <;> simp [add_mul, add_smul, add_assoc, add_left_comm, add_comm]
      zero_mem' := fun r m => by ext <;> simp
      algebraMap_mem' := fun c r m => by
        ext <;> simp [Algebra.algebraMap_eq_smul_one] }
  have hΦB : ∀ u : UniversalEnvelopingAlgebra K A, Φ u ∈ B := by
    letI : LieRing B := LieRing.ofAssociativeRing
    letI : LieAlgebra K B := LieAlgebra.ofAssociativeAlgebra
    have hfB : ∀ a : A, f a ∈ B := fun a r m => by simp [f]
    let fB : A →ₗ⁅K⁆ B :=
      { toFun := fun a => ⟨f a, hfB a⟩
        map_add' := fun x y => Subtype.ext (map_add f x y)
        map_smul' := fun c x => Subtype.ext (map_smul f c x)
        map_lie' := fun {x y} => Subtype.ext (LieHom.map_lie f x y) }
    let Ψ : UniversalEnvelopingAlgebra K A →ₐ[K] B := UniversalEnvelopingAlgebra.lift K fB
    have heq : B.val.comp Ψ = Φ := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro a
      change B.val (Ψ (UniversalEnvelopingAlgebra.ι K a)) = Φ (UniversalEnvelopingAlgebra.ι K a)
      rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl
    intro u
    rw [← heq]
    exact (Ψ u).2
  let J : Ideal (UniversalEnvelopingAlgebra K A) :=
    { carrier := {u | (Φ u (1, 0)).1 = 0}
      add_mem' := fun {x y} hx hy => by
        have hx' : (Φ x (1, 0)).1 = 0 := hx
        have hy' : (Φ y (1, 0)).1 = 0 := hy
        change (Φ (x + y) (1, 0)).1 = 0
        rw [map_add, LinearMap.add_apply, Prod.fst_add, hx', hy', add_zero]
      zero_mem' := by simp
      smul_mem' := fun u {x} hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, Module.End.mul_apply]
        have hxp : Φ x (1, 0) = ((Φ x (1, 0)).1, (Φ x (1, 0)).2) := by ext <;> rfl
        rw [hxp, hΦB u ((Φ x (1, 0)).1) ((Φ x (1, 0)).2), hx, mul_zero] }
  have hJ_fg : J.FG := IsNoetherian.noetherian J
  obtain ⟨s, hs⟩ := hJ_fg
  refine Module.Finite.of_surjective
    (Fintype.linearCombination K (fun g : s => (Φ g.1 (1, 0)).2)) ?_
  intro a
  have haJ : UniversalEnvelopingAlgebra.ι K a ∈ J := by
    change (Φ (UniversalEnvelopingAlgebra.ι K a) (1, 0)).1 = 0
    simp [Φ, f]
  rw [← hs] at haJ
  have hmul_snd : ∀ (u x : UniversalEnvelopingAlgebra K A), x ∈ J →
      (Φ (u * x) (1, 0)).2 = (Φ u (1, 0)).1 • (Φ x (1, 0)).2 := by
    intro u x hx
    have hx' : (Φ x (1, 0)).1 = 0 := hx
    simp only [map_mul, Module.End.mul_apply]
    have hxp : Φ x (1, 0) = ((Φ x (1, 0)).1, (Φ x (1, 0)).2) := by ext <;> rfl
    rw [hxp, hΦB u ((Φ x (1, 0)).1) ((Φ x (1, 0)).2), hx', zero_smul, add_zero]
  have hspan : ∀ z ∈ Ideal.span (s : Set (UniversalEnvelopingAlgebra K A)),
      ∃ c : s → K, (Φ z (1, 0)).2 = ∑ g : s, c g • (Φ g.1 (1, 0)).2 := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · intro x hx
      refine ⟨fun g => if g.1 = x then 1 else 0, ?_⟩
      classical
      rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp
      · intro b _ hb
        have hne : b.1 ≠ x := fun h => hb (Subtype.ext h)
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · exact ⟨0, by simp⟩
    · intro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
      refine ⟨cx + cy, ?_⟩
      rw [map_add, LinearMap.add_apply, Prod.snd_add, hcx, hcy, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Pi.add_apply, add_smul]
    · intro u x hxJ ⟨cx, hcx⟩
      have hxJ' : x ∈ J := by rw [← hs]; exact hxJ
      refine ⟨fun g => (Φ u (1, 0)).1 * cx g, ?_⟩
      rw [smul_eq_mul, hmul_snd u x hxJ', hcx, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [mul_smul]
  obtain ⟨c, hc⟩ := hspan _ haJ
  refine ⟨c, ?_⟩
  rw [Fintype.linearCombination_apply]
  have hsnd : (Φ (UniversalEnvelopingAlgebra.ι K a) (1, 0)).2 = a := by
    simp [Φ, f]
  exact hc.symm.trans hsnd

lemma quot_lieHom {K : Type*} {L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) :
    ∃ π : L →ₗ⁅K⁆ L ⧸ I, Function.Surjective π ∧ ∀ x : L, π x = 0 ↔ x ∈ I := by
  let π : L →ₗ⁅K⁆ L ⧸ I :=
    { I.toSubmodule.mkQ with
      toFun := LieSubmodule.Quotient.mk
      map_lie' := fun {_ _} => rfl }
  exact ⟨π, Quot.mk_surjective, fun x => Submodule.Quotient.mk_eq_zero I.toSubmodule⟩

lemma abelian_quot_derivedSeries_one {K : Type*} {L : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] :
    IsLieAbelian (L ⧸ LieAlgebra.derivedSeries K L 1) := by
  obtain ⟨π, hsurj, hker⟩ := quot_lieHom (LieAlgebra.derivedSeries K L 1)
  refine ⟨fun x y => ?_⟩
  obtain ⟨u, rfl⟩ := hsurj x
  obtain ⟨v, rfl⟩ := hsurj y
  rw [← LieHom.map_lie, hker]
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie ( trivial : u ∈ (⊤ : LieIdeal K L) ) ( trivial : v ∈ ⊤ )

lemma finite_abelianization_of_noetherian {K : Type*} {L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L]
    (hN : IsNoetherianRing (UniversalEnvelopingAlgebra K L)) :
    Module.Finite K (L ⧸ LieAlgebra.derivedSeries K L 1) := by
  obtain ⟨π, hsurj, _⟩ := quot_lieHom (LieAlgebra.derivedSeries K L 1)
  haveI : IsLieAbelian (L ⧸ LieAlgebra.derivedSeries K L 1) := abelian_quot_derivedSeries_one
  exact finite_of_isLieAbelian_of_noetherian (isNoetherian_uea_of_surjective π hsurj hN)

lemma finite_of_solvable_type0 (h1 : H1) {K : Type} {L : Type} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [LieAlgebra.IsSolvable L]
    (hN : IsNoetherianRing (UniversalEnvelopingAlgebra K L)) :
    Module.Finite K L := by
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable K L
  suffices ∀ (n : ℕ) (M : Type) [LieRing M] [LieAlgebra K M],
      LieAlgebra.derivedSeries K M n = ⊥ →
      IsNoetherianRing (UniversalEnvelopingAlgebra K M) → Module.Finite K M by
    exact this k L hk hN
  intro n
  induction n with
  | zero =>
      intro M _ _ h0 _
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero] at h0
      haveI : Subsingleton M := by
        refine ⟨fun x y => ?_⟩
        have hx : x ∈ (⊤ : LieIdeal K M) := trivial
        have hy : y ∈ (⊤ : LieIdeal K M) := trivial
        rw [h0, LieSubmodule.mem_bot] at hx hy
        rw [hx, hy]
      exact inferInstance
  | succ n ih =>
      intro M _ _ hsn hNM
      set I : LieIdeal K M := LieAlgebra.derivedSeries K M 1
      have hNI : IsNoetherianRing (UniversalEnvelopingAlgebra K I) := h1.2 K M hNM I.toLieSubalgebra
      have hdsI : LieAlgebra.derivedSeries K I n = ⊥ := by
        rw [LieIdeal.derivedSeries_eq_bot_iff]
        rw [LieAlgebra.derivedSeries_def] at hsn
        have hadd := LieAlgebra.derivedSeriesOfIdeal_add (R := K) (L := M) (⊤ : LieIdeal K M) n 1
        rw [← LieAlgebra.derivedSeries_def] at hadd
        rwa [← hadd]
      haveI : Module.Finite K I := ih I hdsI hNI
      haveI : Module.Finite K (M ⧸ I) := finite_abelianization_of_noetherian hNM
      haveI : Module.Finite K I.toSubmodule := ‹Module.Finite K I›
      haveI : Module.Finite K (M ⧸ I.toSubmodule) := ‹Module.Finite K (M ⧸ I)›
      exact Module.Finite.of_submodule_quotient I.toSubmodule

lemma wellFoundedGT_lieIdeal_type0 (h1 : H1) {K : Type} {L : Type} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L]
    (hN : IsNoetherianRing (UniversalEnvelopingAlgebra K L)) :
    WellFoundedGT (LieIdeal K L) := by
  let toIdeal : LieIdeal K L → Ideal (UniversalEnvelopingAlgebra K L) := fun I =>
    let π : L →ₗ⁅K⁆ L ⧸ I :=
      { I.toSubmodule.mkQ with
        toFun := LieSubmodule.Quotient.mk
        map_lie' := fun {_ _} => rfl }
    let F := Classical.choose (exists_uea_map π)
    RingHom.ker F.toRingHom
  have hstrict : StrictMono toIdeal := by
    intro I J hIJ
    obtain ⟨x, hxJ, hxI⟩ := SetLike.exists_of_lt hIJ
    let πI : L →ₗ⁅K⁆ L ⧸ I :=
      { I.toSubmodule.mkQ with
        toFun := LieSubmodule.Quotient.mk
        map_lie' := fun {_ _} => rfl }
    set FI := Classical.choose (exists_uea_map πI)
    have hFI := Classical.choose_spec (exists_uea_map πI)
    let πJ : L →ₗ⁅K⁆ L ⧸ J :=
      { J.toSubmodule.mkQ with
        toFun := LieSubmodule.Quotient.mk
        map_lie' := fun {_ _} => rfl }
    set FJ := Classical.choose (exists_uea_map πJ)
    have hFJ := Classical.choose_spec (exists_uea_map πJ)
    have hle : toIdeal I ≤ toIdeal J := by
      let qIJ : L ⧸ I →ₗ⁅K⁆ L ⧸ J :=
        { Submodule.factor (show I.toSubmodule ≤ J.toSubmodule from hIJ.le) with
          map_lie' := fun {a b} => by
            obtain ⟨u, rfl⟩ := Quot.mk_surjective a
            obtain ⟨v, rfl⟩ := Quot.mk_surjective b
            rfl }
      obtain ⟨FIJ, hFIJ, _⟩ := exists_uea_map qIJ
      letI : LieRing (UniversalEnvelopingAlgebra K (L ⧸ J)) := LieRing.ofAssociativeRing
      letI : LieAlgebra K (UniversalEnvelopingAlgebra K (L ⧸ J)) := LieAlgebra.ofAssociativeAlgebra
      have hcomp : FIJ.comp FI = FJ := by
        apply UniversalEnvelopingAlgebra.hom_ext
        apply LieHom.ext
        intro y
        simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply]
        have h1 : FI (UniversalEnvelopingAlgebra.ι K y) = UniversalEnvelopingAlgebra.ι K (πI y) := hFI.1 y
        have h2 : FJ (UniversalEnvelopingAlgebra.ι K y) = UniversalEnvelopingAlgebra.ι K (πJ y) := hFJ.1 y
        rw [h1, hFIJ (πI y), h2]
        rfl
      intro u hu
      change FJ u = 0
      rw [← hcomp]
      change FIJ (FI u) = 0
      have hu' : FI u = 0 := hu
      rw [hu', map_zero]
    refine lt_of_le_of_ne hle fun heq => ?_
    have hx_mem : UniversalEnvelopingAlgebra.ι K x ∈ toIdeal J := by
      change FJ (UniversalEnvelopingAlgebra.ι K x) = 0
      have hJx : πJ x = 0 := (Submodule.Quotient.mk_eq_zero J.toSubmodule).mpr hxJ
      rw [hFJ.1 x, hJx, map_zero]
    rw [← heq] at hx_mem
    change FI (UniversalEnvelopingAlgebra.ι K x) = 0 at hx_mem
    rw [hFI.1 x] at hx_mem
    have h0 : πI x = 0 := h1.1 K (L ⧸ I) (by rw [hx_mem, map_zero])
    exact hxI ((Submodule.Quotient.mk_eq_zero I.toSubmodule).mp h0)
  have wf : WellFoundedGT (Ideal (UniversalEnvelopingAlgebra K L)) := inferInstance
  exact ⟨Subrelation.wf (r := InvImage (· > ·) toIdeal) (fun {I J} (h : J < I) => hstrict h)
    (InvImage.wf toIdeal wf.wf)⟩

lemma main_type0 (h1 : H1) (h2 : H2) {K : Type} {L : Type} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L]
    (hN : IsNoetherianRing (UniversalEnvelopingAlgebra K L)) :
    Module.Finite K L := by
  by_contra hInf
  haveI : WellFoundedGT (LieIdeal K L) := wellFoundedGT_lieIdeal_type0 h1 hN
  let S : Set (LieIdeal K L) := {I | ¬ Module.Finite K (L ⧸ I)}
  have hbot : (⊥ : LieIdeal K L) ∈ S := by
    intro hfin
    obtain ⟨π0, hsurj0, hker0⟩ := quot_lieHom (⊥ : LieIdeal K L)
    have hinj0 : Function.Injective π0.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      have hx0 : π0 x = 0 := hx
      rwa [hker0] at hx0
    have e0 : L ≃ₗ[K] (L ⧸ (⊥ : LieIdeal K L)) :=
      LinearEquiv.ofBijective π0.toLinearMap ⟨hinj0, hsurj0⟩
    exact hInf (Module.Finite.equiv e0.symm)
  obtain ⟨M, hMS, hMmax⟩ := WellFounded.has_min
    (wellFounded_gt (α := LieIdeal K L)) S ⟨⊥, hbot⟩
  set Q := L ⧸ M
  obtain ⟨πM, hsurjM, hkerM⟩ := quot_lieHom M
  have hNQ : IsNoetherianRing (UniversalEnvelopingAlgebra K Q) :=
    isNoetherian_uea_of_surjective πM hsurjM hN
  have hNotSolv : ¬ LieAlgebra.IsSolvable Q := by
    intro hsolv
    exact hMS (finite_of_solvable_type0 h1 hNQ)
  have hJustInf : ∀ (J : LieIdeal K Q), J ≠ ⊥ → Module.Finite K (Q ⧸ J) := by
    intro J hJne
    obtain ⟨πJ, hsurjJ, hkerJ⟩ := quot_lieHom J
    let compHom : L →ₗ⁅K⁆ Q ⧸ J := πJ.comp πM
    let M' : LieIdeal K L := compHom.ker
    have hMM' : M < M' := by
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        change πJ (πM x) = 0
        rw [(hkerM x).mpr hx, map_zero]
      · intro heq
        apply hJne
        rw [eq_bot_iff]
        intro q hq
        obtain ⟨x, rfl⟩ := hsurjM q
        have hxM' : x ∈ M' := by
          change πJ (πM x) = 0
          exact (hkerJ (πM x)).mpr hq
        rw [← heq] at hxM'
        rw [(hkerM x).mpr hxM']
        exact LieSubmodule.zero_mem ⊥
    have hM'_fin : Module.Finite K (L ⧸ M') := by
      by_contra hnot
      exact hMmax M' hnot hMM'
    have hcomp_surj : Function.Surjective compHom := hsurjJ.comp hsurjM
    let eqv : (L ⧸ M') ≃ₗ⁅K⁆ compHom.range := LieHom.quotKerEquivRange compHom
    have htop : compHom.range = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := hcomp_surj y
      exact ⟨x, rfl⟩
    let eqv2 : compHom.range ≃ₗ[K] (Q ⧸ J) :=
      LinearEquiv.ofTop compHom.range.toSubmodule (congrArg LieSubalgebra.toSubmodule htop)
    exact Module.Finite.equiv (eqv.toLinearEquiv.trans eqv2)
  exact hMS (h2 K Q hNotSolv hJustInf hNQ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2605_18116.main := by
  intro h1 h2 K _ _ L _ _ hNoeth
  by_contra hInf
  obtain ⟨K₀, L₀, fK₀, czK₀, lrL₀, laK₀, hNoeth₀, hNotFin₀⟩ := descent_to_type0 hNoeth hInf
  letI := fK₀; letI := czK₀; letI := lrL₀; letI := laK₀
  exact hNotFin₀ (main_type0 h1 h2 hNoeth₀)

end OMA.R_arxiv_2605_18116_R1
