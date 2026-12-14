import OMAStatements.S_mo_341854

open Finset
open scoped BigOperators

namespace OMA.Mo341854

section Selection

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable abbrev dim (T : Submodule ℂ V) : ℕ := Module.finrank ℂ T

def chosenSpace (v : ι → Set V) (s : Finset ι) : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ i ∈ s, x ∈ v i}

lemma chosenSpace_mono (v : ι → Set V) {s t : Finset ι} (h : s ⊆ t) :
    chosenSpace v s ≤ chosenSpace v t :=
  Submodule.span_mono fun _ ⟨i, hi, hx⟩ => ⟨i, h hi, hx⟩

@[simp] lemma chosenSpace_empty (v : ι → Set V) : chosenSpace v ∅ = ⊥ := by
  simp [chosenSpace]

lemma chosenSpace_union [DecidableEq ι] (v : ι → Set V) (s t : Finset ι) :
    chosenSpace v (s ∪ t) = chosenSpace v s ⊔ chosenSpace v t := by
  rw [chosenSpace, chosenSpace, chosenSpace, ← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_union, Set.mem_union]
  constructor
  · rintro ⟨i, hi | hi, hx⟩
    · exact Or.inl ⟨i, hi, hx⟩
    · exact Or.inr ⟨i, hi, hx⟩
  · rintro (⟨i, hi, hx⟩ | ⟨i, hi, hx⟩)
    · exact ⟨i, Or.inl hi, hx⟩
    · exact ⟨i, Or.inr hi, hx⟩

lemma chosenSpace_singleton [DecidableEq ι] (v : ι → Set V) (i : ι) :
    chosenSpace v {i} = Submodule.span ℂ (v i) := by
  simp [chosenSpace]

variable [FiniteDimensional ℂ V]

lemma reach_submod [DecidableEq ι] (T : Submodule ℂ V) (v : ι → Set V)
    (s t : Finset ι) :
    dim (T ⊔ chosenSpace v (s ∪ t)) + dim (T ⊔ chosenSpace v (s ∩ t)) ≤
      dim (T ⊔ chosenSpace v s) + dim (T ⊔ chosenSpace v t) := by
  have he : T ⊔ chosenSpace v (s ∪ t) =
      (T ⊔ chosenSpace v s) ⊔ (T ⊔ chosenSpace v t) := by
    rw [chosenSpace_union]
    exact sup_sup_distrib_left T (chosenSpace v s) (chosenSpace v t)
  have hl : T ⊔ chosenSpace v (s ∩ t) ≤
      (T ⊔ chosenSpace v s) ⊓ (T ⊔ chosenSpace v t) :=
    le_inf (sup_le_sup_left (chosenSpace_mono v inter_subset_left) T)
      (sup_le_sup_left (chosenSpace_mono v inter_subset_right) T)
  rw [he, ← Submodule.finrank_sup_add_finrank_inf_eq (T ⊔ chosenSpace v s) (T ⊔ chosenSpace v t)]
  exact Nat.add_le_add_left (Submodule.finrank_mono hl) _

lemma largest_min [DecidableEq ι] (r : Finset ι → ℕ) (s : Finset ι)
    (hr : ∀ a b, r (a ∪ b) + r (a ∩ b) ≤ r a + r b) :
    ∃ t ⊆ s, (∀ a ⊆ s, (r t : ℤ) - t.card ≤ (r a : ℤ) - a.card) ∧
      ∀ a ⊆ s, (r a : ℤ) - a.card = (r t : ℤ) - t.card → a ⊆ t := by
  classical
  let score (a : Finset ι) : ℤ := (r a : ℤ) - a.card
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image s.powerset score
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  let mins := s.powerset.filter fun a => score a = score m
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image mins Finset.card
    ⟨m, mem_filter.mpr ⟨hm, rfl⟩⟩
  obtain ⟨hts, htm⟩ := mem_filter.mp ht
  have htu := mem_powerset.mp hts
  have hleast (a : Finset ι) (ha : a ⊆ s) : score t ≤ score a := by
    rw [htm]
    exact hmin a (mem_powerset.mpr ha)
  refine ⟨t, htu, hleast, ?_⟩
  intro a ha hea
  have hu : a ∪ t ⊆ s := union_subset ha htu
  have hi : a ∩ t ⊆ s := inter_subset_left.trans ha
  have hsub : score (a ∪ t) + score (a ∩ t) ≤ score a + score t := by
    dsimp [score]
    have h₁ := Finset.card_union_add_card_inter a t
    have h₂ := hr a t
    omega
  change score a = score t at hea
  have hus : score (a ∪ t) = score t := by
    have := hleast (a ∪ t) hu
    have := hleast (a ∩ t) hi
    omega
  have hle : (a ∪ t).card ≤ t.card :=
    hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hu, hus.trans htm⟩)
  have he : t = a ∪ t := Finset.eq_of_subset_of_card_le subset_union_right hle
  exact subset_union_left.trans he.ge

set_option maxHeartbeats 400000 in
lemma choose_spanning [DecidableEq ι] (v : ι → Set V) (s : Finset ι)
    (T : Submodule ℂ V)
    (h : ∀ a ⊆ s, dim T + a.card ≤ dim (T ⊔ chosenSpace v a)) :
    ∃ f : ι → V, (∀ i ∈ s, f i ∈ v i) ∧
      dim T + s.card ≤ dim (T ⊔ chosenSpace (fun i => {f i}) s) := by
  classical
  induction s using Finset.strongInductionOn generalizing T with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi⟩ := hs
      let u := s.erase i
      have hus : u ⊆ s := erase_subset _ _
      have hiu : i ∉ u := notMem_erase _ _
      let r := fun a => dim (T ⊔ chosenSpace v a)
      obtain ⟨t, htu, htmin, htmax⟩ := largest_min r u (reach_submod T v)
      have ht : r t = dim T + t.card := by
        have h₁ := h t (htu.trans hus)
        have h₂ := htmin ∅ (empty_subset _)
        simp [r] at h₂
        dsimp [r]
        omega
      have hit : i ∉ t := fun hit => hiu (htu hit)
      have hist : insert i t ⊆ s := insert_subset hi (htu.trans hus)
      have hspan : chosenSpace v (insert i t) =
          Submodule.span ℂ (v i) ⊔ chosenSpace v t := by
        rw [← singleton_union, chosenSpace_union, chosenSpace_singleton]
      have hx : ∃ x ∈ v i, x ∉ T ⊔ chosenSpace v t := by
        by_contra! hbad
        have hle : T ⊔ chosenSpace v (insert i t) ≤ T ⊔ chosenSpace v t := by
          rw [hspan]
          exact sup_le le_sup_left (sup_le (Submodule.span_le.mpr hbad) le_sup_right)
        have h₁ := h _ hist
        have h₂ : dim (T ⊔ chosenSpace v (insert i t)) ≤ dim (T ⊔ chosenSpace v t) :=
          Submodule.finrank_mono hle
        rw [card_insert_of_notMem hit] at h₁
        dsimp [r] at ht
        omega
      obtain ⟨x, hxi, hxt⟩ := hx
      let T' := T ⊔ Submodule.span ℂ ({x} : Set V)
      have raise (a : Finset ι) (ha : x ∉ T ⊔ chosenSpace v a) :
          dim (T ⊔ chosenSpace v a) < dim (T' ⊔ chosenSpace v a) := by
        apply Submodule.finrank_lt_finrank_of_lt
        refine lt_of_le_not_ge (sup_le_sup_right le_sup_left _) ?_
        intro hle
        exact ha (hle (show x ∈ T' ⊔ chosenSpace v a from
          Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span (by simp)))))
      have hraise : dim T < dim T' := by
        simpa using raise ∅ (by
          simp only [chosenSpace_empty, sup_bot_eq]
          exact fun hxT => hxt (Submodule.mem_sup_left hxT))
      have hupper : dim T' ≤ dim T + 1 := by
        have h₁ := Submodule.finrank_sup_add_finrank_inf_eq T
          (Submodule.span ℂ ({x} : Set V))
        have h₂ : dim (Submodule.span ℂ ({x} : Set V)) ≤ 1 := by
          by_cases hx0 : x = 0
          · simp [hx0]
          · unfold dim
            rw [finrank_span_singleton hx0]
        change dim T' + dim (T ⊓ Submodule.span ℂ ({x} : Set V)) =
          dim T + dim (Submodule.span ℂ ({x} : Set V)) at h₁
        omega
      have hnext (a : Finset ι) (ha : a ⊆ u) :
          dim T' + a.card ≤ dim (T' ⊔ chosenSpace v a) := by
        have h₁ := h a (ha.trans hus)
        by_cases he : r a = dim T + a.card
        · have hat : a ⊆ t := htmax a ha (by omega)
          have hh : T ⊔ chosenSpace v a ≤ T ⊔ chosenSpace v t :=
            sup_le_sup_left (chosenSpace_mono v hat) T
          have h₂ := raise a (fun hx => hxt (hh hx))
          dsimp [r] at he
          omega
        · have h₂ : dim (T ⊔ chosenSpace v a) ≤ dim (T' ⊔ chosenSpace v a) :=
            Submodule.finrank_mono (sup_le_sup_right (show T ≤ T' from le_sup_left) (chosenSpace v a))
          dsimp [r] at he
          omega
      obtain ⟨f, hf, hdim⟩ := ih u (erase_ssubset hi) T' hnext
      let g := Function.update f i x
      have hus' : insert i u = s := insert_erase hi
      have hgu : chosenSpace (fun j => {g j}) u = chosenSpace (fun j => {f j}) u := by
        unfold chosenSpace
        congr 1
        ext y
        change (∃ j ∈ u, y ∈ ({g j} : Set V)) ↔ ∃ j ∈ u, y ∈ ({f j} : Set V)
        have hgf (j) (hj : j ∈ u) : g j = f j := by
          have hji : j ≠ i := fun he => hiu (by simpa only [he] using hj)
          simp only [g, Function.update_of_ne hji]
        exact ⟨fun ⟨j, hj, hy⟩ => ⟨j, hj, hgf j hj ▸ hy⟩,
          fun ⟨j, hj, hy⟩ => ⟨j, hj, (hgf j hj).symm ▸ hy⟩⟩
      refine ⟨g, ?_, ?_⟩
      · intro j hj
        by_cases he : j = i
        · subst j
          simpa [g] using hxi
        · simpa [g, Function.update_of_ne he] using hf j (mem_erase.mpr ⟨he, hj⟩)
      · have he : T ⊔ chosenSpace (fun j => {g j}) s =
            T' ⊔ chosenSpace (fun j => {f j}) u := by
          rw [← hus', ← singleton_union, chosenSpace_union, chosenSpace_singleton, hgu]
          simp only [g, Function.update_self, ← sup_assoc, T']
        rw [he, ← hus', card_insert_of_notMem hiu]
        omega
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨fun _ => 0, by simp⟩

lemma symmetric_hall [Fintype ι] [DecidableEq ι] (T : Submodule ℂ V) (v : ι → Set V)
    (hfull : dim T + Fintype.card ι ≤ dim (T ⊔ chosenSpace v univ))
    (htrans : ∀ a b : ι, ∃ e : ι ≃ ι, e a = b ∧
      ∀ s, dim (T ⊔ chosenSpace v (s.map e.toEmbedding)) = dim (T ⊔ chosenSpace v s)) :
    ∀ a : Finset ι, dim T + a.card ≤ dim (T ⊔ chosenSpace v a) := by
  let r := fun a => dim (T ⊔ chosenSpace v a)
  obtain ⟨t, -, htmin, htmax⟩ := largest_min r univ (reach_submod T v)
  have hcase : t = ∅ ∨ t = univ := by
    by_cases ht : t.Nonempty
    · right
      obtain ⟨a, ha⟩ := ht
      refine eq_univ_of_forall fun b => ?_
      obtain ⟨e, he, hr⟩ := htrans a b
      have hm : t.map e.toEmbedding ⊆ t :=
        htmax _ (subset_univ _) (by simp [r, hr])
      exact hm (mem_map.mpr ⟨a, ha, he⟩)
    · exact Or.inl (not_nonempty_iff_eq_empty.mp ht)
  intro a
  have hm := htmin a (subset_univ _)
  rcases hcase with he | he
  · simp [he, r] at hm
    omega
  · simp [he, r] at hm
    omega

end Selection
end OMA.Mo341854

open Finset
open scoped BigOperators

namespace OMA.Mo341854

section Polynomial

variable {V ρ σ ι η : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ρ]

noncomputable def evalColumn (b : Module.Basis ρ ℂ V) (x : σ → ℂ) (p : ρ → MvPolynomial σ ℂ) : V :=
  ∑ r, MvPolynomial.eval x (p r) • b r

lemma certificate [Fintype ι] (b : Module.Basis ρ ℂ V)
    (p : ι → ρ → MvPolynomial σ ℂ) (a : σ → ℂ)
    (h : LinearIndependent ℂ (fun i => evalColumn b a (p i))) :
    ∃ q : MvPolynomial σ ℂ, q ≠ 0 ∧
      ∀ x : σ → ℂ, MvPolynomial.eval x q ≠ 0 →
        LinearIndependent ℂ (fun i => evalColumn b x (p i)) := by
  classical
  let C := Fintype.linearCombination ℂ (fun i => evalColumn b a (p i))
  have hC : Function.Injective C := linearIndependent_iff_injective_fintypeLinearCombination.mp h
  let e := LinearEquiv.ofInjective C hC
  obtain ⟨L, hL⟩ := e.symm.toLinearMap.exists_extend
  have hleft (i : ι) : L (evalColumn b a (p i)) = Pi.single i 1 := by
    have hh := DFunLike.congr_fun hL (e (Pi.single i 1))
    simpa [e, C, Fintype.linearCombination_apply, Pi.single_apply, Finset.sum_ite_eq', eq_comm] using hh
  let Q : Matrix ι ι (MvPolynomial σ ℂ) := fun i j =>
    ∑ r, MvPolynomial.C (L (b r) j) * p i r
  let A (x : σ → ℂ) : Matrix ι ι ℂ := fun i j => L (evalColumn b x (p i)) j
  have hA (x : σ → ℂ) : (MvPolynomial.eval x).mapMatrix Q = A x := by
    ext i j
    change MvPolynomial.eval x (Q i j) = L (evalColumn b x (p i)) j
    simp [Q, evalColumn, map_sum, map_smul, mul_comm]
  have hdet (x : σ → ℂ) : MvPolynomial.eval x Q.det = (A x).det := by
    rw [RingHom.map_det, hA]
  refine ⟨Q.det, ?_, ?_⟩
  · intro hz
    have ha : A a = 1 := by
      ext i j
      simp [A, hleft, Pi.single_apply, Matrix.one_apply, eq_comm]
    have := hdet a
    simp [hz, ha] at this
  · intro x hx
    rw [hdet] at hx
    have hu : IsUnit (A x) := (Matrix.isUnit_iff_isUnit_det (A x)).mpr (isUnit_iff_ne_zero.mpr hx)
    exact LinearIndependent.of_comp L (Matrix.linearIndependent_rows_of_isUnit hu)

lemma simultaneous_nonzero [Fintype η] (p : η → MvPolynomial σ ℂ)
    (hp : ∀ i, p i ≠ 0) : ∃ x : σ → ℂ, ∀ i, MvPolynomial.eval x (p i) ≠ 0 := by
  classical
  have hprod : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  have h : ∃ x : σ → ℂ, MvPolynomial.eval x (∏ i, p i) ≠ 0 := by
    by_contra! h
    exact hprod (MvPolynomial.funext fun x => by simpa using h x)
  obtain ⟨x, hx⟩ := h
  refine ⟨x, ?_⟩
  rw [map_prod] at hx
  exact fun i => Finset.prod_ne_zero_iff.mp hx i (mem_univ i)

lemma independent_subset [DecidableEq ι] (f : ι → V) (s : Finset ι) :
    ∃ t : Finset ι, t ⊆ s ∧ LinearIndependent ℂ (fun i : t => f i) ∧
      Submodule.span ℂ (Set.range (fun i : t => f i)) = Submodule.span ℂ (f '' (s : Set ι)) := by
  classical
  obtain ⟨B, hB, hspan, hli⟩ := exists_linearIndependent ℂ (f '' (s : Set ι))
  have hpre (b : B) : ∃ j ∈ s, f j = b := hB b.property
  choose pick hmem heq using hpre
  let : Fintype B := ((s.finite_toSet.image f).subset hB).fintype
  let t := univ.image pick
  have ht (i : t) : ∃ b : B, pick b = i := by
    obtain ⟨b, _, hb⟩ := mem_image.mp i.property
    exact ⟨b, hb⟩
  have ht' := ht
  choose inv hinv using ht'
  have hinv_inj : Function.Injective inv := by
    intro x y he
    apply Subtype.ext
    rw [← hinv x, ← hinv y, he]
  have hf (i : t) : f i = (inv i : V) := by
    rw [← hinv i, heq]
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨b, hb⟩ := ht ⟨i, hi⟩
    change pick b = i at hb
    simpa only [hb] using hmem b
  · simpa only [Function.comp_def, ← hf] using hli.comp inv hinv_inj
  · rw [← hspan]
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      change f i ∈ B
      rw [hf]
      exact (inv i).property
    · intro hx
      let b : B := ⟨x, hx⟩
      exact ⟨⟨pick b, mem_image.mpr ⟨b, mem_univ _, rfl⟩⟩, heq b⟩

lemma generic_columns [Fintype ι] [Fintype η] [FiniteDimensional ℂ V]
    (b : Module.Basis ρ ℂ V) (p : ι → ρ → MvPolynomial σ ℂ)
    (extra : η → MvPolynomial σ ℂ) (hextra : ∀ i, extra i ≠ 0) :
    ∃ x : σ → ℂ, (∀ i, MvPolynomial.eval x (extra i) ≠ 0) ∧
      ∀ (a : σ → ℂ) (s : Finset ι),
        Set.finrank ℂ ((fun i => evalColumn b a (p i)) '' (s : Set ι)) ≤
        Set.finrank ℂ ((fun i => evalColumn b x (p i)) '' (s : Set ι)) := by
  classical
  let f (x : σ → ℂ) (i : ι) := evalColumn b x (p i)
  have hc (t : Finset ι) : ∃ q : MvPolynomial σ ℂ, q ≠ 0 ∧
      ∀ x, MvPolynomial.eval x q ≠ 0 →
        (∃ a, LinearIndependent ℂ (fun i : t => f a i)) →
          LinearIndependent ℂ (fun i : t => f x i) := by
    by_cases h : ∃ a, LinearIndependent ℂ (fun i : t => f a i)
    · obtain ⟨a, ha⟩ := h
      obtain ⟨q, hq, himp⟩ := certificate b (fun i : t => p i) a ha
      exact ⟨q, hq, fun x hx _ => himp x hx⟩
    · exact ⟨1, one_ne_zero, fun _ _ he => (h he).elim⟩
  choose q hq hcert using hc
  obtain ⟨x, hx⟩ := simultaneous_nonzero (Sum.elim q extra) (by intro i; cases i with | inl t => exact hq t | inr j => exact hextra j)
  refine ⟨x, fun i => hx (Sum.inr i), ?_⟩
  intro a s
  obtain ⟨t, hts, htli, htspan⟩ := independent_subset (f a) s
  have hxli := hcert t x (hx (Sum.inl t)) ⟨a, htli⟩
  have hle : Set.finrank ℂ (Set.range (fun i : t => f x i)) ≤
      Set.finrank ℂ (f x '' (s : Set ι)) :=
    Set.finrank_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, hts i.property, rfl⟩)
  change Set.finrank ℂ (f a '' (s : Set ι)) ≤ Set.finrank ℂ (f x '' (s : Set ι))
  unfold Set.finrank at *
  rwa [← htspan, finrank_span_eq_card htli, ← finrank_span_eq_card hxli]

end Polynomial
end OMA.Mo341854

open Finset Matrix
open scoped BigOperators

namespace OMA.Mo341854

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Edge (k : ℕ) := {e : Finset (Fin k) // e.card = 2}
abbrev OrderedPair (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

def edgeOf {k : ℕ} (p : OrderedPair k) : Edge k :=
  ⟨{p.1.1, p.1.2}, by simp [ne_of_lt p.2]⟩

lemma edgeOf_bijective (k : ℕ) : Function.Bijective (@edgeOf k) := by
  constructor
  · intro p q hpq
    have hh := congrArg Subtype.val hpq
    change ({p.1.1, p.1.2} : Finset (Fin k)) = {q.1.1, q.1.2} at hh
    have h₁ : p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 := by
      have hm : p.1.1 ∈ ({q.1.1, q.1.2} : Finset (Fin k)) := by rw [← hh]; simp
      simpa using hm
    have h₂ : p.1.2 = q.1.1 ∨ p.1.2 = q.1.2 := by
      have hm : p.1.2 ∈ ({q.1.1, q.1.2} : Finset (Fin k)) := by rw [← hh]; simp
      simpa using hm
    apply Subtype.ext
    apply Prod.ext
    · rcases h₁ with he | he
      · exact he
      · rcases h₂ with he' | he'
        · exact False.elim ((not_lt_of_ge (le_of_lt q.2)) (he ▸ he' ▸ p.2))
        · exact False.elim ((ne_of_lt p.2) (he.trans he'.symm))
    · rcases h₂ with he | he
      · rcases h₁ with he' | he'
        · exact False.elim ((ne_of_lt p.2) (he'.trans he.symm))
        · exact False.elim ((not_lt_of_ge (le_of_lt q.2)) (he' ▸ he ▸ p.2))
      · exact he
  · intro e
    obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp e.property
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨⟨(i, j), h⟩, Subtype.ext he.symm⟩
    · exact ⟨⟨(j, i), h⟩, Subtype.ext ((Finset.pair_comm _ _).trans he.symm)⟩

def edgePerm {k : ℕ} (e : Equiv.Perm (Fin k)) : Equiv.Perm (Edge k) where
  toFun a := ⟨a.1.map e.toEmbedding, by simp [a.2]⟩
  invFun a := ⟨a.1.map e.symm.toEmbedding, by simp [a.2]⟩
  left_inv a := by
    apply Subtype.ext
    ext x
    simp
  right_inv a := by
    apply Subtype.ext
    ext x
    simp

lemma edge_transitive {k : ℕ} (a b : Edge k) :
    ∃ e : Equiv.Perm (Fin k), edgePerm e a = b := by
  classical
  obtain ⟨i, j, hij, ha⟩ := Finset.card_eq_two.mp a.2
  obtain ⟨u, v, huv, hb⟩ := Finset.card_eq_two.mp b.2
  let e₁ := Equiv.swap i u
  have he₁ : e₁ i = u := Equiv.swap_apply_left i u
  have hj : e₁ j ≠ u := fun h => hij (e₁.injective (he₁.trans h.symm))
  let e₂ := Equiv.swap (e₁ j) v
  have he₂ : e₂ u = u := Equiv.swap_apply_of_ne_of_ne hj.symm huv
  refine ⟨e₁.trans e₂, Subtype.ext ?_⟩
  change a.1.map (e₁.trans e₂).toEmbedding = b.1
  simp [ha, hb, he₁, he₂, e₂]

lemma idx_count (n k : ℕ) (h : n ^ 2 = 1 + k * (k + 1) / 2) :
    n ^ 2 = 1 + k + Fintype.card (Edge k) := by
  rw [Fintype.card_finset_len, Fintype.card_fin, Nat.choose_two_right]
  cases k with
  | zero => simpa using h
  | succ k =>
    have he : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    simp only [Nat.add_sub_cancel] at *
    rw [he, Nat.add_mul_div_left _ _ (by decide : 0 < 2)] at h
    omega

lemma dimension_cases (n k : ℕ) (h : n ^ 2 = 1 + k * (k + 1) / 2) :
    (n = 1 ∧ k = 0) ∨ (0 < n ∧ n ≤ k) := by
  by_cases hn : n ≤ 1
  · have hn' : n = 1 := by
      by_contra hne
      have : n = 0 := by omega
      simp [this] at h
      omega
    have hk : k = 0 := by
      by_contra hne
      have hh := Nat.mul_le_mul (show 1 ≤ k by omega) (show 2 ≤ k + 1 by omega)
      norm_num [hn'] at h hh
      omega
    exact Or.inl ⟨hn', hk⟩
  · right
    refine ⟨by omega, ?_⟩
    by_contra! hlt
    have hle := Nat.mul_le_mul (show k ≤ n by omega) (show k + 1 ≤ n by omega)
    rw [pow_two] at h
    have hnn := Nat.mul_le_mul (show 2 ≤ n by omega) (show 2 ≤ n by omega)
    omega

def matrixCoordinates (n : ℕ) : (Fin n × Fin n → ℂ) ≃ₗ[ℂ] Mat n where
  toFun f := Matrix.of (Function.curry f)
  invFun A := fun p => A p.1 p.2
  left_inv f := by funext p; cases p; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def matBasis (n : ℕ) : Module.Basis (Fin n × Fin n) ℂ (Mat n) :=
  (Pi.basisFun ℂ (Fin n × Fin n)).map (matrixCoordinates n)

lemma matBasis_apply (n : ℕ) (p : Fin n × Fin n) (i j : Fin n) :
    matBasis n p i j = if p = (i, j) then 1 else 0 := by
  rw [matBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change Pi.single p 1 (i,j) = _
  simp [Pi.single_apply, eq_comm]

def outer {n : ℕ} (u v : Fin n → ℂ) : Mat n :=
  fun i j => u i * v j

lemma outer_mul {n : ℕ} (u v w z : Fin n → ℂ) :
    outer u v * outer w z = (∑ i, v i * w i) • outer u z := by
  ext i j
  simp only [Matrix.mul_apply, outer, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

abbrev Vars (n k : ℕ) := Bool × Fin k × Fin n
abbrev Column (k : ℕ) := Unit ⊕ Fin k × Fin k

def uRow {n k : ℕ} (x : Vars n k → ℂ) (i : Fin k) (r : Fin n) := x (false, i, r)
def vRow {n k : ℕ} (x : Vars n k → ℂ) (i : Fin k) (r : Fin n) := x (true, i, r)

def entry {n k : ℕ} (x : Vars n k → ℂ) : Column k → Mat n
  | Sum.inl _ => 1
  | Sum.inr (i,j) => outer (uRow x i) (vRow x j)

noncomputable def polyEntry {n k : ℕ} : Column k → Fin n × Fin n → MvPolynomial (Vars n k) ℂ
  | Sum.inl _, (r,s) => MvPolynomial.C ((1 : Mat n) r s)
  | Sum.inr (i,j), (r,s) => MvPolynomial.X (false,i,r) * MvPolynomial.X (true,j,s)

noncomputable def crossPoly {n k : ℕ} (ij : Fin k × Fin k) : MvPolynomial (Vars n k) ℂ :=
  ∑ r : Fin n, MvPolynomial.X (true, ij.1, r) * MvPolynomial.X (false, ij.2, r)

lemma crossEval {n k : ℕ} (x : Vars n k → ℂ) (i j : Fin k) :
    MvPolynomial.eval x (crossPoly (i,j)) = ∑ r : Fin n, vRow x i r * uRow x j r := by
  simp [crossPoly, vRow, uRow]

lemma crossPoly_ne_zero {n k : ℕ} (hn : 0 < n) (ij : Fin k × Fin k) :
    (crossPoly (n := n) ij) ≠ 0 := by
  intro h
  have hh := crossEval (fun _ : Vars n k => 1) ij.1 ij.2
  rw [show (ij.1, ij.2) = ij from Prod.eta _ , h, map_zero] at hh
  simp [vRow, uRow] at hh
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) hh.symm

def admittedColumn {k : ℕ} (s : Finset (Edge k)) : Column k → Prop
  | Sum.inl _ => True
  | Sum.inr (i,j) => i = j ∨ ∃ e ∈ s, i ∈ e.1 ∧ j ∈ e.1 ∧ i ≠ j

noncomputable def columns {k : ℕ} (s : Finset (Edge k)) : Finset (Column k) := by
  classical
  exact univ.filter (admittedColumn s)

def fixed {n k : ℕ} (x : Vars n k → ℂ) : Unit ⊕ Fin k → Mat n
  | Sum.inl _ => 1
  | Sum.inr i => outer (uRow x i) (vRow x i)

def options {n k : ℕ} (x : Vars n k → ℂ) (e : Edge k) : Set (Mat n) :=
  {A | ∃ i ∈ e.1, ∃ j ∈ e.1, i ≠ j ∧ A = outer (uRow x i) (vRow x j)}

lemma options_edgeOf {n k : ℕ} (x : Vars n k → ℂ) (p : OrderedPair k) :
    options x (edgeOf p) =
      {outer (uRow x p.1.1) (vRow x p.1.2), outer (uRow x p.1.2) (vRow x p.1.1)} := by
  ext A
  simp only [options, Set.mem_ofPred_eq, edgeOf, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi | hi, j, hj | hj, hne, hA⟩
    · exact (hne (hi.trans hj.symm)).elim
    · exact Or.inl (hi ▸ hj ▸ hA)
    · exact Or.inr (hi ▸ hj ▸ hA)
    · exact (hne (hi.trans hj.symm)).elim
  · rintro (hA | hA)
    · exact ⟨_, Or.inl rfl, _, Or.inr rfl, ne_of_lt p.2, hA⟩
    · exact ⟨_, Or.inr rfl, _, Or.inl rfl, (ne_of_lt p.2).symm, hA⟩

lemma image_columns {n k : ℕ} (x : Vars n k → ℂ) (s : Finset (Edge k)) :
    entry x '' (columns s : Set (Column k)) =
      Set.range (fixed x) ∪ {A | ∃ e ∈ s, A ∈ options x e} := by
  classical
  have hmem (c : Column k) : c ∈ columns s ↔ admittedColumn s c := by simp [columns]
  ext A
  constructor
  · rintro ⟨c, hc, rfl⟩
    change c ∈ columns s at hc
    rcases c with a | ⟨i,j⟩
    · exact Or.inl ⟨Sum.inl a, rfl⟩
    · rcases (hmem _).mp hc with h | ⟨e, he, hi, hj, hne⟩
      · subst j
        exact Or.inl ⟨Sum.inr i, rfl⟩
      · exact Or.inr ⟨e, he, i, hi, j, hj, hne, rfl⟩
  · rintro (⟨a, rfl⟩ | ⟨e, he, i, hi, j, hj, hne, rfl⟩)
    · rcases a with a | i
      · exact ⟨Sum.inl a, (hmem _).mpr trivial, rfl⟩
      · exact ⟨Sum.inr (i,i), (hmem _).mpr (Or.inl rfl), rfl⟩
    · exact ⟨Sum.inr (i,j), (hmem _).mpr (Or.inr ⟨e,he,hi,hj,hne⟩), rfl⟩

def shift {n k : ℕ} (x : Vars n k → ℂ) (e : Equiv.Perm (Fin k)) : Vars n k → ℂ :=
  fun p => x (p.1, e p.2.1, p.2.2)

lemma shift_fixed {n k : ℕ} (x : Vars n k → ℂ) (e : Equiv.Perm (Fin k)) :
    Set.range (fixed (shift x e)) = Set.range (fixed x) := by
  ext A
  constructor
  · rintro ⟨a, rfl⟩
    cases a with
    | inl a => exact ⟨Sum.inl a, rfl⟩
    | inr i => exact ⟨Sum.inr (e i), rfl⟩
  · rintro ⟨a, rfl⟩
    cases a with
    | inl a => exact ⟨Sum.inl a, rfl⟩
    | inr i =>
      refine ⟨Sum.inr (e.symm i), ?_⟩
      change outer (uRow x (e (e.symm i))) (vRow x (e (e.symm i))) = _
      rw [e.apply_symm_apply]
      rfl

lemma shift_options {n k : ℕ} (x : Vars n k → ℂ) (e : Equiv.Perm (Fin k)) (a : Edge k) :
    options (shift x e) a = options x (edgePerm e a) := by
  ext A
  constructor
  · rintro ⟨i, hi, j, hj, hne, hA⟩
    exact ⟨e i, mem_map.mpr ⟨i, hi, rfl⟩, e j, mem_map.mpr ⟨j, hj, rfl⟩,
      e.injective.ne hne, hA⟩
  · rintro ⟨i, hi, j, hj, hne, hA⟩
    obtain ⟨i', hi', rfl⟩ := mem_map.mp hi
    obtain ⟨j', hj', rfl⟩ := mem_map.mp hj
    exact ⟨i', hi', j', hj', fun h => hne (congrArg e h), hA⟩

lemma shift_columns {n k : ℕ} (x : Vars n k → ℂ) (e : Equiv.Perm (Fin k))
    (s : Finset (Edge k)) :
    entry (shift x e) '' (columns s : Set (Column k)) =
      entry x '' (columns (s.map (edgePerm e).toEmbedding) : Set (Column k)) := by
  rw [image_columns, image_columns, shift_fixed]
  congr 1
  ext A
  constructor
  · rintro ⟨a, ha, hA⟩
    exact ⟨edgePerm e a, mem_map.mpr ⟨a, ha, rfl⟩, shift_options x e a ▸ hA⟩
  · rintro ⟨a, ha, hA⟩
    obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
    exact ⟨a', ha', (shift_options x e a').symm ▸ hA⟩

end OMA.Mo341854
namespace OMA.Mo341854

open Finset Matrix
open scoped BigOperators

lemma eval_entry {n k : ℕ} (x : Vars n k → ℂ) (c : Column k) :
    evalColumn (matBasis n) x (polyEntry c) = entry x c := by
  ext i j
  simp only [evalColumn, Matrix.sum_apply, Matrix.smul_apply, matBasis_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  cases c <;> simp [polyEntry, entry, outer, uRow, vRow]

lemma rank_columns {n k : ℕ} (x : Vars n k → ℂ) (s : Finset (Edge k)) :
    Set.finrank ℂ (entry x '' (columns s : Set (Column k))) =
      dim (Submodule.span ℂ (Set.range (fixed x)) ⊔ chosenSpace (options x) s) := by
  rw [Set.finrank, image_columns, Submodule.span_union]
  rfl

lemma mat_dim (n : ℕ) : Module.finrank ℂ (Mat n) = n ^ 2 := by
  simp [Module.finrank_matrix, pow_two]

def finEmbedding {a b : ℕ} (h : a ≤ b) : Fin a ↪ Fin b :=
  ⟨fun i => ⟨i.val, i.isLt.trans_le h⟩,
    fun _ _ he => Fin.ext (congrArg (fun i : Fin b => i.val) he)⟩

lemma full_witness {n k : ℕ} (hk : n ≤ k) :
    ∃ x : Vars n k → ℂ,
      Submodule.span ℂ (Set.range (fixed x)) ⊔ chosenSpace (options x) univ = ⊤ := by
  classical
  let e := finEmbedding hk
  let x : Vars n k → ℂ := fun p => if e p.2.2 = p.2.1 then 1 else 0
  refine ⟨x, ?_⟩
  apply top_unique
  rw [← (matBasis n).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b⟩, rfl⟩
  have he : outer (uRow x (e a)) (vRow x (e b)) = matBasis n (a,b) := by
    ext i j
    simp only [outer, uRow, vRow, x, e.injective.eq_iff, matBasis_apply, Prod.mk.injEq]
    by_cases hai : a = i <;> by_cases hbj : b = j <;> simp [hai, hbj, eq_comm]
  rw [← he]
  by_cases hab : a = b
  · subst b
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨Sum.inr (e a), rfl⟩)
  · have hne : e a ≠ e b := e.injective.ne hab
    let edge : Edge k := ⟨{e a, e b}, by simp [hne]⟩
    exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨edge, mem_univ _, e a, by simp [edge], e b, by simp [edge], hne, rfl⟩)

lemma fixed_witness {n k : ℕ} (hn : 0 < n) (hk : 1 + k ≤ n ^ 2) :
    ∃ x : Vars n k → ℂ, LinearIndependent ℂ (fixed x) := by
  classical
  let z : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  have hc : Fintype.card {q : Fin n × Fin n // q ≠ z} = n ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl (fun q => q = z)]
    simp [pow_two]
  have hec : k ≤ Fintype.card {q : Fin n × Fin n // q ≠ z} := by omega
  let e : Fin k ↪ {q : Fin n × Fin n // q ≠ z} :=
    (finEmbedding hec).trans (Fintype.equivFin _).symm.toEmbedding
  let x : Vars n k → ℂ := fun p =>
    if (if p.1 then (e p.2.1).1.2 else (e p.2.1).1.1) = p.2.2 then 1 else 0
  refine ⟨x, ?_⟩
  let j : Unit ⊕ Fin k → Fin n × Fin n := Sum.elim (fun _ => z) fun a => (e a).1
  have hji : Function.Injective j := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · congr
    · exact ((e b).property hab.symm).elim
    · exact ((e a).property hab).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext hab))
  let ev : Mat n →ₗ[ℂ] ℂ :=
    { toFun := fun A => A z.1 z.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F : Mat n →ₗ[ℂ] Mat n := LinearMap.id + ev.smulRight (1 - matBasis n z)
  have hFev (A : Mat n) : ev (F A) = ev A := by
    change A z.1 z.2 + A z.1 z.2 * ((1 : Mat n) z.1 z.2 - matBasis n z z.1 z.2) =
      A z.1 z.2
    simp [z, matBasis_apply]
  have hFi : Function.Injective F := by
    intro A B he
    have hh : ev A = ev B := by simpa only [hFev] using congrArg ev he
    change A + ev A • (1 - matBasis n z) = B + ev B • (1 - matBasis n z) at he
    rw [hh] at he
    exact add_right_cancel he
  have hf : fixed x = F ∘ (matBasis n) ∘ j := by
    funext a
    cases a with
    | inl a =>
      change 1 = matBasis n z + (matBasis n z z.1 z.2) • (1 - matBasis n z)
      rw [matBasis_apply]
      simp
    | inr i =>
      have hz : matBasis n (e i).1 z.1 z.2 = 0 := by
        simp [matBasis_apply, (e i).property]
      change outer (uRow x i) (vRow x i) =
        matBasis n (e i).1 + (matBasis n (e i).1 z.1 z.2) • (1 - matBasis n z)
      rw [hz, zero_smul, add_zero]
      ext a b
      simp only [outer, uRow, vRow, x, Bool.false_eq_true, if_false, if_true,
        matBasis_apply, Prod.ext_iff]
      by_cases ha : (e i).1.1 = a <;> by_cases hb : (e i).1.2 = b <;> simp [ha, hb]
  rw [hf]
  exact ((matBasis n).linearIndependent.comp j hji).map' F (LinearMap.ker_eq_bot.mpr hFi)

lemma fixed_dim_le {n k : ℕ} (x : Vars n k → ℂ) :
    dim (Submodule.span ℂ (Set.range (fixed x))) ≤ 1 + k := by
  classical
  obtain ⟨t, _, hi, hs⟩ := independent_subset (fixed x) univ
  simp only [coe_univ, Set.image_univ] at hs
  rw [← hs]
  unfold dim
  rw [finrank_span_eq_card hi, Fintype.card_coe]
  simpa using (Finset.card_le_univ t)

lemma reflection_expansion {n : ℕ} (u v w z : Fin n → ℂ) (a b : ℂ) :
    (1 + a • outer u v) * (1 + b • outer w z) =
      (1 + b • outer w z + a • outer u v) +
        (a * b * (∑ i, v i * w i)) • outer u z := by
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, outer_mul]
  simp only [smul_smul, mul_assoc, add_assoc]

lemma reflection_involution {n : ℕ} (u v : Fin n → ℂ)
    (h : (∑ i, v i * u i) ≠ 0) :
    let a : ℂ := -2 * (∑ i, v i * u i)⁻¹
    (1 + a • outer u v) * (1 + a • outer u v) = 1 := by
  let c : ℂ := ∑ i, v i * u i
  let a : ℂ := -2 * c⁻¹
  change (1 + a • outer u v) * (1 + a • outer u v) = 1
  rw [reflection_expansion]
  change 1 + a • outer u v + a • outer u v + (a * a * c) • outer u v = 1
  have ha : a * a * c = -(a + a) := by
    dsimp [a, c]
    field_simp [h]
    ring
  rw [ha, neg_smul, add_smul]
  abel

lemma span_reflections {n k : ℕ} (x : Vars n k → ℂ)
    (hcross : ∀ i j : Fin k, (∑ r : Fin n, vRow x i r * uRow x j r) ≠ 0)
    (f : Edge k → Mat n) (hf : ∀ e, f e ∈ options x e)
    (hspan : Submodule.span ℂ (Set.range (fixed x)) ⊔
      chosenSpace (fun e => {f e}) univ = ⊤) :
    ∃ (M : Fin k → Mat n) (o : OrderedPair k → Bool),
      (∀ i, M i * M i = 1) ∧
        Submodule.span ℂ (Set.range (OMA.S_mo_341854.products M o)) = ⊤ := by
  classical
  let a (i : Fin k) : ℂ := -2 * (∑ r : Fin n, vRow x i r * uRow x i r)⁻¹
  have ha (i : Fin k) : a i ≠ 0 := mul_ne_zero (by norm_num) (inv_ne_zero (hcross i i))
  let M (i : Fin k) := 1 + a i • outer (uRow x i) (vRow x i)
  let o (p : OrderedPair k) : Bool :=
    decide (f (edgeOf p) = outer (uRow x p.1.1) (vRow x p.1.2))
  refine ⟨M, o, fun i => reflection_involution _ _ (hcross i i), ?_⟩
  let S := Submodule.span ℂ (Set.range (OMA.S_mo_341854.products M o))
  change S = ⊤
  have h1 : (1 : Mat n) ∈ S := Submodule.subset_span ⟨Sum.inl (), rfl⟩
  have hm (i : Fin k) : M i ∈ S := Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩
  have hsingle (i : Fin k) : a i • outer (uRow x i) (vRow x i) ∈ S := by
    simpa [M] using S.sub_mem (hm i) h1
  have hdivide {b : ℂ} {A : Mat n} (hb : b ≠ 0) (hA : b • A ∈ S) : A ∈ S := by
    simpa [smul_smul, hb] using S.smul_mem b⁻¹ hA
  have hdouble (i j : Fin k) (hmul : M i * M j ∈ S) :
      outer (uRow x i) (vRow x j) ∈ S := by
    change (1 + a i • outer (uRow x i) (vRow x i)) *
      (1 + a j • outer (uRow x j) (vRow x j)) ∈ S at hmul
    rw [reflection_expansion] at hmul
    have hh := S.sub_mem hmul (S.add_mem (S.add_mem h1 (hsingle j)) (hsingle i))
    have hne := mul_ne_zero (mul_ne_zero (ha i) (ha j)) (hcross i j)
    exact hdivide hne (by simpa only [add_sub_cancel_left] using hh)
  apply top_unique
  rw [← hspan]
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨(_ | i), rfl⟩
    · exact h1
    · exact hdivide (ha i) (hsingle i)
  · apply Submodule.span_le.mpr
    rintro A ⟨e, _, he⟩
    change A = f e at he
    subst A
    obtain ⟨p, rfl⟩ := (edgeOf_bijective k).2 e
    have hprod := Submodule.subset_span (R := ℂ)
      (Set.mem_range_self (f := OMA.S_mo_341854.products M o) (Sum.inr (Sum.inr p)))
    change (if o p then M p.1.1 * M p.1.2 else M p.1.2 * M p.1.1) ∈ S at hprod
    by_cases h : f (edgeOf p) = outer (uRow x p.1.1) (vRow x p.1.2)
    · rw [h]
      exact hdouble _ _ (by simpa [o, h] using hprod)
    · have h' := hf (edgeOf p)
      rw [options_edgeOf] at h'
      have heq : f (edgeOf p) = outer (uRow x p.1.2) (vRow x p.1.1) :=
        (Set.mem_insert_iff.mp h').resolve_left h
      rw [heq]
      exact hdouble _ _ (by simpa [o, h] using hprod)

lemma existence_large (n k : ℕ) (hn : 0 < n) (hnk : n ≤ k)
    (hcard : n ^ 2 = 1 + k + Fintype.card (Edge k)) :
    ∃ (M : Fin k → Mat n) (o : OrderedPair k → Bool),
      (∀ i, M i * M i = 1) ∧
        Submodule.span ℂ (Set.range (OMA.S_mo_341854.products M o)) = ⊤ := by
  classical
  obtain ⟨x, hcross, hrank⟩ := generic_columns (matBasis n) (polyEntry (n := n) (k := k))
    crossPoly (crossPoly_ne_zero hn)
  simp only [eval_entry] at hrank
  let T := Submodule.span ℂ (Set.range (fixed x))
  let R (s : Finset (Edge k)) := dim (T ⊔ chosenSpace (options x) s)
  have hR (a : Vars n k → ℂ) (s : Finset (Edge k)) :
      dim (Submodule.span ℂ (Set.range (fixed a)) ⊔ chosenSpace (options a) s) ≤ R s := by
    rw [← rank_columns, show R s = _ from (rank_columns x s).symm]
    exact hrank a (columns s)
  obtain ⟨y, hy⟩ := full_witness hnk
  have hfull : n ^ 2 ≤ R univ := by
    have hh := hR y univ
    rw [hy] at hh
    unfold dim at hh
    rw [finrank_top, mat_dim] at hh
    exact hh
  obtain ⟨z, hz⟩ := fixed_witness hn (by omega : 1 + k ≤ n ^ 2)
  have hbase : dim T = 1 + k := by
    have hh := hR z ∅
    simp only [R, chosenSpace_empty, sup_bot_eq] at hh
    unfold dim at hh
    rw [finrank_span_eq_card hz] at hh
    exact le_antisymm (fixed_dim_le x) (by simpa using hh)
  have hshift (e : Equiv.Perm (Fin k)) (s : Finset (Edge k)) :
      R (s.map (edgePerm e).toEmbedding) ≤ R s := by
    have hh := hrank (shift x e) (columns s)
    rw [shift_columns, rank_columns, rank_columns] at hh
    exact hh
  have hsymm (e : Equiv.Perm (Fin k)) (s : Finset (Edge k)) :
      R (s.map (edgePerm e).toEmbedding) = R s := by
    apply le_antisymm (hshift e s)
    have hh := hshift e.symm (s.map (edgePerm e).toEmbedding)
    have he (a : Edge k) : edgePerm e.symm (edgePerm e a) = a := (edgePerm e).left_inv a
    have hmap : (s.map (edgePerm e).toEmbedding).map (edgePerm e.symm).toEmbedding = s := by
      ext a
      simp only [mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
        simpa [he] using hc
      · intro ha
        exact ⟨_, ⟨a, ha, rfl⟩, he a⟩
    rwa [hmap] at hh
  have hHall := symmetric_hall T (options x) (by rwa [hbase, ← hcard])
    (fun a b => by
      obtain ⟨e, he⟩ := edge_transitive a b
      exact ⟨edgePerm e, he, hsymm e⟩)
  obtain ⟨f, hf, hdim⟩ := choose_spanning (options x) univ T (fun s _ => hHall s)
  apply span_reflections x (fun i j => by simpa only [crossEval] using hcross (i,j))
    f (fun e => hf e (mem_univ _))
  apply Submodule.eq_top_of_finrank_eq
  rw [mat_dim]
  rw [hbase, card_univ, ← hcard] at hdim
  have hle : T ⊔ chosenSpace (fun e => {f e}) univ ≤ ⊤ := le_top
  exact le_antisymm (by simpa only [finrank_top, mat_dim] using
    (Submodule.finrank_mono hle)) hdim

end OMA.Mo341854

open OMA.Mo341854

theorem OMA.solution : type_of% @OMA.S_mo_341854.main := by
  classical
  intro n k h
  have hc := idx_count n k h
  have hex : ∃ (M : Fin k → Mat n) (o : OrderedPair k → Bool),
      (∀ i, M i * M i = 1) ∧
        Submodule.span ℂ (Set.range (OMA.S_mo_341854.products M o)) = ⊤ := by
    rcases dimension_cases n k h with ⟨rfl, rfl⟩ | ⟨hn, hk⟩
    · let M : Fin 0 → Mat 1 := fun i => i.elim0
      refine ⟨M, fun _ => true, fun i => i.elim0, ?_⟩
      apply top_unique
      rw [← (matBasis 1).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,j⟩, rfl⟩
      have hb : matBasis 1 (i,j) = 1 := by
        ext a b
        rw [matBasis_apply, Subsingleton.elim i a, Subsingleton.elim j b, if_pos rfl,
          Matrix.one_apply, if_pos (Subsingleton.elim a b)]
      rw [hb]
      exact Submodule.subset_span ⟨Sum.inl (), rfl⟩
    · exact existence_large n k hn hk hc
  obtain ⟨M, o, hsq, hs⟩ := hex
  refine ⟨M, o, hsq, linearIndependent_iff_card_eq_finrank_span.mpr ?_, hs⟩
  rw [Set.finrank, hs, finrank_top, mat_dim, hc]
  simp [OMA.S_mo_341854.Idx, Fintype.card_congr (Equiv.ofBijective edgeOf (edgeOf_bijective k)),
    add_assoc]
