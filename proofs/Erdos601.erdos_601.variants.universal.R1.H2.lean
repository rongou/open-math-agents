-- Credit: @longvvy
-- Countable-limit argument adapted from the merged proof by @TheWaler
-- in proofs/Erdos601.erdos_601.variants.universal.R2.H1.lean.
import OMAReductions.R_Erdos601_erdos_601_variants_universal_R1

open Erdos601 Cardinal Ordinal SimpleGraph Set Filter MeasureTheory ProbabilityTheory MeasurableSpace
open scoped Cardinal Ordinal ENNReal

namespace OMA.Erdos601EHM

noncomputable section

/- ## Section 1: Ordinal and `typeLT` Toolkit -/

section OrdinalToolkit

lemma typeLT_le_of_strictMono {α β : Type} [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] {f : α → β} (hf : StrictMono f) :
    typeLT α ≤ typeLT β :=
  (RelEmbedding.ofMonotone f fun _ _ h => hf h).ordinal_type_le

lemma typeLT_eq_of_orderIso {α β : Type} [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] (e : α ≃o β) :
    typeLT α = typeLT β :=
  le_antisymm (typeLT_le_of_strictMono e.strictMono)
    (typeLT_le_of_strictMono e.symm.strictMono)

lemma typeLT_mono_subset {α : Type} [LinearOrder α] [WellFoundedLT α]
    {s t : Set α} (h : s ⊆ t) :
    typeLT s ≤ typeLT t :=
  typeLT_le_of_strictMono (f := fun x : s => (⟨x.1, h x.2⟩ : t)) fun _ _ hxy => hxy

lemma typeLT_image_strictMono {α β : Type} [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] {f : α → β} (hf : StrictMono f) (s : Set α) :
    typeLT (f '' s) = typeLT s := by
  refine typeLT_eq_of_orderIso
    { toFun := fun x => ⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩
      invFun := fun x => ⟨f x.1, x.1, x.2, rfl⟩
      left_inv := fun x => by
        ext
        exact (Classical.choose_spec x.2).2
      right_inv := fun x => by
        ext
        exact hf.injective (Classical.choose_spec (⟨x.1, x.2, rfl⟩ : f x.1 ∈ f '' s)).2
      map_rel_iff' := fun {a b} => by
        change Classical.choose a.2 ≤ Classical.choose b.2 ↔ a.1 ≤ b.1
        rw [← hf.le_iff_le, (Classical.choose_spec a.2).2, (Classical.choose_spec b.2).2] }

lemma typeLT_image_val {α : Type} [LinearOrder α] [WellFoundedLT α]
    {s : Set α} (t : Set s) :
    typeLT (Subtype.val '' t : Set α) = typeLT t :=
  typeLT_image_strictMono (f := (Subtype.val : s → α)) (fun _ _ h => h) t

lemma typeLT_subtype_set {α : Type} [LinearOrder α] [WellFoundedLT α]
    (s : Set α) (p : s → Prop) :
    typeLT {x : s | p x} = typeLT {x : α | ∃ hx : x ∈ s, p ⟨x, hx⟩} := by
  refine typeLT_eq_of_orderIso
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

lemma typeLT_univ {α : Type} [LinearOrder α] [WellFoundedLT α] :
    typeLT (Set.univ : Set α) = typeLT α :=
  typeLT_eq_of_orderIso
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Set.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

lemma typeLT_set_le_self {α : Type} [LinearOrder α] [WellFoundedLT α] (s : Set α) :
    typeLT s ≤ typeLT α :=
  Ordinal.type_set_le s

lemma exists_orderIso_toType {α : Type} [LinearOrder α] [WellFoundedLT α]
    {γ : Ordinal.{0}} (h : typeLT α = γ) : Nonempty (α ≃o γ.ToType) := by
  have h1 : typeLT α = typeLT γ.ToType := by rw [h, Ordinal.type_toType]
  obtain ⟨e⟩ := Ordinal.type_eq.1 h1
  exact ⟨OrderIso.ofRelIsoLT e⟩

lemma typeLT_le_of_forall_typein_lt {α : Type} [LinearOrder α] [WellFoundedLT α]
    {γ : Ordinal.{0}} (h : ∀ x : α, Ordinal.typein LT.lt x < γ) :
    typeLT α ≤ γ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx⟩ := Ordinal.typein_surj LT.lt hlt
  exact (h x).ne hx

lemma typeLT_Iio_subtype {α : Type} [LinearOrder α] [WellFoundedLT α]
    (s : Set α) (x : s) :
    typeLT {y : α | y ∈ s ∧ y < x.1} = Ordinal.typein LT.lt x := by
  rw [← Ordinal.type_Iio_lt x]
  refine typeLT_eq_of_orderIso
    { toFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      invFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

lemma le_typeLT_of_succ {α : Type} [LinearOrder α] [WellFoundedLT α]
    (s : Set α) (η : Ordinal.{0}) :
    Order.succ η ≤ typeLT s ↔ ∃ x ∈ s, η ≤ typeLT {y : α | y ∈ s ∧ y < x} := by
  rw [Order.succ_le_iff]
  constructor
  · intro hlt
    obtain ⟨x, hx⟩ := Ordinal.typein_surj LT.lt hlt
    refine ⟨x.1, x.2, ?_⟩
    rw [typeLT_Iio_subtype s x, hx]
  · rintro ⟨x, hx, hle⟩
    have hlt := Ordinal.typein_lt_type LT.lt (⟨x, hx⟩ : s)
    rw [← typeLT_Iio_subtype s ⟨x, hx⟩] at hlt
    exact hle.trans_lt hlt

lemma countable_of_typeLT_lt_omega1 {α : Type} [LinearOrder α] [WellFoundedLT α]
    (h : typeLT α < ω₁) : Countable α := by
  rw [← Cardinal.mk_le_aleph0_iff, ← Cardinal.lt_aleph_one_iff]
  rw [Cardinal.lt_omega_iff_card_lt, Ordinal.card_type] at h
  exact h

lemma typeLT_lt_omega1_of_countable {α : Type} [LinearOrder α] [WellFoundedLT α]
    [Countable α] : typeLT α < ω₁ := by
  rw [Cardinal.lt_omega_iff_card_lt, Ordinal.card_type, Cardinal.lt_aleph_one_iff,
    Cardinal.mk_le_aleph0_iff]
  infer_instance

lemma countable_toType_of_lt_omega1 {γ : Ordinal.{0}} (h : γ < ω₁) : Countable γ.ToType :=
  countable_of_typeLT_lt_omega1 (by simpa [Ordinal.type_toType] using h)

lemma countable_Iio_omega1 (ξ : (ω₁ : Ordinal.{0}).ToType) : (Set.Iio ξ).Countable := by
  have hlt : typeLT (Set.Iio ξ) < ω₁ := by
    change Ordinal.type (α := Set.Iio ξ) (· < ·) < ω₁
    rw [Ordinal.type_Iio_lt]
    exact (Ordinal.typein_lt_type LT.lt ξ).trans_eq (Ordinal.type_toType ω₁)
  exact Set.countable_coe_iff.1 (countable_of_typeLT_lt_omega1 hlt)

lemma countable_Iic_omega1 (ξ : (ω₁ : Ordinal.{0}).ToType) : (Set.Iic ξ).Countable := by
  have h : Set.Iic ξ = Set.Iio ξ ∪ {ξ} := by ext x; simp [le_iff_lt_or_eq]
  rw [h]
  exact (countable_Iio_omega1 ξ).union (Set.countable_singleton ξ)

lemma exists_gt_of_countable_omega1 {s : Set (ω₁ : Ordinal.{0}).ToType} (hs : s.Countable) :
    ∃ ξ : (ω₁ : Ordinal.{0}).ToType, ∀ x ∈ s, x < ξ := by
  by_contra h
  push Not at h
  have huniv : (Set.univ : Set (ω₁ : Ordinal.{0}).ToType) ⊆ ⋃ x ∈ s, Set.Iic x := by
    intro ξ _
    obtain ⟨x, hxs, hle⟩ := h ξ
    exact Set.mem_biUnion hxs hle
  have hc : (Set.univ : Set (ω₁ : Ordinal.{0}).ToType).Countable :=
    (hs.biUnion fun x _ => countable_Iic_omega1 x).mono huniv
  have : Countable (ω₁ : Ordinal.{0}).ToType := Set.countable_univ_iff.1 hc
  have hlt : typeLT (ω₁ : Ordinal.{0}).ToType < ω₁ := typeLT_lt_omega1_of_countable
  rw [Ordinal.type_toType] at hlt
  exact lt_irrefl _ hlt

instance prodLexWellFoundedLT {α β : Type} [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] : WellFoundedLT (α ×ₗ β) :=
  ⟨WellFounded.prod_lex wellFounded_lt wellFounded_lt⟩

instance sumLexWellFoundedLT {α β : Type} [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] : WellFoundedLT (α ⊕ₗ β) :=
  ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩

lemma typeLT_prodLex {α β : Type} [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] :
    typeLT (α ×ₗ β) = (typeLT β) * (typeLT α) := by
  change Ordinal.type (Prod.Lex (· < ·) (· < ·)) = _
  exact Ordinal.type_prod_lex (· < ·) (· < ·)

lemma typeLT_sumLex {α β : Type} [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] :
    typeLT (α ⊕ₗ β) = (typeLT α) + (typeLT β) := by
  change Ordinal.type (Sum.Lex (· < ·) (· < ·)) = _
  exact Ordinal.type_sum_lex (· < ·) (· < ·)

lemma typeLT_union_le_add {α : Type} [LinearOrder α] [WellFoundedLT α]
    {s t : Set α} (hst : ∀ x ∈ s, ∀ y ∈ t, x < y) :
    typeLT (s ∪ t : Set α) = (typeLT s) + (typeLT t) := by
  classical
  rw [← typeLT_sumLex]
  refine typeLT_eq_of_orderIso
    { toFun := fun x : (s ∪ t : Set α) =>
        if hx : x.1 ∈ s then toLex (Sum.inl ⟨x.1, hx⟩)
        else toLex (Sum.inr ⟨x.1, Or.resolve_left ((Set.mem_union x.1 s t).1 x.2) hx⟩)
      invFun := fun x : (s ⊕ₗ t) =>
        match ofLex x with
        | Sum.inl a => ⟨a.1, Or.inl a.2⟩
        | Sum.inr b => ⟨b.1, Or.inr b.2⟩
      left_inv := fun x => by
        by_cases hx : x.1 ∈ s <;> simp [hx]
      right_inv := fun x => by
        cases x with | _ x' =>
        cases x' with
        | inl a => simp [a.2]
        | inr b =>
          have hb : b.1 ∉ s := fun h' => (hst b.1 h' b.1 b.2).false
          simp [hb]
      map_rel_iff' := fun {a b} => by
        by_cases ha : a.1 ∈ s <;> by_cases hb : b.1 ∈ s
        · simp only [Equiv.coe_fn_mk, dif_pos ha, dif_pos hb]
          change Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inl (⟨a.1, ha⟩ : s)) (Sum.inl (⟨b.1, hb⟩ : s)) ↔ a ≤ b
          constructor
          · intro h; cases h with | inl h1 => exact h1
          · intro h; exact Sum.Lex.inl h
        · have hab : a.1 < b.1 := hst a.1 ha b.1 (Or.resolve_left ((Set.mem_union b.1 s t).1 b.2) hb)
          simp only [Equiv.coe_fn_mk, dif_pos ha, dif_neg hb]
          constructor
          · intro _; exact hab.le
          · intro _; exact Sum.Lex.sep _ _
        · have hba : b.1 < a.1 := hst b.1 hb a.1 (Or.resolve_left ((Set.mem_union a.1 s t).1 a.2) ha)
          simp only [Equiv.coe_fn_mk, dif_neg ha, dif_pos hb]
          constructor
          · intro h; cases h
          · intro h; exact (not_le.2 hba h).elim
        · simp only [Equiv.coe_fn_mk, dif_neg ha, dif_neg hb]
          change Sum.Lex (· ≤ ·) (· ≤ ·)
            (Sum.inr (⟨a.1, Or.resolve_left ((Set.mem_union a.1 s t).1 a.2) ha⟩ : t))
            (Sum.inr (⟨b.1, Or.resolve_left ((Set.mem_union b.1 s t).1 b.2) hb⟩ : t)) ↔ a ≤ b
          constructor
          · intro h; cases h with | inr h1 => exact h1
          · intro h; exact Sum.Lex.inr h }

lemma omega0_opow_lt_omega1 {δ : Ordinal.{0}} (hδ : δ < ω₁) : ω ^ δ < ω₁ := by
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨γ, rfl⟩ | hlim
    · simpa using (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one)
    · rw [Ordinal.opow_succ]
      have hγ : γ < ω₁ := (Order.lt_succ γ).trans hδ
      have h1 : ω ^ γ < ω₁ := ih γ (Order.lt_succ γ) hγ
      rw [Cardinal.lt_omega_iff_card_lt, Ordinal.card_mul, Cardinal.lt_aleph_one_iff]
      rw [Cardinal.lt_omega_iff_card_lt, Cardinal.lt_aleph_one_iff] at h1
      rw [Ordinal.card_omega0]
      exact (mul_le_mul' h1 le_rfl).trans_eq (Cardinal.mul_eq_self le_rfl)
    · have : Countable δ.ToType := countable_toType_of_lt_omega1 hδ
      have hsub : ∀ a : δ.ToType, ω ^ (Ordinal.typein LT.lt a) < ω₁ := by
        intro a
        have ha : Ordinal.typein LT.lt a < δ :=
          (Ordinal.typein_lt_type LT.lt a).trans_eq (Ordinal.type_toType δ)
        exact ih _ ha (ha.trans hδ)
      have hbd : ∃ ξ : (ω₁ : Ordinal.{0}).ToType, ∀ a : δ.ToType,
          ω ^ (Ordinal.typein LT.lt a) < Ordinal.typein LT.lt ξ := by
        have hf : ∀ a : δ.ToType, ∃ x : (ω₁ : Ordinal.{0}).ToType,
            Ordinal.typein LT.lt x = ω ^ (Ordinal.typein LT.lt a) := fun a =>
          Ordinal.typein_surj LT.lt (by rw [Ordinal.type_toType]; exact hsub a)
        choose g hg using hf
        obtain ⟨ξ, hξ⟩ := exists_gt_of_countable_omega1 (Set.countable_range g)
        refine ⟨ξ, fun a => ?_⟩
        rw [← hg a, Ordinal.typein_lt_typein]
        exact hξ (g a) ⟨a, rfl⟩
      obtain ⟨ξ, hξ⟩ := hbd
      have hle : ω ^ δ ≤ Ordinal.typein LT.lt ξ := by
        rw [Ordinal.opow_le_of_isSuccLimit Ordinal.omega0_ne_zero hlim]
        intro γ hγ
        obtain ⟨a, rfl⟩ := Ordinal.typein_surj LT.lt (by rwa [Ordinal.type_toType])
        exact (hξ a).le
      exact hle.trans_lt ((Ordinal.typein_lt_type LT.lt ξ).trans_eq (Ordinal.type_toType ω₁))

/-- Indissectability of `ω ^ δ` for every ordinal `δ`: if two subsets of a well-order each
have order type `< ω ^ δ`, then their union also has order type `< ω ^ δ`. -/
lemma omega0_opow_union_lt (δ : Ordinal.{0}) :
    ∀ {α : Type} [LinearOrder α] [WellFoundedLT α] {A B : Set α},
      typeLT A < ω ^ δ → typeLT B < ω ^ δ → typeLT (A ∪ B : Set α) < ω ^ δ := by
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    intro α _ _ A B hA hB
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨γ, rfl⟩ | hlim
    · simp only [Ordinal.opow_zero] at hA hB ⊢
      have hA0 : typeLT A = 0 := Order.lt_one_iff.1 hA
      have hB0 : typeLT B = 0 := Order.lt_one_iff.1 hB
      have hAe : A = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        have := (Ordinal.type_eq_zero_iff_isEmpty).1 hA0
        exact IsEmpty.false (⟨x, hx⟩ : A)
      have hBe : B = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        have := (Ordinal.type_eq_zero_iff_isEmpty).1 hB0
        exact IsEmpty.false (⟨x, hx⟩ : B)
      simp [hAe, hBe]
    · by_contra hge
      push Not at hge
      let U : Set α := A ∪ B
      have hge' : ω ^ γ * ω ≤ typeLT U := by rwa [← Ordinal.opow_succ]
      let U₀ : Set α := {x : α | ∃ hx : x ∈ U, Ordinal.typein LT.lt (⟨x, hx⟩ : U) < ω ^ γ * ω}
      have hU₀_type : typeLT U₀ = ω ^ γ * ω := by
        have heq : typeLT {x : U | Ordinal.typein LT.lt x < ω ^ γ * ω} = ω ^ γ * ω := by
          by_cases hlt : ω ^ γ * ω < typeLT U
          · obtain ⟨c, hc⟩ := Ordinal.typein_surj LT.lt hlt
            have hset : {x : U | Ordinal.typein LT.lt x < ω ^ γ * ω} = Set.Iio c := by
              ext x; simp [← hc]
            rw [hset]
            change Ordinal.type (α := Set.Iio c) (· < ·) = _
            rw [Ordinal.type_Iio_lt, hc]
          · have heqU : typeLT U = ω ^ γ * ω := le_antisymm (not_lt.1 hlt) hge'
            have hset : {x : U | Ordinal.typein LT.lt x < ω ^ γ * ω} = Set.univ := by
              ext x; simp [← heqU, Ordinal.typein_lt_type]
            rw [hset, typeLT_univ, heqU]
        exact (typeLT_subtype_set U _).symm.trans heq
      have hprod : typeLT (ℕ ×ₗ (ω ^ γ).ToType) = ω ^ γ * ω := by
        rw [typeLT_prodLex, Ordinal.type_toType, Ordinal.type_nat_lt]
      obtain ⟨e⟩ := exists_orderIso_toType hU₀_type
      obtain ⟨e2⟩ := exists_orderIso_toType hprod
      let φ : ℕ ×ₗ (ω ^ γ).ToType ≃o U₀ := e2.trans e.symm
      let K : ℕ → Set α := fun n => Set.range (fun y : (ω ^ γ).ToType => (φ (toLex (n, y))).1)
      have hK_type : ∀ n, typeLT (K n) = ω ^ γ := fun n => by
        have hsm : StrictMono (fun y : (ω ^ γ).ToType => (φ (toLex (n, y))).1) := fun a b hab =>
          φ.strictMono (Prod.Lex.right n hab)
        have h1 := typeLT_image_strictMono hsm Set.univ
        rw [Set.image_univ, typeLT_univ, Ordinal.type_toType] at h1
        exact h1
      have hK_sub : ∀ n, K n ⊆ A ∪ B := fun n x ⟨y, hy⟩ => by
        rw [← hy]; exact (φ (toLex (n, y))).2.1
      have hK_split : ∀ n, typeLT (A ∩ K n : Set α) = ω ^ γ ∨ typeLT (B ∩ K n : Set α) = ω ^ γ := fun n => by
        by_contra hboth
        push Not at hboth
        have hA' : typeLT (A ∩ K n : Set α) < ω ^ γ :=
          lt_of_le_of_ne ((typeLT_mono_subset Set.inter_subset_right).trans_eq (hK_type n)) hboth.1
        have hB' : typeLT (B ∩ K n : Set α) < ω ^ γ :=
          lt_of_le_of_ne ((typeLT_mono_subset Set.inter_subset_right).trans_eq (hK_type n)) hboth.2
        have hun : (A ∩ K n) ∪ (B ∩ K n) = K n := by
          rw [← Set.union_inter_distrib_right, Set.inter_eq_right.2 (hK_sub n)]
        have hlt := ih γ (Order.lt_succ γ) hA' hB'
        rw [hun, hK_type n] at hlt
        exact lt_irrefl _ hlt
      have hinf : {n : ℕ | typeLT (A ∩ K n : Set α) = ω ^ γ}.Infinite ∨
          {n : ℕ | typeLT (B ∩ K n : Set α) = ω ^ γ}.Infinite := by
        by_contra hfin
        push Not at hfin
        have hun : ({n : ℕ | typeLT (A ∩ K n : Set α) = ω ^ γ} ∪
            {n : ℕ | typeLT (B ∩ K n : Set α) = ω ^ γ}) = Set.univ := by
          ext n; simp [hK_split n]
        exact Set.infinite_univ (hun ▸ hfin.1.union hfin.2)
      have hcontra_of_inf : ∀ {S : Set α},
          {n : ℕ | typeLT (S ∩ K n : Set α) = ω ^ γ}.Infinite → ¬ typeLT S < ω ^ Order.succ γ := by
        intro S hS hSlt
        let g : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | typeLT (S ∩ K n : Set α) = ω ^ γ})
        have hg_mono : StrictMono g := Nat.nth_strictMono hS
        have hg_mem : ∀ k, typeLT (S ∩ K (g k) : Set α) = ω ^ γ := fun k =>
          Nat.nth_mem_of_infinite hS k
        have heIso : ∀ k : ℕ, Nonempty ((ω ^ γ).ToType ≃o (S ∩ K (g k) : Set α)) := fun k => by
          obtain ⟨eS⟩ := exists_orderIso_toType (hg_mem k)
          exact ⟨eS.symm⟩
        let ψ := fun k => Classical.choice (heIso k)
        let emb : ℕ ×ₗ (ω ^ γ).ToType → S := fun p =>
          ⟨(ψ (ofLex p).1 (ofLex p).2).1, (ψ (ofLex p).1 (ofLex p).2).2.1⟩
        have hemb : StrictMono emb := by
          intro p q hpq
          cases p with | _ p' => cases q with | _ q' =>
          cases p' with | mk p1 p2 => cases q' with | mk q1 q2 =>
          rcases Prod.lex_iff.1 hpq with h1 | ⟨h1, h2⟩
          · have hlt_g : g p1 < g q1 := hg_mono h1
            obtain ⟨yp, hyp⟩ := (ψ p1 p2).2.2
            obtain ⟨yq, hyq⟩ := (ψ q1 q2).2.2
            change (ψ p1 p2).1 < (ψ q1 q2).1
            rw [← hyp, ← hyq]
            exact φ.strictMono (Prod.Lex.left yp yq hlt_g)
          · subst h1
            exact (ψ p1).strictMono h2
        have hle := typeLT_le_of_strictMono hemb
        rw [hprod, ← Ordinal.opow_succ] at hle
        exact not_lt.2 hle hSlt
      rcases hinf with hinfA | hinfB
      · exact hcontra_of_inf hinfA hA
      · exact hcontra_of_inf hinfB hB
    · rw [Ordinal.lt_opow_of_isSuccLimit Ordinal.omega0_ne_zero hlim] at hA hB ⊢
      obtain ⟨γ₁, hγ₁, hA'⟩ := hA
      obtain ⟨γ₂, hγ₂, hB'⟩ := hB
      let γ := max γ₁ γ₂
      have hγ : γ < δ := max_lt hγ₁ hγ₂
      have hA'' : typeLT A < ω ^ γ :=
        hA'.trans_le (Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_max_left _ _))
      have hB'' : typeLT B < ω ^ γ :=
        hB'.trans_le (Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_max_right _ _))
      exact ⟨γ, hγ, ih γ hγ hA'' hB''⟩

lemma omega0_opow_biUnion_finset_lt {α ι : Type} [LinearOrder α] [WellFoundedLT α]
    {δ : Ordinal.{0}} {F : Finset ι} {A : ι → Set α}
    (hA : ∀ i ∈ F, typeLT (A i) < ω ^ δ) :
    typeLT (⋃ i ∈ F, A i : Set α) < ω ^ δ := by
  classical
  induction F using Finset.induction with
  | empty =>
    have he : (⋃ i ∈ (∅ : Finset ι), A i) = ∅ := by simp
    rw [he]
    have h0 : typeLT (∅ : Set α) = 0 := Ordinal.type_eq_zero_iff_isEmpty.2 inferInstance
    rw [h0]
    exact Ordinal.opow_pos δ Ordinal.omega0_pos
  | @insert a s ha ih =>
    have hins : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext x; simp
    rw [hins]
    exact omega0_opow_union_lt δ (hA a (Finset.mem_insert_self a s))
      (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

lemma typeLT_sdiff_of_lt_omega0_opow {α : Type} [LinearOrder α] [WellFoundedLT α]
    {δ : Ordinal.{0}} {A B : Set α} (hA : typeLT A = ω ^ δ) (hB : typeLT B < ω ^ δ) :
    typeLT (A \ B : Set α) = ω ^ δ := by
  refine le_antisymm ((typeLT_mono_subset Set.sdiff_subset).trans_eq hA) ?_
  by_contra hlt
  push Not at hlt
  have h1 := omega0_opow_union_lt δ hlt hB
  have hsub : A ⊆ (A \ B) ∪ B := fun x hx => by
    by_cases h : x ∈ B
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  have h2 := (typeLT_mono_subset hsub).trans_lt h1
  rw [hA] at h2
  exact lt_irrefl _ h2

lemma typeLT_finite_lt_omega0 {α : Type} [LinearOrder α] [WellFoundedLT α]
    {F : Set α} (hF : F.Finite) : typeLT F < ω := by
  rw [Ordinal.lt_omega0]
  have : Finite F := hF.to_subtype
  have : Fintype F := Fintype.ofFinite F
  exact ⟨Fintype.card F, by simp [Ordinal.type_fintype]⟩

lemma typeLT_sdiff_finset_omega0_opow {α : Type} [LinearOrder α] [WellFoundedLT α]
    {δ : Ordinal.{0}} (hδ : 1 ≤ δ) {A : Set α} (hA : typeLT A = ω ^ δ) (F : Finset α) :
    typeLT (A \ (F : Set α) : Set α) = ω ^ δ := by
  refine typeLT_sdiff_of_lt_omega0_opow hA ?_
  have h1 : typeLT (F : Set α) < ω := typeLT_finite_lt_omega0 F.finite_toSet
  have h2 : ω ≤ ω ^ δ := by simpa using Ordinal.opow_le_opow_right Ordinal.omega0_pos hδ
  exact h1.trans_le h2

lemma isSuccLimit_of_add_right {a b : Ordinal.{0}}
    (hab : Order.IsSuccLimit (a + b)) (hb : b ≠ 0) : Order.IsSuccLimit b := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit b with h0 | ⟨c, rfl⟩ | hlim
  · exact (hb h0).elim
  · exfalso
    rw [Order.succ_eq_add_one, ← add_assoc, ← Order.succ_eq_add_one] at hab
    exact Order.not_isSuccLimit_succ (a + c) hab
  · exact hlim

/-- Cantor Normal Form for limit ordinals: every limit ordinal is a finite sum of
`ω ^ η` with `1 ≤ η`. -/
lemma cnf_limit (α : Ordinal.{0}) (hα : Order.IsSuccLimit α) :
    ∃ L : List Ordinal.{0}, (∀ η ∈ L, 1 ≤ η) ∧ α = (L.map (fun η => ω ^ η)).sum := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have hα0 : α ≠ 0 := hα.ne_bot
    have hωα : ω ≤ α := Ordinal.omega0_le_of_isSuccLimit hα
    let e := Ordinal.log ω α
    have he1 : 1 ≤ e := by
      have h0 : Order.succ (0 : Ordinal.{0}) ≤ e :=
        Order.succ_le_iff.2 (Ordinal.log_pos Ordinal.one_lt_omega0 hα0 hωα)
      rwa [Order.succ_eq_add_one, zero_add] at h0
    have hle : ω ^ e ≤ α := Ordinal.opow_log_le_self ω hα0
    let r := α - ω ^ e
    have hadd : ω ^ e + r = α := Ordinal.add_sub_cancel_of_le hle
    have hr_lt : r < α := Ordinal.sub_omega0_opow_log_lt hα0
    by_cases hr0 : r = 0
    · refine ⟨[e], by simp [he1], ?_⟩
      simpa [hr0] using hadd.symm
    · have hr_lim : Order.IsSuccLimit r := by
        rw [← hadd] at hα
        exact isSuccLimit_of_add_right hα hr0
      obtain ⟨L, hL1, hLsum⟩ := ih r hr_lt hr_lim
      refine ⟨e :: L, ?_, ?_⟩
      · intro η hη
        rcases List.mem_cons.1 hη with rfl | hmem
        · exact he1
        · exact hL1 η hmem
      · simp only [List.map_cons, List.sum_cons, ← hLsum, hadd]

/-- Splitting a well-order of type `L.sum` into `L.length` contiguous disjoint blocks. -/
lemma partition_of_list_sum (L : List Ordinal.{0}) :
    ∀ {α : Type} [LinearOrder α] [WellFoundedLT α],
      typeLT α = L.sum →
      ∃ B : Fin L.length → Set α,
        (∀ i, typeLT (B i) = L.get i) ∧
        (∀ i j : Fin L.length, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y) := by
  induction L with
  | nil =>
    intro α _ _ _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | cons a t ih =>
    intro α _ _ hα
    simp only [List.sum_cons] at hα
    have hsum : typeLT (a.ToType ⊕ₗ t.sum.ToType) = a + t.sum := by
      rw [typeLT_sumLex, Ordinal.type_toType, Ordinal.type_toType]
    obtain ⟨e1⟩ := exists_orderIso_toType hα
    obtain ⟨e2⟩ := exists_orderIso_toType hsum
    let φ : a.ToType ⊕ₗ t.sum.ToType ≃o α := e2.trans e1.symm
    let A0 : Set α := Set.range (fun x : a.ToType => φ (toLex (Sum.inl x)))
    let R : Set α := Set.range (fun y : t.sum.ToType => φ (toLex (Sum.inr y)))
    have hA0 : typeLT A0 = a := by
      have hsm : StrictMono (fun x : a.ToType => φ (toLex (Sum.inl x))) := fun x y hxy =>
        φ.strictMono (Sum.Lex.inl hxy)
      have h1 := typeLT_image_strictMono hsm Set.univ
      rw [Set.image_univ, typeLT_univ, Ordinal.type_toType] at h1
      exact h1
    have hR : typeLT R = t.sum := by
      have hsm : StrictMono (fun x : t.sum.ToType => φ (toLex (Sum.inr x))) := fun x y hxy =>
        φ.strictMono (Sum.Lex.inr hxy)
      have h1 := typeLT_image_strictMono hsm Set.univ
      rw [Set.image_univ, typeLT_univ, Ordinal.type_toType] at h1
      exact h1
    obtain ⟨BR, hBR_type, hBR_ord⟩ := ih hR
    let B : Fin (t.length + 1) → Set α := Fin.cases A0 (fun i => Subtype.val '' BR i)
    refine ⟨B, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hA0
      · intro j
        change typeLT (Subtype.val '' BR j : Set α) = t.get j
        rw [typeLT_image_val, hBR_type j]
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun j' _ => ?_) j
        rintro x ⟨ax, rfl⟩ y ⟨⟨yr, ⟨ty, rfl⟩⟩, _, rfl⟩
        exact φ.strictMono (Sum.Lex.sep ax ty)
      · refine Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun j' h => ?_) j
        rintro x ⟨xr, hxr, rfl⟩ y ⟨yr, hyr, rfl⟩
        exact hBR_ord i' j' (Fin.succ_lt_succ_iff.1 h) xr hxr yr hyr

lemma typeLT_of_ordered_blocks {L : List Ordinal.{0}} {α : Type} [LinearOrder α] [WellFoundedLT α]
    {B : Fin L.length → Set α}
    (hB : ∀ i, typeLT (B i) = L.get i)
    (hord : ∀ i j : Fin L.length, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y) :
    typeLT (⋃ i : Fin L.length, B i : Set α) = L.sum := by
  induction L with
  | nil =>
    simp only [List.length_nil, List.sum_nil]
    have : IsEmpty (⋃ i : Fin 0, B i : Set α) :=
      ⟨fun ⟨_, hx⟩ => by obtain ⟨i, _⟩ := Set.mem_iUnion.1 hx; exact Fin.elim0 i⟩
    exact Ordinal.type_eq_zero_iff_isEmpty.2 inferInstance
  | cons a t ih =>
    have hun : (⋃ i : Fin (a :: t).length, B i) =
        B 0 ∪ ⋃ j : Fin t.length, B j.succ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi
      · rintro (h | ⟨j, hj⟩)
        · exact ⟨0, h⟩
        · exact ⟨j.succ, hj⟩
    rw [hun, typeLT_union_le_add]
    · rw [hB 0, List.sum_cons]
      congr 1
      exact ih (fun j => hB j.succ) (fun i j hij => hord i.succ j.succ (Fin.succ_lt_succ_iff.2 hij))
    · intro x hx y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      exact hord 0 j.succ (Fin.succ_pos j) x hx y hj

lemma hasPathOrIndep_of_orderIso {α : Ordinal.{0}} {V : Type} [LinearOrder V] [WellFoundedLT V]
    (hV : typeLT V = α) (h : HasPathOrIndepSetOfType α) :
    ∀ G : SimpleGraph V,
      (∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) ∨
      (∃ s : Set V, G.IsIndepSet s ∧ typeLT s = α) := by
  intro G
  obtain ⟨e⟩ := exists_orderIso_toType hV
  let G' : SimpleGraph α.ToType := G.comap e.symm
  rcases h G' with ⟨f, hf_inj, hf_adj⟩ | ⟨s, hs_indep, hs_type⟩
  · exact Or.inl ⟨fun n => e.symm (f n), e.symm.injective.comp hf_inj, hf_adj⟩
  · refine Or.inr ⟨e.symm '' s, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy hadj
      exact hs_indep hx hy (fun h => hxy (congrArg e.symm h)) hadj
    · rw [typeLT_image_strictMono e.symm.strictMono, hs_type]

lemma hasPathOrIndep_iff_of_orderIso {α : Ordinal.{0}} {V : Type} [LinearOrder V] [WellFoundedLT V]
    (hV : typeLT V = α) :
    HasPathOrIndepSetOfType α ↔
      ∀ G : SimpleGraph V,
        (∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) ∨
        (∃ s : Set V, G.IsIndepSet s ∧ typeLT s = α) := by
  constructor
  · exact hasPathOrIndep_of_orderIso hV
  · intro h G
    obtain ⟨e⟩ := exists_orderIso_toType hV
    let G' : SimpleGraph V := G.comap e
    rcases h G' with ⟨f, hf_inj, hf_adj⟩ | ⟨s, hs_indep, hs_type⟩
    · exact Or.inl ⟨fun n => e (f n), e.injective.comp hf_inj, hf_adj⟩
    · refine Or.inr ⟨e '' s, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy hadj
        exact hs_indep hx hy (fun h => hxy (congrArg e h)) hadj
      · rw [typeLT_image_strictMono e.strictMono, hs_type]

end OrdinalToolkit

/- ## Section 2: Finite Orientation and `ℕ`-Coloring for Finite Set Mappings -/

section FiniteSetMappings

/-- If `G` has no infinite simple path, every nonempty subset `s` contains a vertex with
finitely many neighbors inside `s`. -/
lemma exists_finite_deg_in_subset {V : Type*} {G : SimpleGraph V}
    (hno : ¬ ∃ p : ℕ → V, Function.Injective p ∧ ∀ n, G.Adj (p n) (p (n + 1)))
    {s : Set V} (hs : s.Nonempty) :
    ∃ x ∈ s, {y ∈ s | G.Adj x y}.Finite := by
  classical
  by_contra hall
  push Not at hall
  have hnext : ∀ (x : V) (hx : x ∈ s) (L : Finset V),
      ∃ y ∈ s, G.Adj x y ∧ y ∉ L := fun x hx L => by
    have hinf := hall x hx
    have hne : ({y ∈ s | G.Adj x y} \ (L : Set V)).Nonempty :=
      (hinf.sdiff L.finite_toSet).nonempty
    obtain ⟨y, ⟨hys, hadj⟩, hyL⟩ := hne
    exact ⟨y, hys, hadj, hyL⟩
  let stepFn : {p : V × Finset V // p.1 ∈ s ∧ p.1 ∈ p.2} →
      {p : V × Finset V // p.1 ∈ s ∧ p.1 ∈ p.2} := fun prev =>
    let h := hnext prev.1.1 prev.2.1 prev.1.2
    let y := Classical.choose h
    have hy := Classical.choose_spec h
    ⟨(y, insert y prev.1.2), hy.1, Finset.mem_insert_self y _⟩
  let initSt : {p : V × Finset V // p.1 ∈ s ∧ p.1 ∈ p.2} :=
    let x0 := Classical.choose hs
    ⟨(x0, {x0}), Classical.choose_spec hs, Finset.mem_singleton_self x0⟩
  let build : ℕ → {p : V × Finset V // p.1 ∈ s ∧ p.1 ∈ p.2} := fun n => stepFn^[n] initSt
  have hbuild_succ : ∀ n, build (n + 1) = stepFn (build n) := fun n =>
    Function.iterate_succ_apply' stepFn n initSt
  have hsub : ∀ m n, m ≤ n → (build m).1.2 ⊆ (build n).1.2 := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.refl _
    | step _ ih =>
      rw [hbuild_succ]
      exact ih.trans (Finset.subset_insert _ _)
  have hnotmem : ∀ n, (build (n + 1)).1.1 ∉ (build n).1.2 := fun n => by
    rw [hbuild_succ]
    exact (Classical.choose_spec (hnext (build n).1.1 (build n).2.1 (build n).1.2)).2.2
  have hadj : ∀ n, G.Adj (build n).1.1 (build (n + 1)).1.1 := fun n => by
    rw [hbuild_succ]
    exact (Classical.choose_spec (hnext (build n).1.1 (build n).2.1 (build n).1.2)).2.1
  have hinj : Function.Injective (fun n => (build n).1.1) := by
    intro m n hmn
    dsimp only at hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (build m).1.1 ∈ (build (n - 1)).1.2 :=
        hsub m (n - 1) (Nat.le_sub_one_of_lt hlt) (build m).2.2
      have h2 : (build ((n - 1) + 1)).1.1 ∉ (build (n - 1)).1.2 := hnotmem (n - 1)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega)), ← hmn] at h2
      exact h2 h1
    · have h1 : (build n).1.1 ∈ (build (m - 1)).1.2 :=
        hsub n (m - 1) (Nat.le_sub_one_of_lt hgt) (build n).2.2
      have h2 : (build ((m - 1) + 1)).1.1 ∉ (build (m - 1)).1.2 := hnotmem (m - 1)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega)), hmn] at h2
      exact h2 h1
  exact hno ⟨fun n => (build n).1.1, hinj, hadj⟩

private structure PartialOrient {V : Type*} (G : SimpleGraph V) where
  dom : Set V
  f : V → Finset V
  irr : ∀ x, x ∉ f x
  cov : ∀ x ∈ dom, ∀ y, G.Adj x y → y ∈ f x ∨ (y ∈ dom ∧ x ∈ f y)
  out : ∀ x ∉ dom, f x = ∅

private instance partialOrientOrder {V : Type*} (G : SimpleGraph V) :
    PartialOrder (PartialOrient G) where
  le p q := p.dom ⊆ q.dom ∧ ∀ x ∈ p.dom, p.f x = q.f x
  le_refl p := ⟨Subset.refl _, fun _ _ => rfl⟩
  le_trans p q r hpq hqr := ⟨hpq.1.trans hqr.1, fun x hx => (hpq.2 x hx).trans (hqr.2 x (hpq.1 hx))⟩
  le_antisymm p q hpq hqp := by
    cases p with | mk dp fp ip cp op =>
    cases q with | mk dq fq iq cq oq =>
    dsimp at hpq hqp
    have hd : dp = dq := Subset.antisymm hpq.1 hqp.1
    subst hd
    have hf : fp = fq := by
      funext x
      by_cases hx : x ∈ dp
      · exact hpq.2 x hx
      · rw [op x hx, oq x hx]
    subst hf
    rfl

/-- Every graph without an infinite simple path admits a finite orientation `F : V → Finset V`. -/
lemma finiteOrientation {V : Type*} (G : SimpleGraph V)
    (hno : ¬ ∃ p : ℕ → V, Function.Injective p ∧ ∀ n, G.Adj (p n) (p (n + 1))) :
    ∃ F : V → Finset V, (∀ x, x ∉ F x) ∧ (∀ x y, G.Adj x y → y ∈ F x ∨ x ∈ F y) := by
  classical
  have hchain : ∀ c : Set (PartialOrient G), IsChain (· ≤ ·) c → BddAbove c := by
    intro c hch
    let S := ⋃ p ∈ c, p.dom
    let f : V → Finset V := fun x =>
      if hx : ∃ p ∈ c, x ∈ p.dom then (Classical.choose hx).f x else ∅
    have hf_eq : ∀ p ∈ c, ∀ x ∈ p.dom, f x = p.f x := fun p hp x hx => by
      have hex : ∃ q ∈ c, x ∈ q.dom := ⟨p, hp, hx⟩
      simp only [f, dif_pos hex]
      let q := Classical.choose hex
      have hq := Classical.choose_spec hex
      rcases hch.total hq.1 hp with ⟨_, hqp⟩ | ⟨_, hpq⟩
      · exact hqp x hq.2
      · exact (hpq x hx).symm
    let ub : PartialOrient G :=
      { dom := S
        f := f
        irr := fun x => by
          by_cases hex : ∃ p ∈ c, x ∈ p.dom
          · obtain ⟨p, hp, hxp⟩ := hex
            rw [hf_eq p hp x hxp]
            exact p.irr x
          · simp [f, hex]
        cov := fun x hx y hadj => by
          obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 hx
          rcases p.cov x hxp y hadj with h1 | ⟨hy, h2⟩
          · left; rwa [hf_eq p hp x hxp]
          · right; refine ⟨Set.mem_biUnion hp hy, ?_⟩; rwa [hf_eq p hp y hy]
        out := fun x hx => by
          have hne : ¬ ∃ p ∈ c, x ∈ p.dom := fun ⟨p, hp, hxp⟩ => hx (Set.mem_biUnion hp hxp)
          simp [f, hne] }
    exact ⟨ub, fun p hp => ⟨Set.subset_biUnion_of_mem hp, fun x hx => (hf_eq p hp x hx).symm⟩⟩
  obtain ⟨m, hm_max⟩ := zorn_le hchain
  have huniv : m.dom = Set.univ := by
    by_contra hne
    have hcomp : m.domᶜ.Nonempty := Set.nonempty_compl.2 hne
    obtain ⟨x, hx, hfin⟩ := exists_finite_deg_in_subset hno hcomp
    let m' : PartialOrient G :=
      { dom := insert x m.dom
        f := Function.update m.f x hfin.toFinset
        irr := fun z => by
          by_cases hzx : z = x
          · subst hzx; simp
          · simp [hzx, m.irr z]
        cov := fun z hz y hadj => by
          rcases Set.mem_insert_iff.1 hz with rfl | hzm
          · by_cases hym : y ∈ m.dom
            · rcases m.cov y hym z hadj.symm with h1 | ⟨hz', _⟩
              · right; refine ⟨Set.mem_insert_of_mem z hym, ?_⟩
                have hyx : y ≠ z := hadj.ne'
                simp [hyx, h1]
              · exact (hx hz').elim
            · left; simp [hfin.mem_toFinset, hym, hadj]
          · have hzx : z ≠ x := fun h => hx (h ▸ hzm)
            rcases m.cov z hzm y hadj with h1 | ⟨hym, h2⟩
            · left; simp [hzx, h1]
            · right
              have hyx : y ≠ x := fun h => hx (h ▸ hym)
              exact ⟨Set.mem_insert_of_mem x hym, by simp [hyx, h2]⟩
        out := fun z hz => by
          have hzx : z ≠ x := fun h => hz (h ▸ Set.mem_insert x m.dom)
          have hzm : z ∉ m.dom := fun h => hz (Set.mem_insert_of_mem x h)
          simp [hzx, m.out z hzm] }
    have hle : m ≤ m' :=
      ⟨Set.subset_insert x m.dom, fun z hz => by
        have hzx : z ≠ x := fun h => hx (h ▸ hz)
        simp [m', hzx]⟩
    have hge : m' ≤ m := hm_max hle
    exact hx (hge.1 (Set.mem_insert x m.dom))
  refine ⟨m.f, m.irr, fun x y hadj => ?_⟩
  have hx : x ∈ m.dom := huniv ▸ Set.mem_univ x
  rcases m.cov x hx y hadj with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Every finite set mapping on a set of cardinality `≤ ℵ₁` is `ℕ`-colorable. -/
lemma natColoring_of_finsetMapping {V : Type} (hcard : #V ≤ ℵ₁)
    (F : V → Finset V) (hirr : ∀ x, x ∉ F x) :
    ∃ c : V → ℕ, ∀ x y, y ∈ F x → c x ≠ c y := by
  classical
  have hmk : #V ≤ #(ω₁ : Ordinal.{0}).ToType := by
    simpa [Cardinal.mk_toType, Ordinal.card_omega] using hcard
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hmk
  -- One-step F-closure
  let step : Set V → Set V := fun s => s ∪ ⋃ x ∈ s, (F x : Set V)
  have hstep_cnt : ∀ s : Set V, s.Countable → (step s).Countable := fun s hs =>
    hs.union (hs.biUnion fun x _ => (F x).countable_toSet)
  let cl : Set V → Set V := fun s => ⋃ n : ℕ, step^[n] s
  have hcl_cnt : ∀ s : Set V, s.Countable → (cl s).Countable := fun s hs =>
    Set.countable_iUnion fun n => by
      induction n with
      | zero => exact hs
      | succ n ih => simpa [Function.iterate_succ_apply'] using hstep_cnt _ ih
  have hcl_sub : ∀ s : Set V, s ⊆ cl s := fun s =>
    Set.subset_iUnion (fun n => step^[n] s) 0
  have hcl_mono : Monotone cl := fun s t hst =>
    Set.iUnion_mono fun n => by
      induction n with
      | zero => exact hst
      | succ n ih =>
        intro x hx
        simp only [Function.iterate_succ_apply', step, Set.mem_union, Set.mem_iUnion] at hx ⊢
        rcases hx with hx | ⟨y, hy, hxy⟩
        · exact Or.inl (ih hx)
        · exact Or.inr ⟨y, ih hy, hxy⟩
  have hcl_closed : ∀ s : Set V, ∀ x ∈ cl s, ∀ y ∈ F x, y ∈ cl s := by
    intro s x hx y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inr (Set.mem_biUnion hn hy)
  have : NoMaxOrder (ω₁ : Ordinal.{0}).ToType :=
    ⟨fun x => by
      obtain ⟨y, hy⟩ := exists_gt_of_countable_omega1 (Set.countable_singleton x)
      exact ⟨y, hy x rfl⟩⟩
  -- M ξ = F-closure of {v | e v < ξ}
  let M : (ω₁ : Ordinal.{0}).ToType → Set V := fun ξ => cl {v : V | e v < ξ}
  have hM_cnt : ∀ ξ : (ω₁ : Ordinal.{0}).ToType, (M ξ).Countable := fun ξ => by
    refine hcl_cnt _ ?_
    have hpre : {v : V | e v < ξ} = e ⁻¹' Set.Iio ξ := rfl
    rw [hpre]
    exact (countable_Iio_omega1 ξ).preimage e.injective
  have hM_mono : Monotone M := fun ξ₁ ξ₂ hle =>
    hcl_mono fun v hv => lt_of_lt_of_le hv hle
  -- Every v lies in M (Order.succ (e v))
  have hv_mem : ∀ v : V, ∃ ξ : (ω₁ : Ordinal.{0}).ToType, v ∈ M (Order.succ ξ) := fun v =>
    ⟨e v, hcl_sub _ (Order.lt_succ (e v))⟩
  -- rank v = least ξ with v ∈ M (Order.succ ξ)
  let rank : V → (ω₁ : Ordinal.{0}).ToType := fun v =>
    WellFounded.min wellFounded_lt {ξ : (ω₁ : Ordinal.{0}).ToType | v ∈ M (Order.succ ξ)} (hv_mem v)
  have hrank_mem : ∀ v : V, v ∈ M (Order.succ (rank v)) := fun v =>
    WellFounded.min_mem wellFounded_lt {ξ : (ω₁ : Ordinal.{0}).ToType | v ∈ M (Order.succ ξ)} (hv_mem v)
  have hrank_min : ∀ v ξ, v ∈ M (Order.succ ξ) → rank v ≤ ξ := fun v ξ h =>
    le_of_not_gt (WellFounded.not_lt_min wellFounded_lt
      {η : (ω₁ : Ordinal.{0}).ToType | v ∈ M (Order.succ η)} h)
  have hM_not_mem : ∀ v : V, v ∉ M (rank v) := by
    intro v hv
    have hsub_union : ∀ n : ℕ, step^[n] {u : V | e u < rank v} ⊆
        ⋃ (η : (ω₁ : Ordinal.{0}).ToType) (_ : η < rank v), M (Order.succ η) := by
      intro n
      induction n with
      | zero =>
        intro u hu
        refine Set.mem_iUnion₂.2 ⟨e u, hu, hcl_sub _ (Order.lt_succ (e u))⟩
      | succ n ih =>
        intro u hu
        rw [Function.iterate_succ_apply'] at hu
        rcases hu with hu | hu
        · exact ih hu
        · obtain ⟨w, hw, huw⟩ := Set.mem_iUnion₂.1 hu
          obtain ⟨η, hη, hwη⟩ := Set.mem_iUnion₂.1 (ih hw)
          exact Set.mem_iUnion₂.2 ⟨η, hη, hcl_closed _ w hwη u huw⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hv
    obtain ⟨η, hη, hvη⟩ := Set.mem_iUnion₂.1 (hsub_union n hn)
    exact not_le.2 hη (hrank_min v η hvη)
  -- Each layer D ξ = {v | rank v = ξ} ⊆ M (Order.succ ξ) is countable; pick non-dependent idx ξ : V → ℕ
  have hidx_ex : ∀ ξ : (ω₁ : Ordinal.{0}).ToType,
      ∃ f : V → ℕ, ∀ u w : V, rank u = ξ → rank w = ξ → f u = f w → u = w := fun ξ => by
    have hsub : {v : V | rank v = ξ} ⊆ M (Order.succ ξ) := fun v hv => hv ▸ hrank_mem v
    have hcnt : Countable {v : V // rank v = ξ} :=
      Set.countable_coe_iff.1 ((hM_cnt (Order.succ ξ)).mono hsub)
    obtain ⟨g, hg⟩ := @Countable.exists_injective_nat _ hcnt
    refine ⟨fun v => if h : rank v = ξ then g ⟨v, h⟩ else 0, fun u w hu hw heq => ?_⟩
    simp only [dif_pos hu, dif_pos hw] at heq
    exact congrArg Subtype.val (hg heq)
  choose idx hidx_inj using hidx_ex
  let key : V → (ω₁ : Ordinal.{0}).ToType ×ₗ ℕ := fun v => toLex (rank v, idx (rank v) v)
  let prec : V → V → Prop := fun u v => key u < key v
  have hwf : WellFounded prec := InvImage.wf key wellFounded_lt
  have hfin_nbrs : ∀ v : V,
      {u : V | prec u v ∧ (u ∈ F v ∨ v ∈ F u)}.Finite := fun v => by
    have hsub : {u : V | prec u v ∧ (u ∈ F v ∨ v ∈ F u)} ⊆
        (F v : Set V) ∪ {u : V | rank u = rank v ∧ idx (rank v) u < idx (rank v) v} := by
      intro u ⟨huv, hedge⟩
      rcases Prod.lex_iff.1 huv with hlt | ⟨heq, hlt_idx⟩
      · left
        rcases hedge with h1 | h2
        · exact h1
        · exfalso
          have huM : u ∈ M (rank v) :=
            hM_mono (Order.succ_le_of_lt hlt) (hrank_mem u)
          exact hM_not_mem v (hcl_closed _ u huM v h2)
      · right
        have heq' : rank u = rank v := heq
        have hlt_idx' : idx (rank u) u < idx (rank v) v := hlt_idx
        rw [heq'] at hlt_idx'
        exact ⟨heq', hlt_idx'⟩
    refine ((F v).finite_toSet.union ?_).subset hsub
    let S := {u : V | rank u = rank v ∧ idx (rank v) u < idx (rank v) v}
    let g : S → Fin (idx (rank v) v) := fun u => ⟨idx (rank v) u.1, u.2.2⟩
    have hg_inj : Function.Injective g := fun a b hab =>
      Subtype.ext (hidx_inj (rank v) a.1 b.1 a.2.1 b.2.1 (congrArg Fin.val hab))
    exact Set.finite_coe_iff.1 (Finite.of_injective g hg_inj)
  -- Greedy coloring along prec by well-founded recursion
  let c : V → ℕ := hwf.fix fun v rec =>
    let N := (hfin_nbrs v).toFinset
    (N.attach.image fun u => rec u.1 ((hfin_nbrs v).mem_toFinset.1 u.2).1).sup id + 1
  refine ⟨c, fun x y hyx => ?_⟩
  have hxy_ne : x ≠ y := fun h => hirr x (h ▸ hyx)
  have hkey_ne : key x ≠ key y := by
    intro hk
    have hr : rank x = rank y := congrArg (fun p => (ofLex p).1) hk
    have hi : idx (rank x) x = idx (rank y) y := congrArg (fun p => (ofLex p).2) hk
    rw [hr] at hi
    exact hxy_ne (hidx_inj (rank y) x y hr rfl hi)
  rcases lt_or_gt_of_ne hkey_ne with hlt | hgt
  · -- key x < key y, so x is a prec-smaller neighbor of y
    have hmem : x ∈ (hfin_nbrs y).toFinset :=
      (hfin_nbrs y).mem_toFinset.2 ⟨hlt, Or.inr hyx⟩
    have hcy : c y = ((hfin_nbrs y).toFinset.attach.image
        fun u => c u.1).sup id + 1 := WellFounded.fix_eq hwf _ y
    have hle : c x ≤ ((hfin_nbrs y).toFinset.attach.image fun u => c u.1).sup id :=
      Finset.le_sup (f := id)
        (Finset.mem_image.2 ⟨⟨x, hmem⟩, Finset.mem_attach _ _, rfl⟩)
    omega
  · -- key y < key x, so y is a prec-smaller neighbor of x
    have hmem : y ∈ (hfin_nbrs x).toFinset :=
      (hfin_nbrs x).mem_toFinset.2 ⟨hgt, Or.inl hyx⟩
    have hcx : c x = ((hfin_nbrs x).toFinset.attach.image
        fun u => c u.1).sup id + 1 := WellFounded.fix_eq hwf _ x
    have hle : c y ≤ ((hfin_nbrs x).toFinset.attach.image fun u => c u.1).sup id :=
      Finset.le_sup (f := id)
        (Finset.mem_image.2 ⟨⟨y, hmem⟩, Finset.mem_attach _ _, rfl⟩)
    omega

end FiniteSetMappings

/-- Custom well-ordered sigma type `LexSigma I F` with lexicographic order. -/
structure LexSigma (I : Type) (F : I → Type) where
  fst : I
  snd : F fst

instance lexSigmaLinearOrder {I : Type} {F : I → Type}
    [LinearOrder I] [∀ i, LinearOrder (F i)] : LinearOrder (LexSigma I F) where
  le a b := a.fst < b.fst ∨ ∃ h : a.fst = b.fst, h ▸ a.snd ≤ b.snd
  lt a b := a.fst < b.fst ∨ ∃ h : a.fst = b.fst, h ▸ a.snd < b.snd
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    cases a with | mk ia xa =>
    cases b with | mk ib xb =>
    cases c with | mk ic xc =>
    rcases hab with h1 | ⟨h1, h2⟩
    · rcases hbc with h3 | ⟨h3, _⟩
      · exact Or.inl (h1.trans h3)
      · dsimp at h3; subst h3; exact Or.inl h1
    · dsimp at h1; subst h1
      rcases hbc with h3 | ⟨h3, h4⟩
      · exact Or.inl h3
      · dsimp at h3; subst h3; exact Or.inr ⟨rfl, h2.trans h4⟩
  lt_iff_le_not_ge a b := by
    cases a with | mk ia xa =>
    cases b with | mk ib xb =>
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, by rintro (h2 | ⟨heq, _⟩); exact h1.asymm h2; exact h1.ne heq.symm⟩
      · dsimp at h1; subst h1
        refine ⟨Or.inr ⟨rfl, h2.le⟩, ?_⟩
        rintro (h3 | ⟨_, h3⟩)
        · exact lt_irrefl _ h3
        · exact not_le.2 h2 h3
    · rintro ⟨h1 | ⟨h1, h2⟩, hnot⟩
      · exact Or.inl h1
      · dsimp at h1; subst h1
        refine Or.inr ⟨rfl, lt_of_le_of_ne h2 fun heq => hnot ?_⟩
        exact Or.inr ⟨rfl, heq.ge⟩
  le_antisymm a b hab hba := by
    cases a with | mk i x =>
    cases b with | mk j y =>
    rcases hab with h1 | ⟨h1, h2⟩
    · rcases hba with h3 | ⟨h3, _⟩
      · exact (h1.asymm h3).elim
      · exact (h1.ne h3.symm).elim
    · dsimp at h1; subst h1
      rcases hba with h3 | ⟨_, h3⟩
      · exact (lt_irrefl _ h3).elim
      · congr; exact le_antisymm h2 h3
  le_total a b := by
    cases a with | mk i x =>
    cases b with | mk j y =>
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl h)
    · subst h
      rcases le_total x y with hxy | hyx
      · exact Or.inl (Or.inr ⟨rfl, hxy⟩)
      · exact Or.inr (Or.inr ⟨rfl, hyx⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

instance lexSigmaWellFoundedLT {I : Type} {F : I → Type}
    [LinearOrder I] [WellFoundedLT I] [∀ i, LinearOrder (F i)] [∀ i, WellFoundedLT (F i)] :
    WellFoundedLT (LexSigma I F) := by
  refine ⟨⟨fun a => ?_⟩⟩
  cases a with | mk i x =>
  induction i using WellFoundedLT.induction with
  | ind i ih_i =>
    induction x using WellFoundedLT.induction with
    | ind x ih_x =>
      refine Acc.intro (⟨i, x⟩ : LexSigma I F) fun b hb => ?_
      cases b with | mk j y =>
      rcases hb with hlt | ⟨heq, hlt⟩
      · exact ih_i j hlt y
      · dsimp at heq; subst heq
        exact ih_x y hlt

/- ## Section 4: Kolmogorov 0-1 Splitting for Countable Indecomposable Ordinals -/

section KolmogorovSplit

noncomputable def fairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

lemma fairCoin_isProb : IsProbabilityMeasure fairCoin := by
  refine ⟨?_⟩
  simp only [fairCoin, Measure.add_apply, Measure.smul_apply, _root_.smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

lemma fairCoin_map_not : fairCoin.map Bool.not = fairCoin := by
  have hm : Measurable Bool.not := measurable_of_countable _
  ext s _
  rw [Measure.map_apply hm MeasurableSpace.measurableSet_top]
  simp only [fairCoin, Measure.add_apply, Measure.smul_apply, _root_.smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSpace.measurableSet_top]
  exact add_comm _ _

/-- **2-Way Countable Splitting via Kolmogorov's 0-1 Law**:
If `U` has countable additively indecomposable order type `ω ^ δ` (`1 ≤ δ < ω₁`) and
`f : U → ℕ` has all fibers of order type `< ω ^ δ`, then there exists `P : Set ℕ` such that
both `f ⁻¹' P` and `f ⁻¹' Pᶜ` have full order type `ω ^ δ`. -/
lemma countable_split_two {U : Type} [LinearOrder U] [WellFoundedLT U]
    {δ : Ordinal.{0}} (_ : 1 ≤ δ) (hδc : δ < ω₁)
    (hU : typeLT U = ω ^ δ) (f : U → ℕ)
    (hf : ∀ c : ℕ, typeLT (f ⁻¹' {c}) < ω ^ δ) :
    ∃ P : Set ℕ, typeLT (f ⁻¹' P) = ω ^ δ ∧ typeLT (f ⁻¹' Pᶜ) = ω ^ δ := by
  have : IsProbabilityMeasure fairCoin := fairCoin_isProb
  let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => fairCoin)
  have : IsProbabilityMeasure μ := inferInstance
  have hU_cnt : Countable U :=
    countable_of_typeLT_lt_omega1 (hU ▸ omega0_opow_lt_omega1 hδc)
  let s : ℕ → MeasurableSpace (ℕ → Bool) :=
    fun n => MeasurableSpace.comap (fun g : ℕ → Bool => g n) (inferInstance : MeasurableSpace Bool)
  have hs_le : ∀ n : ℕ, s n ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) := fun n => by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := hA
    exact (measurable_pi_apply n) hB
  have hindep : iIndep s μ := by
    have h1 : iIndepFun (fun (n : ℕ) (g : ℕ → Bool) => g n) μ :=
      iIndepFun_infinitePi (P := fun _ : ℕ => fairCoin) (X := fun _ b => b) (fun _ => measurable_id)
    exact (iIndepFun_iff_iIndep _ _ _).1 h1
  let T (W : Set U) (η : Ordinal.{0}) : Set (ℕ → Bool) :=
    {g : ℕ → Bool | η ≤ typeLT {u : U | u ∈ W ∧ g (f u) = true}}
  have hT_meas : ∀ (N : ℕ) (η : Ordinal.{0}), η < ω₁ →
      ∀ W : Set U, (∀ u ∈ W, N ≤ f u) →
        MeasurableSet[⨆ k ≥ N, s k] (T W η) := by
    intro N η
    induction η using WellFoundedLT.induction with
    | ind η ih =>
      intro hη W hWN
      let mN : MeasurableSpace (ℕ → Bool) := ⨆ k ≥ N, s k
      rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl | ⟨η', rfl⟩ | hlim
      · have heq : T W 0 = Set.univ := by ext g; simp [T]
        rw [heq]
        exact MeasurableSet.univ
      · have heq : T W (Order.succ η') =
            ⋃ u : W, ({g : ℕ → Bool | g (f u.1) = true} ∩ T (W ∩ Set.Iio u.1) η') := by
          ext g
          simp only [T, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
          rw [le_typeLT_of_succ]
          constructor
          · rintro ⟨x, ⟨hxW, hgx⟩, hle⟩
            refine ⟨⟨x, hxW⟩, hgx, ?_⟩
            refine hle.trans (typeLT_mono_subset ?_)
            intro y ⟨⟨hyW, hgy⟩, hyx⟩
            exact ⟨⟨hyW, hyx⟩, hgy⟩
          · rintro ⟨⟨x, hxW⟩, hgx, hle⟩
            refine ⟨x, ⟨hxW, hgx⟩, ?_⟩
            refine hle.trans (typeLT_mono_subset ?_)
            intro y ⟨⟨hyW, hyx⟩, hgy⟩
            exact ⟨⟨hyW, hgy⟩, hyx⟩
        rw [heq]
        refine MeasurableSet.iUnion fun u => ?_
        refine MeasurableSet.inter ?_ ?_
        · have hle_s : s (f u.1) ≤ mN := le_iSup₂_of_le (f u.1) (hWN u.1 u.2) le_rfl
          apply hle_s
          exact ⟨{true}, MeasurableSpace.measurableSet_top, rfl⟩
        · exact ih η' (Order.lt_succ η') ((Order.lt_succ η').trans hη)
            (W ∩ Set.Iio u.1) (fun v hv => hWN v hv.1)
      · have : Countable η.ToType := countable_toType_of_lt_omega1 hη
        have heq : T W η = ⋂ a : η.ToType, T W (Ordinal.typein LT.lt a) := by
          ext g
          simp only [T, Set.mem_ofPred_eq, Set.mem_iInter]
          constructor
          · intro h a
            exact ((Ordinal.typein_lt_type LT.lt a).trans_eq (Ordinal.type_toType η)).le.trans h
          · intro hall
            by_contra hlt; push Not at hlt
            have hsucc : Order.succ (typeLT {u : U | u ∈ W ∧ g (f u) = true}) < η :=
              hlim.succ_lt hlt
            obtain ⟨a, ha⟩ := Ordinal.typein_surj LT.lt (by rwa [Ordinal.type_toType])
            have := hall a
            rw [ha] at this
            exact not_lt.2 this (Order.lt_succ _)
        rw [heq]
        refine MeasurableSet.iInter fun a => ?_
        have ha : Ordinal.typein LT.lt a < η :=
          (Ordinal.typein_lt_type LT.lt a).trans_eq (Ordinal.type_toType η)
        exact ih _ ha (ha.trans hη) W hWN
  let E : Set (ℕ → Bool) := T Set.univ (ω ^ δ)
  have hE_eq_tail : ∀ N : ℕ, E = T {u : U | N ≤ f u} (ω ^ δ) := fun N => by
    ext g
    change ω ^ δ ≤ typeLT {u : U | u ∈ Set.univ ∧ g (f u) = true} ↔
      ω ^ δ ≤ typeLT {u : U | N ≤ f u ∧ g (f u) = true}
    constructor
    · intro hle
      let A : Set U := {u : U | u ∈ Set.univ ∧ g (f u) = true}
      let B : Set U := {u : U | N ≤ f u ∧ g (f u) = true}
      let C : Set U := ⋃ c ∈ Finset.range N, f ⁻¹' {c}
      have hsub : A ⊆ B ∪ C := by
        intro u hu
        by_cases hN : N ≤ f u
        · exact Or.inl ⟨hN, hu.2⟩
        · exact Or.inr (Set.mem_biUnion (Finset.mem_range.2 (not_le.1 hN)) rfl)
      have hC_lt : typeLT C < ω ^ δ := omega0_opow_biUnion_finset_lt fun c _ => hf c
      by_contra hBlt; push Not at hBlt
      have hun_lt := omega0_opow_union_lt δ hBlt hC_lt
      exact not_lt.2 (hle.trans (typeLT_mono_subset hsub)) hun_lt
    · intro hle
      exact hle.trans (typeLT_mono_subset fun u hu => ⟨Set.mem_univ u, hu.2⟩)
  have hE_tail : MeasurableSet[Filter.limsup s atTop] E := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro N
    rw [hE_eq_tail N]
    exact hT_meas N (ω ^ δ) (omega0_opow_lt_omega1 hδc) {u : U | N ≤ f u} (fun _ hu => hu)
  have hE_meas : MeasurableSet E :=
    (limsup_le_iSup.trans (iSup_le hs_le)) E hE_tail
  have h01 : μ E = 0 ∨ μ E = 1 :=
    ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop hs_le hindep hE_tail
  let flip : (ℕ → Bool) → (ℕ → Bool) := fun g n => !(g n)
  have hflip_meas : Measurable flip :=
    measurable_pi_lambda _ fun n => (measurable_of_countable Bool.not).comp (measurable_pi_apply n)
  have hflip_pres : μ.map flip = μ := by
    have h1 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => fairCoin)
      (f := fun (_ : ℕ) => Bool.not) (fun _ => measurable_of_countable Bool.not)
    simpa only [μ, flip, fairCoin_map_not] using h1
  have hflip_E : μ (flip ⁻¹' E) = μ E := by
    rw [← Measure.map_apply hflip_meas hE_meas, hflip_pres]
  have hcover : E ∪ flip ⁻¹' E = Set.univ := by
    ext g
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    by_contra hneither
    push Not at hneither
    have h1 : typeLT {u : U | u ∈ Set.univ ∧ g (f u) = true} < ω ^ δ := not_le.1 hneither.1
    have h2 : typeLT {u : U | u ∈ Set.univ ∧ flip g (f u) = true} < ω ^ δ := not_le.1 hneither.2
    have hun : {u : U | u ∈ Set.univ ∧ g (f u) = true} ∪
        {u : U | u ∈ Set.univ ∧ flip g (f u) = true} = Set.univ := by
      ext u; cases g (f u) <;> simp [flip]
    have hlt := omega0_opow_union_lt δ h1 h2
    rw [hun, typeLT_univ, hU] at hlt
    exact lt_irrefl _ hlt
  have hE_one : μ E = 1 := by
    rcases h01 with h0 | h1
    · exfalso
      have h1 : (1 : ℝ≥0∞) = μ Set.univ := (measure_univ (μ := μ)).symm
      rw [← hcover] at h1
      have h2 := measure_union_le (μ := μ) E (flip ⁻¹' E)
      rw [hflip_E, h0, add_zero] at h2
      have h3 : (1 : ℝ≥0∞) ≤ 0 := h1.le.trans h2
      simp at h3
    · exact h1
  have hinter_ne : (E ∩ flip ⁻¹' E).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h1 : μ E + μ (flip ⁻¹' E) = μ (E ∪ flip ⁻¹' E) :=
      (measure_union (Set.disjoint_iff_inter_eq_empty.2 hempty) (hflip_meas hE_meas)).symm
    rw [hcover, measure_univ, hflip_E, hE_one] at h1
    have h2 : (2 : ℝ≥0∞) = 1 := by rw [one_add_one_eq_two] at h1; exact h1
    norm_num at h2
  obtain ⟨g, hg1, hg2⟩ := hinter_ne
  let P : Set ℕ := {c : ℕ | g c = true}
  refine ⟨P, le_antisymm ((typeLT_set_le_self _).trans_eq hU) ?_,
    le_antisymm ((typeLT_set_le_self _).trans_eq hU) ?_⟩
  · have heqP : f ⁻¹' P = {u : U | u ∈ Set.univ ∧ g (f u) = true} := by
      ext u; simp [P]
    rw [heqP]
    exact hg1
  · have heqPc : f ⁻¹' Pᶜ = {u : U | u ∈ Set.univ ∧ flip g (f u) = true} := by
      ext u; simp [P, flip]
    rw [heqPc]
    exact hg2

/-- Finite `k`-way pairwise disjoint splitting of `f : U → ℕ`. -/
lemma countable_split_fin :
    ∀ k : ℕ, ∀ {U : Type} [LinearOrder U] [WellFoundedLT U]
      {δ : Ordinal.{0}} (_ : 1 ≤ δ) (_ : δ < ω₁)
      (_ : typeLT U = ω ^ δ) (f : U → ℕ)
      (_ : ∀ c : ℕ, typeLT (f ⁻¹' {c}) < ω ^ δ),
      ∃ P : Fin k → Set ℕ,
        Pairwise (Function.onFun Disjoint P) ∧
        ∀ i : Fin k, typeLT (f ⁻¹' (P i)) = ω ^ δ := by
  intro k
  induction k with
  | zero =>
    intro U _ _ δ _ _ _ _ _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro U _ _ δ hδ1 hδc hU f hf
    obtain ⟨Q, hQ1, hQ2⟩ := countable_split_two hδ1 hδc hU f hf
    -- Apply IH on f ⁻¹' Qᶜ
    let f' : (f ⁻¹' Qᶜ : Set U) → ℕ := fun u => f u.1
    have hf' : ∀ c : ℕ, typeLT (f' ⁻¹' {c}) < ω ^ δ := fun c => by
      have hle : typeLT (f' ⁻¹' {c}) ≤ typeLT (f ⁻¹' {c}) :=
        typeLT_le_of_strictMono (f := fun u : f' ⁻¹' {c} => (⟨u.1.1, u.2⟩ : f ⁻¹' {c}))
          fun _ _ h => h
      exact hle.trans_lt (hf c)
    obtain ⟨P', hP'_disj, hP'_type⟩ := ih hδ1 hδc hQ2 f' hf'
    let P : Fin (k + 1) → Set ℕ := Fin.cases Q (fun i => Qᶜ ∩ P' i)
    refine ⟨P, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => (h rfl).elim) (fun j' _ => ?_) j
        change Disjoint Q (Qᶜ ∩ P' j')
        exact Set.disjoint_left.2 fun c hc1 hc2 => hc2.1 hc1
      · refine Fin.cases (fun _ => ?_) (fun j' h => ?_) j
        · change Disjoint (Qᶜ ∩ P' i') Q
          exact Set.disjoint_left.2 fun c hc1 hc2 => hc1.1 hc2
        · change Disjoint (Qᶜ ∩ P' i') (Qᶜ ∩ P' j')
          have hne : i' ≠ j' := fun heq => h (congrArg Fin.succ heq)
          exact (hP'_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    · intro i
      refine Fin.cases hQ1 (fun j => ?_) i
      change typeLT (f ⁻¹' (Qᶜ ∩ P' j)) = ω ^ δ
      have heq : typeLT (f ⁻¹' (Qᶜ ∩ P' j)) = typeLT (f' ⁻¹' (P' j)) := by
        refine typeLT_eq_of_orderIso
          { toFun := fun u => ⟨⟨u.1, u.2.1⟩, u.2.2⟩
            invFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
      rw [heq, hP'_type j]

/-- Countably infinite (`ω`-way) pairwise disjoint splitting of `f : U → ℕ`. -/
lemma countable_split_nat {U : Type} [LinearOrder U] [WellFoundedLT U]
    {δ : Ordinal.{0}} (hδ1 : 1 ≤ δ) (hδc : δ < ω₁)
    (hU : typeLT U = ω ^ δ) (f : U → ℕ)
    (hf : ∀ c : ℕ, typeLT (f ⁻¹' {c}) < ω ^ δ) :
    ∃ P : ℕ → Set ℕ,
      Pairwise (Function.onFun Disjoint P) ∧
      ∀ n : ℕ, typeLT (f ⁻¹' (P n)) = ω ^ δ := by
  -- Step function: given R ⊆ ℕ with typeLT (f ⁻¹' R) = ω ^ δ, split R = P ⊔ R'
  have hstep : ∀ R : Set ℕ, typeLT (f ⁻¹' R) = ω ^ δ →
      ∃ P R' : Set ℕ, P ⊆ R ∧ R' ⊆ R ∧ Disjoint P R' ∧
        typeLT (f ⁻¹' P) = ω ^ δ ∧ typeLT (f ⁻¹' R') = ω ^ δ := fun R hR => by
    let fR : (f ⁻¹' R : Set U) → ℕ := fun u => f u.1
    have hfR : ∀ c : ℕ, typeLT (fR ⁻¹' {c}) < ω ^ δ := fun c =>
      (typeLT_le_of_strictMono (f := fun u : fR ⁻¹' {c} => (⟨u.1.1, u.2⟩ : f ⁻¹' {c}))
        fun _ _ h => h).trans_lt (hf c)
    obtain ⟨Q, hQ1, hQ2⟩ := countable_split_two hδ1 hδc hR fR hfR
    refine ⟨R ∩ Q, R ∩ Qᶜ, Set.inter_subset_left, Set.inter_subset_left,
      Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2, ?_, ?_⟩
    · rw [← hQ1]
      refine typeLT_eq_of_orderIso
        { toFun := fun u => ⟨⟨u.1, u.2.1⟩, u.2.2⟩
          invFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
    · rw [← hQ2]
      refine typeLT_eq_of_orderIso
        { toFun := fun u => ⟨⟨u.1, u.2.1⟩, u.2.2⟩
          invFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
  let Rem := {R : Set ℕ // typeLT (f ⁻¹' R) = ω ^ δ}
  let initRem : Rem := ⟨Set.univ, by rw [Set.preimage_univ, typeLT_univ, hU]⟩
  let nextRem : Rem → Rem := fun prev =>
    let h := hstep prev.1 prev.2
    ⟨Classical.choose (Classical.choose_spec h),
      (Classical.choose_spec (Classical.choose_spec h)).2.2.2.2⟩
  let rem : ℕ → Rem := fun n => nextRem^[n] initRem
  have hrem_succ : ∀ n, rem (n + 1) = nextRem (rem n) := fun n =>
    Function.iterate_succ_apply' nextRem n initRem
  let P : ℕ → Set ℕ := fun n => Classical.choose (hstep (rem n).1 (rem n).2)
  have hP_sub : ∀ n, P n ⊆ (rem n).1 := fun n =>
    (Classical.choose_spec (Classical.choose_spec (hstep (rem n).1 (rem n).2))).1
  have hrem_sub : ∀ n, (rem (n + 1)).1 ⊆ (rem n).1 := fun n => by
    rw [hrem_succ]
    exact (Classical.choose_spec (Classical.choose_spec (hstep (rem n).1 (rem n).2))).2.1
  have hP_disj_next : ∀ n, Disjoint (P n) (rem (n + 1)).1 := fun n => by
    rw [hrem_succ]
    exact (Classical.choose_spec (Classical.choose_spec (hstep (rem n).1 (rem n).2))).2.2.1
  have hrem_anti : ∀ m n, m ≤ n → (rem n).1 ⊆ (rem m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.refl _
    | step _ ih => exact (hrem_sub _).trans ih
  refine ⟨P, ?_, fun n =>
    (Classical.choose_spec (Classical.choose_spec (hstep (rem n).1 (rem n).2))).2.2.2.1⟩
  intro m n hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hP_disj_next m).mono_right ((hP_sub n).trans (hrem_anti (m + 1) n hlt))
  · exact ((hP_disj_next n).mono_right ((hP_sub m).trans (hrem_anti (n + 1) m hgt))).symm

end KolmogorovSplit

/- ## Section 5: Component Peeling, Master Gluing (`H3`), and Countable Limits (`H2`) -/

section PeelingAndGluing

/-- Connected component of `u` in `G.induce U`, viewed as a subset of `V`. -/
def inducedComp {V : Type*} (G : SimpleGraph V) (U : Set V) (u : U) : Set V :=
  {v : V | ∃ hv : v ∈ U, (G.induce U).Reachable u ⟨v, hv⟩}

lemma inducedComp_sub {V : Type*} (G : SimpleGraph V) (U : Set V) (u : U) :
    inducedComp G U u ⊆ U := fun _ ⟨hv, _⟩ => hv

/-- **Component-Peeling Lemma**: If `G` has no infinite simple path and `B ⊆ V` has
additively indecomposable order type `ω ^ δ` (`1 ≤ δ`), then there is a finite cut `F` and a
component-union `U ⊆ V \ F` with `typeLT (U ∩ B) = ω ^ δ` whose every connected component
intersects `B` in order type `< ω ^ δ`. -/
lemma exists_finite_cut_small_components {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V)
    (hno : ¬ ∃ p : ℕ → V, Function.Injective p ∧ ∀ n, G.Adj (p n) (p (n + 1)))
    (B : Set V) {δ : Ordinal.{0}} (hδ : 1 ≤ δ) (hB : typeLT B = ω ^ δ) :
    ∃ (F : Finset V) (U : Set V),
      Disjoint (F : Set V) U ∧
      (∀ u ∈ U, ∀ v : V, v ∉ F → G.Adj u v → v ∈ U) ∧
      typeLT (U ∩ B : Set V) = ω ^ δ ∧
      ∀ u : U, typeLT (inducedComp G U u ∩ B : Set V) < ω ^ δ := by
  classical
  by_contra hnone
  push Not at hnone
  have hex_adj : ∀ (C : Set V) (v : V) (hv : v ∈ C)
      (_hconn : ∀ a b : C, (G.induce C).Reachable a b)
      (C' : Set V) (u0 : (C \ {v} : Set V)),
      C' = inducedComp G (C \ {v}) u0 →
      ∃ w ∈ C', G.Adj v w := by
    intro C v hv hconn C' u0 hC'
    have hreach := hconn ⟨v, hv⟩ ⟨u0.1, u0.2.1⟩
    obtain ⟨W⟩ := hreach
    suffices ∀ n : ℕ, ∀ (a b : C) (p : (G.induce C).Walk a b),
        p.length = n → a.1 = v → b.1 ∈ C' → ∃ w ∈ C', G.Adj v w by
      exact this W.length ⟨v, hv⟩ ⟨u0.1, u0.2.1⟩ W rfl rfl
        (hC' ▸ ⟨u0.2, SimpleGraph.Reachable.refl u0⟩)
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b p hlen ha hb
      cases p with
      | nil =>
        rw [hC'] at hb
        exact (hb.1.2 (Set.mem_singleton_iff.2 ha)).elim
      | @cons _ c _ hadj p' =>
        by_cases hmem : (⟨v, hv⟩ : C) ∈ p'.support
        · let p'' := p'.dropUntil ⟨v, hv⟩ hmem
          have hlen_lt : p''.length < n := by
            have h1 : p''.length ≤ p'.length := SimpleGraph.Walk.length_dropUntil_le_length p' hmem
            have h2 : p'.length + 1 = n := hlen
            omega
          exact ih p''.length hlen_lt ⟨v, hv⟩ b p'' rfl rfl hb
        · have hlift : ∀ {x y : C} (q : (G.induce C).Walk x y),
              (⟨v, hv⟩ : C) ∉ q.support →
              ∀ (hx : x.1 ∈ C \ {v}) (hy : y.1 ∈ C \ {v}),
                (G.induce (C \ {v})).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
            intro x y q
            induction q with
            | nil =>
              intro _ hx hy
              exact SimpleGraph.Reachable.refl _
            | @cons x1 x2 y1 h12 q' ihq =>
              intro hnot hx1 hy1
              have hx2_ne : x2.1 ≠ v := fun heq => by
                have hxeq : x2 = ⟨v, hv⟩ := Subtype.ext heq
                exact hnot (List.mem_cons_of_mem x1 (hxeq ▸ SimpleGraph.Walk.start_mem_support q'))
              have hx2 : x2.1 ∈ C \ {v} := ⟨x2.2, hx2_ne⟩
              have hnot' : (⟨v, hv⟩ : C) ∉ q'.support := fun hm =>
                hnot (List.mem_cons_of_mem x1 hm)
              have hadj' : (G.induce (C \ {v})).Adj ⟨x1.1, hx1⟩ ⟨x2.1, hx2⟩ := h12
              exact hadj'.reachable.trans (ihq hnot' hx2 hy1)
          have hc_ne : c.1 ≠ v := fun heq => by
            have hceq : c = ⟨v, hv⟩ := Subtype.ext heq
            exact hmem (hceq ▸ SimpleGraph.Walk.start_mem_support p')
          have hc_mem : c.1 ∈ C \ {v} := ⟨c.2, hc_ne⟩
          rw [hC'] at hb
          obtain ⟨hb_mem, hb_reach⟩ := hb
          have hcb : (G.induce (C \ {v})).Reachable ⟨c.1, hc_mem⟩ ⟨b.1, hb_mem⟩ :=
            hlift p' hmem hc_mem hb_mem
          refine ⟨c.1, ?_, ha ▸ hadj⟩
          rw [hC']
          exact ⟨hc_mem, hb_reach.trans hcb.symm⟩
  let GoodState (F : Finset V) (C : Set V) (v : V) : Prop :=
    Disjoint (F : Set V) C ∧
    (∀ u ∈ C, ∀ w : V, w ∉ F → G.Adj u w → w ∈ C) ∧
    typeLT (C ∩ B : Set V) = ω ^ δ ∧
    (∀ a b : C, (G.induce C).Reachable a b) ∧
    v ∈ C
  have hinit : ∃ C : Set V, ∃ v : V, GoodState ∅ C v := by
    have h0 := hnone ∅ Set.univ (by simp) (fun _ _ _ _ _ => Set.mem_univ _)
      (by rw [Set.univ_inter]; exact hB)
    obtain ⟨u0, hu0_ge⟩ := h0
    let C0 := inducedComp G Set.univ u0
    have hC0_type : typeLT (C0 ∩ B : Set V) = ω ^ δ :=
      le_antisymm ((typeLT_mono_subset Set.inter_subset_right).trans_eq hB) hu0_ge
    refine ⟨C0, u0.1, by simp, ?_, hC0_type, ?_, ⟨Set.mem_univ _, SimpleGraph.Reachable.refl u0⟩⟩
    · intro u hu w _ hadj
      obtain ⟨_, hru⟩ := hu
      exact ⟨Set.mem_univ w, hru.trans (SimpleGraph.Adj.reachable hadj)⟩
    · intro a b
      have hlift : ∀ {x y : (Set.univ : Set V)} (q : (G.induce Set.univ).Walk x y),
          (G.induce Set.univ).Reachable u0 x →
          ∀ (hx : x.1 ∈ C0) (hy : y.1 ∈ C0),
            (G.induce C0).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
        intro x y q
        induction q with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons x1 x2 y1 h12 q' ihq =>
          intro hr1 hx1 hy1
          have hr2 : (G.induce Set.univ).Reachable u0 x2 := hr1.trans (SimpleGraph.Adj.reachable h12)
          have hx2 : x2.1 ∈ C0 := ⟨x2.2, hr2⟩
          have hadj' : (G.induce C0).Adj ⟨x1.1, hx1⟩ ⟨x2.1, hx2⟩ := h12
          exact hadj'.reachable.trans (ihq hr2 hx2 hy1)
      obtain ⟨_, hra⟩ := a.2
      obtain ⟨_, hrb⟩ := b.2
      obtain ⟨W⟩ := hra.symm.trans hrb
      exact hlift W hra a.2 b.2
  have htrans : ∀ (F : Finset V) (C : Set V) (v : V), GoodState F C v →
      ∃ C' : Set V, ∃ w : V, GoodState (insert v F) C' w ∧ G.Adj v w := by
    intro F C v ⟨hdisj, hclosed, hCB, hconn, hvC⟩
    let F' := insert v F
    let U' := C \ {v}
    have hdisj' : Disjoint (F' : Set V) U' := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_insert.1 hx1 with rfl | hxF
      · exact hx2.2 rfl
      · exact Set.disjoint_left.1 hdisj hxF hx2.1
    have hclosed' : ∀ u ∈ U', ∀ w : V, w ∉ F' → G.Adj u w → w ∈ U' := by
      intro u hu w hw hadj
      have hwF : w ∉ F := fun h => hw (Finset.mem_insert_of_mem h)
      have hwv : w ≠ v := fun h => hw (h ▸ Finset.mem_insert_self v F)
      exact ⟨hclosed u hu.1 w hwF hadj, hwv⟩
    have hU'B : typeLT (U' ∩ B : Set V) = ω ^ δ := by
      have heq : U' ∩ B = (C ∩ B) \ (({v} : Finset V) : Set V) := by
        ext x
        simp only [U', Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
          Finset.mem_coe, Finset.mem_singleton]
        tauto
      rw [heq]
      exact typeLT_sdiff_finset_omega0_opow hδ hCB {v}
    obtain ⟨u0, hu0_ge⟩ := hnone F' U' hdisj' hclosed' hU'B
    let C' := inducedComp G U' u0
    have hC'_sub : C' ⊆ U' := inducedComp_sub G U' u0
    have hC'_type : typeLT (C' ∩ B : Set V) = ω ^ δ :=
      le_antisymm ((typeLT_mono_subset (Set.inter_subset_inter_left B (hC'_sub.trans Set.sdiff_subset))).trans_eq hCB) hu0_ge
    obtain ⟨w, hwC', hadj⟩ := hex_adj C v hvC hconn C' u0 rfl
    refine ⟨C', w, ⟨hdisj'.mono_right hC'_sub, ?_, hC'_type, ?_, hwC'⟩, hadj⟩
    · intro u hu x hx hadj_ux
      obtain ⟨huU', hru⟩ := hu
      have hxU' : x ∈ U' := hclosed' u huU' x hx hadj_ux
      have hadj' : (G.induce U').Adj ⟨u, huU'⟩ ⟨x, hxU'⟩ := hadj_ux
      exact ⟨hxU', hru.trans hadj'.reachable⟩
    · intro a b
      have hlift : ∀ {x y : U'} (q : (G.induce U').Walk x y),
          (G.induce U').Reachable u0 x →
          ∀ (hx : x.1 ∈ C') (hy : y.1 ∈ C'),
            (G.induce C').Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
        intro x y q
        induction q with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons x1 x2 y1 h12 q' ihq =>
          intro hr1 hx1 hy1
          have hr2 : (G.induce U').Reachable u0 x2 := hr1.trans (SimpleGraph.Adj.reachable h12)
          have hx2 : x2.1 ∈ C' := ⟨x2.2, hr2⟩
          have hadj' : (G.induce C').Adj ⟨x1.1, hx1⟩ ⟨x2.1, hx2⟩ := h12
          exact hadj'.reachable.trans (ihq hr2 hx2 hy1)
      obtain ⟨haU', hra⟩ := a.2
      obtain ⟨hbU', hrb⟩ := b.2
      obtain ⟨W⟩ := hra.symm.trans hrb
      exact hlift W hra a.2 b.2
  let St := {t : Finset V × Set V × V // GoodState t.1 t.2.1 t.2.2}
  let initSt : St :=
    ⟨(∅, Classical.choose hinit, Classical.choose (Classical.choose_spec hinit)),
      Classical.choose_spec (Classical.choose_spec hinit)⟩
  let nextSt : St → St := fun prev =>
    let h := htrans prev.1.1 prev.1.2.1 prev.1.2.2 prev.2
    ⟨(insert prev.1.2.2 prev.1.1,
      Classical.choose h,
      Classical.choose (Classical.choose_spec h)),
      (Classical.choose_spec (Classical.choose_spec h)).1⟩
  let run : ℕ → St := fun n => nextSt^[n] initSt
  have hrun_succ : ∀ n, run (n + 1) = nextSt (run n) := fun n =>
    Function.iterate_succ_apply' nextSt n initSt
  have hF_sub : ∀ m n, m ≤ n → (run m).1.1 ⊆ (run n).1.1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.refl _
    | step _ ih =>
      rw [hrun_succ]
      exact ih.trans (Finset.subset_insert _ _)
  have hv_in_nextF : ∀ n, (run n).1.2.2 ∈ (run (n + 1)).1.1 := fun n => by
    rw [hrun_succ]
    exact Finset.mem_insert_self _ _
  have hv_not_in_F : ∀ n, (run n).1.2.2 ∉ (run n).1.1 := fun n hv =>
    Set.disjoint_left.1 (run n).2.1 hv (run n).2.2.2.2.2
  have hadj_seq : ∀ n, G.Adj (run n).1.2.2 (run (n + 1)).1.2.2 := fun n => by
    rw [hrun_succ]
    exact (Classical.choose_spec (Classical.choose_spec
      (htrans (run n).1.1 (run n).1.2.1 (run n).1.2.2 (run n).2))).2
  have hinj : Function.Injective (fun n => (run n).1.2.2) := by
    intro m n hmn
    dsimp only at hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (run m).1.2.2 ∈ (run n).1.1 := hF_sub (m + 1) n hlt (hv_in_nextF m)
      exact hv_not_in_F n (hmn ▸ h1)
    · have h1 : (run n).1.2.2 ∈ (run m).1.1 := hF_sub (n + 1) m hgt (hv_in_nextF n)
      exact hv_not_in_F m (hmn.symm ▸ h1)
  exact hno ⟨fun n => (run n).1.2.2, hinj, hadj_seq⟩

/-- **Master Gluing Lemma (`attach_indecomposable`)**:
For ANY limit ordinal `α` and ANY countable `1 ≤ δ < ω₁`:
`HasPathOrIndepSetOfType α → HasPathOrIndepSetOfType (ω ^ δ) → HasPathOrIndepSetOfType (α + ω ^ δ)`. -/
lemma attach_indecomposable {α δ : Ordinal.{0}}
    (hα : Order.IsSuccLimit α) (hδ1 : 1 ≤ δ) (hδc : δ < ω₁)
    (IHα : HasPathOrIndepSetOfType α)
    (IHδ : HasPathOrIndepSetOfType (ω ^ δ)) :
    HasPathOrIndepSetOfType (α + ω ^ δ) := by
  classical
  let V := α.ToType ⊕ₗ (ω ^ δ).ToType
  have hV : typeLT V = α + ω ^ δ := by
    rw [typeLT_sumLex, Ordinal.type_toType, Ordinal.type_toType]
  rw [hasPathOrIndep_iff_of_orderIso hV]
  intro G
  by_cases hpath : ∃ p : ℕ → V, Function.Injective p ∧ ∀ n, G.Adj (p n) (p (n + 1))
  · exact Or.inl hpath
  · right
    let Aset : Set V := Set.range (fun a : α.ToType => toLex (Sum.inl a))
    let Bset : Set V := Set.range (fun b : (ω ^ δ).ToType => toLex (Sum.inr b))
    have hA_type : typeLT Aset = α := by
      have hsm : StrictMono (fun a : α.ToType => (toLex (Sum.inl a) : V)) := fun _ _ h => Sum.Lex.inl h
      have h1 := typeLT_image_strictMono hsm Set.univ
      rw [Set.image_univ, typeLT_univ, Ordinal.type_toType] at h1
      exact h1
    have hB_type : typeLT Bset = ω ^ δ := by
      have hsm : StrictMono (fun b : (ω ^ δ).ToType => (toLex (Sum.inr b) : V)) := fun _ _ h => Sum.Lex.inr h
      have h1 := typeLT_image_strictMono hsm Set.univ
      rw [Set.image_univ, typeLT_univ, Ordinal.type_toType] at h1
      exact h1
    -- CNF decomposition of α = ω ^ η_0 + ... + ω ^ η_{m-1}
    obtain ⟨L, hL1, hLsum⟩ := cnf_limit α hα
    let m := L.length
    have hA_L : typeLT Aset = (L.map (fun η => ω ^ η)).sum := hA_type.trans hLsum
    obtain ⟨Bblk, hBblk_type, hBblk_ord⟩ := partition_of_list_sum (L.map (fun η => ω ^ η)) hA_L
    -- Peel components of Bset
    obtain ⟨F, U, hFU_disj, hU_closed, hUB_type, hU_small⟩ :=
      exists_finite_cut_small_components G hpath Bset hδ1 hB_type
    -- Countably many components of G.induce U meet Bset; label U ∩ Bset by component index in ℕ
    have hUB_cnt : Countable (U ∩ Bset : Set V) :=
      countable_of_typeLT_lt_omega1 (by rw [hUB_type]; exact omega0_opow_lt_omega1 hδc)
    let rel : (U ∩ Bset : Set V) → (U ∩ Bset : Set V) → Prop :=
      fun x y => (G.induce U).Reachable ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
    let setoid : Setoid (U ∩ Bset : Set V) :=
      ⟨rel, ⟨fun _ => SimpleGraph.Reachable.refl _,
             fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩
    have : Countable (Quotient setoid) := Quotient.countable
    obtain ⟨code, hcode_inj⟩ := Countable.exists_injective_nat (Quotient setoid)
    let f : (U ∩ Bset : Set V) → ℕ := fun x => code (Quotient.mk setoid x)
    have hf_small : ∀ c : ℕ, typeLT (f ⁻¹' {c}) < ω ^ δ := fun c => by
      by_cases hne : (f ⁻¹' {c}).Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hsub : Subtype.val '' (f ⁻¹' {c}) ⊆ inducedComp G U ⟨x0.1, x0.2.1⟩ ∩ Bset := by
          rintro v ⟨y, hy, rfl⟩
          have hq : Quotient.mk setoid y = Quotient.mk setoid x0 :=
            hcode_inj ((hy : f y = c).trans hx0.symm)
          have hr : (G.induce U).Reachable ⟨y.1, y.2.1⟩ ⟨x0.1, x0.2.1⟩ := Quotient.exact hq
          exact ⟨⟨y.2.1, hr.symm⟩, y.2.2⟩
        have h1 := typeLT_mono_subset hsub
        rw [typeLT_image_val] at h1
        exact h1.trans_lt (hU_small ⟨x0.1, x0.2.1⟩)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne]
        have h0 : typeLT (∅ : Set (U ∩ Bset : Set V)) = 0 :=
          Ordinal.type_eq_zero_iff_isEmpty.2 inferInstance
        rw [h0]
        exact Ordinal.opow_pos δ Ordinal.omega0_pos
    obtain ⟨P, hP_disj, hP_type⟩ := countable_split_fin (m + 1) hδ1 hδc hUB_type f hf_small
    let Uj : Fin (m + 1) → Set V := fun j =>
      {v : V | ∃ hv : v ∈ U, ∃ b : (U ∩ Bset : Set V),
        (G.induce U).Reachable ⟨v, hv⟩ ⟨b.1, b.2.1⟩ ∧ f b ∈ P j}
    have hUj_disj : Pairwise (Function.onFun Disjoint Uj) := fun j₁ j₂ hne => by
      change Disjoint (Uj j₁) (Uj j₂)
      rw [Set.disjoint_left]
      rintro v ⟨hv, b₁, hr₁, hp₁⟩ ⟨_, b₂, hr₂, hp₂⟩
      have hreach : (G.induce U).Reachable ⟨b₁.1, b₁.2.1⟩ ⟨b₂.1, b₂.2.1⟩ := hr₁.symm.trans hr₂
      have hf_eq : f b₁ = f b₂ := congrArg code (Quotient.sound hreach)
      exact Set.disjoint_left.1 (hP_disj hne) hp₁ (hf_eq ▸ hp₂)
    have hUj_closed : ∀ j, ∀ u ∈ Uj j, ∀ v : V, v ∉ F → G.Adj u v → v ∈ Uj j := by
      rintro j u ⟨huU, b, hr, hpb⟩ v hvF hadj
      have hvU : v ∈ U := hU_closed u huU v hvF hadj
      have hadj' : (G.induce U).Adj ⟨v, hvU⟩ ⟨u, huU⟩ := hadj.symm
      exact ⟨hvU, b, hadj'.reachable.trans hr, hpb⟩
    have hUj_Btype : ∀ j, typeLT (Uj j ∩ Bset : Set V) = ω ^ δ := fun j => by
      refine le_antisymm ((typeLT_mono_subset Set.inter_subset_right).trans_eq hB_type) ?_
      have hsub : Subtype.val '' (f ⁻¹' (P j)) ⊆ Uj j ∩ Bset := by
        rintro v ⟨b, hb, rfl⟩
        exact ⟨⟨b.2.1, b, SimpleGraph.Reachable.refl _, hb⟩, b.2.2⟩
      have h1 := typeLT_mono_subset hsub
      rw [typeLT_image_val, hP_type j] at h1
      exact h1
    let Asub (i : Fin (L.map (fun η => ω ^ η)).length) : Set V := Subtype.val '' Bblk i
    have hAsub_type : ∀ i, typeLT (Asub i) = ω ^ (L.get (i.cast (by simp))) := fun i => by
      rw [typeLT_image_val, hBblk_type i]
      simp
    let Fsub (i : Fin (L.map (fun η => ω ^ η)).length) : Set V := Asub i \ (F : Set V)
    have hFsub_type : ∀ i, typeLT (Fsub i) = ω ^ (L.get (i.cast (by simp))) := fun i =>
      typeLT_sdiff_finset_omega0_opow (hL1 _ (List.get_mem L _)) (hAsub_type i) F
    have hat_most_one : ∀ i, ∀ j₁ j₂ : Fin (m + 1),
        typeLT (Fsub i \ Uj j₁ : Set V) < ω ^ (L.get (i.cast (by simp))) →
        typeLT (Fsub i \ Uj j₂ : Set V) < ω ^ (L.get (i.cast (by simp))) →
        j₁ = j₂ := fun i j₁ j₂ h1 h2 => by
      by_contra hne
      have hun : (Fsub i \ Uj j₁) ∪ (Fsub i \ Uj j₂) = Fsub i := by
        ext v; simp only [Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
        · intro hv
          by_cases h : v ∈ Uj j₁
          · exact Or.inr ⟨hv, fun h' => Set.disjoint_left.1 (hUj_disj hne) h h'⟩
          · exact Or.inl ⟨hv, h⟩
      have hlt := omega0_opow_union_lt (L.get (i.cast (by simp))) h1 h2
      rw [hun, hFsub_type i] at hlt
      exact lt_irrefl _ hlt
    have hex_j : ∃ j : Fin (m + 1), ∀ i : Fin (L.map (fun η => ω ^ η)).length,
        typeLT (Fsub i \ Uj j : Set V) = ω ^ (L.get (i.cast (by simp))) := by
      let badJ : Fin (L.map (fun η => ω ^ η)).length → Fin (m + 1) := fun i =>
        if h : ∃ j, typeLT (Fsub i \ Uj j : Set V) < ω ^ (L.get (i.cast (by simp))) then
          Classical.choose h
        else 0
      have hcard_img : (Finset.univ.image badJ).card < (Finset.univ : Finset (Fin (m + 1))).card := by
        calc (Finset.univ.image badJ).card
            ≤ (Finset.univ : Finset (Fin (L.map (fun η => ω ^ η)).length)).card := Finset.card_image_le
          _ = m := by simp [m]
          _ < m + 1 := Nat.lt_succ_self m
          _ = (Finset.univ : Finset (Fin (m + 1))).card := by simp
      have hne_sub : ((Finset.univ : Finset (Fin (m + 1))) \ Finset.univ.image badJ).Nonempty :=
        Finset.card_pos.1 (by
          rw [Finset.card_sdiff, Finset.inter_univ]
          omega)
      obtain ⟨j0, hj0⟩ := hne_sub
      have hj0_not : j0 ∉ Finset.univ.image badJ := (Finset.mem_sdiff.1 hj0).2
      refine ⟨j0, fun i => ?_⟩
      refine le_antisymm ((typeLT_mono_subset Set.sdiff_subset).trans_eq (hFsub_type i)) ?_
      by_contra hlt; push Not at hlt
      have hex : ∃ j, typeLT (Fsub i \ Uj j : Set V) < ω ^ (L.get (i.cast (by simp))) := ⟨j0, hlt⟩
      have heq : badJ i = j0 := by
        simp only [badJ, dif_pos hex]
        exact hat_most_one i (Classical.choose hex) j0 (Classical.choose_spec hex) hlt
      exact hj0_not (Finset.mem_image.2 ⟨i, Finset.mem_univ i, heq⟩)
    obtain ⟨j0, hj0⟩ := hex_j
    -- Combine surviving pieces of A and Uj j0 ∩ Bset
    let A' : Set V := ⋃ i : Fin (L.map (fun η => ω ^ η)).length, (Fsub i \ Uj j0)
    let B' : Set V := Uj j0 ∩ Bset
    have hA'_type : typeLT A' = α := by
      have hord' : ∀ i₁ i₂ : Fin (L.map (fun η => ω ^ η)).length, i₁ < i₂ →
          ∀ x ∈ Fsub i₁ \ Uj j0, ∀ y ∈ Fsub i₂ \ Uj j0, x < y := by
        intro i₁ i₂ hlt x hx y hy
        obtain ⟨ax, hax, rfl⟩ := hx.1.1
        obtain ⟨ay, hay, rfl⟩ := hy.1.1
        exact hBblk_ord i₁ i₂ hlt ax hax ay hay
      rw [typeLT_of_ordered_blocks (L := L.map (fun η => ω ^ η)) (fun i => by simpa using hj0 i) hord',
        ← hLsum]
    have hB'_type : typeLT B' = ω ^ δ := hUj_Btype j0
    have hA'_sub_A : A' ⊆ Aset := by
      intro v hv
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
      obtain ⟨a, _, rfl⟩ := hi.1.1
      exact a.2
    have hA'_disj_F : ∀ v ∈ A', v ∉ F := fun v hv => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
      exact hi.1.2
    have hA'_disj_Uj : ∀ v ∈ A', v ∉ Uj j0 := fun v hv => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
      exact hi.2
    -- ZERO edges between A' and B'!
    have hno_cross : ∀ x ∈ A', ∀ y ∈ B', ¬ G.Adj x y := fun x hx y hy hadj =>
      hA'_disj_Uj x hx (hUj_closed j0 y hy.1 x (hA'_disj_F x hx) hadj.symm)
    -- Apply IHα to G.induce A' and IHδ to G.induce B'
    have hnoA : ¬ ∃ p : ℕ → A', Function.Injective p ∧ ∀ n, (G.induce A').Adj (p n) (p (n + 1)) := by
      rintro ⟨p, hinj, hadj⟩
      exact hpath ⟨fun n => (p n).1, Subtype.val_injective.comp hinj, hadj⟩
    have hnoB : ¬ ∃ p : ℕ → B', Function.Injective p ∧ ∀ n, (G.induce B').Adj (p n) (p (n + 1)) := by
      rintro ⟨p, hinj, hadj⟩
      exact hpath ⟨fun n => (p n).1, Subtype.val_injective.comp hinj, hadj⟩
    obtain ⟨IA, hIA_indep, hIA_type⟩ :=
      (hasPathOrIndep_of_orderIso hA'_type IHα (G.induce A')).resolve_left hnoA
    obtain ⟨IB, hIB_indep, hIB_type⟩ :=
      (hasPathOrIndep_of_orderIso hB'_type IHδ (G.induce B')).resolve_left hnoB
    let IAv : Set V := Subtype.val '' IA
    let IBv : Set V := Subtype.val '' IB
    refine ⟨IAv ∪ IBv, ?_, ?_⟩
    · intro x hx y hy hne hadj
      rcases hx with ⟨ax, hax, rfl⟩ | ⟨bx, hbx, rfl⟩ <;>
      rcases hy with ⟨ay, hay, rfl⟩ | ⟨by_, hby, rfl⟩
      · exact hIA_indep hax hay (fun h => hne (congrArg Subtype.val h)) hadj
      · exact hno_cross ax.1 ax.2 by_.1 by_.2 hadj
      · exact hno_cross ay.1 ay.2 bx.1 bx.2 hadj.symm
      · exact hIB_indep hbx hby (fun h => hne (congrArg Subtype.val h)) hadj
    · have hord_AB : ∀ x ∈ IAv, ∀ y ∈ IBv, x < y := by
        rintro x ⟨ax, _, rfl⟩ y ⟨by_, _, rfl⟩
        obtain ⟨a, ha⟩ := hA'_sub_A ax.2
        obtain ⟨b, hb⟩ := by_.2.2
        rw [← ha, ← hb]
        exact Sum.Lex.sep a b
      rw [typeLT_union_le_add hord_AB,
        typeLT_image_val,
        typeLT_image_val,
        hIA_type, hIB_type]

/-- **Attaching any countable limit tail (`H3` + CNF step for `H2`)**:
Given any limit ordinal `α`, any countable limit ordinal `β < ω₁`, if `α` and every
indecomposable `ω ^ δ ≤ β` (`1 ≤ δ < ω₁`) satisfy `HasPathOrIndepSetOfType`, then so does `α + β`. -/
lemma attach_countable_limit {α β : Ordinal.{0}}
    (hα : Order.IsSuccLimit α) (hβ : Order.IsSuccLimit β) (hβc : β < ω₁)
    (IHα : HasPathOrIndepSetOfType α)
    (IHind : ∀ δ : Ordinal.{0}, 1 ≤ δ → δ < ω₁ → ω ^ δ ≤ β → HasPathOrIndepSetOfType (ω ^ δ)) :
    HasPathOrIndepSetOfType (α + β) := by
  obtain ⟨L, hL1, hLsum⟩ := cnf_limit β hβ
  rw [hLsum] at hβc IHind ⊢
  -- Induct on L (in reverse via list append or directly with generalized α!)
  have hmain : ∀ (M : List Ordinal.{0}) (α₀ : Ordinal.{0}),
      Order.IsSuccLimit α₀ →
      HasPathOrIndepSetOfType α₀ →
      (∀ η ∈ M, 1 ≤ η) →
      (M.map (fun η => ω ^ η)).sum < ω₁ →
      (∀ δ : Ordinal.{0}, 1 ≤ δ → δ < ω₁ → ω ^ δ ≤ (M.map (fun η => ω ^ η)).sum →
        HasPathOrIndepSetOfType (ω ^ δ)) →
      HasPathOrIndepSetOfType (α₀ + (M.map (fun η => ω ^ η)).sum) := by
    intro M
    induction M with
    | nil =>
      intro α₀ _ hIH _ _ _
      simpa using hIH
    | cons η t ih =>
      intro α₀ hα₀ hIH hM1 hMc hMind
      simp only [List.map_cons, List.sum_cons] at hMc hMind ⊢
      rw [← add_assoc]
      have hη1 : 1 ≤ η := hM1 η List.mem_cons_self
      have hωη_le : ω ^ η ≤ ω ^ η + (t.map (fun x => ω ^ x)).sum := by simp
      have hωη_lt : ω ^ η < ω₁ := hωη_le.trans_lt hMc
      have hηc : η < ω₁ := (Ordinal.right_le_opow η Ordinal.one_lt_omega0).trans_lt hωη_lt
      have hIH_next : HasPathOrIndepSetOfType (α₀ + ω ^ η) :=
        attach_indecomposable hα₀ hη1 hηc hIH (hMind η hη1 hηc hωη_le)
      have hlim_next : Order.IsSuccLimit (α₀ + ω ^ η) := by
        have hlimη : Order.IsSuccLimit (ω ^ η) :=
          Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (Order.one_le_iff_ne_zero.1 hη1)
        exact Ordinal.isSuccLimit_add α₀ hlimη
      have ht_le : (t.map (fun x => ω ^ x)).sum ≤ ω ^ η + (t.map (fun x => ω ^ x)).sum := by simp
      exact ih (α₀ + ω ^ η) hlim_next hIH_next
        (fun x hx => hM1 x (List.mem_cons_of_mem η hx))
        (ht_le.trans_lt hMc)
        (fun δ hδ1 hδc hδle => hMind δ hδ1 hδc (hδle.trans ht_le))
  exact hmain L α hα IHα hL1 hβc IHind

/-- **Part B (`H2`)**: Every countable limit ordinal `α < ω₁` satisfies `HasPathOrIndepSetOfType α`. -/
lemma hasPathOrIndep_of_countable_limit :
    ∀ α : Ordinal.{0}, α < ω₁ → Order.IsSuccLimit α → HasPathOrIndepSetOfType α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hαc hαlim
    have hα0 : α ≠ 0 := hαlim.ne_bot
    have hωα : ω ≤ α := Ordinal.omega0_le_of_isSuccLimit hαlim
    let δ := Ordinal.log ω α
    have hδ1 : 1 ≤ δ := by
      have h0 : Order.succ (0 : Ordinal.{0}) ≤ δ :=
        Order.succ_le_iff.2 (Ordinal.log_pos Ordinal.one_lt_omega0 hα0 hωα)
      rwa [Order.succ_eq_add_one, zero_add] at h0
    have hωδ_le : ω ^ δ ≤ α := Ordinal.opow_log_le_self ω hα0
    have hδc : δ < ω₁ := (Ordinal.right_le_opow δ Ordinal.one_lt_omega0).trans_lt (hωδ_le.trans_lt hαc)
    by_cases heq : α = ω ^ δ
    · rw [heq] at hαc ⊢
      by_cases hδ_one : δ = 1
      · rw [hδ_one]
        simpa using Erdos601.erdos_601.variants.at_omega
      · have h1lt : 1 < δ := lt_of_le_of_ne hδ1 (Ne.symm hδ_one)
        have hseq_ex : ∃ αseq : ℕ → Ordinal.{0},
            (∀ n, Order.IsSuccLimit (αseq n) ∧ αseq n < ω ^ δ) ∧
            ω ^ δ ≤ typeLT (LexSigma ℕ (fun n => (αseq n).ToType)) := by
          rcases Ordinal.zero_or_succ_or_isSuccLimit δ with h0 | ⟨γ, hγ⟩ | hlim
          · exact (not_lt.2 zero_le (h0 ▸ h1lt)).elim
          · rw [← hγ] at h1lt ⊢
            have hγ1 : 1 ≤ γ := by
              by_contra hlt; push Not at hlt
              have hγ0 : γ = 0 := Order.lt_one_iff.1 hlt
              subst hγ0; simp at h1lt
            refine ⟨fun _ => ω ^ γ, fun _ => ⟨Ordinal.isSuccLimit_opow_left
                Ordinal.isSuccLimit_omega0 (Order.one_le_iff_ne_zero.1 hγ1),
              (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (Order.lt_succ γ)⟩, ?_⟩
            rw [Ordinal.opow_succ]
            have hprod : typeLT (ℕ ×ₗ (ω ^ γ).ToType) = ω ^ γ * ω := by
              rw [typeLT_prodLex, Ordinal.type_toType, Ordinal.type_nat_lt]
            rw [← hprod]
            refine typeLT_le_of_strictMono
              (f := fun p : ℕ ×ₗ (ω ^ γ).ToType =>
                (⟨(ofLex p).1, (ofLex p).2⟩ : LexSigma ℕ (fun _ => (ω ^ γ).ToType))) ?_
            intro a b hab
            cases a with | _ a' => cases b with | _ b' =>
            cases a' with | mk a1 a2 => cases b' with | mk b1 b2 =>
            rcases Prod.lex_iff.1 hab with h1 | ⟨h1, h2⟩
            · exact Or.inl h1
            · subst h1; exact Or.inr ⟨rfl, h2⟩
          · have : Countable δ.ToType := countable_toType_of_lt_omega1 hδc
            have : Nonempty δ.ToType := by
              have hpos : 0 < typeLT δ.ToType := by
                rw [Ordinal.type_toType]; exact (zero_lt_one (α := Ordinal.{0})).trans h1lt
              obtain ⟨x, _⟩ := Ordinal.typein_surj LT.lt hpos
              exact ⟨x⟩
            obtain ⟨e, he_surj⟩ := exists_surjective_nat δ.ToType
            let αseq : ℕ → Ordinal.{0} := fun n => ω ^ (Order.succ (Ordinal.typein LT.lt (e n)))
            refine ⟨αseq, fun n => ?_, ?_⟩
            · have hsucc_lt : Order.succ (Ordinal.typein LT.lt (e n)) < δ :=
                hlim.succ_lt ((Ordinal.typein_lt_type LT.lt (e n)).trans_eq (Ordinal.type_toType δ))
              refine ⟨Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
                (Order.succ_ne_bot _), (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hsucc_lt⟩
            · rw [Ordinal.opow_le_of_isSuccLimit Ordinal.omega0_ne_zero hlim]
              intro γ hγ
              obtain ⟨x, hx⟩ := Ordinal.typein_surj LT.lt (by rwa [Ordinal.type_toType])
              obtain ⟨n, hn⟩ := he_surj x
              have hle1 : ω ^ γ ≤ αseq n := by
                dsimp [αseq]; rw [hn, hx]
                exact Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.le_succ γ)
              refine hle1.trans ?_
              rw [← Ordinal.type_toType (αseq n)]
              exact typeLT_le_of_strictMono
                (f := fun y : (αseq n).ToType =>
                  (⟨n, y⟩ : LexSigma ℕ (fun k => (αseq k).ToType)))
                fun _ _ h => Or.inr ⟨rfl, h⟩
        obtain ⟨αseq, hαseq, hsum_ge⟩ := hseq_ex
        intro G
        by_cases hpath : ∃ p : ℕ → (ω ^ δ).ToType,
            Function.Injective p ∧ ∀ n, G.Adj (p n) (p (n + 1))
        · exact Or.inl hpath
        · right
          obtain ⟨F, U, _, hU_closed, hU_type, hU_small⟩ :=
            exists_finite_cut_small_components G hpath Set.univ hδ1
              (by rw [typeLT_univ, Ordinal.type_toType])
          rw [Set.inter_univ] at hU_type
          have : Countable U := countable_of_typeLT_lt_omega1 (by rw [hU_type]; exact hαc)
          let setoid : Setoid U :=
            ⟨fun x y => (G.induce U).Reachable x y,
             ⟨fun _ => SimpleGraph.Reachable.refl _,
              fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩
          have : Countable (Quotient setoid) := Quotient.countable
          obtain ⟨code, hcode_inj⟩ := Countable.exists_injective_nat (Quotient setoid)
          let f : U → ℕ := fun x => code (Quotient.mk setoid x)
          have hf_small : ∀ c : ℕ, typeLT (f ⁻¹' {c}) < ω ^ δ := fun c => by
            by_cases hne : (f ⁻¹' {c}).Nonempty
            · obtain ⟨x0, hx0⟩ := hne
              have hsub : Subtype.val '' (f ⁻¹' {c}) ⊆ inducedComp G U x0 ∩ Set.univ := by
                rintro v ⟨y, hy, rfl⟩
                have hq : Quotient.mk setoid y = Quotient.mk setoid x0 :=
                  hcode_inj ((hy : f y = c).trans hx0.symm)
                exact ⟨⟨y.2, (Quotient.exact hq).symm⟩, Set.mem_univ _⟩
              have h1 := typeLT_mono_subset hsub
              rw [typeLT_image_val] at h1
              exact h1.trans_lt (hU_small x0)
            · rw [Set.not_nonempty_iff_eq_empty] at hne
              rw [hne]
              have h0 : typeLT (∅ : Set U) = 0 := Ordinal.type_eq_zero_iff_isEmpty.2 inferInstance
              rw [h0]
              exact Ordinal.opow_pos δ Ordinal.omega0_pos
          obtain ⟨P, hP_disj, hP_type⟩ := countable_split_nat hδ1 hδc hU_type f hf_small
          let Un : ℕ → Set (ω ^ δ).ToType := fun n => Subtype.val '' (f ⁻¹' (P n))
          have hUn_type : ∀ n, typeLT (Un n) = ω ^ δ := fun n => by
            rw [typeLT_image_val, hP_type n]
          have hUn_no_edge : ∀ m n, m ≠ n → ∀ x ∈ Un m, ∀ y ∈ Un n, ¬ G.Adj x y := by
            rintro m n hne _ ⟨xm, hxm, rfl⟩ _ ⟨yn, hyn, rfl⟩ hadj
            have hreach : (G.induce U).Reachable xm yn := SimpleGraph.Adj.reachable hadj
            have hf_eq : f xm = f yn := congrArg code (Quotient.sound hreach)
            exact Set.disjoint_left.1 (hP_disj hne) hxm (hf_eq ▸ hyn)
          have hpick_block : ∀ (n : ℕ) (lb : Option (ω ^ δ).ToType),
              ∃ (A : Set (ω ^ δ).ToType) (b : (ω ^ δ).ToType),
                A ⊆ Un n ∧ typeLT A = αseq n ∧
                (∀ x ∈ A, x < b) ∧
                (∀ x ∈ A, ∀ l, lb = some l → l < x) := fun n lb => by
            let tail : Set (ω ^ δ).ToType :=
              match lb with
              | none => Un n
              | some l => {x ∈ Un n | l < x}
            have htail_type : typeLT tail = ω ^ δ := by
              cases lb with
              | none => exact hUn_type n
              | some l =>
                have hdiff : tail = Un n \ Set.Iic l := by
                  ext x; simp [tail, Set.mem_sdiff, not_le]
                rw [hdiff]
                refine typeLT_sdiff_of_lt_omega0_opow (hUn_type n) ?_
                have hIic : Set.Iic l = Set.Iio l ∪ {l} := by ext x; simp [le_iff_lt_or_eq]
                rw [hIic]
                have hlt1 : typeLT (Set.Iio l) < ω ^ δ := by
                  change Ordinal.type (α := Set.Iio l) (· < ·) < ω ^ δ
                  rw [Ordinal.type_Iio_lt]
                  exact (Ordinal.typein_lt_type LT.lt l).trans_eq (Ordinal.type_toType (ω ^ δ))
                have hlt2 : typeLT ({l} : Set (ω ^ δ).ToType) < ω ^ δ :=
                  (typeLT_finite_lt_omega0 (Set.finite_singleton l)).trans_le
                    (by simpa using Ordinal.opow_le_opow_right Ordinal.omega0_pos hδ1)
                exact omega0_opow_union_lt δ hlt1 hlt2
            have hlt_a : αseq n < typeLT tail := htail_type.symm ▸ (hαseq n).2
            obtain ⟨c, hc⟩ := Ordinal.typein_surj LT.lt hlt_a
            let A : Set (ω ^ δ).ToType := {x | x ∈ tail ∧ x < c.1}
            refine ⟨A, c.1, fun x hx => ?_, ?_, fun x hx => hx.2, fun x hx l hl => ?_⟩
            · cases lb with
              | none => exact hx.1
              | some _ => exact hx.1.1
            · rw [typeLT_Iio_subtype tail c, hc]
            · subst hl; exact hx.1.2
          let chooseBlk : ℕ → Set (ω ^ δ).ToType × (ω ^ δ).ToType :=
            Nat.rec
              (let h := hpick_block 0 none
               (Classical.choose h, Classical.choose (Classical.choose_spec h)))
              (fun n prev =>
                let h := hpick_block (n + 1) (some prev.2)
                (Classical.choose h, Classical.choose (Classical.choose_spec h)))
          let A : ℕ → Set (ω ^ δ).ToType := fun n => (chooseBlk n).1
          let b : ℕ → (ω ^ δ).ToType := fun n => (chooseBlk n).2
          have hA_sub : ∀ n, A n ⊆ Un n := fun n => by
            cases n with
            | zero => exact (Classical.choose_spec (Classical.choose_spec (hpick_block 0 none))).1
            | succ n => exact (Classical.choose_spec (Classical.choose_spec (hpick_block (n + 1) (some (chooseBlk n).2)))).1
          have hA_type : ∀ n, typeLT (A n) = αseq n := fun n => by
            cases n with
            | zero => exact (Classical.choose_spec (Classical.choose_spec (hpick_block 0 none))).2.1
            | succ n => exact (Classical.choose_spec (Classical.choose_spec (hpick_block (n + 1) (some (chooseBlk n).2)))).2.1
          have hA_lt_b : ∀ n, ∀ x ∈ A n, x < b n := fun n => by
            cases n with
            | zero => exact (Classical.choose_spec (Classical.choose_spec (hpick_block 0 none))).2.2.1
            | succ n => exact (Classical.choose_spec (Classical.choose_spec (hpick_block (n + 1) (some (chooseBlk n).2)))).2.2.1
          have hb_lt_A : ∀ n, ∀ x ∈ A (n + 1), b n < x := fun n x hx =>
            (Classical.choose_spec (Classical.choose_spec (hpick_block (n + 1) (some (chooseBlk n).2)))).2.2.2 x hx (b n) rfl
          have hb_mono : StrictMono b := strictMono_nat_of_lt_succ fun n => by
            have hne : (A (n + 1)).Nonempty := by
              by_contra he
              rw [Set.not_nonempty_iff_eq_empty] at he
              have h0 : typeLT (A (n + 1)) = 0 := by
                rw [he]; exact Ordinal.type_eq_zero_iff_isEmpty.2 inferInstance
              rw [hA_type (n + 1)] at h0
              exact (hαseq (n + 1)).1.ne_bot h0
            obtain ⟨x, hx⟩ := hne
            exact (hb_lt_A n x hx).trans (hA_lt_b (n + 1) x hx)
          have hA_ord : ∀ m n, m < n → ∀ x ∈ A m, ∀ y ∈ A n, x < y := by
            intro m n hmn x hx y hy
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            have hmk : m ≤ k := Nat.le_of_lt_succ hmn
            exact (hA_lt_b m x hx).trans_le (hb_mono.monotone hmk) |>.trans (hb_lt_A k y hy)
          have hI_ex : ∀ n, ∃ I : Set (ω ^ δ).ToType,
              I ⊆ A n ∧ G.IsIndepSet I ∧ typeLT I = αseq n := fun n => by
            have hIHn : HasPathOrIndepSetOfType (αseq n) :=
              ih (αseq n) (heq ▸ (hαseq n).2) ((hαseq n).2.trans hαc) (hαseq n).1
            have hno_n : ¬ ∃ p : ℕ → A n, Function.Injective p ∧
                ∀ k, (G.induce (A n)).Adj (p k) (p (k + 1)) := by
              rintro ⟨p, hinj, hadj⟩
              exact hpath ⟨fun k => (p k).1, Subtype.val_injective.comp hinj, hadj⟩
            obtain ⟨In, hIn_indep, hIn_type⟩ :=
              (hasPathOrIndep_of_orderIso (hA_type n) hIHn (G.induce (A n))).resolve_left hno_n
            refine ⟨Subtype.val '' In, fun x ⟨a, _, ha⟩ => ha ▸ a.2, ?_, ?_⟩
            · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj
              exact hIn_indep ha hb (fun h => hne (congrArg Subtype.val h)) hadj
            · rw [typeLT_image_val, hIn_type]
          choose I hI_sub hI_indep hI_type using hI_ex
          let Iall : Set (ω ^ δ).ToType := ⋃ n : ℕ, I n
          refine ⟨Iall, ?_, le_antisymm ((typeLT_set_le_self Iall).trans_eq (Ordinal.type_toType _)) ?_⟩
          · intro x hx y hy hne hadj
            obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
            obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
            by_cases hmn : m = n
            · subst hmn; exact hI_indep m hm hn hne hadj
            · exact hUn_no_edge m n hmn x (hA_sub m (hI_sub m hm)) y (hA_sub n (hI_sub n hn)) hadj
          · have hiso : ∀ n, Nonempty ((αseq n).ToType ≃o I n) := fun n => by
              obtain ⟨e⟩ := exists_orderIso_toType (hI_type n)
              exact ⟨e.symm⟩
            let ψ := fun n => Classical.choice (hiso n)
            let emb : LexSigma ℕ (fun n => (αseq n).ToType) → Iall := fun p =>
              ⟨(ψ p.fst p.snd).1, Set.mem_iUnion.2 ⟨p.fst, (ψ p.fst p.snd).2⟩⟩
            have hemb : StrictMono emb := by
              intro a b hab
              rcases hab with h1 | ⟨h1, h2⟩
              · exact hA_ord a.fst b.fst h1 _ (hI_sub a.fst (ψ a.fst a.snd).2)
                  _ (hI_sub b.fst (ψ b.fst b.snd).2)
              · cases a with | mk ia xa => cases b with | mk ib xb =>
                dsimp at h1 h2 ⊢; subst h1
                exact (ψ ia).strictMono h2
            exact hsum_ge.trans (typeLT_le_of_strictMono hemb)
    · have hωδ_lt : ω ^ δ < α := lt_of_le_of_ne hωδ_le (Ne.symm heq)
      let r := α - ω ^ δ
      have hadd : ω ^ δ + r = α := Ordinal.add_sub_cancel_of_le hωδ_le
      have hr_lt : r < α := Ordinal.sub_omega0_opow_log_lt hα0
      have hr_ne : r ≠ 0 := fun h0 => heq (by simpa [h0] using hadd.symm)
      have hr_lim : Order.IsSuccLimit r := by
        rw [← hadd] at hαlim
        exact isSuccLimit_of_add_right hαlim hr_ne
      have hωδ_lim : Order.IsSuccLimit (ω ^ δ) :=
        Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (Order.one_le_iff_ne_zero.1 hδ1)
      rw [← hadd]
      refine attach_countable_limit hωδ_lim hr_lim (hr_lt.trans hαc)
        (ih (ω ^ δ) hωδ_lt (hωδ_lt.trans hαc) hωδ_lim) ?_
      intro η hη1 hηc hηle
      exact ih (ω ^ η) (hηle.trans_lt hr_lt) ((hηle.trans_lt hr_lt).trans hαc)
        (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (Order.one_le_iff_ne_zero.1 hη1))

end PeelingAndGluing

end
end OMA.Erdos601EHM

open Cardinal Ordinal

theorem OMA.solution : OMA.R_Erdos601_erdos_601_variants_universal_R1.H2 := by
  intro a ha _ hcard
  exact OMA.Erdos601EHM.hasPathOrIndep_of_countable_limit a
    (Cardinal.lt_omega_iff_card_lt.mpr (Cardinal.lt_aleph_one_iff.mpr hcard)) ha
