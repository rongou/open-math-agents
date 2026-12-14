import OMAStatements.S_mo_247486
import Mathlib

-- Problem: mo-247486
-- Upstream: https://mathoverflow.net/questions/247486
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




namespace OMA.Aux_mo_247486
open OMA.S_mo_247486
open scoped Pointwise BigOperators
noncomputable section

variable {G : Type*} [Group G] (H : Subgroup G)
abbrev I := Set.Icc H (⊤ : Subgroup G)
abbrev P := BoundedCosetPoset H

def lo : P H := ⟨∅, Or.inl rfl⟩
def C (K : I H) (g : G) : P H :=
  ⟨MulOpposite.op g • (K.val : Set G), Or.inr ⟨K.val, K.property.1, g, rfl⟩⟩
def hi : P H := C H ⟨⊤, le_top, le_rfl⟩ 1

lemma mem_C (K : I H) (g x : G) : x ∈ (C H K g).val ↔ x * g⁻¹ ∈ K.val := by
  change x ∈ MulOpposite.op g • (K.val : Set G) ↔ _
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulOpposite.smul_eq_mul_unop, mul_assoc] using hy
  · intro hx
    refine ⟨x * g⁻¹, hx, ?_⟩
    simp [MulOpposite.smul_eq_mul_unop, mul_assoc]

lemma mem_self (K : I H) (g : G) : g ∈ (C H K g).val := by
  simp [mem_C]

lemma C_eq_of_mem (K : I H) (g x : G) (hx : x ∈ (C H K g).val) :
    C H K x = C H K g := by
  apply Subtype.ext
  ext y
  simp only [mem_C] at hx ⊢
  constructor
  · intro hy
    simpa [mul_assoc] using K.val.mul_mem hy hx
  · intro hy
    have hh := K.val.mul_mem hy (K.val.inv_mem hx)
    simpa [mul_assoc] using hh

lemma C_le (K L : I H) (g : G) : C H K g ≤ C H L g ↔ K ≤ L := by
  constructor
  · intro h k hk
    have hm : k * g ∈ (C H K g).val := by simpa [mem_C, mul_assoc] using hk
    have hn : k * g ∈ (C H L g).val := h hm
    simpa [mem_C, mul_assoc] using hn
  · intro h x hx
    exact (mem_C H L g x).2 (h ((mem_C H K g x).1 hx))

lemma C_inj (K L : I H) (g : G) (h : C H K g = C H L g) : K = L :=
  le_antisymm ((C_le H K L g).1 h.le) ((C_le H L K g).1 h.ge)

lemma casesP (p : P H) : p = lo H ∨ ∃ K : I H, ∃ g : G, p = C H K g := by
  rcases p.property with h | ⟨K, hK, g, h⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr ⟨⟨K, hK, le_top⟩, g, Subtype.ext h⟩

lemma lo_le (p : P H) : lo H ≤ p := Set.empty_subset _
lemma le_hi (p : P H) : p ≤ hi H := by
  intro x hx
  simp [hi, mem_C]

lemma C_ne_lo (K : I H) (g : G) : C H K g ≠ lo H := by
  intro h
  have hm := mem_self H K g
  rw [h] at hm
  exact hm

lemma rep_at (p : P H) (g : G) (hg : g ∈ p.val) : ∃ K : I H, p = C H K g := by
  rcases casesP H p with h | ⟨K, x, h⟩
  · rw [h] at hg
    exact False.elim hg
  · rw [h] at hg
    exact ⟨K, h.trans (C_eq_of_mem H K x g hg).symm⟩

lemma C_type_unique (K L : I H) (g x : G) (h : C H K g = C H L x) : K = L := by
  have hm : g ∈ (C H L x).val := h ▸ mem_self H K g
  exact C_inj H K L g (h.trans (C_eq_of_mem H L x g hm).symm)

variable (e : I H ≃o Finset (Fin 2))

def rank (p : P H) : ℕ :=
  if h : p = lo H then 0 else
  (e (Classical.choose (Or.resolve_left (casesP H p) h))).card + 1

lemma rank_lo : rank H e (lo H) = 0 := by simp [rank]
lemma rank_C (K : I H) (g : G) : rank H e (C H K g) = (e K).card + 1 := by
  rw [rank, dif_neg (C_ne_lo H K g)]
  congr 2
  obtain ⟨x, hx⟩ := Classical.choose_spec (Or.resolve_left (casesP H (C H K g)) (C_ne_lo H K g))
  exact congrArg e (C_type_unique H _ _ _ _ hx.symm)

lemma e_bot : e ⟨H, le_rfl, le_top⟩ = ∅ := by
  apply le_antisymm _ (Finset.empty_subset _)
  rw [← e.apply_symm_apply ∅, e.le_iff_le]
  exact (e.symm ∅).property.1

lemma e_top : e ⟨⊤, le_top, le_rfl⟩ = Finset.univ := by
  apply le_antisymm (Finset.subset_univ _) _
  rw [← e.apply_symm_apply Finset.univ, e.le_iff_le]
  exact (e.symm Finset.univ).property.2

lemma rank_hi : rank H e (hi H) = 3 := by
  rw [hi, rank_C, e_top, Finset.card_fin]

lemma rank_bound (p : P H) : rank H e p ≤ 3 := by
  rcases casesP H p with rfl | ⟨K,g,rfl⟩
  · simp [rank_lo]
  · rw [rank_C]
    have := Finset.card_le_univ (e K)
    simp at this
    omega

lemma rank_strict : StrictMono (rank H e) := by
  intro p q hpq
  rcases casesP H p with rfl | ⟨K,g,rfl⟩
  · rcases casesP H q with rfl | ⟨L,x,rfl⟩
    · exact False.elim (lt_irrefl _ hpq)
    · simp [rank_lo, rank_C]
  · have hm : g ∈ q.val := hpq.le (mem_self H K g)
    obtain ⟨L,rfl⟩ := rep_at H q g hm
    have hKL : K < L := by
      refine lt_of_le_of_ne ((C_le H K L g).1 hpq.le) ?_
      intro he
      exact hpq.ne (congrArg (fun T => C H T g) he)
    rw [rank_C, rank_C]
    exact Nat.add_lt_add_right (Finset.card_lt_card (e.strictMono hKL)) _

lemma rank_zero (p : P H) (h : rank H e p = 0) : p = lo H := by
  by_contra hn
  have := rank_strict H e (lt_of_le_of_ne (lo_le H p) (Ne.symm hn))
  rw [rank_lo, h] at this
  omega

lemma rank_three (p : P H) (h : rank H e p = 3) : p = hi H := by
  by_contra hn
  have := rank_strict H e (lt_of_le_of_ne (le_hi H p) hn)
  rw [rank_hi, h] at this
  omega

def botI : I H := ⟨H, le_rfl, le_top⟩
def topI : I H := ⟨⊤, le_top, le_rfl⟩

lemma interpolate (p q : P H) (hpq : p < q)
    (hgap : rank H e p + 1 < rank H e q) : ∃ r : P H, p < r ∧ r < q := by
  rcases casesP H p with rfl | ⟨K,g,rfl⟩
  · rcases casesP H q with rfl | ⟨L,g,rfl⟩
    · exact False.elim (lt_irrefl _ hpq)
    · refine ⟨C H (botI H) g, lt_of_le_of_ne (lo_le H _) (Ne.symm (C_ne_lo H _ _)), ?_⟩
      apply lt_of_le_of_ne ((C_le H _ _ _).2 L.property.1)
      intro he
      have hr := congrArg (rank H e) he
      rw [rank_C, rank_C, botI, e_bot] at hr
      rw [rank_lo, rank_C] at hgap
      simp only [Finset.card_empty, Nat.zero_add] at hr
      omega
  · obtain ⟨L,rfl⟩ := rep_at H q g (hpq.le (mem_self H K g))
    have hKL : e K ⊆ e L := e.monotone ((C_le H K L g).1 hpq.le)
    rw [rank_C, rank_C] at hgap
    classical
    obtain ⟨a, haL, haK⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (e K).card < (e L).card by omega)
    let M := insert a (e K)
    have hKM : e K ⊆ M := Finset.subset_insert _ _
    have hML : M ⊆ e L := Finset.insert_subset_iff.2 ⟨haL, hKL⟩
    have hcM : M.card = (e K).card + 1 := Finset.card_insert_of_notMem haK
    have h₁ : e K < M := lt_of_le_of_ne hKM (by intro he; rw [← he] at hcM; omega)
    have h₂ : M < e L := lt_of_le_of_ne hML (by intro he; rw [he] at hcM; omega)
    refine ⟨C H (e.symm M) g, ?_, ?_⟩
    · apply lt_of_le_of_ne ((C_le H _ _ _).2 (by simpa using e.symm.monotone h₁.le))
      intro he
      have := congrArg e (C_inj H _ _ _ he)
      simp at this
      exact h₁.ne this
    · apply lt_of_le_of_ne ((C_le H _ _ _).2 (by simpa using e.symm.monotone h₂.le))
      intro he
      have := congrArg e (C_inj H _ _ _ he)
      simp at this
      exact h₂.ne this

lemma maxChain_mem {s : Set (P H)} (hs : IsMaxChain (· ≤ ·) s)
    (p : P H) (hp : ∀ q ∈ s, p ≤ q ∨ q ≤ p) : p ∈ s := by
  have he := hs.2 (hs.1.insert (fun q hq _ => hp q hq)) (Set.subset_insert p s)
  rw [he]
  exact Set.mem_insert _ _

lemma purity (e : I H ≃o Finset (Fin 2)) [Finite G] (s : Set (P H)) (hs : IsMaxChain (· ≤ ·) s) :
    Nat.card s = 4 := by
  have hlo : lo H ∈ s := maxChain_mem H hs _ (fun q _ => Or.inl (lo_le H q))
  have hhi : hi H ∈ s := maxChain_mem H hs _ (fun q _ => Or.inr (le_hi H q))
  let f : s → Fin 4 := fun x => ⟨rank H e x.val, by have := rank_bound H e x.val; omega⟩
  have hfi : Function.Injective f := by
    intro a b hab
    have he : rank H e a.val = rank H e b.val := congrArg Fin.val hab
    apply Subtype.ext
    rcases hs.1.total a.property b.property with h | h
    · by_contra hn
      have := rank_strict H e (lt_of_le_of_ne h hn)
      omega
    · by_contra hn
      have := rank_strict H e (lt_of_le_of_ne h (Ne.symm hn))
      omega
  have hfs : Function.Surjective f := by
    intro i
    by_contra hn
    have hmissing (p : P H) (hp : p ∈ s) : rank H e p ≠ i.val := by
      intro he
      exact hn ⟨⟨p,hp⟩, Fin.ext he⟩
    have hi0 : 0 < i.val := by have := hmissing _ hlo; rw [rank_lo] at this; omega
    have hi3 : i.val < 3 := by have := hmissing _ hhi; rw [rank_hi] at this; omega
    let lower := {p ∈ s | rank H e p < i.val}
    let upper := {p ∈ s | i.val < rank H e p}
    obtain ⟨a, ha⟩ := (Set.toFinite lower).exists_maximal (show lower.Nonempty from
      ⟨lo H, hlo, by simpa [rank_lo] using hi0⟩)
    obtain ⟨b, hb⟩ := (Set.toFinite upper).exists_minimal (show upper.Nonempty from
      ⟨hi H, hhi, by simpa [rank_hi] using hi3⟩)
    have haS : a ∈ s := ha.1.1
    have hbS : b ∈ s := hb.1.1
    have haR : rank H e a < i.val := ha.1.2
    have hbR : i.val < rank H e b := hb.1.2
    have hab : a < b := by
      rcases hs.1.total haS hbS with h | h
      · exact lt_of_le_of_ne h (by intro he; rw [he] at haR; omega)
      · have := (rank_strict H e).monotone h
        omega
    obtain ⟨r, har, hrb⟩ := interpolate H e a b hab (by omega)
    have hrS : r ∈ s := maxChain_mem H hs r (by
      intro q hq
      rcases lt_or_gt_of_ne (hmissing q hq) with hqR | hqR
      · right
        apply le_trans _ har.le
        rcases hs.1.total hq haS with h | h
        · exact h
        · exact ha.2 ⟨hq,hqR⟩ h
      · left
        apply le_trans hrb.le
        rcases hs.1.total hbS hq with h | h
        · exact h
        · exact hb.2 ⟨hq,hqR⟩ h)
    rcases lt_or_gt_of_ne (hmissing r hrS) with hrR | hrR
    · exact har.not_ge (ha.2 ⟨hrS,hrR⟩ har.le)
    · exact hrb.not_ge (hb.2 ⟨hrS,hrR⟩ hrb.le)
  simpa using Nat.card_eq_of_bijective f ⟨hfi,hfs⟩

section Chains
variable {Q : Type*} [PartialOrder Q]

def emptyChain : Fin 0 ↪o Q :=
  OrderEmbedding.ofStrictMono Fin.elim0 (by intro a; exact Fin.elim0 a)

def vertex (x : Q) : Fin 1 ↪o Q :=
  OrderEmbedding.ofStrictMono (fun _ => x) (by intro a b h; exact False.elim (by omega))

def edge (x y : Q) (h : x < y) : Fin 2 ↪o Q :=
  OrderEmbedding.ofStrictMono (Fin.cases x (fun _ => y)) (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Fin.cases]
    exact h)

lemma empty_eq (c : Fin 0 ↪o Q) : c = emptyChain := by
  ext i
  exact Fin.elim0 i

lemma vertex_eq (c : Fin 1 ↪o Q) : c = vertex (c 0) := by
  ext i
  rw [Fin.eq_zero i]
  rfl

def vv (x : Q) : OrderChains Q 1 := Finsupp.single (vertex x) 1

lemma boundary_vertex (x : Q) (a : ℂ) :
    orderBoundary Q 0 (Finsupp.single (vertex x) a) = Finsupp.single emptyChain a := by
  rw [orderBoundary, Finsupp.linearCombination_single, Fin.sum_univ_one]
  rw [empty_eq ((Fin.succAboveOrderEmb (0 : Fin 1)).trans (vertex x))]
  simp

lemma boundary_edge (x y : Q) (h : x < y) :
    orderBoundary Q 1 (Finsupp.single (edge x y h) 1) = vv y - vv x := by
  rw [orderBoundary, Finsupp.linearCombination_single, Fin.sum_univ_two, one_smul]
  have h₀ : (Fin.succAboveOrderEmb (0 : Fin 2)).trans (edge x y h) = vertex y := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  have h₁ : (Fin.succAboveOrderEmb (1 : Fin 2)).trans (edge x y h) = vertex x := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  rw [h₀, h₁]
  simp [vv, sub_eq_add_neg]

lemma exact_zero (x : Q) (z : OrderChains Q 0) :
    ∃ w : OrderChains Q 1, orderBoundary Q 0 w = z := by
  refine ⟨Finsupp.single (vertex x) (z emptyChain), ?_⟩
  rw [boundary_vertex]
  ext c
  rw [empty_eq c]
  simp

lemma edge_range (x y : Q) (h : x ≤ y) :
    vv y - vv x ∈ (orderBoundary Q 1).range := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact ⟨Finsupp.single (edge x y h) 1, boundary_edge x y h⟩
  · simp

lemma diff_trans {x y z : Q}
    (h₁ : vv y - vv x ∈ (orderBoundary Q 1).range)
    (h₂ : vv z - vv y ∈ (orderBoundary Q 1).range) :
    vv z - vv x ∈ (orderBoundary Q 1).range := by
  have h := (orderBoundary Q 1).range.add_mem h₁ h₂
  convert h using 1
  abel

lemma diff_symm {x y : Q} (h : vv y - vv x ∈ (orderBoundary Q 1).range) :
    vv x - vv y ∈ (orderBoundary Q 1).range := by
  simpa [neg_sub] using (orderBoundary Q 1).range.neg_mem h

lemma exact_one (b : Q) (hb : ∀ x : Q, vv x - vv b ∈ (orderBoundary Q 1).range)
    (z : OrderChains Q 1) (hz : IsCycle 1 z) :
    ∃ w : OrderChains Q 2, orderBoundary Q 1 w = z := by
  have key : z - (orderBoundary Q 0 z) emptyChain • vv b ∈ (orderBoundary Q 1).range := by
    clear hz
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      have h := (orderBoundary Q 1).range.add_mem hf hg
      convert h using 1
      simp only [map_add, Finsupp.add_apply, add_smul]
      abel
    | single c a =>
      rw [vertex_eq c, boundary_vertex, Finsupp.single_eq_same]
      have h := (orderBoundary Q 1).range.smul_mem a (hb (c 0))
      simpa [smul_sub, vv, Finsupp.smul_single] using h
  change orderBoundary Q 0 z = 0 at hz
  rw [hz] at key
  simpa using key

end Chains

abbrev Proper := Set.Ioo (lo H) (hi H)

lemma top_coset (g : G) : C H (topI H) g = hi H := by
  apply Subtype.ext
  ext x
  simp [mem_C, hi, topI]

def properC (K : I H) (hK : K ≠ topI H) (g : G) : Proper H :=
  ⟨C H K g, lt_of_le_of_ne (lo_le H _) (Ne.symm (C_ne_lo H K g)),
    lt_of_le_of_ne (le_hi H _) (by
      intro he
      apply hK
      exact C_type_unique H K (topI H) g 1 he)⟩

lemma bot_ne_top (e : I H ≃o Finset (Fin 2)) : botI H ≠ topI H := by
  intro he
  have hh := congrArg e he
  rw [botI, topI, e_bot, e_top] at hh
  have := congrArg Finset.card hh
  simp at this

def base (e : I H ≃o Finset (Fin 2)) (g : G) : Proper H :=
  properC H (botI H) (bot_ne_top H e) g

lemma base_le (K : I H) (hK : K ≠ topI H) (g : G) :
    base H e g ≤ properC H K hK g :=
  (C_le H _ _ _).2 K.property.1

def atomI (e : I H ≃o Finset (Fin 2)) (i : Fin 2) : I H := e.symm {i}

lemma atom_ne_top (e : I H ≃o Finset (Fin 2)) (i : Fin 2) :
    atomI H e i ≠ topI H := by
  intro he
  have hh := congrArg e he
  rw [atomI, e.apply_symm_apply, topI, e_top] at hh
  have := congrArg Finset.card hh
  simp at this

lemma atom_sup (e : I H ≃o Finset (Fin 2)) :
    (atomI H e 0).val ⊔ (atomI H e 1).val = ⊤ := by
  let L : I H := ⟨(atomI H e 0).val ⊔ (atomI H e 1).val,
    le_trans (atomI H e 0).property.1 le_sup_left, le_top⟩
  have h₀ : atomI H e 0 ≤ L := le_sup_left
  have h₁ : atomI H e 1 ≤ L := le_sup_right
  have h₀' : (0 : Fin 2) ∈ e L := by
    have hh := e.monotone h₀
    rw [atomI, e.apply_symm_apply] at hh
    exact hh (Finset.mem_singleton_self _)
  have h₁' : (1 : Fin 2) ∈ e L := by
    have hh := e.monotone h₁
    rw [atomI, e.apply_symm_apply] at hh
    exact hh (Finset.mem_singleton_self _)
  have he : e L = e (topI H) := by
    rw [topI, e_top]
    ext i
    fin_cases i <;> simp_all
  exact congrArg Subtype.val (e.injective he)

lemma step_diff (e : I H ≃o Finset (Fin 2)) (i : Fin 2) (a : G)
    (ha : a ∈ (atomI H e i).val) (g : G) :
    vv (base H e (a*g)) - vv (base H e g) ∈ (orderBoundary (Proper H) 1).range := by
  let K := atomI H e i
  let hK := atom_ne_top H e i
  have he : properC H K hK (a*g) = properC H K hK g := by
    apply Subtype.ext
    exact C_eq_of_mem H K g (a*g) (by simpa [mem_C, mul_assoc] using ha)
  have h₁ := edge_range _ _ (base_le H e K hK g)
  have h₂ := edge_range _ _ (base_le H e K hK (a*g))
  rw [he] at h₂
  exact diff_trans h₁ (diff_symm h₂)

lemma all_base_diff (e : I H ≃o Finset (Fin 2)) (g : G) :
    vv (base H e g) - vv (base H e 1) ∈ (orderBoundary (Proper H) 1).range := by
  let S : Subgroup G :=
    { carrier := {a | ∀ x : G, vv (base H e (a*x)) - vv (base H e x) ∈
        (orderBoundary (Proper H) 1).range}
      one_mem' := by intro x; simp
      mul_mem' := by
        intro a b ha hb x
        simpa [mul_assoc] using diff_trans (hb x) (ha (b*x))
      inv_mem' := by
        intro a ha x
        have hh := diff_symm (ha (a⁻¹*x))
        simpa [← mul_assoc] using hh }
  have hS (i : Fin 2) : (atomI H e i).val ≤ S := by
    intro a ha x
    exact step_diff H e i a ha x
  have htop : (⊤ : Subgroup G) ≤ S := by
    rw [← atom_sup H e]
    exact sup_le (hS 0) (hS 1)
  have hg : g ∈ S := htop (Subgroup.mem_top g)
  have hh := hg 1
  simpa using hh

lemma connected (e : I H ≃o Finset (Fin 2)) (p : Proper H) :
    vv p - vv (base H e 1) ∈ (orderBoundary (Proper H) 1).range := by
  rcases casesP H p.val with he | ⟨K,g,he⟩
  · exact False.elim (p.property.1.ne he.symm)
  · have hK : K ≠ topI H := by
      intro hk
      rw [hk, top_coset] at he
      exact p.property.2.ne he
    have hp : p = properC H K hK g := Subtype.ext he
    rw [hp]
    exact diff_trans (all_base_diff H e g) (edge_range _ _ (base_le H e K hK g))

lemma interval_two (e : I H ≃o Finset (Fin 2)) (x y : P H)
    (a b : Set.Ioo x y) (hab : a < b) : x = lo H ∧ y = hi H := by
  have h₁ := rank_strict H e a.property.1
  have h₂ := rank_strict H e (show a.val < b.val from hab)
  have h₃ := rank_strict H e b.property.2
  have h₄ := rank_bound H e y
  exact ⟨rank_zero H e x (by omega), rank_three H e y (by omega)⟩

lemma interval_homology (e : I H ≃o Finset (Fin 2)) (x y : P H) (n : ℕ)
    (hn : Nonempty (Fin (n + 1) ↪o Set.Ioo x y))
    (z : OrderChains (Set.Ioo x y) n) (hz : IsCycle n z) :
    ∃ w : OrderChains (Set.Ioo x y) (n + 1), orderBoundary (Set.Ioo x y) n w = z := by
  obtain ⟨c⟩ := hn
  cases n with
  | zero => exact exact_zero (c 0) z
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨rfl, rfl⟩ := interval_two H e x y (c 0) (c 1) (c.strictMono (by decide))
      exact exact_one (base H e 1) (connected H e) z hz
    | succ n =>
      let a := c ⟨0, by omega⟩
      let b := c ⟨1, by omega⟩
      let d := c ⟨2, by omega⟩
      have hab : a < b := c.strictMono (by change (0 : ℕ) < 1; decide)
      have hbd : b < d := c.strictMono (by change (1 : ℕ) < 2; decide)
      have h₁ := rank_strict H e a.property.1
      have h₂ := rank_strict H e (show a.val < b.val from hab)
      have h₃ := rank_strict H e (show b.val < d.val from hbd)
      have h₄ := rank_strict H e d.property.2
      have h₅ := rank_bound H e y
      omega

end
end OMA.Aux_mo_247486

open OMA.S_mo_247486 OMA.Aux_mo_247486 in
theorem OMA.solution : type_of% @OMA.S_mo_247486.main := by
  intro G _ _ H he
  obtain ⟨e⟩ := he
  refine ⟨⟨lo H, hi H, fun x => ⟨lo_le H x, le_hi H x⟩⟩, ⟨4, purity H e⟩, ?_⟩
  intro x y _ n hn z hz
  exact interval_homology H e x y n hn z hz
