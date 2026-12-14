import OMAStatements.S_mo_407089

/-! Ramsey-critical patterns and replacements joined in the distinguished colour.
Source: MathOverflow 407089. Credit: @Deldor14. -/
namespace OMA.R_mo_407089_R2
open OMA.S_mo_407089 Finset
open scoped BigOperators

private abbrev Paint (V : Type) (k : ℕ) := Sym2 V → Fin k
private def Mono {V : Type} {k : ℕ} (c : Paint V k) (i : Fin k) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = i
private def Good {V : Type} {k : ℕ} (a : Fin k → ℕ) (c : Paint V k) : Prop :=
  ∀ i S, Mono c i S → S.card < a i
private def Stable {V : Type} {k : ℕ} (c : Paint V (k+1)) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) ≠ 0

private theorem mono_sub {V : Type} {k : ℕ} {c : Paint V k} {i} {A B : Finset V}
    (h : A ⊆ B) (hB : Mono c i B) : Mono c i A :=
  fun x hx y hy => hB x (h hx) y (h hy)

private theorem good_iff {V : Type} {k : ℕ} (a : Fin k → ℕ) (c : Paint V k) :
    Good a c ↔ ∀ i S, S.card = a i → ¬ Mono c i S := by
  constructor
  · intro h i S he hm
    exact (h i S hm).ne he
  · intro h i S hm
    by_contra! hh
    obtain ⟨T,ht,sz⟩ := Finset.exists_subset_card_eq hh
    exact h i T sz (mono_sub ht hm)

private def Bound {k : ℕ} (a : Fin k → ℕ) (B : ℕ) : Prop :=
  ∀ (V : Type) (c : Paint V k) (S : Finset V), B ≤ S.card →
    ∃ i T, T ⊆ S ∧ a i ≤ T.card ∧ Mono c i T

private theorem finite_bound {k : ℕ} [NeZero k] (a : Fin k → ℕ) : ∃ B, Bound a B := by
  classical
  induction ha : ∑ i, a i using Nat.strong_induction_on generalizing a with
  | h total ih =>
    by_cases hz : ∃ i, a i = 0
    · obtain ⟨i,hi⟩ := hz
      exact ⟨0,fun _ _ _ _ => ⟨i,∅,Finset.empty_subset _,by simp [hi],by simp [Mono]⟩⟩
    let down (i : Fin k) := Function.update a i (a i - 1)
    have less (i : Fin k) : ∑ j, down i j < total := by
      rw [← ha, ← Finset.sum_erase_add _ a (Finset.mem_univ i),
        ← Finset.sum_erase_add _ (down i) (Finset.mem_univ i)]
      have eq : ∑ j ∈ univ.erase i, down i j = ∑ j ∈ univ.erase i, a j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [down, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [eq]; simp only [down, Function.update_self]
      have hp : 0 < a i := Nat.pos_of_ne_zero (fun e => hz ⟨i,e⟩)
      omega
    choose b hb using fun i => ih _ (less i) (down i) rfl
    let M := ∑ i, b i
    refine ⟨k*M+1, ?_⟩
    intro V c S hS
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hsize : (univ : Finset (Fin k)).card * M ≤ (S.erase v).card := by
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem hv]; omega
    obtain ⟨i,_,hi⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f:=fun w => c s(v,w)) (fun _ _ => mem_univ _) univ_nonempty hsize
    have bi : b i ≤ M := Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (mem_univ i)
    obtain ⟨j,T,hT,sz,hm⟩ := hb i V c _ (bi.trans hi)
    have hsub : T ⊆ S := fun x hx => (Finset.mem_erase.mp (Finset.mem_filter.mp (hT hx)).1).2
    by_cases e : j=i
    · subst j
      have nv : v ∉ T := fun hvT => (Finset.ne_of_mem_erase (Finset.mem_filter.mp (hT hvT)).1) rfl
      refine ⟨i,insert v T,Finset.insert_subset hv hsub,?_,?_⟩
      · simp only [down,Function.update_self] at sz
        rw [Finset.card_insert_of_notMem nv]; omega
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl|hxT <;> rcases mem_insert.mp hy with rfl|hyT
        · exact (hxy rfl).elim
        · exact (mem_filter.mp (hT hyT)).2
        · rw [Sym2.eq_swap]; exact (mem_filter.mp (hT hxT)).2
        · exact hm _ hxT _ hyT hxy
    · exact ⟨j,T,hsub,by simpa [down,Function.update_of_ne e] using sz,hm⟩

private def Forced {k : ℕ} (a : Fin k → ℕ) (N : ℕ) : Prop :=
  ∀ c : Paint (Fin N) k, ∃ i S, S.card = a i ∧ Mono c i S
private theorem forced_at {k : ℕ} [NeZero k] (a : Fin k → ℕ) : Forced a (ramsey a) := by
  have hn : {N | Forced a N}.Nonempty := by
    obtain ⟨B,hB⟩ := finite_bound a
    refine ⟨B,fun c => ?_⟩
    obtain ⟨i,T,_,sz,hm⟩ := hB _ c univ (by simp)
    obtain ⟨U,hu,eu⟩ := Finset.exists_subset_card_eq sz
    exact ⟨i,U,eu,mono_sub hu hm⟩
  exact Nat.sInf_mem hn

private noncomputable def cap {k : ℕ} (a : Fin k → ℕ) := ramsey a - 1
private theorem ramsey_pos {k : ℕ} [NeZero k] {a : Fin k → ℕ} (ha : ∀ i, 0<a i) :
    0 < ramsey a := by
  by_contra! hz
  have e : ramsey a = 0 := by omega
  have h := forced_at a
  rw [e] at h
  obtain ⟨i,S,sz,_⟩ := h (fun _ => 0)
  have hs : S.card ≤ 0 := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hp := ha i
  omega

private theorem at_cap {k : ℕ} [NeZero k] {a : Fin k → ℕ} (ha : ∀ i, 0<a i) :
    ∃ c : Paint (Fin (cap a)) k, Good a c := by
  classical
  by_contra! h
  have mem : Forced a (cap a) := by
    intro c
    have hc := h c
    rw [good_iff] at hc
    push Not at hc
    exact hc
  have hle : ramsey a ≤ cap a := Nat.sInf_le (s:={n | Forced a n}) mem
  have := ramsey_pos ha
  unfold cap at hle
  omega

private theorem good_bound {V : Type} [Fintype V] {k : ℕ} [NeZero k]
    {a : Fin k → ℕ} {c : Paint V k} (h : Good a c) : Fintype.card V ≤ cap a := by
  classical
  by_contra! hn
  have hle : Fintype.card (Fin (ramsey a)) ≤ Fintype.card V := by
    simp only [Fintype.card_fin]; unfold cap at hn; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  obtain ⟨i,S,sz,hm⟩ := forced_at a (c ∘ Sym2.map e)
  have H : Mono c i (S.map e) := by
    intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    exact hm _ hu _ hv (fun e' => hxy (congrArg e e'))
  have := h i _ H
  simp [sz] at this

private noncomputable def limit {k : ℕ} (b : Fin k → ℕ) (r : ℕ) := cap (Fin.cons (r+1) b)
private theorem params_pos {k : ℕ} {b : Fin k → ℕ} (hb : ∀ i, 0<b i) (r : ℕ) :
    ∀ i, 0 < (Fin.cons (r+1) b : Fin (k+1) → ℕ) i := Fin.cases (by simp) (fun i => by simpa using hb i)

private def joinPair {U V : Type} {k : ℕ} (c : Paint U (k+1)) (d : Paint V (k+1)) :
    U ⊕ V → U ⊕ V → Fin (k+1)
  | .inl x, .inl y => c s(x,y)
  | .inr x, .inr y => d s(x,y)
  | _, _ => 0
private def join {U V : Type} {k : ℕ} (c : Paint U (k+1)) (d : Paint V (k+1)) :
    Paint (U ⊕ V) (k+1) :=
  Sym2.lift ⟨joinPair c d,by
    intro x y
    cases x <;> cases y <;> simp only [joinPair] <;> first | rfl | rw [Sym2.eq_swap]⟩

private theorem join_good {U V : Type} {k r s t : ℕ} {b : Fin k → ℕ}
    {c : Paint U (k+1)} {d : Paint V (k+1)} (hc : Good (Fin.cons (r+1) b) c)
    (hd : Good (Fin.cons (s+1) b) d) (ht : r+s ≤ t) :
    Good (Fin.cons (t+1) b) (join c d) := by
  classical
  intro i S hm
  have hL : Mono c i S.toLeft := fun x hx y hy hxy =>
    hm (.inl x) (mem_toLeft.mp hx) (.inl y) (mem_toLeft.mp hy) (fun e => hxy (Sum.inl.inj e))
  have hR : Mono d i S.toRight := fun x hx y hy hxy =>
    hm (.inr x) (mem_toRight.mp hx) (.inr y) (mem_toRight.mp hy) (fun e => hxy (Sum.inr.inj e))
  have l := hc _ _ hL
  have r' := hd _ _ hR
  have sz := Finset.card_toLeft_add_card_toRight (u:=S)
  by_cases hi : i=0
  · subst i
    simp only [Fin.cons_zero] at l r' ⊢
    omega
  · obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hi
    simp only [Fin.cons_succ] at l r' ⊢
    by_cases h : S.toLeft.Nonempty
    · obtain ⟨x,hx⟩ := h
      have empty : S.toRight = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨y,hy⟩
        have bad : (0 : Fin (k+1)) = j.succ :=
          hm (.inl x) (mem_toLeft.mp hx) (.inr y) (mem_toRight.mp hy) (by simp)
        exact hi bad.symm
      simp only [empty,card_empty,add_zero] at sz
      omega
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      simp only [he,card_empty,zero_add] at sz
      omega

theorem capacity_join {k : ℕ} {b : Fin k → ℕ} (hb : ∀ i, 0 < b i)
    {r s t : ℕ} (ht : r+s ≤ t) : limit b r + limit b s ≤ limit b t := by
  obtain ⟨c,hc⟩ := at_cap (params_pos hb r)
  obtain ⟨d,hd⟩ := at_cap (params_pos hb s)
  simpa [limit] using good_bound (join_good hc hd ht)

private theorem base_capacity {k : ℕ} [NeZero k] {b : Fin k → ℕ} (hb : ∀ i, 0 < b i) :
    cap b ≤ limit b 1 := by
  classical
  obtain ⟨c,hc⟩ := at_cap hb
  let d : Paint (Fin (cap b)) (k+1) := Fin.succ ∘ c
  have hd : Good (Fin.cons (1+1) b) d := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro S hm
      simp only [Fin.cons_zero]
      by_contra! h
      obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      exact Fin.succ_ne_zero _ (hm x hx y hy ne)
    · intro S hm
      exact hc j S (fun x hx y hy ne => Fin.succ_injective _ (hm x hx y hy ne))
  simpa [limit] using good_bound hd

theorem block_capacity {k : ℕ} [NeZero k] {b : Fin k → ℕ} (hb : ∀ i, 0 < b i) (t : ℕ) :
    t * cap b ≤ limit b t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul]
    exact (Nat.add_le_add ih (base_capacity hb)).trans (capacity_join hb (le_refl (t+1)))

private def restrict {V : Type} {k : ℕ} (c : Paint V k) (S : Finset V) : Paint S k :=
  c ∘ Sym2.map Subtype.val
private theorem mono_image {V : Type} {k : ℕ} {c : Paint V k} {A : Finset V}
    {i} {T : Finset A} (h : Mono (restrict c A) i T) :
    Mono c i (T.map (Function.Embedding.subtype (· ∈ A))) := by
  intro x hx y hy ne
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
  exact h u hu v hv (fun e => ne (congrArg Subtype.val e))

private def RankLE {V : Type} {k : ℕ} (c : Paint V (k+1)) (A : Finset V) (r : ℕ) : Prop :=
  ∀ T ⊆ A, Mono c 0 T → T.card ≤ r

private theorem restrict_good {V : Type} {k r s : ℕ} {b : Fin k → ℕ} {c : Paint V (k+1)}
    (hc : Good (Fin.cons (r+1) b) c) (A : Finset V) (hs : RankLE c A s) :
    Good (Fin.cons (s+1) b) (restrict c A) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro T hm
    have H := mono_image hm
    have h := hs _ (fun x hx => by obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx; exact u.property) H
    simpa [Nat.lt_succ_iff] using h
  · intro T hm
    simpa using hc _ _ (mono_image hm)

/-- Removing a set that lowers the red clique number by at least t costs the full
Ramsey capacity at red budget t, even if the original colouring is not a join. -/
theorem deletion_bound {V : Type} [Fintype V] [DecidableEq V] {k r s t : ℕ} {b : Fin k → ℕ}
    {c : Paint V (k+1)} (hb : ∀ i, 0<b i) (hc : Good (Fin.cons (r+1) b) c)
    (hmax : Fintype.card V = limit b r) (S : Finset V)
    (hr : RankLE c Sᶜ s) (ht : s+t ≤ r) : limit b t ≤ S.card := by
  classical
  obtain ⟨d,hd⟩ := at_cap (params_pos hb t)
  have bd := good_bound (join_good (restrict_good hc Sᶜ hr) hd ht)
  simp only [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,Finset.card_compl] at bd
  change Fintype.card V - S.card + limit b t ≤ limit b r at bd
  have hS := Finset.card_le_univ S
  omega

private def HasStable {V : Type} {k : ℕ} (c : Paint V (k+1)) (l : ℕ) : Prop :=
  ∃ A : Finset V, A.card=l ∧ Stable c A
private theorem stable_of_large {V : Type} {k l : ℕ} {c : Paint V (k+1)} {S : Finset V}
    (hs : Stable c S) (hl : l ≤ S.card) : HasStable c l := by
  obtain ⟨T,ht,sz⟩ := Finset.exists_subset_card_eq hl
  exact ⟨T,sz,fun x hx y hy => hs x (ht hx) y (ht hy)⟩

/-- A checkable certificate uses a d-fold cover of a clique-transversal by
q stable sets. Repetitions give arbitrary rational weights. -/
private def CoverTest {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (b : Fin k → ℕ) (r : ℕ) (c : Paint V (k+1)) : Prop :=
  ∃ (S : Finset V) (s t d q : ℕ) (A : Fin q → Finset V),
    RankLE c Sᶜ s ∧ s+t ≤ r ∧ (∀ j, Stable c (A j)) ∧
    (∀ x ∈ S, d ≤ (Finset.univ.filter (fun j => x ∈ A j)).card) ∧
    q*(cap b-1) < limit b t*d

theorem cover_suffices {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ}
    {b : Fin k → ℕ} {c : Paint V (k+1)} (hb : ∀ i, 0<b i)
    (hc : Good (Fin.cons (r+1) b) c) (hmax : Fintype.card V = limit b r)
    (h : CoverTest b r c) : HasStable c (cap b) := by
  classical
  by_contra hn
  obtain ⟨S,s,t,d,q,A,hr,ht,ha,hcov,hnum⟩ := h
  have bd := deletion_bound hb hc hmax S hr ht
  have cnt := Finset.card_nsmul_le_card_nsmul (s:=S) (t:=(univ : Finset (Fin q)))
    (R:=ℕ) (r:=fun x j => x ∈ A j) hcov (n:=cap b-1) (by
      intro j _
      have hsmall : (A j).card < cap b := by
        by_contra! hle
        exact hn (stable_of_large (ha j) hle)
      have hsub : S.bipartiteBelow (fun x j => x ∈ A j) j ⊆ A j :=
        fun _ hh => (Finset.mem_filter.mp hh).2
      change (S.bipartiteBelow (fun x j => x ∈ A j) j).card ≤ cap b-1
      exact (Finset.card_le_card hsub).trans (by omega))
  simp only [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at cnt
  exact (not_lt_of_ge ((Nat.mul_le_mul_right d bd).trans cnt)) hnum

private def JoinPrime {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (c : Paint V (k+1)) : Prop :=
  ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty → ∃ x ∈ A, ∃ y ∈ Aᶜ, c s(x,y) ≠ 0

private theorem peak {V : Type} {k : ℕ} (c : Paint V (k+1)) (A : Finset V) :
    ∃ T ⊆ A, Mono c 0 T ∧ RankLE c A T.card := by
  classical
  let F := A.powerset.filter (Mono c 0)
  have he : ∅ ∈ F := by simp [F,Mono]
  obtain ⟨T,ht,e⟩ := Finset.exists_mem_eq_sup F ⟨∅,he⟩ Finset.card
  obtain ⟨ha,hm⟩ := mem_filter.mp ht
  refine ⟨T,mem_powerset.mp ha,hm,?_⟩
  intro U hu hU
  rw [← e]
  exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hu,hU⟩)

private theorem peak_pos {V : Type} {k : ℕ} {c : Paint V (k+1)} {A : Finset V} {s : ℕ}
    (ha : A.Nonempty) (hs : RankLE c A s) : 0<s := by
  classical
  obtain ⟨x,hx⟩ := ha
  have := hs {x} (singleton_subset_iff.mpr hx) (by simp [Mono])
  simpa [Nat.succ_le_iff] using this

private theorem red_union {V : Type} [DecidableEq V] {k : ℕ} {c : Paint V (k+1)}
    {A B : Finset V} (ha : Mono c 0 A) (hb : Mono c 0 B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, c s(x,y)=0) : Mono c 0 (A∪B) := by
  intro x hx y hy ne
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact ha _ hx _ hy ne
  · exact hAB _ hx _ hy
  · rw [Sym2.eq_swap]; exact hAB _ hy _ hx
  · exact hb _ hx _ hy ne

private theorem stable_map {V : Type} {k l : ℕ} {c : Paint V (k+1)} {A : Finset V}
    (hs : HasStable (restrict c A) l) : HasStable c l := by
  obtain ⟨S,sz,h⟩ := hs
  refine ⟨S.map (Function.Embedding.subtype (· ∈ A)),by simpa using sz,?_⟩
  intro x hx y hy ne
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
  exact h u hu v hv (fun e => ne (congrArg Subtype.val e))

private theorem cap_pos {k : ℕ} [NeZero k] {b : Fin k → ℕ} (hb : ∀ i, 2≤b i) : 0 < cap b := by
  let c : Paint (Fin 1) k := fun _ => 0
  have hc : Good b c := by
    intro i S _
    have h : S.card ≤ 1 := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    have := hb i
    omega
  have h := good_bound hc
  simpa only [Fintype.card_fin,Nat.succ_le_iff] using h

/-- Each side of a proper red join is itself a Ramsey-critical pattern for its
own red clique number and the original tuple of other colours. -/
theorem critical_join_sides {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ} [NeZero k]
    {b : Fin k → ℕ} {c : Paint V (k+1)} (hb : ∀ i, 2≤b i)
    (hc : Good (Fin.cons (r+1) b) c) (hmax : Fintype.card V = limit b r)
    (A : Finset V) (ha : A.Nonempty) (hb' : Aᶜ.Nonempty)
    (cross : ∀ x ∈ A, ∀ y ∈ Aᶜ, c s(x,y)=0) :
    ∃ s t, 0<s ∧ 0<t ∧ s+t=r ∧ RankLE c A s ∧ RankLE c Aᶜ t ∧
      A.card=limit b s ∧ Aᶜ.card=limit b t := by
  classical
  have hp : ∀ i, 0<b i := fun i => by have := hb i; omega
  obtain ⟨X,hx,mx,rx⟩ := peak c A
  obtain ⟨Y,hy,my,ry⟩ := peak c Aᶜ
  have dxy : Disjoint X Y := Finset.disjoint_left.mpr (fun z hz h'z =>
    (Finset.mem_compl.mp (hy h'z)) (hx hz))
  have big := hc 0 _ (red_union mx my (fun x ex y ey => cross x (hx ex) y (hy ey)))
  rw [Fin.cons_zero,Finset.card_union_of_disjoint dxy] at big
  have xs : A.card=limit b X.card := le_antisymm
    (by simpa [limit] using good_bound (restrict_good hc A rx))
    (deletion_bound hp hc hmax A ry (by omega))
  have ys : Aᶜ.card=limit b Y.card := le_antisymm
    (by simpa only [Fintype.card_coe,limit] using good_bound (restrict_good hc Aᶜ ry))
    (deletion_bound hp hc hmax Aᶜ (by simpa only [compl_compl] using rx) (by omega))
  refine ⟨X.card,Y.card,peak_pos ha rx,peak_pos hb' ry,?_,rx,ry,xs,ys⟩
  by_contra ne
  have hsum : X.card+Y.card+1≤r := by omega
  have add := (Nat.add_le_add_right
    (capacity_join hp (le_refl (X.card+Y.card))) (limit b 1)).trans (capacity_join hp hsum)
  have hp1 := (cap_pos hb).trans_le (base_capacity hp)
  have tot := Finset.card_add_card_compl A
  omega

/-- A q-colour, d-fold colouring of the entire red graph suffices whenever
q/d is at most the allowed red clique size. -/
theorem fractional_coloring {V : Type} [Fintype V] [DecidableEq V] {k r d q : ℕ} [NeZero k]
    {b : Fin k → ℕ} {c : Paint V (k+1)} (hb : ∀ i, 2≤b i)
    (hc : Good (Fin.cons (r+1) b) c) (hmax : Fintype.card V = limit b r)
    (A : Fin q → Finset V) (ha : ∀ j, Stable c (A j))
    (cov : ∀ x, d ≤ (univ.filter (fun j => x ∈ A j)).card) (hq : 0<q) (ratio : q≤r*d) :
    HasStable c (cap b) := by
  classical
  have hp : ∀ i, 0<b i := fun i => by have := hb i; omega
  apply cover_suffices hp hc hmax
  refine ⟨univ,0,r,d,q,A,?_,by omega,ha,fun x _ => cov x,?_⟩
  · intro T ht _
    have he : T=∅ := Finset.subset_empty.mp (by simpa using ht)
    simp [he]
  · have cp := cap_pos hb
    calc
      q*(cap b-1) < q*cap b := Nat.mul_lt_mul_of_pos_left (by omega) hq
      _ ≤ (r*d)*cap b := Nat.mul_le_mul_right _ ratio
      _ = (r*cap b)*d := by ring
      _ ≤ limit b r*d := Nat.mul_le_mul_right _ (block_capacity hp r)

/-- The nonzero-colour graph is connected in each remaining instance.
The first case asks about triangle-free red graphs, the second about larger red budgets. -/
private def Residual (r : ℕ) : Prop :=
  ∀ (k : ℕ) (b : Fin (k+1) → ℕ), (∀ i, 2≤b i) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (c : Paint V (k+2)),
      Fintype.card V = limit b r → Good (Fin.cons (r+1) b) c → JoinPrime c →
      ¬ CoverTest b r c → HasStable c (cap b)
def H1 : Prop :=
  ∀ (k : ℕ) (b : Fin (k+1) → ℕ), (∀ i, 2≤b i) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (c : Sym2 V → Fin (k+2)),
      let L := ramsey b - 1
      let C (t : ℕ) := ramsey (Fin.cons (t+1) b) - 1
      let mono (i : Fin (k+2)) (T : Finset V) := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i
      let stable (A : Finset V) := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) ≠ 0
      let rankLE (A : Finset V) (s : ℕ) := ∀ T ⊆ A, mono 0 T → T.card ≤ s
      Fintype.card V = C 2 →
      (∀ i T, mono i T → T.card < (Fin.cons (2+1) b : Fin (k+2) → ℕ) i) →
      (∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty → ∃ x ∈ A, ∃ y ∈ Aᶜ, c s(x,y) ≠ 0) →
      (¬ ∃ (S : Finset V) (s t d q : ℕ) (A : Fin q → Finset V),
        rankLE Sᶜ s ∧ s+t ≤ 2 ∧ (∀ j, stable (A j)) ∧
        (∀ x ∈ S, d ≤ (Finset.univ.filter (fun j => x ∈ A j)).card) ∧ q*(L-1) < C t*d) →
      ∃ S : Finset V, S.card=L ∧ stable S

def H2 : Prop := ∀ r : ℕ, 3≤r →
  ∀ (k : ℕ) (b : Fin (k+1) → ℕ), (∀ i, 2≤b i) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (c : Sym2 V → Fin (k+2)),
      let L := ramsey b - 1
      let C (t : ℕ) := ramsey (Fin.cons (t+1) b) - 1
      let mono (i : Fin (k+2)) (T : Finset V) := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c s(x,y) = i
      let stable (A : Finset V) := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) ≠ 0
      let rankLE (A : Finset V) (s : ℕ) := ∀ T ⊆ A, mono 0 T → T.card ≤ s
      Fintype.card V = C r →
      (∀ i T, mono i T → T.card < (Fin.cons (r+1) b : Fin (k+2) → ℕ) i) →
      (∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty → ∃ x ∈ A, ∃ y ∈ Aᶜ, c s(x,y) ≠ 0) →
      (¬ ∃ (S : Finset V) (s t d q : ℕ) (A : Fin q → Finset V),
        rankLE Sᶜ s ∧ s+t ≤ r ∧ (∀ j, stable (A j)) ∧
        (∀ x ∈ S, d ≤ (Finset.univ.filter (fun j => x ∈ A j)).card) ∧ q*(L-1) < C t*d) →
      ∃ S : Finset V, S.card=L ∧ stable S

theorem solve (h1 : H1) (h2 : H2) (r : ℕ) (k : ℕ) (b : Fin (k+1) → ℕ)
    (hb : ∀ i, 2≤b i) (V : Type) [Fintype V] [DecidableEq V] (c : Paint V (k+2))
    (hmax : Fintype.card V = limit b r) (hc : Good (Fin.cons (r+1) b) c)
    (hr : 0<r) : HasStable c (cap b) := by
  classical
  induction r using Nat.strong_induction_on generalizing V with
  | h r ih =>
    have hp : ∀ i, 0<b i := fun i => by have := hb i; omega
    by_cases small : r≤1
    · have e : r=1 := by omega
      subst r
      apply stable_of_large (S:=Finset.univ)
      · intro x _ y _ hxy red
        have pair : Mono c 0 {x,y} := by
          intro u hu v hv hne
          simp only [mem_insert,mem_singleton] at hu hv
          rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
          all_goals first | exact (hne rfl).elim | exact red | rw [Sym2.eq_swap]; exact red
        have bound := hc 0 _ pair
        simp [hxy] at bound
      · simpa [hmax] using base_capacity hp
    by_cases test : CoverTest b r c
    · exact cover_suffices hp hc hmax test
    by_cases prime : JoinPrime c
    · have res : Residual r := by
        by_cases e : r=2
        · subst r; exact h1
        · exact h2 r (by omega)
      exact res k b hb V c hmax hc prime test
    unfold JoinPrime at prime
    push Not at prime
    obtain ⟨A,ha,hb',cross⟩ := prime
    obtain ⟨s,t,hs,ht,eq,rs,_,sz,_⟩ := critical_join_sides hb hc hmax A ha hb' cross
    exact stable_map (ih s (by omega) A (restrict c A) (by simpa using sz)
      (restrict_good hc A rs) hs)

theorem main : H1 → H2 → type_of% @OMA.S_mo_407089.main := by
  intro h1 h2 m a ha c hc
  let b := fun j : Fin (m+1) => a j.succ
  let r := a 0 - 1
  have h0 := ha 0
  have params : Fin.cons (r+1) b = a := by
    funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    simp [r]; omega
  have good : Good a c := (good_iff a c).2 hc
  exact solve h1 h2 r m b (fun j => ha j.succ) _ c
    (by simp [limit,params,cap]) (by rw [params]; exact good) (by dsimp [r]; omega)

end OMA.R_mo_407089_R2
