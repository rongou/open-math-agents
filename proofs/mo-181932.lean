import OMAStatements.S_mo_181932

-- Crux. For every n : ℕ, l : Fin (n - 1), and r : PureBraid n,
-- if r ∈ restrictedRelations n, then sigma n l.val * r.val * (sigma n l.val)⁻¹
-- belongs to (pureRestrictedKernel n).map (PureBraid n).subtype.

open OMA.S_mo_181932
open scoped commutatorElement

namespace OMA

private abbrev conj {G : Type*} [Group G] (a x : G) : G := a * x * a⁻¹

private def conjugatePure (n : ℕ) (a : Braid n) : PureBraid n →* PureBraid n :=
  ((MulAut.conj a).toMonoidHom.comp (PureBraid n).subtype).codRestrict _
    (fun x => by
      change strandPerm n (a * x.val * a⁻¹) = 1
      rw [map_mul, map_mul, map_inv, show strandPerm n x.val = 1 from x.property]
      simp)

private abbrev imageKernel (n : ℕ) : Subgroup (Braid n) :=
  (pureRestrictedKernel n).map (PureBraid n).subtype

private theorem imageKernel_mem {n : ℕ} (x : PureBraid n) :
    x.val ∈ imageKernel n ↔ x ∈ pureRestrictedKernel n := by
  constructor
  · rintro ⟨y, hy, e⟩
    rwa [show y = x from Subtype.ext e] at hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private theorem artin_of_eq (n : ℕ) (i : Fin (n - 1)) :
    (PresentedGroup.of i : Braid n) = sigma n i.val := by
  simp [sigma, i.isLt]

private theorem closure_conj_mem {G : Type*} [Group G] (S : Set G) (H : Subgroup G)
    (hS : ∀ a ∈ S, ∀ x ∈ H, conj a x ∈ H ∧ conj a⁻¹ x ∈ H)
    {a : G} (ha : a ∈ Subgroup.closure S) :
    ∀ x ∈ H, conj a x ∈ H ∧ conj a⁻¹ x ∈ H := by
  induction ha using Subgroup.closure_induction with
  | mem b hb => exact hS b hb
  | one =>
    intro x hx
    have he : conj (1 : G) x = x := by simp [conj]
    rw [inv_one, he]
    exact ⟨hx, hx⟩
  | mul b c _ _ hb hc =>
    intro x hx
    constructor
    · convert (hb _ (hc _ hx).1).1 using 1 <;> unfold conj <;> group
    · convert (hc _ (hb _ hx).2).2 using 1 <;> unfold conj <;> group
  | inv b _ hb =>
    intro x hx
    rw [inv_inv]
    exact (hb x hx).symm

private abbrev meridian {G : Type*} [Group G] (x : G) : Subgroup G :=
  Subgroup.normalClosure {x}

private theorem meridian_mem {G : Type*} [Group G] (x : G) : x ∈ meridian x :=
  Subgroup.subset_normalClosure (Set.mem_singleton x)

private theorem meridian_le_centralizer {G : Type*} [Group G] (x : G)
    (h : ∀ g : G, Commute x (conj g x)) :
    meridian x ≤ Subgroup.centralizer (meridian x : Set G) := by
  have hc : ∀ y ∈ Group.conjugatesOfSet ({x} : Set G), Commute x y := by
    intro y hy
    rcases Group.mem_conjugatesOfSet_iff.mp hy with ⟨z, hz, hz'⟩
    have hz0 : z = x := hz
    subst z
    obtain ⟨g, rfl⟩ := isConj_iff.mp hz'
    exact h g
  have hxc : ∀ y ∈ meridian x, Commute x y := by
    intro y hy
    apply ((Subgroup.closure_le (Subgroup.centralizer ({x} : Set G))).mpr
      (fun z hz => Subgroup.mem_centralizer_iff.mpr (by
        intro u hu
        obtain rfl : u = x := hu
        exact hc z hz))) at hy
    exact Subgroup.mem_centralizer_iff.mp hy x (Set.mem_singleton x)
  apply (Subgroup.closure_le _).mpr
  intro y hy
  rcases Group.mem_conjugatesOfSet_iff.mp hy with ⟨z, hz, hz'⟩
  have hz0 : z = x := hz
  subst z
  obtain ⟨g, rfl⟩ := isConj_iff.mp hz'
  apply Subgroup.mem_centralizer_iff.mpr
  intro b hb
  have h' := hxc (conj g⁻¹ b)
    ((inferInstance : (meridian x).Normal).conj_mem b hb g⁻¹)
  have e := (h'.map (MulAut.conj g).toMonoidHom).eq
  have he : (MulAut.conj g).toMonoidHom (conj g⁻¹ b) = b := by
    change g * (g⁻¹ * b * (g⁻¹)⁻¹) * g⁻¹ = b
    group
  rw [he] at e
  exact e.symm

private theorem comm_mem_normal_right {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (a : G) {b : G} (hb : b ∈ N) : ⁅a, b⁆ ∈ N := by
  exact N.mul_mem ((inferInstance : N.Normal).conj_mem b hb a) (N.inv_mem hb)

private theorem comm_mem_normal_left {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] {a : G} (ha : a ∈ N) (b : G) : ⁅a, b⁆ ∈ N := by
  rw [← commutatorElement_inv]
  exact N.inv_mem (comm_mem_normal_right N b ha)

private def letter {G : Type*} [Group G] {k : ℕ} (x : Fin k → G)
    (i : Fin k × Bool) : G := if i.2 then (x i.1)⁻¹ else x i.1

private def chain {G : Type*} [Group G] {k : ℕ} (x : Fin k → G) (a : G)
    (l : List (Fin k × Bool)) : G :=
  l.foldl (fun u i => ⁅letter x i, u⁆) a

private theorem chain_append {G : Type*} [Group G] {k : ℕ} (x : Fin k → G)
    (a : G) (l m : List (Fin k × Bool)) :
    chain x a (l ++ m) = chain x (chain x a l) m := by
  simp [chain, List.foldl_append]

private theorem chain_one {G : Type*} [Group G] {k : ℕ} (x : Fin k → G)
    (l : List (Fin k × Bool)) : chain x 1 l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa [chain, commutatorElement_def] using ih

private theorem chain_mem {G : Type*} [Group G] {k : ℕ} (x : Fin k → G)
    (N : Subgroup G) [N.Normal] {a : G} (ha : a ∈ N)
    (l : List (Fin k × Bool)) : chain x a l ∈ N := by
  induction l generalizing a with
  | nil => exact ha
  | cons i l ih => exact ih (comm_mem_normal_right N (letter x i) ha)

private theorem chain_mem_visited {G : Type*} [Group G] {k : ℕ} (x : Fin k → G)
    (a : G) (l : List (Fin k × Bool)) (i : Fin k) (hi : i ∈ l.map Prod.fst) :
    chain x a l ∈ meridian (x i) := by
  induction l generalizing a with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with h | h
    · have hj : letter x j ∈ meridian (x i) := by
        subst i
        unfold letter
        split
        · exact (meridian (x j.1)).inv_mem (meridian_mem (x j.1))
        · exact meridian_mem (x j.1)
      exact chain_mem x _ (comm_mem_normal_left _ hj a) l
    · exact ih _ h

private theorem chain_nodup_or_one {G : Type*} [Group G] {k : ℕ} (x : Fin k → G)
    (h : ∀ i, meridian (x i) ≤ Subgroup.centralizer (meridian (x i) : Set G))
    (a : Fin k) (l : List (Fin k × Bool)) :
    (a :: l.map Prod.fst).Nodup ∨ chain x (x a) l = 1 := by
  induction l using List.reverseRecOn with
  | nil => exact Or.inl (by simp)
  | append_singleton l j ih =>
    rw [chain_append]
    rcases ih with hs | hs
    · by_cases hj : j.1 ∈ a :: l.map Prod.fst
      · right
        have hu : chain x (x a) l ∈ meridian (x j.1) := by
          rcases List.mem_cons.mp hj with he | hm
          · subst a
            exact chain_mem x _ (meridian_mem _) _
          · exact chain_mem_visited x _ _ _ hm
        have hc : Commute (x j.1) (chain x (x a) l) :=
          Subgroup.mem_centralizer_iff.mp (h j.1 hu) (x j.1) (meridian_mem _)
        apply commutatorElement_eq_one_iff_commute.mpr
        unfold letter
        split
        · exact hc.inv_left
        · exact hc
      · left
        rw [List.map_append, List.map_singleton, ← List.cons_append, List.nodup_append]
        refine ⟨hs, by simp, ?_⟩
        intro b hb c hc he
        obtain rfl := List.mem_singleton.mp hc
        exact hj (he ▸ hb)
    · right
      rw [hs, chain_one]

private theorem chain_full_one {G : Type*} [Group G] {k : ℕ} (x : Fin k → G)
    (h : ∀ i, ∀ g : G, Commute (x i) (conj g (x i)))
    (a : Fin k) (l : List (Fin k × Bool)) (hl : l.length = k) :
    chain x (x a) l = 1 := by
  rcases chain_nodup_or_one x (fun i => meridian_le_centralizer _ (h i)) a l with hs | hs
  · classical
    have hc := Finset.card_le_univ (a :: l.map Prod.fst).toFinset
    rw [List.toFinset_card_of_nodup hs] at hc
    simp [hl] at hc
  · exact hs

private theorem chain_long_one {G : Type*} [Group G] {k : ℕ} (x : Fin k → G)
    (h : ∀ a : Fin k, ∀ l : List (Fin k × Bool), l.length = k → chain x (x a) l = 1)
    (a : Fin k) (l : List (Fin k × Bool)) (hl : k ≤ l.length) :
    chain x (x a) l = 1 := by
  rw [← List.take_append_drop k l, chain_append, h a _ (by simp [List.length_take, min_eq_left hl])]
  exact chain_one _ _

private theorem reduced_of_finite_chains {G : Type*} [Group G] {k : ℕ} (x : Fin k → G)
    (hfull : ∀ a : Fin k, ∀ l : List (Fin k × Bool), l.length = k → chain x (x a) l = 1)
    (hshort : ∀ a : Fin k, ∀ l : List (Fin k × Bool), l.length ≤ k →
      Commute (x a) (chain x (x a) l))
    (a : Fin k) (g : G) (hg : g ∈ Subgroup.closure (Set.range x)) :
    Commute (x a) (conj g (x a)) := by
  let H := Subgroup.closure (Set.range (chain x (x a)))
  have hc : H ≤ Subgroup.centralizer ({x a} : Set G) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨l, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro b hb
    obtain rfl : b = x a := hb
    by_cases hl : l.length ≤ k
    · exact hshort a l hl
    · simp [chain_long_one x hfull a l (by omega)]
  have hstep (i : Fin k × Bool) (u : G) (hu : u ∈ H) :
      conj (letter x i) u ∈ H := by
    have hle : H ≤ H.comap (MulAut.conj (letter x i)).toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨l, rfl⟩
      change conj (letter x i) (chain x (x a) l) ∈ H
      change MulAut.conj (letter x i) (chain x (x a) l) ∈ H
      rw [conj_eq_commutatorElement_mul]
      apply H.mul_mem _ (Subgroup.subset_closure ⟨l, rfl⟩)
      exact Subgroup.subset_closure ⟨l ++ [i], chain_append x (x a) l [i]⟩
    exact hle hu
  have hstab : ∀ b ∈ Set.range x, ∀ u ∈ H, conj b u ∈ H ∧ conj b⁻¹ u ∈ H := by
    rintro _ ⟨i, rfl⟩ u hu
    exact ⟨by simpa [letter] using hstep (i, false) u hu,
      by simpa [letter] using hstep (i, true) u hu⟩
  have hm := (closure_conj_mem _ H hstab hg (x a) (Subgroup.subset_closure ⟨[], rfl⟩)).1
  exact Subgroup.mem_centralizer_iff.mp (hc hm) (x a) (Set.mem_singleton _)

private theorem map_chain {G H : Type*} [Group G] [Group H] (f : G →* H)
    {k : ℕ} (x : Fin k → G) (a : G) (l : List (Fin k × Bool)) :
    f (chain x a l) = chain (f ∘ x) (f a) l := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    change f (chain x ⁅letter x i, a⁆ l) = chain (f ∘ x) ⁅letter (f ∘ x) i, f a⁆ l
    rw [ih, map_commutatorElement]
    have he : f (letter x i) = letter (f ∘ x) i := by
      unfold letter
      split <;> simp
    rw [he]

private abbrev pureQuotient (n : ℕ) := PureBraid n ⧸ pureRestrictedKernel n

private abbrev pureQuotientMap (n : ℕ) : PureBraid n →* pureQuotient n :=
  QuotientGroup.mk' (pureRestrictedKernel n)

private theorem pureQuotient_commute (n : ℕ) (k : Fin n) (i : Fin k.val)
    (g : column n k.val) :
    Commute (pureQuotientMap n (pureGenerator n i.val k.val))
      (conj (pureQuotientMap n g.val) (pureQuotientMap n (pureGenerator n i.val k.val))) := by
  let x := pureGenerator n i.val k.val
  have h : ⁅x, conj g.val x⁆ ∈ pureRestrictedKernel n :=
    Subgroup.subset_normalClosure ⟨k, i, g, rfl⟩
  have he := (QuotientGroup.eq_one_iff (N := pureRestrictedKernel n) _).mpr h
  change pureQuotientMap n ⁅x, conj g.val x⁆ = 1 at he
  simpa only [map_commutatorElement, conj, map_mul, map_inv,
    commutatorElement_eq_one_iff_commute] using he

private theorem pureQuotient_chains (n : ℕ) (k : Fin n) (a : Fin k.val)
    (l : List (Fin k.val × Bool)) :
    let x := fun i : Fin k.val => pureQuotientMap n (pureGenerator n i.val k.val)
    (l.length = k.val → chain x (x a) l = 1) ∧ Commute (x a) (chain x (x a) l) := by
  let f : column n k.val →* pureQuotient n :=
    (pureQuotientMap n).comp (column n k.val).subtype
  let H := f.range
  let j : column n k.val →* H := f.codRestrict H (fun y => ⟨y, rfl⟩)
  let y : Fin k.val → H := fun i => j ⟨pureGenerator n i.val k.val,
    Subgroup.subset_closure ⟨i, rfl⟩⟩
  have hy (i : Fin k.val) (g : H) : Commute (y i) (conj g (y i)) := by
    obtain ⟨c, hc⟩ := g.property
    have hg : j c = g := Subtype.ext hc
    rw [← hg]
    apply H.subtype_injective
    exact (pureQuotient_commute n k i c).eq
  have hm := meridian_le_centralizer (y a) (hy a)
    (chain_mem y _ (meridian_mem (y a)) l)
  have hcomm : Commute (y a) (chain y (y a) l) :=
    Subgroup.mem_centralizer_iff.mp hm _ (meridian_mem (y a))
  dsimp only
  constructor
  · intro hl
    have he := congrArg H.subtype (chain_full_one y hy a l hl)
    rw [map_chain, map_one] at he
    exact he
  · have he := hcomm.map H.subtype
    unfold Commute at he ⊢
    rw [map_chain] at he
    exact he

private abbrev fullCode (n : ℕ) :=
  Σ k : Fin n, Fin k.val × (Fin k.val → Fin k.val × Bool)

private abbrev shortCode (n : ℕ) :=
  Σ k : Fin n, Fin k.val × (Σ d : Fin (k.val + 1), Fin d.val → Fin k.val × Bool)

private def columnGen (n : ℕ) (k : Fin n) (i : Fin k.val) : PureBraid n :=
  pureGenerator n i.val k.val

private def fullRel (n : ℕ) (p : fullCode n) : PureBraid n :=
  chain (columnGen n p.1) (columnGen n p.1 p.2.1) (List.ofFn p.2.2)

private def shortRel (n : ℕ) (p : shortCode n) : PureBraid n :=
  ⁅columnGen n p.1 p.2.1,
    chain (columnGen n p.1) (columnGen n p.1 p.2.1) (List.ofFn p.2.2.2)⁆

private def finiteRels (n : ℕ) : Set (Braid n) :=
  Set.range ((PureBraid n).subtype ∘ fullRel n) ∪
  Set.range ((PureBraid n).subtype ∘ shortRel n)

private theorem finiteRels_eq (n : ℕ) :
    Subgroup.normalClosure (finiteRels n) = homotopyKernel n := by
  let N := Subgroup.normalClosure (finiteRels n)
  let f := (QuotientGroup.mk' N).comp (PureBraid n).subtype
  have hle : pureRestrictedKernel n ≤ (homotopyKernel n).comap (PureBraid n).subtype :=
    Subgroup.normalClosure_le_normal fun r hr =>
      Subgroup.subset_normalClosure ⟨r, hr, rfl⟩
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · apply hle
      apply (QuotientGroup.eq_one_iff _).mp
      change pureQuotientMap n (fullRel n p) = 1
      rw [fullRel, map_chain]
      exact (pureQuotient_chains n p.1 p.2.1 (List.ofFn p.2.2)).1 (by simp)
    · apply hle
      apply (QuotientGroup.eq_one_iff _).mp
      change pureQuotientMap n (shortRel n p) = 1
      rw [shortRel, map_commutatorElement, map_chain, commutatorElement_eq_one_iff_commute]
      exact (pureQuotient_chains n p.1 p.2.1 (List.ofFn p.2.2.2)).2
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨r, ⟨k, i, g, rfl⟩, rfl⟩
    change (PureBraid n).subtype _ ∈ N
    apply (QuotientGroup.eq_one_iff _).mp
    change f ⁅columnGen n k i, conj g.val (columnGen n k i)⁆ = 1
    simp only [map_commutatorElement, conj, map_mul, map_inv, commutatorElement_eq_one_iff_commute]
    let x := f ∘ columnGen n k
    have hg : f g.val ∈ Subgroup.closure (Set.range x) := by
      have h : column n k.val ≤ (Subgroup.closure (Set.range x)).comap f := by
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨a, rfl⟩
        exact Subgroup.subset_closure ⟨a, rfl⟩
      exact h g.property
    apply reduced_of_finite_chains x _ _ i _ hg
    · intro a l hl
      let u : Fin k.val → Fin k.val × Bool := fun j => l[j.val]'(by have := j.isLt; omega)
      have hu : List.ofFn u = l := by
        apply List.ext_getElem
        · simp [hl]
        · intro j hj hj'
          simp [u]
      have h := Subgroup.subset_normalClosure (s := finiteRels n)
        (show (PureBraid n).subtype (fullRel n ⟨k, a, u⟩) ∈ finiteRels n from
          Or.inl ⟨⟨k, a, u⟩, rfl⟩)
      have he : f (fullRel n ⟨k, a, u⟩) = 1 := (QuotientGroup.eq_one_iff _).mpr h
      change chain (f ∘ columnGen n k) (f (columnGen n k a)) l = 1
      simpa only [fullRel, map_chain, hu] using he
    · intro a l hl
      let d : Fin (k.val + 1) := ⟨l.length, by omega⟩
      let u : Fin d.val → Fin k.val × Bool := fun j => l[j.val]'j.isLt
      have hu : List.ofFn u = l := by
        apply List.ext_getElem
        · simp [d]
        · intro j hj hj'
          simp [u]
      have h := Subgroup.subset_normalClosure (s := finiteRels n)
        (show (PureBraid n).subtype (shortRel n ⟨k, a, d, u⟩) ∈ finiteRels n from
          Or.inr ⟨⟨k, a, d, u⟩, rfl⟩)
      have he : f (shortRel n ⟨k, a, d, u⟩) = 1 := (QuotientGroup.eq_one_iff _).mpr h
      change Commute (f (columnGen n k a)) (chain (f ∘ columnGen n k) (f (columnGen n k a)) l)
      simpa only [shortRel, map_commutatorElement, map_chain, hu,
        commutatorElement_eq_one_iff_commute] using he

private theorem artin_finite (n : ℕ) : (artinRelations n).Finite := by
  let s : Fin (n - 1) × Fin (n - 1) → FreeGroup (Fin (n - 1)) :=
    fun p => (FreeGroup.of p.1 * FreeGroup.of p.2 * FreeGroup.of p.1) *
      (FreeGroup.of p.2 * FreeGroup.of p.1 * FreeGroup.of p.2)⁻¹
  let t : Fin (n - 1) × Fin (n - 1) → FreeGroup (Fin (n - 1)) :=
    fun p => (FreeGroup.of p.1 * FreeGroup.of p.2) *
      (FreeGroup.of p.2 * FreeGroup.of p.1)⁻¹
  apply ((Set.finite_range s).union (Set.finite_range t)).subset
  rintro _ ⟨i, j, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · exact Or.inl ⟨(i, j), rfl⟩
  · exact Or.inr ⟨(i, j), rfl⟩

private theorem homotopy_fp (n : ℕ) : Group.IsFinitelyPresented (HomotopyBraid n) := by
  letI := (artin_finite n).fintype
  apply Group.IsFinitelyPresented.quotient
  exact ⟨finiteRels n, (Set.finite_range _).union (Set.finite_range _), finiteRels_eq n⟩

private theorem conj_conj {G : Type*} [Group G] (a b x : G) :
    conj a (conj b x) = conj (a * b) x := by unfold conj; group

private theorem commute_conj {G : Type*} [Group G] {a b : G} (h : Commute a b) :
    conj a b = b := by rw [conj, h.eq]; group

private theorem sigma_adj (n i : ℕ) (hi : i + 1 < n - 1) :
    sigma n i * sigma n (i + 1) * sigma n i =
      sigma n (i + 1) * sigma n i * sigma n (i + 1) := by
  let a : Fin (n - 1) := ⟨i, by omega⟩
  let b : Fin (n - 1) := ⟨i + 1, hi⟩
  have he : (FreeGroup.of a * FreeGroup.of b * FreeGroup.of a) *
      (FreeGroup.of b * FreeGroup.of a * FreeGroup.of b)⁻¹ ∈ artinRelations n :=
    ⟨a, b, Or.inl ⟨rfl, rfl⟩⟩
  have h := PresentedGroup.one_of_mem he
  change (PresentedGroup.mk (artinRelations n)) _ = 1 at h
  simp only [map_mul, map_inv, mul_inv_eq_one] at h
  change (PresentedGroup.of a : Braid n) * PresentedGroup.of b * PresentedGroup.of a =
    PresentedGroup.of b * PresentedGroup.of a * PresentedGroup.of b at h
  simpa only [artin_of_eq] using h

private theorem sigma_far (n i j : ℕ) (hij : i + 1 < j) :
    Commute (sigma n i) (sigma n j) := by
  by_cases hj : j < n - 1
  · let a : Fin (n - 1) := ⟨i, by omega⟩
    let b : Fin (n - 1) := ⟨j, hj⟩
    have he : (FreeGroup.of a * FreeGroup.of b) *
        (FreeGroup.of b * FreeGroup.of a)⁻¹ ∈ artinRelations n :=
      ⟨a, b, Or.inr ⟨hij, rfl⟩⟩
    have h := PresentedGroup.one_of_mem he
    change (PresentedGroup.mk (artinRelations n)) _ = 1 at h
    simp only [map_mul, map_inv, mul_inv_eq_one] at h
    change (PresentedGroup.of a : Braid n) * PresentedGroup.of b =
      PresentedGroup.of b * PresentedGroup.of a at h
    show sigma n i * sigma n j = sigma n j * sigma n i
    simpa only [artin_of_eq] using h
  · simp [sigma, hj]

private theorem pureWord_add (n i k : ℕ) (h : i < k) :
    pureWord n i (k + 1) = conj (sigma n k) (pureWord n i k) := by
  simp [pureWord, conj, show k ≠ i by omega]

private theorem pureWord_diag (n i : ℕ) :
    pureWord n i (i + 1) = sigma n i ^ 2 := by simp [pureWord]

private theorem sigma_far_word (n l i k : ℕ) (h : k < l) :
    Commute (sigma n l) (pureWord n i k) := by
  induction k with
  | zero => simp [pureWord]
  | succ k ih =>
    have hk : k + 1 < l := h
    have hc := (sigma_far n k l hk).symm
    by_cases he : k = i
    · subst i
      simpa only [pureWord_diag] using hc.pow_right 2
    · simp only [pureWord, if_neg he]
      exact (hc.mul_right (ih (by omega))).mul_right hc.inv_right

private theorem adjacent_conj_first {G : Type*} [Group G] {a b : G}
    (h : a * b * a = b * a * b) : conj a (conj b (a ^ 2)) = b ^ 2 := by
  calc
    _ = (a * b * a) * a * b⁻¹ * a⁻¹ := by simp only [conj, pow_two]; group
    _ = b * (a * b * a) * b⁻¹ * a⁻¹ := by nth_rw 1 [h]; group
    _ = _ := by rw [h, pow_two]; group

private theorem adjacent_conj_second {G : Type*} [Group G] {a b : G}
    (h : a * b * a = b * a * b) : conj a (b ^ 2) = conj (b ^ 2)⁻¹ (conj b (a ^ 2)) := by
  have h' : conj a b = conj b⁻¹ a := by
    calc
      _ = b⁻¹ * (b * a * b) * a⁻¹ := by unfold conj; group
      _ = _ := by rw [← h]; unfold conj; group
  have he := congrArg (fun u : G => u ^ 2) h'
  calc
    _ = (conj a b) ^ 2 := by simp only [conj, pow_two]; group
    _ = (conj b⁻¹ a) ^ 2 := he
    _ = _ := by simp only [conj, pow_two]; group

private theorem adjacent_conj_fixed {G : Type*} [Group G] {a b c : G}
    (h : a * b * a = b * a * b) (hc : Commute b c) :
    conj a (conj b (conj a c)) = conj b (conj a c) := by
  calc
    _ = conj (a * b * a) c := by unfold conj; group
    _ = conj (b * a * b) c := by rw [h]
    _ = conj b (conj a (conj b c)) := by unfold conj; group
    _ = _ := by rw [commute_conj hc]

private theorem push_conj {G : Type*} [Group G] {a b : G}
    (h : Commute a b) (x : G) : conj a (conj b x) = conj b (conj a x) := by
  simp only [conj_conj, h.eq]

private theorem sigma_column (n l i k : ℕ) (hk : k < n) (hl : l + 1 < k)
    (hi : i < k) :
    conj (sigma n l) (pureWord n i k) =
    if i = l then pureWord n (l + 1) k
    else if i = l + 1 then conj (pureWord n (l + 1) k)⁻¹ (pureWord n l k)
    else pureWord n i k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hb : l + 1 = k
    · subst k
      have hadj := sigma_adj n l (by omega)
      by_cases he : i = l
      · subst i
        rw [if_pos rfl, pureWord_diag, pureWord_add n l (l + 1) (by omega), pureWord_diag]
        exact adjacent_conj_first hadj
      · by_cases he' : i = l + 1
        · subst i
          rw [if_neg he, if_pos rfl, pureWord_diag, pureWord_add n l (l + 1) (by omega), pureWord_diag]
          exact adjacent_conj_second hadj
        · simp only [if_neg he, if_neg he']
          rw [pureWord_add n i (l + 1) (by omega), pureWord_add n i l (by omega)]
          exact adjacent_conj_fixed hadj (sigma_far_word n (l + 1) i l (by omega))
    · have hfar := sigma_far n l k (by omega)
      by_cases he : i = k
      · subst i
        simpa only [if_neg (show k ≠ l by omega), if_neg (show k ≠ l + 1 by omega),
          pureWord_diag] using commute_conj (hfar.pow_right 2)
      · rw [pureWord_add n i k (by omega), push_conj hfar,
          ih (by omega) (by omega) (by omega)]
        by_cases he₁ : i = l
        · simp only [if_pos he₁, pureWord_add n (l + 1) k (by omega)]
        · by_cases he₂ : i = l + 1
          · simp only [if_neg he₁, if_pos he₂, pureWord_add n (l + 1) k (by omega),
              pureWord_add n l k (by omega)]
            unfold conj
            group
          · simp only [if_neg he₁, if_neg he₂, pureWord_add n i k (by omega)]

private theorem commutator_conj {G : Type*} [Group G] (g a b : G) :
    conj g ⁅a, b⁆ = ⁅conj g a, conj g b⁆ :=
  map_commutatorElement (MulAut.conj g).toMonoidHom a b

private theorem commutator_stable {G : Type*} [Group G] (M N : Subgroup G) (g : G)
    (hM : ∀ m ∈ M, conj g m ∈ M) (hN : ∀ u ∈ N, conj g u ∈ N) :
    ∀ w ∈ ⁅M, N⁆, conj g w ∈ ⁅M, N⁆ := by
  have h : ⁅M, N⁆ ≤ (⁅M, N⁆ : Subgroup G).comap (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.commutator_le]
    intro m hm u hu
    change conj g ⁅m, u⁆ ∈ ⁅M, N⁆
    rw [commutator_conj]
    exact Subgroup.commutator_mem_commutator (hM m hm) (hN u hu)
  exact fun _ hw => h hw

private theorem commutator_in_right {G : Type*} [Group G] {N : Subgroup G}
    {a u : G} (hu : u ∈ N) (h : conj a u ∈ N) : ⁅a, u⁆ ∈ N :=
  N.mul_mem h (N.inv_mem hu)

private theorem commutator_in_left {G : Type*} [Group G] {M : Subgroup G}
    {a u : G} (ha : a ∈ M) (h : conj u a ∈ M) : ⁅a, u⁆ ∈ M := by
  rw [← commutatorElement_inv]
  exact M.inv_mem (commutator_in_right ha h)

private theorem commutator_chain_stable {G : Type*} [Group G]
    (C N W : Subgroup G) (hNC : N ≤ C)
    (hW : ∀ c ∈ C, ∀ w ∈ W, conj c w ∈ W)
    (S : Set G) (hS : S ⊆ N)
    (a : G) (ha : ∀ u ∈ S, ⁅a, u⁆ ∈ W) :
    ∀ u ∈ Subgroup.closure S, ⁅a, u⁆ ∈ W := by
  have hle := (Subgroup.closure_le N).mpr hS
  intro u hu
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact ha x hx
  | one => simp [commutatorElement_def]
  | mul x y hx _ hx' hy' =>
    have he : ⁅a, x * y⁆ = ⁅a, x⁆ * conj x ⁅a, y⁆ := by
      simp only [commutatorElement_def, conj]
      group
    rw [he]
    exact W.mul_mem hx' (hW x (hNC (hle hx)) _ hy')
  | inv x hx hx' =>
    rw [commutatorElement_inv_right, ← commutatorElement_inv a x]
    simpa only [conj, inv_inv] using hW x⁻¹ (C.inv_mem (hNC (hle hx))) _ (W.inv_mem hx')

private theorem crossing_commutator {G : Type*} [Group G]
    (C D M N : Subgroup G) (hMC : M ≤ C) (hNC : N ≤ C)
    (hM : ∀ c ∈ C, ∀ u ∈ M, conj c u ∈ M)
    (hN : ∀ c ∈ C, ∀ u ∈ N, conj c u ∈ N)
    (hMD : ∀ d ∈ D, ∀ u ∈ M, conj d u ∈ M)
    (hND : ∀ d ∈ D, ∀ u ∈ N, conj d u ∈ N)
    (hMM : M ≤ Subgroup.centralizer (M : Set G))
    (hNN : N ≤ Subgroup.centralizer (N : Set G))
    (z a : G) (hz : z ∈ N) (ha : a ∈ D)
    (hgen : N = Subgroup.closure (Set.range fun c : C => conj c.val z))
    (haC : ∀ c ∈ C, ⁅a, c⁆ ∈ N) (haz : ⁅a, z⁆ ∈ ⁅M, N⁆)
    (haD : ∀ b ∈ D, Commute a (conj b a))
    (u : G) (hu : u ∈ N) (d : G) (hd : d ∈ D) :
    Commute a (conj (u * d) a) := by
  let W : Subgroup G := ⁅M, N⁆
  have hWM : W ≤ M := Subgroup.commutator_le.mpr fun m hm z' hz' =>
    commutator_in_left hm (hM z' (hNC hz') m hm)
  have hWN : W ≤ N := Subgroup.commutator_le.mpr fun m hm z' hz' =>
    commutator_in_right hz' (hN m (hMC hm) z' hz')
  have hWC (c : G) (hc : c ∈ C) := commutator_stable M N c (hM c hc) (hN c hc)
  have hWD (b : G) (hb : b ∈ D) := commutator_stable M N b (hMD b hb) (hND b hb)
  have hstep (c : C) : ⁅a, conj c.val z⁆ ∈ W := by
    have h₁ : conj a c.val = ⁅a, c.val⁆ * c.val := conj_eq_commutatorElement_mul
    have h₂ : conj a z = ⁅a, z⁆ * z := conj_eq_commutatorElement_mul
    have he : conj a (conj c.val z) = conj (conj a c.val) (conj a z) := by
      unfold conj
      group
    rw [h₁, h₂, ← conj_conj] at he
    have h₃ : conj c.val (⁅a, z⁆ * z) ∈ N := hN c.val c.property _ (N.mul_mem (hWN haz) hz)
    have h₄ : Commute ⁅a, c.val⁆ (conj c.val (⁅a, z⁆ * z)) :=
      Subgroup.mem_centralizer_iff.mp (hNN h₃) _ (haC c.val c.property)
    rw [commute_conj h₄] at he
    have h₅ : ⁅a, conj c.val z⁆ = conj c.val ⁅a, z⁆ := by
      change conj a (conj c.val z) * (conj c.val z)⁻¹ = _
      rw [he]
      unfold conj
      group
    rw [h₅]
    exact hWC c.val c.property _ haz
  have haN (v : G) (hv : v ∈ N) : ⁅a, v⁆ ∈ W := by
    rw [hgen] at hv
    exact commutator_chain_stable C N W hNC hWC _ (by
      rintro _ ⟨c, rfl⟩
      exact hN c.val c.property z hz) a (by rintro _ ⟨c, rfl⟩; exact hstep c) v hv
  have hcentral : W ≤ Subgroup.centralizer ({a} : Set G) := by
    apply Subgroup.commutator_le.mpr
    intro m hm v hv
    apply Subgroup.mem_centralizer_iff.mpr
    intro b hb
    have hb' : b = a := hb
    subst b
    have hp : ⁅a, m⁆ ∈ N := haC m (hMC hm)
    have hq : ⁅a, v⁆ ∈ W := haN v hv
    have hpq : Commute ⁅a, m⁆ (⁅a, v⁆ * v) :=
      Subgroup.mem_centralizer_iff.mp (hNN (N.mul_mem (hWN hq) hv)) _ hp
    have hmq : Commute m ⁅a, v⁆ :=
      Subgroup.mem_centralizer_iff.mp (hMM (hWM hq)) _ hm
    have hqv : Commute ⁅a, v⁆ ⁅m, v⁆ :=
      Subgroup.mem_centralizer_iff.mp (hNN (hWN (Subgroup.commutator_mem_commutator hm hv))) _
        (hWN hq)
    have hpv : Commute ⁅a, m⁆ ⁅m, v⁆ :=
      Subgroup.mem_centralizer_iff.mp (hNN (hWN (Subgroup.commutator_mem_commutator hm hv))) _ hp
    have he : conj a ⁅m, v⁆ = ⁅m, v⁆ := by
      rw [commutator_conj]
      change ⁅MulAut.conj a m, MulAut.conj a v⁆ = _
      rw [
        conj_eq_commutatorElement_mul, conj_eq_commutatorElement_mul,
        commutatorElement_mul_left_eq_conj_mul,
        commutatorElement_eq_one_iff_commute.mpr hpq, mul_one,
        commutatorElement_mul_right_eq_mul_conj, commutatorElement_eq_one_iff_commute.mpr hmq,
        one_mul]
      change conj ⁅a, m⁆ (conj ⁅a, v⁆ ⁅m, v⁆) = _
      rw [commute_conj hqv, commute_conj hpv]
    have e := congrArg (fun x => x * a) he
    simpa [conj, mul_assoc] using e
  have hv : conj d⁻¹ u ∈ N := hND _ (D.inv_mem hd) _ hu
  have hlast := hWD d hd _ (haN _ hv)
  rw [commutator_conj] at hlast
  have he : conj d (conj d⁻¹ u) = u := by unfold conj; group
  rw [he] at hlast
  have hlast' : ⁅u, conj d a⁆ ∈ W := by
    rw [← commutatorElement_inv]
    exact W.inv_mem hlast
  have hcomm : Commute a ⁅u, conj d a⁆ :=
    Subgroup.mem_centralizer_iff.mp (hcentral hlast') a (Set.mem_singleton a)
  have hh := hcomm.mul_right (haD d hd)
  rw [← conj_conj]
  change Commute a (MulAut.conj u (conj d a))
  rw [conj_eq_commutatorElement_mul]
  exact hh

private theorem conj_one_left {G : Type*} [Group G] (x : G) : conj 1 x = x := by
  simp [conj]

private theorem conj_as_commutator {G : Type*} [Group G] (g x : G) :
    conj g x = ⁅g, x⁆ * x := conj_eq_commutatorElement_mul

private theorem map_conj {G H : Type*} [Group G] [Group H] (f : G →* H) (g x : G) :
    f (conj g x) = conj (f g) (f x) := by simp [conj]

private theorem conjugatePure_mul (n : ℕ) (a b : Braid n) (x : PureBraid n) :
    conjugatePure n a (conjugatePure n b x) = conjugatePure n (a * b) x := by
  apply Subtype.ext
  exact conj_conj a b x.val

private theorem conjugatePure_one (n : ℕ) (x : PureBraid n) :
    conjugatePure n 1 x = x := Subtype.ext (conj_one_left x.val)

private theorem conjugatePure_pure (n : ℕ) (a x : PureBraid n) :
    conjugatePure n a.val x = conj a x := rfl

private abbrev localNormal {G : Type*} [Group G] (C : Subgroup G) (x : G) :
    Subgroup G := Subgroup.closure (Set.range fun c : C => conj c.val x)

private theorem localNormal_mem {G : Type*} [Group G] (C : Subgroup G) (x : G) :
    x ∈ localNormal C x :=
  Subgroup.subset_closure ⟨1, conj_one_left x⟩

private theorem localNormal_le {G : Type*} [Group G] (C : Subgroup G) {x : G}
    (hx : x ∈ C) : localNormal C x ≤ C := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨c, rfl⟩
  exact C.mul_mem (C.mul_mem c.property hx) (C.inv_mem c.property)

private theorem localNormal_stable {G : Type*} [Group G] (C : Subgroup G) (x : G)
    {g : G} (hg : g ∈ C) {u : G} (hu : u ∈ localNormal C x) :
    conj g u ∈ localNormal C x := by
  have h : localNormal C x ≤ (localNormal C x).comap (MulAut.conj g).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨c, rfl⟩
    exact Subgroup.subset_closure ⟨⟨g, hg⟩ * c, (conj_conj g c.val x).symm⟩
  exact h hu

private theorem localNormal_map {G : Type*} [Group G] (C E : Subgroup G) (x y : G)
    (f : G →* G) (hf : ∀ c ∈ C, f c ∈ E) (hxy : f x ∈ localNormal E y)
    {u : G} (hu : u ∈ localNormal C x) : f u ∈ localNormal E y := by
  have h : localNormal C x ≤ (localNormal E y).comap f := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨c, rfl⟩
    change f (conj c.val x) ∈ localNormal E y
    rw [map_conj]
    exact localNormal_stable E y (hf c.val c.property) hxy
  exact h hu

private theorem sigma_column_inv (n l i k : ℕ) (hk : k < n) (hl : l + 1 < k)
    (hi : i < k) :
    conj (sigma n l)⁻¹ (pureWord n i k) =
    if i = l then conj (pureWord n l k) (pureWord n (l + 1) k)
    else if i = l + 1 then pureWord n l k
    else pureWord n i k := by
  apply (MulAut.conj (sigma n l)).injective
  change conj (sigma n l) (conj (sigma n l)⁻¹ _) = conj (sigma n l) _
  rw [conj_conj, mul_inv_cancel, conj_one_left]
  by_cases h : i = l
  · subst i
    rw [if_pos rfl]
    have h₁ := sigma_column n l l k hk hl (by omega)
    have h₂ := sigma_column n l (l + 1) k hk hl hl
    rw [if_pos rfl] at h₁
    rw [if_neg (show l + 1 ≠ l by omega), if_pos rfl] at h₂
    symm
    calc
      _ = conj (conj (sigma n l) (pureWord n l k))
          (conj (sigma n l) (pureWord n (l + 1) k)) := by unfold conj; group
      _ = _ := by rw [h₁, h₂, conj_conj, mul_inv_cancel, conj_one_left]
  · by_cases h' : i = l + 1
    · subst i
      rw [if_neg h, if_pos rfl, sigma_column n l l k hk hl (by omega), if_pos rfl]
    · rw [if_neg h, if_neg h', sigma_column n l i k hk hl hi, if_neg h, if_neg h']

private def swapIndex (l i : ℕ) : ℕ :=
  if i = l then l + 1 else if i = l + 1 then l else i

private theorem swapIndex_lt {l i k : ℕ} (hl : l + 1 < k) (hi : i < k) :
    swapIndex l i < k := by
  unfold swapIndex
  by_cases h : i = l
  · rw [if_pos h]; omega
  · rw [if_neg h]; split <;> omega

private theorem swapIndex_swapIndex (l i : ℕ) : swapIndex l (swapIndex l i) = i := by
  by_cases h : i = l
  · subst i
    simp [swapIndex, show l + 1 ≠ l by omega]
  · by_cases h' : i = l + 1
    · subst i
      simp [swapIndex, h]
    · simp [swapIndex, h, h']

private theorem conjugatePure_val (n : ℕ) (s : Braid n) (x : PureBraid n) :
    (conjugatePure n s x).val = conj s x.val := rfl

private theorem pureGenerator_val (n i k : ℕ) :
    (pureGenerator n i k).val = pureWord n i k := rfl

private theorem pure_conj_val {n : ℕ} (a x : PureBraid n) :
    (conj a x).val = conj a.val x.val := rfl

private theorem generator_mem (n i k : ℕ) (hi : i < k) :
    pureGenerator n i k ∈ column n k := Subgroup.subset_closure ⟨⟨i, hi⟩, rfl⟩

private theorem sigma_generator_action (n l k i : ℕ) (hk : k < n)
    (hl : l + 1 < k) (hi : i < k) (b : Bool) :
    ∃ c ∈ column n k,
      conjugatePure n (if b then (sigma n l)⁻¹ else sigma n l) (pureGenerator n i k) =
        conj c (pureGenerator n (swapIndex l i) k) := by
  cases b
  · simp only [Bool.false_eq_true, if_false]
    have e := sigma_column n l i k hk hl hi
    by_cases he : i = l
    · refine ⟨1, (column n k).one_mem, Subtype.ext ?_⟩
      rw [if_pos he] at e
      simpa only [conjugatePure_val, pureGenerator_val, pure_conj_val, Subgroup.coe_one,
        swapIndex, if_pos he, conj_one_left] using e
    · by_cases he' : i = l + 1
      · refine ⟨(pureGenerator n (l + 1) k)⁻¹,
          (column n k).inv_mem (generator_mem n _ _ hl), Subtype.ext ?_⟩
        rw [if_neg he, if_pos he'] at e
        simpa only [conjugatePure_val, pureGenerator_val, pure_conj_val, Subgroup.coe_inv,
          swapIndex, if_neg he, if_pos he'] using e
      · refine ⟨1, (column n k).one_mem, Subtype.ext ?_⟩
        rw [if_neg he, if_neg he'] at e
        simpa only [conjugatePure_val, pureGenerator_val, pure_conj_val, Subgroup.coe_one,
          swapIndex, if_neg he, if_neg he', conj_one_left] using e
  · simp only [if_true]
    have e := sigma_column_inv n l i k hk hl hi
    by_cases he : i = l
    · refine ⟨pureGenerator n l k, generator_mem n _ _ (by omega), Subtype.ext ?_⟩
      rw [if_pos he] at e
      simpa only [conjugatePure_val, pureGenerator_val, pure_conj_val, swapIndex, if_pos he] using e
    · by_cases he' : i = l + 1
      · refine ⟨1, (column n k).one_mem, Subtype.ext ?_⟩
        rw [if_neg he, if_pos he'] at e
        simpa only [conjugatePure_val, pureGenerator_val, pure_conj_val, Subgroup.coe_one,
          swapIndex, if_neg he, if_pos he', conj_one_left] using e
      · refine ⟨1, (column n k).one_mem, Subtype.ext ?_⟩
        rw [if_neg he, if_neg he'] at e
        simpa only [conjugatePure_val, pureGenerator_val, pure_conj_val, Subgroup.coe_one,
          swapIndex, if_neg he, if_neg he', conj_one_left] using e

private theorem sigma_column_stable (n l k : ℕ) (hk : k < n) (hl : l + 1 < k) (b : Bool)
    {x : PureBraid n} (hx : x ∈ column n k) :
    conjugatePure n (if b then (sigma n l)⁻¹ else sigma n l) x ∈ column n k := by
  let f := conjugatePure n (if b then (sigma n l)⁻¹ else sigma n l)
  have h : column n k ≤ (column n k).comap f := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc, he⟩ := sigma_generator_action n l k i.val hk hl i.isLt b
    change f (pureGenerator n i.val k) ∈ column n k
    rw [he]
    exact (column n k).mul_mem
      ((column n k).mul_mem hc (generator_mem n _ _ (swapIndex_lt hl i.isLt)))
      ((column n k).inv_mem hc)
  exact h hx

private abbrev colNormal (n k i : ℕ) := localNormal (column n k) (pureGenerator n i k)

private theorem sigma_colNormal (n l k i : ℕ) (hk : k < n) (hl : l + 1 < k)
    (hi : i < k) (b : Bool) {u : PureBraid n} (hu : u ∈ colNormal n k i) :
    conjugatePure n (if b then (sigma n l)⁻¹ else sigma n l) u ∈
      colNormal n k (swapIndex l i) := by
  apply localNormal_map _ _ _ _ _ (fun c hc => sigma_column_stable n l k hk hl b hc) _ hu
  obtain ⟨c, hc, he⟩ := sigma_generator_action n l k i hk hl hi b
  rw [he]
  exact Subgroup.subset_closure ⟨⟨c, hc⟩, rfl⟩

private theorem conjugatePure_cancel (n : ℕ) (s : Braid n) (x : PureBraid n) :
    conjugatePure n s⁻¹ (conjugatePure n s x) = x := by
  rw [conjugatePure_mul, inv_mul_cancel, conjugatePure_one]

private theorem word_preserves_colNormal (n i d k j : ℕ) (hid : i < d) (hdk : d < k)
    (hk : k < n) (hj : j < k) (b : Bool) {u : PureBraid n} (hu : u ∈ colNormal n k j) :
    conjugatePure n (if b then (pureWord n i d)⁻¹ else pureWord n i d) u ∈
      colNormal n k j := by
  induction d generalizing j u with
  | zero => omega
  | succ d ih =>
    have hlast : d + 1 < k := hdk
    by_cases he : i = d
    · subst i
      have h₁ := sigma_colNormal n d k j hk hlast hj b hu
      have h₂ := sigma_colNormal n d k (swapIndex d j) hk hlast
        (swapIndex_lt hlast hj) b h₁
      rw [swapIndex_swapIndex, conjugatePure_mul] at h₂
      rw [pureWord_diag]
      cases b
      · simpa only [Bool.false_eq_true, if_false, pow_two] using h₂
      · simpa only [if_true, pow_two, mul_inv_rev] using h₂
    · have h₁ := sigma_colNormal n d k j hk hlast hj true hu
      have h₂ : conjugatePure n (if b then (pureWord n i d)⁻¹ else pureWord n i d)
          (conjugatePure n (sigma n d)⁻¹ u) ∈ colNormal n k (swapIndex d j) := by
        apply ih <;> first | exact h₁ | exact swapIndex_lt hlast hj | omega
      have h₃ := sigma_colNormal n d k (swapIndex d j) hk hlast
        (swapIndex_lt hlast hj) false h₂
      simp only [swapIndex_swapIndex, if_true, Bool.false_eq_true, if_false,
        conjugatePure_mul] at h₃
      rw [pureWord_add n i d (by omega)]
      cases b
      · simpa only [Bool.false_eq_true, if_false, conj, mul_assoc] using h₃
      · simpa only [if_true, conj, mul_inv_rev, inv_inv, mul_assoc] using h₃

private theorem column_preserves_colNormal (n d k j : ℕ) (hdk : d < k)
    (hk : k < n) (hj : j < k) {a u : PureBraid n}
    (ha : a ∈ column n d) (hu : u ∈ colNormal n k j) :
    conj a u ∈ colNormal n k j := by
  apply (closure_conj_mem _ _ ?_ ha u hu).1
  rintro _ ⟨i, rfl⟩ v hv
  constructor
  · exact word_preserves_colNormal n i.val d k j i.isLt hdk hk hj false hv
  · exact word_preserves_colNormal n i.val d k j i.isLt hdk hk hj true hv

private theorem map_comm_mem {G H : Type*} [Group G] [Group H] (f : G →* H)
    (M N : Subgroup G) (M' N' : Subgroup H)
    (hM : ∀ m ∈ M, f m ∈ M') (hN : ∀ v ∈ N, f v ∈ N')
    {w : G} (hw : w ∈ ⁅M, N⁆) : f w ∈ ⁅M', N'⁆ := by
  have h : ⁅M, N⁆ ≤ (⁅M', N'⁆ : Subgroup H).comap f := by
    rw [Subgroup.commutator_le]
    intro m hm v hv
    change f ⁅m, v⁆ ∈ ⁅M', N'⁆
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (hM m hm) (hN v hv)
  exact h hw

private theorem sigma_square_column (n l i : ℕ) (hk : l + 2 < n) (hi : i < l + 2) :
    conj (pureGenerator n l (l + 1)) (pureGenerator n i (l + 2)) =
      if i = l ∨ i = l + 1 then
        conj (pureGenerator n l (l + 2) * pureGenerator n (l + 1) (l + 2))⁻¹
          (pureGenerator n i (l + 2))
      else pureGenerator n i (l + 2) := by
  let a := sigma n l
  let y := pureWord n l (l + 2)
  let z := pureWord n (l + 1) (l + 2)
  have h₁ : conj a y = z := by
    have e := sigma_column n l l (l + 2) hk (by omega) (by omega)
    rw [if_pos rfl] at e
    exact e
  have h₂ : conj a z = conj z⁻¹ y := by
    have e := sigma_column n l (l + 1) (l + 2) hk (by omega) (by omega)
    rw [if_neg (show l + 1 ≠ l by omega), if_pos rfl] at e
    exact e
  have h (w : Braid n) : conj (a ^ 2) w = conj a (conj a w) := by
    rw [conj_conj, pow_two]
  by_cases he : i = l
  · subst i
    rw [if_pos (Or.inl rfl)]
    apply Subtype.ext
    change conj (pureWord n l (l + 1)) y = conj (y * z)⁻¹ y
    rw [pureWord_diag, h, h₁, h₂]
    unfold conj
    group
  · by_cases he' : i = l + 1
    · subst i
      rw [if_pos (Or.inr rfl)]
      apply Subtype.ext
      change conj (pureWord n l (l + 1)) z = conj (y * z)⁻¹ z
      rw [pureWord_diag, h, h₂]
      change (MulAut.conj a).toMonoidHom (conj z⁻¹ y) = _
      rw [map_conj, map_inv]
      change conj (conj a z)⁻¹ (conj a y) = _
      rw [h₁, h₂]
      unfold conj
      group
    · rw [if_neg (not_or.mpr ⟨he, he'⟩)]
      apply Subtype.ext
      change conj (pureWord n l (l + 1)) (pureWord n i (l + 2)) = _
      have e : conj a (pureWord n i (l + 2)) = pureWord n i (l + 2) := by
        simpa only [if_neg he, if_neg he'] using sigma_column n l i (l + 2) hk (by omega) hi
      rw [pureWord_diag, h, e, e]
      rfl

private theorem square_crossing_data (n l : ℕ) (hk : l + 2 < n) :
    let C := column n (l + 2)
    let M := colNormal n (l + 2) l
    let N := colNormal n (l + 2) (l + 1)
    let z := pureGenerator n (l + 1) (l + 2)
    let a := pureGenerator n l (l + 1)
    (∀ c ∈ C, ⁅a, c⁆ ∈ N) ∧ ⁅a, z⁆ ∈ ⁅M, N⁆ := by
  dsimp only
  let C := column n (l + 2)
  let M := colNormal n (l + 2) l
  let N := colNormal n (l + 2) (l + 1)
  let y := pureGenerator n l (l + 2)
  let z := pureGenerator n (l + 1) (l + 2)
  let a := pureGenerator n l (l + 1)
  have hy : y ∈ M := localNormal_mem _ _
  have hz : z ∈ N := localNormal_mem _ _
  have hyC : y ∈ C := generator_mem _ _ _ (by omega)
  have hzC : z ∈ C := generator_mem _ _ _ (by omega)
  have hY : ⁅a, y⁆ ∈ N := by
    have h := sigma_square_column n l l hk (by omega)
    rw [if_pos (Or.inl rfl)] at h
    change conj a y = conj (y * z)⁻¹ y at h
    have e : ⁅a, y⁆ = ⁅z⁻¹, y⁆ := by
      change (conj a y) * y⁻¹ = _
      rw [h]
      simp only [conj, commutatorElement_def]
      group
    rw [e]
    exact commutator_in_left (N.inv_mem hz) (localNormal_stable C z hyC (N.inv_mem hz))
  have hZ : ⁅a, z⁆ ∈ ⁅M, N⁆ := by
    have h := sigma_square_column n l (l + 1) hk (by omega)
    rw [if_pos (Or.inr rfl)] at h
    change conj a z = conj (y * z)⁻¹ z at h
    have e : ⁅a, z⁆ = conj z⁻¹ ⁅y⁻¹, z⁆ := by
      change (conj a z) * z⁻¹ = _
      rw [h]
      simp only [conj, commutatorElement_def]
      group
    rw [e]
    exact commutator_stable M N z⁻¹
      (fun _ hm => localNormal_stable C y (C.inv_mem hzC) hm)
      (fun _ hn => localNormal_stable C z (C.inv_mem hzC) hn)
      _ (Subgroup.commutator_mem_commutator (M.inv_mem hy) hz)
  have hZN : ⁅a, z⁆ ∈ N :=
    (Subgroup.commutator_le.mpr (fun m hm v hv =>
      commutator_in_right hv (localNormal_stable C z (localNormal_le C hyC hm) hv)) :
      ⁅M, N⁆ ≤ N) hZ
  refine ⟨?_, hZ⟩
  apply commutator_chain_stable C C N le_rfl
    (fun _ hc _ hv => localNormal_stable C z hc hv)
    _ (fun _ hv => Subgroup.subset_closure hv) a
  rintro _ ⟨i, rfl⟩
  by_cases hi : i.val = l
  · simpa only [hi] using hY
  · by_cases hi' : i.val = l + 1
    · simpa only [hi'] using hZN
    · have e := sigma_square_column n l i.val hk i.isLt
      rw [if_neg (not_or.mpr ⟨hi, hi'⟩)] at e
      change conj a (pureGenerator n i.val (l + 2)) = _ at e
      change conj a (pureGenerator n i.val (l + 2)) * (pureGenerator n i.val (l + 2))⁻¹ ∈ N
      rw [e, mul_inv_cancel]
      exact N.one_mem

private theorem crossing_data (n d i : ℕ) (hk : d + 1 < n) (hi : i < d) :
    let C := column n (d + 1)
    let M := colNormal n (d + 1) i
    let N := colNormal n (d + 1) d
    let z := pureGenerator n d (d + 1)
    let a := pureGenerator n i d
    (∀ c ∈ C, ⁅a, c⁆ ∈ N) ∧ ⁅a, z⁆ ∈ ⁅M, N⁆ := by
  dsimp only
  induction hs : d - 1 - i generalizing i with
  | zero =>
    have he : d = i + 1 := by omega
    subst d
    exact square_crossing_data n i hk
  | succ m ih =>
    have hi' : i + 1 < d := by omega
    have h := ih (i := i + 1) hi' (by omega)
    let C := column n (d + 1)
    let N := colNormal n (d + 1) d
    let a := pureGenerator n i d
    let a' := pureGenerator n (i + 1) d
    let z := pureGenerator n d (d + 1)
    let f := conjugatePure n (sigma n i)
    let F := conjugatePure n (sigma n i)⁻¹
    have he (x : PureBraid n) : F (f x) = x := conjugatePure_cancel n _ x
    have ha : f a = a' := by
      apply Subtype.ext
      change conj (sigma n i) (pureWord n i d) = pureWord n (i + 1) d
      have e := sigma_column n i i d (by omega) hi' hi
      rw [if_pos rfl] at e
      exact e
    have hz : f z = z := by
      apply Subtype.ext
      change conj (sigma n i) (pureWord n d (d + 1)) = pureWord n d (d + 1)
      have e := sigma_column n i d (d + 1) hk (by omega) (by omega)
      rw [if_neg (show d ≠ i by omega), if_neg (show d ≠ i + 1 by omega)] at e
      exact e
    have hN (u : PureBraid n) (hu : u ∈ N) : F u ∈ N := by
      have e := sigma_colNormal n i (d + 1) d hk (by omega) (by omega) true hu
      simpa only [F, N, if_true, swapIndex, if_neg (show d ≠ i by omega),
        if_neg (show d ≠ i + 1 by omega)] using e
    have hM (u : PureBraid n) (hu : u ∈ colNormal n (d + 1) (i + 1)) :
        F u ∈ colNormal n (d + 1) i := by
      have e := sigma_colNormal n i (d + 1) (i + 1) hk (by omega) (by omega) true hu
      simpa only [F, if_true, swapIndex, if_neg (show i + 1 ≠ i by omega), if_pos rfl] using e
    constructor
    · intro c hc
      have hc' : f c ∈ C := sigma_column_stable n i (d + 1) hk (by omega) false hc
      have hh := hN _ (h.1 (f c) hc')
      have hmap : f ⁅a, c⁆ = ⁅a', f c⁆ := by rw [map_commutatorElement, ha]
      rw [← hmap, he] at hh
      exact hh
    · have hh := map_comm_mem F _ _ _ _ hM hN h.2
      have hmap : f ⁅a, z⁆ = ⁅a', z⁆ := by rw [map_commutatorElement, ha, hz]
      change F ⁅a', z⁆ ∈ _ at hh
      rw [← hmap, he] at hh
      exact hh

private def productSubgroup {G : Type*} [Group G] (N D : Subgroup G)
    (h : ∀ d ∈ D, ∀ u ∈ N, conj d u ∈ N) : Subgroup G where
  carrier := {x | ∃ u ∈ N, ∃ d ∈ D, x = u * d}
  one_mem' := ⟨1, N.one_mem, 1, D.one_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, d, hd, rfl⟩ ⟨v, hv, e, he, rfl⟩
    exact ⟨u * conj d v, N.mul_mem hu (h d hd v hv), d * e, D.mul_mem hd he,
      by unfold conj; group⟩
  inv_mem' := by
    rintro _ ⟨u, hu, d, hd, rfl⟩
    exact ⟨conj d⁻¹ u⁻¹, h _ (D.inv_mem hd) _ (N.inv_mem hu), d⁻¹, D.inv_mem hd,
      by unfold conj; group⟩

private theorem lower_column_generator (n d i : ℕ) (hi : i < d) :
    conjugatePure n (sigma n d)⁻¹ (pureGenerator n i (d + 1)) = pureGenerator n i d := by
  apply Subtype.ext
  change conj (sigma n d)⁻¹ (pureWord n i (d + 1)) = pureWord n i d
  rw [pureWord_add n i d hi, conj_conj, inv_mul_cancel, conj_one_left]

private theorem lower_column_last (n d : ℕ) :
    conjugatePure n (sigma n d)⁻¹ (pureGenerator n d (d + 1)) =
      pureGenerator n d (d + 1) := by
  apply Subtype.ext
  change conj (sigma n d)⁻¹ (pureWord n d (d + 1)) = pureWord n d (d + 1)
  rw [pureWord_diag]
  simp only [conj, pow_two]
  group

private theorem lower_column_product (n d : ℕ) (hk : d + 1 < n)
    (g : column n (d + 1)) :
    ∃ u ∈ colNormal n (d + 1) d, ∃ b ∈ column n d,
      conjugatePure n (sigma n d)⁻¹ g.val = u * b := by
  let N := colNormal n (d + 1) d
  let D := column n d
  let P := productSubgroup N D (fun _ hb _ hu =>
    column_preserves_colNormal n d (d + 1) d (by omega) hk (by omega) hb hu)
  have h : column n (d + 1) ≤ P.comap (conjugatePure n (sigma n d)⁻¹) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    change conjugatePure n (sigma n d)⁻¹ (pureGenerator n i.val (d + 1)) ∈ P
    by_cases he : i.val = d
    · rw [he, lower_column_last]
      exact ⟨pureGenerator n d (d + 1), localNormal_mem _ _, 1, D.one_mem, by simp⟩
    · rw [lower_column_generator n d i.val (by have := i.isLt; omega)]
      exact ⟨1, N.one_mem, pureGenerator n i.val d,
        generator_mem _ _ _ (by have := i.isLt; omega), by simp⟩
  exact h g.property

private theorem map_localNormal {G H : Type*} [Group G] [Group H]
    (f : G →* H) (C : Subgroup G) (x : G) :
    (localNormal C x).map f = localNormal (C.map f) (f x) := by
  apply le_antisymm
  · apply Subgroup.map_le_iff_le_comap.mpr
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨c, rfl⟩
    exact Subgroup.subset_closure ⟨⟨f c.val, c.val, c.property, rfl⟩, (map_conj f _ _).symm⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨_, c, hc, rfl⟩, rfl⟩
    exact ⟨conj c x, Subgroup.subset_closure ⟨⟨c, hc⟩, rfl⟩, map_conj f _ _⟩

private theorem localNormal_abelian {G : Type*} [Group G] (C : Subgroup G) (x : G)
    (h : ∀ c ∈ C, Commute x (conj c x)) :
    localNormal C x ≤ Subgroup.centralizer (localNormal C x : Set G) := by
  have h₁ : localNormal C x ≤ Subgroup.centralizer ({x} : Set G) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨c, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro w hw
    have he : w = x := hw
    subst w
    exact h c.val c.property
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨c, rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  intro b hb
  have hb' := localNormal_stable C x (C.inv_mem c.property) hb
  have e : Commute x (conj c.val⁻¹ b) :=
    Subgroup.mem_centralizer_iff.mp (h₁ hb') _ (Set.mem_singleton _)
  have he := (e.map (MulAut.conj c.val).toMonoidHom).eq
  change conj c.val x * conj c.val (conj c.val⁻¹ b) =
    conj c.val (conj c.val⁻¹ b) * conj c.val x at he
  rw [conj_conj, mul_inv_cancel, conj_one_left] at he
  exact he.symm

private theorem map_conj_stable {G H : Type*} [Group G] [Group H] (f : G →* H)
    (C N : Subgroup G) (h : ∀ c ∈ C, ∀ u ∈ N, conj c u ∈ N) :
    ∀ c ∈ C.map f, ∀ u ∈ N.map f, conj c u ∈ N.map f := by
  rintro _ ⟨c, hc, rfl⟩ _ ⟨u, hu, rfl⟩
  exact ⟨conj c u, h c hc u hu, map_conj f c u⟩

private theorem quotient_colNormal_abelian (n : ℕ) (k : Fin n) (i : Fin k.val) :
    (colNormal n k.val i.val).map (pureQuotientMap n) ≤ Subgroup.centralizer
      ((colNormal n k.val i.val).map (pureQuotientMap n) : Set (pureQuotient n)) := by
  rw [map_localNormal]
  apply localNormal_abelian
  rintro _ ⟨c, hc, rfl⟩
  exact pureQuotient_commute n k i ⟨c, hc⟩

private theorem quotient_lower_cross (n d i : ℕ) (hk : d + 1 < n) (hi : i < d + 1)
    (g : column n (d + 1)) :
    let f := (pureQuotientMap n).comp (conjugatePure n (sigma n d)⁻¹)
    Commute (f (pureGenerator n i (d + 1))) (conj (f g.val) (f (pureGenerator n i (d + 1))) ) := by
  dsimp only [MonoidHom.comp_apply]
  let q := pureQuotientMap n
  let C₀ := column n (d + 1)
  let D₀ := column n d
  let N₀ := colNormal n (d + 1) d
  let C := C₀.map q
  let D := D₀.map q
  let N := N₀.map q
  let z₀ := pureGenerator n d (d + 1)
  let z := q z₀
  obtain ⟨u, hu, b, hb, eg⟩ := lower_column_product n d hk g
  have hND := map_conj_stable q D₀ N₀ (fun _ hb _ hu =>
    column_preserves_colNormal n d (d + 1) d (by omega) hk (by omega) hb hu)
  have hz₀C : z₀ ∈ C₀ := generator_mem _ _ _ (by omega)
  have hNC : N ≤ C := Subgroup.map_mono (localNormal_le C₀ hz₀C)
  have hN := map_conj_stable q C₀ N₀ (fun _ hc _ hv => localNormal_stable C₀ z₀ hc hv)
  have hNN : N ≤ Subgroup.centralizer (N : Set (pureQuotient n)) :=
    quotient_colNormal_abelian n ⟨d + 1, hk⟩ ⟨d, Nat.lt_succ_self d⟩
  have hz : z ∈ N := ⟨z₀, localNormal_mem _ _, rfl⟩
  have hqu : q u ∈ N := ⟨u, hu, rfl⟩
  have hqb : q b ∈ D := ⟨b, hb, rfl⟩
  by_cases he : i = d
  · subst i
    rw [lower_column_last, eg, map_mul]
    change Commute z (conj (q u * q b) z)
    rw [← conj_conj]
    exact Subgroup.mem_centralizer_iff.mp (hNN (hN _ (hNC hqu) _
      (hND _ hqb _ hz))) _ hz
  · have hid : i < d := by omega
    rw [lower_column_generator n d i hid, eg, map_mul]
    let a₀ := pureGenerator n i d
    let a := q a₀
    let y₀ := pureGenerator n i (d + 1)
    let M₀ := colNormal n (d + 1) i
    let M := M₀.map q
    change Commute a (conj (q u * q b) a)
    have hyC : y₀ ∈ C₀ := generator_mem _ _ _ hi
    have hMC : M ≤ C := Subgroup.map_mono (localNormal_le C₀ hyC)
    have hM := map_conj_stable q C₀ M₀ (fun _ hc _ hv => localNormal_stable C₀ y₀ hc hv)
    have hMD := map_conj_stable q D₀ M₀ (fun _ hb _ hu =>
      column_preserves_colNormal n d (d + 1) i (by omega) hk hi hb hu)
    have hMM : M ≤ Subgroup.centralizer (M : Set (pureQuotient n)) :=
      quotient_colNormal_abelian n ⟨d + 1, hk⟩ ⟨i, hi⟩
    have hgen : N = localNormal C z := map_localNormal q C₀ z₀
    have ha : a ∈ D := ⟨a₀, generator_mem _ _ _ hid, rfl⟩
    have hraw := crossing_data n d i hk hid
    have haC : ∀ c ∈ C, ⁅a, c⁆ ∈ N := by
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨⁅a₀, c⁆, hraw.1 c hc, map_commutatorElement q _ _⟩
    have haz : ⁅a, z⁆ ∈ ⁅M, N⁆ := by
      have hm := map_comm_mem q M₀ N₀ M N
        (fun m hm => ⟨m, hm, rfl⟩) (fun v hv => ⟨v, hv, rfl⟩) hraw.2
      rw [map_commutatorElement] at hm
      exact hm
    have haD : ∀ c ∈ D, Commute a (conj c a) := by
      rintro _ ⟨c, hc, rfl⟩
      exact pureQuotient_commute n ⟨d, by omega⟩ ⟨i, hid⟩ ⟨c, hc⟩
    exact crossing_commutator C D M N hMC hNC hM hN hMD hND hMM hNN
      z a hz ha hgen haC haz haD (q u) hqu (q b) hqb

private theorem pureQuotient_commute_conj (n : ℕ) (k : Fin n) (i : Fin k.val)
    (c d : column n k.val) :
    let q := pureQuotientMap n
    let a := conj (q c.val) (q (pureGenerator n i.val k.val))
    Commute a (conj (q d.val) a) := by
  dsimp only
  have h := (pureQuotient_commute n k i (conj c⁻¹ d)).map
    (MulAut.conj (pureQuotientMap n c.val)).toMonoidHom
  let q := pureQuotientMap n
  let a := q (pureGenerator n i.val k.val)
  let u := q c.val
  let v := q d.val
  have e₁ : q (conj c⁻¹ d).val = conj u⁻¹ v := by
    change q (conj c.val⁻¹ d.val) = _
    rw [map_conj, map_inv]
  change Commute (conj u a) (conj u (conj (q (conj c⁻¹ d).val) a)) at h
  rw [e₁] at h
  have e₂ : conj u (conj (conj u⁻¹ v) a) = conj v (conj u a) := by
    unfold conj
    group
  rw [e₂] at h
  exact h

private theorem send_column_up (n k i : ℕ) (hi : i < k) :
    conjugatePure n (sigma n k) (pureGenerator n i k) = pureGenerator n i (k + 1) :=
  Subtype.ext (pureWord_add n i k hi).symm

private theorem sigma_fixes_column (n l k : ℕ) (hl : k < l) (g : PureBraid n)
    (hg : g ∈ column n k) :
    conjugatePure n (sigma n l) g = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Subtype.ext (commute_conj (sigma_far_word n l i.val k hl))
  | one => exact map_one _
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  | inv x _ hx => rw [map_inv, hx]

private theorem conj_restricted_of_commute (n : ℕ) (s : Braid n) (a g : PureBraid n)
    (h : let f := (pureQuotientMap n).comp (conjugatePure n s)
         Commute (f a) (conj (f g) (f a))) :
    conj s (⁅a, conj g a⁆ : PureBraid n).val ∈ imageKernel n := by
  apply (imageKernel_mem (conjugatePure n s ⁅a, conj g a⁆)).mpr
  apply (QuotientGroup.eq_one_iff _).mp
  change ((pureQuotientMap n).comp (conjugatePure n s)) ⁅a, conj g a⁆ = 1
  rw [map_commutatorElement, map_conj, commutatorElement_eq_one_iff_commute]
  exact h

private theorem positive_stability (n : ℕ) (l : Fin (n - 1)) (r : PureBraid n)
    (hr : r ∈ restrictedRelations n) :
    conj (sigma n l.val) r.val ∈ imageKernel n := by
  obtain ⟨k, i, g, rfl⟩ := hr
  have hl := l.isLt
  have hk := k.isLt
  let q := pureQuotientMap n
  let s := sigma n l.val
  let f := conjugatePure n s
  let a := pureGenerator n i.val k.val
  have ha : a ∈ column n k.val := generator_mem _ _ _ i.isLt
  change conj s (⁅a, conj g.val a⁆ : PureBraid n).val ∈ imageKernel n
  by_cases hfar : k.val < l.val
  · apply conj_restricted_of_commute
    change Commute (q (f a)) (conj (q (f g.val)) (q (f a)))
    rw [sigma_fixes_column n l.val k.val hfar a ha,
      sigma_fixes_column n l.val k.val hfar g.val g.property]
    exact pureQuotient_commute n k i g
  · by_cases hup : k.val = l.val
    · let k' : Fin n := ⟨k.val + 1, by omega⟩
      have hcalc (j : Fin k.val) :
          f (pureGenerator n j.val k.val) = pureGenerator n j.val (k.val + 1) := by
        change conjugatePure n (sigma n l.val) _ = _
        rw [← hup, send_column_up n k.val j.val j.isLt]
      have hs : column n k.val ≤ (column n (k.val + 1)).comap f := by
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨j, rfl⟩
        change f (pureGenerator n j.val k.val) ∈ column n (k.val + 1)
        rw [hcalc j]
        exact generator_mem _ _ _ (by have := j.isLt; omega)
      apply conj_restricted_of_commute
      change Commute (q (f (pureGenerator n i.val k.val)))
        (conj (q (f g.val)) (q (f (pureGenerator n i.val k.val))))
      rw [hcalc i]
      exact pureQuotient_commute n k' ⟨i.val, i.isLt.trans (Nat.lt_succ_self k.val)⟩
        ⟨f g.val, hs g.property⟩
    · by_cases hdown : l.val + 1 = k.val
      · have hg : g.val ∈ column n (l.val + 1) := by rw [hdown]; exact g.property
        have hi : i.val < l.val + 1 := by rw [hdown]; exact i.isLt
        have hn : conj s⁻¹ (⁅a, conj g.val a⁆ : PureBraid n).val ∈ imageKernel n := by
          apply conj_restricted_of_commute
          have he : a = pureGenerator n i.val (l.val + 1) := by
            change pureGenerator n i.val k.val = _
            rw [hdown]
          rw [he]
          exact quotient_lower_cross n l.val i.val (by omega) hi ⟨g.val, hg⟩
        let z : PureBraid n := ⟨s ^ 2, strandPerm_sigma_sq n l.val⟩
        obtain ⟨y, hy, he⟩ := hn
        refine ⟨conj z y, (inferInstance : (pureRestrictedKernel n).Normal).conj_mem y hy z, ?_⟩
        change conj z.val y.val = _
        change y.val = _ at he
        rw [he]
        simp only [z, pow_two, conj]
        group
      · have hlow : l.val + 1 < k.val := by omega
        let j : Fin k.val := ⟨swapIndex l.val i.val, swapIndex_lt hlow i.isLt⟩
        obtain ⟨c, hc, he⟩ := sigma_generator_action n l.val k.val i.val hk hlow i.isLt false
        have hg : f g.val ∈ column n k.val := sigma_column_stable n l.val k.val hk hlow false g.property
        apply conj_restricted_of_commute
        change Commute (q (f a)) (conj (q (f g.val)) (q (f a)))
        change f a = conj c (pureGenerator n j.val k.val) at he
        rw [he, map_conj]
        exact pureQuotient_commute_conj n k j ⟨c, hc⟩ ⟨f g.val, hg⟩

private theorem imageKernel_normal (n : ℕ) : (imageKernel n).Normal := by
  have hp (l : Fin (n - 1)) (x : PureBraid n) (hx : x ∈ pureRestrictedKernel n) :
      conjugatePure n (sigma n l.val) x ∈ pureRestrictedKernel n := by
    have hle : pureRestrictedKernel n ≤
        (pureRestrictedKernel n).comap (conjugatePure n (sigma n l.val)) :=
      Subgroup.normalClosure_le_normal fun r hr =>
        (imageKernel_mem (conjugatePure n (sigma n l.val) r)).mp
          (positive_stability n l r hr)
    exact hle hx
  have hi (l : Fin (n - 1)) (x : Braid n) (hx : x ∈ imageKernel n) :
      conj (sigma n l.val) x ∈ imageKernel n := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact (imageKernel_mem (conjugatePure n (sigma n l.val) y)).mpr (hp l y hy)
  have hj (l : Fin (n - 1)) (x : Braid n) (hx : x ∈ imageKernel n) :
      conj (sigma n l.val)⁻¹ x ∈ imageKernel n := by
    let a : PureBraid n := ⟨sigma n l.val ^ 2, strandPerm_sigma_sq n l.val⟩
    obtain ⟨y, hy, he⟩ := hi l x hx
    have h := (inferInstance : (pureRestrictedKernel n).Normal).conj_mem y hy a⁻¹
    refine ⟨conj a⁻¹ y, h, ?_⟩
    change conj (a.val⁻¹) y.val = _
    change y.val = _ at he
    rw [he]
    simp only [a, pow_two]
    unfold conj
    group
  have hgen : Subgroup.closure (Set.range (PresentedGroup.of :
      Fin (n - 1) → Braid n)) = ⊤ := PresentedGroup.closure_range_of _
  constructor
  intro x hx a
  have ha : a ∈ Subgroup.closure (Set.range (PresentedGroup.of :
      Fin (n - 1) → Braid n)) := by rw [hgen]; exact Subgroup.mem_top a
  have hall : ∀ y ∈ imageKernel n, conj a y ∈ imageKernel n ∧
      conj a⁻¹ y ∈ imageKernel n := by
    induction ha using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨l, rfl⟩ := hb
      rw [artin_of_eq]
      exact fun y hy => ⟨hi l y hy, hj l y hy⟩
    | one =>
      intro y hy
      have he : conj (1 : Braid n) y = y := by simp [conj]
      rw [inv_one, he]
      exact ⟨hy, hy⟩
    | mul b c _ _ hb hc =>
      intro y hy
      constructor
      · convert (hb _ (hc _ hy).1).1 using 1 <;> unfold conj <;> group
      · convert (hc _ (hb _ hy).2).2 using 1 <;> unfold conj <;> group
    | inv b _ hb =>
      intro y hy
      simpa using (hb y hy).symm
  exact (hall x hx).1

private theorem imageKernel_eq (n : ℕ) : imageKernel n = homotopyKernel n := by
  letI := imageKernel_normal n
  apply le_antisymm
  · have h : pureRestrictedKernel n ≤
        (homotopyKernel n).comap (PureBraid n).subtype :=
      Subgroup.normalClosure_le_normal fun r hr =>
        Subgroup.subset_normalClosure ⟨r, hr, rfl⟩
    exact Subgroup.map_le_iff_le_comap.mpr h
  · exact Subgroup.normalClosure_le_normal (by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, Subgroup.subset_normalClosure hr, rfl⟩)

private theorem pure_map_surj (n : ℕ) : Function.Surjective (pureToHomotopyPure n) := by
  intro y
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (homotopyKernel n) y.val
  have hp : strandPerm n x = 1 := by
    change homotopyStrandPerm n ((QuotientGroup.mk' _) x) = 1
    rw [hx]
    exact y.property
  exact ⟨⟨x, hp⟩, Subtype.ext hx⟩

private theorem pure_map_ker (n : ℕ) :
    pureRestrictedKernel n = (pureToHomotopyPure n).ker := by
  ext x
  rw [← imageKernel_mem x, imageKernel_eq, MonoidHom.mem_ker]
  constructor
  · intro hx
    exact Subtype.ext ((QuotientGroup.eq_one_iff x.val).mpr hx)
  · intro hx
    exact (QuotientGroup.eq_one_iff x.val).mp (congrArg Subtype.val hx)

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_181932.main := by
  intro n
  refine ⟨⟨(QuotientGroup.quotientMulEquivOfEq (pure_map_ker n)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (pure_map_surj n)), ?_⟩,
    homotopy_fp n⟩
  intro x
  change (QuotientGroup.quotientKerEquivOfSurjective _ (pure_map_surj n))
    ((QuotientGroup.quotientMulEquivOfEq (pure_map_ker n)) ↑x) = _
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

