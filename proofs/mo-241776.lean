import OMAStatements.S_mo_241776
import Mathlib

open OMA.S_mo_241776

theorem M241776inv {X : Type} (f : Equiv.Perm X) (x : X) : f⁻¹ (f x) = x := by
  rw [Equiv.Perm.inv_eq_iff_eq]

theorem M241776match {α β : Type} [DecidableEq α] (f g : α → β) : ∀ (s t : Finset α),
    s.val.map f = t.val.map g → ∃ φ : α → α, (∀ x ∈ s, φ x ∈ t) ∧ Set.InjOn φ ↑s ∧
      ∀ x ∈ s, g (φ x) = f x := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro t _; exact ⟨id, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    intro t h
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons] at h
    have hmem : f a ∈ t.val.map g := by rw [← h]; exact Multiset.mem_cons_self _ _
    obtain ⟨b, hb, hgb⟩ := Multiset.mem_map.1 hmem
    have hb' : b ∈ t := hb
    have ht : t.val = b ::ₘ (t.erase b).val := by
      rw [← Finset.insert_val_of_notMem (Finset.notMem_erase b t), Finset.insert_erase hb']
    rw [ht, Multiset.map_cons, hgb] at h
    have h2 := (Multiset.cons_inj_right _).1 h
    obtain ⟨φ, h1, hinj, hname⟩ := ih (t.erase b) h2
    refine ⟨fun x => if x = a then b else φ x, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxa : x = a
      · simp [hxa, hb']
      · simp only [hxa, if_false]
        rcases Finset.mem_insert.1 hx with h' | h'
        · exact absurd h' hxa
        · exact Finset.mem_of_mem_erase (h1 x h')
    · intro x hx y hy hxy
      simp only at hxy
      have hx' := Finset.mem_insert.1 (Finset.mem_coe.1 hx)
      have hy' := Finset.mem_insert.1 (Finset.mem_coe.1 hy)
      by_cases hxa : x = a <;> by_cases hya : y = a
      · rw [hxa, hya]
      · simp only [hxa, hya, if_true, if_false] at hxy
        have := h1 y (hy'.resolve_left hya)
        rw [← hxy] at this
        exact absurd this (Finset.notMem_erase b t)
      · simp only [hxa, hya, if_true, if_false] at hxy
        have := h1 x (hx'.resolve_left hxa)
        rw [hxy] at this
        exact absurd this (Finset.notMem_erase b t)
      · simp only [hxa, hya, if_false] at hxy
        exact hinj (hx'.resolve_left hxa) (hy'.resolve_left hya) hxy
    · intro x hx
      by_cases hxa : x = a
      · simp [hxa, hgb]
      · simp only [hxa, if_false]
        exact hname x ((Finset.mem_insert.1 hx).resolve_left hxa)

theorem M241776sel_sub {G X : Type} (rel : Table G X → Table G X → Prop) [DecidableRel rel] :
    ∀ L : List (Table G X), ∀ t ∈ select rel L, t ∈ L := by
  intro L
  induction L with
  | nil => simp [select]
  | cons a L ih =>
    intro t ht
    simp only [select] at ht
    split_ifs at ht with h
    · exact List.mem_cons_of_mem _ (ih t ht)
    · rcases List.mem_cons.1 ht with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih t h')

theorem M241776sel_pw {G X : Type} (rel : Table G X → Table G X → Prop) [DecidableRel rel] :
    ∀ L : List (Table G X), (select rel L).Pairwise (fun t u => ¬ rel t u) := by
  intro L
  induction L with
  | nil => simp [select]
  | cons a L ih =>
    simp only [select]
    split_ifs with h
    · exact ih
    · refine List.Pairwise.cons ?_ ih
      intro u hu hr
      apply h
      rw [List.any_eq_true]
      exact ⟨u, hu, by simpa using hr⟩

theorem M241776sel_cover {G X : Type} (rel : Table G X → Table G X → Prop) [DecidableRel rel] :
    ∀ L : List (Table G X), ∀ t ∈ L, ∃ u ∈ select rel L, t = u ∨ rel t u := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    intro t ht
    simp only [select]
    rcases List.mem_cons.1 ht with rfl | h'
    · split_ifs with h
      · rw [List.any_eq_true] at h
        obtain ⟨u, hu, hr⟩ := h
        exact ⟨u, hu, Or.inr (by simpa using hr)⟩
      · exact ⟨t, List.mem_cons_self, Or.inl rfl⟩
    · obtain ⟨u, hu, hr⟩ := ih t h'
      split_ifs with h
      · exact ⟨u, hu, hr⟩
      · exact ⟨u, List.mem_cons_of_mem _ hu, hr⟩

theorem M241776mul {G X J : Type} [Group G] (gens : J → G) (words : G → List J)
    (hw : ∀ g, wordValue gens (words g) = g) (t : Table G X) (he : edgeTest gens t) :
    ∀ g h, t (g * h) = t g * t h := by
  have key : ∀ l : List J, ∀ g, t (g * (l.map gens).prod) =
      t g * (l.map (fun j => t (gens j))).prod := by
    intro l
    induction l with
    | nil => intro g; simp
    | cons j l ih =>
      intro g
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, ih, he.2, mul_assoc]
  intro g h
  have hh : h = ((words h).map gens).prod := (hw h).symm
  have h1 := key (words h) g
  have h2 := key (words h) 1
  rw [one_mul, he.1, one_mul] at h2
  rw [← hh] at h1 h2
  rw [h1, h2]

theorem M241776same_profile {G X I : Type} [Group G] [Fintype X] (color : X → I)
    (a b : Table G X) (h : same color a b) : profile color a = profile color b := by
  classical
  obtain ⟨π, hc, hπ⟩ := h
  have horb : ∀ x, Set.range (fun g => b g (π x)) = π '' Set.range (fun g => a g x) := by
    intro x
    ext y
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨a g x, ⟨g, rfl⟩, hπ g x⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, (hπ g x).symm⟩
  have hparts : parts b = (parts a).image (fun O => π '' O) := by
    unfold parts
    rw [Finset.image_image]
    ext O
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨π.symm y, ?_⟩
      rw [← horb, Equiv.apply_symm_apply]
    · rintro ⟨x, rfl⟩
      exact ⟨π x, horb x⟩
  have hname : ∀ O, partName color b (π '' O) = partName color a O := by
    intro O
    ext z
    simp only [partName, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      congr 1
      · ext g; simp only [Set.mem_setOf_eq, ← hπ, π.injective.eq_iff]
      · funext g; rw [← hπ, hc]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨π x, ⟨x, hx, rfl⟩, ?_⟩
      congr 1
      · ext g; simp only [Set.mem_setOf_eq, ← hπ, π.injective.eq_iff]
      · funext g; rw [← hπ, hc]
  unfold profile
  rw [hparts, Finset.image_val_of_injOn (fun O _ O' _ h => Set.image_injective.2 π.injective h),
    Multiset.map_map]
  congr 1
  funext O
  exact (hname O).symm

theorem M241776profile_same {G X I : Type} [Group G] [Fintype X] (color : X → I)
    (a b : G →* Equiv.Perm X) (h : profile color a = profile color b) : same color a b := by
  classical
  by_cases hX : Nonempty X
  swap
  · exact ⟨1, fun x => (hX ⟨x⟩).elim, fun g x => (hX ⟨x⟩).elim⟩
  obtain ⟨φ, hφt, hφinj, hφn⟩ := M241776match (partName color a) (partName color b)
    (parts a) (parts b) h
  set orbA : X → Set X := fun x => Set.range (fun g => a g x) with horbA
  set orbB : X → Set X := fun x => Set.range (fun g => b g x) with horbB
  have memA : ∀ x, orbA x ∈ parts a := fun x => Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩
  have selfA : ∀ x, x ∈ orbA x := fun x => ⟨1, by simp⟩
  have orbA_eq : ∀ x y, y ∈ orbA x → orbA y = orbA x := by
    rintro x _ ⟨g, rfl⟩
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k * g, by simp only [map_mul, Equiv.Perm.mul_apply]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k * g⁻¹, by simp only [map_mul, Equiv.Perm.mul_apply, map_inv,
        M241776inv]⟩
  have orbB_eq : ∀ x y, y ∈ orbB x → orbB y = orbB x := by
    rintro x _ ⟨g, rfl⟩
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k * g, by simp only [map_mul, Equiv.Perm.mul_apply]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k * g⁻¹, by simp only [map_mul, Equiv.Perm.mul_apply, map_inv,
        M241776inv]⟩
  have φorb : ∀ x, ∃ z, φ (orbA x) = orbB z := by
    intro x
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (hφt _ (memA x))
    exact ⟨z, hz.symm⟩
  have ex0 : ∀ O : Set X, ∃ z : X, O.Nonempty → z ∈ O := by
    intro O
    by_cases hO : O.Nonempty
    · exact ⟨hO.some, fun _ => hO.some_mem⟩
    · exact ⟨Classical.choice hX, fun h => absurd h hO⟩
  choose x0 hx0' using ex0
  have hx0 : ∀ x, x0 (orbA x) ∈ orbA x := fun x => hx0' _ ⟨x, selfA x⟩
  have ey0 : ∀ O : Set X, ∃ y : X, O ∈ parts a → (y ∈ φ O ∧
      (∀ g, b g y = y ↔ a g (x0 O) = x0 O) ∧ ∀ g, color (b g y) = color (a g (x0 O))) := by
    intro O
    by_cases hO : O ∈ parts a
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hO
      have hin : (({g | a g (x0 (orbA x)) = x0 (orbA x)} : Set G),
          fun g => color (a g (x0 (orbA x)))) ∈ partName color a (orbA x) :=
        ⟨x0 (orbA x), hx0 x, rfl⟩
      rw [← hφn _ (memA x)] at hin
      obtain ⟨y, hy, hyz⟩ := hin
      refine ⟨y, fun _ => ⟨hy, fun g => ?_, fun g => ?_⟩⟩
      · have := congrArg Prod.fst hyz
        exact Set.ext_iff.1 this g
      · have := congrArg Prod.snd hyz
        exact congrFun this g
    · exact ⟨Classical.choice hX, fun h => absurd h hO⟩
  choose y0 hy0' using ey0
  have hy0 := fun x => hy0' (orbA x) (memA x)
  have egx : ∀ x, ∃ g, a g (x0 (orbA x)) = x := by
    intro x
    have : x ∈ orbA (x0 (orbA x)) := by rw [orbA_eq _ _ (hx0 x)]; exact selfA x
    obtain ⟨g, hg⟩ := this
    exact ⟨g, hg⟩
  choose gx hgx using egx
  have wd : ∀ x g k, a g (x0 (orbA x)) = a k (x0 (orbA x)) →
      b g (y0 (orbA x)) = b k (y0 (orbA x)) := by
    intro x g k hgk
    have e : a (k⁻¹ * g) (x0 (orbA x)) = x0 (orbA x) := by
      rw [map_mul, Equiv.Perm.mul_apply, hgk, map_inv, M241776inv]
    have e2 := ((hy0 x).2.1 _).2 e
    rw [map_mul, Equiv.Perm.mul_apply, map_inv, Equiv.Perm.inv_eq_iff_eq] at e2
    exact e2
  have wd' : ∀ x g k, b g (y0 (orbA x)) = b k (y0 (orbA x)) →
      a g (x0 (orbA x)) = a k (x0 (orbA x)) := by
    intro x g k hgk
    have e : b (k⁻¹ * g) (y0 (orbA x)) = y0 (orbA x) := by
      rw [map_mul, Equiv.Perm.mul_apply, hgk, map_inv, M241776inv]
    have e2 := ((hy0 x).2.1 _).1 e
    rw [map_mul, Equiv.Perm.mul_apply, map_inv, Equiv.Perm.inv_eq_iff_eq] at e2
    exact e2
  set f : X → X := fun x => b (gx x) (y0 (orbA x)) with hf
  have fspec : ∀ x g, a g (x0 (orbA x)) = x → f x = b g (y0 (orbA x)) :=
    fun x g hg => wd x _ _ (by rw [hgx x, hg])
  have fmem : ∀ x, f x ∈ φ (orbA x) := by
    intro x
    obtain ⟨z, hz⟩ := φorb x
    have hy := (hy0 x).1
    rw [hz] at hy ⊢
    rw [← orbB_eq _ _ hy]
    exact ⟨gx x, rfl⟩
  have finj : Function.Injective f := by
    intro x x' hxx'
    have hO : orbA x = orbA x' := by
      by_contra hne
      have hne' : φ (orbA x) ≠ φ (orbA x') := fun h => hne (hφinj (memA x) (memA x') h)
      obtain ⟨z, hz⟩ := φorb x
      obtain ⟨z', hz'⟩ := φorb x'
      have m1 := fmem x
      have m2 := fmem x'
      rw [hxx'] at m1
      rw [hz] at m1 hne'
      rw [hz'] at m2 hne'
      exact hne' ((orbB_eq _ _ m1).symm.trans (orbB_eq _ _ m2))
    have e1 : b (gx x) (y0 (orbA x')) = b (gx x') (y0 (orbA x')) := by
      have := hxx'
      simp only [hf] at this
      rw [hO] at this
      exact this
    have e2 := wd' x' _ _ e1
    have h1 := hgx x
    rw [hO] at h1
    rw [h1, hgx x'] at e2
    exact e2
  have finter : ∀ g x, f (a g x) = b g (f x) := by
    intro g x
    have hO : orbA (a g x) = orbA x := orbA_eq x _ ⟨g, rfl⟩
    have h1 := fspec (a g x) (g * gx x) (by rw [hO, map_mul, Equiv.Perm.mul_apply, hgx x])
    rw [h1, hO, map_mul, Equiv.Perm.mul_apply]
  have fcol : ∀ x, color (f x) = color x := by
    intro x
    simp only [hf]
    rw [(hy0 x).2.2, hgx x]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj), fun x => fcol x,
    fun g x => finter g x⟩

theorem OMA.solution : type_of% @OMA.S_mo_241776.main := by
  intro G X I J _ _ _ _ _ _ gens words hw color allowed
  simp only
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have ht1 := M241776sel_sub _ _ t ht
    rw [List.mem_filter] at ht1
    obtain ⟨-, hd⟩ := ht1
    have hd' := of_decide_eq_true hd
    exact ⟨MonoidHom.mk' t (M241776mul gens words hw t hd'.1), rfl, hd'.2⟩
  · refine (M241776sel_pw _ _).imp ?_
    intro t u hr hs
    exact hr (M241776same_profile color t u hs)
  · intro ρ hρ
    set t0 : Table G X := build words (fun j => ρ (gens j)) with ht0
    have ht0' : t0 = ⇑ρ := by
      funext g
      simp only [ht0, build, wordValue]
      rw [show (fun j => ρ (gens j)) = ρ ∘ gens from rfl, ← List.map_map, ← map_list_prod]
      exact congrArg ρ (hw g)
    suffices H : ∀ [inst : DecidableRel (fun a b : Table G X => profile color a = profile color b)]
        (L : List (Table G X)), (∀ t ∈ L, edgeTest gens t) → t0 ∈ L →
        ∃ u ∈ select (fun a b => profile color a = profile color b) L, same color ρ u by
      apply H
      · intro t ht
        exact (of_decide_eq_true (List.mem_filter.1 ht).2).1
      · rw [List.mem_filter]
        refine ⟨List.mem_map.2 ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩, ?_⟩
        apply decide_eq_true
        rw [ht0']
        exact ⟨⟨map_one ρ, fun g j => map_mul ρ g (gens j)⟩, hρ⟩
    intro inst L hL hin
    obtain ⟨u, hu, hr⟩ := M241776sel_cover (fun a b : Table G X => profile color a = profile color b) L t0 hin
    refine ⟨u, hu, ?_⟩
    rcases hr with h | h
    · rw [← h, ht0']
      exact ⟨1, fun x => rfl, fun g x => rfl⟩
    · have hu1 := hL u (M241776sel_sub (fun a b : Table G X => profile color a = profile color b) L u hu)
      rw [ht0'] at h
      exact M241776profile_same color ρ (MonoidHom.mk' u (M241776mul gens words hw u hu1)) h
