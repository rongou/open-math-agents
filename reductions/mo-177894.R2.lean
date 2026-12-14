import OMAStatements.S_mo_177894
import Mathlib

/-!
Every proper nontrivial module of an order-minimum tournament of positive domination number is a cyclic triangle. A minimum dominating set omits a member of each such triangle.

The two remaining questions are eventual exclusion of triangle modules and extension for prime minimum tournaments. Both are necessary.
-/

-- Credit: @Deldor14

open OMA.S_mo_177894
namespace OMA.R_mo_177894_R2

private theorem pullTournament {n m : ℕ} {edge : Fin n → Fin n → Prop}
    (ht : IsTournament edge) (f : Fin m ↪ Fin n) :
    IsTournament (fun a b => edge (f a) (f b)) :=
  ⟨fun _ => ht.1 _, fun _ _ h => ht.2 _ _ (f.injective.ne h)⟩

/-- Order minimality bounds the domination number of every smaller tournament,
even when it is not an induced subtournament. -/
theorem smaller_tournament {n k : ℕ} (hm : IsMinimumOrder (n := n) k) (hk : 0 < k) :
    ∀ m < n, ∀ e : Fin m → Fin m → Prop, IsTournament e →
      ∃ D : Finset (Fin m), D.card < k ∧ Dominates e D := by
  classical
  intro m
  induction m with
  | zero =>
    intro _ e _
    exact ⟨∅, by simpa using hk, fun v => Fin.elim0 v⟩
  | succ m ih =>
    intro hmn e ht
    let f := (Fin.last m).succAboveEmb
    obtain ⟨D, hD, hdom⟩ := ih (by omega) _ (pullTournament ht f)
    let T := insert (Fin.last m) (D.map f)
    have hT : Dominates e T := by
      intro v
      refine Fin.succAboveCases (Fin.last m) ?_ (fun i => ?_) v
      · exact Or.inl (Finset.mem_insert_self _ _)
      · rcases hdom i with hi | ⟨j,hj,hji⟩
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_map_of_mem f hi))
        · exact Or.inr ⟨f j, Finset.mem_insert_of_mem (Finset.mem_map_of_mem f hj), hji⟩
    have hc : T.card ≤ k := by
      have h := Finset.card_insert_le (Fin.last m) (D.map f)
      simp only [Finset.card_map] at h
      dsimp [T]; omega
    by_contra! h
    have hmin : ∀ X, Dominates e X → k ≤ X.card := by
      intro X hx
      by_contra! hlt
      exact h X hlt hx
    exact (Nat.not_le_of_lt hmn) (hm _ e ht ⟨⟨T, le_antisymm hc (hmin T hT), hT⟩, hmin⟩)

/-- Each deleted vertex has a private witness of size strictly below k. -/
theorem deletion_witness {n k : ℕ} {e : Fin n → Fin n → Prop} (ht : IsTournament e)
    (hg : HasDominationNumber e k) (hm : IsMinimumOrder (n := n) k) (hk : 0 < k)
    (v : Fin n) : ∃ D : Finset (Fin n), D.card < k ∧ v ∉ D ∧
      (∀ a ∈ D, ¬ e a v) ∧ (∀ x, x ≠ v → x ∈ D ∨ ∃ a ∈ D, e a x) := by
  classical
  cases n with
  | zero => exact Fin.elim0 v
  | succ n =>
    let f := v.succAboveEmb
    obtain ⟨D,hD,hd⟩ := smaller_tournament hm hk n (by omega) _ (pullTournament ht f)
    let S := D.map f
    have hc : S.card < k := by simpa [S] using hD
    have hv : v ∉ S := by
      intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
      exact Fin.succAbove_ne v i hi
    have hcov : ∀ x, x ≠ v → x ∈ S ∨ ∃ a ∈ S, e a x := by
      intro x
      refine Fin.succAboveCases v (by simp) (fun i _ => ?_) x
      rcases hd i with hi | ⟨j,hj,hji⟩
      · exact Or.inl (Finset.mem_map_of_mem f hi)
      · exact Or.inr ⟨f j, Finset.mem_map_of_mem f hj, hji⟩
    refine ⟨S,hc,hv,?_,hcov⟩
    intro a ha hav
    apply (Nat.not_le_of_lt hc) (hg.2 S ?_)
    intro x
    by_cases h : x = v
    · exact Or.inr ⟨a,ha,h ▸ hav⟩
    · exact hcov x h

/-- In a smallest tournament, every proper module of size at least two is a
cyclic triangle. A module is a set seen uniformly by each exterior vertex. -/
theorem module_triangle {n k : ℕ} {e : Fin n → Fin n → Prop} (ht : IsTournament e)
    (hg : HasDominationNumber e k) (hm : IsMinimumOrder (n := n) k) (hk : 0 < k)
    (A : Finset (Fin n)) (hsize : 2 ≤ A.card) (hproper : A ≠ Finset.univ)
    (hmod : ∀ z ∉ A, ∀ u ∈ A, ∀ v ∈ A, e z u ↔ e z v) :
    ∃ a b c, A = {a,b,c} ∧ e a b ∧ e b c ∧ e c a := by
  classical
  have out : ∀ z ∉ A, ∀ u ∈ A, ∀ v ∈ A, e u z → e v z := by
    intro z hz u hu v hv huz
    have hu' : u ≠ z := by rintro rfl; contradiction
    have hv' : v ≠ z := by rintro rfl; contradiction
    exact (ht.2 _ _ hv').2 (fun hzv => (ht.2 _ _ hu').1 huz ((hmod z hz u hu v hv).2 hzv))
  obtain ⟨a₀,ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have incoming : ∃ z ∉ A, e z a₀ := by
    by_contra! h
    obtain ⟨x,hx⟩ : ∃ x, x ∉ A := by
      by_contra! allin
      exact hproper (Finset.eq_univ_of_forall allin)
    obtain ⟨D,_,_,hmiss,hcov⟩ := deletion_witness ht hg hm hk x
    have hxa : x ≠ a₀ := by rintro rfl; contradiction
    have he : e a₀ x := (ht.2 _ _ hxa.symm).2 (h x hx)
    rcases hcov a₀ hxa.symm with hD | ⟨d,hd,hea⟩
    · exact hmiss _ hD he
    · by_cases hdA : d ∈ A
      · exact hmiss d hd (out x hx a₀ ha₀ d hdA he)
      · exact h d hdA hea
  obtain ⟨z,hz,hza⟩ := incoming
  have hzall (v) (hv : v ∈ A) := (hmod z hz a₀ ha₀ v hv).1 hza
  have witnesses : ∀ v : ↥A, ∃ a : ↥A, e v a ∧ ∀ u : ↥A, e u a → u = v := by
    intro v
    obtain ⟨D,hsmall,hnot,hmiss,hcov⟩ := deletion_witness ht hg hm hk v.val
    let B := D ∩ A
    have inside (x) (hx : x ∈ A) (hxv : x ≠ v.val) : x ∈ B ∨ ∃ d ∈ B, e d x := by
      rcases hcov x hxv with hD | ⟨d,hd,hdx⟩
      · exact Or.inl (Finset.mem_inter.mpr ⟨hD,hx⟩)
      · by_cases hdA : d ∈ A
        · exact Or.inr ⟨d,Finset.mem_inter.mpr ⟨hd,hdA⟩,hdx⟩
        · exact False.elim (hmiss _ hd ((hmod d hdA x hx v v.property).1 hdx))
    have hB : B.Nonempty := by
      obtain ⟨x,hx,hxv⟩ := Finset.exists_mem_ne (s := A) (by omega) v.val
      rcases inside x hx hxv with hxB | ⟨d,hd,_⟩
      · exact ⟨x,hxB⟩
      · exact ⟨d,hd⟩
    obtain ⟨a,ha⟩ := hB
    have haA := (Finset.mem_inter.mp ha).2
    have haD := (Finset.mem_inter.mp ha).1
    have hcB : B.card = 1 := by
      have hpos := Finset.card_pos.mpr (show B.Nonempty from ⟨a,ha⟩)
      by_contra! hn
      let S := insert z (insert a (D \ A))
      have hSdom : Dominates e S := by
        intro x
        by_cases hx : x ∈ A
        · exact Or.inr ⟨z,Finset.mem_insert_self _ _,hzall x hx⟩
        have hxv : x ≠ v.val := by rintro rfl; exact hx v.property
        rcases hcov x hxv with hxD | ⟨d,hd,hdx⟩
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxD,hx⟩)))
        · by_cases hdA : d ∈ A
          · exact Or.inr ⟨a,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),out x hx d hdA a haA hdx⟩
          · exact Or.inr ⟨d,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hd,hdA⟩)),hdx⟩
      have hlow := hg.2 S hSdom
      have h₁ := Finset.card_insert_le z (insert a (D \ A))
      have h₂ := Finset.card_insert_le a (D \ A)
      have h₃ := Finset.card_sdiff_add_card_inter D A
      change k ≤ (insert z (insert a (D \ A))).card at hlow
      change (D ∩ A).card ≠ 1 at hn
      change 0 < (D ∩ A).card at hpos
      omega
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hcB
    have hab : a = b := by simpa [hb] using ha
    subst b
    have hva : v.val ≠ a := by intro h; exact hnot (h ▸ haD)
    refine ⟨⟨a,haA⟩,(ht.2 _ _ hva).2 (hmiss a haD),?_⟩
    intro u hua
    by_contra une
    have huv : u.val ≠ v.val := fun h => une (Subtype.ext h)
    rcases inside u u.property huv with huB | ⟨d,hd,hdu⟩
    · have h : u.val = a := by simpa [hb] using huB
      exact ht.1 a (h ▸ hua)
    · have h : d = a := by simpa [hb] using hd
      subst d
      have hne : u.val ≠ a := by rintro heq; exact ht.1 a (heq ▸ hua)
      exact (ht.2 _ _ hne).1 hua hdu
  choose f hf hunique using witnesses
  have hinj : Function.Injective f := by
    intro x y heq
    apply hunique y x
    rw [← heq]
    exact hf x
  have hsur := Finite.surjective_of_injective hinj
  have uniqueOut (x y : ↥A) (hxy : e x y) : y = f x := by
    obtain ⟨u,rfl⟩ := hsur y
    exact congrArg f (hunique u x hxy).symm
  let a : ↥A := ⟨a₀,ha₀⟩
  let b := f a
  let c := f b
  have hab : e a.val b.val := hf a
  have hbc : e b.val c.val := hf b
  have hab' : a.val ≠ b.val := by intro h; exact ht.1 _ (h ▸ hab)
  have hca' : c.val ≠ a.val := by
    intro h
    exact (ht.2 _ _ hab').1 hab (h ▸ hbc)
  have hcb' : c ≠ b := by intro h; exact ht.1 _ (h ▸ hbc)
  have hca : e c.val a.val := (ht.2 _ _ hca').2 (fun hac => hcb' (uniqueOut a c hac))
  refine ⟨a.val,b.val,c.val,?_,hab,hbc,hca⟩
  ext x
  constructor
  · intro hx
    let u : ↥A := ⟨x,hx⟩
    by_cases h : x = a.val
    · simp [h]
    · by_cases hua : e u.val a.val
      · have heq : u = c := by
          obtain ⟨p,hp⟩ := hsur a
          apply (hunique p u (hp ▸ hua)).trans
          exact (hunique p c (hp ▸ hca)).symm
        simp [show x = c.val from congrArg Subtype.val heq]
      · have hbu := uniqueOut a u ((ht.2 _ _ (Ne.symm h)).2 hua)
        simp [show x = b.val from congrArg Subtype.val hbu]
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact a.property
    · exact b.property
    · exact c.property

/-- Exclude a proper cyclic triangle module at sufficiently high domination
number and order. -/
def H1 : Prop :=
  ∃ K N : ℕ, ∀ k n : ℕ, K ≤ k → N ≤ n → ∀ e : Fin n → Fin n → Prop,
    IsTournament e → HasDominationNumber e k → IsMinimumOrder (n := n) k →
    ∀ A : Finset (Fin n), A ≠ Finset.univ →
    (∀ z ∉ A, ∀ u ∈ A, ∀ v ∈ A, e z u ↔ e z v) →
    ¬ ∃ a b c, A = {a,b,c} ∧ e a b ∧ e b c ∧ e c a

/-- Uniform extension restricted to prime tournaments. -/
def H2 : Prop :=
  ∃ c N : ℕ, ∀ (k n : ℕ) (e : Fin n → Fin n → Prop), c ≤ k → N ≤ n →
    IsTournament e → HasDominationNumber e k → IsMinimumOrder (n := n) k →
    (∀ A : Finset (Fin n), 2 ≤ A.card → A ≠ Finset.univ →
      ¬ (∀ z ∉ A, ∀ u ∈ A, ∀ v ∈ A, e z u ↔ e z v)) →
    ∀ U : Finset (Fin n), U.card = k-c →
      ∃ W : Finset (Fin n), Disjoint U W ∧ W.card = c ∧ Dominates e (U ∪ W)

/-- All three members of a cyclic triangle module cannot lie in a minimum
dominating set: one member may be deleted. Thus H1 is also necessary. -/
theorem triangle_obstruction {n k : ℕ} {e : Fin n → Fin n → Prop}
    (ht : IsTournament e) (hg : HasDominationNumber e k)
    (a b c : Fin n) (hab : e a b) (hbc : e b c) (hca : e c a)
    (hmod : ∀ z ∉ ({a,b,c} : Finset _), ∀ u ∈ ({a,b,c} : Finset _),
      ∀ v ∈ ({a,b,c} : Finset _), e z u ↔ e z v)
    (D : Finset (Fin n)) (hc : D.card = k) (hdom : Dominates e D) :
    ¬ ({a,b,c} : Finset _) ⊆ D := by
  classical
  intro sub
  have ab : a ≠ b := by rintro rfl; exact ht.1 _ hab
  have ac : a ≠ c := by rintro rfl; exact ht.1 _ hca
  have ha : a ∈ D := sub (by simp)
  have hb : b ∈ D.erase a := Finset.mem_erase.mpr ⟨Ne.symm ab,sub (by simp)⟩
  have hc' : c ∈ D.erase a := Finset.mem_erase.mpr ⟨Ne.symm ac,sub (by simp)⟩
  have hSm : Dominates e (D.erase a) := by
    intro x
    by_cases hxa : x = a
    · exact Or.inr ⟨c,hc',hxa ▸ hca⟩
    by_cases hxb : x = b
    · exact Or.inl (hxb ▸ hb)
    by_cases hxc : x = c
    · exact Or.inl (hxc ▸ hc')
    rcases hdom x with hx | ⟨t,htD,htx⟩
    · exact Or.inl (Finset.mem_erase.mpr ⟨hxa,hx⟩)
    · by_cases hta : t = a
      · subst t
        have hxo : x ∉ ({a,b,c} : Finset _) := by simp [hxa,hxb,hxc]
        exact Or.inr ⟨b,hb,(ht.2 b x (Ne.symm hxb)).2 (fun hxb' =>
          (ht.2 a x (Ne.symm hxa)).1 htx ((hmod x hxo b (by simp) a (by simp)).1 hxb'))⟩
      · exact Or.inr ⟨t, Finset.mem_erase.mpr ⟨hta,htD⟩,htx⟩
  have hlow := hg.2 _ hSm
  rw [Finset.card_erase_of_mem ha, hc] at hlow
  have hpos := Finset.card_pos.mpr (show D.Nonempty from ⟨a,ha⟩)
  omega

theorem exclusion_necessary (h : type_of% @OMA.S_mo_177894.main) : H1 := by
  classical
  obtain ⟨c,N,extension⟩ := h
  refine ⟨c+3,N,?_⟩
  intro k n hk hn e ht hg hm A _ hmod htri
  obtain ⟨a,b,d,rfl,hab,hbd,hda⟩ := htri
  obtain ⟨D,hD,_⟩ := hg.1
  have hkn := Finset.card_le_univ D
  simp only [Fintype.card_fin] at hkn
  let A : Finset (Fin n) := {a,b,d}
  have hAs : A.card ≤ 3 := by
    have h₁ := Finset.card_insert_le a ({b,d} : Finset _)
    have h₂ := Finset.card_insert_le b ({d} : Finset _)
    simp only [Finset.card_singleton] at h₂
    dsimp [A]; omega
  obtain ⟨U,hAU,_,hU⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A)
    (by omega : A.card ≤ k-c) (by simp; omega)
  obtain ⟨W,disj,hW,hd⟩ := extension k n e (by omega) hn ht hg hm U hU
  have hcard : (U ∪ W).card = k := by rw [Finset.card_union_of_disjoint disj,hU,hW]; omega
  exact triangle_obstruction ht hg a b d hab hbd hda hmod _ hcard hd
    (hAU.trans Finset.subset_union_left)

theorem main : H1 → H2 → type_of% @OMA.S_mo_177894.main := by
  classical
  rintro ⟨K,N₁,hex⟩ ⟨c,N₂,hext⟩
  let C := max (max K c) 1
  refine ⟨C,max N₁ N₂,?_⟩
  intro k n e hk hn ht hg hm U hU
  have ck : c ≤ C := le_trans (le_max_right K c) (le_max_left _ _)
  have kK : K ≤ k := le_trans (le_trans (le_max_left K c) (le_max_left _ _)) hk
  have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ 1) hk)
  have prime : ∀ A : Finset (Fin n), 2 ≤ A.card → A ≠ Finset.univ →
      ¬ (∀ z ∉ A, ∀ u ∈ A, ∀ v ∈ A, e z u ↔ e z v) := by
    intro A hs hp homog
    exact hex k n kK (le_trans (le_max_left _ _) hn) e ht hg hm A hp homog
      (module_triangle ht hg hm hkpos A hs hp homog)
  obtain ⟨D,hD,_⟩ := hg.1
  have hkn := Finset.card_le_univ D
  simp only [Fintype.card_fin] at hkn
  obtain ⟨S,hUS,_,hS⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ U)
    (by omega : U.card ≤ k-c) (by simp; omega)
  obtain ⟨W,hSW,hW,hd⟩ := hext k n e (le_trans ck hk) (le_trans (le_max_right _ _) hn)
    ht hg hm prime S hS
  have htotal : (S ∪ W).card = k := by rw [Finset.card_union_of_disjoint hSW,hS,hW]; omega
  have hcover : U ⊆ S ∪ W := hUS.trans Finset.subset_union_left
  refine ⟨(S ∪ W) \ U, Finset.disjoint_sdiff, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hcover,htotal,hU]; omega
  · rwa [Finset.union_sdiff_of_subset hcover]

end OMA.R_mo_177894_R2
