import OMAStatements.S_mo_466960
import Mathlib.GroupTheory.FreeGroup.Reduce

namespace OMA.P_mo_466960

open OMA.S_mo_466960

section FreeGroupHelpers

private lemma toWord_length_mul_le {α : Type*} [DecidableEq α] (x y : FreeGroup α) :
    (x * y).toWord.length ≤ x.toWord.length + y.toWord.length := by
  exact FreeGroup.norm_mul_le x y

private lemma toWord_length_of {α : Type*} [DecidableEq α] (a : α) :
    (FreeGroup.of a).toWord.length = 1 := by
  simp [FreeGroup.toWord_of]

private lemma toWord_length_inv {α : Type*} [DecidableEq α] (x : FreeGroup α) :
    (x⁻¹).toWord.length = x.toWord.length := by
  rw [FreeGroup.toWord_inv]
  simp

private lemma freeGroup_exists_rep {α : Type*} (z : FreeGroup α) :
    ∃ L, z = FreeGroup.mk L :=
  ⟨_, (Quot.exists_rep z).choose_spec.symm⟩

private lemma isWalk_map {Γ V : Type*} [Group Γ] [MulAction Γ V]
    {E : V → V → Prop} (heq : ∀ (g : Γ) (x y : V), E x y → E (g • x) (g • y))
    (g : Γ) : ∀ (w : List V), IsWalk E w → IsWalk E (w.map (g • ·))
  | [], hw => False.elim hw
  | [_], _ => trivial
  | x :: y :: rest, hw => ⟨heq g x y hw.1, isWalk_map heq g (y :: rest) hw.2⟩

private lemma getLast?_map {α β : Type*} (f : α → β) :
    ∀ (l : List α) (a : α), l.getLast? = some a → (l.map f).getLast? = some (f a)
  | [], _, h => by simp at h
  | [x], a, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h; simp
  | x :: y :: rest, a, h => by
    have h' : (y :: rest).getLast? = some a := by simpa [List.getLast?_cons_cons] using h
    simpa [List.getLast?_cons_cons] using getLast?_map f (y :: rest) a h'

private lemma isWalk_append_left {V : Type*} {E : V → V → Prop} :
    ∀ (w1 : List V) (z : V) (w2 : List V),
      IsWalk E (w1 ++ [z] ++ w2) → IsWalk E (w1 ++ [z])
  | [], _, _, _ => trivial
  | [_], _, _, hw => ⟨hw.1, trivial⟩
  | _ :: b :: t', z, w2, hw => ⟨hw.1, isWalk_append_left (b :: t') z w2 hw.2⟩

private lemma isWalk_append_right {V : Type*} {E : V → V → Prop} :
    ∀ (w1 : List V) (z : V) (w2 : List V),
      IsWalk E (w1 ++ [z] ++ w2) → IsWalk E (z :: w2)
  | [], _, _, hw => hw
  | [_], _, _, hw => hw.2
  | _ :: b :: t', z, w2, hw => isWalk_append_right (b :: t') z w2 hw.2

private lemma isWalk_splice {V : Type*} {E : V → V → Prop} :
    ∀ (w1 : List V) (z : V) (w2 : List V),
      IsWalk E (w1 ++ [z]) → IsWalk E (z :: w2) → IsWalk E (w1 ++ [z] ++ w2)
  | [], _, _, _, hw2 => hw2
  | [_], _, _, hw1, hw2 => ⟨hw1.1, hw2⟩
  | _ :: b :: t', z, w2, hw1, hw2 => ⟨hw1.1, isWalk_splice (b :: t') z w2 hw1.2 hw2⟩

private lemma isWalk_append_tail {V : Type*} {E : V → V → Prop} :
    ∀ (l : List V) (y : V) (post : List V),
      IsWalk E l → l.getLast? = some y → IsWalk E (y :: post) → IsWalk E (l ++ post)
  | [], _, _, hw, _, _ => False.elim hw
  | [a], y, post, _, hlast, hR => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast; exact hR
  | a :: b :: t, y, post, hw, hlast, hR => by
    have hlast' : (b :: t).getLast? = some y := by
      simpa [List.getLast?_cons_cons] using hlast
    exact ⟨hw.1, isWalk_append_tail (b :: t) y post hw.2 hlast' hR⟩

private lemma isWalk_replace_ins_aux {V : Type*} {E : V → V → Prop}
    (m : List V) (x : V) (post : List V)
    (hmid : IsWalk E (x :: m)) (hlast : (x :: m).getLast? = some x) (hR : IsWalk E (x :: post)) :
    IsWalk E ((x :: m) ++ post) :=
  isWalk_append_tail (x :: m) x post hmid hlast hR

private lemma isWalk_replace_ins {V : Type*} {E : V → V → Prop}
    (pre mid post : List V) (x : V)
    (hw : IsWalk E (pre ++ [x] ++ post))
    (hmid : IsWalk E (x :: mid)) (hlast : (x :: mid).getLast? = some x) :
    IsWalk E (pre ++ (x :: mid) ++ post) := by
  have hL := isWalk_append_left pre x post hw
  have hR := isWalk_append_right pre x post hw
  have hmidR := isWalk_replace_ins_aux mid x post hmid hlast hR
  cases mid with
  | nil => exact hw
  | cons b m' =>
    have hfull : IsWalk E (pre ++ [x] ++ ((b :: m') ++ post)) :=
      isWalk_splice pre x ((b :: m') ++ post) hL hmidR
    simpa [List.append_assoc] using hfull

private lemma isWalk_drop_prefix_tail {V : Type*} {E : V → V → Prop} :
    ∀ (l : List V) (y : V) (post : List V),
      IsWalk E (l ++ post) → l.getLast? = some y → IsWalk E (y :: post)
  | [], _, _, _, hlast => by simp at hlast
  | [a], y, post, hw, hlast => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast; exact hw
  | _ :: b :: t, y, post, hw, hlast => by
    have hlast' : (b :: t).getLast? = some y := by
      simpa [List.getLast?_cons_cons] using hlast
    exact isWalk_drop_prefix_tail (b :: t) y post hw.2 hlast'

private lemma isWalk_replace_del_aux {V : Type*} {E : V → V → Prop}
    (m : List V) (x : V) (post : List V)
    (hw : IsWalk E ((x :: m) ++ post)) (hlast : (x :: m).getLast? = some x) :
    IsWalk E (x :: post) :=
  isWalk_drop_prefix_tail (x :: m) x post hw hlast

private lemma isWalk_replace_del {V : Type*} {E : V → V → Prop}
    (pre mid post : List V) (x : V)
    (hw : IsWalk E (pre ++ (x :: mid) ++ post)) (hlast : (x :: mid).getLast? = some x) :
    IsWalk E (pre ++ [x] ++ post) := by
  cases mid with
  | nil => exact hw
  | cons b m' =>
    have hw' : IsWalk E (pre ++ [x] ++ ((b :: m') ++ post)) := by
      simpa [List.append_assoc] using hw
    have hL := isWalk_append_left pre x ((b :: m') ++ post) hw'
    have hmidR := isWalk_append_right pre x ((b :: m') ++ post) hw'
    have hR := isWalk_replace_del_aux (b :: m') x post hmidR hlast
    exact isWalk_splice pre x post hL hR

private lemma isWalk_of_walkStep {Γ V : Type*} [Group Γ] [MulAction Γ V]
    {E : V → V → Prop} (heq : ∀ (g : Γ) (x y : V), E x y → E (g • x) (g • y))
    {L : Nat} {w1 w2 : List V} (hstep : WalkStep (Γ := Γ) E L w1 w2)
    (hw1 : IsWalk E w1) : IsWalk E w2 := by
  cases hstep with
  | backtrack_ins pre post x y hxy hyx =>
    exact isWalk_replace_ins pre [y, x] post x hw1 ⟨hxy, hyx, trivial⟩ rfl
  | backtrack_del pre post x y =>
    exact isWalk_replace_del pre [y, x] post x hw1 rfl
  | loop_ins pre post g x loop hloop _ hhead hlast =>
    cases loop with
    | nil => simp at hhead
    | cons x0 m =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hm_walk : IsWalk E (g • x0 :: m.map (g • ·)) :=
        isWalk_map heq g (x0 :: m) hloop
      have hm_last : (g • x0 :: m.map (g • ·)).getLast? = some (g • x0) :=
        getLast?_map (g • ·) (x0 :: m) x0 hlast
      simpa [List.map_cons] using
        isWalk_replace_ins pre (m.map (g • ·)) post (g • x0) hw1 hm_walk hm_last
  | loop_del pre post g x loop _ _ hhead hlast =>
    cases loop with
    | nil => simp at hhead
    | cons x0 m =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hm_last : (g • x0 :: m.map (g • ·)).getLast? = some (g • x0) :=
        getLast?_map (g • ·) (x0 :: m) x0 hlast
      exact isWalk_replace_del pre (m.map (g • ·)) post (g • x0)
        (by simpa [List.map_cons] using hw1) hm_last

end FreeGroupHelpers

section Part1Geometric

private def walkWord {V S : Type*} {E : V → V → Prop}
    (edgeLabel : ∀ x y : V, E x y → S) :
    (w : List V) → IsWalk E w → FreeGroup S
  | [], hw => False.elim hw
  | [_], _ => 1
  | x :: y :: rest, hw =>
    FreeGroup.of (edgeLabel x y hw.1) * walkWord edgeLabel (y :: rest) hw.2

private lemma walkWord_len {V S : Type*} [DecidableEq S] {E : V → V → Prop}
    (edgeLabel : ∀ x y : V, E x y → S) :
    ∀ (w : List V) (hw : IsWalk E w),
      (walkWord edgeLabel w hw).toWord.length ≤ w.length
  | [], hw => False.elim hw
  | [_], _ => by simp [walkWord, FreeGroup.toWord_one]
  | a :: b :: rest, hw => by
    simp only [walkWord]
    calc
      (FreeGroup.of (edgeLabel a b hw.1) * walkWord edgeLabel (b :: rest) hw.2).toWord.length
        ≤ (FreeGroup.of (edgeLabel a b hw.1)).toWord.length +
          (walkWord edgeLabel (b :: rest) hw.2).toWord.length := toWord_length_mul_le _ _
      _ ≤ 1 + (b :: rest).length := by
        rw [toWord_length_of]
        exact Nat.add_le_add_left (walkWord_len edgeLabel (b :: rest) hw.2) 1
      _ = (a :: b :: rest).length := by simp; omega

private lemma walkWord_append {V S : Type*} {E : V → V → Prop}
    (edgeLabel : ∀ x y : V, E x y → S) :
    ∀ (w1 : List V) (z : V) (w2 : List V)
      (hw1 : IsWalk E (w1 ++ [z])) (hw2 : IsWalk E (z :: w2))
      (hw12 : IsWalk E (w1 ++ [z] ++ w2)),
      walkWord edgeLabel (w1 ++ [z] ++ w2) hw12 =
        walkWord edgeLabel (w1 ++ [z]) hw1 * walkWord edgeLabel (z :: w2) hw2
  | [], z, w2, hw1, hw2, hw12 => by simp [walkWord]
  | [_], z, w2, hw1, hw2, hw12 => rfl
  | a :: b :: t', z, w2, hw1, hw2, hw12 => by
    simp only [List.cons_append, walkWord] at hw1 hw12 ⊢
    have ih := walkWord_append edgeLabel (b :: t') z w2 hw1.2 hw2 hw12.2
    change FreeGroup.of (edgeLabel a b hw12.1) * walkWord edgeLabel ((b :: t') ++ [z] ++ w2) hw12.2 =
      FreeGroup.of (edgeLabel a b hw1.1) * walkWord edgeLabel ((b :: t') ++ [z]) hw1.2 *
        walkWord edgeLabel (z :: w2) hw2
    rw [ih, mul_assoc]

private lemma walkWord_mid_post {V S : Type*} {E : V → V → Prop}
    (edgeLabel : ∀ x y : V, E x y → S) :
    ∀ (m : List V) (x y : V) (post : List V)
      (hmid : IsWalk E (x :: m)) (_hml : (x :: m).getLast? = some y)
      (hw : IsWalk E ((x :: m) ++ post)),
      ∃ (p2 : IsWalk E (y :: post)),
        walkWord edgeLabel ((x :: m) ++ post) hw =
          walkWord edgeLabel (x :: m) hmid * walkWord edgeLabel (y :: post) p2
  | [], x, y, post, hmid, hml, hw => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hml
    subst hml; exact ⟨hw, by simp [walkWord]⟩
  | b :: m', x, y, post, hmid, hml, hw => by
    have hlast : (b :: m').getLast? = some y := by simpa [List.getLast?_cons_cons] using hml
    rcases walkWord_mid_post edgeLabel m' b y post hmid.2 hlast hw.2 with ⟨p2, hp2⟩
    refine ⟨p2, ?_⟩
    simp only [List.cons_append, walkWord]
    change FreeGroup.of (edgeLabel x b hmid.1) * walkWord edgeLabel (b :: m' ++ post) hw.2 =
      FreeGroup.of (edgeLabel x b hmid.1) * walkWord edgeLabel (b :: m') hmid.2 *
        walkWord edgeLabel (y :: post) p2
    rw [hp2, mul_assoc]

private lemma list_bounded_finite {α : Type*} [Finite α] (B : Nat) :
    Set.Finite {l : List α | l.length ≤ B} := by
  induction B with
  | zero =>
    have hsub : {l : List α | l.length ≤ 0} = {[]} := by ext l; simp
    rw [hsub]; exact Set.finite_singleton []
  | succ k ih =>
    have hsub : {l : List α | l.length ≤ k + 1} ⊆
        insert [] (Set.image2 (· :: ·) Set.univ {l : List α | l.length ≤ k}) := by
      intro l hl
      cases l with
      | nil => exact Set.mem_insert _ _
      | cons a t =>
        apply Set.mem_insert_of_mem
        exact ⟨a, Set.mem_univ a, t, Nat.le_of_succ_le_succ hl, rfl⟩
    exact ((Set.finite_univ.image2 (· :: ·) ih).insert []).subset hsub

private lemma part1_geometric (Γ V : Type) [Group Γ] [MulAction Γ V]
    (E : V → V → Prop) (act : GeometricAction Γ V E) :
    Group.IsFinitelyPresented Γ := by
  classical
  let F := act.fundDomain
  have : Finite F := act.fundDomain_finite.to_subtype
  obtain ⟨v0, hv0⟩ := act.fundDomain_nonempty
  have hstab_all : ∀ w ∈ F, Finite {g : Γ // g • w = w} := act.stab_finite
  let S : Set Γ := {g : Γ | ∃ u ∈ F, ∃ w ∈ F, g • w = u ∨ E u (g • w)}
  have hS_fin : S.Finite := by
    have h1 : (⋃ u ∈ F, ⋃ w ∈ F, {g : Γ | g • w = u}).Finite := by
      refine act.fundDomain_finite.biUnion (fun u _ => act.fundDomain_finite.biUnion (fun w hw => ?_))
      by_cases hne : ({g : Γ | g • w = u} : Set Γ).Nonempty
      · rcases hne with ⟨g0, hg0⟩
        have := hstab_all w hw
        have hsub : {g : Γ | g • w = u} ⊆ Set.range (fun s : {g : Γ // g • w = w} => g0 * s.1) := by
          intro g hg
          refine ⟨⟨g0⁻¹ * g, ?_⟩, by simp⟩
          rw [mul_smul, hg, ← hg0, inv_smul_smul]
        exact (Set.finite_range _).subset hsub
      · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact Set.finite_empty
    have h2 : (⋃ u ∈ F, ⋃ w ∈ F, {g : Γ | E u (g • w)}).Finite := by
      refine act.fundDomain_finite.biUnion (fun u hu => act.fundDomain_finite.biUnion (fun w hw => ?_))
      have hnb : Set.Finite {y : V | E u y} := act.locally_finite u hu
      have hsub : {g : Γ | E u (g • w)} ⊆ ⋃ y ∈ {y : V | E u y}, {g : Γ | g • w = y} := by
        intro g hg; exact Set.mem_biUnion hg rfl
      refine (hnb.biUnion (fun y _ => ?_)).subset hsub
      by_cases hne : ({g : Γ | g • w = y} : Set Γ).Nonempty
      · rcases hne with ⟨g0, hg0⟩
        have := hstab_all w hw
        have hsub' : {g : Γ | g • w = y} ⊆ Set.range (fun s : {g : Γ // g • w = w} => g0 * s.1) := by
          intro g hg
          refine ⟨⟨g0⁻¹ * g, ?_⟩, by simp⟩
          rw [mul_smul, hg, ← hg0, inv_smul_smul]
        exact (Set.finite_range _).subset hsub'
      · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact Set.finite_empty
    have hS_sub : S ⊆ (⋃ u ∈ F, ⋃ w ∈ F, {g : Γ | g • w = u}) ∪
        (⋃ u ∈ F, ⋃ w ∈ F, {g : Γ | E u (g • w)}) := by
      rintro g ⟨u, hu, w, hw, h | h⟩
      · exact Or.inl (Set.mem_biUnion hu (Set.mem_biUnion hw h))
      · exact Or.inr (Set.mem_biUnion hu (Set.mem_biUnion hw h))
    exact (h1.union h2).subset hS_sub
  have : Finite S := hS_fin.to_subtype
  have hS_one : (1 : Γ) ∈ S := ⟨v0, hv0, v0, hv0, Or.inl (one_smul _ _)⟩
  have hS_inv : ∀ g ∈ S, g⁻¹ ∈ S := by
    rintro g ⟨u, hu, w, hw, h | h⟩
    · refine ⟨w, hw, u, hu, Or.inl ?_⟩
      rw [inv_smul_eq_iff, h]
    · refine ⟨w, hw, u, hu, Or.inr ?_⟩
      have he := act.edge_equivariant g⁻¹ _ _ h
      rw [inv_smul_smul] at he
      exact act.edge_symm _ _ he
  have hrep_ex : ∀ x : V, ∃ p : F × Γ, p.2 • p.1.1 = x := by
    intro x
    rcases act.fundDomain_covers x with ⟨g, u, hu, hgu⟩
    exact ⟨⟨⟨u, hu⟩, g⟩, hgu⟩
  let rep : V → F × Γ := fun x =>
    if x = v0 then ⟨⟨v0, hv0⟩, 1⟩
    else if h : ∃ g : Γ, g • v0 = x then ⟨⟨v0, hv0⟩, Classical.choose h⟩
    else Classical.choose (hrep_ex x)
  have hrep_spec : ∀ x : V, (rep x).2 • (rep x).1.1 = x := by
    intro x
    dsimp [rep]
    split
    · subst_vars; simp
    · split
      · exact Classical.choose_spec ‹∃ g : Γ, g • v0 = x›
      · exact Classical.choose_spec (hrep_ex x)
  have hrep_v0 : rep v0 = ⟨⟨v0, hv0⟩, 1⟩ := if_pos rfl
  have hrep_orbit : ∀ g : Γ, (rep (g • v0)).1.1 = v0 := by
    intro g
    dsimp [rep]
    split
    · rfl
    · split
      · rfl
      · exact False.elim (‹¬∃ g' : Γ, g' • v0 = g • v0› ⟨g, rfl⟩)
  let edgeLabel : ∀ x y : V, E x y → S := fun x y hxy =>
    ⟨(rep x).2⁻¹ * (rep y).2, ⟨(rep x).1.1, (rep x).1.2, (rep y).1.1, (rep y).1.2,
      Or.inr (by
        have he : E ((rep x).2 • (rep x).1.1) ((rep y).2 • (rep y).1.1) := by
          rw [hrep_spec x, hrep_spec y]; exact hxy
        have he' := act.edge_equivariant ((rep x).2⁻¹) _ _ he
        rw [inv_smul_smul, ← mul_smul] at he'
        exact he')⟩⟩
  let φ : FreeGroup S →* Γ := FreeGroup.lift (fun s => s.1)
  have hwalkWord_eval : ∀ (w : List V) (hw : IsWalk E w) (x y : V),
      w.head? = some x → w.getLast? = some y →
      φ (walkWord edgeLabel w hw) = (rep x).2⁻¹ * (rep y).2 := by
    intro w
    induction w with
    | nil => intro hw; exact False.elim hw
    | cons a t ih =>
      cases t with
      | nil =>
        intro hw x y hx hy
        simp only [List.head?_cons, Option.some.injEq] at hx
        simp only [List.getLast?_singleton, Option.some.injEq] at hy
        subst hx; subst hy; simp [walkWord]
      | cons b rest =>
        intro hw x y hx hy
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        have hlast : (b :: rest).getLast? = some y := by
          simpa [List.getLast?_cons_cons] using hy
        have ihb := ih hw.2 b y rfl hlast
        simp only [walkWord, map_mul, φ, FreeGroup.lift_apply_of]
        dsimp [edgeLabel]
        rw [ihb, mul_assoc, mul_inv_cancel_left]
  have hφ_surj : Function.Surjective φ := by
    intro g
    rcases act.connected v0 (g • v0) with ⟨w, hw, hhead, hlast⟩
    have hev := hwalkWord_eval w hw v0 (g • v0) hhead hlast
    have hstab_g : (rep (g • v0)).2⁻¹ * g ∈ S := by
      refine ⟨(rep (g • v0)).1.1, (rep (g • v0)).1.2, v0, hv0, Or.inl ?_⟩
      rw [mul_smul, inv_smul_eq_iff, hrep_spec (g • v0)]
    refine ⟨walkWord edgeLabel w hw * FreeGroup.of ⟨(rep (g • v0)).2⁻¹ * g, hstab_g⟩, ?_⟩
    simp only [map_mul, hev, hrep_v0, inv_one, one_mul, φ, FreeGroup.lift_apply_of]
    simp
  have h_gen_walk : ∀ s : S, ∃ w : List V, IsWalk E w ∧ w.head? = some v0 ∧
      w.getLast? = some (s.1 • v0) :=
    fun s => act.connected v0 (s.1 • v0)
  let genWalk : S → List V := fun s => Classical.choose (h_gen_walk s)
  have hgenWalk_is : ∀ s : S, IsWalk E (genWalk s) :=
    fun s => (Classical.choose_spec (h_gen_walk s)).1
  have hgenWalk_head : ∀ s : S, (genWalk s).head? = some v0 :=
    fun s => (Classical.choose_spec (h_gen_walk s)).2.1
  have hgenWalk_last : ∀ s : S, (genWalk s).getLast? = some (s.1 • v0) :=
    fun s => (Classical.choose_spec (h_gen_walk s)).2.2
  have hgenWalk_len_ex : ∃ M : Nat, ∀ s : S, (genWalk s).length ≤ M := by
    let : Fintype S := Fintype.ofFinite S
    refine ⟨Finset.sup Finset.univ (fun s => (genWalk s).length), fun s => ?_⟩
    exact Finset.le_sup (f := fun s => (genWalk s).length) (Finset.mem_univ s)
  rcases hgenWalk_len_ex with ⟨M, hM⟩
  let B : Nat := max (M + 4) (max (act.loopBound + 1) 3)
  let R_rel : Set (FreeGroup S) := {r : FreeGroup S | r.toWord.length ≤ B ∧ φ r = 1}
  have hR_fin : R_rel.Finite := by
    have hfin_list : Set.Finite {l : List (S × Bool) | l.length ≤ B} := list_bounded_finite B
    have hsub : FreeGroup.toWord '' R_rel ⊆ {l : List (S × Bool) | l.length ≤ B} := by
      rintro _ ⟨r, hr, rfl⟩; exact hr.1
    exact Set.Finite.of_finite_image (hfin_list.subset hsub) FreeGroup.toWord_injective.injOn
  let K : Subgroup (FreeGroup S) := Subgroup.normalClosure R_rel
  have hmemK_of_len : ∀ r : FreeGroup S, r.toWord.length ≤ B → φ r = 1 → r ∈ K :=
    fun r hlen hφr => Subgroup.subset_normalClosure ⟨hlen, hφr⟩
  have hstep_quot : ∀ w1 w2 : List V, WalkStep (Γ := Γ) E act.loopBound w1 w2 →
      ∀ (hw1 : IsWalk E w1) (hw2 : IsWalk E w2),
      (QuotientGroup.mk (walkWord edgeLabel w1 hw1) : FreeGroup S ⧸ K) =
        QuotientGroup.mk (walkWord edgeLabel w2 hw2) := by
    intro w1 w2 hstep hw1 hw2
    cases hstep with
    | backtrack_ins pre post x y hxy hyx =>
      have hw1L := isWalk_append_left pre x post hw1
      have hw1R := isWalk_append_right pre x post hw1
      have h1 : walkWord edgeLabel (pre ++ [x] ++ post) hw1 =
          walkWord edgeLabel (pre ++ [x]) hw1L * walkWord edgeLabel (x :: post) hw1R :=
        walkWord_append edgeLabel pre x post hw1L hw1R hw1
      have hmid : IsWalk E [x, y, x] := ⟨hxy, hyx, trivial⟩
      have hmid_app : IsWalk E ((x :: [y, x]) ++ post) := by
        simpa using isWalk_append_right pre x ([y, x] ++ post) (by simpa using hw2)
      rcases walkWord_mid_post edgeLabel [y, x] x x post hmid rfl hmid_app with ⟨p2, hp2⟩
      have h2' : walkWord edgeLabel (pre ++ [x, y, x] ++ post) hw2 =
          walkWord edgeLabel (pre ++ [x]) hw1L * walkWord edgeLabel (x :: [y, x] ++ post) hmid_app := by
        have := walkWord_append edgeLabel pre x ([y, x] ++ post) hw1L hmid_app (by simpa using hw2)
        simpa using this
      rw [h1, h2', hp2]
      have hp2_eq : p2 = hw1R := rfl
      rw [hp2_eq]
      have hbt_mem : walkWord edgeLabel [x, y, x] hmid ∈ K := by
        apply hmemK_of_len
        · exact (walkWord_len edgeLabel [x, y, x] hmid).trans (by simp [B])
        · simpa using hwalkWord_eval [x, y, x] hmid x x rfl rfl
      have hq1 : (QuotientGroup.mk (walkWord edgeLabel [x, y, x] hmid) : FreeGroup S ⧸ K) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hbt_mem
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hq1, one_mul]
    | backtrack_del pre post x y =>
      have hw2L := isWalk_append_left pre x post hw2
      have hw2R := isWalk_append_right pre x post hw2
      have h2 : walkWord edgeLabel (pre ++ [x] ++ post) hw2 =
          walkWord edgeLabel (pre ++ [x]) hw2L * walkWord edgeLabel (x :: post) hw2R :=
        walkWord_append edgeLabel pre x post hw2L hw2R hw2
      have hmid_app : IsWalk E ((x :: [y, x]) ++ post) := by
        simpa using isWalk_append_right pre x ([y, x] ++ post) (by simpa using hw1)
      have hmid : IsWalk E [x, y, x] := ⟨hmid_app.1, hmid_app.2.1, trivial⟩
      rcases walkWord_mid_post edgeLabel [y, x] x x post hmid rfl hmid_app with ⟨p2, hp2⟩
      have h1' : walkWord edgeLabel (pre ++ [x, y, x] ++ post) hw1 =
          walkWord edgeLabel (pre ++ [x]) hw2L * walkWord edgeLabel (x :: [y, x] ++ post) hmid_app := by
        have := walkWord_append edgeLabel pre x ([y, x] ++ post) hw2L hmid_app (by simpa using hw1)
        simpa using this
      rw [h2, h1', hp2]
      have hp2_eq : p2 = hw2R := rfl
      rw [hp2_eq]
      have hbt_mem : walkWord edgeLabel [x, y, x] hmid ∈ K := by
        apply hmemK_of_len
        · exact (walkWord_len edgeLabel [x, y, x] hmid).trans (by simp [B])
        · simpa using hwalkWord_eval [x, y, x] hmid x x rfl rfl
      have hq1 : (QuotientGroup.mk (walkWord edgeLabel [x, y, x] hmid) : FreeGroup S ⧸ K) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hbt_mem
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hq1, one_mul]
    | loop_ins pre post g x loop hloop hlen hhead hlast =>
      have hw1L := isWalk_append_left pre (g • x) post hw1
      have hw1R := isWalk_append_right pre (g • x) post hw1
      have h1 : walkWord edgeLabel (pre ++ [g • x] ++ post) hw1 =
          walkWord edgeLabel (pre ++ [g • x]) hw1L * walkWord edgeLabel (g • x :: post) hw1R :=
        walkWord_append edgeLabel pre (g • x) post hw1L hw1R hw1
      cases loop with
      | nil => simp at hhead
      | cons x0 m =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hm_walk : IsWalk E (g • x0 :: m.map (g • ·)) :=
          isWalk_map act.edge_equivariant g (x0 :: m) hloop
        have hm_last : (g • x0 :: m.map (g • ·)).getLast? = some (g • x0) :=
          getLast?_map (g • ·) (x0 :: m) x0 hlast
        have hmid_app : IsWalk E ((g • x0 :: m.map (g • ·)) ++ post) := by
          simpa [List.map_cons] using isWalk_append_right pre (g • x0) (m.map (g • ·) ++ post)
            (by simpa [List.map_cons] using hw2)
        rcases walkWord_mid_post edgeLabel (m.map (g • ·)) (g • x0) (g • x0) post
            hm_walk hm_last hmid_app with ⟨p2, hp2⟩
        have h2' : walkWord edgeLabel (pre ++ (x0 :: m).map (g • ·) ++ post) hw2 =
            walkWord edgeLabel (pre ++ [g • x0]) hw1L *
              walkWord edgeLabel ((g • x0 :: m.map (g • ·)) ++ post) hmid_app := by
          have := walkWord_append edgeLabel pre (g • x0) (m.map (g • ·) ++ post) hw1L hmid_app
            (by simpa [List.map_cons] using hw2)
          simpa [List.map_cons] using this
        rw [h1, h2', hp2]
        have hp2_eq : p2 = hw1R := rfl
        rw [hp2_eq]
        have hloop_mem : walkWord edgeLabel (g • x0 :: m.map (g • ·)) hm_walk ∈ K := by
          apply hmemK_of_len
          · have hlen' : (g • x0 :: m.map (g • ·)).length ≤ act.loopBound + 1 := by
              simpa using hlen
            exact (walkWord_len edgeLabel _ hm_walk).trans (hlen'.trans (by simp [B]))
          · simpa using hwalkWord_eval _ hm_walk (g • x0) (g • x0) rfl hm_last
        have hq1 : (QuotientGroup.mk (walkWord edgeLabel (g • x0 :: m.map (g • ·)) hm_walk) :
            FreeGroup S ⧸ K) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hloop_mem
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hq1, one_mul]
    | loop_del pre post g x loop hloop hlen hhead hlast =>
      have hw2L := isWalk_append_left pre (g • x) post hw2
      have hw2R := isWalk_append_right pre (g • x) post hw2
      have h2 : walkWord edgeLabel (pre ++ [g • x] ++ post) hw2 =
          walkWord edgeLabel (pre ++ [g • x]) hw2L * walkWord edgeLabel (g • x :: post) hw2R :=
        walkWord_append edgeLabel pre (g • x) post hw2L hw2R hw2
      cases loop with
      | nil => simp at hhead
      | cons x0 m =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hm_walk : IsWalk E (g • x0 :: m.map (g • ·)) :=
          isWalk_map act.edge_equivariant g (x0 :: m) hloop
        have hm_last : (g • x0 :: m.map (g • ·)).getLast? = some (g • x0) :=
          getLast?_map (g • ·) (x0 :: m) x0 hlast
        have hmid_app : IsWalk E ((g • x0 :: m.map (g • ·)) ++ post) := by
          simpa [List.map_cons] using isWalk_append_right pre (g • x0) (m.map (g • ·) ++ post)
            (by simpa [List.map_cons] using hw1)
        rcases walkWord_mid_post edgeLabel (m.map (g • ·)) (g • x0) (g • x0) post
            hm_walk hm_last hmid_app with ⟨p2, hp2⟩
        have h1' : walkWord edgeLabel (pre ++ (x0 :: m).map (g • ·) ++ post) hw1 =
            walkWord edgeLabel (pre ++ [g • x0]) hw2L *
              walkWord edgeLabel ((g • x0 :: m.map (g • ·)) ++ post) hmid_app := by
          have := walkWord_append edgeLabel pre (g • x0) (m.map (g • ·) ++ post) hw2L hmid_app
            (by simpa [List.map_cons] using hw1)
          simpa [List.map_cons] using this
        rw [h2, h1', hp2]
        have hp2_eq : p2 = hw2R := rfl
        rw [hp2_eq]
        have hloop_mem : walkWord edgeLabel (g • x0 :: m.map (g • ·)) hm_walk ∈ K := by
          apply hmemK_of_len
          · have hlen' : (g • x0 :: m.map (g • ·)).length ≤ act.loopBound + 1 := by
              simpa using hlen
            exact (walkWord_len edgeLabel _ hm_walk).trans (hlen'.trans (by simp [B]))
          · simpa using hwalkWord_eval _ hm_walk (g • x0) (g • x0) rfl hm_last
        have hq1 : (QuotientGroup.mk (walkWord edgeLabel (g • x0 :: m.map (g • ·)) hm_walk) :
            FreeGroup S ⧸ K) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hloop_mem
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hq1, one_mul]
  have hsc_quot : ∀ (w1 w2 : List V),
      Relation.ReflTransGen (WalkStep (Γ := Γ) E act.loopBound) w1 w2 →
      ∀ (hw1 : IsWalk E w1) (hw2 : IsWalk E w2),
      (QuotientGroup.mk (walkWord edgeLabel w1 hw1) : FreeGroup S ⧸ K) =
        QuotientGroup.mk (walkWord edgeLabel w2 hw2) := by
    intro w1 w2 hrt
    induction hrt with
    | refl => intro hw1 hw2; rfl
    | @tail b c h1b hbc ih =>
      intro hw1 hw2
      have hwb : IsWalk E b := by
        clear hw2 hbc ih
        induction h1b with
        | refl => exact hw1
        | tail _ hstep ih' => exact isWalk_of_walkStep act.edge_equivariant hstep ih'
      exact (ih hw1 hwb).trans (hstep_quot b c hbc hwb hw2)
  have h_closed_one : ∀ (w : List V) (hw : IsWalk E w),
      w.head? = some v0 → w.getLast? = some v0 →
      (QuotientGroup.mk (walkWord edgeLabel w hw) : FreeGroup S ⧸ K) = 1 := by
    intro w hw hhead hlast
    have hrt := act.simply_connected v0 w hw hhead hlast
    exact (hsc_quot w [v0] hrt hw trivial).trans rfl
  let h_orb : Γ → S := fun g =>
    ⟨g⁻¹ * (rep (g • v0)).2, ⟨v0, hv0, v0, hv0, Or.inl (by
      rw [mul_smul, inv_smul_eq_iff]
      have ho := hrep_orbit g
      calc (rep (g • v0)).2 • v0
          = (rep (g • v0)).2 • (rep (g • v0)).1.1 := by rw [ho]
        _ = g • v0 := hrep_spec (g • v0))⟩⟩
  have h_orb_one : h_orb 1 = ⟨1, hS_one⟩ := by
    ext; simp [h_orb, hrep_v0]
  have h_one_K : (QuotientGroup.mk (FreeGroup.of ⟨1, hS_one⟩) : FreeGroup S ⧸ K) = 1 := by
    rw [QuotientGroup.eq_one_iff]
    apply hmemK_of_len
    · rw [toWord_length_of]; simp [B]
    · simp [φ]
  have h_inv_K : ∀ s : S,
      (QuotientGroup.mk (FreeGroup.of s)⁻¹ : FreeGroup S ⧸ K) =
        QuotientGroup.mk (FreeGroup.of ⟨s.1⁻¹, hS_inv s.1 s.2⟩) := by
    intro s
    have hmul : FreeGroup.of s * FreeGroup.of ⟨s.1⁻¹, hS_inv s.1 s.2⟩ ∈ K := by
      apply hmemK_of_len
      · exact (toWord_length_mul_le _ _).trans (by rw [toWord_length_of, toWord_length_of]; simp [B])
      · simp [φ]
    have hq : (QuotientGroup.mk (FreeGroup.of s) : FreeGroup S ⧸ K) *
        QuotientGroup.mk (FreeGroup.of ⟨s.1⁻¹, hS_inv s.1 s.2⟩) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmul
    exact (eq_inv_of_mul_eq_one_right hq).symm
  have h_step_K : ∀ (g : Γ) (s : S),
      ∃ (w : List V) (hw : IsWalk E w),
        w.head? = some (g • v0) ∧ w.getLast? = some ((g * s.1) • v0) ∧
        (QuotientGroup.mk (FreeGroup.of s) : FreeGroup S ⧸ K) =
          QuotientGroup.mk (FreeGroup.of (h_orb g)) *
            QuotientGroup.mk (walkWord edgeLabel w hw) *
            (QuotientGroup.mk (FreeGroup.of (h_orb (g * s.1))))⁻¹ := by
    intro g s
    let w := (genWalk s).map (g • ·)
    have hw : IsWalk E w := isWalk_map act.edge_equivariant g (genWalk s) (hgenWalk_is s)
    have hhead : w.head? = some (g • v0) := by
      cases hg : genWalk s with
      | nil => have := hgenWalk_head s; rw [hg] at this; simp at this
      | cons a t =>
        have := hgenWalk_head s; rw [hg] at this
        simp only [List.head?_cons, Option.some.injEq] at this
        subst this; simp [w, hg]
    have hlast : w.getLast? = some ((g * s.1) • v0) := by
      rw [mul_smul]
      exact getLast?_map (g • ·) (genWalk s) (s.1 • v0) (hgenWalk_last s)
    refine ⟨w, hw, hhead, hlast, ?_⟩
    have hrel_elem : FreeGroup.of (h_orb g) * walkWord edgeLabel w hw *
        (FreeGroup.of (h_orb (g * s.1)))⁻¹ * (FreeGroup.of s)⁻¹ ∈ K := by
      apply hmemK_of_len
      · calc (FreeGroup.of (h_orb g) * walkWord edgeLabel w hw *
              (FreeGroup.of (h_orb (g * s.1)))⁻¹ * (FreeGroup.of s)⁻¹).toWord.length
            ≤ (FreeGroup.of (h_orb g) * walkWord edgeLabel w hw *
                (FreeGroup.of (h_orb (g * s.1)))⁻¹).toWord.length +
              (FreeGroup.of s)⁻¹.toWord.length := toWord_length_mul_le _ _
          _ ≤ ((FreeGroup.of (h_orb g) * walkWord edgeLabel w hw).toWord.length +
                (FreeGroup.of (h_orb (g * s.1)))⁻¹.toWord.length) +
              (FreeGroup.of s)⁻¹.toWord.length :=
            Nat.add_le_add_right (toWord_length_mul_le _ _) _
          _ ≤ (((FreeGroup.of (h_orb g)).toWord.length + (walkWord edgeLabel w hw).toWord.length) +
                (FreeGroup.of (h_orb (g * s.1)))⁻¹.toWord.length) +
              (FreeGroup.of s)⁻¹.toWord.length :=
            Nat.add_le_add_right (Nat.add_le_add_right (toWord_length_mul_le _ _) _) _
          _ ≤ ((1 + M) + 1) + 1 := by
            rw [toWord_length_of, toWord_length_inv, toWord_length_of,
                toWord_length_inv, toWord_length_of]
            have hwl : (walkWord edgeLabel w hw).toWord.length ≤ M :=
              (walkWord_len edgeLabel w hw).trans (by simpa [w] using hM s)
            omega
          _ ≤ B := by simp [B]; omega
      · have hev := hwalkWord_eval w hw (g • v0) ((g * s.1) • v0) hhead hlast
        simp only [map_mul, map_inv, hev, φ, FreeGroup.lift_apply_of, h_orb]
        group
    have hq : (QuotientGroup.mk (FreeGroup.of (h_orb g)) : FreeGroup S ⧸ K) *
        QuotientGroup.mk (walkWord edgeLabel w hw) *
        (QuotientGroup.mk (FreeGroup.of (h_orb (g * s.1))))⁻¹ *
        (QuotientGroup.mk (FreeGroup.of s))⁻¹ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hrel_elem
    exact (eq_of_mul_inv_eq_one hq).symm
  have h_chain : ∀ (L : List S) (g : Γ),
      ∃ (w : List V) (hw : IsWalk E w),
        w.head? = some (g • v0) ∧ w.getLast? = some ((g * (L.map (·.1)).prod) • v0) ∧
        (QuotientGroup.mk (List.prod (L.map FreeGroup.of)) : FreeGroup S ⧸ K) =
          QuotientGroup.mk (FreeGroup.of (h_orb g)) *
            QuotientGroup.mk (walkWord edgeLabel w hw) *
            (QuotientGroup.mk (FreeGroup.of (h_orb (g * (L.map (·.1)).prod))))⁻¹ := by
    intro L
    induction L with
    | nil =>
      intro g
      refine ⟨[g • v0], trivial, rfl, by simp, ?_⟩
      simp [walkWord]
    | cons s t ih =>
      intro g
      rcases h_step_K g s with ⟨w1, hw1, hh1, hl1, hq1⟩
      rcases ih (g * s.1) with ⟨w2, hw2, hh2, hl2, hq2⟩
      cases w2 with
      | nil => simp at hh2
      | cons z rest2 =>
        simp only [List.head?_cons, Option.some.injEq] at hh2
        have hw1_eq : w1 = w1.dropLast ++ [(g * s.1) • v0] := by
          cases w1 with
          | nil => simp at hl1
          | cons a t1 =>
            have hne : (a :: t1) ≠ [] := List.cons_ne_nil _ _
            have hl' : (a :: t1).getLast hne = (g * s.1) • v0 := by
              rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hne]; exact hl1
            rw [← hl']
            exact (List.dropLast_append_getLast hne).symm
        have hw1_app : IsWalk E (w1.dropLast ++ [(g * s.1) • v0]) := by
          simpa [← hw1_eq] using hw1
        have hw2' : IsWalk E ((g * s.1) • v0 :: rest2) := by simpa [hh2] using hw2
        have hw12 : IsWalk E (w1.dropLast ++ [(g * s.1) • v0] ++ rest2) :=
          isWalk_splice w1.dropLast ((g * s.1) • v0) rest2 hw1_app hw2'
        refine ⟨w1.dropLast ++ [(g * s.1) • v0] ++ rest2, hw12, ?_, ?_, ?_⟩
        · cases w1 with
          | nil => simp at hh1
          | cons a t1 =>
            cases t1 with
            | nil =>
              simp only [List.head?_cons, Option.some.injEq] at hh1
              simp only [List.getLast?_singleton, Option.some.injEq] at hl1
              simp [← hh1, hl1]
            | cons b t1' =>
              simpa [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t1')] using hh1
        · rw [List.map_cons, List.prod_cons, ← mul_assoc]
          have hlast2 : ((g * s.1) • v0 :: rest2).getLast? =
              some ((g * s.1 * (t.map (·.1)).prod) • v0) := by
            simpa [hh2] using hl2
          simpa [List.append_assoc] using hlast2
        · have hww : walkWord edgeLabel (w1.dropLast ++ [(g * s.1) • v0] ++ rest2) hw12 =
              walkWord edgeLabel w1 hw1 * walkWord edgeLabel (z :: rest2) hw2 := by
            have h12 := walkWord_append edgeLabel w1.dropLast ((g * s.1) • v0) rest2 hw1_app hw2' hw12
            have hww1 : walkWord edgeLabel (w1.dropLast ++ [(g * s.1) • v0]) hw1_app =
                walkWord edgeLabel w1 hw1 := by
              congr 1; exact hw1_eq.symm
            have hww2 : walkWord edgeLabel ((g * s.1) • v0 :: rest2) hw2' =
                walkWord edgeLabel (z :: rest2) hw2 := by
              congr 1; exact congrArg (· :: rest2) hh2.symm
            rw [h12, hww1, hww2]
          simp only [List.map_cons, List.prod_cons, QuotientGroup.mk_mul, mul_assoc]
          rw [hq1, hq2, hww]
          simp only [QuotientGroup.mk_mul]
          group
  have hker_le : φ.ker ≤ K := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    rw [← QuotientGroup.eq_one_iff]
    obtain ⟨L, rfl⟩ := freeGroup_exists_rep x
    let posL : List S := L.map (fun p => if p.2 then p.1 else ⟨p.1⁻¹, hS_inv p.1.1 p.1.2⟩)
    have hL_eq : (QuotientGroup.mk (FreeGroup.mk L) : FreeGroup S ⧸ K) =
        QuotientGroup.mk (List.prod (posL.map FreeGroup.of)) := by
      clear hx
      induction L with
      | nil => rfl
      | cons p t ih =>
        have hmk : FreeGroup.mk (p :: t) =
            (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) * FreeGroup.mk t := by
          cases p with
          | mk s b => cases b <;> rfl
        rw [hmk]
        simp only [posL, List.map_cons, List.prod_cons, QuotientGroup.mk_mul]
        rw [ih]
        congr 1
        cases p with
        | mk s b =>
          cases b
          · exact h_inv_K s
          · rfl
    have hφ_posL : (posL.map (·.1)).prod = 1 := by
      have hφ_eq : φ (FreeGroup.mk L) = (posL.map (·.1)).prod := by
        clear hx hL_eq
        induction L with
        | nil => exact map_one φ
        | cons p t ih =>
          have hmk : FreeGroup.mk (p :: t) =
              (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) * FreeGroup.mk t := by
            cases p with
            | mk s b => cases b <;> rfl
          rw [hmk, map_mul, ih]
          cases p with
          | mk s b => cases b <;> simp [posL, φ]
      rw [← hφ_eq, hx]
    rcases h_chain posL 1 with ⟨w, hw, hh, hl, hq⟩
    rw [hL_eq, hq, hφ_posL, mul_one, h_orb_one, h_one_K, inv_one, one_mul, mul_one]
    rw [hφ_posL, mul_one] at hl
    exact h_closed_one w hw (by simpa using hh) (by simpa using hl)
  refine Group.IsFinitelyPresented.of_surjective φ hφ_surj ?_
  refine ⟨R_rel, hR_fin, ?_⟩
  apply le_antisymm
  · exact Subgroup.normalClosure_le_normal (fun r hr => hr.2)
  · exact hker_le

end Part1Geometric

section Part2Extension

private lemma part2_extension (G : Type) [Group G] (N : Subgroup G) [N.Normal]
    (hN : Group.IsFinitelyPresented N) (hQ : Group.IsFinitelyPresented (G ⧸ N)) :
    Group.IsFinitelyPresented G := by
  classical
  obtain ⟨nN, φN, hφN_surj, sN, hsN_fin, hsN_ker⟩ := hN.out
  obtain ⟨nQ, φQ, hφQ_surj, sQ, hsQ_fin, hsQ_ker⟩ := hQ.out
  let q : Fin nQ → G := fun j => Classical.choose (QuotientGroup.mk_surjective (φQ (FreeGroup.of j)))
  have hq : ∀ j : Fin nQ, QuotientGroup.mk (q j) = φQ (FreeGroup.of j) :=
    fun j => Classical.choose_spec (QuotientGroup.mk_surjective (φQ (FreeGroup.of j)))
  let φ : FreeGroup (Fin nN ⊕ Fin nQ) →* G :=
    FreeGroup.lift (Sum.elim (fun i => (φN (FreeGroup.of i)).1) q)
  let ιN : FreeGroup (Fin nN) →* FreeGroup (Fin nN ⊕ Fin nQ) := FreeGroup.map Sum.inl
  let ιQ : FreeGroup (Fin nQ) →* FreeGroup (Fin nN ⊕ Fin nQ) := FreeGroup.map Sum.inr
  have hφ_ιN : ∀ w : FreeGroup (Fin nN), φ (ιN w) = (φN w).1 := by
    intro w
    change (φ.comp ιN) w = (N.subtype.comp φN) w
    congr 1
    apply FreeGroup.ext_hom
    intro i
    simp [φ, ιN]
  have hφ_ιQ : ∀ w : FreeGroup (Fin nQ), QuotientGroup.mk (φ (ιQ w)) = φQ w := by
    intro w
    change ((QuotientGroup.mk' N).comp (φ.comp ιQ)) w = φQ w
    congr 1
    apply FreeGroup.ext_hom
    intro j
    simpa [φ, ιQ] using hq j
  have hφ_surj : Function.Surjective φ := by
    intro g
    obtain ⟨wQ, hwQ⟩ := hφQ_surj (QuotientGroup.mk g)
    have hmemN : g * (φ (ιQ wQ))⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hφ_ιQ, hwQ,
          mul_inv_cancel]
    obtain ⟨wN, hwN⟩ := hφN_surj ⟨g * (φ (ιQ wQ))⁻¹, hmemN⟩
    refine ⟨ιN wN * ιQ wQ, ?_⟩
    rw [map_mul, hφ_ιN, hwN]
    simp
  have h_lift_N : ∀ g : G, g ∈ N → ∃ wN : FreeGroup (Fin nN), (φN wN).1 = g := by
    intro g hg
    obtain ⟨wN, hwN⟩ := hφN_surj ⟨g, hg⟩
    exact ⟨wN, congrArg Subtype.val hwN⟩
  let R1 : Set (FreeGroup (Fin nN ⊕ Fin nQ)) := ιN '' sN
  let relQ : FreeGroup (Fin nQ) → FreeGroup (Fin nN ⊕ Fin nQ) := fun r =>
    if h : r ∈ sQ then
      let wN := Classical.choose (h_lift_N (φ (ιQ r)) (by
        rw [← QuotientGroup.eq_one_iff, hφ_ιQ]
        have hrker : r ∈ φQ.ker := by rw [← hsQ_ker]; exact Subgroup.subset_normalClosure h
        exact hrker))
      ιQ r * (ιN wN)⁻¹
    else 1
  let R2 : Set (FreeGroup (Fin nN ⊕ Fin nQ)) := relQ '' sQ
  let conjRel : Fin nN × Fin nQ × Bool → FreeGroup (Fin nN ⊕ Fin nQ) := fun ⟨i, j, b⟩ =>
    let y : FreeGroup (Fin nN ⊕ Fin nQ) :=
      if b then FreeGroup.of (Sum.inr j) else (FreeGroup.of (Sum.inr j))⁻¹
    let wN := Classical.choose (h_lift_N (φ (y * FreeGroup.of (Sum.inl i) * y⁻¹)) (by
      have hi : φ (FreeGroup.of (Sum.inl i)) ∈ N := by
        simp [φ]
      rw [map_mul, map_mul, map_inv]
      exact Subgroup.Normal.conj_mem ‹N.Normal› _ hi _))
    y * FreeGroup.of (Sum.inl i) * y⁻¹ * (ιN wN)⁻¹
  let R3 : Set (FreeGroup (Fin nN ⊕ Fin nQ)) := Set.range conjRel
  let R_ext : Set (FreeGroup (Fin nN ⊕ Fin nQ)) := R1 ∪ R2 ∪ R3
  have hR_fin : R_ext.Finite :=
    ((hsN_fin.image _).union (hsQ_fin.image _)).union (Set.finite_range _)
  let K : Subgroup (FreeGroup (Fin nN ⊕ Fin nQ)) := Subgroup.normalClosure R_ext
  have hK_le : K ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro r ((⟨w, hw, rfl⟩ | ⟨rQ, hrQ, rfl⟩) | ⟨⟨i, j, b⟩, rfl⟩)
    · change φ (ιN w) = 1
      rw [hφ_ιN]
      have hwker : w ∈ φN.ker := by rw [← hsN_ker]; exact Subgroup.subset_normalClosure hw
      rw [MonoidHom.mem_ker] at hwker
      simp [hwker]
    · dsimp [relQ]
      rw [dif_pos hrQ]
      change φ _ = 1
      rw [map_mul, map_inv, hφ_ιN]
      have hspec := Classical.choose_spec (h_lift_N (φ (ιQ rQ)) (by
        rw [← QuotientGroup.eq_one_iff, hφ_ιQ]
        have hrker : rQ ∈ φQ.ker := by rw [← hsQ_ker]; exact Subgroup.subset_normalClosure hrQ
        exact hrker))
      rw [hspec, mul_inv_cancel]
    · dsimp [conjRel]
      change φ _ = 1
      rw [map_mul, map_inv, hφ_ιN]
      set y : FreeGroup (Fin nN ⊕ Fin nQ) :=
        if b then FreeGroup.of (Sum.inr j) else (FreeGroup.of (Sum.inr j))⁻¹
      have hspec := Classical.choose_spec (h_lift_N (φ (y * FreeGroup.of (Sum.inl i) * y⁻¹)) (by
        have hi : φ (FreeGroup.of (Sum.inl i)) ∈ N := by
          dsimp [φ]; simp [(φN (FreeGroup.of i)).2]
        rw [map_mul, map_mul, map_inv]
        exact Subgroup.Normal.conj_mem ‹N.Normal› _ hi _))
      rw [hspec, mul_inv_cancel]
  let mkK := QuotientGroup.mk' K
  let M : Subgroup (FreeGroup (Fin nN ⊕ Fin nQ) ⧸ K) := Subgroup.map (mkK.comp ιN) ⊤
  have hconj_gen : ∀ (j : Fin nQ) (b : Bool) (i : Fin nN),
      let y : FreeGroup (Fin nN ⊕ Fin nQ) :=
        if b then FreeGroup.of (Sum.inr j) else (FreeGroup.of (Sum.inr j))⁻¹
      mkK y * mkK (FreeGroup.of (Sum.inl i)) * (mkK y)⁻¹ ∈ M := by
    intro j b i
    dsimp only
    set y : FreeGroup (Fin nN ⊕ Fin nQ) :=
      if b then FreeGroup.of (Sum.inr j) else (FreeGroup.of (Sum.inr j))⁻¹
    have hmemK : conjRel (i, j, b) ∈ K :=
      Subgroup.subset_normalClosure (Or.inr ⟨(i, j, b), rfl⟩)
    have hq : mkK (conjRel (i, j, b)) = 1 := (QuotientGroup.eq_one_iff _).mpr hmemK
    dsimp [conjRel] at hq
    rw [map_mul, map_inv, map_mul, map_mul] at hq
    have heq := eq_of_mul_inv_eq_one hq
    dsimp only [y]
    rw [map_inv] at heq
    rw [heq]
    exact ⟨_, Subgroup.mem_top _, rfl⟩
  have hM_conj_y : ∀ (j : Fin nQ) (b : Bool) (m : FreeGroup (Fin nN ⊕ Fin nQ) ⧸ K),
      m ∈ M →
      let y : FreeGroup (Fin nN ⊕ Fin nQ) :=
        if b then FreeGroup.of (Sum.inr j) else (FreeGroup.of (Sum.inr j))⁻¹
      mkK y * m * (mkK y)⁻¹ ∈ M := by
    intro j b m hm y
    rcases hm with ⟨wN, _, rfl⟩
    obtain ⟨L, rfl⟩ := freeGroup_exists_rep wN
    induction L with
    | nil =>
      change mkK y * 1 * (mkK y)⁻¹ ∈ M
      simp [M.one_mem]
    | cons p t ih =>
      have hmk : FreeGroup.mk (p :: t) =
          (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) * FreeGroup.mk t := by
        cases p with | mk i b' => cases b' <;> rfl
      rw [hmk, map_mul]
      have hconj_letter :
          mkK y * (mkK.comp ιN) (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) *
            (mkK y)⁻¹ ∈ M := by
        cases p with
        | mk i b' =>
          cases b'
          · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, MonoidHom.comp_apply]
            have h1 := hconj_gen j b i
            have hinv : (mkK y * (mkK (ιN (FreeGroup.of i)))⁻¹ * (mkK y)⁻¹) =
                (mkK y * mkK (ιN (FreeGroup.of i)) * (mkK y)⁻¹)⁻¹ := by group
            rw [hinv]
            exact M.inv_mem (by simpa [ιN] using h1)
          · simp only [↓reduceIte, MonoidHom.comp_apply]
            simpa [ιN] using hconj_gen j b i
      have hsplit : mkK y * ((mkK.comp ιN) (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) *
            (mkK.comp ιN) (FreeGroup.mk t)) * (mkK y)⁻¹ =
          (mkK y * (mkK.comp ιN) (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) *
            (mkK y)⁻¹) * (mkK y * (mkK.comp ιN) (FreeGroup.mk t) * (mkK y)⁻¹) := by group
      rw [hsplit]
      exact M.mul_mem hconj_letter (by simpa using ih)
  have hM_normal : M.Normal := by
    refine ⟨fun m hm g => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨L, rfl⟩ := freeGroup_exists_rep x
    induction L generalizing m with
    | nil =>
      change (1 : FreeGroup (Fin nN ⊕ Fin nQ) ⧸ K) * m * 1⁻¹ ∈ M
      simpa using hm
    | cons p t ih =>
      have hmk : FreeGroup.mk (p :: t) =
          (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) * FreeGroup.mk t := by
        cases p with | mk a b => cases b <;> rfl
      rw [hmk, show QuotientGroup.mk ((if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) * FreeGroup.mk t) = mkK (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) * mkK (FreeGroup.mk t) from map_mul mkK _ _]
      have hm1 : mkK (FreeGroup.mk t) * m * (mkK (FreeGroup.mk t))⁻¹ ∈ M := ih m hm
      have hstep : mkK (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) *
          (mkK (FreeGroup.mk t) * m * (mkK (FreeGroup.mk t))⁻¹) *
          (mkK (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹))⁻¹ ∈ M := by
        cases p with
        | mk a b =>
          cases a with
          | inl i =>
            have hinM : mkK (if b then FreeGroup.of (Sum.inl i) else (FreeGroup.of (Sum.inl i))⁻¹) ∈ M := by
              cases b
              · have hmem : mkK (FreeGroup.of (Sum.inl i)) ∈ M := ⟨FreeGroup.of i, Subgroup.mem_top _, by simp [ιN]⟩
                simpa using M.inv_mem hmem
              · exact ⟨FreeGroup.of i, Subgroup.mem_top _, by simp [ιN]⟩
            exact M.mul_mem (M.mul_mem hinM hm1) (M.inv_mem hinM)
          | inr j =>
            simpa using hM_conj_y j b _ hm1
      have hassoc : (mkK (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) *
            mkK (FreeGroup.mk t)) * m *
            (mkK (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) *
            mkK (FreeGroup.mk t))⁻¹ =
          mkK (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) *
            (mkK (FreeGroup.mk t) * m * (mkK (FreeGroup.mk t))⁻¹) *
            (mkK (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹))⁻¹ := by group
      rw [hassoc]
      exact hstep
  have h_decomp : ∀ x : FreeGroup (Fin nN ⊕ Fin nQ),
      ∃ (wN : FreeGroup (Fin nN)) (wQ : FreeGroup (Fin nQ)),
        mkK x = mkK (ιN wN) * mkK (ιQ wQ) := by
    intro x
    obtain ⟨L, rfl⟩ := freeGroup_exists_rep x
    induction L with
    | nil => exact ⟨1, 1, by change (1 : FreeGroup (Fin nN ⊕ Fin nQ) ⧸ K) = 1 * 1; simp⟩
    | cons p t ih =>
      rcases ih with ⟨wN, wQ, ih_eq⟩
      have hmk : FreeGroup.mk (p :: t) =
          (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) * FreeGroup.mk t := by
        cases p with | mk a b => cases b <;> rfl
      rw [hmk, map_mul, ih_eq]
      cases p with
      | mk a b =>
        cases a with
        | inl i =>
          let lN : FreeGroup (Fin nN) := if b then FreeGroup.of i else (FreeGroup.of i)⁻¹
          refine ⟨lN * wN, wQ, ?_⟩
          rw [map_mul, map_mul, mul_assoc]
          congr 1
          cases b <;> simp [lN, ιN]
        | inr j =>
          let lQ : FreeGroup (Fin nQ) := if b then FreeGroup.of j else (FreeGroup.of j)⁻¹
          have hm : mkK (ιQ lQ) * mkK (ιN wN) * (mkK (ιQ lQ))⁻¹ ∈ M := by
            cases b
            · simpa [lQ, ιQ] using hM_conj_y j false (mkK (ιN wN)) ⟨wN, Subgroup.mem_top _, rfl⟩
            · simpa [lQ, ιQ] using hM_conj_y j true (mkK (ιN wN)) ⟨wN, Subgroup.mem_top _, rfl⟩
          rcases hm with ⟨wN', _, hwN'⟩
          refine ⟨wN', lQ * wQ, ?_⟩
          have hιQ : mkK (ιQ lQ) = mkK (if b then FreeGroup.of (Sum.inr j) else (FreeGroup.of (Sum.inr j))⁻¹) := by
            cases b <;> simp [lQ, ιQ]
          rw [← hιQ, map_mul, map_mul, ← mul_assoc, show mkK (ιQ lQ) * mkK (ιN wN) =
            (mkK (ιQ lQ) * mkK (ιN wN) * (mkK (ιQ lQ))⁻¹) * mkK (ιQ lQ) by group, ← hwN', mul_assoc]
          rfl
  let ψ : FreeGroup (Fin nQ) →* (FreeGroup (Fin nN ⊕ Fin nQ) ⧸ K) ⧸ M :=
    (QuotientGroup.mk' M).comp (mkK.comp ιQ)
  have hsQ_le : Subgroup.normalClosure sQ ≤ ψ.ker := by
    apply Subgroup.normalClosure_le_normal
    intro r hr
    change ψ r = 1
    dsimp [ψ]
    rw [QuotientGroup.eq_one_iff]
    have hrel_mem : relQ r ∈ K := Subgroup.subset_normalClosure (Or.inl (Or.inr ⟨r, hr, rfl⟩))
    have hq : mkK (relQ r) = 1 := (QuotientGroup.eq_one_iff _).mpr hrel_mem
    dsimp [relQ] at hq
    rw [dif_pos hr, map_mul, map_inv] at hq
    rw [eq_of_mul_inv_eq_one hq]
    exact ⟨_, Subgroup.mem_top _, rfl⟩
  have hker_le : φ.ker ≤ K := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    rcases h_decomp x with ⟨wN, wQ, hmkx⟩
    have hφQ_wQ : φQ wQ = 1 := by
      rw [← hφ_ιQ wQ, QuotientGroup.eq_one_iff]
      have hmk_eq : φ x = φ (ιN wN) * φ (ιQ wQ) := by
        have hdiff : x * (ιN wN * ιQ wQ)⁻¹ ∈ K := by
          rw [← QuotientGroup.eq_one_iff]
          change mkK (x * (ιN wN * ιQ wQ)⁻¹) = 1
          rw [map_mul, map_inv, map_mul, hmkx]
          group
        have hker_diff := hK_le hdiff
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul] at hker_diff
        exact eq_of_mul_inv_eq_one hker_diff
      rw [hx, hφ_ιN] at hmk_eq
      have hinv : φ (ιQ wQ) = ((φN wN).1)⁻¹ := eq_inv_of_mul_eq_one_right hmk_eq.symm
      rw [hinv]
      exact N.inv_mem (φN wN).2
    have hwQ_ker : wQ ∈ Subgroup.normalClosure sQ := by rw [hsQ_ker]; exact hφQ_wQ
    have hψ_wQ : ψ wQ = 1 := hsQ_le hwQ_ker
    dsimp [ψ] at hψ_wQ
    change (QuotientGroup.mk (mkK (ιQ wQ)) : (FreeGroup (Fin nN ⊕ Fin nQ) ⧸ K) ⧸ M) = 1 at hψ_wQ
    rw [QuotientGroup.eq_one_iff] at hψ_wQ
    rcases hψ_wQ with ⟨wN', _, hwN'⟩
    have hmk_x_N : mkK x = mkK (ιN (wN * wN')) := by
      rw [hmkx, ← hwN', map_mul, map_mul]
      rfl
    have h_diff_N : x * (ιN (wN * wN'))⁻¹ ∈ K := by
      rw [← QuotientGroup.eq_one_iff]
      change mkK (x * (ιN (wN * wN'))⁻¹) = 1
      rw [map_mul, map_inv, hmk_x_N]
      group
    have hφ_N_one : φN (wN * wN') = 1 := by
      have hkd := hK_le h_diff_N
      rw [MonoidHom.mem_ker, map_mul, map_inv, hx, one_mul, inv_eq_one, hφ_ιN] at hkd
      exact Subtype.ext hkd
    have hw_NC : wN * wN' ∈ Subgroup.normalClosure sN := by rw [hsN_ker]; exact hφ_N_one
    have hιN_K : Subgroup.normalClosure sN ≤ Subgroup.comap ιN K := by
      apply Subgroup.normalClosure_le_normal
      intro r hr
      exact Subgroup.subset_normalClosure (Or.inl (Or.inl ⟨r, hr, rfl⟩))
    have hw_in_K : ιN (wN * wN') ∈ K := hιN_K hw_NC
    rw [← QuotientGroup.eq_one_iff]
    change mkK x = 1
    rw [hmk_x_N]
    exact (QuotientGroup.eq_one_iff _).mpr hw_in_K
  exact Group.IsFinitelyPresented.of_surjective φ hφ_surj ⟨R_ext, hR_fin, le_antisymm hK_le hker_le⟩

end Part2Extension

section Part3FiniteIndex

private lemma part3_finite_index (G : Type) [Group G] (H : Subgroup G) [H.FiniteIndex]
    (hH : Group.IsFinitelyPresented H) :
    Group.IsFinitelyPresented G := by
  classical
  have : Finite (G ⧸ H) := inferInstance
  obtain ⟨nH, φH, hφH_surj, sH, hsH_fin, hsH_ker⟩ := hH.out
  let r : G ⧸ H → G := fun c => if c = (↑(1 : G) : G ⧸ H) then 1 else Quotient.out c
  have hr_one : r (↑(1 : G) : G ⧸ H) = 1 := if_pos rfl
  have hr_coe : ∀ c : G ⧸ H, (r c : G ⧸ H) = c := by
    intro c
    dsimp [r]
    split_ifs with hc
    · subst hc; rfl
    · exact Quotient.out_eq c
  let repR : G ⧸ H → G := fun c => (r c)⁻¹
  have hrepR_one : repR (↑(1 : G) : G ⧸ H) = 1 := by simp [repR, hr_one]
  let φ : FreeGroup (Fin nH ⊕ (G ⧸ H)) →* G :=
    FreeGroup.lift (Sum.elim (fun i => (φH (FreeGroup.of i)).1) repR)
  let ιH : FreeGroup (Fin nH) →* FreeGroup (Fin nH ⊕ (G ⧸ H)) := FreeGroup.map Sum.inl
  have hφ_ιH : ∀ w : FreeGroup (Fin nH), φ (ιH w) = (φH w).1 := by
    intro w
    change (φ.comp ιH) w = (H.subtype.comp φH) w
    congr 1
    apply FreeGroup.ext_hom
    intro i
    simp [φ, ιH]
  have hφ_surj : Function.Surjective φ := by
    intro g
    let c : G ⧸ H := ((g⁻¹ : G) : G ⧸ H)
    have hmemH : g * (repR c)⁻¹ ∈ H := by
      have hc : ((g⁻¹ : G) : G ⧸ H) = (r c : G ⧸ H) := (hr_coe c).symm
      rw [QuotientGroup.eq] at hc
      simpa [repR] using hc
    obtain ⟨wH, hwH⟩ := hφH_surj ⟨g * (repR c)⁻¹, hmemH⟩
    refine ⟨ιH wH * FreeGroup.of (Sum.inr c), ?_⟩
    rw [map_mul, hφ_ιH, hwH]
    simp [φ]
  have h_lift_H : ∀ g : G, g ∈ H → ∃ wH : FreeGroup (Fin nH), (φH wH).1 = g := by
    intro g hg
    obtain ⟨wH, hwH⟩ := hφH_surj ⟨g, hg⟩
    exact ⟨wH, congrArg Subtype.val hwH⟩
  let R1 : Set (FreeGroup (Fin nH ⊕ (G ⧸ H))) := ιH '' sH
  let R2 : Set (FreeGroup (Fin nH ⊕ (G ⧸ H))) := {FreeGroup.of (Sum.inr (↑(1 : G) : G ⧸ H))}
  let stepRel : (G ⧸ H) × (Fin nH ⊕ (G ⧸ H)) × Bool → FreeGroup (Fin nH ⊕ (G ⧸ H)) :=
    fun ⟨c, x, b⟩ =>
      let gx : FreeGroup (Fin nH ⊕ (G ⧸ H)) :=
        if b then FreeGroup.of x else (FreeGroup.of x)⁻¹
      let c' : G ⧸ H := (((φ gx)⁻¹ * r c : G) : G ⧸ H)
      let wH := Classical.choose (h_lift_H (repR c * φ gx * (repR c')⁻¹) (by
        have hc' : (((φ gx)⁻¹ * r c : G) : G ⧸ H) = (r c' : G ⧸ H) := (hr_coe c').symm
        rw [QuotientGroup.eq] at hc'
        simpa [repR, mul_assoc] using hc'))
      FreeGroup.of (Sum.inr c) * gx * (ιH wH * FreeGroup.of (Sum.inr c'))⁻¹
  let R3 : Set (FreeGroup (Fin nH ⊕ (G ⧸ H))) := Set.range stepRel
  let R_idx : Set (FreeGroup (Fin nH ⊕ (G ⧸ H))) := R1 ∪ R2 ∪ R3
  have hR_fin : R_idx.Finite :=
    ((hsH_fin.image _).union (Set.finite_singleton _)).union (Set.finite_range _)
  let K : Subgroup (FreeGroup (Fin nH ⊕ (G ⧸ H))) := Subgroup.normalClosure R_idx
  have hK_le : K ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro g ((⟨w, hw, rfl⟩ | rfl) | ⟨⟨c, x, b⟩, rfl⟩)
    · change φ (ιH w) = 1
      rw [hφ_ιH]
      have hwker : w ∈ φH.ker := hsH_ker ▸ Subgroup.subset_normalClosure hw
      rw [MonoidHom.mem_ker] at hwker
      simp [hwker]
    · change φ (FreeGroup.of (Sum.inr (↑(1 : G) : G ⧸ H))) = 1
      simp [φ, hrepR_one]
    · change φ (stepRel (c, x, b)) = 1
      dsimp [stepRel]
      set gx : FreeGroup (Fin nH ⊕ (G ⧸ H)) :=
        if b then FreeGroup.of x else (FreeGroup.of x)⁻¹
      set c' : G ⧸ H := (((φ gx)⁻¹ * r c : G) : G ⧸ H)
      have hspec := Classical.choose_spec (h_lift_H (repR c * φ gx * (repR c')⁻¹) (by
        have hc' : (((φ gx)⁻¹ * r c : G) : G ⧸ H) = (r c' : G ⧸ H) := (hr_coe c').symm
        rw [QuotientGroup.eq] at hc'
        simpa [repR, mul_assoc] using hc'))
      rw [map_mul, map_inv, map_mul, map_mul, hφ_ιH, hspec]
      have hc1 : φ (FreeGroup.of (Sum.inr c)) = repR c := by simp [φ]
      have hc2 : φ (FreeGroup.of (Sum.inr c')) = repR c' := by simp [φ]
      rw [hc1, hc2]; group
  let mkK := QuotientGroup.mk' K
  have h_one_K : mkK (FreeGroup.of (Sum.inr (↑(1 : G) : G ⧸ H))) = 1 := by
    change (QuotientGroup.mk (FreeGroup.of (Sum.inr (↑(1 : G) : G ⧸ H))) :
      FreeGroup (Fin nH ⊕ (G ⧸ H)) ⧸ K) = 1
    rw [QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure (Or.inl (Or.inr rfl))
  have h_step_K : ∀ (c : G ⧸ H) (x : Fin nH ⊕ (G ⧸ H)) (b : Bool),
      let gx : FreeGroup (Fin nH ⊕ (G ⧸ H)) :=
        if b then FreeGroup.of x else (FreeGroup.of x)⁻¹
      ∃ (wH : FreeGroup (Fin nH)) (c' : G ⧸ H),
        mkK (FreeGroup.of (Sum.inr c)) * mkK gx = mkK (ιH wH) * mkK (FreeGroup.of (Sum.inr c')) := by
    intro c x b gx
    let c' : G ⧸ H := (((φ gx)⁻¹ * r c : G) : G ⧸ H)
    let wH := Classical.choose (h_lift_H (repR c * φ gx * (repR c')⁻¹) (by
      have hc' : (((φ gx)⁻¹ * r c : G) : G ⧸ H) = (r c' : G ⧸ H) := (hr_coe c').symm
      rw [QuotientGroup.eq] at hc'
      simpa [repR, mul_assoc] using hc'))
    refine ⟨wH, c', ?_⟩
    have hmem : stepRel (c, x, b) ∈ K :=
      Subgroup.subset_normalClosure (Or.inr ⟨(c, x, b), rfl⟩)
    have hq : mkK (FreeGroup.of (Sum.inr c) * gx * (ιH wH * FreeGroup.of (Sum.inr c'))⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem
    rw [map_mul, map_inv, map_mul, map_mul] at hq
    exact eq_of_mul_inv_eq_one hq
  have h_normal_form : ∀ x : FreeGroup (Fin nH ⊕ (G ⧸ H)),
      ∃ (wH : FreeGroup (Fin nH)) (c : G ⧸ H),
        mkK x = mkK (ιH wH) * mkK (FreeGroup.of (Sum.inr c)) := by
    intro x
    obtain ⟨L, rfl⟩ := freeGroup_exists_rep x
    induction L using List.reverseRecOn with
    | nil =>
      refine ⟨1, (↑(1 : G) : G ⧸ H), ?_⟩
      change (1 : FreeGroup (Fin nH ⊕ (G ⧸ H)) ⧸ K) = _
      simp [h_one_K]
    | append_singleton t p ih =>
      rcases ih with ⟨wH, c, ih_eq⟩
      have hmk : FreeGroup.mk (t ++ [p]) =
          FreeGroup.mk t * (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) := by
        have : FreeGroup.mk (t ++ [p]) = FreeGroup.mk t * FreeGroup.mk [p] := rfl
        rw [this]
        cases p with | mk a b => cases b <;> rfl
      rw [hmk, map_mul, ih_eq, mul_assoc]
      cases p with
      | mk a b =>
        rcases h_step_K c a b with ⟨wStep, c', hstep⟩
        refine ⟨wH * wStep, c', ?_⟩
        rw [hstep, map_mul, map_mul, mul_assoc]
  have hker_le : φ.ker ≤ K := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    rcases h_normal_form x with ⟨wH, c, hmkx⟩
    have h_diff : x * (ιH wH * FreeGroup.of (Sum.inr c))⁻¹ ∈ K := by
      rw [← QuotientGroup.eq_one_iff]
      change mkK (x * (ιH wH * FreeGroup.of (Sum.inr c))⁻¹) = 1
      rw [map_mul, map_inv, map_mul, hmkx]
      group
    have hφ_eq : φ (ιH wH * FreeGroup.of (Sum.inr c)) = 1 := by
      have hkd := hK_le h_diff
      rw [MonoidHom.mem_ker, map_mul, map_inv, hx, one_mul, inv_eq_one] at hkd
      exact hkd
    rw [map_mul, hφ_ιH] at hφ_eq
    have hrc_eq : (φH wH).1 * repR c = 1 := by
      simpa [φ] using hφ_eq
    have hc_one : c = (↑(1 : G) : G ⧸ H) := by
      have hrc : r c ∈ H := by
        have hinv : repR c = ((φH wH).1)⁻¹ := eq_inv_of_mul_eq_one_right hrc_eq
        dsimp [repR] at hinv
        have heq : r c = (φH wH).1 := inv_inj.mp hinv
        rw [heq]
        exact (φH wH).2
      rw [← hr_coe c]
      exact (QuotientGroup.eq).mpr (by simpa using H.inv_mem hrc)
    subst hc_one
    rw [hrepR_one, mul_one] at hrc_eq
    have hφ_eq' : (φH wH).1 = 1 := hrc_eq
    have hwH_ker : wH ∈ Subgroup.normalClosure sH := by
      rw [hsH_ker]
      exact Subtype.ext hφ_eq'
    have hιH_K : Subgroup.normalClosure sH ≤ Subgroup.comap ιH K := by
      apply Subgroup.normalClosure_le_normal
      intro r hr
      exact Subgroup.subset_normalClosure (Or.inl (Or.inl ⟨r, hr, rfl⟩))
    rw [← QuotientGroup.eq_one_iff]
    change mkK x = 1
    rw [hmkx, h_one_K, mul_one]
    exact (QuotientGroup.eq_one_iff _).mpr (hιH_K hwH_ker)
  exact Group.IsFinitelyPresented.of_surjective φ hφ_surj ⟨R_idx, hR_fin, le_antisymm hK_le hker_le⟩

end Part3FiniteIndex

section Part4SL2Z

private def slS : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by decide⟩

private def slB : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 1], by decide⟩

private def slT : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by decide⟩

private lemma slS_inv_mul_slB : slS⁻¹ * slB = slT := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma slT_zpow (k : ℤ) :
    (slT ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) = ⟨!![1, k; 0, 1], by
      simp [Matrix.det_fin_two]⟩ := by
  have hnat : ∀ n : ℕ, (slT ^ n : Matrix.SpecialLinearGroup (Fin 2) ℤ) =
      ⟨!![1, (n : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩ := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      rw [pow_succ]
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_mul, ih]
      fin_cases i <;> fin_cases j <;> (simp [slT, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, hnat (n + 1)]
    ext i j
    have hinv : (⟨!![1, ((n + 1 : ℕ) : ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 =
        Matrix.adjugate !![1, ((n + 1 : ℕ) : ℤ); 0, 1] := Matrix.SpecialLinearGroup.coe_inv _
    rw [hinv, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> (simp; try omega)

private lemma slS_sq : slS ^ 2 = ⟨!![-1, 0; 0, -1], by decide⟩ := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma sl2_surj_aux : ∀ (n : ℕ) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ),
    (M 1 0).natAbs ≤ n →
    M ∈ Subgroup.closure ({slS, slB} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hn
    have hT_mem : slT ∈ Subgroup.closure ({slS, slB} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) := by
      rw [← slS_inv_mul_slB]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl rfl)))
        (Subgroup.subset_closure (Or.inr rfl))
    have hS_mem : slS ∈ Subgroup.closure ({slS, slB} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :=
      Subgroup.subset_closure (Or.inl rfl)
    by_cases h10 : M 1 0 = 0
    · have hdet : M.1 0 0 * M.1 1 1 = 1 := by
        have hd := M.2
        rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
        exact hd
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
      · have hM : M = slT ^ (M.1 0 1) := by
          rw [slT_zpow]
          ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]
        rw [hM]
        exact Subgroup.zpow_mem _ hT_mem _
      · have hM : M = slS ^ 2 * slT ^ (-M.1 0 1) := by
          rw [slS_sq, slT_zpow]
          ext i j
          change M.1 i j = ((!![-1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, -M.1 0 1; 0, 1]) i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h10, h11]
        rw [hM]
        exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hS_mem 2) (Subgroup.zpow_mem _ hT_mem _)
    · let q : ℤ := M.1 0 0 / M.1 1 0
      let M' : Matrix.SpecialLinearGroup (Fin 2) ℤ := slS * (slT ^ (-q) * M)
      have hM'_10 : M'.1 1 0 = M.1 0 0 - q * M.1 1 0 := by
        have hTq := slT_zpow (-q)
        change (slS * (slT ^ (-q) * M)).1 1 0 = _
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hTq]
        simp [slS, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
        ring
      have hmod : M.1 0 0 - q * M.1 1 0 = M.1 0 0 % M.1 1 0 := by
        have := Int.mul_ediv_add_emod (M.1 0 0) (M.1 1 0)
        dsimp [q]
        rw [mul_comm (M.1 1 0)] at this
        omega
      have hlt : (M'.1 1 0).natAbs < (M.1 1 0).natAbs := by
        rw [hM'_10, hmod]
        zify
        rw [abs_of_nonneg (Int.emod_nonneg _ h10)]
        simpa [Int.natCast_natAbs] using Int.emod_lt (M.1 0 0) h10
      have hM'_mem : M' ∈ Subgroup.closure ({slS, slB} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :=
        ih (M'.1 1 0).natAbs (lt_of_lt_of_le hlt hn) M' le_rfl
      have hM_eq : M = slT ^ q * (slS⁻¹ * M') := by
        dsimp [M']
        group
      rw [hM_eq]
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hT_mem q)
        (Subgroup.mul_mem _ (Subgroup.inv_mem _ hS_mem) hM'_mem)

private lemma pos_cone_mul {A C : Matrix (Fin 2) (Fin 2) ℤ}
    (hA00 : 1 ≤ A 0 0) (hA11 : 1 ≤ A 1 1) (hA01 : 0 ≤ A 0 1) (hA10 : 0 ≤ A 1 0)
    (hC00 : 1 ≤ C 0 0) (hC11 : 1 ≤ C 1 1) (hC01 : 0 ≤ C 0 1) (hC10 : 0 ≤ C 1 0)
    (hCsum : 1 ≤ C 0 1 + C 1 0) :
    1 ≤ (A * C) 0 0 ∧ 1 ≤ (A * C) 1 1 ∧ 0 ≤ (A * C) 0 1 ∧ 0 ≤ (A * C) 1 0 ∧
      1 ≤ (A * C) 0 1 + (A * C) 1 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

private lemma part4_sl2z :
    Group.IsFinitelyPresented (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
  let G := Matrix.SpecialLinearGroup (Fin 2) ℤ
  let φ : FreeGroup (Fin 2) →* G := FreeGroup.lift ![slS, slB]
  have hφ_surj : Function.Surjective φ := by
    intro M
    have hmem : M ∈ Subgroup.closure ({slS, slB} : Set G) :=
      sl2_surj_aux (M.1 1 0).natAbs M le_rfl
    have hrange : Subgroup.closure ({slS, slB} : Set G) ≤ φ.range := by
      rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact ⟨FreeGroup.of 0, by simp [φ]⟩
      · exact ⟨FreeGroup.of 1, by simp [φ]⟩
    exact hrange hmem
  let s_fg : FreeGroup (Fin 2) := FreeGroup.of 0
  let b_fg : FreeGroup (Fin 2) := FreeGroup.of 1
  let R_sl2 : Set (FreeGroup (Fin 2)) := {s_fg ^ 4, b_fg ^ 6, s_fg ^ 2 * b_fg ^ (-3 : ℤ)}
  have hR_fin : R_sl2.Finite :=
    (Set.finite_singleton _).union ((Set.finite_singleton _).union (Set.finite_singleton _))
  let K : Subgroup (FreeGroup (Fin 2)) := Subgroup.normalClosure R_sl2
  have hK_le : K ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro r (rfl | rfl | rfl)
    · change φ (s_fg ^ 4) = 1
      rw [map_pow, show φ s_fg = slS by simp [φ, s_fg]]
      ext i j; fin_cases i <;> fin_cases j <;> decide
    · change φ (b_fg ^ 6) = 1
      rw [map_pow, show φ b_fg = slB by simp [φ, b_fg]]
      ext i j; fin_cases i <;> fin_cases j <;> decide
    · change φ (s_fg ^ 2 * b_fg ^ (-3 : ℤ)) = 1
      rw [map_mul, map_pow, map_zpow,
          show φ s_fg = slS by simp [φ, s_fg], show φ b_fg = slB by simp [φ, b_fg]]
      ext i j; fin_cases i <;> fin_cases j <;> decide
  let Q := FreeGroup (Fin 2) ⧸ K
  let sQ : Q := QuotientGroup.mk s_fg
  let bQ : Q := QuotientGroup.mk b_fg
  let zQ : Q := sQ ^ 2
  have hsQ4 : sQ ^ 4 = 1 := by
    change QuotientGroup.mk (s_fg ^ 4) = 1
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl rfl))
  have hbQ6 : bQ ^ 6 = 1 := by
    change QuotientGroup.mk (b_fg ^ 6) = 1
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inr (Or.inl rfl)))
  have hzQ_eq : zQ = bQ ^ 3 := by
    have hrel : QuotientGroup.mk (s_fg ^ 2 * b_fg ^ (-3 : ℤ)) = (1 : Q) :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inr (Or.inr rfl)))
    change sQ ^ 2 * bQ ^ (-3 : ℤ) = 1 at hrel
    have h1 := eq_inv_of_mul_eq_one_left hrel
    rw [zpow_neg, inv_inv] at h1
    exact h1
  have hzQ2 : zQ ^ 2 = 1 := by
    dsimp [zQ]; rw [← pow_mul]; exact hsQ4
  have hzQ_s : sQ * zQ = zQ * sQ := by dsimp [zQ]; group
  have hzQ_b : bQ * zQ = zQ * bQ := by rw [hzQ_eq]; group
  let prodL : List Bool → Q := fun L =>
    (L.map (fun e => sQ * (if e then bQ ^ 2 else bQ))).prod
  have hcomm_b : ∀ k : ℕ, bQ ^ k * zQ = zQ * bQ ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ihk => rw [pow_succ, mul_assoc, hzQ_b, ← mul_assoc, ihk, mul_assoc]
  have hcomm_step : ∀ e : Bool, (sQ * (if e then bQ ^ 2 else bQ)) * zQ =
      zQ * (sQ * (if e then bQ ^ 2 else bQ)) := by
    intro e
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mul_assoc, hzQ_b, ← mul_assoc, hzQ_s, mul_assoc]
    · simp only [↓reduceIte]
      rw [mul_assoc, hcomm_b 2, ← mul_assoc, hzQ_s, mul_assoc]
  have hcomm_L : ∀ M : List Bool, prodL M * zQ = zQ * prodL M := by
    intro M
    induction M with
    | nil => simp [prodL]
    | cons e t iht =>
      simp only [prodL, List.map_cons, List.prod_cons]
      rw [mul_assoc, iht, ← mul_assoc _ zQ, hcomm_step e, mul_assoc]
  have hflip_z : ∀ δ : Bool, (if δ then zQ else 1) * zQ = if !δ then zQ else 1 := by
    intro δ
    cases δ
    · simp
    · simpa [sq] using hzQ2
  let nf : Bool → Fin 3 → List Bool → Bool → Q := fun δ ε L η =>
    (if δ then zQ else 1) * bQ ^ (ε : ℕ) * prodL L * (if η then sQ else 1)
  have h_nf_mul_s : ∀ δ ε L η,
      ∃ δ' ε' L' η', nf δ ε L η * sQ = nf δ' ε' L' η' := by
    intro δ ε L η
    cases η
    · refine ⟨δ, ε, L, true, ?_⟩
      simp [nf]
    · refine ⟨!δ, ε, L, false, ?_⟩
      dsimp [nf]
      have hss : sQ * sQ = zQ := by simp [zQ, sq]
      calc (if δ then zQ else 1) * bQ ^ (ε : ℕ) * prodL L * sQ * sQ
          = (if δ then zQ else 1) * bQ ^ (ε : ℕ) * prodL L * zQ := by rw [mul_assoc, hss]
        _ = (if δ then zQ else 1) * zQ * bQ ^ (ε : ℕ) * prodL L * 1 := by
          rw [mul_assoc ((if δ then zQ else 1) * bQ ^ (ε : ℕ)) (prodL L) zQ, hcomm_L,
              ← mul_assoc _ zQ (prodL L), mul_assoc (if δ then zQ else 1), hcomm_b,
              ← mul_assoc (if δ then zQ else 1), mul_one]
        _ = (if !δ then zQ else 1) * bQ ^ (ε : ℕ) * prodL L * 1 := by rw [hflip_z]
  have h_nf_mul_b : ∀ δ ε L η,
      ∃ δ' ε' L' η', nf δ ε L η * bQ = nf δ' ε' L' η' := by
    intro δ ε L η
    cases η
    · cases L using List.reverseRecOn with
      | nil =>
        fin_cases ε
        · exact ⟨δ, 1, [], false, by simp [nf, prodL]⟩
        · refine ⟨δ, 2, [], false, ?_⟩
          change (if δ then zQ else 1) * bQ ^ 1 * 1 * 1 * bQ = (if δ then zQ else 1) * bQ ^ 2 * 1 * 1
          simp [sq, mul_assoc]
        · refine ⟨!δ, 0, [], false, ?_⟩
          have hb3 : bQ ^ 2 * bQ = zQ := by rw [← pow_succ, ← hzQ_eq]
          dsimp [nf, prodL]
          simp only [pow_zero, mul_one, List.map_nil, List.prod_nil]
          rw [mul_assoc, hb3, hflip_z]
      | append_singleton L' e =>
        cases e
        · refine ⟨δ, ε, L' ++ [true], false, ?_⟩
          dsimp [nf, prodL]
          simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
            ↓reduceIte, mul_one, Bool.false_eq_true]
          cases δ <;> simp [mul_assoc, ← sq]
        · refine ⟨!δ, ε, L', true, ?_⟩
          have hb3 : bQ ^ 2 * bQ = zQ := by rw [← pow_succ, ← hzQ_eq]
          dsimp [nf, prodL]
          simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
            ↓reduceIte, mul_one]
          have hstep : (sQ * bQ ^ 2) * bQ = zQ * sQ := by
            rw [mul_assoc, hb3, hzQ_s]
          calc (if δ then zQ else 1) * bQ ^ (ε : ℕ) * (prodL L' * (sQ * bQ ^ 2)) * bQ
              = (if δ then zQ else 1) * bQ ^ (ε : ℕ) * prodL L' * ((sQ * bQ ^ 2) * bQ) := by group
            _ = (if δ then zQ else 1) * bQ ^ (ε : ℕ) * prodL L' * (zQ * sQ) := by rw [hstep]
            _ = (if δ then zQ else 1) * zQ * bQ ^ (ε : ℕ) * prodL L' * sQ := by
              rw [← mul_assoc _ zQ sQ, mul_assoc _ (prodL L') zQ, hcomm_L,
                  ← mul_assoc _ zQ (prodL L'), mul_assoc (if δ then zQ else 1), hcomm_b,
                  ← mul_assoc (if δ then zQ else 1)]
            _ = (if !δ then zQ else 1) * bQ ^ (ε : ℕ) * prodL L' * sQ := by rw [hflip_z]
    · refine ⟨δ, ε, L ++ [false], false, ?_⟩
      dsimp [nf, prodL]
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        ↓reduceIte, mul_one, Bool.false_eq_true]
      group
  have h_nf_all : ∀ x : FreeGroup (Fin 2),
      ∃ δ ε L η, QuotientGroup.mk x = nf δ ε L η := by
    intro x
    obtain ⟨L_fg, rfl⟩ := freeGroup_exists_rep x
    induction L_fg using List.reverseRecOn with
    | nil => exact ⟨false, 0, [], false, by change (1 : Q) = _; simp [nf, prodL]⟩
    | append_singleton t p ih =>
      rcases ih with ⟨δ, ε, L, η, ih_eq⟩
      have hmk : FreeGroup.mk (t ++ [p]) =
          FreeGroup.mk t * (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) := by
        have : FreeGroup.mk (t ++ [p]) = FreeGroup.mk t * FreeGroup.mk [p] := rfl
        rw [this]; cases p with | mk a b => cases b <;> rfl
      rw [hmk, QuotientGroup.mk_mul, ih_eq]
      cases p with
      | mk a b =>
        fin_cases a
        · cases b
          · have hs_inv : sQ⁻¹ = sQ * sQ * sQ :=
              inv_eq_of_mul_eq_one_left (show sQ * (sQ * sQ * sQ) = 1 by simpa [pow_succ, mul_assoc] using hsQ4)
            simp only [Bool.false_eq_true, ↓reduceIte, QuotientGroup.mk_inv]
            change ∃ δ_1 ε_1 L_1 η_1, nf δ ε L η * sQ⁻¹ = nf δ_1 ε_1 L_1 η_1
            rw [hs_inv]
            rcases h_nf_mul_s δ ε L η with ⟨δ1, ε1, L1, η1, h1⟩
            rcases h_nf_mul_s δ1 ε1 L1 η1 with ⟨δ2, ε2, L2, η2, h2⟩
            rcases h_nf_mul_s δ2 ε2 L2 η2 with ⟨δ3, ε3, L3, η3, h3⟩
            exact ⟨δ3, ε3, L3, η3, by rw [← mul_assoc, ← mul_assoc, h1, h2, h3]⟩
          · exact h_nf_mul_s δ ε L η
        · cases b
          · have hb_inv : bQ⁻¹ = bQ * bQ * bQ * bQ * bQ :=
              inv_eq_of_mul_eq_one_left (show bQ * (bQ * bQ * bQ * bQ * bQ) = 1 by simpa [pow_succ, mul_assoc] using hbQ6)
            simp only [Bool.false_eq_true, ↓reduceIte, QuotientGroup.mk_inv]
            change ∃ δ_1 ε_1 L_1 η_1, nf δ ε L η * bQ⁻¹ = nf δ_1 ε_1 L_1 η_1
            rw [hb_inv]
            rcases h_nf_mul_b δ ε L η with ⟨δ1, ε1, L1, η1, h1⟩
            rcases h_nf_mul_b δ1 ε1 L1 η1 with ⟨δ2, ε2, L2, η2, h2⟩
            rcases h_nf_mul_b δ2 ε2 L2 η2 with ⟨δ3, ε3, L3, η3, h3⟩
            rcases h_nf_mul_b δ3 ε3 L3 η3 with ⟨δ4, ε4, L4, η4, h4⟩
            rcases h_nf_mul_b δ4 ε4 L4 η4 with ⟨δ5, ε5, L5, η5, h5⟩
            exact ⟨δ5, ε5, L5, η5, by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, h1, h2, h3, h4, h5]⟩
          · exact h_nf_mul_b δ ε L η
  let ψ : Q →* G := QuotientGroup.lift K φ hK_le
  have hψ_s : ψ sQ = slS := by dsimp [ψ, sQ, φ, s_fg]; rw [QuotientGroup.lift_mk]; simp
  have hψ_b : ψ bQ = slB := by dsimp [ψ, bQ, φ, b_fg]; rw [QuotientGroup.lift_mk]; simp
  have hψ_z : ψ zQ = ⟨!![-1, 0; 0, -1], by decide⟩ := by
    dsimp [zQ]; rw [map_pow, hψ_s, slS_sq]
  have hker_le : φ.ker ≤ K := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    rcases h_nf_all x with ⟨δ, ε, L, η, hmk⟩
    have hψ_nf : ψ (nf δ ε L η) = 1 := by
      rw [← hmk]; dsimp [ψ]; rw [QuotientGroup.lift_mk]; exact hx
    cases L with
    | nil =>
      have h_triv : δ = false ∧ ε = 0 ∧ η = false := by
        have hm1 : ψ (nf δ ε [] η) = 1 := hψ_nf
        dsimp [nf, prodL] at hm1
        simp only [List.map_nil, List.prod_nil, mul_one, map_mul, map_pow, hψ_b] at hm1
        have hS1 : ψ (if η then sQ else 1) = if η then slS else 1 := by cases η <;> simp [hψ_s]
        have hZ1 : ψ (if δ then zQ else 1) = if δ then ⟨!![-1, 0; 0, -1], by decide⟩ else 1 := by
          cases δ <;> [simp; exact hψ_z]
        rw [hS1, hZ1] at hm1
        cases δ <;> fin_cases ε <;> cases η <;>
          first | exact ⟨rfl, rfl, rfl⟩ | (exfalso; revert hm1; decide)
      rcases h_triv with ⟨rfl, rfl, rfl⟩
      rw [← QuotientGroup.eq_one_iff, hmk]
      simp [nf, prodL]
    | cons e L' =>
      exfalso
      let negI : G := ⟨!![-1, 0; 0, -1], by decide⟩
      let U1 : G := ⟨!![1, 1; 0, 1], by decide⟩
      let U2 : G := ⟨!![1, 0; 1, 1], by decide⟩
      have hSB1 : slS * slB = negI * U1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
      have hSB2 : slS * slB ^ 2 = negI * U2 := by ext i j; fin_cases i <;> fin_cases j <;> decide
      have hnegI_comm : ∀ A : G, A * negI = negI * A := by
        intro A; ext i j
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        fin_cases i <;> fin_cases j <;> simp [negI, Matrix.mul_apply, Fin.sum_univ_two]
      have h_prodL_cone : ∀ M : List Bool, M ≠ [] →
          ∃ (σ : Bool) (P : G),
            ψ (prodL M) = (if σ then negI else 1) * P ∧
            1 ≤ P.1 0 0 ∧ 1 ≤ P.1 1 1 ∧ 0 ≤ P.1 0 1 ∧ 0 ≤ P.1 1 0 ∧ 1 ≤ P.1 0 1 + P.1 1 0 := by
        intro M hMne
        induction M with
        | nil => exact absurd rfl hMne
        | cons a t iht =>
          have hstep_a : ∃ P0 : G,
              ψ (sQ * (if a then bQ ^ 2 else bQ)) = negI * P0 ∧
              1 ≤ P0.1 0 0 ∧ 1 ≤ P0.1 1 1 ∧ 0 ≤ P0.1 0 1 ∧ 0 ≤ P0.1 1 0 ∧ 1 ≤ P0.1 0 1 + P0.1 1 0 := by
            cases a
            · refine ⟨U1, ?_, by decide, by decide, by decide, by decide, by decide⟩
              simpa [hψ_s, hψ_b] using hSB1
            · refine ⟨U2, ?_, by decide, by decide, by decide, by decide, by decide⟩
              simpa [hψ_s, hψ_b] using hSB2
          rcases hstep_a with ⟨P0, hP0, h00, h11, h01, h10, hsum⟩
          cases t with
          | nil =>
            refine ⟨true, P0, ?_, h00, h11, h01, h10, hsum⟩
            simpa [prodL] using hP0
          | cons b t' =>
            rcases iht (List.cons_ne_nil _ _) with ⟨σ, P1, hP1, c00, c11, c01, c10, csum⟩
            refine ⟨!σ, P0 * P1, ?_, ?_⟩
            · have hsplit_prod : prodL (a :: b :: t') = (sQ * (if a then bQ ^ 2 else bQ)) * prodL (b :: t') := rfl
              rw [hsplit_prod, map_mul, hP0, hP1]
              have hnegI2 : negI * negI = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
              cases σ
              · simp [mul_assoc]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                calc negI * P0 * (negI * P1)
                    = negI * (P0 * negI) * P1 := by group
                  _ = negI * (negI * P0) * P1 := by rw [hnegI_comm P0]
                  _ = (negI * negI) * (P0 * P1) := by group
                  _ = 1 * (P0 * P1) := by rw [hnegI2]
            · exact pos_cone_mul h00 h11 h01 h10 c00 c11 c01 c10 csum
      rcases h_prodL_cone (e :: L') (List.cons_ne_nil _ _) with
        ⟨σ, P, hP_eq, h00, h11, h01, h10, hsum⟩
      dsimp [nf] at hψ_nf
      rw [map_mul, map_mul, map_mul, map_pow, hψ_b, hP_eq] at hψ_nf
      have hZ1 : ψ (if δ then zQ else 1) = if δ then negI else 1 := by
        cases δ <;> [simp; exact hψ_z]
      have hS1 : ψ (if η then sQ else 1) = if η then slS else 1 := by
        cases η <;> simp [hψ_s]
      rw [hZ1, hS1] at hψ_nf
      have hP_val : P = (if xor δ σ then negI else 1) * (slB ^ (ε : ℕ))⁻¹ *
          (if η then slS else 1)⁻¹ := by
        have hnegI2 : negI * negI = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
        have hcomb : (if δ then negI else 1) * slB ^ (ε : ℕ) * ((if σ then negI else 1) * P) *
            (if η then slS else 1) =
            (if xor δ σ then negI else 1) * (slB ^ (ε : ℕ) * P * (if η then slS else 1)) := by
          have h1 : slB ^ (ε : ℕ) * ((if σ then negI else 1) * P) =
              (if σ then negI else 1) * (slB ^ (ε : ℕ) * P) := by
            cases σ
            · simp
            · simp only [↓reduceIte]; rw [← mul_assoc, hnegI_comm, mul_assoc]
          have h2 : (if δ then negI else 1) * slB ^ (ε : ℕ) * ((if σ then negI else 1) * P) *
              (if η then slS else 1) =
              (if δ then negI else 1) * (slB ^ (ε : ℕ) * ((if σ then negI else 1) * P)) *
              (if η then slS else 1) := by group
          rw [h2, h1]
          cases δ <;> cases σ
          · simp
          · simp [mul_assoc]
          · simp [mul_assoc]
          · simp [← mul_assoc, hnegI2]
        rw [hcomb] at hψ_nf
        have hneg_inv : (if xor δ σ then negI else 1)⁻¹ = if xor δ σ then negI else 1 := by
          cases hds : xor δ σ
          · simp
          · simp only [↓reduceIte]; exact inv_eq_of_mul_eq_one_left hnegI2
        have h1 : slB ^ (ε : ℕ) * P * (if η then slS else 1) = if xor δ σ then negI else 1 := by
          have hinv := eq_inv_of_mul_eq_one_right hψ_nf
          rw [hneg_inv] at hinv
          exact hinv
        calc P = (slB ^ (ε : ℕ))⁻¹ * (slB ^ (ε : ℕ) * P * (if η then slS else 1)) *
              (if η then slS else 1)⁻¹ := by group
          _ = (slB ^ (ε : ℕ))⁻¹ * (if xor δ σ then negI else 1) * (if η then slS else 1)⁻¹ := by
            rw [h1]
          _ = (if xor δ σ then negI else 1) * (slB ^ (ε : ℕ))⁻¹ * (if η then slS else 1)⁻¹ := by
            cases hds : xor δ σ
            · simp
            · simp only [↓reduceIte]; rw [hnegI_comm]
      rw [hP_val] at h00 h11 h01 h10 hsum
      cases hds : xor δ σ <;> simp only [hds, Bool.false_eq_true, ↓reduceIte] at h00 h11 h01 h10 hsum <;>
        fin_cases ε <;> cases η <;> (revert h00 h11 h01 h10 hsum; decide)
  exact Group.IsFinitelyPresented.of_surjective φ hφ_surj ⟨R_sl2, hR_fin, le_antisymm hK_le hker_le⟩

end Part4SL2Z

end OMA.P_mo_466960

theorem OMA.solution : type_of% @OMA.S_mo_466960.main :=
  ⟨OMA.P_mo_466960.part1_geometric,
   OMA.P_mo_466960.part2_extension,
   OMA.P_mo_466960.part3_finite_index,
   OMA.P_mo_466960.part4_sl2z⟩
