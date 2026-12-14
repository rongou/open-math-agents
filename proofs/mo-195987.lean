import OMAStatements.S_mo_195987
import Mathlib

open OMA.S_mo_195987
open Algebra.GrothendieckAddGroup (of of_injective lift)

namespace OMA.P_mo_195987

variable {F : Type}

def bag {n : ℕ} (x : Fin n → F) : Multiset F := List.ofFn x

@[simp] theorem card_bag {n : ℕ} (x : Fin n → F) : (bag x).card = n := by simp [bag]

@[simp] theorem bag_snoc {n : ℕ} (x : Fin n → F) (a : F) :
    bag (Fin.snoc x a) = bag x + {a} := by
  unfold bag
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, ← Multiset.coe_add,
    Multiset.coe_singleton]

theorem bag_perm {n : ℕ} (x : Fin n → F) (e : Equiv.Perm (Fin n)) :
    bag (x ∘ e) = bag x := Quotient.sound (e.ofFn_comp_perm x)

theorem perm_bag {n : ℕ} {x y : Fin n → F} (h : bag x = bag y) :
    ∃ e : Equiv.Perm (Fin n), x ∘ e = y := by
  classical
  have count (f : Fin n → F) (a : F) :
      (bag f).count a = Fintype.card {i // f i = a} := by
    rw [Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    simp only [bag, ← Fin.univ_val_map, Multiset.count_map, eq_comm]
  have hc (a : F) : Fintype.card {i // y i = a} = Fintype.card {i // x i = a} := by
    rw [← count y, ← count x, h]
  let e := (Equiv.sigmaFiberEquiv y).symm.trans
    ((Equiv.sigmaCongrRight fun a => Fintype.equivOfCardEq (hc a)).trans
      (Equiv.sigmaFiberEquiv x))
  exact ⟨e, funext fun i => ((Fintype.equivOfCardEq (hc (y i))) ⟨i, rfl⟩).property⟩

def raw (n : ℕ) (x : Fin (n + 1) → F) (y : Fin n → F) : FreeZerolessAb F :=
  Quot.mk _ ⟨n, x, y⟩

theorem raw_eq {n m : ℕ} {x : Fin (n + 1) → F} {y : Fin n → F}
    {u : Fin (m + 1) → F} {v : Fin m → F}
    (hp : bag x = bag u) (hq : bag y = bag v) : raw n x y = raw m u v := by
  have h : n = m := by simpa using congrArg Multiset.card hq
  subst m
  obtain ⟨e, he⟩ := perm_bag hp.symm
  obtain ⟨d, hd⟩ := perm_bag hq.symm
  exact (he ▸ (Quot.sound (FreeHeapRel.perm_pos n u y e))).trans
    (hd ▸ (Quot.sound (FreeHeapRel.perm_neg n u v d)))

theorem pad (n : ℕ) (x : Fin (n + 1) → F) (y : Fin n → F) (s : Multiset F) :
    ∃ (m : ℕ) (u : Fin (m + 1) → F) (v : Fin m → F),
      raw m u v = raw n x y ∧ bag u = bag x + s ∧ bag v = bag y + s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨n, x, y, rfl, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨m, u, v, he, hu, hv⟩ := ih
    refine ⟨m + 1, Fin.snoc u a, Fin.snoc v a, ?_, ?_, ?_⟩
    · exact (Quot.sound (FreeHeapRel.snoc_pair m u v a)).symm.trans he
    all_goals simp only [bag_snoc, hu, hv, ← Multiset.singleton_add]; ac_rfl

theorem realize (p q : Multiset F) (h : p.card = q.card + 1) :
    ∃ (x : Fin (q.card + 1) → F) (y : Fin q.card → F), bag x = p ∧ bag y = q := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep p
  obtain ⟨q, rfl⟩ := Quotient.exists_rep q
  change p.length = q.length + 1 at h
  refine ⟨p.get ∘ Fin.cast h.symm, q.get, ?_, by simp [bag]⟩
  exact congrArg (fun l : List F => (l : Multiset F))
    ((List.ofFn_congr h p.get).symm.trans (List.ofFn_get p))

abbrev G (F : Type) := Algebra.GrothendieckAddGroup (Multiset F)

def eval : FreeZerolessAb F → G F :=
  Quot.lift (fun ⟨_, x, y⟩ => of (bag x) - of (bag y)) (by
    intro a b h
    cases h with
    | perm_pos n x y e => exact congrArg (fun a => of a - of (bag y)) (bag_perm x e)
    | perm_neg n x y e => exact congrArg (fun a => of (bag x) - of a) (bag_perm y e)
    | snoc_pair n x y a => simp only [bag_snoc, map_add]; abel)

@[simp] theorem eval_raw (n : ℕ) (x : Fin (n + 1) → F) (y : Fin n → F) :
    eval (raw n x y) = of (bag x) - of (bag y) := rfl

@[simp] theorem eval_pure (a : F) : eval (freeHeapPure a) = of ({a} : Multiset F) := by
  change of (bag fun _ : Fin 1 => a) - of (bag (Fin.elim0 : Fin 0 → F)) = _
  simp [bag, List.ofFn_succ, List.ofFn_zero]

theorem eval_injective : Function.Injective (eval (F := F)) := by
  rintro ⟨n, x, y⟩ ⟨m, u, v⟩ h
  change of (bag x) - of (bag y) = of (bag u) - of (bag v) at h
  have hp : bag x + bag v = bag u + bag y := of_injective (by
    simp only [map_add]; exact sub_eq_sub_iff_add_eq_add.mp h)
  obtain ⟨i, x', y', ex, px, py⟩ := pad n x y (bag v)
  obtain ⟨j, u', v', eu, pu, pv⟩ := pad m u v (bag y)
  exact ex.symm.trans ((raw_eq (by rw [px, pu, hp]) (by rw [py, pv, add_comm])).trans eu)

theorem eval_closed (a b c : FreeZerolessAb F) :
    ∃ z, eval z = eval a - eval b + eval c := by
  rcases a with ⟨n, x, y⟩
  rcases b with ⟨m, u, v⟩
  rcases c with ⟨k, w, t⟩
  let p := bag x + bag v + bag w
  let q := bag y + bag u + bag t
  obtain ⟨i, j, hi, hj⟩ := realize p q (by simp [p, q, Multiset.card_add]; omega)
  refine ⟨raw q.card i j, ?_⟩
  change of (bag i) - of (bag j) =
    of (bag x) - of (bag y) - (of (bag u) - of (bag v)) + (of (bag w) - of (bag t))
  simp only [hi, hj, p, q, map_add]
  abel

def groupHeap (A : Type) [AddCommGroup A] : ZerolessAbGroup A where
  tern x y z := x - y + z
  tern_right_id := sub_add_cancel
  tern_comm := by intros; abel
  tern_assoc := by intros; abel

abbrev heapGroup {H : Type} (Z : ZerolessAbGroup H) (o : H) : AddCommGroup H := by
  letI : Add H := ⟨fun x y => Z.tern x o y⟩
  letI : Zero H := ⟨o⟩
  letI : Neg H := ⟨fun x => Z.tern o x o⟩
  exact { AddGroup.ofLeftAxioms (fun a b c => Z.tern_assoc a o b o c)
    (fun x => (Z.tern_comm o o x).trans (Z.tern_right_id x o))
    (fun x => by change Z.tern (Z.tern o x o) o x = o
                 rw [Z.tern_assoc, Z.tern_comm o o x, Z.tern_right_id, Z.tern_right_id]) with
    add_comm := fun a b => Z.tern_comm a o b }

theorem heapGroup_tern {H : Type} (Z : ZerolessAbGroup H) (o x y z : H) :
    letI := heapGroup Z o
    x - y + z = Z.tern x y z := by
  change Z.tern (Z.tern x o (Z.tern o y o)) o z = _
  have h (a : H) : Z.tern o o a = a := (Z.tern_comm o o a).trans (Z.tern_right_id a o)
  simp only [Z.tern_assoc, h]
  rw [← Z.tern_assoc x o o y z, Z.tern_right_id]

def bagHom {A : Type} [AddCommGroup A] (g : F → A) : Multiset F →+ A where
  toFun s := (s.map g).sum
  map_zero' := by simp
  map_add' s t := by simp [Multiset.map_add]

@[simp] theorem lift_of {A : Type} [AddCommGroup A] (g : F → A) (s : Multiset F) :
    lift (bagHom g) (of s) = (s.map g).sum :=
  congrArg (fun f : Multiset F →+ A => f s) (lift.symm_apply_apply (bagHom g))

theorem bag_sum {A : Type} [AddCommGroup A] (g : F → A) {n : ℕ} (x : Fin n → F) :
    ((bag x).map g).sum = ∑ i, g (x i) := by
  simp only [bag, ← Fin.univ_val_map, Multiset.map_map]
  rfl

theorem heap_extension {H : Type} (ZH : ZerolessAbGroup H) (g : F → H)
    (Z : ZerolessAbGroup (FreeZerolessAb F))
    (ht : ∀ a b c, eval (Z.tern a b c) = eval a - eval b + eval c) :
    ∃! Φ : FreeZerolessAb F → H,
      (∀ a b c, Φ (Z.tern a b c) = ZH.tern (Φ a) (Φ b) (Φ c)) ∧
      (∀ x, Φ (freeHeapPure x) = g x) := by
  classical
  by_cases h : Nonempty F
  · obtain ⟨o⟩ := h
    letI := heapGroup ZH (g o)
    let Φ : FreeZerolessAb F → H := lift (bagHom g) ∘ eval
    have hΦ (a b c) : Φ (Z.tern a b c) = ZH.tern (Φ a) (Φ b) (Φ c) := by
      simp only [Φ, Function.comp_apply, ht, map_sub, map_add, heapGroup_tern]
    have hp (x) : Φ (freeHeapPure x) = g x := by
      simp only [Φ, Function.comp_apply, eval_pure, lift_of, Multiset.map_singleton,
        Multiset.sum_singleton]
    refine ⟨Φ, ⟨hΦ, hp⟩, ?_⟩
    · intro Ψ hΨ
      funext a
      rcases a with ⟨n, x, y⟩
      change Ψ (raw n x y) = Φ (raw n x y)
      induction n with
      | zero =>
        have he : raw 0 x y = freeHeapPure (x 0) := eval_injective (by
          simp [bag, List.ofFn_succ, List.ofFn_zero])
        rw [he, hΨ.2, hp]
      | succ n ih =>
        let r := raw n (Fin.init x) (Fin.init y)
        let p := freeHeapPure (x (Fin.last _))
        let q := freeHeapPure (y (Fin.last _))
        have he : raw (n + 1) x y = Z.tern r q p := eval_injective (by
          rw [ht]
          conv_lhs => rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y]
          simp only [r, p, q, eval_raw, eval_pure, bag_snoc, map_add]
          abel)
        rw [he, hΨ.1, hΦ, show Ψ r = Φ r from ih _ _]
        dsimp only [p, q]
        rw [hΨ.2, hΨ.2, hp, hp]
  · haveI : IsEmpty (FreeZerolessAb F) :=
      ⟨fun a => Quot.ind (fun ⟨_, x, _⟩ => h ⟨x 0⟩) a⟩
    exact ⟨isEmptyElim, ⟨fun a => isEmptyElim a, fun x => (h ⟨x⟩).elim⟩,
      fun _ _ => Subsingleton.elim _ _⟩

end OMA.P_mo_195987

open OMA.P_mo_195987

theorem OMA.solution : type_of% @OMA.S_mo_195987.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f s hs
    refine ⟨fun _ => rfl, fun y n => ?_, ?_⟩
    · induction n with
      | zero => congr 3; funext i; exact Fin.elim0 i
      | succ n ih =>
        refine Eq.trans ?_ (Eq.trans (Quot.sound (FiberSPRel.snoc_base y n _)).symm ih)
        congr 3
        funext i
        exact Fin.lastCases (by simp) (fun i => by simp) i
    · intro M _ φ hφ
      let Φ : FiberSP f s hs → Σ y, M y := Quot.lift
        (fun ⟨y, _, v⟩ => ⟨y, ∑ i, φ y (v i)⟩) (by
          intro a b h
          cases h with
          | perm y n v e => exact congrArg (Sigma.mk y) (Equiv.sum_comp e (φ y ∘ v))
          | snoc_base y n v =>
            apply congrArg (Sigma.mk y)
            rw [Fin.sum_univ_castSucc]
            simp [hφ])
      refine ⟨Φ, ⟨fun _ _ _ => rfl, ?_, ?_⟩, ?_⟩
      · intro y
        change Sigma.mk y (∑ i : Fin 0, φ y (Fin.elim0 i)) = _
        simp
      · intro y x
        change Sigma.mk y (∑ _i : Fin 1, φ y x) = _
        simp
      · intro Ψ h
        funext a
        refine Quot.ind (β := fun a => Ψ a = Φ a) ?_ a
        rintro ⟨y, n, v⟩
        exact h.1 y n v
  · intro F
    let d (x : Option F) : ℕ := match x with | none => 0 | some _ => 1
    let D : FiberSP (disjointBaseProj F) (disjointBaseSec F) (fun _ => rfl) → ℕ :=
      Quot.lift (fun ⟨_, _, v⟩ => ∑ i, d (v i).1) (by
        intro a b h
        cases h with
        | perm y n v e => exact Equiv.sum_comp e (fun i => d (v i).1)
        | snoc_base y n v => dsimp; rw [Fin.sum_univ_castSucc]; simp [d, disjointBaseSec])
    refine ⟨D, by change (∑ _ : Fin 0, _) = 0; simp, fun _ _ => rfl, ?_, ?_⟩
    · intro n v w h
      change (∑ i, d (v i).1) = ∑ i, d (w i).1
      apply Finset.sum_congr rfl
      intro i _
      specialize h i
      cases hv : (v i).1 <;> cases hw : (w i).1 <;> simp_all [d]
    · rintro ⟨a⟩ k
      refine ⟨Quot.mk _ ⟨(), k, fun _ => ⟨some a, rfl⟩⟩, ?_⟩
      change (∑ _ : Fin k, (1 : ℕ)) = k
      simp
  · intro H Z
    have hl (x y : H) : Z.tern y y x = x :=
      (Z.tern_comm y y x).trans (Z.tern_right_id x y)
    refine ⟨fun y => ⟨fun a b c => Z.tern_assoc a y b y c, fun a b => Z.tern_comm a y b,
      fun a => ⟨Z.tern_right_id a y, hl a y⟩, fun a => ?_⟩,
      fun y₁ y₂ => ⟨fun x => ?_, fun x => ?_, hl y₂ y₁, fun a b => ?_⟩⟩
    · have h : Z.tern a y (Z.tern y a y) = y := by
        rw [← Z.tern_assoc, Z.tern_right_id, Z.tern_comm a a y, Z.tern_right_id]
      exact ⟨h, (Z.tern_comm _ _ _).trans h⟩
    all_goals simp only [Z.tern_assoc, hl, Z.tern_right_id]
  · intro A _
    exact ⟨(groupHeap A).tern_right_id, (groupHeap A).tern_comm, (groupHeap A).tern_assoc⟩
  · intro F
    let t (a b c : FreeZerolessAb F) := Classical.choose (eval_closed a b c)
    have ht (a b c : FreeZerolessAb F) : eval (t a b c) = eval a - eval b + eval c :=
      Classical.choose_spec (eval_closed a b c)
    let Z : ZerolessAbGroup (FreeZerolessAb F) :=
      ⟨t, by intros; apply eval_injective; simp [ht],
        by intros; apply eval_injective; simp only [ht]; abel,
        by intros; apply eval_injective; simp only [ht]; abel⟩
    refine ⟨Z, fun H ZH g => heap_extension ZH g Z ht, ?_⟩
    intro o A _ g hg
    let ψ : FreeZerolessAb F → A := lift (bagHom g) ∘ eval
    have hp (x) : ψ (freeHeapPure x) = g x := by
      simp only [ψ, Function.comp_apply, eval_pure, lift_of, Multiset.map_singleton,
        Multiset.sum_singleton]
    have hr (n : ℕ) (x : Fin (n + 1) → F) (y : Fin n → F) :
        ψ (raw n x y) = (∑ i, g (x i)) - (∑ j, g (y j)) := by
      simp only [ψ, Function.comp_apply, eval_raw, map_sub, lift_of, bag_sum]
    refine ⟨ψ, ⟨(hp o).trans hg, ?_, hp, hr⟩, ?_⟩
    · intro a b
      change lift (bagHom g) (eval (t a (freeHeapPure o) b)) = ψ a + ψ b
      rw [ht, map_add, map_sub, show lift (bagHom g) (eval (freeHeapPure o)) = 0
        from (hp o).trans hg, sub_zero]
      rfl
    · intro χ hχ
      funext a
      rcases a with ⟨n, x, y⟩
      exact (hχ.2.2.2 n x y).trans (hr n x y).symm
