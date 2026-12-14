import OMAStatements.S_mo_496911
import Mathlib

open OMA.S_mo_496911
open scoped BigOperators IsMulCommutative

namespace OMA.P_mo_496911

theorem ext {k m n : Nat} {f g : BoxMorph k m n}
    (hf : f.fn = g.fn) (hl : f.lab = g.lab) : f = g := by
  cases f; cases g; cases hf; cases hl; rfl

@[simp] theorem on {k m n p : Nat} (g : BoxMorph k n p) (f : BoxMorph k m n) (y : Fin n) :
    (boxComp g f).lab (g.fn y) = f.lab y := by
  cases h : findPreimage g.fn (g.fn y) with
  | inl z =>
    obtain ⟨z,hz⟩ := z
    simp only [boxComp, h]
    rw [g.inj hz]
  | inr hnone => exact (hnone y rfl).elim

theorem off {k m n p : Nat} (g : BoxMorph k n p) (f : BoxMorph k m n) (z : Fin p)
    (hz : ∀ y, g.fn y ≠ z) : (boxComp g f).lab z = g.lab z := by
  cases h : findPreimage g.fn z with
  | inl y => exact (hz y.val y.property).elim
  | inr hnone => simp [boxComp, h]

@[simp] theorem lab_range {k m n : Nat} (f : BoxMorph k m n) (x : Fin m) :
    f.lab (f.fn x) = none := (f.lab_spec _).mp ⟨x, rfl⟩

theorem unitLaw (k m n : Nat) (f : BoxMorph k m n) :
    boxComp (boxId k n) f = f ∧ boxComp f (boxId k m) = f := by
  constructor
  · apply ext
    · rfl
    · funext z
      exact on (boxId k n) f z
  · apply ext
    · rfl
    · funext z
      by_cases h : ∃ y, f.fn y = z
      · obtain ⟨y, rfl⟩ := h
        simp [on, boxId]
      · exact off _ _ _ (by simpa using h)

theorem assocLaw (k m n p q : Nat) (h : BoxMorph k p q) (g : BoxMorph k n p)
    (f : BoxMorph k m n) : boxComp h (boxComp g f) = boxComp (boxComp h g) f := by
  apply ext
  · rfl
  funext z
  by_cases hz : ∃ y, h.fn y = z
  · obtain ⟨y, rfl⟩ := hz
    by_cases hy : ∃ x, g.fn x = y
    · obtain ⟨x, rfl⟩ := hy
      exact (on h _ _).trans ((on g f x).trans (on (boxComp h g) f x).symm)
    · rw [on, off g f _ (by simpa using hy), off (boxComp h g) f]
      · exact (on h g y).symm
      · exact fun x hx => hy ⟨x, h.inj hx⟩
  · rw [off h _ _ (by simpa using hz), off (boxComp h g) f, off h g _ (by simpa using hz)]
    exact fun x hx => hz ⟨g.fn x, hx⟩

theorem zeroLab {m n : Nat} (f : BoxMorph 0 m n) (y : Fin n) : f.lab y = none := by
  cases h : f.lab y with
  | none => rfl
  | some a => exact Fin.elim0 a

theorem zeroSurj {m n : Nat} (f : BoxMorph 0 m n) : Function.Surjective f.fn :=
  fun y => (f.lab_spec y).mpr (zeroLab f y)

noncomputable def zeroEquiv (n : Nat) : BoxMorph 0 n n ≃ Equiv.Perm (Fin n) where
  toFun f := Equiv.ofBijective f.fn ⟨f.inj, zeroSurj f⟩
  invFun e := ⟨e, e.injective, fun _ => none, fun y => ⟨fun _ => rfl, fun _ => e.surjective y⟩⟩
  left_inv f := ext rfl (funext fun y => (zeroLab f y).symm)
  right_inv e := Equiv.ext fun _ => rfl

theorem emptyExt {k n : Nat} {f g : BoxMorph k 0 n} (h : ∀ y, f.lab y = g.lab y) :
    f = g := ext (funext (fun x => Fin.elim0 x)) (funext h)

theorem emptySome {k n : Nat} (f : BoxMorph k 0 n) (y : Fin n) : ∃ a, f.lab y = some a := by
  cases h : f.lab y with
  | some a => exact ⟨a, rfl⟩
  | none =>
    obtain ⟨x, _⟩ := (f.lab_spec y).mpr h
    exact Fin.elim0 x

def insertMorph {k n : Nat} (p : Fin (n+1)) (a : Fin k) : BoxMorph k n (n+1) where
  fn := p.succAbove
  inj := Fin.succAbove_right_injective
  lab y := if y = p then some a else none
  lab_spec y := by
    rw [Fin.exists_succAbove_eq_iff]
    by_cases h : y = p <;> simp [h]

def pointMorph {k n : Nat} (p : Fin (n+1)) (a : Fin k) : BoxMorph k 1 (n+1) where
  fn := fun _ => p
  inj := fun _ _ _ => Subsingleton.elim _ _
  lab y := if y = p then none else some a
  lab_spec y := by
    by_cases h : y = p
    · subst y; simp
    · simp [h, Ne.symm h]

theorem mapInsert {k : Nat} {hk : 0 < k} {G : Type} [Group G]
    (F : BoxFunctorToGroup k G) (hF : ∀ n, F.map (allZeroMorph k hk n) = 1)
    {n : Nat} (p : Fin (n+1)) (a : Fin k) :
    F.map (insertMorph p a) = F.map (singleLabelMorph k a) := by
  let E := pointMorph p (⟨0,hk⟩ : Fin k)
  have key (b : Fin k) :
      boxComp (insertMorph p b) (allZeroMorph k hk n) =
      boxComp E (singleLabelMorph k b) := by
    apply emptyExt
    intro y
    by_cases hy : y = p
    · subst y
      rw [off _ _ _ (Fin.succAbove_ne p), show p = E.fn 0 by rfl, on]
      simp [E, insertMorph, singleLabelMorph]
    · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hy
      change (boxComp (insertMorph p b) _).lab ((insertMorph p b).fn x) = _
      rw [on, off E _ _ (fun _ => Ne.symm (Fin.succAbove_ne p x))]
      simp [E, pointMorph, allZeroMorph, Fin.succAbove_ne]
  have hz : boxComp E (singleLabelMorph k ⟨0,hk⟩) = allZeroMorph k hk (n+1) := by
    apply emptyExt
    intro y
    by_cases hy : y = p
    · subst y
      rw [show p = E.fn 0 by rfl, on]; rfl
    · rw [off E _ _ (fun _ => Ne.symm hy)]
      simp [E, pointMorph, allZeroMorph, hy]
  have he := congrArg (fun f => F.map f) hz
  change F.map (boxComp E (singleLabelMorph k ⟨0,hk⟩)) = _ at he
  have hs : F.map (singleLabelMorph k ⟨0,hk⟩) = 1 := hF 1
  rw [F.map_comp, hs, mul_one, hF] at he
  have h := congrArg (fun f => F.map f) (key a)
  change F.map (boxComp (insertMorph p a) (allZeroMorph k hk n)) = _ at h
  simpa only [F.map_comp, hF, mul_one, he, one_mul] using h

theorem commuting {k : Nat} {hk : 0 < k} {G : Type} [Group G]
    (F : BoxFunctorToGroup k G) (hF : ∀ n, F.map (allZeroMorph k hk n) = 1)
    (a b : Fin k) :
    F.map (singleLabelMorph k a) * F.map (singleLabelMorph k b) =
    F.map (singleLabelMorph k b) * F.map (singleLabelMorph k a) := by
  have h : boxComp (insertMorph (0 : Fin 2) a) (singleLabelMorph k b) =
      boxComp (insertMorph (1 : Fin 2) b) (singleLabelMorph k a) := by
    apply emptyExt
    intro y
    fin_cases y
    · rw [off _ _ _ (Fin.succAbove_ne 0)]
      change (insertMorph (0 : Fin 2) a).lab 0 =
        (boxComp (insertMorph (1 : Fin 2) b) (singleLabelMorph k a)).lab ((insertMorph (1 : Fin 2) b).fn 0)
      rw [on]; simp [insertMorph, singleLabelMorph]
    · change (boxComp (insertMorph (0 : Fin 2) a) (singleLabelMorph k b)).lab 1 =
        (boxComp (insertMorph (1 : Fin 2) b) (singleLabelMorph k a)).lab 1
      rw [off (insertMorph (1 : Fin 2) b) _ _ (Fin.succAbove_ne 1)]
      change (boxComp (insertMorph (0 : Fin 2) a) (singleLabelMorph k b)).lab ((insertMorph (0 : Fin 2) a).fn 0) =
        (insertMorph (1 : Fin 2) b).lab 1
      rw [on]; simp [insertMorph, singleLabelMorph]
  have H := congrArg (fun f => F.map f) h
  simpa only [F.map_comp, mapInsert F hF] using H

theorem uniqueFunctor {k : Nat} {hk : 0 < k} {G : Type} [Group G]
    (F H : BoxFunctorToGroup k G)
    (hF : ∀ n, F.map (allZeroMorph k hk n) = 1)
    (hH : ∀ n, H.map (allZeroMorph k hk n) = 1)
    (ha : ∀ a, F.map (singleLabelMorph k a) = H.map (singleLabelMorph k a)) : F = H := by
  have h : ∀ n (f : BoxMorph k 0 n), F.map f = H.map f := by
    intro n
    induction n with
    | zero =>
      intro f
      have he : f = boxId k 0 := emptyExt (fun y => Fin.elim0 y)
      rw [he, F.map_id, H.map_id]
    | succ n ih =>
      intro f
      let p := Fin.last n
      obtain ⟨a, ha'⟩ := emptySome f p
      let r : BoxMorph k 0 n := ⟨Fin.elim0, (fun x => Fin.elim0 x), fun y => f.lab (p.succAbove y),
        fun y => ⟨fun ⟨x,_⟩ => Fin.elim0 x, fun hh => by
          obtain ⟨b,hb⟩ := emptySome f (p.succAbove y)
          rw [hb] at hh
          contradiction⟩⟩
      have he : boxComp (insertMorph p a) r = f := by
        apply emptyExt
        intro y
        by_cases hy : y = p
        · subst y
          rw [off _ _ _ (Fin.succAbove_ne p)]
          simpa [insertMorph] using ha'.symm
        · obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq hy
          change (boxComp (insertMorph p a) r).lab ((insertMorph p a).fn x) = _
          rw [on]
      rw [← he, F.map_comp, H.map_comp, mapInsert F hF, mapInsert H hH, ih, ha]
  have hm : @F.map = @H.map := by
    funext m n f
    have hf := h n (boxComp f (allZeroMorph k hk m))
    simpa only [F.map_comp, H.map_comp, hF, hH, mul_one] using hf
  cases F; cases H; cases hm; rfl

theorem prodComp {k m n p : Nat} {M : Type} [CommMonoid M] (w : Option (Fin k) → M)
    (hw : w none = 1) (g : BoxMorph k n p) (f : BoxMorph k m n) :
    (∏ z, w ((boxComp g f).lab z)) = (∏ z, w (g.lab z)) * ∏ y, w (f.lab y) := by
  classical
  let L (z : Fin p) := match findPreimage g.fn z with
    | PSum.inl y => w (f.lab y.val)
    | PSum.inr _ => 1
  have hL (y : Fin n) : L (g.fn y) = w (f.lab y) := by
    dsimp [L]
    split
    · rename_i z h
      rw [g.inj z.property]
    · rename_i hnone h
      exact (hnone y rfl).elim
  have hO (z : Fin p) (hz : ∀ y, g.fn y ≠ z) : L z = 1 := by
    dsimp [L]
    split
    · rename_i y h
      exact (hz y.val y.property).elim
    · rfl
  calc
    _ = ∏ z, (w (g.lab z) * L z) := by
      apply Finset.prod_congr rfl
      intro z _
      by_cases hz : ∃ y, g.fn y = z
      · obtain ⟨y,rfl⟩ := hz
        rw [on, lab_range, hw, hL, one_mul]
      · rw [off _ _ _ (by simpa using hz), hO _ (by simpa using hz), mul_one]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Fintype.prod_subset (s := Finset.univ.image g.fn) (f := L)]
      · rw [Finset.prod_image g.inj.injOn]
        exact Finset.prod_congr rfl (fun y _ => hL y)
      · intro z hz
        apply Classical.byContradiction
        intro hn
        apply hz
        apply hO
        intro y hy
        exact hn (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩)

theorem existsFunctor (k : Nat) (hk : 0 < k) (G : Type) [Group G] (g : Fin k → G)
    (h0 : g ⟨0,hk⟩ = 1) (hc : ∀ a b, g a * g b = g b * g a) :
    ∃ F : BoxFunctorToGroup k G, (∀ n, F.map (allZeroMorph k hk n) = 1) ∧
      ∀ a, F.map (singleLabelMorph k a) = g a := by
  let S := Submonoid.closure (Set.range g)
  letI : IsMulCommutative S := Submonoid.isMulCommutative_closure G (by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact hc a b)
  let w : Option (Fin k) → S := fun o => match o with
    | none => 1
    | some a => ⟨g a, Submonoid.subset_closure ⟨a,rfl⟩⟩
  have hw : w none = 1 := rfl
  let F : BoxFunctorToGroup k G := {
    map := fun f => (∏ z, w (f.lab z) : S)
    map_id := fun n => by simp [boxId, hw]
    map_comp := fun h f => congrArg Subtype.val (prodComp w hw h f) }
  refine ⟨F, ?_, ?_⟩
  · intro n
    have h : w (some ⟨0,hk⟩) = 1 := Subtype.ext h0
    simp [F, allZeroMorph, h]
  · intro a
    simp [F, singleLabelMorph, w]

end OMA.P_mo_496911

open OMA.P_mo_496911

theorem OMA.solution : type_of% @OMA.S_mo_496911.main := by
  refine ⟨unitLaw, assocLaw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m n ⟨f⟩
    have h1 := Fintype.card_le_of_injective f.fn f.inj
    have h2 := Fintype.card_le_of_surjective f.fn (zeroSurj f)
    simpa using le_antisymm h1 h2
  · intro n
    refine ⟨zeroEquiv n, Equiv.ext (fun _ => rfl), fun f g => Equiv.ext (fun _ => rfl)⟩
  · intro n
    refine ⟨allZeroMorph 1 (by decide) n, fun g => emptyExt (fun y => ?_)⟩
    obtain ⟨a, ha⟩ := emptySome g y
    rw [ha]
    congr
    exact Subsingleton.elim _ _
  · intro k hk G _ F hF
    exact ⟨hF 1, commuting F hF⟩
  · intro k hk G _ g h0 hc
    obtain ⟨F,hF,hg⟩ := existsFunctor k hk G g h0 hc
    exact ⟨F, ⟨hF,hg⟩, fun H ⟨hH,hg'⟩ => uniqueFunctor H F hH hF (fun a => (hg' a).trans (hg a).symm)⟩
  · intro k hk
    let g : Fin k → Multiplicative ℤ := fun a => if a.val = 0 then 1 else Multiplicative.ofAdd 1
    obtain ⟨F,hF,hg⟩ := existsFunctor k (by omega) (Multiplicative ℤ) g (by simp [g]) (fun a b => mul_comm _ _)
    refine ⟨Multiplicative ℤ, inferInstance, F, hF, singleLabelMorph k ⟨1, by omega⟩, ?_⟩
    rw [hg]
    change Multiplicative.ofAdd (1 : ℤ) ≠ 1
    decide
