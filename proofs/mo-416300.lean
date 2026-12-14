import OMAStatements.S_mo_416300
import Mathlib

namespace LabS
open OMA.S_mo_416300
/-- the element of the totalization in degree n that is x in bidegree (p, q) and zero in every other bidegree -/
def delta {R : RawGrRing} (M : RawBiGrComplex R) (p q n : Int) (x : (M.comp p q).car) :
    (totComp M n).car :=
  fun p' q' _ => if h : p = p' ∧ q = q' then
    cast (congrArg₂ (fun a b => (M.comp a b).car) h.1 h.2) x else (M.comp p' q').zero
end LabS

namespace LabG
open OMA.S_mo_416300
theorem add_zero :
    ∀ {A : RawAbGrp}, IsAbGrp A → ∀ x : A.car, A.add x A.zero = x := by
  intro A hA x
  exact (hA.add_comm x A.zero).trans (hA.zero_add x)

theorem neg_add :
    ∀ {A : RawAbGrp}, IsAbGrp A → ∀ x : A.car, A.add (A.neg x) x = A.zero := by
  intro A hA x
  exact (hA.add_comm (A.neg x) x).trans (hA.add_neg x)

theorem neg_zero :
    ∀ {A : RawAbGrp}, IsAbGrp A → A.neg A.zero = A.zero := by
  intro A hA
  exact (hA.zero_add (A.neg A.zero)).symm.trans (hA.add_neg A.zero)

theorem neg_neg :
    ∀ {A : RawAbGrp}, IsAbGrp A → ∀ x : A.car, A.neg (A.neg x) = x := by
  intro A hA x
  calc A.neg (A.neg x) = A.add A.zero (A.neg (A.neg x)) := (hA.zero_add _).symm
    _ = A.add (A.add x (A.neg x)) (A.neg (A.neg x)) := by rw [hA.add_neg x]
    _ = A.add x (A.add (A.neg x) (A.neg (A.neg x))) := hA.add_assoc _ _ _
    _ = A.add x A.zero := by rw [hA.add_neg (A.neg x)]
    _ = x := LabG.add_zero hA x

theorem neg_add_distrib :
    ∀ {A : RawAbGrp}, IsAbGrp A → ∀ x y : A.car, A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  intro A hA x y
  have key : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [hA.add_assoc (A.neg x) (A.neg y) (A.add x y), hA.add_comm x y,
      ← hA.add_assoc (A.neg y) y x, LabG.neg_add hA y, hA.zero_add x, LabG.neg_add hA x]
  calc A.neg (A.add x y) = A.add A.zero (A.neg (A.add x y)) := (hA.zero_add _).symm
    _ = A.add (A.add (A.add (A.neg x) (A.neg y)) (A.add x y)) (A.neg (A.add x y)) := by rw [key]
    _ = A.add (A.add (A.neg x) (A.neg y)) (A.add (A.add x y) (A.neg (A.add x y))) :=
      hA.add_assoc _ _ _
    _ = A.add (A.add (A.neg x) (A.neg y)) A.zero := by rw [hA.add_neg (A.add x y)]
    _ = A.add (A.neg x) (A.neg y) := LabG.add_zero hA _

theorem add_left_cancel :
    ∀ {A : RawAbGrp}, IsAbGrp A → ∀ x y z : A.car, A.add x y = A.add x z → y = z := by
  intro A hA x y z h
  calc y = A.add A.zero y := (hA.zero_add y).symm
    _ = A.add (A.add (A.neg x) x) y := by rw [LabG.neg_add hA x]
    _ = A.add (A.neg x) (A.add x y) := hA.add_assoc _ _ _
    _ = A.add (A.neg x) (A.add x z) := by rw [h]
    _ = A.add (A.add (A.neg x) x) z := (hA.add_assoc _ _ _).symm
    _ = A.add A.zero z := by rw [LabG.neg_add hA x]
    _ = z := hA.zero_add z

theorem eq_of_sub_zero :
    ∀ {A : RawAbGrp}, IsAbGrp A → ∀ x y : A.car, A.add x (A.neg y) = A.zero → x = y := by
  intro A hA x y h
  calc x = A.add x A.zero := (LabG.add_zero hA x).symm
    _ = A.add x (A.add (A.neg y) y) := by rw [LabG.neg_add hA y]
    _ = A.add (A.add x (A.neg y)) y := (hA.add_assoc _ _ _).symm
    _ = A.add A.zero y := by rw [h]
    _ = y := hA.zero_add y

theorem map_zero :
    ∀ {A B : RawAbGrp}, IsAbGrp A → IsAbGrp B → ∀ f : A.car → B.car,
      (∀ x y, f (A.add x y) = B.add (f x) (f y)) → f A.zero = B.zero := by
  intro A B hA hB f hf
  apply LabG.add_left_cancel hB (f A.zero)
  calc B.add (f A.zero) (f A.zero) = f (A.add A.zero A.zero) := (hf _ _).symm
    _ = f A.zero := by rw [hA.zero_add A.zero]
    _ = B.add (f A.zero) B.zero := (LabG.add_zero hB _).symm

theorem map_neg :
    ∀ {A B : RawAbGrp}, IsAbGrp A → IsAbGrp B → ∀ f : A.car → B.car,
      (∀ x y, f (A.add x y) = B.add (f x) (f y)) → ∀ x, f (A.neg x) = B.neg (f x) := by
  intro A B hA hB f hf x
  apply LabG.add_left_cancel hB (f x)
  calc B.add (f x) (f (A.neg x)) = f (A.add x (A.neg x)) := (hf _ _).symm
    _ = f A.zero := by rw [hA.add_neg x]
    _ = B.zero := LabG.map_zero hA hB f hf
    _ = B.add (f x) (B.neg (f x)) := (hB.add_neg _).symm

theorem sign_zero :
    ∀ {A : RawAbGrp}, IsAbGrp A → ∀ k : Int, signAct A k A.zero = A.zero := by
  intro A hA k
  unfold signAct
  by_cases hk : k % 2 = 0
  · rw [if_pos hk]
  · rw [if_neg hk]
    exact LabG.neg_zero hA

theorem sign_add :
    ∀ {A : RawAbGrp}, IsAbGrp A → ∀ (k : Int) (x y : A.car),
      signAct A k (A.add x y) = A.add (signAct A k x) (signAct A k y) := by
  intro A hA k x y
  unfold signAct
  by_cases hk : k % 2 = 0
  · rw [if_pos hk, if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk, if_neg hk]
    exact LabG.neg_add_distrib hA x y

theorem sign_neg :
    ∀ {A : RawAbGrp}, IsAbGrp A → ∀ (k : Int) (x : A.car),
      signAct A k (A.neg x) = A.neg (signAct A k x) := by
  intro A _ k x
  unfold signAct
  by_cases hk : k % 2 = 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk]

theorem sign_sign :
    ∀ {A : RawAbGrp}, IsAbGrp A → ∀ (k : Int) (x : A.car), signAct A k (signAct A k x) = x := by
  intro A hA k x
  unfold signAct
  by_cases hk : k % 2 = 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk]
    exact LabG.neg_neg hA x

theorem sign_mul :
    ∀ {A : RawAbGrp}, IsAbGrp A → ∀ (i j k : Int), i + j = k → ∀ x : A.car,
      signAct A i (signAct A j x) = signAct A k x := by
  intro A hA i j k h x
  unfold signAct
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
  · have hk : k % 2 = 0 := by omega
    rw [if_pos hi, if_pos hj, if_pos hk]
  · have hk : ¬ k % 2 = 0 := by omega
    rw [if_pos hi, if_neg hj, if_neg hk]
  · have hk : ¬ k % 2 = 0 := by omega
    rw [if_neg hi, if_pos hj, if_neg hk]
  · have hk : k % 2 = 0 := by omega
    rw [if_neg hi, if_neg hj, if_pos hk]
    exact LabG.neg_neg hA x

theorem sign_pred :
    ∀ {A : RawAbGrp}, IsAbGrp A → ∀ (k : Int) (x : A.car),
      signAct A (k - 1) x = signAct A k (A.neg x) := by
  intro A hA k x
  unfold signAct
  by_cases hk : k % 2 = 0
  · have hk' : ¬ (k - 1) % 2 = 0 := by omega
    rw [if_neg hk', if_pos hk]
  · have hk' : (k - 1) % 2 = 0 := by omega
    rw [if_pos hk', if_neg hk]
    exact (LabG.neg_neg hA x).symm

theorem sign_map :
    ∀ {A B : RawAbGrp}, IsAbGrp A → IsAbGrp B → ∀ f : A.car → B.car,
      (∀ x y, f (A.add x y) = B.add (f x) (f y)) → ∀ (k : Int) (x : A.car), f (signAct A k x) = signAct B k (f x) := by
  intro A B hA hB f hf k x
  unfold signAct
  by_cases hk : k % 2 = 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk]
    exact LabG.map_neg hA hB f hf x

theorem sign_inj :
    ∀ {A : RawAbGrp}, IsAbGrp A → ∀ (k : Int) (x y : A.car), signAct A k x = signAct A k y → x = y := by
  intro A hA k x y h
  have h2 := congrArg (signAct A k) h
  rw [LabG.sign_sign hA k x, LabG.sign_sign hA k y] at h2
  exact h2

theorem sign_tot :
    ∀ {R : RawGrRing} (M : RawBiGrComplex R) (n k : Int) (x : (totComp M n).car) (p q : Int) (h : p + q = n),
      signAct (totComp M n) k x p q h = signAct (M.comp p q) k (x p q h) := by
  intro R M n k x p q h
  unfold signAct
  by_cases hk : k % 2 = 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk] <;> rfl

theorem tot_isAb :
    ∀ {R : RawGrRing} (M : RawBiGrComplex R), (∀ p q : Int, IsAbGrp (M.comp p q)) →
      ∀ n : Int, IsAbGrp (totComp M n) := by
  intro R M hM n
  constructor
  · intro x y z
    funext p q h
    exact (hM p q).add_assoc (x p q h) (y p q h) (z p q h)
  · intro x
    funext p q h
    exact (hM p q).zero_add (x p q h)
  · intro x
    funext p q h
    exact (hM p q).add_neg (x p q h)
  · intro x y
    funext p q h
    exact (hM p q).add_comm (x p q h) (y p q h)

theorem delta_self :
    ∀ {R : RawGrRing} (M : RawBiGrComplex R) (p q n : Int) (h : p + q = n) (x : (M.comp p q).car),
      LabS.delta M p q n x p q h = x := by
  intro R M p q n h x
  show (if h : p = p ∧ q = q then
    cast (congrArg₂ (fun a b => (M.comp a b).car) h.1 h.2) x else (M.comp p q).zero) = x
  rw [dif_pos (⟨rfl, rfl⟩ : p = p ∧ q = q)] <;> rfl

theorem delta_ne :
    ∀ {R : RawGrRing} (M : RawBiGrComplex R) (p q n : Int) (x : (M.comp p q).car) (p' q' : Int)
      (h : p' + q' = n), ¬ (p = p' ∧ q = q') → LabS.delta M p q n x p' q' h = (M.comp p' q').zero := by
  intro R M p q n x p' q' h hne
  show (if h : p = p' ∧ q = q' then
    cast (congrArg₂ (fun a b => (M.comp a b).car) h.1 h.2) x else (M.comp p' q').zero) =
      (M.comp p' q').zero
  exact dif_neg hne

theorem delta_zero :
    ∀ {R : RawGrRing} (M : RawBiGrComplex R) (p q n : Int),
      LabS.delta M p q n (M.comp p q).zero = (totComp M n).zero := by
  intro R M p q n
  funext p' q' h
  by_cases hc : p = p' ∧ q = q'
  · obtain ⟨h1, h2⟩ := hc
    subst h1
    subst h2
    exact LabG.delta_self M _ _ n h _
  · exact LabG.delta_ne M p q n _ p' q' h hc

theorem delta_add :
    ∀ {R : RawGrRing} (M : RawBiGrComplex R), (∀ p q : Int, IsAbGrp (M.comp p q)) →
      ∀ (p q n : Int) (x y : (M.comp p q).car),
      LabS.delta M p q n ((M.comp p q).add x y) = (totComp M n).add (LabS.delta M p q n x) (LabS.delta M p q n y) := by
  intro R M hM p q n x y
  funext p' q' h
  by_cases hc : p = p' ∧ q = q'
  · obtain ⟨h1, h2⟩ := hc
    subst h1
    subst h2
    have e1 := LabG.delta_self M _ _ n h ((M.comp _ _).add x y)
    have e2 := LabG.delta_self M _ _ n h x
    have e3 := LabG.delta_self M _ _ n h y
    exact e1.trans (congrArg₂ (M.comp _ _).add e2.symm e3.symm)
  · show LabS.delta M p q n ((M.comp p q).add x y) p' q' h =
      (M.comp p' q').add (LabS.delta M p q n x p' q' h) (LabS.delta M p q n y p' q' h)
    rw [LabG.delta_ne M p q n _ p' q' h hc, LabG.delta_ne M p q n _ p' q' h hc,
      LabG.delta_ne M p q n _ p' q' h hc]
    exact (LabG.add_zero (hM p' q') _).symm
end LabG

namespace LabT
open OMA.S_mo_416300

theorem tot_ext {R : RawGrRing} {M : RawBiGrComplex R} {n : Int} (x y : (totComp M n).car)
    (h : ∀ (p q : Int) (hpq : p + q = n), x p q hpq = y p q hpq) : x = y :=
  funext fun p => funext fun q => funext fun hpq => h p q hpq

theorem act_one_aux {R : RawGrRing} {M : RawBiGrComplex R} (hM : IsBiGrComplex M)
    (n p q0 q : Int) (hq : q0 = q) (h : 0 + q0 = q) (x : (totComp M n).car)
    (h1 : p + q0 = n) (h2 : p + q = n) :
    M.act 0 p q0 q h R.one (x p q0 h1) = x p q h2 := by
  subst hq
  exact hM.act_one p q0 h (x p q0 h1)

theorem act_mul_aux {R : RawGrRing} {M : RawBiGrComplex R} (hM : IsBiGrComplex M)
    (n i j ij p q a b c : Int) (hab : a = b) (hij : i + j = ij)
    (ha : ij + a = q) (hc : i + c = q) (hb : j + b = c)
    (r : (R.deg i).car) (s : (R.deg j).car) (x : (totComp M n).car)
    (h1 : p + a = n) (h2 : p + b = n) :
    M.act ij p a q ha (R.mul i j ij hij r s) (x p a h1) =
      M.act i p c q hc r (M.act j p b c hb s (x p b h2)) := by
  subst hab
  exact hM.act_mul i j ij p a c q hij hb ha hc r s (x p a h1)

theorem d_add_aux {R : RawGrRing} {M : RawBiGrComplex R} (hM : IsBiGrComplex M)
    (p' p q : Int) (hp : p' + 1 = p) (a b : (M.comp p' q).car) :
    signAct (M.comp p q) q (M.d p' p q hp ((M.comp p' q).add a b)) =
      (M.comp p q).add (signAct (M.comp p q) q (M.d p' p q hp a))
        (signAct (M.comp p q) q (M.d p' p q hp b)) := by
  rw [hM.d_add, LabG.sign_add (hM.isAb p q)]

theorem d_sq_aux {R : RawGrRing} {M : RawBiGrComplex R} (hM : IsBiGrComplex M)
    (p'' p' p q : Int) (h1 : p'' + 1 = p') (h2 : p' + 1 = p) (a : (M.comp p'' q).car) :
    signAct (M.comp p q) q (M.d p' p q h2 (signAct (M.comp p' q) q (M.d p'' p' q h1 a))) =
      (M.comp p q).zero := by
  rw [LabG.sign_map (hM.isAb p' q) (hM.isAb p q) (M.d p' p q h2) (hM.d_add p' p q h2) q,
    hM.d_sq, LabG.sign_zero (hM.isAb p q), LabG.sign_zero (hM.isAb p q)]

theorem leibniz_aux {R : RawGrRing} {M : RawBiGrComplex R} (hM : IsBiGrComplex M)
    (i p' p q0 q : Int) (hp : p' + 1 = p) (hq : i + q0 = q)
    (r : (R.deg i).car) (a : (M.comp p' q0).car) :
    signAct (M.comp p q) q (M.d p' p q hp (M.act i p' q0 q hq r a)) =
      signAct (M.comp p q) i
        (M.act i p q0 q hq r (signAct (M.comp p q0) q0 (M.d p' p q0 hp a))) := by
  rw [hM.d_act,
    LabG.sign_map (hM.isAb p q0) (hM.isAb p q) (M.act i p q0 q hq r)
      (hM.act_add_right i p q0 q hq r) q0,
    LabG.sign_mul (hM.isAb p q) i q0 q hq]

theorem totIsDg :
    ∀ (R : RawGrRing), IsGrRing R → ∀ M : RawBiGrComplex R, IsBiGrComplex M → IsDgMod (totMod M) := by
  intro R _ M hM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact LabG.tot_isAb M hM.isAb
  · intro i n m h r₁ r₂ x
    refine tot_ext _ _ ?_
    intro p q hpq
    exact hM.act_add_left i p (q - i) q _ r₁ r₂ _
  · intro i n m h r x y
    refine tot_ext _ _ ?_
    intro p q hpq
    exact hM.act_add_right i p (q - i) q _ r _ _
  · intro i j ij n jn ijn hij hjn h1 h2 r s x
    refine tot_ext _ _ ?_
    intro p q hpq
    exact act_mul_aux hM n i j ij p q (q - ij) (q - i - j) (q - i) (by omega) hij _ _ _ r s x _ _
  · intro n h x
    refine tot_ext _ _ ?_
    intro p q hpq
    exact act_one_aux hM n p (q - 0) q (by omega) _ x _ hpq
  · intro n m h x y
    refine tot_ext _ _ ?_
    intro p q hpq
    exact d_add_aux hM (p - 1) p q _ _ _
  · intro i n m n' m' hn hm ha ha' r x
    refine tot_ext _ _ ?_
    intro p q hpq
    refine Eq.trans ?_ (LabG.sign_tot M m' i _ p q hpq).symm
    exact leibniz_aux hM i (p - 1) p (q - i) q _ _ r _
  · intro n m k h1 h2 x
    refine tot_ext _ _ ?_
    intro p q hpq
    exact d_sq_aux hM (p - 1 - 1) (p - 1) p q _ _ _
end LabT

namespace LabB
open OMA.S_mo_416300

theorem mapId :
    ∀ (R : RawGrRing) (M : RawBiGrComplex R), totMap (biGrId M) = dgId (totMod M) := by
  intro R M
  rfl

theorem mapComp :
    ∀ (R : RawGrRing) (M N P : RawBiGrComplex R) (g : BiGrHom N P) (f : BiGrHom M N),
      totMap (biGrComp g f) = dgComp (totMap g) (totMap f) := by
  intro R M N P g f
  rfl

theorem mapIsHom :
    ∀ (R : RawGrRing), IsGrRing R → ∀ (M N : RawBiGrComplex R) (f : BiGrHom M N),
      IsBiGrComplex M → IsBiGrComplex N → IsBiGrHom f → IsDgHom (totMap f) := by
  intro R _ M N f hM hN hf
  refine ⟨?_, ?_, ?_⟩
  · intro n x y
    funext p q hpq
    exact hf.map_add p q _ _
  · intro i n m h r x
    funext p q hpq
    exact hf.map_act _ _ _ _ _ _ _
  · intro n m h x
    funext p q hpq
    exact (LabG.sign_map (hM.isAb p q) (hN.isAb p q) (f.fn p q) (hf.map_add p q) q _).trans
      (congrArg (signAct (N.comp p q) q) (hf.map_d _ _ _ _ _))

/-- index transport: h applied to a component of an element of totComp, first index changed along e -/
theorem tr_h {R : RawGrRing} {M N : RawBiGrComplex R}
    (h : ∀ (p p' q : Int), p' + 1 = p → (M.comp p q).car → (N.comp p' q).car)
    (n : Int) (x : (totComp M n).car) (p1 p pm q : Int) (e : p1 = p)
    (h1 : pm + 1 = p1) (h2 : pm + 1 = p) (hx1 : p1 + q = n) (hx : p + q = n) :
    h p1 pm q h1 (x p1 q hx1) = h p pm q h2 (x p q hx) := by
  subst e
  rfl

/-- index transport: M.d applied to a component of an element of totComp, first index changed along e -/
theorem tr_d {R : RawGrRing} (M : RawBiGrComplex R)
    (n : Int) (x : (totComp M n).car) (p1 p pp q : Int) (e : p1 = p)
    (h1 : p1 + 1 = pp) (h2 : p + 1 = pp) (hx1 : p1 + q = n) (hx : p + q = n) :
    M.d p1 pp q h1 (x p1 q hx1) = M.d p pp q h2 (x p q hx) := by
  subst e
  rfl

/-- the totalized homotopy: component (p, q) is the sign (-1)^q times h on component (p + 1, q) -/
def totHtpy {R : RawGrRing} {M N : RawBiGrComplex R}
    (h : ∀ (p p' q : Int), p' + 1 = p → (M.comp p q).car → (N.comp p' q).car) :
    ∀ (n m : Int), m + 1 = n → ((totMod M).comp n).car → ((totMod N).comp m).car :=
  fun n m hn x p q hpq =>
    signAct (N.comp p q) q (h (p + 1) p q rfl (x (p + 1) q (by omega)))

theorem homotopy :
    ∀ (R : RawGrRing), IsGrRing R → ∀ (M N : RawBiGrComplex R) (f g : BiGrHom M N),
      IsBiGrComplex M → IsBiGrComplex N → IsBiGrHomotopic f g →
      IsDgHomotopic (totMap f) (totMap g) := by
  intro R _ M N f g hM hN hfg
  obtain ⟨h, hadd, hact, hid⟩ := hfg
  refine ⟨totHtpy h, ?_, ?_, ?_⟩
  · intro n m hn x y
    funext p q hpq
    show signAct (N.comp p q) q (h (p + 1) p q rfl
        ((M.comp (p + 1) q).add (x (p + 1) q _) (y (p + 1) q _))) =
      (N.comp p q).add (signAct (N.comp p q) q (h (p + 1) p q rfl (x (p + 1) q _)))
        (signAct (N.comp p q) q (h (p + 1) p q rfl (y (p + 1) q _)))
    rw [hadd, LabG.sign_add (hN.isAb p q)]
  · intro i n m n' m' hn hn' ha hb r x
    funext p q hpq
    refine Eq.trans ?_ (LabG.sign_tot N m' i _ p q hpq).symm
    show signAct (N.comp p q) q (h (p + 1) p q rfl
        (M.act i (p + 1) (q - i) q _ r (x (p + 1) (q - i) _))) =
      signAct (N.comp p q) i (N.act i p (q - i) q _ r
        (signAct (N.comp p (q - i)) (q - i) (h (p + 1) p (q - i) rfl (x (p + 1) (q - i) _))))
    rw [hact (i := i) (p := p + 1) (p' := p) (q := q - i) (q' := q) rfl,
      LabG.sign_map (hN.isAb p (q - i)) (hN.isAb p q) (N.act i p (q - i) q _ r)
        (hN.act_add_right i p (q - i) q _ r) (q - i),
      LabG.sign_mul (hN.isAb p q) i (q - i) q (by omega)]
  · intro n nm np hnm hnp x
    funext p q hpq
    show (N.comp p q).add (f.fn p q (x p q hpq)) ((N.comp p q).neg (g.fn p q (x p q hpq))) =
      (N.comp p q).add
        (signAct (N.comp p q) q (N.d (p - 1) p q _
          (signAct (N.comp (p - 1) q) q (h (p - 1 + 1) (p - 1) q rfl (x (p - 1 + 1) q _)))))
        (signAct (N.comp p q) q (h (p + 1) p q rfl
          (signAct (M.comp (p + 1) q) q (M.d (p + 1 - 1) (p + 1) q _ (x (p + 1 - 1) q _)))))
    rw [LabG.sign_map (hN.isAb (p - 1) q) (hN.isAb p q) (N.d (p - 1) p q _)
        (hN.d_add (p - 1) p q _) q,
      LabG.sign_sign (hN.isAb p q),
      LabG.sign_map (hM.isAb (p + 1) q) (hN.isAb p q) (h (p + 1) p q rfl)
        (hadd (p + 1) p q rfl) q,
      LabG.sign_sign (hN.isAb p q),
      tr_h h n x (p - 1 + 1) p (p - 1) q (by omega) rfl (by omega) _ hpq,
      tr_d M n x (p + 1 - 1) p (p + 1) q (by omega) _ rfl _ hpq]
    exact hid p (p - 1) (p + 1) q _ rfl (x p q hpq)
end LabB

namespace LabE
open OMA.S_mo_416300

/-- equal elements of a totalization have equal components -/
theorem tot_ext_apply {R : RawGrRing} (M : RawBiGrComplex R) (n : Int) (x y : (totComp M n).car)
    (h : x = y) (p q : Int) (hpq : p + q = n) : x p q hpq = y p q hpq := by
  subst h
  rfl

/-- extensionality in a totalization -/
theorem tot_ext {R : RawGrRing} (M : RawBiGrComplex R) (n : Int) (x y : (totComp M n).car)
    (h : ∀ (p q : Int) (hpq : p + q = n), x p q hpq = y p q hpq) : x = y :=
  funext fun p => funext fun q => funext fun hpq => h p q hpq

/-- component formula for the differential of a totalization, with a free index pm -/
theorem totd_apply {R : RawGrRing} (M : RawBiGrComplex R) (n m : Int) (h : n + 1 = m)
    (x : (totComp M n).car) (pm p q : Int) (hpm : pm + 1 = p) (hpq : p + q = m)
    (hpmq : pm + q = n) :
    (totMod M).d n m h x p q hpq = signAct (M.comp p q) q (M.d pm p q hpm (x pm q hpmq)) := by
  have e : pm = p - 1 := by omega
  subst e
  rfl

/-- every component of a cycle of the totalization is a bigraded cycle -/
theorem cyc_comp {R : RawGrRing} (M : RawBiGrComplex R) (hM : IsBiGrComplex M) (n np : Int)
    (hnp : n + 1 = np) (x : (totComp M n).car)
    (hx : (totMod M).d n np hnp x = (totComp M np).zero) (p pp q : Int) (hpp : p + 1 = pp)
    (hpq : p + q = n) : M.d p pp q hpp (x p q hpq) = (M.comp pp q).zero := by
  have hppq : pp + q = np := by omega
  have h1 : signAct (M.comp pp q) q (M.d p pp q hpp (x p q hpq)) = (M.comp pp q).zero :=
    (totd_apply M n np hnp x p pp q hpp hppq hpq).symm.trans
      (tot_ext_apply M np _ _ hx pp q hppq)
  exact LabG.sign_inj (hM.isAb pp q) q _ _ (h1.trans (LabG.sign_zero (hM.isAb pp q) q).symm)

/-- the differential of the totalization applied to a sign-twisted family -/
theorem totd_sign {R : RawGrRing} (M : RawBiGrComplex R) (hM : IsBiGrComplex M) (nm n : Int)
    (hnm : nm + 1 = n) (U : ∀ a b : Int, a + b = nm → (M.comp a b).car) (pm p q : Int)
    (hpm : pm + 1 = p) (hpq : p + q = n) (h : pm + q = nm) :
    (totMod M).d nm n hnm (fun (a b : Int) (hab : a + b = nm) => signAct (M.comp a b) b (U a b hab))
        p q hpq =
      M.d pm p q hpm (U pm q h) :=
  (totd_apply M nm n hnm (fun (a b : Int) (hab : a + b = nm) => signAct (M.comp a b) b (U a b hab))
      pm p q hpm hpq h).trans
    ((congrArg (signAct (M.comp p q) q)
      (LabG.sign_map (hM.isAb pm q) (hM.isAb p q) (M.d pm p q hpm) (hM.d_add pm p q hpm) q
        (U pm q h))).trans
      (LabG.sign_sign (hM.isAb p q) q (M.d pm p q hpm (U pm q h))))

/-- injectivity on cohomology passes to the totalization -/
theorem qis_inj {R : RawGrRing} (M N : RawBiGrComplex R) (f : BiGrHom M N)
    (hM : IsBiGrComplex M) (hN : IsBiGrComplex N)
    (hfi : ∀ (p pm pp q : Int) (hpm : pm + 1 = p) (hpp : p + 1 = pp) (x : (M.comp p q).car),
      M.d p pp q hpp x = (M.comp pp q).zero →
      (∃ w : (N.comp pm q).car, f.fn p q x = N.d pm p q hpm w) →
      ∃ u : (M.comp pm q).car, x = M.d pm p q hpm u)
    (n nm np : Int) (hnm : nm + 1 = n) (hnp : n + 1 = np) (x : (totComp M n).car)
    (hx : (totMod M).d n np hnp x = (totComp M np).zero)
    (w : (totComp N nm).car) (hw : (totMap f).fn n x = (totMod N).d nm n hnm w) :
    ∃ u : (totComp M nm).car, x = (totMod M).d nm n hnm u := by
  have key : ∀ (pm q : Int) (h : pm + q = nm),
      ∃ u0 : (M.comp pm q).car, x (pm + 1) q (by omega) = M.d pm (pm + 1) q rfl u0 := by
    intro pm q h
    have hpq : pm + 1 + q = n := by omega
    refine hfi (pm + 1) pm (pm + 1 + 1) q rfl rfl (x (pm + 1) q hpq)
      (cyc_comp M hM n np hnp x hx (pm + 1) (pm + 1 + 1) q rfl hpq)
      ⟨signAct (N.comp pm q) q (w pm q h), ?_⟩
    exact ((tot_ext_apply N n _ _ hw (pm + 1) q hpq).trans
      (totd_apply N nm n hnm w pm (pm + 1) q rfl hpq h)).trans
      (LabG.sign_map (hN.isAb pm q) (hN.isAb (pm + 1) q) (N.d pm (pm + 1) q rfl)
        (hN.d_add pm (pm + 1) q rfl) q (w pm q h)).symm
  choose U hU using key
  refine ⟨fun (a b : Int) (hab : a + b = nm) => signAct (M.comp a b) b (U a b hab), ?_⟩
  apply tot_ext M n
  intro p q hpq
  obtain ⟨pm, rfl⟩ : ∃ pm, p = pm + 1 := ⟨p - 1, by omega⟩
  have h : pm + q = nm := by omega
  exact (hU pm q h).trans (totd_sign M hM nm n hnm U pm (pm + 1) q rfl hpq h).symm

/-- surjectivity on cohomology passes to the totalization -/
theorem qis_surj {R : RawGrRing} (M N : RawBiGrComplex R) (f : BiGrHom M N)
    (hM : IsBiGrComplex M) (hN : IsBiGrComplex N)
    (hfs : ∀ (p pm pp q : Int) (hpm : pm + 1 = p) (hpp : p + 1 = pp) (y : (N.comp p q).car),
      N.d p pp q hpp y = (N.comp pp q).zero →
      ∃ x : (M.comp p q).car, ∃ w : (N.comp pm q).car,
        M.d p pp q hpp x = (M.comp pp q).zero ∧
        (N.comp p q).add y ((N.comp p q).neg (f.fn p q x)) = N.d pm p q hpm w)
    (n nm np : Int) (hnm : nm + 1 = n) (hnp : n + 1 = np) (y : (totComp N n).car)
    (hy : (totMod N).d n np hnp y = (totComp N np).zero) :
    ∃ x : (totComp M n).car, ∃ w : (totComp N nm).car,
      (totMod M).d n np hnp x = (totComp M np).zero ∧
      (totComp N n).add y ((totComp N n).neg ((totMap f).fn n x)) = (totMod N).d nm n hnm w := by
  have key : ∀ (p q : Int) (hpq : p + q = n),
      ∃ X : (M.comp p q).car, M.d p (p + 1) q rfl X = (M.comp (p + 1) q).zero ∧
        ∀ (pm : Int) (hpm : pm + 1 = p), ∃ W : (N.comp pm q).car,
          (N.comp p q).add (y p q hpq) ((N.comp p q).neg (f.fn p q X)) = N.d pm p q hpm W := by
    intro p q hpq
    obtain ⟨X, W, h1, h2⟩ := hfs p (p - 1) (p + 1) q (by omega) rfl (y p q hpq)
      (cyc_comp N hN n np hnp y hy p (p + 1) q rfl hpq)
    refine ⟨X, h1, ?_⟩
    intro pm hpm
    have e : pm = p - 1 := by omega
    subst e
    exact ⟨W, h2⟩
  choose X hX W hW using key
  refine ⟨X, fun (a b : Int) (hab : a + b = nm) =>
    signAct (N.comp a b) b (W (a + 1) b (by omega) a rfl), ?_, ?_⟩
  · apply tot_ext M np
    intro p q hpq
    obtain ⟨pm, rfl⟩ : ∃ pm, p = pm + 1 := ⟨p - 1, by omega⟩
    have h : pm + q = n := by omega
    exact (totd_apply M n np hnp X pm (pm + 1) q rfl hpq h).trans
      ((congrArg (signAct (M.comp (pm + 1) q) q) (hX pm q h)).trans
        (LabG.sign_zero (hM.isAb (pm + 1) q) q))
  · apply tot_ext N n
    intro p q hpq
    obtain ⟨pm, rfl⟩ : ∃ pm, p = pm + 1 := ⟨p - 1, by omega⟩
    have h : pm + q = nm := by omega
    exact (hW (pm + 1) q hpq pm rfl).trans
      (totd_sign N hN nm n hnm
        (fun (a b : Int) (hab : a + b = nm) => W (a + 1) b (by omega) a rfl)
        pm (pm + 1) q rfl hpq h).symm

theorem qisFwd :
    ∀ (R : RawGrRing), IsGrRing R → ∀ (M N : RawBiGrComplex R) (f : BiGrHom M N),
      IsBiGrComplex M → IsBiGrComplex N → IsBiGrQuasiIso f → IsDgQuasiIso (totMap f) := by
  intro R hR M N f hM hN hf
  obtain ⟨hfh, hfi, hfs⟩ := hf
  refine ⟨LabB.mapIsHom R hR M N f hM hN hfh, ?_, ?_⟩
  · intro n nm np hnm hnp x hx hw
    obtain ⟨w, hw⟩ := hw
    exact qis_inj M N f hM hN hfi n nm np hnm hnp x hx w hw
  · intro n nm np hnm hnp y hy
    exact qis_surj M N f hM hN hfs n nm np hnm hnp y hy
end LabE

namespace LabF
open OMA.S_mo_416300

/-- two equal elements of a totalization agree in every bidegree -/
theorem tot_congr {R : RawGrRing} {M : RawBiGrComplex R} {n : Int} {a b : (totComp M n).car}
    (h : a = b) (p q : Int) (hpq : p + q = n) : a p q hpq = b p q hpq := by
  subst h
  rfl

/-- two elements of a totalization that agree in every bidegree are equal -/
theorem tot_ext {R : RawGrRing} {M : RawBiGrComplex R} {n : Int} {a b : (totComp M n).car}
    (h : ∀ (p q : Int) (hpq : p + q = n), a p q hpq = b p q hpq) : a = b :=
  funext fun p => funext fun q => funext fun hpq => h p q hpq

/-- the component of the total differential, with a free predecessor index -/
theorem totd_comp {R : RawGrRing} (M : RawBiGrComplex R) (n m : Int) (h : n + 1 = m)
    (x : (totComp M n).car) (p pm q : Int) (hpq : p + q = m) (hpm : pm + 1 = p) (hq : pm + q = n) :
    (totMod M).d n m h x p q hpq = signAct (M.comp p q) q (M.d pm p q hpm (x pm q hq)) := by
  obtain rfl : pm = p - 1 := by omega
  rfl

/-- the component of the total action, with a free source index -/
theorem totact_comp {R : RawGrRing} (M : RawBiGrComplex R) (i n m : Int) (h : i + n = m)
    (r : (R.deg i).car) (x : (totComp M n).car) (p q q0 : Int) (hpq : p + q = m)
    (hq0 : i + q0 = q) (hx : p + q0 = n) :
    (totMod M).act i n m h r x p q hpq = M.act i p q0 q hq0 r (x p q0 hx) := by
  obtain rfl : q0 = q - i := by omega
  rfl

theorem bd_zero {R : RawGrRing} {M : RawBiGrComplex R} (hM : IsBiGrComplex M) (p p' q : Int)
    (h : p + 1 = p') : M.d p p' q h (M.comp p q).zero = (M.comp p' q).zero :=
  LabG.map_zero (hM.isAb p q) (hM.isAb p' q) (M.d p p' q h) (hM.d_add p p' q h)

theorem bd_sign {R : RawGrRing} {M : RawBiGrComplex R} (hM : IsBiGrComplex M) (p p' q : Int)
    (h : p + 1 = p') (k : Int) (x : (M.comp p q).car) :
    M.d p p' q h (signAct (M.comp p q) k x) = signAct (M.comp p' q) k (M.d p p' q h x) :=
  LabG.sign_map (hM.isAb p q) (hM.isAb p' q) (M.d p p' q h) (hM.d_add p p' q h) k x

/-- the delta element of a bigraded cycle is a cycle of the totalization -/
theorem delta_cycle {R : RawGrRing} {M : RawBiGrComplex R} (hM : IsBiGrComplex M)
    (p pp q n np : Int) (hpp : p + 1 = pp) (hn : p + q = n) (hnp : n + 1 = np)
    (x : (M.comp p q).car) (hx : M.d p pp q hpp x = (M.comp pp q).zero) :
    (totMod M).d n np hnp (LabS.delta M p q n x) = ((totMod M).comp np).zero := by
  apply tot_ext
  intro p' q' h'
  show (totMod M).d n np hnp (LabS.delta M p q n x) p' q' h' = (M.comp p' q').zero
  by_cases hc : pp = p' ∧ q = q'
  · obtain ⟨h1, h2⟩ := hc
    subst h1
    subst h2
    rw [totd_comp M n np hnp _ pp p q h' hpp hn, LabG.delta_self, hx]
    exact LabG.sign_zero (hM.isAb pp q) q
  · have hne : ¬ (p = p' - 1 ∧ q = q') := fun hh => hc ⟨by have := hh.1; omega, hh.2⟩
    rw [totd_comp M n np hnp _ p' (p' - 1) q' h' (by omega) (by omega),
      LabG.delta_ne M p q n x (p' - 1) q' _ hne, bd_zero hM]
    exact LabG.sign_zero (hM.isAb p' q') q'

theorem f_add {R : RawGrRing} {M N : RawBiGrComplex R} (f : BiGrHom M N)
    (hf : IsDgHom (totMap f)) (p q : Int) (x y : (M.comp p q).car) :
    f.fn p q ((M.comp p q).add x y) = (N.comp p q).add (f.fn p q x) (f.fn p q y) := by
  have h1 := tot_congr (hf.map_add (p + q) (LabS.delta M p q (p + q) x)
    (LabS.delta M p q (p + q) y)) p q rfl
  have h2 : f.fn p q ((M.comp p q).add (LabS.delta M p q (p + q) x p q rfl)
      (LabS.delta M p q (p + q) y p q rfl)) =
      (N.comp p q).add (f.fn p q (LabS.delta M p q (p + q) x p q rfl))
        (f.fn p q (LabS.delta M p q (p + q) y p q rfl)) := h1
  rw [LabG.delta_self, LabG.delta_self] at h2
  exact h2

theorem f_zero {R : RawGrRing} {M N : RawBiGrComplex R} (f : BiGrHom M N)
    (hM : IsBiGrComplex M) (hN : IsBiGrComplex N)
    (hadd : ∀ (p q : Int) (x y : (M.comp p q).car),
      f.fn p q ((M.comp p q).add x y) = (N.comp p q).add (f.fn p q x) (f.fn p q y))
    (p q : Int) : f.fn p q (M.comp p q).zero = (N.comp p q).zero :=
  LabG.map_zero (hM.isAb p q) (hN.isAb p q) (f.fn p q) (hadd p q)

theorem f_act {R : RawGrRing} {M N : RawBiGrComplex R} (f : BiGrHom M N)
    (hf : IsDgHom (totMap f)) (i p q q' : Int) (h : i + q = q') (r : (R.deg i).car)
    (x : (M.comp p q).car) :
    f.fn p q' (M.act i p q q' h r x) = N.act i p q q' h r (f.fn p q x) := by
  have hh : i + (p + q) = p + q' := by omega
  have h1 := tot_congr (hf.map_act i (p + q) (p + q') hh r (LabS.delta M p q (p + q) x)) p q' rfl
  have h2 : f.fn p q' ((totMod M).act i (p + q) (p + q') hh r (LabS.delta M p q (p + q) x) p q' rfl) =
      (totMod N).act i (p + q) (p + q') hh r ((totMap f).fn (p + q) (LabS.delta M p q (p + q) x))
        p q' rfl := h1
  rw [totact_comp M i (p + q) (p + q') hh r _ p q' q rfl h rfl,
    totact_comp N i (p + q) (p + q') hh r ((totMap f).fn (p + q) (LabS.delta M p q (p + q) x))
      p q' q rfl h rfl] at h2
  have h3 : f.fn p q' (M.act i p q q' h r (LabS.delta M p q (p + q) x p q rfl)) =
      N.act i p q q' h r (f.fn p q (LabS.delta M p q (p + q) x p q rfl)) := h2
  rw [LabG.delta_self] at h3
  exact h3

theorem f_d {R : RawGrRing} {M N : RawBiGrComplex R} (f : BiGrHom M N)
    (hM : IsBiGrComplex M) (hN : IsBiGrComplex N) (hf : IsDgHom (totMap f))
    (hadd : ∀ (p q : Int) (x y : (M.comp p q).car),
      f.fn p q ((M.comp p q).add x y) = (N.comp p q).add (f.fn p q x) (f.fn p q y))
    (p p' q : Int) (h : p + 1 = p') (x : (M.comp p q).car) :
    f.fn p' q (M.d p p' q h x) = N.d p p' q h (f.fn p q x) := by
  have hh : p + q + 1 = p' + q := by omega
  have h1 := tot_congr (hf.map_d (p + q) (p' + q) hh (LabS.delta M p q (p + q) x)) p' q rfl
  have h2 : f.fn p' q ((totMod M).d (p + q) (p' + q) hh (LabS.delta M p q (p + q) x) p' q rfl) =
      (totMod N).d (p + q) (p' + q) hh ((totMap f).fn (p + q) (LabS.delta M p q (p + q) x))
        p' q rfl := h1
  rw [totd_comp M (p + q) (p' + q) hh _ p' p q rfl h rfl,
    totd_comp N (p + q) (p' + q) hh ((totMap f).fn (p + q) (LabS.delta M p q (p + q) x))
      p' p q rfl h rfl] at h2
  have h3 : f.fn p' q (signAct (M.comp p' q) q (M.d p p' q h (LabS.delta M p q (p + q) x p q rfl))) =
      signAct (N.comp p' q) q (N.d p p' q h (f.fn p q (LabS.delta M p q (p + q) x p q rfl))) := h2
  rw [LabG.delta_self, LabG.sign_map (hM.isAb p' q) (hN.isAb p' q) (f.fn p' q) (hadd p' q)] at h3
  exact LabG.sign_inj (hN.isAb p' q) q _ _ h3

theorem f_inj {R : RawGrRing} {M N : RawBiGrComplex R} (f : BiGrHom M N)
    (hM : IsBiGrComplex M) (hN : IsBiGrComplex N)
    (hadd : ∀ (p q : Int) (x y : (M.comp p q).car),
      f.fn p q ((M.comp p q).add x y) = (N.comp p q).add (f.fn p q x) (f.fn p q y))
    (hinj : ∀ (n nm np : Int) (hnm : nm + 1 = n) (hnp : n + 1 = np) (x : ((totMod M).comp n).car),
      (totMod M).d n np hnp x = ((totMod M).comp np).zero →
      (∃ w : ((totMod N).comp nm).car, (totMap f).fn n x = (totMod N).d nm n hnm w) →
      ∃ u : ((totMod M).comp nm).car, x = (totMod M).d nm n hnm u)
    (p pm pp q : Int) (hpm : pm + 1 = p) (hpp : p + 1 = pp) (x : (M.comp p q).car)
    (hx : M.d p pp q hpp x = (M.comp pp q).zero)
    (hw : ∃ w : (N.comp pm q).car, f.fn p q x = N.d pm p q hpm w) :
    ∃ u : (M.comp pm q).car, x = M.d pm p q hpm u := by
  obtain ⟨w, hw⟩ := hw
  have hnm : pm + q + 1 = p + q := by omega
  have hnp : p + q + 1 = pp + q := by omega
  have hcyc := delta_cycle hM p pp q (p + q) (pp + q) hpp rfl hnp x hx
  have hbd : (totMap f).fn (p + q) (LabS.delta M p q (p + q) x) =
      (totMod N).d (pm + q) (p + q) hnm
        (LabS.delta N pm q (pm + q) (signAct (N.comp pm q) q w)) := by
    apply tot_ext
    intro p' q' h'
    show f.fn p' q' (LabS.delta M p q (p + q) x p' q' h') =
      (totMod N).d (pm + q) (p + q) hnm
        (LabS.delta N pm q (pm + q) (signAct (N.comp pm q) q w)) p' q' h'
    by_cases hc : p = p' ∧ q = q'
    · obtain ⟨h1, h2⟩ := hc
      subst h1
      subst h2
      rw [LabG.delta_self, totd_comp N (pm + q) (p + q) hnm _ p pm q h' hpm rfl,
        LabG.delta_self, bd_sign hN, LabG.sign_sign (hN.isAb p q)]
      exact hw
    · have hne : ¬ (pm = p' - 1 ∧ q = q') := fun hh => hc ⟨by have := hh.1; omega, hh.2⟩
      rw [LabG.delta_ne M p q (p + q) x p' q' h' hc, f_zero f hM hN hadd,
        totd_comp N (pm + q) (p + q) hnm _ p' (p' - 1) q' h' (by omega) (by omega),
        LabG.delta_ne N pm q (pm + q) _ (p' - 1) q' _ hne, bd_zero hN]
      exact (LabG.sign_zero (hN.isAb p' q') q').symm
  obtain ⟨u, hu⟩ := hinj (p + q) (pm + q) (pp + q) hnm hnp (LabS.delta M p q (p + q) x) hcyc
    ⟨_, hbd⟩
  refine ⟨signAct (M.comp pm q) q (u pm q rfl), ?_⟩
  have h1 := tot_congr hu p q rfl
  rw [LabG.delta_self, totd_comp M (pm + q) (p + q) hnm u p pm q rfl hpm rfl] at h1
  rw [bd_sign hM]
  exact h1

theorem f_surj {R : RawGrRing} {M N : RawBiGrComplex R} (f : BiGrHom M N)
    (hM : IsBiGrComplex M) (hN : IsBiGrComplex N)
    (hsurj : ∀ (n nm np : Int) (hnm : nm + 1 = n) (hnp : n + 1 = np) (y : ((totMod N).comp n).car),
      (totMod N).d n np hnp y = ((totMod N).comp np).zero →
      ∃ x : ((totMod M).comp n).car, ∃ w : ((totMod N).comp nm).car,
        (totMod M).d n np hnp x = ((totMod M).comp np).zero ∧
        ((totMod N).comp n).add y (((totMod N).comp n).neg ((totMap f).fn n x)) =
          (totMod N).d nm n hnm w)
    (p pm pp q : Int) (hpm : pm + 1 = p) (hpp : p + 1 = pp) (y : (N.comp p q).car)
    (hy : N.d p pp q hpp y = (N.comp pp q).zero) :
    ∃ x : (M.comp p q).car, ∃ w : (N.comp pm q).car,
      M.d p pp q hpp x = (M.comp pp q).zero ∧
      (N.comp p q).add y ((N.comp p q).neg (f.fn p q x)) = N.d pm p q hpm w := by
  have hnm : pm + q + 1 = p + q := by omega
  have hnp : p + q + 1 = pp + q := by omega
  obtain ⟨x', w', hx', hw'⟩ := hsurj (p + q) (pm + q) (pp + q) hnm hnp
    (LabS.delta N p q (p + q) y) (delta_cycle hN p pp q (p + q) (pp + q) hpp rfl hnp y hy)
  refine ⟨x' p q rfl, signAct (N.comp pm q) q (w' pm q rfl), ?_, ?_⟩
  · have h1 := tot_congr hx' pp q rfl
    rw [totd_comp M (p + q) (pp + q) hnp x' pp p q rfl hpp rfl] at h1
    have h2 : signAct (M.comp pp q) q (M.d p pp q hpp (x' p q rfl)) = (M.comp pp q).zero := h1
    apply LabG.sign_inj (hM.isAb pp q) q
    rw [LabG.sign_zero (hM.isAb pp q)]
    exact h2
  · have h1 := tot_congr hw' p q rfl
    rw [totd_comp N (pm + q) (p + q) hnm w' p pm q rfl hpm rfl] at h1
    have h2 : (N.comp p q).add (LabS.delta N p q (p + q) y p q rfl)
        ((N.comp p q).neg (f.fn p q (x' p q rfl))) =
        signAct (N.comp p q) q (N.d pm p q hpm (w' pm q rfl)) := h1
    rw [LabG.delta_self] at h2
    rw [bd_sign hN]
    exact h2

theorem qisBwd :
    ∀ (R : RawGrRing), IsGrRing R → ∀ (M N : RawBiGrComplex R) (f : BiGrHom M N),
      IsBiGrComplex M → IsBiGrComplex N → IsDgQuasiIso (totMap f) → IsBiGrQuasiIso f := by
  intro R _ M N f hM hN hq
  obtain ⟨hf, hinj, hsurj⟩ := hq
  have hadd := f_add f hf
  exact ⟨⟨hadd, f_act f hf, f_d f hM hN hf hadd⟩, f_inj f hM hN hadd hinj, f_surj f hM hN hsurj⟩
end LabF

namespace LabH
open OMA.S_mo_416300

/-- double negation in an abelian group given by raw data -/
theorem neg_neg_own {A : RawAbGrp} (hA : IsAbGrp A) (x : A.car) : A.neg (A.neg x) = x :=
  calc A.neg (A.neg x) = A.add A.zero (A.neg (A.neg x)) := (hA.zero_add _).symm
    _ = A.add (A.add x (A.neg x)) (A.neg (A.neg x)) := by rw [hA.add_neg x]
    _ = A.add x (A.add (A.neg x) (A.neg (A.neg x))) := hA.add_assoc _ _ _
    _ = A.add x A.zero := by rw [hA.add_neg (A.neg x)]
    _ = A.add A.zero x := hA.add_comm _ _
    _ = x := hA.zero_add x

/-- the sign of k - 1 is the sign of k composed with negation -/
theorem sign_pred_own {A : RawAbGrp} (hA : IsAbGrp A) (k : Int) (x : A.car) :
    signAct A (k - 1) x = signAct A k (A.neg x) := by
  unfold signAct
  by_cases h : k % 2 = 0
  · have h' : ¬ (k - 1) % 2 = 0 := by omega
    rw [if_pos h, if_neg h']
  · have h' : (k - 1) % 2 = 0 := by omega
    rw [if_pos h', if_neg h, neg_neg_own hA]

/-- transport of an element of a bigraded component along equalities of both indices -/
def tr {R : RawGrRing} (M : RawBiGrComplex R) {p p' q q' : Int} (hp : p = p') (hq : q = q')
    (x : (M.comp p q).car) : (M.comp p' q').car :=
  cast (congrArg₂ (fun a b => (M.comp a b).car) hp hq) x

theorem tr_tot {R : RawGrRing} (M : RawBiGrComplex R) (n : Int) (x : (totComp M n).car)
    (p1 q1 p q : Int) (hp : p1 = p) (hq : q1 = q) (h1 : p1 + q1 = n) (h : p + q = n) :
    tr M hp hq (x p1 q1 h1) = x p q h := by
  subst hp
  subst hq
  rfl

theorem tr_shear {R : RawGrRing} (M : RawBiGrComplex R) (n : Int)
    (y : (totComp (shearComplex M) n).car)
    (p1 q1 p q : Int) (hp : p1 = p) (hq : q1 = q) (hp' : p1 + 1 = p + 1) (hq' : q1 - 1 = q - 1)
    (h1 : p1 + q1 = n) (h : p + q = n) :
    tr M hp' hq' (y p1 q1 h1) = y p q h := by
  subst hp
  subst hq
  rfl

theorem act_transport {R : RawGrRing} (M : RawBiGrComplex R) (n i P c : Int) (r : (R.deg i).car)
    (x : (totComp M n).car) (a b : Int) (hab : a = b) (ha : i + a = c) (hb : i + b = c)
    (hxa : P + a = n) (hxb : P + b = n) :
    M.act i P a c ha r (x P a hxa) = M.act i P b c hb r (x P b hxb) := by
  subst hab
  rfl

theorem d_transport {R : RawGrRing} (M : RawBiGrComplex R) (n c e : Int)
    (x : (totComp M n).car) (a b : Int) (hab : a = b) (ha : a + 1 = c) (hb : b + 1 = c)
    (hxa : a + e = n) (hxb : b + e = n) :
    M.d a c e ha (x a e hxa) = M.d b c e hb (x b e hxb) := by
  subst hab
  rfl

/-- the inverse of the shear map: the component at (p, q) is the component at (p - 1, q + 1), transported -/
def shearInv {R : RawGrRing} (M : RawBiGrComplex R) :
    DgHom (totMod (shearComplex M)) (totMod M) where
  fn n y p q hpq :=
    tr M (Int.sub_add_cancel p 1) (Int.add_sub_cancel q 1)
      (y (p - 1) (q + 1) (by omega))

theorem shearInv_left {R : RawGrRing} (M : RawBiGrComplex R) (n : Int)
    (x : ((totMod M).comp n).car) :
    (shearInv M).fn n ((shearIso M).fn n x) = x := by
  funext p q hpq
  exact tr_tot M n x (p - 1 + 1) (q + 1 - 1) p q (Int.sub_add_cancel p 1) (Int.add_sub_cancel q 1)
    (by omega) hpq

theorem shearInv_right {R : RawGrRing} (M : RawBiGrComplex R) (n : Int)
    (y : ((totMod (shearComplex M)).comp n).car) :
    (shearIso M).fn n ((shearInv M).fn n y) = y := by
  funext p q hpq
  exact tr_shear M n y (p + 1 - 1) (q - 1 + 1) p q (by omega) (by omega)
    (Int.sub_add_cancel (p + 1) 1) (Int.add_sub_cancel (q - 1) 1) (by omega) hpq

theorem shear_isDgHom {R : RawGrRing} (M : RawBiGrComplex R) (hM : IsBiGrComplex M) :
    IsDgHom (shearIso M) where
  map_add n x y := rfl
  map_act i n m h r x := by
    funext p q hpq
    exact act_transport M n i (p + 1) (q - 1) r x (q - 1 - i) (q - i - 1) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  map_d n m h x := by
    funext p q hpq
    have e1 := sign_pred_own (hM.isAb (p + 1) (q - 1)) q
      (M.d (p + 1 - 1) (p + 1) (q - 1) (by omega) (x (p + 1 - 1) (q - 1) (by omega)))
    have e2 := d_transport M n (p + 1) (q - 1) x (p + 1 - 1) (p - 1 + 1) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact e1.trans (congrArg
      (fun z => signAct (M.comp (p + 1) (q - 1)) q ((M.comp (p + 1) (q - 1)).neg z)) e2)

/-- a two-sided inverse of a dg-module homomorphism is a dg-module homomorphism -/
theorem inv_isDgHom {R : RawGrRing} {A B : RawDgMod R} (f : DgHom A B) (g : DgHom B A)
    (hf : IsDgHom f) (hgf : ∀ (n : Int) (x : (A.comp n).car), g.fn n (f.fn n x) = x)
    (hfg : ∀ (n : Int) (y : (B.comp n).car), f.fn n (g.fn n y) = y) : IsDgHom g where
  map_add n x y := by
    have h1 : f.fn n ((A.comp n).add (g.fn n x) (g.fn n y)) = (B.comp n).add x y := by
      rw [hf.map_add, hfg, hfg]
    exact (congrArg (g.fn n) h1).symm.trans (hgf n _)
  map_act i n m h r x := by
    have h1 : f.fn m (A.act i n m h r (g.fn n x)) = B.act i n m h r x := by
      rw [hf.map_act, hfg]
    exact (congrArg (g.fn m) h1).symm.trans (hgf m _)
  map_d n m h x := by
    have h1 : f.fn m (A.d n m h (g.fn n x)) = B.d n m h x := by
      rw [hf.map_d, hfg]
    exact (congrArg (g.fn m) h1).symm.trans (hgf m _)

theorem shear :
    ∀ (R : RawGrRing), IsGrRing R → ∀ (M : RawBiGrComplex R), IsBiGrComplex M → IsDgIso (shearIso M) := by
  intro R _ M hM
  unfold IsDgIso
  exact ⟨shear_isDgHom M hM, shearInv M,
    inv_isDgHom (shearIso M) (shearInv M) (shear_isDgHom M hM) (shearInv_left M) (shearInv_right M),
    shearInv_left M, shearInv_right M⟩
end LabH

namespace LabK
open OMA.S_mo_416300

theorem tot_ext {R : RawGrRing} (M : RawBiGrComplex R) (n : Int) (X Y : (totComp M n).car)
    (h : ∀ (p q : Int) (hpq : p + q = n), X p q hpq = Y p q hpq) : X = Y := by
  funext p q hpq
  exact h p q hpq

theorem tot_congr {R : RawGrRing} (M : RawBiGrComplex R) (n : Int) {X Y : (totComp M n).car}
    (h : X = Y) (p q : Int) (hpq : p + q = n) : X p q hpq = Y p q hpq := by
  subst h
  rfl

theorem tot_act_apply {R : RawGrRing} (M : RawBiGrComplex R) (i n m : Int) (h : i + n = m)
    (r : (R.deg i).car) (X : (totComp M n).car) (p q : Int) (hpq : p + q = m)
    (q0 : Int) (hq0 : i + q0 = q) (hpq0 : p + q0 = n) :
    (totMod M).act i n m h r X p q hpq = M.act i p q0 q hq0 r (X p q0 hpq0) := by
  have e : q0 = q - i := by omega
  subst e
  rfl

theorem tot_d_apply {R : RawGrRing} (M : RawBiGrComplex R) (n m : Int) (h : n + 1 = m)
    (X : (totComp M n).car) (p q : Int) (hpq : p + q = m)
    (p0 : Int) (hp0 : p0 + 1 = p) (hpq0 : p0 + q = n) :
    (totMod M).d n m h X p q hpq = signAct (M.comp p q) q (M.d p0 p q hp0 (X p0 q hpq0)) := by
  have e : p0 = p - 1 := by omega
  subst e
  rfl

theorem act_zero {R : RawGrRing} (M : RawBiGrComplex R) (hM : IsBiGrComplex M)
    (i p q q' : Int) (h : i + q = q') (r : (R.deg i).car) :
    M.act i p q q' h r (M.comp p q).zero = (M.comp p q').zero :=
  LabG.map_zero (hM.isAb p q) (hM.isAb p q') (M.act i p q q' h r) (hM.act_add_right i p q q' h r)

theorem d_zero {R : RawGrRing} (M : RawBiGrComplex R) (hM : IsBiGrComplex M)
    (p p' q : Int) (h : p + 1 = p') :
    M.d p p' q h (M.comp p q).zero = (M.comp p' q).zero :=
  LabG.map_zero (hM.isAb p q) (hM.isAb p' q) (M.d p p' q h) (hM.d_add p p' q h)

theorem act_delta {R : RawGrRing} (M : RawBiGrComplex R) (hM : IsBiGrComplex M)
    (i p q q' n m : Int) (h : i + q = q') (hn : p + q = n) (hnm : i + n = m)
    (r : (R.deg i).car) (x : (M.comp p q).car) :
    (totMod M).act i n m hnm r (LabS.delta M p q n x) =
      LabS.delta M p q' m (M.act i p q q' h r x) := by
  apply tot_ext M m
  intro p1 q1 h1
  by_cases hc : p = p1 ∧ q' = q1
  · obtain ⟨hc1, hc2⟩ := hc
    subst hc1
    subst hc2
    rw [tot_act_apply M i n m hnm r _ p q' h1 q h hn]
    rw [LabG.delta_self M p q n hn x]
    rw [LabG.delta_self M p q' m h1]
  · have hne : ¬ (p = p1 ∧ q = q1 - i) := by
      rintro ⟨h2, h3⟩
      exact hc ⟨h2, by omega⟩
    have hq1 : i + (q1 - i) = q1 := by omega
    have hp1 : p1 + (q1 - i) = n := by omega
    rw [LabG.delta_ne M p q' m _ p1 q1 h1 hc]
    rw [tot_act_apply M i n m hnm r _ p1 q1 h1 (q1 - i) hq1 hp1]
    rw [LabG.delta_ne M p q n x p1 (q1 - i) hp1 hne]
    exact act_zero M hM i p1 (q1 - i) q1 hq1 r

theorem d_delta {R : RawGrRing} (M : RawBiGrComplex R) (hM : IsBiGrComplex M)
    (p p' q n m : Int) (h : p + 1 = p') (hn : p + q = n) (hnm : n + 1 = m)
    (x : (M.comp p q).car) :
    (totMod M).d n m hnm (LabS.delta M p q n x) =
      LabS.delta M p' q m (signAct (M.comp p' q) q (M.d p p' q h x)) := by
  apply tot_ext M m
  intro p1 q1 h1
  by_cases hc : p' = p1 ∧ q = q1
  · obtain ⟨hc1, hc2⟩ := hc
    subst hc1
    subst hc2
    rw [tot_d_apply M n m hnm _ p' q h1 p h hn]
    rw [LabG.delta_self M p q n hn x]
    rw [LabG.delta_self M p' q m h1]
  · have hne : ¬ (p = p1 - 1 ∧ q = q1) := by
      rintro ⟨h2, h3⟩
      exact hc ⟨by omega, h3⟩
    have hp0 : p1 - 1 + 1 = p1 := by omega
    have hp1 : p1 - 1 + q1 = n := by omega
    rw [LabG.delta_ne M p' q m _ p1 q1 h1 hc]
    rw [tot_d_apply M n m hnm _ p1 q1 h1 (p1 - 1) hp0 hp1]
    rw [LabG.delta_ne M p q n x (p1 - 1) q1 hp1 hne]
    rw [d_zero M hM (p1 - 1) p1 q1 hp0]
    exact LabG.sign_zero (hM.isAb p1 q1) q1

theorem faithful {R : RawGrRing} (M N : RawBiGrComplex R) (f₁ f₂ : BiGrHom M N)
    (h : totMap f₁ = totMap f₂) : f₁ = f₂ := by
  cases f₁ with
  | mk a =>
    cases f₂ with
    | mk b =>
      have key : a = b := by
        funext p q x
        have h1 := congrArg (fun F : DgHom (totMod M) (totMod N) =>
          F.fn (p + q) (LabS.delta M p q (p + q) x) p q rfl) h
        have h2 : a p q (LabS.delta M p q (p + q) x p q rfl) =
            b p q (LabS.delta M p q (p + q) x p q rfl) := h1
        rw [LabG.delta_self M p q (p + q) rfl x] at h2
        exact h2
      rw [key]

def fdef {R : RawGrRing} (M N : RawBiGrComplex R) (g : DgHom (totMod M) (totMod N)) :
    BiGrHom M N :=
  ⟨fun p q x => g.fn (p + q) (LabS.delta M p q (p + q) x) p q rfl⟩

theorem fdef_add {R : RawGrRing} (M N : RawBiGrComplex R) (hM : IsBiGrComplex M)
    (g : DgHom (totMod M) (totMod N)) (hg : IsDgHom g)
    (p q : Int) (x y : (M.comp p q).car) :
    (fdef M N g).fn p q ((M.comp p q).add x y) =
      (N.comp p q).add ((fdef M N g).fn p q x) ((fdef M N g).fn p q y) := by
  have h1 := hg.map_add (p + q) (LabS.delta M p q (p + q) x) (LabS.delta M p q (p + q) y)
  have h2 := tot_congr N (p + q) h1 p q rfl
  have h3 : g.fn (p + q) (LabS.delta M p q (p + q) ((M.comp p q).add x y)) p q rfl =
      g.fn (p + q) ((totComp M (p + q)).add (LabS.delta M p q (p + q) x)
        (LabS.delta M p q (p + q) y)) p q rfl := by
    rw [LabG.delta_add M hM.isAb p q (p + q) x y]
  exact h3.trans h2

theorem fdef_act {R : RawGrRing} (M N : RawBiGrComplex R) (hM : IsBiGrComplex M)
    (g : DgHom (totMod M) (totMod N)) (hg : IsDgHom g)
    (i p q q' : Int) (h : i + q = q') (r : (R.deg i).car) (x : (M.comp p q).car) :
    (fdef M N g).fn p q' (M.act i p q q' h r x) =
      N.act i p q q' h r ((fdef M N g).fn p q x) := by
  have hnm : i + (p + q) = p + q' := by omega
  have h1 := hg.map_act i (p + q) (p + q') hnm r (LabS.delta M p q (p + q) x)
  rw [act_delta M hM i p q q' (p + q) (p + q') h rfl hnm r x] at h1
  have h2 := tot_congr N (p + q') h1 p q' rfl
  have h3 := tot_act_apply N i (p + q) (p + q') hnm r
    (g.fn (p + q) (LabS.delta M p q (p + q) x)) p q' rfl q h rfl
  exact h2.trans h3

theorem fdef_d {R : RawGrRing} (M N : RawBiGrComplex R) (hM : IsBiGrComplex M)
    (hN : IsBiGrComplex N) (g : DgHom (totMod M) (totMod N)) (hg : IsDgHom g)
    (p p' q : Int) (h : p + 1 = p') (x : (M.comp p q).car) :
    (fdef M N g).fn p' q (M.d p p' q h x) = N.d p p' q h ((fdef M N g).fn p q x) := by
  have hnm : p + q + 1 = p' + q := by omega
  have h1 := hg.map_d (p + q) (p' + q) hnm (LabS.delta M p q (p + q) x)
  rw [d_delta M hM p p' q (p + q) (p' + q) h rfl hnm x] at h1
  have h2 := tot_congr N (p' + q) h1 p' q rfl
  have h5 := tot_d_apply N (p + q) (p' + q) hnm
    (g.fn (p + q) (LabS.delta M p q (p + q) x)) p' q rfl p h rfl
  have h3 : (fdef M N g).fn p' q (signAct (M.comp p' q) q (M.d p p' q h x)) =
      signAct (N.comp p' q) q (N.d p p' q h ((fdef M N g).fn p q x)) := h2.trans h5
  have h4 := LabG.sign_map (hM.isAb p' q) (hN.isAb p' q) ((fdef M N g).fn p' q)
    (fdef_add M N hM g hg p' q) q (M.d p p' q h x)
  exact LabG.sign_inj (hN.isAb p' q) q _ _ (h4.symm.trans h3)

theorem fdef_tot {R : RawGrRing} (M N : RawBiGrComplex R)
    (cM : ∀ (p q : Int), q ≠ 0 → ∀ x : (M.comp p q).car, x = (M.comp p q).zero)
    (cN : ∀ (p q : Int), q ≠ 0 → ∀ y : (N.comp p q).car, y = (N.comp p q).zero)
    (g : DgHom (totMod M) (totMod N)) : totMap (fdef M N g) = g := by
  have key : (totMap (fdef M N g)).fn = g.fn := by
    funext n X
    apply tot_ext N n
    intro p q hpq
    show g.fn (p + q) (LabS.delta M p q (p + q) (X p q hpq)) p q rfl = g.fn n X p q hpq
    subst hpq
    by_cases hq : q = 0
    · subst hq
      have e : LabS.delta M p 0 (p + 0) (X p 0 rfl) = X := by
        apply tot_ext M (p + 0)
        intro p1 q1 h1
        by_cases hq1 : q1 = 0
        · subst hq1
          have hp : p1 = p := by omega
          subst hp
          exact LabG.delta_self M _ 0 _ h1 _
        · exact (cM p1 q1 hq1 _).trans (cM p1 q1 hq1 _).symm
      rw [e]
    · exact (cN p q hq _).trans (cN p q hq _).symm
  cases g with
  | mk G => exact congrArg DgHom.mk key

theorem ff :
    part2_fixed_internal_full_faithfulness := by
  unfold part2_fixed_internal_full_faithfulness
  intro R M N _ hM hN cM cN
  exact ⟨fun f₁ f₂ h => faithful M N f₁ f₂ h, fun g hg =>
    ⟨fdef M N g, ⟨fdef_add M N hM g hg, fdef_act M N hM g hg, fdef_d M N hM hN g hg⟩,
      fdef_tot M N cM cN g⟩⟩
end LabK

namespace LabP
open OMA.S_mo_416300

theorem ofNat_cast (n : Nat) : Int.ofNat n = (n : Int) := rfl

theorem intAb : IsAbGrp intAbGrp :=
  ⟨fun (x y z : Int) => Int.add_assoc x y z, fun (x : Int) => Int.zero_add x,
    fun (x : Int) => Int.add_right_neg x, fun (x y : Int) => Int.add_comm x y⟩

theorem zeroAb : IsAbGrp zeroAbGrp :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem polyRing :
    IsGrRing polyGrRing where
  isAb := by
    intro i
    rcases i with i | i
    · exact intAb
    · exact zeroAb
  mul_add_left := by
    intro i j k h a₁ a₂ b
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      first
        | rfl
        | exact Int.add_mul a₁ a₂ b
  mul_add_right := by
    intro i j k h a b₁ b₂
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      first
        | rfl
        | exact Int.mul_add a b₁ b₂
  mul_assoc := by
    intro i j k ij jk ijk hij hjk h1 h2 a b c
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
    rcases ij with ij | ij <;> rcases jk with jk | jk <;> rcases ijk with ijk | ijk <;>
      first
        | rfl
        | exact Int.mul_assoc a b c
        | exact (Int.zero_mul _).trans (Int.mul_zero _).symm
        | exact Int.zero_mul _
        | exact (Int.mul_zero _).symm
        | (exfalso; simp only [ofNat_cast] at *; omega)
  one_mul := by
    intro i h a
    rcases i with i | i
    · exact Int.one_mul a
    · rfl
  mul_one := by
    intro i h a
    rcases i with i | i
    · exact Int.mul_one a
    · rfl
  mul_proof_irrel := fun _ _ _ _ _ _ _ => rfl

theorem augValid :
    IsBiGrComplex augMod where
  isAb := by
    intro p q
    rcases p with (_ | p) | p <;> rcases q with (_ | q) | q <;>
      first
        | exact intAb
        | exact zeroAb
  act_add_left := by
    intro i p q q' h r₁ r₂ x
    rcases p with (_ | p) | p <;> rcases q' with (_ | q') | q' <;>
    rcases i with (_ | i) | i <;> rcases q with (_ | q) | q <;>
      first
        | rfl
        | exact Int.add_mul r₁ r₂ x
  act_add_right := by
    intro i p q q' h r x y
    rcases p with (_ | p) | p <;> rcases q' with (_ | q') | q' <;>
    rcases i with (_ | i) | i <;> rcases q with (_ | q) | q <;>
      first
        | rfl
        | exact Int.mul_add r x y
  act_mul := by
    intro i j ij p q jq ijq hij hjq h1 h2 r s x
    rcases p with (_ | p) | p <;> rcases ijq with (_ | ijq) | ijq <;> try rfl
    rcases ij with (_ | ij) | ij <;> rcases q with (_ | q) | q <;>
    rcases i with (_ | i) | i <;> rcases jq with (_ | jq) | jq <;>
    rcases j with (_ | j) | j <;>
      first
        | rfl
        | exact Int.mul_assoc r s x
        | exact Int.zero_mul x
        | exact (Int.mul_zero r).symm
        | (exfalso; simp only [ofNat_cast] at *; omega)
  act_one := by
    intro p q h x
    rcases p with (_ | p) | p <;> rcases q with (_ | q) | q <;>
      first
        | rfl
        | exact Int.one_mul x
  d_add := by
    intro p p' q h x y
    rcases p' with (_ | p') | p' <;> rcases q with (_ | q) | q <;> rfl
  d_act := by
    intro i p p' q q' hp hq r x
    rcases p' with (_ | p') | p' <;> rcases q' with (_ | q') | q' <;>
    rcases i with (_ | i) | i <;> rcases q with (_ | q) | q <;>
      first
        | rfl
        | exact (Int.mul_zero r).symm
  d_sq := fun _ _ _ _ _ _ _ => rfl

theorem ab_add_zero {A : RawAbGrp} (hA : IsAbGrp A) (x : A.car) : A.add x A.zero = x :=
  (hA.add_comm x A.zero).trans (hA.zero_add x)

theorem ab_cancel {A : RawAbGrp} (hA : IsAbGrp A) (x y z : A.car)
    (h : A.add x y = A.add x z) : y = z := by
  have e : ∀ w : A.car, A.add (A.neg x) (A.add x w) = w := fun w =>
    (hA.add_assoc (A.neg x) x w).symm.trans
      ((congrArg (fun t => A.add t w) ((hA.add_comm (A.neg x) x).trans (hA.add_neg x))).trans
        (hA.zero_add w))
  exact (e y).symm.trans ((congrArg (A.add (A.neg x)) h).trans (e z))

theorem ab_neg_neg {A : RawAbGrp} (hA : IsAbGrp A) (x : A.car) : A.neg (A.neg x) = x :=
  ab_cancel hA (A.neg x) (A.neg (A.neg x)) x
    ((hA.add_neg (A.neg x)).trans ((hA.add_comm (A.neg x) x).trans (hA.add_neg x)).symm)

theorem ab_neg_add {A : RawAbGrp} (hA : IsAbGrp A) (x y : A.car) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
    rw [hA.add_assoc x y, hA.add_comm (A.neg x) (A.neg y), ← hA.add_assoc y (A.neg y) (A.neg x),
      hA.add_neg y, hA.zero_add, hA.add_neg x]
  exact ab_cancel hA (A.add x y) _ _ ((hA.add_neg (A.add x y)).trans h.symm)

theorem ab_map_zero {A B : RawAbGrp} (hA : IsAbGrp A) (hB : IsAbGrp B) (f : A.car → B.car)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero :=
  ab_cancel hB (f A.zero) (f A.zero) B.zero
    (((hf A.zero A.zero).symm.trans (congrArg f (hA.zero_add A.zero))).trans
      (ab_add_zero hB (f A.zero)).symm)

theorem ab_map_neg {A B : RawAbGrp} (hA : IsAbGrp A) (hB : IsAbGrp B) (f : A.car → B.car)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (x : A.car) : f (A.neg x) = B.neg (f x) :=
  ab_cancel hB (f x) (f (A.neg x)) (B.neg (f x))
    (((hf x (A.neg x)).symm.trans ((congrArg f (hA.add_neg x)).trans (ab_map_zero hA hB f hf))).trans
      (hB.add_neg (f x)).symm)

theorem shiftCoh_valid {R : RawGrRing} {M : RawBiGrComplex R} (hM : IsBiGrComplex M) :
    IsBiGrComplex (shiftCoh M) where
  isAb := fun p q => hM.isAb (p + 1) q
  act_add_left := fun i p q q' h r₁ r₂ x => hM.act_add_left i (p + 1) q q' h r₁ r₂ x
  act_add_right := fun i p q q' h r x y => hM.act_add_right i (p + 1) q q' h r x y
  act_mul := fun i j ij p q jq ijq hij hjq h1 h2 r s x =>
    hM.act_mul i j ij (p + 1) q jq ijq hij hjq h1 h2 r s x
  act_one := fun p q h x => hM.act_one (p + 1) q h x
  d_add := fun p p' q h x y =>
    (congrArg (M.comp (p' + 1) q).neg
      (hM.d_add (p + 1) (p' + 1) q (congrArg (· + 1) h) x y)).trans
      (ab_neg_add (hM.isAb (p' + 1) q) _ _)
  d_act := fun i p p' q q' hp hq r x =>
    (congrArg (M.comp (p' + 1) q').neg
      (hM.d_act i (p + 1) (p' + 1) q q' (congrArg (· + 1) hp) hq r x)).trans
      (ab_map_neg (hM.isAb (p' + 1) q) (hM.isAb (p' + 1) q')
        (M.act i (p' + 1) q q' hq r)
        (fun a b => hM.act_add_right i (p' + 1) q q' hq r a b)
        (M.d (p + 1) (p' + 1) q (congrArg (· + 1) hp) x)).symm
  d_sq := fun p p' p'' q h1 h2 x =>
    (congrArg (M.comp (p'' + 1) q).neg
      ((ab_map_neg (hM.isAb (p' + 1) q) (hM.isAb (p'' + 1) q)
          (M.d (p' + 1) (p'' + 1) q (congrArg (· + 1) h2))
          (fun a b => hM.d_add (p' + 1) (p'' + 1) q (congrArg (· + 1) h2) a b)
          (M.d (p + 1) (p' + 1) q (congrArg (· + 1) h1) x)).trans
        (congrArg (M.comp (p'' + 1) q).neg
          (hM.d_sq (p + 1) (p' + 1) (p'' + 1) q (congrArg (· + 1) h1)
            (congrArg (· + 1) h2) x)))).trans
      (ab_neg_neg (hM.isAb (p'' + 1) q) _)

theorem shiftIntPos_valid {R : RawGrRing} {M : RawBiGrComplex R} (hM : IsBiGrComplex M) :
    IsBiGrComplex (shiftIntPos M) where
  isAb := fun p q => hM.isAb p (q + 1)
  act_add_left := fun i p q q' h r₁ r₂ x =>
    hM.act_add_left i p (q + 1) (q' + 1) (by omega) r₁ r₂ x
  act_add_right := fun i p q q' h r x y =>
    hM.act_add_right i p (q + 1) (q' + 1) (by omega) r x y
  act_mul := fun i j ij p q jq ijq hij hjq h1 h2 r s x =>
    hM.act_mul i j ij p (q + 1) (jq + 1) (ijq + 1) hij (by omega) (by omega) (by omega) r s x
  act_one := fun p q h x => hM.act_one p (q + 1) (by omega) x
  d_add := fun p p' q h x y => hM.d_add p p' (q + 1) h x y
  d_act := fun i p p' q q' hp hq r x =>
    hM.d_act i p p' (q + 1) (q' + 1) hp (by omega) r x
  d_sq := fun p p' p'' q h1 h2 x => hM.d_sq p p' p'' (q + 1) h1 h2 x

theorem shiftCohAug :
    IsBiGrComplex (shiftCoh augMod) := shiftCoh_valid augValid

theorem shiftPosAug :
    IsBiGrComplex (shiftIntPos augMod) := shiftIntPos_valid augValid
end LabP

namespace LabQ
open OMA.S_mo_416300

/-- two elements of the totalization of the internally shifted module agree as soon as they agree
in bidegree (0, -1): every other component is a one-element type -/
theorem extB (m : Int) (u v : (totComp (shiftIntPos augMod) m).car)
    (H : ∀ h : Int.ofNat 0 + Int.negSucc 0 = m,
      u (Int.ofNat 0) (Int.negSucc 0) h = v (Int.ofNat 0) (Int.negSucc 0) h) :
    u = v := by
  funext p q hpq
  rcases p with (_ | k) | k
  · rcases q with k' | (_ | k')
    · rfl
    · exact H hpq
    · rfl
  · rfl
  · rfl

/-- two elements of the totalization of the cohomologically shifted module agree as soon as they
agree in bidegree (-1, 0): every other component is a one-element type -/
theorem extA (m : Int) (u v : (totComp (shiftCoh augMod) m).car)
    (H : ∀ h : Int.negSucc 0 + Int.ofNat 0 = m,
      u (Int.negSucc 0) (Int.ofNat 0) h = v (Int.negSucc 0) (Int.ofNat 0) h) :
    u = v := by
  funext p q hpq
  rcases p with k | (_ | k)
  · rfl
  · rcases q with (_ | k') | k'
    · exact H hpq
    · rfl
    · rfl
  · rfl

/-- the forward map: the component (0, -1) of the image is the component (-1, 0) of the argument -/
def fwd : DgHom (totMod (shiftCoh augMod)) (totMod (shiftIntPos augMod)) where
  fn _ x p q hpq :=
    match p, q, hpq with
    | Int.ofNat 0, Int.negSucc 0, h =>
        x (Int.negSucc 0) (Int.ofNat 0) ((Int.add_comm _ _).trans h)
    | p, q, _ => ((shiftIntPos augMod).comp p q).zero

/-- the backward map: the component (-1, 0) of the image is the component (0, -1) of the argument -/
def bwd : DgHom (totMod (shiftIntPos augMod)) (totMod (shiftCoh augMod)) where
  fn _ y p q hpq :=
    match p, q, hpq with
    | Int.negSucc 0, Int.ofNat 0, h =>
        y (Int.ofNat 0) (Int.negSucc 0) ((Int.add_comm _ _).trans h)
    | p, q, _ => ((shiftCoh augMod).comp p q).zero

theorem bwd_fwd (n : Int) (x : ((totMod (shiftCoh augMod)).comp n).car) :
    bwd.fn n (fwd.fn n x) = x := by
  refine extA n _ _ ?_
  intro h
  rfl

theorem fwd_bwd (n : Int) (y : ((totMod (shiftIntPos augMod)).comp n).car) :
    fwd.fn n (bwd.fn n y) = y := by
  refine extB n _ _ ?_
  intro h
  rfl

theorem fwd_hom : IsDgHom fwd where
  map_add n x y := by
    refine extB n _ _ ?_
    intro h
    rfl
  map_act i n m h r x := by
    refine extB m _ _ ?_
    intro h'
    rcases i with (_ | k) | k
    · rfl
    · rfl
    · rfl
  map_d n m h x := by
    refine extB m _ _ ?_
    intro h'
    rfl

theorem bwd_hom : IsDgHom bwd where
  map_add n x y := by
    refine extA n _ _ ?_
    intro h
    rfl
  map_act i n m h r x := by
    refine extA m _ _ ?_
    intro h'
    rcases i with (_ | k) | k
    · rfl
    · rfl
    · rfl
  map_d n m h x := by
    refine extA m _ _ ?_
    intro h'
    rfl

theorem iso :
    ∃ iso : DgHom (totMod (shiftCoh augMod)) (totMod (shiftIntPos augMod)), IsDgIso iso := by
  refine ⟨fwd, ?_⟩
  unfold IsDgIso
  exact ⟨fwd_hom, bwd, bwd_hom, bwd_fwd, fwd_bwd⟩
end LabQ

namespace LabN
open OMA.S_mo_416300

/-- arithmetic core: an integer that is zero cannot satisfy 1 + (-z) = 0 -/
theorem int_core (z : Int) (h0 : z = 0) (h1 : Int.add 1 (Int.neg z) = 0) : False := by
  subst h0
  exact absurd h1 (by decide)

theorem noRoof :
    ¬ ∃ (X : RawBiGrComplex polyGrRing)
      (s : BiGrHom X (shiftCoh augMod))
      (t : BiGrHom X (shiftIntPos augMod)),
      IsBiGrComplex X ∧ IsBiGrQuasiIso s ∧ IsBiGrQuasiIso t := by
  rintro ⟨X, s, t, _, ⟨hs, _, hssurj⟩, ⟨_, htinj, _⟩⟩
  obtain ⟨x, w, hx, hxw⟩ :=
    hssurj (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0) rfl rfl (1 : Int) rfl
  obtain ⟨u, hu⟩ :=
    htinj (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 0) (Int.ofNat 0) rfl rfl x hx ⟨PUnit.unit, rfl⟩
  have h1 := hs.map_d (Int.negSucc 1) (Int.negSucc 0) (Int.ofNat 0) rfl u
  rw [← hu] at h1
  exact int_core (s.fn (Int.negSucc 0) (Int.ofNat 0) x) h1 hxw

end LabN

namespace LabA
open OMA.S_mo_416300
theorem p1 : part1_comparison_functor := by
  unfold part1_comparison_functor
  intro R hR
  exact ⟨LabT.totIsDg R hR, LabB.mapIsHom R hR, LabB.mapId R, LabB.mapComp R, LabB.homotopy R hR,
    fun M N f hM hN => ⟨LabE.qisFwd R hR M N f hM hN, LabF.qisBwd R hR M N f hM hN⟩, LabH.shear R hR⟩
theorem p3 : part3_non_inclusion_witness := by
  unfold part3_non_inclusion_witness
  exact ⟨LabP.polyRing, LabP.augValid, LabP.shiftCohAug, LabP.shiftPosAug, LabQ.iso, LabN.noRoof⟩
theorem result : type_of% @OMA.S_mo_416300.main := ⟨p1, LabK.ff, p3⟩
end LabA

theorem OMA.solution : type_of% @OMA.S_mo_416300.main := LabA.result
