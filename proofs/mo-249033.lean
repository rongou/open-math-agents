import OMAStatements.S_mo_249033
import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.CategoryTheory.Shift.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
Draft proof for mo-249033.
-/

namespace MO249033

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev k := ZMod 2
abbrev F := GaloisField 2 5

def σ : F ≃+* F :=
  RingEquiv.ofBijective (frobenius F 2)
    ((Finite.injective_iff_bijective).1 (RingHom.injective (frobenius F 2)))

lemma σ_apply (x : F) : σ x = x ^ 2 := rfl

lemma σ_pow_four_ne_one : σ ^ (4 : ℤ) ≠ 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  intro h
  have h16 : ∀ x : F, x ^ 16 = x := by
    intro x
    have hx : (σ ^ (4 : ℤ)) x = x := by rw [h]; rfl
    have h4 : (σ ^ (4 : ℤ)) x = σ (σ (σ (σ x))) := rfl
    rw [h4, σ_apply, σ_apply, σ_apply, σ_apply] at hx
    ring_nf at hx ⊢
    exact hx
  have hp : (Polynomial.X ^ 16 - Polynomial.X : Polynomial F) ≠ 0 := by
    intro hp0
    have hc := congr_arg (fun p => Polynomial.coeff p 16) hp0
    simp [Polynomial.coeff_X] at hc
  have hroots : ∀ x : F, x ∈ (Polynomial.X ^ 16 - Polynomial.X : Polynomial F).roots := by
    intro x
    rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    simp [h16 x]
  have hcard : Fintype.card F ≤ (Polynomial.X ^ 16 - Polynomial.X : Polynomial F).roots.card := by
    calc Fintype.card F
        = Finset.univ.card := rfl
      _ ≤ (Polynomial.X ^ 16 - Polynomial.X : Polynomial F).roots.toFinset.card := by
          apply Finset.card_le_card
          intro x _
          exact Multiset.mem_toFinset.2 (hroots x)
      _ ≤ (Polynomial.X ^ 16 - Polynomial.X : Polynomial F).roots.card :=
          Multiset.toFinset_card_le _
  have hdeg : (Polynomial.X ^ 16 - Polynomial.X : Polynomial F).roots.card ≤ 16 := by
    calc (Polynomial.X ^ 16 - Polynomial.X : Polynomial F).roots.card
        ≤ (Polynomial.X ^ 16 - Polynomial.X : Polynomial F).natDegree := Polynomial.card_roots' _
      _ ≤ 16 := by compute_degree!
  have hF : Fintype.card F = 32 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 5 (by norm_num)]
    norm_num
  omega

structure Obj : Type where
  n : ℕ

structure Hom (X Y : Obj) : Type where
  toFun : (Fin X.n → F) →ₗ[F] (Fin Y.n → F)

lemma Hom.ext {X Y : Obj} {f g : Hom X Y} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; congr

instance : Category.{0} Obj where
  Hom X Y := Hom X Y
  id X := ⟨LinearMap.id⟩
  comp f g := ⟨g.toFun.comp f.toFun⟩
  id_comp _ := by cases ‹_›; rfl
  comp_id _ := by cases ‹_›; rfl
  assoc _ _ _ := by cases ‹_›; rfl

lemma hom_ext {X Y : Obj} {f g : X ⟶ Y} (h : ∀ v i, f.toFun v i = g.toFun v i) : f = g := by
  apply Hom.ext
  exact LinearMap.ext fun v => funext fun i => h v i

instance (X Y : Obj) : AddCommGroup (X ⟶ Y) :=
  Equiv.addCommGroup (⟨Hom.toFun, Hom.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩ :
    (X ⟶ Y) ≃ ((Fin X.n → F) →ₗ[F] (Fin Y.n → F)))

@[simp] lemma add_toFun {X Y : Obj} (f g : X ⟶ Y) : (f + g).toFun = f.toFun + g.toFun := rfl
@[simp] lemma zero_toFun {X Y : Obj} : (0 : X ⟶ Y).toFun = 0 := rfl
@[simp] lemma neg_toFun {X Y : Obj} (f : X ⟶ Y) : (-f).toFun = -f.toFun := rfl
@[simp] lemma sub_toFun {X Y : Obj} (f g : X ⟶ Y) : (f - g).toFun = f.toFun - g.toFun := rfl
@[simp] lemma comp_toFun {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun.comp f.toFun := rfl
@[simp] lemma id_toFun {X : Obj} : (𝟙 X : X ⟶ X).toFun = LinearMap.id := rfl

instance : Preadditive Obj where
  homGroup X Y := inferInstance
  add_comp _ _ _ f g h := by apply hom_ext; intro v i; simp
  comp_add _ _ _ f g h := by apply hom_ext; intro v i; simp

instance (X Y : Obj) : Module k (X ⟶ Y) where
  smul c f := ⟨(algebraMap k F c) • f.toFun⟩
  one_smul f := by apply Hom.ext; change (algebraMap k F 1) • f.toFun = f.toFun; simp
  mul_smul a b f := by
    apply Hom.ext
    change (algebraMap k F (a * b)) • f.toFun = (algebraMap k F a) • ((algebraMap k F b) • f.toFun)
    simp [map_mul, mul_smul]
  smul_zero c := by
    apply Hom.ext
    change (algebraMap k F c) • (0 : (Fin X.n → F) →ₗ[F] (Fin Y.n → F)) = 0
    simp
  smul_add c f g := by
    apply Hom.ext
    change (algebraMap k F c) • (f.toFun + g.toFun) =
      (algebraMap k F c) • f.toFun + (algebraMap k F c) • g.toFun
    simp [smul_add]
  add_smul a b f := by
    apply Hom.ext
    change (algebraMap k F (a + b)) • f.toFun =
      (algebraMap k F a) • f.toFun + (algebraMap k F b) • f.toFun
    simp [map_add, add_smul]
  zero_smul f := by apply Hom.ext; change (algebraMap k F 0) • f.toFun = 0; simp

@[simp] lemma smul_toFun {X Y : Obj} (c : k) (f : X ⟶ Y) :
    (c • f).toFun = (algebraMap k F c) • f.toFun := rfl

instance : Linear k Obj where
  homModule X Y := inferInstance
  smul_comp _ _ _ c f g := by apply hom_ext; intro v i; simp
  comp_smul _ _ _ f c g := by apply hom_ext; intro v i; simp

lemma zero_isZero : IsZero (⟨0⟩ : Obj) := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => by
    apply hom_ext; intro v i
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv; simp⟩⟩,
    fun Y => ⟨⟨⟨0⟩, fun f => by apply hom_ext; intro v i; exact Fin.elim0 i⟩⟩⟩

instance : HasZeroObject Obj where
  zero := ⟨⟨0⟩, zero_isZero⟩

def binaryBicone (X Y : Obj) : BinaryBicone X Y where
  pt := ⟨X.n + Y.n⟩
  fst := ⟨{ toFun := fun v i => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }⟩
  snd := ⟨{ toFun := fun v i => v ⟨X.n + i.val, Nat.add_lt_add_left i.isLt _⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }⟩
  inl := ⟨{ toFun := fun v p => if h : p.val < X.n then v ⟨p.val, h⟩ else 0
            map_add' := fun u v => by
              ext p
              change (if h : p.val < X.n then (u + v) ⟨p.val, h⟩ else 0) =
                (if h : p.val < X.n then u ⟨p.val, h⟩ else 0) +
                (if h : p.val < X.n then v ⟨p.val, h⟩ else 0)
              by_cases h : p.val < X.n <;> simp [h]
            map_smul' := fun c v => by
              ext p
              change (if h : p.val < X.n then (c • v) ⟨p.val, h⟩ else 0) =
                c • (if h : p.val < X.n then v ⟨p.val, h⟩ else 0)
              by_cases h : p.val < X.n <;> simp [h] }⟩
  inr := ⟨{ toFun := fun v p =>
              if h : p.val < X.n then 0 else v ⟨p.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.isLt⟩
            map_add' := fun u v => by
              ext p
              change (if h : p.val < X.n then 0 else (u + v) ⟨p.val - X.n, _⟩) =
                (if h : p.val < X.n then 0 else u ⟨p.val - X.n, _⟩) +
                (if h : p.val < X.n then 0 else v ⟨p.val - X.n, _⟩)
              by_cases h : p.val < X.n <;> simp [h]
            map_smul' := fun c v => by
              ext p
              change (if h : p.val < X.n then 0 else (c • v) ⟨p.val - X.n, _⟩) =
                c • (if h : p.val < X.n then 0 else v ⟨p.val - X.n, _⟩)
              by_cases h : p.val < X.n <;> simp [h] }⟩
  inl_fst := by apply hom_ext; intro v i; simp [i.isLt]
  inl_snd := by apply hom_ext; intro v i; simp [show ¬(X.n + i.val < X.n) by omega]
  inr_fst := by apply hom_ext; intro v i; simp [i.isLt]
  inr_snd := by
    apply hom_ext; intro v i
    have h1 : ¬(X.n + i.val < X.n) := by omega
    simp [h1]

instance : HasBinaryBiproducts Obj where
  has_binary_biproduct X Y := ⟨⟨{
    bicone := binaryBicone X Y
    isBilimit := {
      isLimit := {
        lift := fun s =>
          let fst : s.pt ⟶ X := BinaryFan.fst s
          let snd : s.pt ⟶ Y := BinaryFan.snd s
          ⟨{
            toFun := fun v p =>
              if h : p.val < X.n then fst.toFun v ⟨p.val, h⟩
              else snd.toFun v ⟨p.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.isLt⟩
            map_add' := fun u v => by
              ext p
              change (if h : p.val < X.n then fst.toFun (u + v) ⟨p.val, h⟩ else snd.toFun (u + v) ⟨p.val - X.n, _⟩) =
                (if h : p.val < X.n then fst.toFun u ⟨p.val, h⟩ else snd.toFun u ⟨p.val - X.n, _⟩) +
                (if h : p.val < X.n then fst.toFun v ⟨p.val, h⟩ else snd.toFun v ⟨p.val - X.n, _⟩)
              by_cases h : p.val < X.n <;> simp [h, map_add]
            map_smul' := fun c v => by
              ext p
              change (if h : p.val < X.n then fst.toFun (c • v) ⟨p.val, h⟩ else snd.toFun (c • v) ⟨p.val - X.n, _⟩) =
                c • (if h : p.val < X.n then fst.toFun v ⟨p.val, h⟩ else snd.toFun v ⟨p.val - X.n, _⟩)
              by_cases h : p.val < X.n <;> simp [h, map_smul] }⟩
        fac := fun s j => by
          rcases j with ⟨⟨⟩⟩ <;> apply hom_ext <;> intro v i
          · dsimp [binaryBicone] at i ⊢
            change (if h : i.val < X.n then (BinaryFan.fst s).toFun v ⟨i.val, h⟩ else _) = _
            rw [dif_pos i.isLt]; rfl
          · dsimp [binaryBicone] at i ⊢
            change (if h : X.n + i.val < X.n then _ else (BinaryFan.snd s).toFun v ⟨X.n + i.val - X.n, _⟩) = _
            have h1 : ¬(X.n + i.val < X.n) := by omega
            rw [dif_neg h1]
            change (BinaryFan.snd s).toFun v ⟨X.n + i.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (Nat.add_lt_add_left i.isLt _)⟩ =
              (BinaryFan.snd s).toFun v i
            apply congr_arg ((BinaryFan.snd s).toFun v)
            apply Fin.ext; exact Nat.add_sub_cancel_left X.n i.val
        uniq := fun s m hm => by
          apply hom_ext; intro v p
          dsimp [binaryBicone]
          change m.toFun v p = if h : p.val < X.n then (BinaryFan.fst s).toFun v ⟨p.val, h⟩ else _
          by_cases h : p.val < X.n
          · rw [dif_pos h]
            exact congr_arg (fun f => f.toFun v ⟨p.val, h⟩) (hm ⟨WalkingPair.left⟩)
          · rw [dif_neg h]
            have hp : m.toFun v p = (m ≫ (binaryBicone X Y).snd).toFun v ⟨p.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.isLt⟩ := by
              change m.toFun v p = m.toFun v ⟨X.n + (p.val - X.n), Nat.add_lt_add_left (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.isLt) _⟩
              exact congr_arg (m.toFun v) (Fin.ext (by simp; omega))
            rw [hp]
            exact congr_arg (fun f => f.toFun v ⟨p.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.isLt⟩)
              (hm ⟨WalkingPair.right⟩) }
      isColimit := {
        desc := fun s =>
          let inl : X ⟶ s.pt := BinaryCofan.inl s
          let inr : Y ⟶ s.pt := BinaryCofan.inr s
          ⟨{
            toFun := fun v =>
              inl.toFun (fun i => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) +
              inr.toFun (fun i => v ⟨X.n + i.val, Nat.add_lt_add_left i.isLt _⟩)
            map_add' := fun u v => by
              ext i
              have hL : (fun k : Fin X.n => (u + v) ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩) =
                  (fun k => u ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩) +
                  (fun k => v ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩) := rfl
              have hR : (fun k : Fin Y.n => (u + v) ⟨X.n + k.val, Nat.add_lt_add_left k.isLt _⟩) =
                  (fun k => u ⟨X.n + k.val, Nat.add_lt_add_left k.isLt _⟩) +
                  (fun k => v ⟨X.n + k.val, Nat.add_lt_add_left k.isLt _⟩) := rfl
              change (inl.toFun _ + inr.toFun _) i = (inl.toFun _ + inr.toFun _) i + (inl.toFun _ + inr.toFun _) i
              rw [hL, hR, map_add, map_add]
              simp only [Pi.add_apply]
              ring
            map_smul' := fun c v => by
              ext i
              have hL : (fun k : Fin X.n => (c • v) ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩) =
                  c • (fun k => v ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩) := rfl
              have hR : (fun k : Fin Y.n => (c • v) ⟨X.n + k.val, Nat.add_lt_add_left k.isLt _⟩) =
                  c • (fun k => v ⟨X.n + k.val, Nat.add_lt_add_left k.isLt _⟩) := rfl
              change (inl.toFun _ + inr.toFun _) i = c • (inl.toFun _ + inr.toFun _) i
              rw [hL, hR, map_smul, map_smul]
              simp only [Pi.add_apply, Pi.smul_apply, smul_add] }⟩
        fac := fun s j => by
          let inl : X ⟶ s.pt := BinaryCofan.inl s
          let inr : Y ⟶ s.pt := BinaryCofan.inr s
          rcases j with ⟨⟨⟩⟩ <;> apply hom_ext <;> intro v i
          · dsimp [binaryBicone] at v ⊢
            have hL : (fun k : Fin X.n => if h : k.val < X.n then v ⟨k.val, h⟩ else 0) = v := by
              ext k; simp [k.isLt]
            have hR : (fun k : Fin Y.n => if h : X.n + k.val < X.n then v ⟨X.n + k.val, h⟩ else 0) = 0 := by
              ext k; simp [show ¬(X.n + k.val < X.n) by omega]
            change inl.toFun (fun k : Fin X.n => if h : k.val < X.n then v ⟨k.val, h⟩ else 0) i +
              inr.toFun (fun k : Fin Y.n => if h : X.n + k.val < X.n then v ⟨X.n + k.val, h⟩ else 0) i =
              inl.toFun v i
            rw [hL, hR, map_zero, Pi.zero_apply, add_zero]
          · dsimp [binaryBicone] at v ⊢
            have hL : (fun k : Fin X.n => if h : k.val < X.n then (0 : F) else v ⟨k.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _))⟩) = 0 := by
              ext k; simp [k.isLt]
            have hR : (fun k : Fin Y.n => if h : X.n + k.val < X.n then (0 : F) else v ⟨X.n + k.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.add_lt_add_left k.isLt _)⟩) = v := by
              ext k; have hk : ¬(X.n + k.val < X.n) := by omega
              simp [hk]
            change inl.toFun (fun k : Fin X.n => if h : k.val < X.n then (0 : F) else v ⟨k.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _))⟩) i +
              inr.toFun (fun k : Fin Y.n => if h : X.n + k.val < X.n then (0 : F) else v ⟨X.n + k.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.add_lt_add_left k.isLt _)⟩) i =
              inr.toFun v i
            rw [hL, hR, map_zero, Pi.zero_apply, zero_add]
        uniq := fun s m hm => by
          apply hom_ext; intro v i
          let vL : Fin X.n → F := fun j => v ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
          let vR : Fin Y.n → F := fun j => v ⟨X.n + j.val, Nat.add_lt_add_left j.isLt _⟩
          have hv : v = (binaryBicone X Y).inl.toFun vL + (binaryBicone X Y).inr.toFun vR := by
            ext p
            change v p = (if h : p.val < X.n then vL ⟨p.val, h⟩ else 0) +
              (if h : p.val < X.n then 0 else vR ⟨p.val - X.n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) p.isLt⟩)
            by_cases h : p.val < X.n
            · simp [h, vL]; exact congr_arg v (by apply Fin.ext; rfl)
            · simp [h, vR, show X.n + (p.val - X.n) = p.val by omega]
              apply congr_arg v; apply Fin.ext; rfl
          let m' : (binaryBicone X Y).pt ⟶ s.pt := m
          change m'.toFun v i = (BinaryCofan.inl s).toFun vL i + (BinaryCofan.inr s).toFun vR i
          conv_lhs => rw [hv]
          rw [m'.toFun.map_add, Pi.add_apply]
          have hL : m'.toFun ((binaryBicone X Y).inl.toFun vL) i = (BinaryCofan.inl s).toFun vL i :=
            congr_arg (fun f => f.toFun vL i) (hm ⟨WalkingPair.left⟩)
          have hR : m'.toFun ((binaryBicone X Y).inr.toFun vR) i = (BinaryCofan.inr s).toFun vR i :=
            congr_arg (fun f => f.toFun vR i) (hm ⟨WalkingPair.right⟩)
          rw [hL, hR] } } }⟩⟩

def finBicone {n : ℕ} (f : Fin n → Obj) : Bicone f where
  pt := ⟨∑ i : Fin n, (f i).n⟩
  π j := ⟨{ toFun := fun v k => v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }⟩
  ι j := ⟨{ toFun := fun v p =>
              if h : (finSigmaFinEquiv (n := fun i => (f i).n).symm p).1 = j then
                v (cast (congr_arg (fun i => Fin (f i).n) h) (finSigmaFinEquiv (n := fun i => (f i).n).symm p).2)
              else 0
            map_add' := fun u v => by
              ext p
              by_cases h : (finSigmaFinEquiv (n := fun i => (f i).n).symm p).1 = j
              · simp [h, Pi.add_apply]
              · simp [h, Pi.add_apply]
            map_smul' := fun c v => by
              ext p
              by_cases h : (finSigmaFinEquiv (n := fun i => (f i).n).symm p).1 = j
              · simp [h, Pi.smul_apply]
              · simp [h, Pi.smul_apply] }⟩
  ι_π j j' := by
    apply hom_ext; intro v k
    by_cases h : j = j'
    · subst h
      change (if h1 : (finSigmaFinEquiv (n := fun i => (f i).n).symm (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)).1 = j then _ else 0) = _
      have hs : finSigmaFinEquiv (n := fun i => (f i).n).symm (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩) = ⟨j, k⟩ :=
        Equiv.symm_apply_apply (finSigmaFinEquiv (n := fun i => (f i).n)) ⟨j, k⟩
      rw [dif_pos (congr_arg Sigma.fst hs)]
      erw [dif_pos rfl]
      change v (cast _ (finSigmaFinEquiv (n := fun i => (f i).n).symm (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)).2) = v k
      congr 1; exact eq_of_heq ((cast_heq _ _).trans (by rw [hs]))
    · change (if h1 : (finSigmaFinEquiv (n := fun i => (f i).n).symm (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j', k⟩)).1 = j then _ else 0) = _
      have hs : finSigmaFinEquiv (n := fun i => (f i).n).symm (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j', k⟩) = ⟨j', k⟩ :=
        Equiv.symm_apply_apply (finSigmaFinEquiv (n := fun i => (f i).n)) ⟨j', k⟩
      rw [dif_neg (by rw [hs]; exact Ne.symm h)]
      simp [h]

instance : HasFiniteBiproducts Obj where
  out n := ⟨fun f => ⟨⟨{
    bicone := finBicone f
    isBilimit := {
      isLimit := {
        lift := fun s => ⟨{
          toFun := fun v p =>
            (s.π.app ⟨(finSigmaFinEquiv (n := fun i => (f i).n).symm p).1⟩).toFun v
              (finSigmaFinEquiv (n := fun i => (f i).n).symm p).2
          map_add' := fun u v => by
            ext p
            change (s.π.app _).toFun (u + v) _ = (s.π.app _).toFun u _ + (s.π.app _).toFun v _
            simp [map_add]
          map_smul' := fun c v => by
            ext p
            change (s.π.app _).toFun (c • v) _ = c * (s.π.app _).toFun v _
            simp [map_smul] }⟩
        fac := fun s ⟨j⟩ => by
          apply hom_ext; intro v k
          change (s.π.app ⟨(finSigmaFinEquiv (n := fun i => (f i).n).symm (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)).1⟩).toFun v
            (finSigmaFinEquiv (n := fun i => (f i).n).symm (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)).2 = (s.π.app ⟨j⟩).toFun v k
          rw [finSigmaFinEquiv.symm_apply_apply]
        uniq := fun s m hm => by
          apply hom_ext; intro v p
          let m' : s.pt ⟶ (finBicone f).pt := m
          have h1 := congr_arg (fun g => g.toFun v (finSigmaFinEquiv (n := fun i => (f i).n).symm p).2)
            (hm ⟨(finSigmaFinEquiv (n := fun i => (f i).n).symm p).1⟩)
          change m'.toFun v (finSigmaFinEquiv (n := fun i => (f i).n)
            ⟨(finSigmaFinEquiv (n := fun i => (f i).n).symm p).1,
             (finSigmaFinEquiv (n := fun i => (f i).n).symm p).2⟩) = _ at h1
          erw [finSigmaFinEquiv.apply_symm_apply] at h1
          exact h1 }
      isColimit := {
        desc := fun s =>
          let ιj (j : Fin n) : f j ⟶ s.pt := s.ι.app ⟨j⟩
          ⟨{
          toFun := fun v => ∑ j : Fin n, (ιj j).toFun (fun k => v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩))
          map_add' := fun u v => by
            ext q
            change (∑ j : Fin n, (ιj j).toFun (fun k => (u + v) (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩))) q =
              (∑ j : Fin n, (ιj j).toFun (fun k => u (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩))) q +
              (∑ j : Fin n, (ιj j).toFun (fun k => v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩))) q
            simp only [Finset.sum_apply, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsum : (fun k => (u + v) (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)) =
                (fun k => u (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)) +
                (fun k => v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)) := rfl
            rw [hsum, map_add, Pi.add_apply]
          map_smul' := fun c v => by
            ext q
            change (∑ j : Fin n, (ιj j).toFun (fun k => (c • v) (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩))) q =
              c • (∑ j : Fin n, (ιj j).toFun (fun k => v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩))) q
            simp only [Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsmul : (fun k => (c • v) (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)) =
                c • (fun k => v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)) := rfl
            rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul] }⟩
        fac := fun s ⟨j⟩ => by
          apply hom_ext; intro v q
          let ιj (j' : Fin n) : f j' ⟶ s.pt := s.ι.app ⟨j'⟩
          change (∑ j' : Fin n, (ιj j').toFun (fun k => ((finBicone f).ι j).toFun v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j', k⟩))) q =
            (ιj j).toFun v q
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · have hfun : (fun k => ((finBicone f).ι j).toFun v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)) = v := by
              ext k
              change (if h : (finSigmaFinEquiv (n := fun i => (f i).n).symm (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)).1 = j then _ else 0) = v k
              have hs : finSigmaFinEquiv (n := fun i => (f i).n).symm (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩) = ⟨j, k⟩ :=
                Equiv.symm_apply_apply (finSigmaFinEquiv (n := fun i => (f i).n)) ⟨j, k⟩
              rw [dif_pos (congr_arg Sigma.fst hs)]
              change v (cast _ (finSigmaFinEquiv (n := fun i => (f i).n).symm (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)).2) = v k
              congr 1; exact eq_of_heq ((cast_heq _ _).trans (by rw [hs]))
            rw [hfun]
          · intro j' _ hj'
            have h0 : (fun k => ((finBicone f).ι j).toFun v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j', k⟩)) = 0 := by
              ext k
              change (if h : (finSigmaFinEquiv (n := fun i => (f i).n).symm (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j', k⟩)).1 = j then _ else 0) = 0
              have hs : finSigmaFinEquiv (n := fun i => (f i).n).symm (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j', k⟩) = ⟨j', k⟩ :=
                Equiv.symm_apply_apply (finSigmaFinEquiv (n := fun i => (f i).n)) ⟨j', k⟩
              rw [dif_neg (by rw [hs]; exact hj')]
            rw [h0, map_zero, Pi.zero_apply]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        uniq := fun s m hm => by
          apply hom_ext; intro v q
          let m' : (finBicone f).pt ⟶ s.pt := m
          have hv : (v : Fin (finBicone f).pt.n → F) =
              ∑ j : Fin n, ((finBicone f).ι j).toFun (fun k => v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)) := by
            ext p
            erw [Finset.sum_apply (s := Finset.univ) (g := fun j => ((finBicone f).ι j).toFun (fun k => v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩))) p,
              Finset.sum_eq_single (finSigmaFinEquiv (n := fun i => (f i).n).symm p).1]
            · change v p = if h : (finSigmaFinEquiv (n := fun i => (f i).n).symm p).1 = (finSigmaFinEquiv (n := fun i => (f i).n).symm p).1 then _ else 0
              rw [dif_pos rfl, cast_eq]
              erw [finSigmaFinEquiv.apply_symm_apply]
            · intro j' _ hj'
              change (if h : (finSigmaFinEquiv (n := fun i => (f i).n).symm p).1 = j' then _ else 0) = 0
              rw [dif_neg (Ne.symm hj')]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          let ιj (j' : Fin n) : f j' ⟶ s.pt := s.ι.app ⟨j'⟩
          have h1 : m'.toFun v q = ∑ j : Fin n, (m'.toFun (((finBicone f).ι j).toFun (fun k => v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)))) q := by
            conv_lhs => rw [hv, map_sum]
            exact Finset.sum_apply q Finset.univ _
          have h2 : (∑ j : Fin n, (ιj j).toFun (fun k => v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩))) q =
              ∑ j : Fin n, (ιj j).toFun (fun k => v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)) q :=
            Finset.sum_apply q Finset.univ _
          change m'.toFun v q = (∑ j : Fin n, (ιj j).toFun (fun k => v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩))) q
          rw [h1, h2]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact congr_arg (fun g => g.toFun (fun k => v (finSigmaFinEquiv (n := fun i => (f i).n) ⟨j, k⟩)) q) (hm ⟨j⟩) } } }⟩⟩⟩

def twistFun (d : ℤ) {X Y : Obj} (f : X ⟶ Y) : X ⟶ Y :=
  ⟨{ toFun := fun v i => (σ ^ d) (f.toFun (fun j => (σ ^ (-d)) (v j)) i)
     map_add' := fun u v => by
       ext i
       have : (fun j => (σ ^ (-d)) ((u + v) j)) =
           (fun j => (σ ^ (-d)) (u j)) + (fun j => (σ ^ (-d)) (v j)) := by
         ext j; simp [map_add]
       rw [this, map_add, Pi.add_apply, map_add]
       rfl
     map_smul' := fun c v => by
       ext i
       have : (fun j => (σ ^ (-d)) ((c • v) j)) = (σ ^ (-d)) c • (fun j => (σ ^ (-d)) (v j)) := by
         ext j; simp
       rw [this, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
       have hinv : (σ ^ d) ((σ ^ (-d)) c) = c := by
         change ((σ ^ d) * (σ ^ (-d))) c = c
         rw [← zpow_add, add_neg_cancel, zpow_zero]
         rfl
       rw [hinv]
       rfl }⟩

def shiftFunctorObj (d : ℤ) : Obj ⥤ Obj where
  obj X := X
  map f := twistFun d f
  map_id X := by
    apply hom_ext; intro v i
    change (σ ^ d) ((σ ^ (-d)) (v i)) = v i
    change ((σ ^ d) * (σ ^ (-d))) (v i) = v i
    rw [← zpow_add, add_neg_cancel, zpow_zero]; rfl
  map_comp f g := by
    apply hom_ext; intro v i
    change (σ ^ d) (g.toFun (f.toFun (fun j => (σ ^ (-d)) (v j))) i) =
      (σ ^ d) (g.toFun (fun j => (σ ^ (-d)) ((σ ^ d) (f.toFun (fun k => (σ ^ (-d)) (v k)) j))) i)
    have : (fun j => (σ ^ (-d)) ((σ ^ d) (f.toFun (fun k => (σ ^ (-d)) (v k)) j))) =
        f.toFun (fun k => (σ ^ (-d)) (v k)) := by
      ext j
      change ((σ ^ (-d)) * (σ ^ d)) _ = _
      rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl
    rw [this]

def shiftMkCoreObj : ShiftMkCore Obj ℤ where
  F := shiftFunctorObj
  zero :=
    { hom := { app := fun X => 𝟙 X, naturality := (by
        intro X Y f
        apply hom_ext; intro v i
        change (σ ^ (0 : ℤ)) (f.toFun (fun j => (σ ^ (-(0 : ℤ))) (v j)) i) = f.toFun v i
        simp) }
      inv := { app := fun X => 𝟙 X, naturality := (by
        intro X Y f
        apply hom_ext; intro v i
        change f.toFun v i = (σ ^ (0 : ℤ)) (f.toFun (fun j => (σ ^ (-(0 : ℤ))) (v j)) i)
        simp) } }
  add a b :=
    { hom := { app := fun X => 𝟙 X, naturality := (by
        intro X Y f
        apply hom_ext; intro v i
        change (σ ^ (a + b)) (f.toFun (fun j => (σ ^ (-(a + b))) (v j)) i) =
          (σ ^ b) ((σ ^ a) (f.toFun (fun j => (σ ^ (-a)) ((σ ^ (-b)) (v j))) i))
        have h1 : σ ^ (a + b) = σ ^ b * σ ^ a := by rw [zpow_add, zpow_mul_comm]
        have h2 : σ ^ (-(a + b)) = σ ^ (-a) * σ ^ (-b) := by rw [neg_add, zpow_add]
        rw [h1, h2]; rfl) }
      inv := { app := fun X => 𝟙 X, naturality := (by
        intro X Y f
        apply hom_ext; intro v i
        change (σ ^ b) ((σ ^ a) (f.toFun (fun j => (σ ^ (-a)) ((σ ^ (-b)) (v j))) i)) =
          (σ ^ (a + b)) (f.toFun (fun j => (σ ^ (-(a + b))) (v j)) i)
        have h1 : σ ^ (a + b) = σ ^ b * σ ^ a := by rw [zpow_add, zpow_mul_comm]
        have h2 : σ ^ (-(a + b)) = σ ^ (-a) * σ ^ (-b) := by rw [neg_add, zpow_add]
        rw [h1, h2]; rfl) } }
  assoc_hom_app m₁ m₂ m₃ X := by
    apply Hom.ext; exact LinearMap.ext fun v => funext fun i => by
      change (twistFun m₃ (𝟙 X)).toFun v i = v i
      change (σ ^ m₃) ((σ ^ (-m₃)) (v i)) = v i
      change ((σ ^ m₃) * (σ ^ (-m₃))) (v i) = v i
      rw [← zpow_add, add_neg_cancel, zpow_zero]; rfl
  zero_add_hom_app n X := by
    apply Hom.ext; exact LinearMap.ext fun v => funext fun i => by
      change (𝟙 X : X ⟶ X).toFun v i = (twistFun n (𝟙 X)).toFun v i
      change v i = (σ ^ n) ((σ ^ (-n)) (v i))
      change v i = ((σ ^ n) * (σ ^ (-n))) (v i)
      rw [← zpow_add, add_neg_cancel, zpow_zero]; rfl
  add_zero_hom_app n X := rfl

instance : HasShift Obj ℤ := hasShiftMk (C := Obj) (A := ℤ) shiftMkCoreObj

instance (n : ℤ) : Functor.Additive (shiftFunctor Obj n) where
  map_add := by
    intro X Y f g
    change twistFun n (f + g) = twistFun n f + twistFun n g
    apply hom_ext; intro v i
    change (σ ^ n) ((f.toFun + g.toFun) (fun j => (σ ^ (-n)) (v j)) i) =
      (σ ^ n) (f.toFun (fun j => (σ ^ (-n)) (v j)) i) +
      (σ ^ n) (g.toFun (fun j => (σ ^ (-n)) (v j)) i)
    rw [LinearMap.add_apply, Pi.add_apply, map_add]

lemma σ_zpow_algebraMap (d : ℤ) (c : k) : (σ ^ d) (algebraMap k F c) = algebraMap k F c := by
  have h1 : σ (algebraMap k F c) = algebraMap k F c := by
    rw [σ_apply, ← map_pow]
    congr 1
    have hc : ∀ x : k, x ^ 2 = x := by decide
    exact hc c
  have hinv : σ⁻¹ (algebraMap k F c) = algebraMap k F c := by
    change σ.symm (algebraMap k F c) = algebraMap k F c
    apply σ.injective
    rw [σ.apply_symm_apply, h1]
  induction d using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [zpow_add, zpow_one]
    change (σ ^ (m : ℤ)) (σ (algebraMap k F c)) = algebraMap k F c
    rw [h1, ih]
  | pred m ih =>
    rw [zpow_sub, zpow_one]
    change (σ ^ (-m : ℤ)) (σ⁻¹ (algebraMap k F c)) = algebraMap k F c
    rw [hinv, ih]

instance (n : ℤ) : Functor.Linear k (shiftFunctor Obj n) where
  map_smul := by
    intro X Y f c
    change twistFun n (c • f) = c • twistFun n f
    apply hom_ext; intro v i
    change (σ ^ n) (((algebraMap k F c) • f.toFun) (fun j => (σ ^ (-n)) (v j)) i) =
      (algebraMap k F c) * (σ ^ n) (f.toFun (fun j => (σ ^ (-n)) (v j)) i)
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, σ_zpow_algebraMap]

lemma shiftFunctor_obj (d : ℤ) (X : Obj) : X⟦d⟧ = X := rfl

lemma shiftFunctor_map (d : ℤ) {X Y : Obj} (f : X ⟶ Y) : f⟦d⟧' = twistFun d f := rfl

def twistVec (d : ℤ) {n : ℕ} (v : Fin n → F) : Fin n → F :=
  fun i => (σ ^ d) (v i)

@[simp]
lemma twistVec_add (d : ℤ) {n : ℕ} (u v : Fin n → F) :
    twistVec d (u + v) = twistVec d u + twistVec d v := by
  ext i; simp [twistVec, map_add]

@[simp]
lemma twistVec_neg (d : ℤ) {n : ℕ} (v : Fin n → F) :
    twistVec d (-v) = -twistVec d v := by
  ext i; simp [twistVec, map_neg]

@[simp]
lemma twistVec_zero (d : ℤ) {n : ℕ} :
    twistVec d (0 : Fin n → F) = 0 := by
  ext i; simp [twistVec, map_zero]

@[simp]
lemma twistVec_twistVec (d₁ d₂ : ℤ) {n : ℕ} (v : Fin n → F) :
    twistVec d₁ (twistVec d₂ v) = twistVec (d₁ + d₂) v := by
  ext i; simp [twistVec, zpow_add]

@[simp]
lemma twistVec_zero_shift {n : ℕ} (v : Fin n → F) :
    twistVec 0 v = v := by
  ext i; simp [twistVec]

@[simp]
lemma twistVec_cancel_left (d : ℤ) {n : ℕ} (v : Fin n → F) :
    twistVec d (twistVec (-d) v) = v := by
  simp

@[simp]
lemma twistVec_cancel_right (d : ℤ) {n : ℕ} (v : Fin n → F) :
    twistVec (-d) (twistVec d v) = v := by
  simp

lemma twistFun_toFun (d : ℤ) {X Y : Obj} (f : X ⟶ Y) (v : Fin X.n → F) :
    (twistFun d f).toFun v = twistVec d (f.toFun (twistVec (-d) v)) := rfl

lemma mem_ker_twistFun (d : ℤ) {X Y : Obj} (f : X ⟶ Y) (v : Fin X.n → F) :
    v ∈ LinearMap.ker (twistFun d f).toFun ↔ twistVec (-d) v ∈ LinearMap.ker f.toFun := by
  simp only [LinearMap.mem_ker, twistFun_toFun]
  constructor
  · intro h
    have h' := congr_arg (twistVec (-d)) h
    simpa using h'
  · intro h
    rw [h, twistVec_zero]

lemma mem_range_twistFun (d : ℤ) {X Y : Obj} (f : X ⟶ Y) (w : Fin Y.n → F) :
    w ∈ LinearMap.range (twistFun d f).toFun ↔ twistVec (-d) w ∈ LinearMap.range f.toFun := by
  simp only [LinearMap.mem_range, twistFun_toFun]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨twistVec (-d) v, ?_⟩
    have h' := congr_arg (twistVec (-d)) hv
    simpa using h'
  · rintro ⟨u, hu⟩
    refine ⟨twistVec d u, ?_⟩
    rw [twistVec_cancel_right, hu, twistVec_cancel_left]

lemma range_eq_ker_twistFun (d : ℤ) {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    LinearMap.range (twistFun d f).toFun = LinearMap.ker (twistFun d g).toFun ↔
      LinearMap.range f.toFun = LinearMap.ker g.toFun := by
  simp only [SetLike.ext_iff, mem_range_twistFun, mem_ker_twistFun]
  constructor
  · intro h v
    simpa using h (twistVec d v)
  · intro h v
    exact h (twistVec (-d) v)

def IsDistinguished (T : Triangle Obj) : Prop :=
  LinearMap.range T.mor₁.toFun = LinearMap.ker T.mor₂.toFun ∧
  LinearMap.range T.mor₂.toFun = LinearMap.ker T.mor₃.toFun ∧
  LinearMap.range T.mor₃.toFun = LinearMap.ker (T.mor₁⟦(1 : ℤ)⟧').toFun

lemma exact_of_iso {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Obj}
    (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (e₃ : X₃ ≅ Y₃)
    (f₁ : X₁ ⟶ X₂) (g₁ : X₂ ⟶ X₃) (f₂ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃)
    (h₁ : f₁ ≫ e₂.hom = e₁.hom ≫ f₂) (h₂ : g₁ ≫ e₃.hom = e₂.hom ≫ g₂)
    (hex : LinearMap.range f₂.toFun = LinearMap.ker g₂.toFun) :
    LinearMap.range f₁.toFun = LinearMap.ker g₁.toFun := by
  ext w
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  have he₁ : Function.Bijective e₁.hom.toFun := by
    refine ⟨fun a b hab => ?_, fun b => ⟨e₁.inv.toFun b, ?_⟩⟩
    · have := congr_arg e₁.inv.toFun hab
      have hcomp := e₁.hom_inv_id
      have h1 := congr_arg (fun m => m.toFun a) hcomp
      have h2 := congr_arg (fun m => m.toFun b) hcomp
      exact h1.symm.trans (this.trans h2)
    · exact congr_arg (fun m => m.toFun b) e₁.inv_hom_id
  have he₂_inj : Function.Injective e₂.hom.toFun := fun a b hab => by
    have := congr_arg e₂.inv.toFun hab
    have h1 := congr_arg (fun m => m.toFun a) e₂.hom_inv_id
    have h2 := congr_arg (fun m => m.toFun b) e₂.hom_inv_id
    exact h1.symm.trans (this.trans h2)
  have he₃_inj : Function.Injective e₃.hom.toFun := fun a b hab => by
    have := congr_arg e₃.inv.toFun hab
    have h1 := congr_arg (fun m => m.toFun a) e₃.hom_inv_id
    have h2 := congr_arg (fun m => m.toFun b) e₃.hom_inv_id
    exact h1.symm.trans (this.trans h2)
  have hmem : e₂.hom.toFun w ∈ LinearMap.range f₂.toFun ↔ e₂.hom.toFun w ∈ LinearMap.ker g₂.toFun := by
    rw [hex]
  simp only [LinearMap.mem_range, LinearMap.mem_ker] at hmem
  constructor
  · rintro ⟨x, hx⟩
    have hx' : f₂.toFun (e₁.hom.toFun x) = e₂.hom.toFun w := by
      have := congr_arg (fun m => m.toFun x) h₁
      exact this.symm.trans (congr_arg e₂.hom.toFun hx)
    have hg : g₂.toFun (e₂.hom.toFun w) = 0 := hmem.mp ⟨e₁.hom.toFun x, hx'⟩
    have hg' : e₃.hom.toFun (g₁.toFun w) = e₃.hom.toFun 0 := by
      have := congr_arg (fun m => m.toFun w) h₂
      exact this.trans (hg.trans (map_zero e₃.hom.toFun).symm)
    exact he₃_inj hg'
  · intro hw
    have hg : g₂.toFun (e₂.hom.toFun w) = 0 := by
      have h2' : e₃.hom.toFun (g₁.toFun w) = g₂.toFun (e₂.hom.toFun w) :=
        congr_arg (fun m => m.toFun w) h₂
      rw [← h2', hw, map_zero]
    obtain ⟨y, hy⟩ := hmem.mpr hg
    obtain ⟨x, hx⟩ := he₁.surjective y
    refine ⟨x, he₂_inj ?_⟩
    have h1' : e₂.hom.toFun (f₁.toFun x) = f₂.toFun (e₁.hom.toFun x) :=
      congr_arg (fun m => m.toFun x) h₁
    exact h1'.trans (by rw [hx, hy])

noncomputable def rightInverseOnRange {X Y : Obj} (f : X ⟶ Y) :
    LinearMap.range f.toFun →ₗ[F] (Fin X.n → F) :=
  let K := LinearMap.ker f.toFun
  let V := (Submodule.exists_isCompl K).choose
  have hKV : IsCompl K V := (Submodule.exists_isCompl K).choose_spec
  let φ : V →ₗ[F] LinearMap.range f.toFun := f.toFun.rangeRestrict.comp V.subtype
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hv0
    simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero] at hv0
    have hvK : v ∈ K := hv0
    have hbot : v ∈ K ⊓ V := ⟨hvK, hv⟩
    rw [hKV.inf_eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rw [LinearMap.mem_range] at hy
    obtain ⟨x, rfl⟩ := hy
    have hsup : K ⊔ V = ⊤ := hKV.sup_eq_top
    have hx : x ∈ K ⊔ V := hsup.symm ▸ Submodule.mem_top
    obtain ⟨k, hk, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
    change f.toFun v = f.toFun (k + v)
    rw [map_add, (LinearMap.mem_ker.mp hk), zero_add]
  let e : V ≃ₗ[F] LinearMap.range f.toFun := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  V.subtype.comp e.symm.toLinearMap

lemma apply_rightInverseOnRange {X Y : Obj} (f : X ⟶ Y) (w : LinearMap.range f.toFun) :
    f.toFun (rightInverseOnRange f w) = w.1 := by
  let K := LinearMap.ker f.toFun
  let V := (Submodule.exists_isCompl K).choose
  have hKV : IsCompl K V := (Submodule.exists_isCompl K).choose_spec
  let φ : V →ₗ[F] LinearMap.range f.toFun := f.toFun.rangeRestrict.comp V.subtype
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hv0
    simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero] at hv0
    have hbot : v ∈ K ⊓ V := ⟨hv0, hv⟩
    rw [hKV.inf_eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rw [LinearMap.mem_range] at hy
    obtain ⟨x, rfl⟩ := hy
    have hsup : K ⊔ V = ⊤ := hKV.sup_eq_top
    have hx : x ∈ K ⊔ V := hsup.symm ▸ Submodule.mem_top
    obtain ⟨k, hk, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
    change f.toFun v = f.toFun (k + v)
    rw [map_add, (LinearMap.mem_ker.mp hk), zero_add]
  let e : V ≃ₗ[F] LinearMap.range f.toFun := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have h := congr_arg Subtype.val (e.apply_symm_apply w)
  exact h

instance : Pretriangulated Obj where
  distinguishedTriangles := { T | IsDistinguished T }
  isomorphic_distinguished T₁ hT₁ T₂ e := by
    let e₁ : T₂.obj₁ ≅ T₁.obj₁ :=
      ⟨e.hom.hom₁, e.inv.hom₁, congr_arg TriangleMorphism.hom₁ e.hom_inv_id,
        congr_arg TriangleMorphism.hom₁ e.inv_hom_id⟩
    let e₂ : T₂.obj₂ ≅ T₁.obj₂ :=
      ⟨e.hom.hom₂, e.inv.hom₂, congr_arg TriangleMorphism.hom₂ e.hom_inv_id,
        congr_arg TriangleMorphism.hom₂ e.inv_hom_id⟩
    let e₃ : T₂.obj₃ ≅ T₁.obj₃ :=
      ⟨e.hom.hom₃, e.inv.hom₃, congr_arg TriangleMorphism.hom₃ e.hom_inv_id,
        congr_arg TriangleMorphism.hom₃ e.inv_hom_id⟩
    rcases hT₁ with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · exact exact_of_iso e₁ e₂ e₃
        T₂.mor₁ T₂.mor₂ T₁.mor₁ T₁.mor₂ e.hom.comm₁ e.hom.comm₂ h1
    · exact exact_of_iso e₂ e₃ ((shiftFunctor Obj (1 : ℤ)).mapIso e₁)
        T₂.mor₂ T₂.mor₃ T₁.mor₂ T₁.mor₃ e.hom.comm₂ e.hom.comm₃ h2
    · exact exact_of_iso e₃ ((shiftFunctor Obj (1 : ℤ)).mapIso e₁)
        ((shiftFunctor Obj (1 : ℤ)).mapIso e₂)
        T₂.mor₃ (T₂.mor₁⟦(1 : ℤ)⟧') T₁.mor₃ (T₁.mor₁⟦(1 : ℤ)⟧')
        e.hom.comm₃ (by
          change T₂.mor₁⟦(1 : ℤ)⟧' ≫ e.hom.hom₂⟦(1 : ℤ)⟧' = e.hom.hom₁⟦(1 : ℤ)⟧' ≫ T₁.mor₁⟦(1 : ℤ)⟧'
          rw [← Functor.map_comp, ← Functor.map_comp, e.hom.comm₁]) h3
  contractible_distinguished X := by
    have hzero_vec : ∀ (Z : Obj), IsZero Z → ∀ v : Fin Z.n → F, v = 0 := by
      intro Z hZ v
      have h0 : (𝟙 Z : Z ⟶ Z) = 0 := hZ.eq_of_src (𝟙 Z) 0
      have hv := congr_arg (fun m => m.toFun v) h0
      exact hv
    refine ⟨?_, ?_, ?_⟩
    · ext v
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨_, rfl⟩
        have hmor : (contractibleTriangle X).mor₂ = 0 := rfl
        rw [hmor]; rfl
      · intro _
        exact ⟨v, rfl⟩
    · ext v
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨_, rfl⟩
        have hmor : (contractibleTriangle X).mor₃ = 0 := rfl
        rw [hmor]; rfl
      · intro _
        refine ⟨0, ?_⟩
        symm
        exact hzero_vec (contractibleTriangle X).obj₃ (Limits.isZero_zero Obj) v
    · ext v
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨_, rfl⟩
        have hmor : (contractibleTriangle X).mor₃ = 0 := rfl
        rw [hmor]
        change ((contractibleTriangle X).mor₁⟦(1 : ℤ)⟧').toFun 0 = 0
        rw [map_zero]
      · intro hv
        refine ⟨0, ?_⟩
        have hmor1 : (contractibleTriangle X).mor₁⟦(1 : ℤ)⟧' = 𝟙 (X⟦(1 : ℤ)⟧) := by
          have h1 : (contractibleTriangle X).mor₁ = 𝟙 X := rfl
          rw [h1]
          exact (shiftFunctor Obj (1 : ℤ)).map_id X
        rw [hmor1] at hv
        change v = 0 at hv
        rw [hv]
        rfl
  distinguished_cocone_triangle {X Y} f := by
    let R := LinearMap.range f.toFun
    let C_Y := (Submodule.exists_isCompl R).choose
    have hRC : IsCompl R C_Y := (Submodule.exists_isCompl R).choose_spec
    let K' := LinearMap.ker (f⟦(1 : ℤ)⟧').toFun
    let d₁ := Module.finrank F C_Y
    let d₂ := Module.finrank F K'
    let e₁ : C_Y ≃ₗ[F] (Fin d₁ → F) := (Module.finBasis F C_Y).equivFun
    let e₂ : K' ≃ₗ[F] (Fin d₂ → F) := (Module.finBasis F K').equivFun
    let ePair : ((Fin d₁ → F) × (Fin d₂ → F)) ≃ₗ[F] (Fin (d₁ + d₂) → F) :=
      { toFun := fun p => Fin.addCases p.1 p.2
        invFun := fun v => (fun i => v (Fin.castAdd d₂ i), fun j => v (Fin.natAdd d₁ j))
        left_inv := fun ⟨u, v⟩ => by
          ext i
          · simp [Fin.addCases]
          · simp [Fin.addCases]
        right_inv := fun v => by
          ext i
          refine Fin.addCases (fun j => ?_) (fun k => ?_) i
          · simp [Fin.addCases]
          · simp [Fin.addCases]
        map_add' := fun p q => by
          ext i
          refine Fin.addCases (fun j => ?_) (fun k => ?_) i
          · simp [Fin.addCases]
          · simp [Fin.addCases]
        map_smul' := fun c p => by
          ext i
          refine Fin.addCases (fun j => ?_) (fun k => ?_) i
          · simp [Fin.addCases]
          · simp [Fin.addCases] }
    let eProd : (C_Y × K') ≃ₗ[F] ((Fin d₁ → F) × (Fin d₂ → F)) :=
      { toFun := fun p => (e₁ p.1, e₂ p.2)
        invFun := fun p => (e₁.symm p.1, e₂.symm p.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp
        map_add' := fun p q => by ext <;> simp
        map_smul' := fun c p => by ext <;> simp }
    let eSum : (C_Y × K') ≃ₗ[F] (Fin (d₁ + d₂) → F) := eProd.trans ePair
    let projC : (Fin Y.n → F) →ₗ[F] C_Y :=
      (LinearMap.snd F R C_Y).comp (Submodule.prodEquivOfIsCompl R C_Y hRC).symm.toLinearMap
    let Z : Obj := ⟨d₁ + d₂⟩
    let g : Y ⟶ Z :=
      ⟨eSum.toLinearMap.comp ((LinearMap.inl F C_Y K').comp projC)⟩
    let h : Z ⟶ X⟦(1 : ℤ)⟧ :=
      ⟨K'.subtype.comp ((LinearMap.snd F C_Y K').comp eSum.symm.toLinearMap)⟩
    refine ⟨Z, g, h, ?_⟩
    change LinearMap.range f.toFun = LinearMap.ker g.toFun ∧
      LinearMap.range g.toFun = LinearMap.ker h.toFun ∧
      LinearMap.range h.toFun = LinearMap.ker (f⟦(1 : ℤ)⟧').toFun
    refine ⟨?_, ?_, ?_⟩
    · ext y
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      change (∃ x, f.toFun x = y) ↔ eSum (projC y, 0) = 0
      simp only [eSum.map_eq_zero_iff, Prod.mk_eq_zero, and_true]
      have hy : y = ((Submodule.prodEquivOfIsCompl R C_Y hRC).symm y).1.1 +
          ((Submodule.prodEquivOfIsCompl R C_Y hRC).symm y).2.1 :=
        ((Submodule.prodEquivOfIsCompl R C_Y hRC).apply_symm_apply y).symm
      constructor
      · rintro ⟨x, rfl⟩
        have hfxR : f.toFun x ∈ R := ⟨x, rfl⟩
        have hsymm : (Submodule.prodEquivOfIsCompl R C_Y hRC).symm (f.toFun x) = (⟨f.toFun x, hfxR⟩, 0) := by
          apply (Submodule.prodEquivOfIsCompl R C_Y hRC).injective
          rw [LinearEquiv.apply_symm_apply]
          change f.toFun x = f.toFun x + 0
          rw [add_zero]
        change ((Submodule.prodEquivOfIsCompl R C_Y hRC).symm (f.toFun x)).2 = 0
        rw [hsymm]
      · intro hproj
        have h1 : ((Submodule.prodEquivOfIsCompl R C_Y hRC).symm y).2 = 0 := hproj
        rw [h1, ZeroMemClass.coe_zero, add_zero] at hy
        have hmem : y ∈ R := hy ▸ ((Submodule.prodEquivOfIsCompl R C_Y hRC).symm y).1.2
        exact hmem
    · ext z
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      change (∃ y, eSum (projC y, 0) = z) ↔ (eSum.symm z).2.1 = 0
      constructor
      · rintro ⟨y, rfl⟩
        rw [eSum.symm_apply_apply]; rfl
      · intro hz
        refine ⟨(eSum.symm z).1.1, ?_⟩
        have hproj : projC (eSum.symm z).1.1 = (eSum.symm z).1 := by
          have hsymm : (Submodule.prodEquivOfIsCompl R C_Y hRC).symm (eSum.symm z).1.1 = (0, (eSum.symm z).1) := by
            apply (Submodule.prodEquivOfIsCompl R C_Y hRC).injective
            rw [LinearEquiv.apply_symm_apply]
            change (eSum.symm z).1.1 = 0 + (eSum.symm z).1.1
            rw [zero_add]
          change ((Submodule.prodEquivOfIsCompl R C_Y hRC).symm (eSum.symm z).1.1).2 = (eSum.symm z).1
          rw [hsymm]
        rw [hproj]
        have hz' : (eSum.symm z).2 = 0 := Subtype.ext hz
        have hpair : ((eSum.symm z).1, (0 : K')) = eSum.symm z := by
          ext <;> simp [hz']
        rw [hpair]
        exact eSum.apply_symm_apply z
    · ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      change (∃ z, (eSum.symm z).2.1 = x) ↔ (f⟦(1 : ℤ)⟧').toFun x = 0
      constructor
      · rintro ⟨z, rfl⟩
        exact (eSum.symm z).2.2
      · intro hx
        refine ⟨eSum (0, ⟨x, hx⟩), ?_⟩
        rw [eSum.symm_apply_apply]
  rotate_distinguished_triangle T := by
    change IsDistinguished T ↔ IsDistinguished T.rotate
    unfold IsDistinguished
    change LinearMap.range T.mor₁.toFun = LinearMap.ker T.mor₂.toFun ∧
        LinearMap.range T.mor₂.toFun = LinearMap.ker T.mor₃.toFun ∧
        LinearMap.range T.mor₃.toFun = LinearMap.ker (T.mor₁⟦(1 : ℤ)⟧').toFun ↔
      LinearMap.range T.mor₂.toFun = LinearMap.ker T.mor₃.toFun ∧
        LinearMap.range T.mor₃.toFun = LinearMap.ker (-T.mor₁⟦(1 : ℤ)⟧').toFun ∧
        LinearMap.range (-T.mor₁⟦(1 : ℤ)⟧').toFun = LinearMap.ker (T.mor₂⟦(1 : ℤ)⟧').toFun
    have h4 : LinearMap.ker (-T.mor₁⟦(1 : ℤ)⟧').toFun = LinearMap.ker (T.mor₁⟦(1 : ℤ)⟧').toFun := by
      ext v
      simp only [LinearMap.mem_ker]
      change -((T.mor₁⟦(1 : ℤ)⟧').toFun v) = 0 ↔ (T.mor₁⟦(1 : ℤ)⟧').toFun v = 0
      exact neg_eq_zero
    have h5 : LinearMap.range (-T.mor₁⟦(1 : ℤ)⟧').toFun = LinearMap.range (T.mor₁⟦(1 : ℤ)⟧').toFun := by
      ext v
      simp only [LinearMap.mem_range]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨-x, ?_⟩
        change -((T.mor₁⟦(1 : ℤ)⟧').toFun x) = v at hx
        rw [map_neg, hx]
      · rintro ⟨x, hx⟩
        refine ⟨-x, ?_⟩
        change -((T.mor₁⟦(1 : ℤ)⟧').toFun (-x)) = v
        rw [map_neg, neg_neg]
        exact hx
    have htwist : LinearMap.range (T.mor₁⟦(1 : ℤ)⟧').toFun = LinearMap.ker (T.mor₂⟦(1 : ℤ)⟧').toFun ↔
        LinearMap.range T.mor₁.toFun = LinearMap.ker T.mor₂.toFun :=
      range_eq_ker_twistFun 1 T.mor₁ T.mor₂
    rw [h4, h5, htwist]
    tauto
  complete_distinguished_triangle_morphism T₁ T₂ hT₁ hT₂ a b comm := by
    rcases hT₁ with ⟨h11, h12, h13⟩
    rcases hT₂ with ⟨h21, h22, h23⟩
    let U := LinearMap.range T₁.mor₂.toFun
    let W := (Submodule.exists_isCompl U).choose
    have hUW : IsCompl U W := (Submodule.exists_isCompl U).choose_spec
    let φ₁ : U →ₗ[F] (Fin T₂.obj₃.n → F) :=
      (T₂.mor₂.toFun.comp b.toFun).comp (rightInverseOnRange T₁.mor₂)
    have hφ₁ : ∀ x₂, φ₁ ⟨T₁.mor₂.toFun x₂, ⟨x₂, rfl⟩⟩ = T₂.mor₂.toFun (b.toFun x₂) := by
      intro x₂
      change T₂.mor₂.toFun (b.toFun (rightInverseOnRange T₁.mor₂ ⟨T₁.mor₂.toFun x₂, ⟨x₂, rfl⟩⟩)) = _
      have hdiff : rightInverseOnRange T₁.mor₂ ⟨T₁.mor₂.toFun x₂, ⟨x₂, rfl⟩⟩ - x₂ ∈ LinearMap.ker T₁.mor₂.toFun := by
        rw [LinearMap.mem_ker, map_sub, apply_rightInverseOnRange, sub_self]
      rw [← h11, LinearMap.mem_range] at hdiff
      obtain ⟨x₁, hx₁⟩ := hdiff
      have hsub : rightInverseOnRange T₁.mor₂ ⟨T₁.mor₂.toFun x₂, ⟨x₂, rfl⟩⟩ = T₁.mor₁.toFun x₁ + x₂ :=
        eq_add_of_sub_eq hx₁.symm
      rw [hsub, map_add, map_add]
      have hzero : T₂.mor₂.toFun (b.toFun (T₁.mor₁.toFun x₁)) = 0 := by
        have hcomp : b.toFun (T₁.mor₁.toFun x₁) = T₂.mor₁.toFun (a.toFun x₁) :=
          congr_arg (fun m => m.toFun x₁) comm
        rw [hcomp, ← LinearMap.mem_ker, ← h21]
        exact ⟨a.toFun x₁, rfl⟩
      rw [hzero, zero_add]
    have ha_img : ∀ w : W, (a⟦(1 : ℤ)⟧').toFun (T₁.mor₃.toFun w.1) ∈ LinearMap.range T₂.mor₃.toFun := by
      intro w
      rw [h23, LinearMap.mem_ker]
      have hcomm1 : (T₁.mor₁⟦(1 : ℤ)⟧') ≫ (b⟦(1 : ℤ)⟧') = (a⟦(1 : ℤ)⟧') ≫ (T₂.mor₁⟦(1 : ℤ)⟧') := by
        rw [← Functor.map_comp, ← Functor.map_comp, comm]
      have h1' : (T₂.mor₁⟦(1 : ℤ)⟧').toFun ((a⟦(1 : ℤ)⟧').toFun (T₁.mor₃.toFun w.1)) =
          (b⟦(1 : ℤ)⟧').toFun ((T₁.mor₁⟦(1 : ℤ)⟧').toFun (T₁.mor₃.toFun w.1)) :=
        (congr_arg (fun m => m.toFun (T₁.mor₃.toFun w.1)) hcomm1).symm
      rw [h1']
      have hw13 : T₁.mor₃.toFun w.1 ∈ LinearMap.ker (T₁.mor₁⟦(1 : ℤ)⟧').toFun := by
        rw [← h13]; exact ⟨w.1, rfl⟩
      rw [LinearMap.mem_ker.mp hw13, map_zero]
    let φ₂ : W →ₗ[F] (Fin T₂.obj₃.n → F) :=
      (rightInverseOnRange T₂.mor₃).comp
        (LinearMap.codRestrict (LinearMap.range T₂.mor₃.toFun)
          ((a⟦(1 : ℤ)⟧').toFun.comp (T₁.mor₃.toFun.comp W.subtype)) ha_img)
    have hφ₂ : ∀ w : W, T₂.mor₃.toFun (φ₂ w) = (a⟦(1 : ℤ)⟧').toFun (T₁.mor₃.toFun w.1) := by
      intro w
      exact apply_rightInverseOnRange T₂.mor₃ _
    let c : T₁.obj₃ ⟶ T₂.obj₃ :=
      ⟨(φ₁.coprod φ₂).comp (Submodule.prodEquivOfIsCompl U W hUW).symm.toLinearMap⟩
    refine ⟨c, ?_, ?_⟩
    · apply hom_ext; intro x₂ i
      have hx₂U : T₁.mor₂.toFun x₂ ∈ U := ⟨x₂, rfl⟩
      have hsymm : (Submodule.prodEquivOfIsCompl U W hUW).symm (T₁.mor₂.toFun x₂) =
          (⟨T₁.mor₂.toFun x₂, hx₂U⟩, 0) := by
        apply (Submodule.prodEquivOfIsCompl U W hUW).injective
        rw [LinearEquiv.apply_symm_apply]
        change T₁.mor₂.toFun x₂ = T₁.mor₂.toFun x₂ + 0
        rw [add_zero]
      change c.toFun (T₁.mor₂.toFun x₂) i = T₂.mor₂.toFun (b.toFun x₂) i
      have hc : c.toFun (T₁.mor₂.toFun x₂) = φ₁ ⟨T₁.mor₂.toFun x₂, hx₂U⟩ := by
        change (φ₁.coprod φ₂) ((Submodule.prodEquivOfIsCompl U W hUW).symm (T₁.mor₂.toFun x₂)) = _
        rw [hsymm, LinearMap.coprod_apply, map_zero, add_zero]
      rw [hc, hφ₁]
    · apply hom_ext; intro z i
      have hz : z = ((Submodule.prodEquivOfIsCompl U W hUW).symm z).1.1 +
          ((Submodule.prodEquivOfIsCompl U W hUW).symm z).2.1 :=
        ((Submodule.prodEquivOfIsCompl U W hUW).apply_symm_apply z).symm
      let u := ((Submodule.prodEquivOfIsCompl U W hUW).symm z).1
      let w := ((Submodule.prodEquivOfIsCompl U W hUW).symm z).2
      change (a⟦(1 : ℤ)⟧').toFun (T₁.mor₃.toFun z) i = T₂.mor₃.toFun (c.toFun z) i
      have hc : c.toFun z = φ₁ u + φ₂ w := rfl
      rw [hc, map_add]
      have hu0 : T₂.mor₃.toFun (φ₁ u) = 0 := by
        obtain ⟨x₂, hx₂⟩ := u.2
        have hu_eq : u = ⟨T₁.mor₂.toFun x₂, ⟨x₂, rfl⟩⟩ := Subtype.ext hx₂.symm
        rw [hu_eq, hφ₁, ← LinearMap.mem_ker, ← h22]
        exact ⟨b.toFun x₂, rfl⟩
      rw [hu0, zero_add, hφ₂]
      conv_lhs => rw [hz]
      rw [map_add, map_add]
      have hw_u0 : T₁.mor₃.toFun u.1 = 0 := by
        rw [← LinearMap.mem_ker, ← h12]
        exact u.2
      rw [hw_u0, map_zero, zero_add]

instance : IsTriangulated Obj where
  octahedron_axiom {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃} {u₁₂ u₂₃ u₁₃} comm {v₁₂ w₁₂} h₁₂ {v₂₃ w₂₃} h₂₃ {v₁₃ w₁₃} h₁₃ := by
    have h12' : IsDistinguished (Triangle.mk u₁₂ v₁₂ w₁₂) := h₁₂
    have h23' : IsDistinguished (Triangle.mk u₂₃ v₂₃ w₂₃) := h₂₃
    have h13' : IsDistinguished (Triangle.mk u₁₃ v₁₃ w₁₃) := h₁₃
    rcases h12' with ⟨h12_1, h12_2, h12_3⟩
    rcases h23' with ⟨h23_1, h23_2, h23_3⟩
    rcases h13' with ⟨h13_1, h13_2, h13_3⟩
    change LinearMap.range u₁₂.toFun = LinearMap.ker v₁₂.toFun at h12_1
    change LinearMap.range v₁₂.toFun = LinearMap.ker w₁₂.toFun at h12_2
    change LinearMap.range w₁₂.toFun = LinearMap.ker (u₁₂⟦(1 : ℤ)⟧').toFun at h12_3
    change LinearMap.range u₂₃.toFun = LinearMap.ker v₂₃.toFun at h23_1
    change LinearMap.range v₂₃.toFun = LinearMap.ker w₂₃.toFun at h23_2
    change LinearMap.range w₂₃.toFun = LinearMap.ker (u₂₃⟦(1 : ℤ)⟧').toFun at h23_3
    change LinearMap.range u₁₃.toFun = LinearMap.ker v₁₃.toFun at h13_1
    change LinearMap.range v₁₃.toFun = LinearMap.ker w₁₃.toFun at h13_2
    change LinearMap.range w₁₃.toFun = LinearMap.ker (u₁₃⟦(1 : ℤ)⟧').toFun at h13_3
    obtain ⟨m₁_raw, hm₁_1, hm₁_2⟩ := complete_distinguished_triangle_morphism
      (Triangle.mk u₁₂ v₁₂ w₁₂) (Triangle.mk u₁₃ v₁₃ w₁₃) h₁₂ h₁₃ (𝟙 X₁) u₂₃
      (by change u₁₂ ≫ u₂₃ = 𝟙 X₁ ≫ u₁₃; rw [comm, Category.id_comp])
    let m₁ : Z₁₂ ⟶ Z₁₃ := m₁_raw
    change v₁₂ ≫ m₁ = u₂₃ ≫ v₁₃ at hm₁_1
    have hm₁_2' : m₁ ≫ w₁₃ = w₁₂ := by
      have h := hm₁_2.symm
      change m₁ ≫ w₁₃ = w₁₂ ≫ (𝟙 X₁)⟦(1 : ℤ)⟧' at h
      rw [(shiftFunctor Obj (1 : ℤ)).map_id X₁, Category.comp_id] at h
      exact h
    -- Well-definedness helper: v₁₃(x₃) = m₁(z₁₂) → v₂₃(x₃) = 0
    have hwell : ∀ x₃ z₁₂, v₁₃.toFun x₃ = m₁.toFun z₁₂ → v₂₃.toFun x₃ = 0 := by
      intro x₃ z₁₂ heq
      have hw12 : w₁₂.toFun z₁₂ = 0 := by
        have : w₁₂.toFun z₁₂ = w₁₃.toFun (m₁.toFun z₁₂) :=
          (congr_arg (fun m => m.toFun z₁₂) hm₁_2').symm
        rw [this, ← heq, ← LinearMap.mem_ker, ← h13_2]
        exact ⟨x₃, rfl⟩
      have hz12 : z₁₂ ∈ LinearMap.range v₁₂.toFun := h12_2.symm ▸ hw12
      obtain ⟨x₂, hx₂⟩ := hz12
      have hv13_eq : v₁₃.toFun x₃ = v₁₃.toFun (u₂₃.toFun x₂) := by
        rw [heq, ← hx₂]
        exact congr_arg (fun m => m.toFun x₂) hm₁_1
      have hdiff : x₃ - u₂₃.toFun x₂ ∈ LinearMap.ker v₁₃.toFun := by
        rw [LinearMap.mem_ker, map_sub, hv13_eq, sub_self]
      rw [← h13_1, LinearMap.mem_range] at hdiff
      obtain ⟨x₁, hx₁⟩ := hdiff
      have hx₃ : x₃ = u₂₃.toFun (u₁₂.toFun x₁ + x₂) := by
        rw [map_add]
        have hcomp : u₂₃.toFun (u₁₂.toFun x₁) = u₁₃.toFun x₁ :=
          congr_arg (fun m => m.toFun x₁) comm
        rw [hcomp, hx₁, sub_add_cancel]
      rw [hx₃, ← LinearMap.mem_ker, ← h23_1]
      exact ⟨u₁₂.toFun x₁ + x₂, rfl⟩
    let S₁ := LinearMap.range v₁₃.toFun
    let S₂ := LinearMap.range m₁.toFun
    let S := S₁ ⊔ S₂
    let H : Submodule F S₂ := (S₁ ⊓ S₂).comap S₂.subtype
    let T₂ := (Submodule.exists_isCompl H).choose
    have hHT₂ : IsCompl H T₂ := (Submodule.exists_isCompl H).choose_spec
    let T₂' : Submodule F (Fin Z₁₃.n → F) := T₂.map S₂.subtype
    have hS_eq : S₁ ⊔ T₂' = S := by
      apply le_antisymm
      · refine sup_le le_sup_left ?_
        rintro x ⟨⟨y, hy⟩, _, rfl⟩
        exact Submodule.mem_sup_right hy
      · refine sup_le le_sup_left ?_
        intro x hx
        have hx' : (⟨x, hx⟩ : S₂) ∈ H ⊔ T₂ := hHT₂.sup_eq_top.symm ▸ Submodule.mem_top
        obtain ⟨⟨h, hh⟩, hhH, ⟨t, ht⟩, htT, heq⟩ := Submodule.mem_sup.mp hx'
        have hval : x = h + t := congr_arg Subtype.val heq.symm
        rw [hval]
        refine Submodule.add_mem _ (Submodule.mem_sup_left hhH.1) (Submodule.mem_sup_right ?_)
        exact ⟨⟨t, ht⟩, htT, rfl⟩
    have hS_disj : Disjoint S₁ T₂' := by
      rw [Submodule.disjoint_def]
      rintro x hx1 ⟨⟨y, hy⟩, hyT, rfl⟩
      have hyH : (⟨y, hy⟩ : S₂) ∈ H := ⟨hx1, hy⟩
      have hbot : (⟨y, hy⟩ : S₂) ∈ H ⊓ T₂ := ⟨hyH, hyT⟩
      rw [hHT₂.inf_eq_bot, Submodule.mem_bot] at hbot
      exact congr_arg Subtype.val hbot
    let S₁_in_S : Submodule F S := S₁.comap S.subtype
    let T₂_in_S : Submodule F S := T₂'.comap S.subtype
    have hST_compl : IsCompl S₁_in_S T₂_in_S := by
      rw [isCompl_iff]
      constructor
      · rw [Submodule.disjoint_def]
        rintro ⟨x, hx⟩ hx1 hx2
        exact Subtype.ext (Submodule.disjoint_def.mp hS_disj x hx1 hx2)
      · rw [codisjoint_iff, eq_top_iff]
        rintro ⟨x, hx⟩ _
        rw [← hS_eq] at hx
        obtain ⟨s₁, hs₁, t₂, ht₂, rfl⟩ := Submodule.mem_sup.mp hx
        have hs₁S : s₁ ∈ S := Submodule.mem_sup_left hs₁
        have ht₂S : t₂ ∈ S := Submodule.mem_sup_right (by
          rcases ht₂ with ⟨⟨y, hy⟩, _, rfl⟩; exact hy)
        exact Submodule.mem_sup.mpr ⟨⟨s₁, hs₁S⟩, hs₁, ⟨t₂, ht₂S⟩, ht₂, rfl⟩
    let ψ₁ : S₁_in_S →ₗ[F] (Fin Z₂₃.n → F) :=
      (v₂₃.toFun.comp (rightInverseOnRange v₁₃)).comp
        (LinearMap.codRestrict S₁ (S.subtype.comp S₁_in_S.subtype) fun s => s.2)
    have hψ₁ : ∀ x₃ (hx₃ : v₁₃.toFun x₃ ∈ S),
        ψ₁ ⟨⟨v₁₃.toFun x₃, hx₃⟩, ⟨x₃, rfl⟩⟩ = v₂₃.toFun x₃ := by
      intro x₃ hx₃
      change v₂₃.toFun (rightInverseOnRange v₁₃ ⟨v₁₃.toFun x₃, ⟨x₃, rfl⟩⟩) = v₂₃.toFun x₃
      have hdiff : rightInverseOnRange v₁₃ ⟨v₁₃.toFun x₃, ⟨x₃, rfl⟩⟩ - x₃ ∈ LinearMap.ker v₁₃.toFun := by
        rw [LinearMap.mem_ker, map_sub, apply_rightInverseOnRange, sub_self]
      rw [← h13_1, LinearMap.mem_range] at hdiff
      obtain ⟨x₁, hx₁⟩ := hdiff
      have hsub : rightInverseOnRange v₁₃ ⟨v₁₃.toFun x₃, ⟨x₃, rfl⟩⟩ = u₁₃.toFun x₁ + x₃ :=
        eq_add_of_sub_eq hx₁.symm
      rw [hsub, map_add]
      have hzero : v₂₃.toFun (u₁₃.toFun x₁) = 0 := by
        have hcomp : u₁₃.toFun x₁ = u₂₃.toFun (u₁₂.toFun x₁) :=
          (congr_arg (fun m => m.toFun x₁) comm).symm
        rw [hcomp, ← LinearMap.mem_ker, ← h23_1]
        exact ⟨u₁₂.toFun x₁, rfl⟩
      rw [hzero, zero_add]
    let φ : S →ₗ[F] (Fin Z₂₃.n → F) :=
      (ψ₁.coprod (0 : T₂_in_S →ₗ[F] (Fin Z₂₃.n → F))).comp
        (Submodule.prodEquivOfIsCompl S₁_in_S T₂_in_S hST_compl).symm.toLinearMap
    have hφ_v13 : ∀ x₃, φ ⟨v₁₃.toFun x₃, Submodule.mem_sup_left ⟨x₃, rfl⟩⟩ = v₂₃.toFun x₃ := by
      intro x₃
      have hs₁ : (⟨v₁₃.toFun x₃, Submodule.mem_sup_left ⟨x₃, rfl⟩⟩ : S) ∈ S₁_in_S := ⟨x₃, rfl⟩
      have hsymm : (Submodule.prodEquivOfIsCompl S₁_in_S T₂_in_S hST_compl).symm
          ⟨v₁₃.toFun x₃, Submodule.mem_sup_left ⟨x₃, rfl⟩⟩ = (⟨_, hs₁⟩, 0) := by
        apply (Submodule.prodEquivOfIsCompl S₁_in_S T₂_in_S hST_compl).injective
        rw [LinearEquiv.apply_symm_apply]
        exact Subtype.ext (add_zero (v₁₃.toFun x₃)).symm
      change (ψ₁.coprod 0) ((Submodule.prodEquivOfIsCompl S₁_in_S T₂_in_S hST_compl).symm _) = _
      rw [hsymm, LinearMap.coprod_apply, map_zero, add_zero]
      exact hψ₁ x₃ _
    have hφ_m1 : ∀ z₁₂, φ ⟨m₁.toFun z₁₂, Submodule.mem_sup_right ⟨z₁₂, rfl⟩⟩ = 0 := by
      intro z₁₂
      let s : S := ⟨m₁.toFun z₁₂, Submodule.mem_sup_right ⟨z₁₂, rfl⟩⟩
      let p := (Submodule.prodEquivOfIsCompl S₁_in_S T₂_in_S hST_compl).symm s
      have hs : s = p.1.1 + p.2.1 :=
        (Submodule.prodEquivOfIsCompl S₁_in_S T₂_in_S hST_compl).apply_symm_apply s |>.symm
      have hp1_S1 : p.1.1.1 ∈ S₁ := p.1.2
      have hp2_T2 : p.2.1.1 ∈ T₂' := p.2.2
      have hp2_S2 : p.2.1.1 ∈ S₂ := by
        rcases hp2_T2 with ⟨⟨y, hy⟩, _, rfl⟩; exact hy
      have hp1_S2 : p.1.1.1 ∈ S₂ := by
        have heq : p.1.1.1 = m₁.toFun z₁₂ - p.2.1.1 := by
          have := congr_arg Subtype.val hs
          exact eq_sub_of_add_eq this.symm
        rw [heq]
        exact S₂.sub_mem ⟨z₁₂, rfl⟩ hp2_S2
      obtain ⟨x₃, hx₃⟩ := hp1_S1
      obtain ⟨z₁₂', hz₁₂'⟩ := hp1_S2
      have h0 : v₂₃.toFun x₃ = 0 := hwell x₃ z₁₂' (hx₃.trans hz₁₂'.symm)
      have hφ_p : φ s = ψ₁ p.1 := by
        change (ψ₁.coprod 0) p = ψ₁ p.1
        rw [LinearMap.coprod_apply, LinearMap.zero_apply, add_zero]
      rw [hφ_p]
      have hp1_eq : p.1 = ⟨⟨v₁₃.toFun x₃, Submodule.mem_sup_left ⟨x₃, rfl⟩⟩, ⟨x₃, rfl⟩⟩ :=
        Subtype.ext (Subtype.ext hx₃.symm)
      rw [hp1_eq, hψ₁, h0]
    let K' := (Submodule.exists_isCompl S).choose
    have hSK : IsCompl S K' := (Submodule.exists_isCompl S).choose_spec
    have hK'_img : ∀ k : K', (u₁₂⟦(1 : ℤ)⟧').toFun (w₁₃.toFun k.1) ∈ LinearMap.range w₂₃.toFun := by
      intro k
      rw [h23_3, LinearMap.mem_ker]
      have hcomm1 : (u₁₂⟦(1 : ℤ)⟧') ≫ (u₂₃⟦(1 : ℤ)⟧') = u₁₃⟦(1 : ℤ)⟧' := by
        rw [← Functor.map_comp, comm]
      have h1' : (u₂₃⟦(1 : ℤ)⟧').toFun ((u₁₂⟦(1 : ℤ)⟧').toFun (w₁₃.toFun k.1)) =
          (u₁₃⟦(1 : ℤ)⟧').toFun (w₁₃.toFun k.1) :=
        congr_arg (fun m => m.toFun (w₁₃.toFun k.1)) hcomm1
      rw [h1', ← LinearMap.mem_ker, ← h13_3]
      exact ⟨k.1, rfl⟩
    let ψ_K : K' →ₗ[F] (Fin Z₂₃.n → F) :=
      (rightInverseOnRange w₂₃).comp
        (LinearMap.codRestrict (LinearMap.range w₂₃.toFun)
          ((u₁₂⟦(1 : ℤ)⟧').toFun.comp (w₁₃.toFun.comp K'.subtype)) hK'_img)
    have hψ_K : ∀ k : K', w₂₃.toFun (ψ_K k) = (u₁₂⟦(1 : ℤ)⟧').toFun (w₁₃.toFun k.1) :=
      fun k => apply_rightInverseOnRange w₂₃ _
    let m₃ : Z₁₃ ⟶ Z₂₃ :=
      ⟨(φ.coprod ψ_K).comp (Submodule.prodEquivOfIsCompl S K' hSK).symm.toLinearMap⟩
    have hm₃_S : ∀ s : S, m₃.toFun s.1 = φ s := by
      intro s
      have hsymm : (Submodule.prodEquivOfIsCompl S K' hSK).symm s.1 = (s, 0) := by
        apply (Submodule.prodEquivOfIsCompl S K' hSK).injective
        rw [LinearEquiv.apply_symm_apply]
        change s.1 = s.1 + 0; rw [add_zero]
      change (φ.coprod ψ_K) ((Submodule.prodEquivOfIsCompl S K' hSK).symm s.1) = φ s
      rw [hsymm, LinearMap.coprod_apply, map_zero, add_zero]
    have hm₃_K : ∀ k : K', m₃.toFun k.1 = ψ_K k := by
      intro k
      have hsymm : (Submodule.prodEquivOfIsCompl S K' hSK).symm k.1 = (0, k) := by
        apply (Submodule.prodEquivOfIsCompl S K' hSK).injective
        rw [LinearEquiv.apply_symm_apply]
        change k.1 = 0 + k.1; rw [zero_add]
      change (φ.coprod ψ_K) ((Submodule.prodEquivOfIsCompl S K' hSK).symm k.1) = ψ_K k
      rw [hsymm, LinearMap.coprod_apply, map_zero, zero_add]
    have hcomm₃ : v₁₃ ≫ m₃ = v₂₃ := by
      apply hom_ext; intro x₃ i
      change m₃.toFun (v₁₃.toFun x₃) i = v₂₃.toFun x₃ i
      rw [hm₃_S ⟨v₁₃.toFun x₃, Submodule.mem_sup_left ⟨x₃, rfl⟩⟩, hφ_v13]
    have hcomm₄ : w₁₃ ≫ u₁₂⟦(1 : ℤ)⟧' = m₃ ≫ w₂₃ := by
      apply hom_ext; intro z₁₃ i
      change (u₁₂⟦(1 : ℤ)⟧').toFun (w₁₃.toFun z₁₃) i = w₂₃.toFun (m₃.toFun z₁₃) i
      let p := (Submodule.prodEquivOfIsCompl S K' hSK).symm z₁₃
      have hz : z₁₃ = p.1.1 + p.2.1 :=
        (Submodule.prodEquivOfIsCompl S K' hSK).apply_symm_apply z₁₃ |>.symm
      rw [hz, map_add, map_add, map_add, map_add]
      have hs_zero_L : (u₁₂⟦(1 : ℤ)⟧').toFun (w₁₃.toFun p.1.1) = 0 := by
        have hp1S : p.1.1 ∈ S := p.1.2
        obtain ⟨s₁, ⟨x₃, hx₃⟩, s₂, ⟨z₁₂, hz₁₂⟩, hs_eq⟩ := Submodule.mem_sup.mp hp1S
        rw [← hs_eq, ← hx₃, ← hz₁₂, map_add, map_add]
        have hw_v13 : w₁₃.toFun (v₁₃.toFun x₃) = 0 := by
          rw [← LinearMap.mem_ker, ← h13_2]; exact ⟨x₃, rfl⟩
        have hw_m1 : w₁₃.toFun (m₁.toFun z₁₂) = w₁₂.toFun z₁₂ :=
          congr_arg (fun m => m.toFun z₁₂) hm₁_2'
        have hu_w12 : (u₁₂⟦(1 : ℤ)⟧').toFun (w₁₂.toFun z₁₂) = 0 := by
          rw [← LinearMap.mem_ker, ← h12_3]; exact ⟨z₁₂, rfl⟩
        rw [hw_v13, map_zero, zero_add, hw_m1, hu_w12]
      have hs_zero_R : w₂₃.toFun (m₃.toFun p.1.1) = 0 := by
        rw [hm₃_S p.1]
        have hp1S : p.1.1 ∈ S := p.1.2
        obtain ⟨s₁, ⟨x₃, hx₃⟩, s₂, ⟨z₁₂, hz₁₂⟩, hs_eq⟩ := Submodule.mem_sup.mp hp1S
        have hp1_eq : p.1 = ⟨v₁₃.toFun x₃, Submodule.mem_sup_left ⟨x₃, rfl⟩⟩ +
            ⟨m₁.toFun z₁₂, Submodule.mem_sup_right ⟨z₁₂, rfl⟩⟩ :=
          Subtype.ext (by rw [← hs_eq, ← hx₃, ← hz₁₂]; rfl)
        rw [hp1_eq, map_add, hφ_v13, hφ_m1, add_zero, ← LinearMap.mem_ker, ← h23_2]
        exact ⟨x₃, rfl⟩
      rw [hs_zero_L, hs_zero_R, zero_add, zero_add, hm₃_K p.2, hψ_K]
    refine ⟨⟨m₁, m₃, hm₁_1, hm₁_2', hcomm₃, hcomm₄, ?_⟩⟩
    change LinearMap.range m₁.toFun = LinearMap.ker m₃.toFun ∧
      LinearMap.range m₃.toFun = LinearMap.ker (w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧').toFun ∧
      LinearMap.range (w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧').toFun = LinearMap.ker (m₁⟦(1 : ℤ)⟧').toFun
    refine ⟨?_, ?_, ?_⟩
    · ext z₁₃
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨z₁₂, rfl⟩
        change m₃.toFun (m₁.toFun z₁₂) = 0
        rw [hm₃_S ⟨m₁.toFun z₁₂, Submodule.mem_sup_right ⟨z₁₂, rfl⟩⟩, hφ_m1]
      · intro hz
        change m₃.toFun z₁₃ = 0 at hz
        let p := (Submodule.prodEquivOfIsCompl S K' hSK).symm z₁₃
        have hz_eq : z₁₃ = p.1.1 + p.2.1 :=
          (Submodule.prodEquivOfIsCompl S K' hSK).apply_symm_apply z₁₃ |>.symm
        have hw23_k : w₂₃.toFun (m₃.toFun p.2.1) = 0 := by
          have hw23_z : w₂₃.toFun (m₃.toFun z₁₃) = 0 := by rw [hz, map_zero]
          have hw23_s : w₂₃.toFun (m₃.toFun p.1.1) = 0 := by
            rw [hm₃_S p.1]
            obtain ⟨s₁, ⟨x₃, hx₃⟩, s₂, ⟨z₁₂, hz₁₂⟩, hs_eq⟩ := Submodule.mem_sup.mp p.1.2
            have hp1_eq : p.1 = ⟨v₁₃.toFun x₃, Submodule.mem_sup_left ⟨x₃, rfl⟩⟩ +
                ⟨m₁.toFun z₁₂, Submodule.mem_sup_right ⟨z₁₂, rfl⟩⟩ :=
              Subtype.ext (by rw [← hs_eq, ← hx₃, ← hz₁₂]; rfl)
            rw [hp1_eq, map_add, hφ_v13, hφ_m1, add_zero, ← LinearMap.mem_ker, ← h23_2]
            exact ⟨x₃, rfl⟩
          have : w₂₃.toFun (m₃.toFun z₁₃) = w₂₃.toFun (m₃.toFun p.1.1) + w₂₃.toFun (m₃.toFun p.2.1) := by
            conv_lhs => rw [hz_eq, map_add, map_add]
          rw [hw23_z, hw23_s, zero_add] at this
          exact this.symm
        rw [hm₃_K p.2, hψ_K] at hw23_k
        have hk_w12 : w₁₃.toFun p.2.1 ∈ LinearMap.range w₁₂.toFun := h12_3.symm ▸ hw23_k
        obtain ⟨z₁₂_0, hz12_0⟩ := hk_w12
        have hw13_diff : p.2.1 - m₁.toFun z₁₂_0 ∈ LinearMap.ker w₁₃.toFun := by
          rw [LinearMap.mem_ker, map_sub]
          have : w₁₃.toFun (m₁.toFun z₁₂_0) = w₁₂.toFun z₁₂_0 :=
            congr_arg (fun m => m.toFun z₁₂_0) hm₁_2'
          rw [this, hz12_0, sub_self]
        rw [← h13_2] at hw13_diff
        have hp2_S : p.2.1 ∈ S := by
          have : p.2.1 = (p.2.1 - m₁.toFun z₁₂_0) + m₁.toFun z₁₂_0 := (sub_add_cancel _ _).symm
          rw [this]
          exact S.add_mem (Submodule.mem_sup_left hw13_diff) (Submodule.mem_sup_right ⟨z₁₂_0, rfl⟩)
        have hp2_0 : p.2.1 = 0 := by
          have hbot : p.2.1 ∈ S ⊓ K' := ⟨hp2_S, p.2.2⟩
          rw [hSK.inf_eq_bot, Submodule.mem_bot] at hbot
          exact hbot
        rw [hp2_0, add_zero] at hz_eq
        obtain ⟨s₁, ⟨x₃, hx₃⟩, s₂, ⟨z₁₂', hz₁₂'⟩, hs_eq⟩ := Submodule.mem_sup.mp p.1.2
        have hz_split : z₁₃ = v₁₃.toFun x₃ + m₁.toFun z₁₂' := by
          rw [hz_eq, ← hs_eq, ← hx₃, ← hz₁₂']
        have hv23_0 : v₂₃.toFun x₃ = 0 := by
          have : m₃.toFun z₁₃ = v₂₃.toFun x₃ + 0 := by
            rw [hz_split, map_add]
            congr 1
            · rw [hm₃_S ⟨v₁₃.toFun x₃, Submodule.mem_sup_left ⟨x₃, rfl⟩⟩, hφ_v13]
            · rw [hm₃_S ⟨m₁.toFun z₁₂', Submodule.mem_sup_right ⟨z₁₂', rfl⟩⟩, hφ_m1]
          rw [hz, add_zero] at this
          exact this.symm
        have hx₃_u23 : x₃ ∈ LinearMap.range u₂₃.toFun := h23_1.symm ▸ hv23_0
        obtain ⟨x₂, hx₂⟩ := hx₃_u23
        refine ⟨v₁₂.toFun x₂ + z₁₂', ?_⟩
        rw [map_add]
        have hm1_v12 : m₁.toFun (v₁₂.toFun x₂) = v₁₃.toFun (u₂₃.toFun x₂) :=
          congr_arg (fun m => m.toFun x₂) hm₁_1
        rw [hm1_v12, hx₂, ← hz_split]
    · ext z₂₃
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨z₁₃, rfl⟩
        change (v₁₂⟦(1 : ℤ)⟧').toFun (w₂₃.toFun (m₃.toFun z₁₃)) = 0
        have h1 : w₂₃.toFun (m₃.toFun z₁₃) = (u₁₂⟦(1 : ℤ)⟧').toFun (w₁₃.toFun z₁₃) :=
          (congr_arg (fun m => m.toFun z₁₃) hcomm₄).symm
        rw [h1]
        have hcomp : (u₁₂⟦(1 : ℤ)⟧') ≫ (v₁₂⟦(1 : ℤ)⟧') = 0 := by
          rw [← Functor.map_comp]
          have huv : u₁₂ ≫ v₁₂ = 0 := by
            apply hom_ext; intro x₁ i
            change v₁₂.toFun (u₁₂.toFun x₁) i = 0
            have h0 : v₁₂.toFun (u₁₂.toFun x₁) = 0 := by
              rw [← LinearMap.mem_ker, ← h12_1]; exact ⟨x₁, rfl⟩
            rw [h0]; rfl
          rw [huv, Functor.map_zero]
        exact congr_arg (fun m => m.toFun (w₁₃.toFun z₁₃)) hcomp
      · intro hz
        change (v₁₂⟦(1 : ℤ)⟧').toFun (w₂₃.toFun z₂₃) = 0 at hz
        have hker12 : LinearMap.range (u₁₂⟦(1 : ℤ)⟧').toFun = LinearMap.ker (v₁₂⟦(1 : ℤ)⟧').toFun := by
          change LinearMap.range (twistFun 1 u₁₂).toFun = LinearMap.ker (twistFun 1 v₁₂).toFun
          rw [range_eq_ker_twistFun 1 u₁₂ v₁₂]
          exact h12_1
        have hw23_u12 : w₂₃.toFun z₂₃ ∈ LinearMap.range (u₁₂⟦(1 : ℤ)⟧').toFun := hker12.symm ▸ hz
        obtain ⟨x₁, hx₁⟩ := hw23_u12
        have hx₁_u13 : x₁ ∈ LinearMap.ker (u₁₃⟦(1 : ℤ)⟧').toFun := by
          rw [LinearMap.mem_ker]
          have hcomp : (u₁₂⟦(1 : ℤ)⟧') ≫ (u₂₃⟦(1 : ℤ)⟧') = u₁₃⟦(1 : ℤ)⟧' := by
            rw [← Functor.map_comp, comm]
          have h1 : (u₁₃⟦(1 : ℤ)⟧').toFun x₁ = (u₂₃⟦(1 : ℤ)⟧').toFun ((u₁₂⟦(1 : ℤ)⟧').toFun x₁) :=
            (congr_arg (fun m => m.toFun x₁) hcomp).symm
          rw [h1, hx₁, ← LinearMap.mem_ker, ← h23_3]
          exact ⟨z₂₃, rfl⟩
        rw [← h13_3, LinearMap.mem_range] at hx₁_u13
        obtain ⟨z₁₃, hz₁₃⟩ := hx₁_u13
        have hw23_diff : z₂₃ - m₃.toFun z₁₃ ∈ LinearMap.ker w₂₃.toFun := by
          rw [LinearMap.mem_ker, map_sub]
          have h1 : w₂₃.toFun (m₃.toFun z₁₃) = (u₁₂⟦(1 : ℤ)⟧').toFun (w₁₃.toFun z₁₃) :=
            (congr_arg (fun m => m.toFun z₁₃) hcomm₄).symm
          rw [h1, hz₁₃, hx₁, sub_self]
        rw [← h23_2, LinearMap.mem_range] at hw23_diff
        obtain ⟨x₃, hx₃⟩ := hw23_diff
        refine ⟨z₁₃ + v₁₃.toFun x₃, ?_⟩
        rw [map_add]
        have hm3_v13 : m₃.toFun (v₁₃.toFun x₃) = v₂₃.toFun x₃ :=
          congr_arg (fun m => m.toFun x₃) hcomm₃
        rw [hm3_v13, hx₃, add_sub_cancel]
    · ext z₁₂
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨z₂₃, rfl⟩
        change (m₁⟦(1 : ℤ)⟧').toFun ((v₁₂⟦(1 : ℤ)⟧').toFun (w₂₃.toFun z₂₃)) = 0
        have hcomp : (v₁₂⟦(1 : ℤ)⟧') ≫ (m₁⟦(1 : ℤ)⟧') = (u₂₃⟦(1 : ℤ)⟧') ≫ (v₁₃⟦(1 : ℤ)⟧') := by
          rw [← Functor.map_comp, ← Functor.map_comp, hm₁_1]
        have h1 : (m₁⟦(1 : ℤ)⟧').toFun ((v₁₂⟦(1 : ℤ)⟧').toFun (w₂₃.toFun z₂₃)) =
            (v₁₃⟦(1 : ℤ)⟧').toFun ((u₂₃⟦(1 : ℤ)⟧').toFun (w₂₃.toFun z₂₃)) :=
          congr_arg (fun m => m.toFun (w₂₃.toFun z₂₃)) hcomp
        rw [h1]
        have hw : (u₂₃⟦(1 : ℤ)⟧').toFun (w₂₃.toFun z₂₃) = 0 := by
          rw [← LinearMap.mem_ker, ← h23_3]; exact ⟨z₂₃, rfl⟩
        rw [hw, map_zero]
      · intro hz
        change (m₁⟦(1 : ℤ)⟧').toFun z₁₂ = 0 at hz
        have hz' : m₁.toFun (twistVec (-1) z₁₂) = 0 := by
          rw [← LinearMap.mem_ker, ← mem_ker_twistFun 1 m₁ z₁₂]
          exact hz
        have hw12 : w₁₂.toFun (twistVec (-1) z₁₂) = 0 := by
          have : w₁₂.toFun (twistVec (-1) z₁₂) = w₁₃.toFun (m₁.toFun (twistVec (-1) z₁₂)) :=
            (congr_arg (fun m => m.toFun (twistVec (-1) z₁₂)) hm₁_2').symm
          rw [this, hz', map_zero]
        have hy12_v12 : twistVec (-1) z₁₂ ∈ LinearMap.range v₁₂.toFun := h12_2.symm ▸ hw12
        obtain ⟨x₂, hx₂⟩ := hy12_v12
        let y₂ : Fin (X₂⟦(1 : ℤ)⟧).n → F := twistVec 1 x₂
        have hy₂ : (v₁₂⟦(1 : ℤ)⟧').toFun y₂ = z₁₂ := by
          change twistVec 1 (v₁₂.toFun (twistVec (-1) (twistVec 1 x₂))) = z₁₂
          rw [twistVec_cancel_right, hx₂]
          exact twistVec_cancel_left 1 z₁₂
        have hu23_y2 : (u₂₃⟦(1 : ℤ)⟧').toFun y₂ ∈ LinearMap.ker (v₁₃⟦(1 : ℤ)⟧').toFun := by
          rw [LinearMap.mem_ker]
          have hcomp : (v₁₂⟦(1 : ℤ)⟧') ≫ (m₁⟦(1 : ℤ)⟧') = (u₂₃⟦(1 : ℤ)⟧') ≫ (v₁₃⟦(1 : ℤ)⟧') := by
            rw [← Functor.map_comp, ← Functor.map_comp, hm₁_1]
          have h1 : (v₁₃⟦(1 : ℤ)⟧').toFun ((u₂₃⟦(1 : ℤ)⟧').toFun y₂) =
              (m₁⟦(1 : ℤ)⟧').toFun ((v₁₂⟦(1 : ℤ)⟧').toFun y₂) :=
            (congr_arg (fun m => m.toFun y₂) hcomp).symm
          rw [h1, hy₂, hz]
        have hker13 : LinearMap.range (u₁₃⟦(1 : ℤ)⟧').toFun = LinearMap.ker (v₁₃⟦(1 : ℤ)⟧').toFun := by
          change LinearMap.range (twistFun 1 u₁₃).toFun = LinearMap.ker (twistFun 1 v₁₃).toFun
          rw [range_eq_ker_twistFun 1 u₁₃ v₁₃]
          exact h13_1
        have hu23_u13 : (u₂₃⟦(1 : ℤ)⟧').toFun y₂ ∈ LinearMap.range (u₁₃⟦(1 : ℤ)⟧').toFun := hker13.symm ▸ hu23_y2
        obtain ⟨y₁, hy₁⟩ := hu23_u13
        have hdiff : y₂ - (u₁₂⟦(1 : ℤ)⟧').toFun y₁ ∈ LinearMap.ker (u₂₃⟦(1 : ℤ)⟧').toFun := by
          rw [LinearMap.mem_ker, map_sub]
          have hcomp : (u₁₂⟦(1 : ℤ)⟧') ≫ (u₂₃⟦(1 : ℤ)⟧') = u₁₃⟦(1 : ℤ)⟧' := by
            rw [← Functor.map_comp, comm]
          have h1 : (u₂₃⟦(1 : ℤ)⟧').toFun ((u₁₂⟦(1 : ℤ)⟧').toFun y₁) = (u₁₃⟦(1 : ℤ)⟧').toFun y₁ :=
            congr_arg (fun m => m.toFun y₁) hcomp
          rw [h1, hy₁, sub_self]
        rw [← h23_3, LinearMap.mem_range] at hdiff
        obtain ⟨z₂₃, hz₂₃⟩ := hdiff
        refine ⟨z₂₃, ?_⟩
        change (v₁₂⟦(1 : ℤ)⟧').toFun (w₂₃.toFun z₂₃) = z₁₂
        rw [hz₂₃, map_sub]
        have hcomp0 : (u₁₂⟦(1 : ℤ)⟧') ≫ (v₁₂⟦(1 : ℤ)⟧') = 0 := by
          rw [← Functor.map_comp]
          have huv : u₁₂ ≫ v₁₂ = 0 := by
            apply hom_ext; intro x₁ i
            change v₁₂.toFun (u₁₂.toFun x₁) i = 0
            have h0 : v₁₂.toFun (u₁₂.toFun x₁) = 0 := by
              rw [← LinearMap.mem_ker, ← h12_1]; exact ⟨x₁, rfl⟩
            rw [h0]; rfl
          rw [huv, Functor.map_zero]
        have h0 : (v₁₂⟦(1 : ℤ)⟧').toFun ((u₁₂⟦(1 : ℤ)⟧').toFun y₁) = 0 :=
          congr_arg (fun m => m.toFun y₁) hcomp0
        rw [hy₂, h0]
        exact sub_zero _

lemma isZero_iff_n_eq_zero (X : Obj) : IsZero X ↔ X.n = 0 := by
  constructor
  · intro hX
    by_contra hn
    have hpos : 0 < X.n := Nat.pos_of_ne_zero hn
    have h0 : (𝟙 X : X ⟶ X) = 0 := hX.eq_of_src (𝟙 X) 0
    have hval := congr_fun (congr_arg (fun (m : X ⟶ X) => m.toFun (fun _ => 1)) h0) ⟨0, hpos⟩
    exact one_ne_zero hval
  · intro hn
    refine ⟨fun Y => ⟨{ default := 0, uniq := fun f => ?_ }⟩,
      fun Y => ⟨{ default := 0, uniq := fun f => ?_ }⟩⟩
    · apply hom_ext; intro v i
      have hv : v = 0 := funext fun j => absurd (by rw [← hn]; exact j.2) (Nat.not_lt_zero _)
      rw [hv, map_zero]; rfl
    · apply hom_ext; intro v i
      exact absurd (by rw [← hn]; exact i.2) (Nat.not_lt_zero _)

lemma isIndecomposable_one :
    ¬ IsZero (⟨1⟩ : Obj) ∧ ∀ Y Z : Obj, Nonempty ((⟨1⟩ : Obj) ≅ Y ⊞ Z) → IsZero Y ∨ IsZero Z := by
  refine ⟨?_, ?_⟩
  · rw [isZero_iff_n_eq_zero]; decide
  · intro Y Z ⟨e⟩
    by_contra hYZ
    rw [not_or, isZero_iff_n_eq_zero, isZero_iff_n_eq_zero] at hYZ
    have hY : 0 < Y.n := Nat.pos_of_ne_zero hYZ.1
    have hZ : 0 < Z.n := Nat.pos_of_ne_zero hYZ.2
    let φ : (Fin Y.n → F) × (Fin Z.n → F) → (Fin 1 → F) :=
      fun p => e.inv.toFun ((biprod.inl (X := Y) (Y := Z)).toFun p.1 + (biprod.inr (X := Y) (Y := Z)).toFun p.2)
    have hφ_inj : Function.Injective φ := by
      intro ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ heq
      have h1 : (biprod.inl (X := Y) (Y := Z)).toFun y₁ + (biprod.inr (X := Y) (Y := Z)).toFun z₁ =
          (biprod.inl (X := Y) (Y := Z)).toFun y₂ + (biprod.inr (X := Y) (Y := Z)).toFun z₂ := by
        have := congr_arg e.hom.toFun heq
        have hcomp1 := congr_arg (fun m => m.toFun ((biprod.inl (X := Y) (Y := Z)).toFun y₁ + (biprod.inr (X := Y) (Y := Z)).toFun z₁)) e.inv_hom_id
        have hcomp2 := congr_arg (fun m => m.toFun ((biprod.inl (X := Y) (Y := Z)).toFun y₂ + (biprod.inr (X := Y) (Y := Z)).toFun z₂)) e.inv_hom_id
        exact hcomp1.symm.trans (this.trans hcomp2)
      have hy : y₁ = y₂ := by
        have := congr_arg (biprod.fst (X := Y) (Y := Z)).toFun h1
        simp only [map_add] at this
        have hl1 : (biprod.fst (X := Y) (Y := Z)).toFun ((biprod.inl (X := Y) (Y := Z)).toFun y₁) = y₁ :=
          congr_arg (fun m => m.toFun y₁) (biprod.inl_fst (X := Y) (Y := Z))
        have hl2 : (biprod.fst (X := Y) (Y := Z)).toFun ((biprod.inl (X := Y) (Y := Z)).toFun y₂) = y₂ :=
          congr_arg (fun m => m.toFun y₂) (biprod.inl_fst (X := Y) (Y := Z))
        have hr1 : (biprod.fst (X := Y) (Y := Z)).toFun ((biprod.inr (X := Y) (Y := Z)).toFun z₁) = 0 :=
          congr_arg (fun m => m.toFun z₁) (biprod.inr_fst (X := Y) (Y := Z))
        have hr2 : (biprod.fst (X := Y) (Y := Z)).toFun ((biprod.inr (X := Y) (Y := Z)).toFun z₂) = 0 :=
          congr_arg (fun m => m.toFun z₂) (biprod.inr_fst (X := Y) (Y := Z))
        rw [hl1, hl2, hr1, hr2, add_zero, add_zero] at this
        exact this
      have hz : z₁ = z₂ := by
        have := congr_arg (biprod.snd (X := Y) (Y := Z)).toFun h1
        simp only [map_add] at this
        have hl1 : (biprod.snd (X := Y) (Y := Z)).toFun ((biprod.inl (X := Y) (Y := Z)).toFun y₁) = 0 :=
          congr_arg (fun m => m.toFun y₁) (biprod.inl_snd (X := Y) (Y := Z))
        have hl2 : (biprod.snd (X := Y) (Y := Z)).toFun ((biprod.inl (X := Y) (Y := Z)).toFun y₂) = 0 :=
          congr_arg (fun m => m.toFun y₂) (biprod.inl_snd (X := Y) (Y := Z))
        have hr1 : (biprod.snd (X := Y) (Y := Z)).toFun ((biprod.inr (X := Y) (Y := Z)).toFun z₁) = z₁ :=
          congr_arg (fun m => m.toFun z₁) (biprod.inr_snd (X := Y) (Y := Z))
        have hr2 : (biprod.snd (X := Y) (Y := Z)).toFun ((biprod.inr (X := Y) (Y := Z)).toFun z₂) = z₂ :=
          congr_arg (fun m => m.toFun z₂) (biprod.inr_snd (X := Y) (Y := Z))
        rw [hl1, hl2, hr1, hr2, zero_add, zero_add] at this
        exact this
      exact Prod.ext hy hz
    let : Fintype F := Fintype.ofFinite F
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_one] at hcard
    have hF : 1 < Fintype.card F := Fintype.one_lt_card
    have hpow : Fintype.card F ^ 1 < Fintype.card F ^ Y.n * Fintype.card F ^ Z.n := by
      rw [← pow_add]
      exact Nat.pow_lt_pow_right hF (by omega)
    rw [pow_one] at hpow
    exact absurd hpow (Nat.not_lt_of_ge hcard)

lemma iso_biproduct_ones (X : Obj) : Nonempty (X ≅ ⨁ (fun _ : Fin X.n => (⟨1⟩ : Obj))) := by
  let f : Fin X.n → Obj := fun _ => ⟨1⟩
  let p : ∀ i : Fin X.n, X ⟶ f i := fun i =>
    ⟨{ toFun := fun v _ => v i
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }⟩
  let e : ∀ i : Fin X.n, f i ⟶ X := fun i =>
    ⟨{ toFun := fun v q => if q = i then v 0 else 0
       map_add' := fun u v => by ext q; by_cases hq : q = i <;> simp [hq]
       map_smul' := fun c v => by ext q; by_cases hq : q = i <;> simp [hq] }⟩
  refine ⟨{
    hom := biproduct.lift p
    inv := biproduct.desc e
    hom_inv_id := by
      rw [biproduct.lift_desc]
      apply hom_ext; intro v q
      let toFunEvalAdd : (X ⟶ X) →+ F :=
        { toFun := fun m => m.toFun v q
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      change toFunEvalAdd (∑ i : Fin X.n, p i ≫ e i) = v q
      rw [map_sum, Finset.sum_eq_single q]
      · change (if q = q then v q else 0) = v q
        rw [if_pos rfl]
      · intro i _ hi
        change (if q = i then v i else 0) = 0
        rw [if_neg (Ne.symm hi)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    inv_hom_id := by
      apply biproduct.hom_ext'; intro i
      apply biproduct.hom_ext; intro j
      simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
      apply hom_ext; intro v k
      have hk : k = 0 := Fin.eq_zero k
      rw [hk]
      by_cases hij : i = j
      · subst hij
        rw [biproduct.ι_π_self]
        change (if i = i then v 0 else 0) = v 0
        rw [if_pos rfl]
      · rw [biproduct.ι_π_ne (f := f) hij]
        change (if j = i then v 0 else 0) = 0
        rw [if_neg (Ne.symm hij)] }⟩

lemma n_eq_one_of_isIndecomposable (X : Obj)
    (hX : ¬ IsZero X ∧ ∀ Y Z : Obj, Nonempty (X ≅ Y ⊞ Z) → IsZero Y ∨ IsZero Z) :
    X.n = 1 := by
  have hne0 : X.n ≠ 0 := fun h => hX.1 ((isZero_iff_n_eq_zero X).mpr h)
  by_contra hne1
  have hge2 : 2 ≤ X.n := by omega
  let Y : Obj := ⟨1⟩
  let Z : Obj := ⟨X.n - 1⟩
  let p₀ : X ⟶ Y :=
    ⟨{ toFun := fun v _ => v ⟨0, by omega⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }⟩
  let p₁ : X ⟶ Z :=
    ⟨{ toFun := fun v j => v ⟨j.1 + 1, by have hj : j.1 < X.n - 1 := j.2; omega⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }⟩
  let e₀ : Y ⟶ X :=
    ⟨{ toFun := fun v q => if q.1 = 0 then v 0 else 0
       map_add' := fun u v => by ext q; by_cases hq : q.1 = 0 <;> simp [hq]
       map_smul' := fun c v => by ext q; by_cases hq : q.1 = 0 <;> simp [hq] }⟩
  let e₁ : Z ⟶ X :=
    ⟨{ toFun := fun v q => if h : 0 < q.1 then v ⟨q.1 - 1, by change q.1 - 1 < X.n - 1; omega⟩ else 0
       map_add' := fun u v => by ext q; by_cases hq : 0 < q.1 <;> simp [hq]
       map_smul' := fun c v => by ext q; by_cases hq : 0 < q.1 <;> simp [hq] }⟩
  have eiso : X ≅ Y ⊞ Z :=
    { hom := biprod.lift p₀ p₁
      inv := biprod.desc e₀ e₁
      hom_inv_id := by
        rw [biprod.lift_desc]
        apply hom_ext; intro v q
        change (p₀ ≫ e₀).toFun v q + (p₁ ≫ e₁).toFun v q = v q
        by_cases hq : q.1 = 0
        · have h1 : (p₀ ≫ e₀).toFun v q = v q := by
            change (if q.1 = 0 then v ⟨0, by omega⟩ else 0) = v q
            rw [if_pos hq]
            congr 1; exact Fin.ext hq.symm
          have h2 : (p₁ ≫ e₁).toFun v q = 0 := by
            change (if h : 0 < q.1 then _ else 0) = 0
            rw [dif_neg (by omega)]
          rw [h1, h2, add_zero]
        · have h1 : (p₀ ≫ e₀).toFun v q = 0 := by
            change (if q.1 = 0 then _ else 0) = 0
            rw [if_neg hq]
          have h2 : (p₁ ≫ e₁).toFun v q = v q := by
            change (if h : 0 < q.1 then v ⟨q.1 - 1 + 1, by omega⟩ else 0) = v q
            rw [dif_pos (by omega)]
            congr 1; exact Fin.ext (by change q.1 - 1 + 1 = q.1; omega)
          rw [h1, h2, zero_add]
      inv_hom_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext
          · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst, Category.id_comp, biprod.inl_fst]
            apply hom_ext; intro v k
            change (if (⟨0, by omega⟩ : Fin X.n).1 = 0 then v 0 else 0) = v k
            rw [if_pos rfl, Fin.eq_zero k]
          · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd, Category.id_comp, biprod.inl_snd]
            apply hom_ext; intro v k
            have hk : k.1 < X.n - 1 := k.2
            change (if (⟨k.1 + 1, by omega⟩ : Fin X.n).1 = 0 then v 0 else 0) = 0
            rw [if_neg (by simp)]
        · apply biprod.hom_ext
          · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst, Category.id_comp, biprod.inr_fst]
            apply hom_ext; intro v k
            change (if h : 0 < (⟨0, by omega⟩ : Fin X.n).1 then v ⟨0, by change 0 < X.n - 1; omega⟩ else 0) = 0
            rw [dif_neg (by simp)]
          · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd, Category.id_comp, biprod.inr_snd]
            apply hom_ext; intro v k
            have hk : k.1 < X.n - 1 := k.2
            change (if h : 0 < (⟨k.1 + 1, by omega⟩ : Fin X.n).1 then v ⟨k.1 + 1 - 1, by omega⟩ else 0) = v k
            rw [dif_pos (by simp)]
            congr 1 }
  rcases hX.2 Y Z ⟨eiso⟩ with hY | hZ
  · rw [isZero_iff_n_eq_zero] at hY; simp [Y] at hY
  · rw [isZero_iff_n_eq_zero] at hZ; simp [Z] at hZ; omega

lemma locallyFinite_proof : ∀ X Y : Obj, FiniteDimensional k (X ⟶ Y) := by
  intro X Y
  have hfin : Finite (X ⟶ Y) :=
    Finite.of_injective (fun (m : X ⟶ Y) => (m.toFun : (Fin X.n → F) → (Fin Y.n → F)))
      (fun a b hab => hom_ext fun v i => congr_fun (congr_fun hab v) i)
  exact Module.Finite.of_finite

lemma isLocalRing_end_one : IsLocalRing (End (⟨1⟩ : Obj)) := by
  have heq : ∀ (f : End (⟨1⟩ : Obj)), (f = 0) ∨ IsUnit f := by
    intro f
    let c : F := f.toFun (fun _ => 1) 0
    by_cases hc : c = 0
    · left
      apply hom_ext; intro v i
      have hi : i = 0 := Fin.eq_zero i
      have hv : v = v 0 • (fun _ : Fin 1 => (1 : F)) := by
        ext j; rw [Fin.eq_zero j]; simp
      rw [hi, hv, map_smul, Pi.smul_apply, smul_eq_mul]
      change v 0 * c = 0
      rw [hc, mul_zero]
    · right
      let g : End (⟨1⟩ : Obj) :=
        ⟨{ toFun := fun v _ => c⁻¹ * v 0
           map_add' := fun u v => by ext i; simp [mul_add]
           map_smul' := fun r u => by ext i; simp [mul_left_comm] }⟩
      have hfg : f ≫ g = 𝟙 (⟨1⟩ : Obj) := by
        apply hom_ext; intro v i
        have hi : i = 0 := Fin.eq_zero i
        have hv : v = v 0 • (fun _ : Fin 1 => (1 : F)) := by
          ext j; rw [Fin.eq_zero j]; simp
        change g.toFun (f.toFun v) i = v i
        rw [hi, hv, map_smul]
        change c⁻¹ * (v 0 * c) = v 0 * 1
        rw [mul_one, mul_left_comm, inv_mul_cancel₀ hc, mul_one]
      have hgf : g ≫ f = 𝟙 (⟨1⟩ : Obj) := by
        apply hom_ext; intro v i
        have hi : i = 0 := Fin.eq_zero i
        have hgv : g.toFun v = (c⁻¹ * v 0) • (fun _ : Fin 1 => (1 : F)) := by
          ext j; simp [g]
        change f.toFun (g.toFun v) i = v i
        rw [hi, hgv, map_smul, Pi.smul_apply, smul_eq_mul]
        change (c⁻¹ * v 0) * c = v 0
        rw [mul_right_comm, inv_mul_cancel₀ hc, one_mul]
      exact ⟨⟨f, g, hgf, hfg⟩, rfl⟩
  have : Nontrivial (End (⟨1⟩ : Obj)) := ⟨⟨1, 0, fun h => by
    have hval := congr_fun (congr_arg (fun (m : End (⟨1⟩ : Obj)) => m.toFun (fun _ => 1)) h) 0
    exact one_ne_zero hval⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases heq a with rfl | ha
  · right
    rw [sub_zero]
    exact isUnit_one
  · exact Or.inl ha

lemma shift_four_not_iso_id : IsEmpty (shiftFunctor Obj (4 : ℤ) ≅ 𝟭 Obj) := by
  refine ⟨fun α => ?_⟩
  let u : (⟨1⟩ : Obj) ⟶ (⟨1⟩ : Obj) := α.hom.app ⟨1⟩
  let c₀ : F := u.toFun (fun _ => 1) 0
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    have hcomp := α.hom_inv_id_app ⟨1⟩
    have hv : (α.inv.app ⟨1⟩).toFun (u.toFun (fun _ => 1)) (0 : Fin 1) = 1 :=
      congr_fun (congr_arg (fun (m : (⟨1⟩ : Obj) ⟶ (⟨1⟩ : Obj)) => m.toFun (fun _ => 1)) hcomp) (0 : Fin 1)
    have hu0 : u.toFun (fun _ => 1) = 0 := by
      ext i; rw [Fin.eq_zero i]; exact h0
    rw [hu0, map_zero] at hv
    change (0 : F) = 1 at hv
    exact zero_ne_one hv
  have hσ : ∀ c : F, (σ ^ (4 : ℤ)) c = c := by
    intro c
    let fc : (⟨1⟩ : Obj) ⟶ (⟨1⟩ : Obj) :=
      ⟨{ toFun := fun v _ => c * v 0
         map_add' := fun _ _ => by ext _; simp [mul_add]
         map_smul' := fun r _ => by ext _; simp [mul_left_comm] }⟩
    have hnat := α.hom.naturality fc
    have h1 := congr_fun (congr_arg (fun (m : (⟨1⟩ : Obj) ⟶ (⟨1⟩ : Obj)) => m.toFun (fun _ => 1)) hnat) 0
    change u.toFun (fun _ => (σ ^ (4 : ℤ)) (fc.toFun (fun _ => (σ ^ (-4 : ℤ)) 1) 0)) 0 =
      fc.toFun (u.toFun (fun _ => 1)) 0 at h1
    have hleft : (fun _ : Fin 1 => (σ ^ (4 : ℤ)) (fc.toFun (fun _ => (σ ^ (-4 : ℤ)) 1) 0)) =
        (σ ^ (4 : ℤ)) c • (fun _ : Fin 1 => (1 : F)) := by
      ext i
      simp [fc]
    rw [hleft, map_smul, Pi.smul_apply, smul_eq_mul] at h1
    change (σ ^ (4 : ℤ)) c * c₀ = c * c₀ at h1
    exact mul_right_cancel₀ hc₀ h1
  apply σ_pow_four_ne_one
  ext x
  exact hσ x

end

end MO249033

theorem OMA.solution : type_of% @OMA.S_mo_249033.main := by
  refine ⟨MO249033.k, inferInstance, MO249033.Obj, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact MO249033.locallyFinite_proof
  · refine ⟨fun X => ⟨X.n, fun _ => ⟨1⟩, fun _ => MO249033.isIndecomposable_one, MO249033.iso_biproduct_ones X⟩, ?_⟩
    intro X hX
    have hn : X.n = 1 := MO249033.n_eq_one_of_isIndecomposable X hX
    rcases X with ⟨n⟩
    dsimp at hn
    subst hn
    exact MO249033.isLocalRing_end_one
  · refine ⟨{⟨1⟩}, fun X hX => ⟨⟨1⟩, Finset.mem_singleton_self _, ⟨CategoryTheory.eqToIso ?_⟩⟩⟩
    have hn : X.n = 1 := MO249033.n_eq_one_of_isIndecomposable X hX
    rcases X with ⟨n⟩
    dsimp at hn
    subst hn
    rfl
  · exact fun X => ⟨1, le_rfl, by decide, ⟨CategoryTheory.Iso.refl X⟩⟩
  · exact MO249033.shift_four_not_iso_id
