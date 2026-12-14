import OMAStatements.S_mo_260884
import Mathlib

/-
Disproof of MathOverflow #260884: partial arrows in a quasicategory `R`
(encoded via `nerveFunctor.obj (hoFunctor.obj (Δ[n] ⟹ R)) _⦋1⦌`) do not in general
lift to morphisms `Q ⟶ Δ[1] ⟹ R`. Using `R = K(ℤ/2ℤ, 2)` and `Q = ∂Δ[3]`,
the edges of `∂Δ[3]` land in a subsingleton fiber `partialArrows K2 _⦋1⦌`, while
placing a non-trivial boundary class on face 3 forces an inconsistent sum in `ℤ/2ℤ`
across the four triangular prisms.
-/

open CategoryTheory CategoryTheory.MonoidalCategory SSet
open scoped Simplicial

structure Cocycle2 (n : ℕ) where
  val : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ZMod 2
  deg : ∀ i j k, (i = j ∨ j = k ∨ i = k) → val i j k = 0
  closed : ∀ i j k l, val j k l + val i k l + val i j l + val i j k = 0

theorem Cocycle2.ext {n : ℕ} {a b : Cocycle2 n} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

theorem Cocycle2.zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem Cocycle2.add_self_zero (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> rfl

theorem Cocycle2.eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  rcases zmod2_cases x with rfl | rfl <;>
  rcases zmod2_cases y with rfl | rfl
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

theorem Cocycle2.swap01 {n : ℕ} (z : Cocycle2 n) (a b c : Fin (n + 1)) :
    z.val b a c = z.val a b c := by
  have h := z.closed a b a c
  have h1 : z.val a a c = 0 := z.deg a a c (Or.inl rfl)
  have h2 : z.val a b a = 0 := z.deg a b a (Or.inr (Or.inr rfl))
  simp only [h1, h2, add_zero] at h
  exact Cocycle2.eq_of_add_eq_zero h

theorem Cocycle2.swap12 {n : ℕ} (z : Cocycle2 n) (a b c : Fin (n + 1)) :
    z.val a c b = z.val a b c := by
  have h := z.closed a b c b
  have h1 : z.val b c b = 0 := z.deg b c b (Or.inr (Or.inr rfl))
  have h2 : z.val a b b = 0 := z.deg a b b (Or.inr (Or.inl rfl))
  simp only [h1, h2, zero_add, add_zero] at h
  exact Cocycle2.eq_of_add_eq_zero h

theorem Cocycle2.swap02 {n : ℕ} (z : Cocycle2 n) (a b c : Fin (n + 1)) :
    z.val c b a = z.val a b c := by
  rw [z.swap01, z.swap12, z.swap01]

theorem Cocycle2.eq_of_lt {n : ℕ} {a b : Cocycle2 n}
    (h : ∀ i j k : Fin (n + 1), i < j → j < k → a.val i j k = b.val i j k) : a = b := by
  apply Cocycle2.ext
  funext i j k
  by_cases hij : i = j
  · simp [a.deg _ _ _ (Or.inl hij), b.deg _ _ _ (Or.inl hij)]
  by_cases hjk : j = k
  · simp [a.deg _ _ _ (Or.inr (Or.inl hjk)), b.deg _ _ _ (Or.inr (Or.inl hjk))]
  by_cases hik : i = k
  · simp [a.deg _ _ _ (Or.inr (Or.inr hik)), b.deg _ _ _ (Or.inr (Or.inr hik))]
  rcases lt_or_gt_of_ne hij with h1 | h1 <;>
  rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
  rcases lt_or_gt_of_ne hik with h3 | h3
  · exact h i j k h1 h2
  · exact absurd (lt_trans h1 h2) (not_lt.mpr h3.le)
  · rw [a.swap12, b.swap12]; exact h i k j h3 h2
  · rw [a.swap02, b.swap02, a.swap12, b.swap12]; exact h k i j h3 h1
  · rw [a.swap01, b.swap01]; exact h j i k h1 h3
  · rw [a.swap01, b.swap01, a.swap12, b.swap12]; exact h j k i h2 h3
  · exact absurd (lt_trans h2 h1) (not_lt.mpr h3.le)
  · rw [a.swap02, b.swap02]; exact h k j i h2 h1

instance {n : ℕ} : Zero (Cocycle2 n) where
  zero :=
    { val := fun _ _ _ => 0
      deg := fun _ _ _ _ => rfl
      closed := fun _ _ _ _ => by simp }

instance : Subsingleton (Cocycle2 1) where
  allEq a b := by
    apply Cocycle2.ext
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [a.deg, b.deg]

def K2 : SSet.{0} where
  obj n := Cocycle2 n.unop.len
  map {m n} f := TypeCat.ofHom fun z =>
    { val := fun i j k => z.val (f.unop i) (f.unop j) (f.unop k)
      deg := fun i j k h => z.deg _ _ _ (by
        rcases h with rfl | rfl | rfl <;> simp)
      closed := fun i j k l => z.closed _ _ _ _ }
  map_id n := by ext z; apply Cocycle2.ext; rfl
  map_comp f g := by ext z; apply Cocycle2.ext; rfl

def mk1Hom {n : ℕ} (p q : Fin (n + 1)) (hpq : p ≤ q) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨![p, q], fun a b hab => by
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact hpq
    · exact absurd hab (by decide)
    · exact le_rfl⟩

def mk2Hom {n : ℕ} (p q r : Fin (n + 1)) (hpq : p ≤ q) (hqr : q ≤ r) : ⦋2⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨![p, q, r], fun a b hab => by
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact hpq
    · exact le_trans hpq hqr
    · exact absurd hab (by decide)
    · exact le_rfl
    · exact hqr
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact le_rfl⟩

def mk3Hom {n : ℕ} (p q r s : Fin (n + 1)) (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) :
    ⦋3⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨![p, q, r, s], fun a b hab => by
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact hpq
    · exact le_trans hpq hqr
    · exact le_trans hpq (le_trans hqr hrs)
    · exact absurd hab (by decide)
    · exact le_rfl
    · exact hqr
    · exact le_trans hqr hrs
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact le_rfl
    · exact hrs
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact le_rfl⟩

lemma stdSimplex_asOrderHom_objEquiv_symm {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (t : Fin (m + 1)) :
    SSet.stdSimplex.asOrderHom (SSet.stdSimplex.objEquiv.symm f) t = f t := rfl

lemma stdSimplex_asOrderHom_map {n : ℕ} {a b : SimplexCategoryᵒᵖ}
    (k : a ⟶ b) (s : Δ[n].obj a) (t : Fin (b.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom (Δ[n].map k s) t =
      SSet.stdSimplex.asOrderHom s (k.unop t) := rfl

lemma stdSimplex_ext {n : ℕ} {m : SimplexCategoryᵒᵖ} {a b : Δ[n].obj m}
    (h : ∀ t, SSet.stdSimplex.asOrderHom a t = SSet.stdSimplex.asOrderHom b t) : a = b := by
  cases a; cases b
  congr 1
  apply SimplexCategory.Hom.ext
  ext t
  simpa [SSet.stdSimplex.asOrderHom] using congr_arg Fin.val (h t)

lemma sset_nat_apply {A B : SSet.{0}} (η : A ⟶ B) {m n : SimplexCategoryᵒᵖ}
    (f : m ⟶ n) (x : A.obj m) :
    η.app n (A.map f x) = B.map f (η.app m x) := by
  have h := CategoryTheory.ConcreteCategory.congr_hom (η.naturality f) x
  exact h

lemma Cocycle2.horn_zero_of_eq {N : ℕ} {i : Fin (N + 1)}
    (σ₀ : (SSet.horn N i).toSSet ⟶ K2) {m : SimplexCategoryᵒᵖ}
    (x : (SSet.horn N i).toSSet.obj m) {p q r : Fin (m.unop.len + 1)}
    (hpq : p ≤ q) (hqr : q ≤ r)
    (heq : SSet.stdSimplex.asOrderHom x.1 p = SSet.stdSimplex.asOrderHom x.1 q ∨
           SSet.stdSimplex.asOrderHom x.1 q = SSet.stdSimplex.asOrderHom x.1 r) :
    (σ₀.app m x).val p q r = 0 := by
  let f := SSet.stdSimplex.asOrderHom x.1
  let g : ⦋2⦌ ⟶ m.unop := mk2Hom p q r hpq hqr
  let ψ₀ : ⦋1⦌ ⟶ ⦋N⦌ := mk1Hom (f p) (f r) (f.monotone (le_trans hpq hqr))
  let ψ_s : Δ[N].obj (Opposite.op ⦋1⦌) := SSet.stdSimplex.objEquiv.symm ψ₀
  have hψ : ψ_s ∈ (SSet.horn N i).obj (Opposite.op ⦋1⦌) := by
    intro huniv
    apply x.2
    rw [Set.eq_univ_iff_forall] at huniv ⊢
    intro v
    rcases huniv v with ⟨t, ht⟩ | hv
    · fin_cases t
      · exact Or.inl ⟨p, ht⟩
      · exact Or.inl ⟨r, ht⟩
    · exact Or.inr hv
  let ψ : (SSet.horn N i).toSSet.obj (Opposite.op ⦋1⦌) := ⟨ψ_s, hψ⟩
  let φ : ⦋2⦌ ⟶ ⦋1⦌ := if f p = f q then
    mk2Hom 0 0 1 (by decide) (by decide)
  else
    mk2Hom 0 1 1 (by decide) (by decide)
  have hcompat : (SSet.horn N i).toSSet.map g.op x = (SSet.horn N i).toSSet.map φ.op ψ := by
    apply Subtype.ext
    apply stdSimplex_ext
    intro t
    change SSet.stdSimplex.asOrderHom (Δ[N].map g.op x.1) t =
      SSet.stdSimplex.asOrderHom (Δ[N].map φ.op ψ_s) t
    rw [stdSimplex_asOrderHom_map, stdSimplex_asOrderHom_map, stdSimplex_asOrderHom_objEquiv_symm]
    fin_cases t <;> dsimp [φ, ψ₀, g, mk2Hom, mk1Hom, f]
    · split_ifs <;> rfl
    · split_ifs with hpq_eq
      · exact hpq_eq.symm
      · exact heq.resolve_left hpq_eq
    · split_ifs <;> rfl
  have hnat1 := sset_nat_apply σ₀ g.op x
  have hnat2 := sset_nat_apply σ₀ φ.op ψ
  let z1 : Cocycle2 1 := σ₀.app (Opposite.op ⦋1⦌) ψ
  have h1 : z1 = 0 := Subsingleton.elim _ _
  have hcomp : K2.map g.op (σ₀.app m x) = K2.map φ.op z1 := by
    rw [← hnat1, hcompat, hnat2]
  have hval := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) hcomp
  rw [h1] at hval
  exact hval

def valSym {N : ℕ} (f : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2)
    (a b c : Fin (N + 1)) : ZMod 2 :=
  if hab : a < b then
    if hbc : b < c then f a b c hab hbc
    else if hac : a < c then
      if hcb : c < b then f a c b hac hcb else 0
    else if hca : c < a then f c a b hca hab else 0
  else if hba : b < a then
    if hac : a < c then f b a c hba hac
    else if hbc : b < c then
      if hca : c < a then f b c a hbc hca else 0
    else if hcb : c < b then f c b a hcb hba else 0
  else 0

lemma valSym_deg01 {N : ℕ} (f : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2)
    (a c : Fin (N + 1)) : valSym f a a c = 0 := by
  dsimp [valSym]
  simp

lemma valSym_swap01 {N : ℕ} (f : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2)
    (a b c : Fin (N + 1)) : valSym f b a c = valSym f a b c := by
  dsimp [valSym]
  split_ifs <;> first
    | rfl
    | exact absurd ‹b < a› (lt_asymm ‹a < b›)
    | exact absurd ‹a < c› (lt_asymm ‹c < a›)
    | exact absurd ‹b < c› (lt_asymm ‹c < b›)
    | exact absurd (lt_trans ‹a < b› ‹b < c›) (lt_asymm ‹c < a›)
    | exact absurd (lt_trans ‹b < a› ‹a < c›) (lt_asymm ‹c < b›)
    | exact absurd (lt_trans ‹a < c› ‹c < b›) ‹¬ a < b›
    | exact absurd (lt_trans ‹b < c› ‹c < a›) ‹¬ b < a›
    | exact absurd (lt_trans ‹c < a› ‹a < b›) ‹¬ c < b›
    | exact absurd (lt_trans ‹c < b› ‹b < a›) ‹¬ c < a›

lemma valSym_swap12 {N : ℕ} (f : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2)
    (a b c : Fin (N + 1)) : valSym f a c b = valSym f a b c := by
  dsimp [valSym]
  split_ifs <;> first
    | rfl
    | exact absurd ‹b < a› (lt_asymm ‹a < b›)
    | exact absurd ‹a < c› (lt_asymm ‹c < a›)
    | exact absurd ‹b < c› (lt_asymm ‹c < b›)
    | exact absurd (lt_trans ‹a < b› ‹b < c›) (lt_asymm ‹c < a›)
    | exact absurd (lt_trans ‹a < c› ‹c < b›) (lt_asymm ‹b < a›)
    | exact absurd (lt_trans ‹b < a› ‹a < c›) (lt_asymm ‹c < b›)
    | exact absurd (lt_trans ‹c < a› ‹a < b›) (lt_asymm ‹b < c›)
    | exact absurd (lt_trans ‹a < c› ‹c < b›) ‹¬ a < b›
    | exact absurd (lt_trans ‹b < c› ‹c < a›) ‹¬ b < a›
    | exact absurd (lt_trans ‹c < a› ‹a < b›) ‹¬ c < b›
    | exact absurd (lt_trans ‹c < b› ‹b < a›) ‹¬ c < a›
    | exact absurd (lt_trans ‹a < b› ‹b < c›) ‹¬ a < c›
    | exact absurd (lt_trans ‹b < a› ‹a < c›) ‹¬ b < c›

lemma valSym_deg {N : ℕ} (f : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2)
    {a b c : Fin (N + 1)} (h : a = b ∨ b = c ∨ a = c) : valSym f a b c = 0 := by
  rcases h with rfl | rfl | rfl
  · exact valSym_deg01 f a c
  · rw [valSym_swap01 f b a b, valSym_swap12 f b b a]
    exact valSym_deg01 f b a
  · rw [valSym_swap12 f a a b]
    exact valSym_deg01 f a b

lemma valSym_of_lt {N : ℕ} (f : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2)
    {a b c : Fin (N + 1)} (hab : a < b) (hbc : b < c) :
    valSym f a b c = f a b c hab hbc := by
  simp [valSym, hab, hbc]

def sum4 {N : ℕ} (g : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → ZMod 2)
    (a b c d : Fin (N + 1)) : ZMod 2 :=
  g b c d + g a c d + g a b d + g a b c

lemma sum4_swap01 {N : ℕ} (f : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2)
    (a b c d : Fin (N + 1)) : sum4 (valSym f) b a c d = sum4 (valSym f) a b c d := by
  dsimp [sum4]
  rw [valSym_swap01 f b a d, valSym_swap01 f b a c]
  abel

lemma sum4_swap12 {N : ℕ} (f : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2)
    (a b c d : Fin (N + 1)) : sum4 (valSym f) a c b d = sum4 (valSym f) a b c d := by
  dsimp [sum4]
  rw [valSym_swap01 f c b d, valSym_swap12 f a c b]
  abel

lemma sum4_swap23 {N : ℕ} (f : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2)
    (a b c d : Fin (N + 1)) : sum4 (valSym f) a b d c = sum4 (valSym f) a b c d := by
  dsimp [sum4]
  rw [valSym_swap12 f b d c, valSym_swap12 f a d c]
  abel

lemma sum4_zero_of_eq01 {N : ℕ} (f : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2)
    {a b c d : Fin (N + 1)} (h : a = b) : sum4 (valSym f) a b c d = 0 := by
  subst h; dsimp [sum4]
  rw [valSym_deg f (Or.inl rfl), valSym_deg f (Or.inl rfl), add_zero, add_zero]
  exact Cocycle2.add_self_zero _

lemma sum4_zero_of_eq12 {N : ℕ} (f : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2)
    {a b c d : Fin (N + 1)} (h : b = c) : sum4 (valSym f) a b c d = 0 := by
  rw [← sum4_swap01, ← sum4_swap12]
  exact sum4_zero_of_eq01 f h

lemma sum4_zero_of_eq23 {N : ℕ} (f : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2)
    {a b c d : Fin (N + 1)} (h : c = d) : sum4 (valSym f) a b c d = 0 := by
  rw [← sum4_swap12, ← sum4_swap23]
  exact sum4_zero_of_eq12 f h

lemma sum4_zero_of_lt_hyp {N : ℕ} (f : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2)
    (hf : ∀ a b c d : Fin (N + 1), a < b → b < c → c < d →
      sum4 (valSym f) a b c d = 0)
    (a b c d : Fin (N + 1)) : sum4 (valSym f) a b c d = 0 := by
  have hle : ∀ p q r s, p ≤ q → q ≤ r → r ≤ s → sum4 (valSym f) p q r s = 0 := by
    intro p q r s hpq hqr hrs
    rcases lt_or_eq_of_le hpq with hpq | rfl
    · rcases lt_or_eq_of_le hqr with hqr | rfl
      · rcases lt_or_eq_of_le hrs with hrs | rfl
        · exact hf p q r s hpq hqr hrs
        · exact sum4_zero_of_eq23 f rfl
      · exact sum4_zero_of_eq12 f rfl
    · exact sum4_zero_of_eq01 f rfl
  have h3 : ∀ p q r s, p ≤ q → q ≤ r → sum4 (valSym f) p q r s = 0 := by
    intro p q r s hpq hqr
    rcases le_total r s with hrs | hsr
    · exact hle p q r s hpq hqr hrs
    · rw [← sum4_swap23]
      rcases le_total q s with hqs | hsq
      · exact hle p q s r hpq hqs hsr
      · rw [← sum4_swap12]
        rcases le_total p s with hps | hsp
        · exact hle p s q r hps hsq hqr
        · rw [← sum4_swap01]
          exact hle s p q r hsp hpq hqr
  rcases le_total a b with hab | hba <;>
  rcases le_total b c with hbc | hcb <;>
  rcases le_total a c with hac | hca
  · exact h3 a b c d hab hbc
  · exact sum4_zero_of_eq01 f (le_antisymm hab (le_trans hbc hca))
  · rw [← sum4_swap12]; exact h3 a c b d hac hcb
  · rw [← sum4_swap12, ← sum4_swap01]; exact h3 c a b d hca hab
  · rw [← sum4_swap01]; exact h3 b a c d hba hac
  · rw [← sum4_swap01, ← sum4_swap12]; exact h3 b c a d hbc hca
  · exact sum4_zero_of_eq01 f (le_antisymm (le_trans hac hcb) hba)
  · rw [← sum4_swap01, ← sum4_swap12, ← sum4_swap01]; exact h3 c b a d hcb hba

def hornSimp2 {N : ℕ} (a b c : Fin (N + 1)) (hab : a < b) (hbc : b < c) :
    Δ[N].obj (Opposite.op ⦋2⦌) :=
  SSet.stdSimplex.objEquiv.symm (mk2Hom a b c hab.le hbc.le)

def hornSimp3 {N : ℕ} (a b c d : Fin (N + 1)) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Δ[N].obj (Opposite.op ⦋3⦌) :=
  SSet.stdSimplex.objEquiv.symm (mk3Hom a b c d hab.le hbc.le hcd.le)

lemma hornSimp2_face0 {N : ℕ} {a b c d : Fin (N + 1)} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Δ[N].map (SimplexCategory.δ 0).op (hornSimp3 a b c d hab hbc hcd) = hornSimp2 b c d hbc hcd := by
  apply stdSimplex_ext
  intro t
  rw [stdSimplex_asOrderHom_map]
  dsimp [hornSimp3, hornSimp2]
  rw [stdSimplex_asOrderHom_objEquiv_symm, stdSimplex_asOrderHom_objEquiv_symm]
  fin_cases t <;> rfl

lemma hornSimp2_face1 {N : ℕ} {a b c d : Fin (N + 1)} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Δ[N].map (SimplexCategory.δ 1).op (hornSimp3 a b c d hab hbc hcd) = hornSimp2 a c d (lt_trans hab hbc) hcd := by
  apply stdSimplex_ext
  intro t
  rw [stdSimplex_asOrderHom_map]
  dsimp [hornSimp3, hornSimp2]
  rw [stdSimplex_asOrderHom_objEquiv_symm, stdSimplex_asOrderHom_objEquiv_symm]
  fin_cases t <;> rfl

lemma hornSimp2_face2 {N : ℕ} {a b c d : Fin (N + 1)} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Δ[N].map (SimplexCategory.δ 2).op (hornSimp3 a b c d hab hbc hcd) = hornSimp2 a b d hab (lt_trans hbc hcd) := by
  apply stdSimplex_ext
  intro t
  rw [stdSimplex_asOrderHom_map]
  dsimp [hornSimp3, hornSimp2]
  rw [stdSimplex_asOrderHom_objEquiv_symm, stdSimplex_asOrderHom_objEquiv_symm]
  fin_cases t <;> rfl

lemma hornSimp2_face3 {N : ℕ} {a b c d : Fin (N + 1)} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Δ[N].map (SimplexCategory.δ 3).op (hornSimp3 a b c d hab hbc hcd) = hornSimp2 a b c hab hbc := by
  apply stdSimplex_ext
  intro t
  rw [stdSimplex_asOrderHom_map]
  dsimp [hornSimp3, hornSimp2]
  rw [stdSimplex_asOrderHom_objEquiv_symm, stdSimplex_asOrderHom_objEquiv_symm]
  fin_cases t <;> rfl

lemma horn_mem_2_of_ne {N : ℕ} {i : Fin (N + 1)} {a b c : Fin (N + 1)}
    (hab : a < b) (hbc : b < c) (h : ∃ j : Fin (N + 1), j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c) :
    hornSimp2 a b c hab hbc ∈ (SSet.horn N i).obj (Opposite.op ⦋2⦌) := by
  rcases h with ⟨j, hji, hja, hjb, hjc⟩
  intro huniv
  have hj : j ∈ Set.range ⇑(SSet.stdSimplex.asOrderHom (hornSimp2 a b c hab hbc)) ∪ {i} := by
    rw [huniv]; trivial
  rcases hj with ⟨t, ht⟩ | rfl
  · dsimp [hornSimp2] at ht
    rw [stdSimplex_asOrderHom_objEquiv_symm] at ht
    change mk2Hom a b c hab.le hbc.le t = j at ht
    fin_cases t
    · exact hja ht.symm
    · exact hjb ht.symm
    · exact hjc ht.symm
  · exact hji rfl

lemma horn_mem_3_of_ne {N : ℕ} {i : Fin (N + 1)} {a b c d : Fin (N + 1)}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h : ∃ j : Fin (N + 1), j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d) :
    hornSimp3 a b c d hab hbc hcd ∈ (SSet.horn N i).obj (Opposite.op ⦋3⦌) := by
  rcases h with ⟨j, hji, hja, hjb, hjc, hjd⟩
  intro huniv
  have hj : j ∈ Set.range ⇑(SSet.stdSimplex.asOrderHom (hornSimp3 a b c d hab hbc hcd)) ∪ {i} := by
    rw [huniv]; trivial
  rcases hj with ⟨t, ht⟩ | rfl
  · dsimp [hornSimp3] at ht
    rw [stdSimplex_asOrderHom_objEquiv_symm] at ht
    change mk3Hom a b c d hab.le hbc.le hcd.le t = j at ht
    fin_cases t
    · exact hja ht.symm
    · exact hjb ht.symm
    · exact hjc ht.symm
    · exact hjd ht.symm
  · exact hji rfl

lemma zmod2_cancel_4 (x1 x2 x3 x4 x5 x6 : ZMod 2) (a b c d : ZMod 2)
    (h : (a + x1 + x2 + x3) + (x1 + b + x4 + x5) + (x2 + x4 + c + x6) + (x3 + x5 + x6 + d) = 0) :
    a + b + c + d = 0 := by
  have hre : (a + x1 + x2 + x3) + (x1 + b + x4 + x5) + (x2 + x4 + c + x6) + (x3 + x5 + x6 + d) =
      (a + b + c + d) + ((x1 + x1) + (x2 + x2) + (x3 + x3) + (x4 + x4) + (x5 + x5) + (x6 + x6)) := by
    abel
  rw [hre] at h
  simp only [Cocycle2.add_self_zero, add_zero] at h
  exact h

lemma zmod2_cancel_3 (x1 x2 x3 y1 y2 y3 : ZMod 2) (h1 : y1 = x1) (h2 : y2 = x2) (h3 : y3 = x3) :
    (x1 + x2 + x3) + y1 + y2 + y3 = 0 := by
  subst h1 h2 h3
  have hre : (y1 + y2 + y3) + y1 + y2 + y3 = (y1 + y1) + (y2 + y2) + (y3 + y3) := by abel
  rw [hre]
  simp only [Cocycle2.add_self_zero, add_zero]

noncomputable def K2_horn_fill {n : ℕ} {i : Fin (n + 3)}
    (σ₀ : (SSet.horn (n + 2) i).toSSet ⟶ K2) : Cocycle2 (n + 2) := by
  classical
  cases n with
  | zero => exact 0
  | succ k =>
    let N := k + 3
    let w₀ : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2 := fun a b c hab hbc =>
      if h : hornSimp2 a b c hab hbc ∈ (SSet.horn N i).obj (Opposite.op ⦋2⦌) then
        (σ₀.app (Opposite.op ⦋2⦌) ⟨hornSimp2 a b c hab hbc, h⟩).val 0 1 2
      else 0
    let g₀ := valSym w₀
    let w : ∀ a b c : Fin (N + 1), a < b → b < c → ZMod 2 := fun a b c hab hbc =>
      if h : hornSimp2 a b c hab hbc ∈ (SSet.horn N i).obj (Opposite.op ⦋2⦌) then
        (σ₀.app (Opposite.op ⦋2⦌) ⟨hornSimp2 a b c hab hbc, h⟩).val 0 1 2
      else g₀ i b c + g₀ a i c + g₀ a b i
    let g := valSym w
    have h_eq_g₀ : ∀ a b c : Fin (N + 1), (hab : a < b) → (hbc : b < c) →
        hornSimp2 a b c hab hbc ∈ (SSet.horn N i).obj (Opposite.op ⦋2⦌) →
        g a b c = g₀ a b c := by
      intro a b c hab hbc hm
      dsimp [g, g₀]
      rw [valSym_of_lt w hab hbc, valSym_of_lt w₀ hab hbc]
      dsimp [w, w₀]
      rw [dif_pos hm, dif_pos hm]
    have h_sum4_miss : ∀ a b c d : Fin (N + 1), a < b → b < c → c < d →
        (∃ j : Fin (N + 1), j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d) →
        sum4 g a b c d = 0 := by
      intro a b c d hab hbc hcd hmiss
      rcases hmiss with ⟨j, hji, hja, hjb, hjc, hjd⟩
      have h3m := horn_mem_3_of_ne hab hbc hcd ⟨j, hji, hja, hjb, hjc, hjd⟩
      let y : (SSet.horn N i).toSSet.obj (Opposite.op ⦋3⦌) := ⟨hornSimp3 a b c d hab hbc hcd, h3m⟩
      have h0m : hornSimp2 b c d hbc hcd ∈ (SSet.horn N i).obj (Opposite.op ⦋2⦌) :=
        horn_mem_2_of_ne hbc hcd ⟨j, hji, hjb, hjc, hjd⟩
      have h1m : hornSimp2 a c d (lt_trans hab hbc) hcd ∈ (SSet.horn N i).obj (Opposite.op ⦋2⦌) :=
        horn_mem_2_of_ne (lt_trans hab hbc) hcd ⟨j, hji, hja, hjc, hjd⟩
      have h2m : hornSimp2 a b d hab (lt_trans hbc hcd) ∈ (SSet.horn N i).obj (Opposite.op ⦋2⦌) :=
        horn_mem_2_of_ne hab (lt_trans hbc hcd) ⟨j, hji, hja, hjb, hjd⟩
      have h3m2 : hornSimp2 a b c hab hbc ∈ (SSet.horn N i).obj (Opposite.op ⦋2⦌) :=
        horn_mem_2_of_ne hab hbc ⟨j, hji, hja, hjb, hjc⟩
      have hn0 := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply σ₀ (SimplexCategory.δ 0).op y)
      have hn1 := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply σ₀ (SimplexCategory.δ 1).op y)
      have hn2 := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply σ₀ (SimplexCategory.δ 2).op y)
      have hn3 := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply σ₀ (SimplexCategory.δ 3).op y)
      have hf0 : (SSet.horn N i).toSSet.map (SimplexCategory.δ 0).op y = ⟨hornSimp2 b c d hbc hcd, h0m⟩ :=
        Subtype.ext (hornSimp2_face0 hab hbc hcd)
      have hf1 : (SSet.horn N i).toSSet.map (SimplexCategory.δ 1).op y =
          ⟨hornSimp2 a c d (lt_trans hab hbc) hcd, h1m⟩ := Subtype.ext (hornSimp2_face1 hab hbc hcd)
      have hf2 : (SSet.horn N i).toSSet.map (SimplexCategory.δ 2).op y =
          ⟨hornSimp2 a b d hab (lt_trans hbc hcd), h2m⟩ := Subtype.ext (hornSimp2_face2 hab hbc hcd)
      have hf3 : (SSet.horn N i).toSSet.map (SimplexCategory.δ 3).op y = ⟨hornSimp2 a b c hab hbc, h3m2⟩ :=
        Subtype.ext (hornSimp2_face3 hab hbc hcd)
      rw [hf0] at hn0; rw [hf1] at hn1; rw [hf2] at hn2; rw [hf3] at hn3
      have hcl := (σ₀.app (Opposite.op ⦋3⦌) y).closed 0 1 2 3
      dsimp [sum4, g]
      rw [valSym_of_lt _ hbc hcd, valSym_of_lt _ (lt_trans hab hbc) hcd,
          valSym_of_lt _ hab (lt_trans hbc hcd), valSym_of_lt _ hab hbc]
      simp only [w, dif_pos h0m, dif_pos h1m, dif_pos h2m, dif_pos h3m2]
      change (σ₀.app (Opposite.op ⦋2⦌) ⟨hornSimp2 b c d hbc hcd, h0m⟩).val 0 1 2 =
        (σ₀.app (Opposite.op ⦋3⦌) y).val 1 2 3 at hn0
      change (σ₀.app (Opposite.op ⦋2⦌) ⟨hornSimp2 a c d (lt_trans hab hbc) hcd, h1m⟩).val 0 1 2 =
        (σ₀.app (Opposite.op ⦋3⦌) y).val 0 2 3 at hn1
      change (σ₀.app (Opposite.op ⦋2⦌) ⟨hornSimp2 a b d hab (lt_trans hbc hcd), h2m⟩).val 0 1 2 =
        (σ₀.app (Opposite.op ⦋3⦌) y).val 0 1 3 at hn2
      change (σ₀.app (Opposite.op ⦋2⦌) ⟨hornSimp2 a b c hab hbc, h3m2⟩).val 0 1 2 =
        (σ₀.app (Opposite.op ⦋3⦌) y).val 0 1 2 at hn3
      rw [hn0, hn1, hn2, hn3]
      exact hcl
    have h_sum4_any_miss : ∀ p q r s : Fin (N + 1),
        (∃ j : Fin (N + 1), j ≠ i ∧ j ≠ p ∧ j ≠ q ∧ j ≠ r ∧ j ≠ s) →
        sum4 g p q r s = 0 := by
      intro p q r s ⟨j, hji, hjp, hjq, hjr, hjs⟩
      have h_le : ∀ a b c d : Fin (N + 1), a ≤ b → b ≤ c → c ≤ d →
          j ≠ a → j ≠ b → j ≠ c → j ≠ d → sum4 g a b c d = 0 := by
        intro a b c d hab hbc hcd hja hjb hjc hjd
        rcases lt_or_eq_of_le hab with hab | rfl
        · rcases lt_or_eq_of_le hbc with hbc | rfl
          · rcases lt_or_eq_of_le hcd with hcd | rfl
            · exact h_sum4_miss a b c d hab hbc hcd ⟨j, hji, hja, hjb, hjc, hjd⟩
            · exact sum4_zero_of_eq23 w rfl
          · exact sum4_zero_of_eq12 w rfl
        · exact sum4_zero_of_eq01 w rfl
      have h3 : ∀ a b c d, a ≤ b → b ≤ c → j ≠ a → j ≠ b → j ≠ c → j ≠ d → sum4 g a b c d = 0 := by
        intro a b c d hab hbc hja hjb hjc hjd
        rcases le_total c d with hcd | hdc
        · exact h_le a b c d hab hbc hcd hja hjb hjc hjd
        · rw [← sum4_swap23]
          rcases le_total b d with hbd | hdb
          · exact h_le a b d c hab hbd hdc hja hjb hjd hjc
          · rw [← sum4_swap12]
            rcases le_total a d with had | hda
            · exact h_le a d b c had hdb hbc hja hjd hjb hjc
            · rw [← sum4_swap01]
              exact h_le d a b c hda hab hbc hjd hja hjb hjc
      rcases le_total p q with hpq | hqp <;>
      rcases le_total q r with hqr | hrq <;>
      rcases le_total p r with hpr | hrp
      · exact h3 p q r s hpq hqr hjp hjq hjr hjs
      · exact sum4_zero_of_eq01 w (le_antisymm hpq (le_trans hqr hrp))
      · rw [← sum4_swap12]; exact h3 p r q s hpr hrq hjp hjr hjq hjs
      · rw [← sum4_swap12, ← sum4_swap01]; exact h3 r p q s hrp hpq hjr hjp hjq hjs
      · rw [← sum4_swap01]; exact h3 q p r s hqp hpr hjq hjp hjr hjs
      · rw [← sum4_swap01, ← sum4_swap12]; exact h3 q r p s hqr hrp hjq hjr hjp hjs
      · exact sum4_zero_of_eq01 w (le_antisymm (le_trans hpr hrq) hqp)
      · rw [← sum4_swap01, ← sum4_swap12, ← sum4_swap01]; exact h3 r q p s hrq hqp hjr hjq hjp hjs
    have h_not_horn_of_miss : ∀ {x y z : Fin (N + 1)} (hxy : x < y) (hyz : y < z),
        (∀ v : Fin (N + 1), v = i ∨ v = x ∨ v = y ∨ v = z) →
        ¬ (hornSimp2 x y z hxy hyz ∈ (SSet.horn N i).obj (Opposite.op ⦋2⦌)) := by
      intro x y z hxy hyz hcov hm
      apply hm
      rw [Set.eq_univ_iff_forall]
      intro v
      rcases hcov v with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
    have h_closed_lt : ∀ a b c d : Fin (N + 1), a < b → b < c → c < d → sum4 g a b c d = 0 := by
      intro a b c d hab hbc hcd
      by_cases hmiss : ∃ j : Fin (N + 1), j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d
      · exact h_sum4_miss a b c d hab hbc hcd hmiss
      · by_cases hi_mem : i = a ∨ i = b ∨ i = c ∨ i = d
        · rcases hi_mem with rfl | rfl | rfl | rfl
          · have hcov : ∀ v : Fin (N + 1), v = i ∨ v = b ∨ v = c ∨ v = d := by
              intro v; by_contra hno; push Not at hno
              exact hmiss ⟨v, hno.1, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2⟩
            have hm_bcd := h_not_horn_of_miss hbc hcd hcov
            have hm_icd := horn_mem_2_of_ne (lt_trans hab hbc) hcd ⟨b, hab.ne.symm, hab.ne.symm, hbc.ne, (lt_trans hbc hcd).ne⟩
            have hm_ibd := horn_mem_2_of_ne hab (lt_trans hbc hcd) ⟨c, (lt_trans hab hbc).ne.symm, (lt_trans hab hbc).ne.symm, hbc.ne.symm, hcd.ne⟩
            have hm_ibc := horn_mem_2_of_ne hab hbc ⟨d, (lt_trans hab (lt_trans hbc hcd)).ne.symm, (lt_trans hab (lt_trans hbc hcd)).ne.symm, (lt_trans hbc hcd).ne.symm, hcd.ne.symm⟩
            dsimp [sum4]
            have hb : g b c d = g₀ i c d + g₀ b i d + g₀ b c i := by
              dsimp [g]; rw [valSym_of_lt w hbc hcd]; dsimp [w]; rw [dif_neg hm_bcd]
            rw [hb, h_eq_g₀ i c d (lt_trans hab hbc) hcd hm_icd,
                h_eq_g₀ i b d hab (lt_trans hbc hcd) hm_ibd,
                h_eq_g₀ i b c hab hbc hm_ibc]
            refine zmod2_cancel_3 _ _ _ _ _ _ rfl (valSym_swap01 w₀ i b d).symm ?_
            dsimp [g₀]; exact ((valSym_swap12 w₀ b i c).trans (valSym_swap01 w₀ i b c)).symm
          · have hcov : ∀ v : Fin (N + 1), v = i ∨ v = a ∨ v = c ∨ v = d := by
              intro v; by_contra hno; push Not at hno
              exact hmiss ⟨v, hno.1, hno.2.1, hno.1, hno.2.2.1, hno.2.2.2⟩
            have hm_acd := h_not_horn_of_miss (lt_trans hab hbc) hcd hcov
            have hm_icd := horn_mem_2_of_ne hbc hcd ⟨a, hab.ne, hab.ne, (lt_trans hab hbc).ne, (lt_trans hab (lt_trans hbc hcd)).ne⟩
            have hm_aid := horn_mem_2_of_ne hab (lt_trans hbc hcd) ⟨c, hbc.ne.symm, (lt_trans hab hbc).ne.symm, hbc.ne.symm, hcd.ne⟩
            have hm_aic := horn_mem_2_of_ne hab hbc ⟨d, (lt_trans hbc hcd).ne.symm, (lt_trans hab (lt_trans hbc hcd)).ne.symm, (lt_trans hbc hcd).ne.symm, hcd.ne.symm⟩
            dsimp [sum4]
            have ha : g a c d = g₀ i c d + g₀ a i d + g₀ a c i := by
              dsimp [g]; rw [valSym_of_lt w (lt_trans hab hbc) hcd]; dsimp [w]; rw [dif_neg hm_acd]
            rw [ha, h_eq_g₀ i c d hbc hcd hm_icd,
                h_eq_g₀ a i d hab (lt_trans hbc hcd) hm_aid,
                h_eq_g₀ a i c hab hbc hm_aic]
            have hadd : g₀ i c d + (g₀ i c d + g₀ a i d + g₀ a c i) + g₀ a i d + g₀ a i c =
                (g₀ i c d + g₀ a i d + g₀ a c i) + g₀ i c d + g₀ a i d + g₀ a i c := by abel
            rw [hadd]
            exact zmod2_cancel_3 _ _ _ _ _ _ rfl rfl (valSym_swap12 w₀ a i c).symm
          · have hcov : ∀ v : Fin (N + 1), v = i ∨ v = a ∨ v = b ∨ v = d := by
              intro v; by_contra hno; push Not at hno
              exact hmiss ⟨v, hno.1, hno.2.1, hno.2.2.1, hno.1, hno.2.2.2⟩
            have hm_abd := h_not_horn_of_miss hab (lt_trans hbc hcd) hcov
            have hm_bid := horn_mem_2_of_ne hbc hcd ⟨a, (lt_trans hab hbc).ne, hab.ne, (lt_trans hab hbc).ne, (lt_trans hab (lt_trans hbc hcd)).ne⟩
            have hm_aid := horn_mem_2_of_ne (lt_trans hab hbc) hcd ⟨b, hbc.ne, hab.ne.symm, hbc.ne, (lt_trans hbc hcd).ne⟩
            have hm_abi := horn_mem_2_of_ne hab hbc ⟨d, hcd.ne.symm, (lt_trans hab (lt_trans hbc hcd)).ne.symm, (lt_trans hbc hcd).ne.symm, hcd.ne.symm⟩
            dsimp [sum4]
            have ha : g a b d = g₀ i b d + g₀ a i d + g₀ a b i := by
              dsimp [g]; rw [valSym_of_lt w hab (lt_trans hbc hcd)]; dsimp [w]; rw [dif_neg hm_abd]
            rw [ha, h_eq_g₀ b i d hbc hcd hm_bid,
                h_eq_g₀ a i d (lt_trans hab hbc) hcd hm_aid,
                h_eq_g₀ a b i hab hbc hm_abi]
            have hadd : g₀ b i d + g₀ a i d + (g₀ i b d + g₀ a i d + g₀ a b i) + g₀ a b i =
                (g₀ i b d + g₀ a i d + g₀ a b i) + g₀ b i d + g₀ a i d + g₀ a b i := by abel
            rw [hadd]
            exact zmod2_cancel_3 _ _ _ _ _ _ (valSym_swap01 w₀ i b d) rfl rfl
          · have hcov : ∀ v : Fin (N + 1), v = i ∨ v = a ∨ v = b ∨ v = c := by
              intro v; by_contra hno; push Not at hno
              exact hmiss ⟨v, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2, hno.1⟩
            have hm_abc := h_not_horn_of_miss hab hbc hcov
            have hm_bci := horn_mem_2_of_ne hbc hcd ⟨a, (lt_trans hab (lt_trans hbc hcd)).ne, hab.ne, (lt_trans hab hbc).ne, (lt_trans hab (lt_trans hbc hcd)).ne⟩
            have hm_aci := horn_mem_2_of_ne (lt_trans hab hbc) hcd ⟨b, (lt_trans hbc hcd).ne, hab.ne.symm, hbc.ne, (lt_trans hbc hcd).ne⟩
            have hm_abi := horn_mem_2_of_ne hab (lt_trans hbc hcd) ⟨c, hcd.ne, (lt_trans hab hbc).ne.symm, hbc.ne.symm, hcd.ne⟩
            dsimp [sum4]
            have ha : g a b c = g₀ i b c + g₀ a i c + g₀ a b i := by
              dsimp [g]; rw [valSym_of_lt w hab hbc]; dsimp [w]; rw [dif_neg hm_abc]
            rw [ha, h_eq_g₀ b c i hbc hcd hm_bci,
                h_eq_g₀ a c i (lt_trans hab hbc) hcd hm_aci,
                h_eq_g₀ a b i hab (lt_trans hbc hcd) hm_abi]
            have hadd : g₀ b c i + g₀ a c i + g₀ a b i + (g₀ i b c + g₀ a i c + g₀ a b i) =
                (g₀ i b c + g₀ a i c + g₀ a b i) + g₀ b c i + g₀ a c i + g₀ a b i := by abel
            rw [hadd]
            refine zmod2_cancel_3 _ _ _ _ _ _ ?_ (valSym_swap12 w₀ a i c) rfl
            dsimp [g₀]; exact (valSym_swap12 w₀ b i c).trans (valSym_swap01 w₀ i b c)
        · push Not at hi_mem
          rcases hi_mem with ⟨hia, hib, hic, hid⟩
          have h1 := h_sum4_any_miss i b c d ⟨a, hia.symm, hia.symm, hab.ne, (lt_trans hab hbc).ne, (lt_trans hab (lt_trans hbc hcd)).ne⟩
          have h2 := h_sum4_any_miss a i c d ⟨b, hib.symm, hab.ne.symm, hib.symm, hbc.ne, (lt_trans hbc hcd).ne⟩
          have h3 := h_sum4_any_miss a b i d ⟨c, hic.symm, (lt_trans hab hbc).ne.symm, hbc.ne.symm, hic.symm, hcd.ne⟩
          have h4 := h_sum4_any_miss a b c i ⟨d, hid.symm, (lt_trans hab (lt_trans hbc hcd)).ne.symm, (lt_trans hbc hcd).ne.symm, hcd.ne.symm, hid.symm⟩
          have hsum : sum4 g i b c d + sum4 g a i c d + sum4 g a b i d + sum4 g a b c i = 0 := by
            rw [h1, h2, h3, h4]; rfl
          dsimp [sum4] at hsum ⊢
          dsimp only [g] at hsum ⊢
          have hsw1 : valSym w b i d = valSym w i b d := valSym_swap01 w i b d
          have hsw2 : valSym w b c i = valSym w i b c :=
            (valSym_swap12 w b i c).trans (valSym_swap01 w i b c)
          have hsw3 : valSym w a c i = valSym w a i c := valSym_swap12 w a i c
          rw [hsw1, hsw2, hsw3] at hsum
          exact zmod2_cancel_4 _ _ _ _ _ _ _ _ _ _ hsum
    exact
      { val := g
        deg := fun a b c h => valSym_deg w h
        closed := fun a b c d => sum4_zero_of_lt_hyp w h_closed_lt a b c d }

theorem K2_quasicategory : K2.Quasicategory := by
  refine SSet.Quasicategory.mk fun n i σ₀ _ _ => ?_
  refine ⟨SSet.yonedaEquiv.symm (K2_horn_fill σ₀), ?_⟩
  ext m x
  apply Cocycle2.eq_of_lt
  intro p q r hpq hqr
  let f := SSet.stdSimplex.asOrderHom x.1
  change (σ₀.app m x).val p q r = (K2_horn_fill σ₀).val (f p) (f q) (f r)
  by_cases heq : f p = f q ∨ f q = f r
  · rw [Cocycle2.horn_zero_of_eq σ₀ x hpq.le hqr.le heq]
    rcases heq with hpq' | hqr'
    · exact ((K2_horn_fill σ₀).deg _ _ _ (Or.inl hpq')).symm
    · exact ((K2_horn_fill σ₀).deg _ _ _ (Or.inr (Or.inl hqr'))).symm
  · push Not at heq
    have hfpq : f p < f q := lt_of_le_of_ne (f.monotone hpq.le) heq.1
    have hfqr : f q < f r := lt_of_le_of_ne (f.monotone hqr.le) heq.2
    cases n with
    | zero =>
      exfalso
      apply x.2
      rw [Set.eq_univ_iff_forall]
      intro v
      have hv : v = f p ∨ v = f q ∨ v = f r := by
        simp only [Fin.lt_def] at hfpq hfqr
        simp only [Fin.ext_iff]
        omega
      rcases hv with rfl | rfl | rfl
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inl ⟨q, rfl⟩
      · exact Or.inl ⟨r, rfl⟩
    | succ k =>
      let g : ⦋2⦌ ⟶ m.unop := mk2Hom p q r hpq.le hqr.le
      have hx : ((SSet.horn (k + 1 + 2) i).toSSet.map g.op x).1 = hornSimp2 (f p) (f q) (f r) hfpq hfqr := by
        apply stdSimplex_ext
        intro t
        change SSet.stdSimplex.asOrderHom (Δ[k + 1 + 2].map g.op x.1) t = _
        rw [stdSimplex_asOrderHom_map]
        dsimp [hornSimp2]
        rw [stdSimplex_asOrderHom_objEquiv_symm]
        fin_cases t <;> rfl
      have hmem : hornSimp2 (f p) (f q) (f r) hfpq hfqr ∈ (SSet.horn (k + 1 + 2) i).obj (Opposite.op ⦋2⦌) := by
        rw [← hx]
        exact ((SSet.horn (k + 1 + 2) i).toSSet.map g.op x).2
      have hnat := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply σ₀ g.op x)
      have hxg : (SSet.horn (k + 1 + 2) i).toSSet.map g.op x =
          ⟨hornSimp2 (f p) (f q) (f r) hfpq hfqr, hmem⟩ := Subtype.ext hx
      rw [hxg] at hnat
      dsimp [K2, g, mk2Hom] at hnat
      dsimp [K2_horn_fill]
      rw [valSym_of_lt _ hfpq hfqr, dif_pos hmem]
      exact hnat.symm

theorem truncation_nerveAdjunction_unit (X : SSet.{0}) :
    (SSet.truncation 2).map (nerveAdjunction.unit.app X) =
      SSet.Truncated.nerve₂Adj.unit.app ((SSet.truncation 2).obj X) := by
  have hunit : nerveAdjunction.unit.app X ≫ Nerve.cosk₂Iso.hom.app (hoFunctor.obj X) =
      (SSet.coskAdj 2).unit.app X ≫
        (SSet.Truncated.cosk 2).map (SSet.Truncated.nerve₂Adj.unit.app ((SSet.truncation 2).obj X)) := by
    dsimp [nerveAdjunction, Adjunction.ofNatIsoRight, Adjunction.comp]
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.rightUnitor_inv_app,
      Category.comp_id, Category.id_comp, Category.assoc]
    erw [Nerve.cosk₂Iso.inv_hom_id_app]
    exact Category.comp_id _
  have hcosk : Nerve.cosk₂Iso.hom.app (hoFunctor.obj X) =
      (SSet.coskAdj 2).unit.app (nerveFunctor.obj (hoFunctor.obj X)) := rfl
  erw [hcosk] at hunit
  have hmap := congrArg (SSet.truncation 2).map hunit
  have h1 : (SSet.truncation 2).map (nerveAdjunction.unit.app X ≫
        (SSet.coskAdj 2).unit.app (nerveFunctor.obj (hoFunctor.obj X))) ≫
      (SSet.coskAdj 2).counit.app ((SSet.truncation 2).obj (nerveFunctor.obj (hoFunctor.obj X))) =
      (SSet.truncation 2).map (nerveAdjunction.unit.app X) := by
    erw [Functor.map_comp, Category.assoc,
      (SSet.coskAdj 2).left_triangle_components (nerveFunctor.obj (hoFunctor.obj X))]
    exact Category.comp_id _
  have h2 : (SSet.truncation 2).map ((SSet.coskAdj 2).unit.app X ≫
        (SSet.Truncated.cosk 2).map (SSet.Truncated.nerve₂Adj.unit.app ((SSet.truncation 2).obj X))) ≫
      (SSet.coskAdj 2).counit.app ((SSet.truncation 2).obj (nerveFunctor.obj (hoFunctor.obj X))) =
      SSet.Truncated.nerve₂Adj.unit.app ((SSet.truncation 2).obj X) := by
    erw [Functor.map_comp, Category.assoc]
    have hnat := (SSet.coskAdj 2).counit.naturality
      (SSet.Truncated.nerve₂Adj.unit.app ((SSet.truncation 2).obj X))
    erw [hnat, ← Category.assoc, (SSet.coskAdj 2).left_triangle_components X, Category.id_comp]
    rfl
  erw [← h1, hmap, h2]

lemma nerveAdjunction_unit_app_zero (X : SSet.{0}) (x : X.obj (Opposite.op ⦋0⦌)) :
    ((nerveAdjunction.unit.app X).app (Opposite.op ⦋0⦌) x).obj 0 =
      SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj X) x := by
  have h := congr_arg
    (fun (η : (SSet.truncation 2).obj X ⟶ (SSet.truncation 2).obj (nerveFunctor.obj (hoFunctor.obj X))) =>
      (η.app (Opposite.op ⟨⦋0⦌, by decide⟩) x).obj 0)
    (truncation_nerveAdjunction_unit X)
  change ((nerveAdjunction.unit.app X).app (Opposite.op ⦋0⦌) x).obj 0 = _ at h
  rw [h]
  rfl

lemma nerveAdjunction_unit_zero_inj (X : SSet.{0}) (x y : X.obj (Opposite.op ⦋0⦌))
    (h : (nerveAdjunction.unit.app X).app (Opposite.op ⦋0⦌) x =
         (nerveAdjunction.unit.app X).app (Opposite.op ⦋0⦌) y) : x = y := by
  have h0 := congr_arg (fun c => c.obj 0) h
  rw [nerveAdjunction_unit_app_zero, nerveAdjunction_unit_app_zero] at h0
  exact congr_arg (fun c : SSet.Truncated.HomotopyCategory ((SSet.truncation 2).obj X) => c.as.as) h0

lemma yonedaEquiv_symm_map {B : SSet.{0}} {a b : SimplexCategory} (f : a ⟶ b)
    (y : B.obj (Opposite.op b)) :
    SSet.yonedaEquiv.symm (B.map f.op y) = SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm y := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change _ = (SSet.yonedaEquiv.symm y).app (Opposite.op a)
      ((SSet.stdSimplex.map f).app (Opposite.op a) (SSet.stdSimplex.objEquiv.symm (𝟙 a)))
  have hpt : (SSet.stdSimplex.map f).app (Opposite.op a) (SSet.stdSimplex.objEquiv.symm (𝟙 a)) =
      (SSet.stdSimplex.obj b).map f.op (SSet.stdSimplex.objEquiv.symm (𝟙 b)) := by
    cases a; cases b
    apply stdSimplex_ext
    intro t
    rfl
  rw [hpt, sset_nat_apply]
  change B.map f.op y = B.map f.op (SSet.yonedaEquiv (SSet.yonedaEquiv.symm y))
  rw [Equiv.apply_symm_apply]

lemma whiskerLeft_stdSimplex_app {A : SSet.{0}} {a b : SimplexCategory} (f : a ⟶ b)
    (t : SimplexCategoryᵒᵖ) (p : (A ⊗ SSet.stdSimplex.obj a).obj t) :
    (A ◁ SSet.stdSimplex.map f).app t p =
      (p.1, SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2 ≫ f)) := by
  apply Prod.ext
  · simp
  · apply stdSimplex_ext
    intro k
    rfl

lemma swapProd_app {A B : SSet.{0}} {t : SimplexCategoryᵒᵖ} (p : (A ⊗ B).obj t) :
    (OMA.S_mo_260884.swapProd A B).app t p = (p.2, p.1) := by
  have h1 := CategoryTheory.ConcreteCategory.congr_hom
    (NatTrans.congr_app (CartesianMonoidalCategory.lift_fst
      (SemiCartesianMonoidalCategory.snd A B) (SemiCartesianMonoidalCategory.fst A B)) t) p
  have h2 := CategoryTheory.ConcreteCategory.congr_hom
    (NatTrans.congr_app (CartesianMonoidalCategory.lift_snd
      (SemiCartesianMonoidalCategory.snd A B) (SemiCartesianMonoidalCategory.fst A B)) t) p
  apply Prod.ext
  · exact h1
  · exact h2

def zeroK2 (S : SSet.{0}) : S ⟶ K2 where
  app m := TypeCat.ofHom fun _ => (0 : Cocycle2 m.unop.len)
  naturality {m n} f := by ext x; apply Cocycle2.ext; rfl

def coboundaryHom (A B : ℕ)
    (v : (Fin (A + 1) × Fin (B + 1)) → (Fin (A + 1) × Fin (B + 1)) → ZMod 2)
    (hv_diag : ∀ p, v p p = 0) (hv_symm : ∀ p q, v q p = v p q) :
    Δ[A] ⊗ Δ[B] ⟶ K2 where
  app m := TypeCat.ofHom fun p =>
    let pt : Fin (m.unop.len + 1) → Fin (A + 1) × Fin (B + 1) :=
      fun t => (SSet.stdSimplex.asOrderHom p.1 t, SSet.stdSimplex.asOrderHom p.2 t)
    { val := fun i j k => v (pt j) (pt k) + v (pt i) (pt k) + v (pt i) (pt j)
      deg := fun i j k h => by
        rcases h with rfl | rfl | rfl
        · rw [hv_diag (pt i), add_zero]; exact Cocycle2.add_self_zero _
        · rw [hv_diag (pt j), zero_add]; exact Cocycle2.add_self_zero _
        · rw [hv_diag (pt i), hv_symm (pt j) (pt i)]
          have hre : v (pt j) (pt i) + 0 + v (pt j) (pt i) = v (pt j) (pt i) + v (pt j) (pt i) := by abel
          rw [hre]; exact Cocycle2.add_self_zero _
      closed := fun i j k l => by
        have hre : (v (pt k) (pt l) + v (pt j) (pt l) + v (pt j) (pt k)) +
            (v (pt k) (pt l) + v (pt i) (pt l) + v (pt i) (pt k)) +
            (v (pt j) (pt l) + v (pt i) (pt l) + v (pt i) (pt j)) +
            (v (pt j) (pt k) + v (pt i) (pt k) + v (pt i) (pt j)) =
            (v (pt k) (pt l) + v (pt k) (pt l)) + (v (pt j) (pt l) + v (pt j) (pt l)) +
            (v (pt j) (pt k) + v (pt j) (pt k)) + (v (pt i) (pt l) + v (pt i) (pt l)) +
            (v (pt i) (pt k) + v (pt i) (pt k)) + (v (pt i) (pt j) + v (pt i) (pt j)) := by abel
        rw [hre]
        simp only [Cocycle2.add_self_zero, add_zero] }
  naturality {m n} f := by ext p; apply Cocycle2.ext; rfl

lemma nat_cocycle_zero_of_factor1 {S : SSet.{0}} (h : S ⟶ K2) {m : SimplexCategoryᵒᵖ}
    (s : S.obj m) (s₁ : S.obj (Opposite.op ⦋1⦌)) (g : ⦋2⦌ ⟶ m.unop) (φ : ⦋2⦌ ⟶ ⦋1⦌)
    (hcompat : S.map g.op s = S.map φ.op s₁) {p q r : Fin (m.unop.len + 1)}
    (hp : g 0 = p) (hq : g 1 = q) (hr : g 2 = r) :
    (h.app m s).val p q r = 0 := by
  have hn1 := sset_nat_apply h g.op s
  have hn2 := sset_nat_apply h φ.op s₁
  let z1 : Cocycle2 1 := h.app (Opposite.op ⦋1⦌) s₁
  have h1 : z1 = 0 := Subsingleton.elim _ _
  have hcomp : K2.map g.op (h.app m s) = K2.map φ.op z1 := by
    rw [← hn1, hcompat, hn2]
  have hval := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) hcomp
  rw [h1] at hval
  change (h.app m s).val (g 0) (g 1) (g 2) = 0 at hval
  rw [hp, hq, hr] at hval
  exact hval

lemma prod10_cocycle_subsingleton : Subsingleton (Δ[1] ⊗ Δ[0] ⟶ K2) := by
  refine ⟨fun h₁ h₂ => ?_⟩
  ext m x
  apply Cocycle2.eq_of_lt
  intro p q r hpq hqr
  let a := SSet.stdSimplex.asOrderHom x.1
  have heq : a p = a q ∨ a q = a r := by
    have ha : a p ≤ a q ∧ a q ≤ a r := ⟨a.monotone hpq.le, a.monotone hqr.le⟩
    simp only [Fin.le_def] at ha
    simp only [Fin.ext_iff]
    omega
  let g : ⦋2⦌ ⟶ m.unop := mk2Hom p q r hpq.le hqr.le
  let s₁ : (Δ[1] ⊗ Δ[0]).obj (Opposite.op ⦋1⦌) :=
    (SSet.stdSimplex.objEquiv.symm (mk1Hom (a p) (a r) (a.monotone (le_trans hpq.le hqr.le))),
     SSet.stdSimplex.objEquiv.symm (mk1Hom 0 0 le_rfl))
  let φ : ⦋2⦌ ⟶ ⦋1⦌ := if a p = a q then
    mk2Hom 0 0 1 (by decide) (by decide)
  else
    mk2Hom 0 1 1 (by decide) (by decide)
  have hcompat : (Δ[1] ⊗ Δ[0]).map g.op x = (Δ[1] ⊗ Δ[0]).map φ.op s₁ := by
    apply Prod.ext
    · apply stdSimplex_ext; intro t
      change SSet.stdSimplex.asOrderHom (Δ[1].map g.op x.1) t =
        SSet.stdSimplex.asOrderHom (Δ[1].map φ.op s₁.1) t
      rw [stdSimplex_asOrderHom_map, stdSimplex_asOrderHom_map]
      fin_cases t <;> dsimp [φ, s₁, g, mk2Hom, mk1Hom, a]
      · split_ifs <;> rfl
      · split_ifs with hapq
        · exact hapq.symm
        · exact heq.resolve_left hapq
      · split_ifs <;> rfl
    · apply stdSimplex_ext; intro t
      exact Subsingleton.elim (α := Fin 1) _ _
  change (h₁.app m x).val p q r = (h₂.app m x).val p q r
  rw [nat_cocycle_zero_of_factor1 h₁ x s₁ g φ hcompat (p := p) (q := q) (r := r) rfl rfl rfl,
      nat_cocycle_zero_of_factor1 h₂ x s₁ g φ hcompat (p := p) (q := q) (r := r) rfl rfl rfl]

def p11A : (Δ[1] ⊗ Δ[1]).obj (Opposite.op ⦋2⦌) :=
  (SSet.stdSimplex.objEquiv.symm (mk2Hom 0 0 1 (by decide) (by decide)),
   SSet.stdSimplex.objEquiv.symm (mk2Hom 0 1 1 (by decide) (by decide)))

def p11B : (Δ[1] ⊗ Δ[1]).obj (Opposite.op ⦋2⦌) :=
  (SSet.stdSimplex.objEquiv.symm (mk2Hom 0 1 1 (by decide) (by decide)),
   SSet.stdSimplex.objEquiv.symm (mk2Hom 0 0 1 (by decide) (by decide)))

lemma prod11_cocycle_ext {h₁ h₂ : Δ[1] ⊗ Δ[1] ⟶ K2}
    (hA : (h₁.app (Opposite.op ⦋2⦌) p11A).val 0 1 2 =
          (h₂.app (Opposite.op ⦋2⦌) p11A).val 0 1 2)
    (hB : (h₁.app (Opposite.op ⦋2⦌) p11B).val 0 1 2 =
          (h₂.app (Opposite.op ⦋2⦌) p11B).val 0 1 2) : h₁ = h₂ := by
  ext m x
  apply Cocycle2.eq_of_lt
  intro p q r hpq hqr
  let a := SSet.stdSimplex.asOrderHom x.1
  let b := SSet.stdSimplex.asOrderHom x.2
  let g : ⦋2⦌ ⟶ m.unop := mk2Hom p q r hpq.le hqr.le
  by_cases heq : (a p = a q ∧ b p = b q) ∨ (a q = a r ∧ b q = b r)
  · let s₁ : (Δ[1] ⊗ Δ[1]).obj (Opposite.op ⦋1⦌) :=
      (SSet.stdSimplex.objEquiv.symm (mk1Hom (a p) (a r) (a.monotone (le_trans hpq.le hqr.le))),
       SSet.stdSimplex.objEquiv.symm (mk1Hom (b p) (b r) (b.monotone (le_trans hpq.le hqr.le))))
    let φ : ⦋2⦌ ⟶ ⦋1⦌ := if a p = a q ∧ b p = b q then
      mk2Hom 0 0 1 (by decide) (by decide)
    else
      mk2Hom 0 1 1 (by decide) (by decide)
    have hcompat : (Δ[1] ⊗ Δ[1]).map g.op x = (Δ[1] ⊗ Δ[1]).map φ.op s₁ := by
      apply Prod.ext
      · apply stdSimplex_ext; intro t
        change SSet.stdSimplex.asOrderHom (Δ[1].map g.op x.1) t =
          SSet.stdSimplex.asOrderHom (Δ[1].map φ.op s₁.1) t
        rw [stdSimplex_asOrderHom_map, stdSimplex_asOrderHom_map]
        fin_cases t <;> dsimp [φ, s₁, g, mk2Hom, mk1Hom, a]
        · split_ifs <;> rfl
        · split_ifs with he
          · exact he.1.symm
          · exact (heq.resolve_left he).1
        · split_ifs <;> rfl
      · apply stdSimplex_ext; intro t
        change SSet.stdSimplex.asOrderHom (Δ[1].map g.op x.2) t =
          SSet.stdSimplex.asOrderHom (Δ[1].map φ.op s₁.2) t
        rw [stdSimplex_asOrderHom_map, stdSimplex_asOrderHom_map]
        fin_cases t <;> dsimp [φ, s₁, g, mk2Hom, mk1Hom, b]
        · split_ifs <;> rfl
        · split_ifs with he
          · exact he.2.symm
          · exact (heq.resolve_left he).2
        · split_ifs <;> rfl
    change (h₁.app m x).val p q r = (h₂.app m x).val p q r
    rw [nat_cocycle_zero_of_factor1 h₁ x s₁ g φ hcompat (p := p) (q := q) (r := r) rfl rfl rfl,
        nat_cocycle_zero_of_factor1 h₂ x s₁ g φ hcompat (p := p) (q := q) (r := r) rfl rfl rfl]
  · have ha : a p ≤ a q ∧ a q ≤ a r := ⟨a.monotone hpq.le, a.monotone hqr.le⟩
    have hb : b p ≤ b q ∧ b q ≤ b r := ⟨b.monotone hpq.le, b.monotone hqr.le⟩
    have hcases : (a p = 0 ∧ a q = 0 ∧ a r = 1 ∧ b p = 0 ∧ b q = 1 ∧ b r = 1) ∨
        (a p = 0 ∧ a q = 1 ∧ a r = 1 ∧ b p = 0 ∧ b q = 0 ∧ b r = 1) := by
      have h0 : ((0 : Fin 2) : ℕ) = 0 := rfl
      have h1 : ((1 : Fin 2) : ℕ) = 1 := rfl
      simp only [Fin.le_def, Fin.ext_iff, h0, h1] at ha hb heq ⊢
      have := (a p).isLt; have := (a q).isLt; have := (a r).isLt
      have := (b p).isLt; have := (b q).isLt; have := (b r).isLt
      omega
    rcases hcases with ⟨hap, haq, har, hbp, hbq, hbr⟩ | ⟨hap, haq, har, hbp, hbq, hbr⟩
    · have hcompat : (Δ[1] ⊗ Δ[1]).map g.op x = p11A := by
        apply Prod.ext
        · apply stdSimplex_ext; intro t
          change SSet.stdSimplex.asOrderHom (Δ[1].map g.op x.1) t = _
          rw [stdSimplex_asOrderHom_map]
          fin_cases t
          · exact hap
          · exact haq
          · exact har
        · apply stdSimplex_ext; intro t
          change SSet.stdSimplex.asOrderHom (Δ[1].map g.op x.2) t = _
          rw [stdSimplex_asOrderHom_map]
          fin_cases t
          · exact hbp
          · exact hbq
          · exact hbr
      have hn1 := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply h₁ g.op x)
      have hn2 := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply h₂ g.op x)
      rw [hcompat] at hn1 hn2
      change _ = (h₁.app m x).val p q r at hn1
      change _ = (h₂.app m x).val p q r at hn2
      erw [← hn1, ← hn2, hA]
    · have hcompat : (Δ[1] ⊗ Δ[1]).map g.op x = p11B := by
        apply Prod.ext
        · apply stdSimplex_ext; intro t
          change SSet.stdSimplex.asOrderHom (Δ[1].map g.op x.1) t = _
          rw [stdSimplex_asOrderHom_map]
          fin_cases t
          · exact hap
          · exact haq
          · exact har
        · apply stdSimplex_ext; intro t
          change SSet.stdSimplex.asOrderHom (Δ[1].map g.op x.2) t = _
          rw [stdSimplex_asOrderHom_map]
          fin_cases t
          · exact hbp
          · exact hbq
          · exact hbr
      have hn1 := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply h₁ g.op x)
      have hn2 := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply h₂ g.op x)
      rw [hcompat] at hn1 hn2
      change _ = (h₁.app m x).val p q r at hn1
      change _ = (h₂.app m x).val p q r at hn2
      erw [← hn1, ← hn2, hB]

lemma sset_uncurry_inj {A B C : SSet.{0}} {f g : A ⟶ (ihom B).obj C}
    (h : MonoidalClosed.uncurry f = MonoidalClosed.uncurry g) : f = g := by
  have h' := congr_arg MonoidalClosed.curry h
  rwa [MonoidalClosed.curry_uncurry, MonoidalClosed.curry_uncurry] at h'

lemma X1_obj_0_subsingleton : Subsingleton (((ihom (Δ[1] : SSet.{0})).obj K2).obj (Opposite.op ⦋0⦌)) := by
  refine ⟨fun x y => ?_⟩
  have h : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x) =
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm y) := prod10_cocycle_subsingleton.allEq _ _
  exact SSet.yonedaEquiv.symm.injective (sset_uncurry_inj h)

lemma X1_edge_id_eq_zero (x₀ : ((ihom (Δ[1] : SSet.{0})).obj K2).obj (Opposite.op ⦋0⦌)) :
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      ((SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj ((ihom (Δ[1] : SSet.{0})).obj K2)) x₀).edge)) =
      zeroK2 (Δ[1] ⊗ Δ[1]) := by
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      (((ihom (Δ[1] : SSet.{0})).obj K2).map (SimplexCategory.σ 0).op x₀)) = zeroK2 (Δ[1] ⊗ Δ[1])
  rw [yonedaEquiv_symm_map, MonoidalClosed.uncurry_natural_left]
  have hz : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x₀) = zeroK2 (Δ[1] ⊗ Δ[0]) :=
    prod10_cocycle_subsingleton.allEq _ _
  rw [hz]
  ext m p
  apply Cocycle2.ext
  rfl

lemma X1_hom_eq_eqToHom {a b : hoFunctor.obj ((ihom (Δ[1] : SSet.{0})).obj K2)} (f : a ⟶ b)
    (hab : a = b) : f = eqToHom hab := by
  let X₁ : SSet.{0} := (ihom (Δ[1] : SSet.{0})).obj K2
  let V₁ := (SSet.truncation 2).obj X₁
  have edge_eq : ∀ {x₀ x₁ : SSet.OneTruncation₂ V₁} (e : SSet.Truncated.Edge x₀ x₁)
      (hx : x₀ = x₁),
      SSet.Truncated.HomotopyCategory.homMk e =
        eqToHom (congrArg SSet.Truncated.HomotopyCategory.mk hx) := by
    intro x₀ x₁ e hx
    subst hx
    change SSet.Truncated.HomotopyCategory.homMk e = 𝟙 _
    let e' : Δ[1] ⊗ Δ[1] ⟶ K2 := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)
    let cA : ZMod 2 := (e'.app (Opposite.op ⦋2⦌) p11A).val 0 1 2
    let cB : ZMod 2 := (e'.app (Opposite.op ⦋2⦌) p11B).val 0 1 2
    let v_e : (Fin 2 × Fin 3) → (Fin 2 × Fin 3) → ZMod 2 := fun p q =>
      if (p = (0, 0) ∧ q = (0, 1)) ∨ (p = (0, 1) ∧ q = (0, 0)) then cA
      else if (p = (1, 0) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (1, 0)) then cB
      else 0
    have hv_diag : ∀ p, v_e p p = 0 := fun p => by
      dsimp [v_e]; split_ifs with h1 h2
      · exfalso; rcases h1 with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h
      · exfalso; rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h
      · rfl
    have hv_symm : ∀ p q, v_e q p = v_e p q := fun p q => by
      dsimp [v_e]; split_ifs <;> first | rfl | tauto
    let σ' : Δ[1] ⊗ Δ[2] ⟶ K2 := coboundaryHom 1 2 v_e hv_diag hv_symm
    let σ : V₁.obj (Opposite.op ⟨⦋2⦌, by decide⟩) :=
      SSet.yonedaEquiv (MonoidalClosed.curry σ')
    have hd2 : (V₁.map (SimplexCategory.Truncated.δ₂ 2 (by decide) (by decide)).op) σ = e.edge := by
      change X₁.map (SimplexCategory.δ 2).op (SSet.yonedaEquiv (MonoidalClosed.curry σ')) = e.edge
      apply SSet.yonedaEquiv.symm.injective
      apply sset_uncurry_inj
      rw [yonedaEquiv_symm_map, MonoidalClosed.uncurry_natural_left, Equiv.symm_apply_apply]
      change (Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 2)) ≫ σ' = e'
      apply prod11_cocycle_ext
      · change ((σ'.app (Opposite.op ⦋2⦌)) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 2)).app _ p11A)).val 0 1 2 = cA
        rw [whiskerLeft_stdSimplex_app]
        change v_e (0, 1) (1, 1) + v_e (0, 0) (1, 1) + v_e (0, 0) (0, 1) = cA
        simp [v_e]
      · change ((σ'.app (Opposite.op ⦋2⦌)) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 2)).app _ p11B)).val 0 1 2 = cB
        rw [whiskerLeft_stdSimplex_app]
        change v_e (1, 0) (1, 1) + v_e (0, 0) (1, 1) + v_e (0, 0) (1, 0) = cB
        simp [v_e]
    have hd0 : (V₁.map (SimplexCategory.Truncated.δ₂ 0 (by decide) (by decide)).op) σ =
        (SSet.Truncated.Edge.id x₀).edge := by
      change X₁.map (SimplexCategory.δ 0).op (SSet.yonedaEquiv (MonoidalClosed.curry σ')) = _
      apply SSet.yonedaEquiv.symm.injective
      apply sset_uncurry_inj
      rw [yonedaEquiv_symm_map, MonoidalClosed.uncurry_natural_left, Equiv.symm_apply_apply,
          X1_edge_id_eq_zero x₀]
      apply prod11_cocycle_ext
      · change ((σ'.app (Opposite.op ⦋2⦌)) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)).app _ p11A)).val 0 1 2 = 0
        rw [whiskerLeft_stdSimplex_app]
        change v_e (0, 2) (1, 2) + v_e (0, 1) (1, 2) + v_e (0, 1) (0, 2) = 0
        simp [v_e]
      · change ((σ'.app (Opposite.op ⦋2⦌)) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)).app _ p11B)).val 0 1 2 = 0
        rw [whiskerLeft_stdSimplex_app]
        change v_e (1, 1) (1, 2) + v_e (0, 1) (1, 2) + v_e (0, 1) (1, 1) = 0
        simp [v_e]
    have hd1 : (V₁.map (SimplexCategory.Truncated.δ₂ 1 (by decide) (by decide)).op) σ =
        (SSet.Truncated.Edge.id x₀).edge := by
      change X₁.map (SimplexCategory.δ 1).op (SSet.yonedaEquiv (MonoidalClosed.curry σ')) = _
      apply SSet.yonedaEquiv.symm.injective
      apply sset_uncurry_inj
      rw [yonedaEquiv_symm_map, MonoidalClosed.uncurry_natural_left, Equiv.symm_apply_apply,
          X1_edge_id_eq_zero x₀]
      apply prod11_cocycle_ext
      · change ((σ'.app (Opposite.op ⦋2⦌)) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)).app _ p11A)).val 0 1 2 = 0
        rw [whiskerLeft_stdSimplex_app]
        change v_e (0, 2) (1, 2) + v_e (0, 0) (1, 2) + v_e (0, 0) (0, 2) = 0
        simp [v_e]
      · change ((σ'.app (Opposite.op ⦋2⦌)) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)).app _ p11B)).val 0 1 2 = 0
        rw [whiskerLeft_stdSimplex_app]
        change v_e (1, 0) (1, 2) + v_e (0, 0) (1, 2) + v_e (0, 0) (1, 0) = 0
        simp [v_e]
    have hcomp : e.CompStruct (SSet.Truncated.Edge.id x₀) (SSet.Truncated.Edge.id x₀) :=
      ⟨σ, hd2, hd0, hd1⟩
    have hsound := CategoryTheory.Quotient.sound (SSet.OneTruncation₂.HoRel₂ V₁)
      (SSet.OneTruncation₂.HoRel₂.of_compStruct hcomp)
    let F := CategoryTheory.Cat.FreeRefl.quotientFunctor (SSet.OneTruncation₂ V₁)
    let Q := CategoryTheory.Quotient.functor (SSet.OneTruncation₂.HoRel₂ V₁)
    have hstep1 : F.map (Quiver.Hom.toPath e ≫ Quiver.Hom.toPath (SSet.Truncated.Edge.id x₀)) =
        F.map (Quiver.Hom.toPath e) ≫ F.map (Quiver.Hom.toPath (SSet.Truncated.Edge.id x₀)) :=
      F.map_comp (X := x₀) (Y := x₀) (Z := x₀)
        (Quiver.Hom.toPath e) (Quiver.Hom.toPath (SSet.Truncated.Edge.id x₀))
    have hstep2 : Q.map (F.map (Quiver.Hom.toPath e) ≫
          F.map (Quiver.Hom.toPath (SSet.Truncated.Edge.id x₀))) =
        Q.map (F.map (Quiver.Hom.toPath e)) ≫
          Q.map (F.map (Quiver.Hom.toPath (SSet.Truncated.Edge.id x₀))) :=
      Q.map_comp (F.map (Quiver.Hom.toPath e))
        (F.map (Quiver.Hom.toPath (SSet.Truncated.Edge.id x₀)))
    erw [hstep1, hstep2] at hsound
    change SSet.Truncated.HomotopyCategory.homMk e ≫
        SSet.Truncated.HomotopyCategory.homMk (SSet.Truncated.Edge.id x₀) =
      SSet.Truncated.HomotopyCategory.homMk (SSet.Truncated.Edge.id x₀) at hsound
    erw [SSet.Truncated.HomotopyCategory.homMk_id, Category.comp_id] at hsound
    exact hsound
  induction f using Quot.ind with
  | _ g =>
    induction g using Quot.ind with
    | _ p =>
      have hp : ∀ {u v : SSet.OneTruncation₂ V₁} (q : Quiver.Path u v) (huv : u = v),
          (SSet.Truncated.HomotopyCategory.quotientFunctor V₁).map
            ((CategoryTheory.Cat.FreeRefl.quotientFunctor (SSet.OneTruncation₂ V₁)).map q) =
            eqToHom (congrArg SSet.Truncated.HomotopyCategory.mk huv) := by
        intro u v q
        induction q with
        | nil =>
          intro _
          let F := CategoryTheory.Cat.FreeRefl.quotientFunctor (SSet.OneTruncation₂ V₁)
          let Q := SSet.Truncated.HomotopyCategory.quotientFunctor V₁
          have hnil : F.map Quiver.Path.nil = 𝟙 (F.obj u) := F.map_id u
          have hqid : Q.map (𝟙 (F.obj u)) = 𝟙 (Q.obj (F.obj u)) := Q.map_id (F.obj u)
          have hgoal : Q.map (F.map Quiver.Path.nil) = 𝟙 (Q.obj (F.obj u)) := by
            rw [hnil, hqid]
          change Q.map (F.map Quiver.Path.nil) = _
          rw [hgoal]
          simp only [eqToHom_refl]
          rfl
        | @cons b c q e ih =>
          intro huc
          have hub : u = b := X1_obj_0_subsingleton.allEq u b
          have hbc : b = c := X1_obj_0_subsingleton.allEq b c
          let F := CategoryTheory.Cat.FreeRefl.quotientFunctor (SSet.OneTruncation₂ V₁)
          have hcomp : F.map (q.cons e) = F.map q ≫ F.map (Quiver.Hom.toPath e) :=
            F.map_comp (X := u) (Y := b) (Z := c) q (Quiver.Hom.toPath e)
          change (SSet.Truncated.HomotopyCategory.quotientFunctor V₁).map (F.map (q.cons e)) = _
          rw [hcomp, Functor.map_comp, ih hub]
          have he := edge_eq e hbc
          change eqToHom _ ≫ SSet.Truncated.HomotopyCategory.homMk e = eqToHom _
          rw [he]
          erw [eqToHom_trans]
      exact hp p (congrArg (fun x : SSet.Truncated.HomotopyCategory V₁ => x.as.as) hab)

lemma partialArrows_K2_1_subsingleton :
    Subsingleton ((OMA.S_mo_260884.partialArrows K2).obj (Opposite.op ⦋1⦌)) := by
  refine ⟨fun u v => ?_⟩
  have hobj : ∀ a b : hoFunctor.obj ((ihom (Δ[1] : SSet.{0})).obj K2), a = b := by
    intro a b
    cases a; cases b
    rename_i a b
    cases a; cases b
    congr 2
    exact X1_obj_0_subsingleton.allEq _ _
  apply CategoryTheory.ComposableArrows.ext (fun i => hobj (u.obj i) (v.obj i))
  intro i hi
  have h1 := X1_hom_eq_eqToHom (u.map' i (i + 1) (by omega) hi)
    (hobj (u.obj ⟨i, by omega⟩) (u.obj ⟨i + 1, by omega⟩))
  have h2 := X1_hom_eq_eqToHom (v.map' i (i + 1) (by omega) hi)
    (hobj (v.obj ⟨i, by omega⟩) (v.obj ⟨i + 1, by omega⟩))
  rw [h1, h2, eqToHom_trans, eqToHom_trans]

def beta0_prime : Δ[1] ⊗ Δ[2] ⟶ K2 :=
  coboundaryHom 1 2
    (fun p q => if (p = (1, 1) ∧ q = (1, 2)) ∨ (p = (1, 2) ∧ q = (1, 1)) then 1 else 0)
    (fun p => by split_ifs with h; exfalso; rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h; rfl)
    (fun p q => by split_ifs <;> first | rfl | tauto)

noncomputable def beta0_s : ((ihom (Δ[1] : SSet.{0})).obj K2).obj (Opposite.op ⦋2⦌) :=
  SSet.yonedaEquiv (MonoidalClosed.curry beta0_prime)

noncomputable def alpha0 : (OMA.S_mo_260884.partialArrows K2).obj (Opposite.op ⦋2⦌) :=
  (OMA.S_mo_260884.comparison K2).app (Opposite.op ⦋2⦌) beta0_s

noncomputable def zeroSimplex (m : SimplexCategoryᵒᵖ) :
    ((ihom (Δ[1] : SSet.{0})).obj K2).obj m :=
  SSet.yonedaEquiv (MonoidalClosed.curry (zeroK2 (Δ[1] ⊗ SSet.stdSimplex.obj m.unop)))

noncomputable def alphaZero (m : SimplexCategoryᵒᵖ) :
    (OMA.S_mo_260884.partialArrows K2).obj m :=
  (OMA.S_mo_260884.comparison K2).app m (zeroSimplex m)

lemma alphaZero_nat {m n : SimplexCategoryᵒᵖ} (k : m ⟶ n) :
    (OMA.S_mo_260884.partialArrows K2).map k (alphaZero m) = alphaZero n := by
  have hnat := sset_nat_apply (OMA.S_mo_260884.comparison K2) k (zeroSimplex m)
  change (OMA.S_mo_260884.partialArrows K2).map k
      ((OMA.S_mo_260884.comparison K2).app m (zeroSimplex m)) =
    (OMA.S_mo_260884.comparison K2).app n (zeroSimplex n)
  erw [← hnat]
  congr 1

def factorFace3 {m : SimplexCategoryᵒᵖ} (s : (∂Δ[3]).toSSet.obj m)
    (h3 : (3 : Fin 4) ∉ Set.range ⇑(SSet.stdSimplex.asOrderHom s.1)) : m.unop ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun t => ⟨(SSet.stdSimplex.asOrderHom s.1 t).val, by
    have hlt := (SSet.stdSimplex.asOrderHom s.1 t).isLt
    have hne : (SSet.stdSimplex.asOrderHom s.1 t).val ≠ 3 := fun e => h3 ⟨t, Fin.ext e⟩
    change _ < 3
    omega⟩, fun a b hab => (SSet.stdSimplex.asOrderHom s.1).monotone hab⟩

lemma factorFace_missing_j {n : SimplexCategoryᵒᵖ} (g : n.unop ⟶ ⦋2⦌) (j : Fin 3)
    (hj : j ∉ Set.range ⇑g) : ∃ ψ : n.unop ⟶ ⦋1⦌, ψ ≫ SimplexCategory.δ j = g := by
  fin_cases j
  · refine ⟨SimplexCategory.Hom.mk ⟨fun t => ⟨(g t).val - 1, by
      have hlt : (g t).val < 3 := (g t).isLt
      have hne : (g t).val ≠ 0 := fun e => hj ⟨t, Fin.ext e⟩
      change (g t).val - 1 < 2
      omega⟩, fun a b hab => by
      have hm : (g.toOrderHom a).val ≤ (g.toOrderHom b).val := g.toOrderHom.monotone hab
      change (g.toOrderHom a).val - 1 ≤ (g.toOrderHom b).val - 1
      omega⟩, ?_⟩
    ext t
    have hlt : (g.toOrderHom t).val < 3 := (g.toOrderHom t).isLt
    have hne : (g.toOrderHom t).val ≠ 0 := fun e => hj ⟨t, Fin.ext e⟩
    have hs : ↑(Fin.succAbove (0 : Fin 3) ⟨(g.toOrderHom t).val - 1, by
        change (g.toOrderHom t).val - 1 < 2; omega⟩) = (g.toOrderHom t).val := by
      simp only [Fin.succAbove, Fin.lt_def]
      split_ifs <;> simp_all <;> omega
    exact hs
  · refine ⟨SimplexCategory.Hom.mk ⟨fun t => if g.toOrderHom t = 0 then 0 else 1, fun a b hab => by
      dsimp only
      have hm : (g.toOrderHom a).val ≤ (g.toOrderHom b).val := g.toOrderHom.monotone hab
      by_cases ha : g.toOrderHom a = 0 <;> by_cases hb : g.toOrderHom b = 0
      · simp [ha, hb]
      · simp [ha, hb]
      · exfalso; apply ha; apply Fin.ext
        have : (g.toOrderHom b).val = 0 := congr_arg Fin.val hb
        omega
      · simp [ha, hb]⟩, ?_⟩
    ext t
    have hne : (g.toOrderHom t).val ≠ 1 := fun e => hj ⟨t, Fin.ext e⟩
    change ↑(Fin.succAbove 1 (if g.toOrderHom t = 0 then 0 else 1)) = (g.toOrderHom t).val
    simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega
  · refine ⟨SimplexCategory.Hom.mk ⟨fun t => ⟨(g t).val, by
      have hlt : (g t).val < 3 := (g t).isLt
      have hne : (g t).val ≠ 2 := fun e => hj ⟨t, Fin.ext e⟩
      change (g t).val < 2
      omega⟩, fun a b hab => by
      have hm := g.toOrderHom.monotone hab
      simp only [Fin.le_def] at hm ⊢
      exact hm⟩, ?_⟩
    ext t
    have hlt : (g.toOrderHom t).val < 3 := (g.toOrderHom t).isLt
    have hne : (g.toOrderHom t).val ≠ 2 := fun e => hj ⟨t, Fin.ext e⟩
    have hs : ↑(Fin.succAbove (2 : Fin 3) ⟨(g.toOrderHom t).val, by omega⟩) =
        (g.toOrderHom t).val := by
      simp only [Fin.succAbove, Fin.lt_def]
      split_ifs <;> simp_all <;> omega
    exact hs

noncomputable def alphaCounterFun (m : SimplexCategoryᵒᵖ) (s : (∂Δ[3]).toSSet.obj m) :
    (OMA.S_mo_260884.partialArrows K2).obj m :=
  if h3 : (3 : Fin 4) ∉ Set.range ⇑(SSet.stdSimplex.asOrderHom s.1) then
    (OMA.S_mo_260884.partialArrows K2).map (factorFace3 s h3).op alpha0
  else
    alphaZero m

noncomputable def alphaCounter : (∂Δ[3]).toSSet ⟶ OMA.S_mo_260884.partialArrows K2 where
  app m := TypeCat.ofHom (alphaCounterFun m)
  naturality {m n} k := by
    ext s
    change alphaCounterFun n ((∂Δ[3]).toSSet.map k s) =
      (OMA.S_mo_260884.partialArrows K2).map k (alphaCounterFun m s)
    unfold alphaCounterFun
    by_cases h3ks : (3 : Fin 4) ∉ Set.range ⇑(SSet.stdSimplex.asOrderHom ((∂Δ[3]).toSSet.map k s).1)
    · by_cases h3s : (3 : Fin 4) ∉ Set.range ⇑(SSet.stdSimplex.asOrderHom s.1)
      · rw [dif_pos h3ks, dif_pos h3s]
        have hfac : factorFace3 ((∂Δ[3]).toSSet.map k s) h3ks = k.unop ≫ factorFace3 s h3s := by
          ext t; rfl
        rw [hfac, op_comp, Functor.map_comp]
        rfl
      · rw [dif_pos h3ks, dif_neg h3s]
        have h3 : (3 : Fin 4) ∈ Set.range ⇑(SSet.stdSimplex.asOrderHom s.1) := not_not.mp h3s
        have hns : ¬ Function.Surjective ⇑(SSet.stdSimplex.asOrderHom s.1) := s.2
        simp only [Function.Surjective, not_forall] at hns
        rcases hns with ⟨j, hj⟩
        have hne3 : j.val ≠ 3 := fun e =>
          hj (by rcases h3 with ⟨t, ht⟩; exact ⟨t, Fin.ext (by simp [ht, e])⟩)
        let j' : Fin 3 := ⟨j.val, by have := j.isLt; change j.val < 3; omega⟩
        have hj' : j' ∉ Set.range ⇑(factorFace3 ((∂Δ[3]).toSSet.map k s) h3ks) := by
          rintro ⟨t, ht⟩
          apply hj
          refine ⟨k.unop t, ?_⟩
          apply Fin.ext
          have h1 : (factorFace3 ((∂Δ[3]).toSSet.map k s) h3ks t).val =
              (SSet.stdSimplex.asOrderHom s.1 (k.unop t)).val :=
            congr_arg Fin.val (stdSimplex_asOrderHom_map k s.1 t)
          rw [← h1]
          exact congr_arg Fin.val ht
        rcases factorFace_missing_j (factorFace3 ((∂Δ[3]).toSSet.map k s) h3ks) j' hj' with ⟨ψ, hψ⟩
        rw [← hψ, op_comp, Functor.map_comp]
        change (OMA.S_mo_260884.partialArrows K2).map ψ.op
            ((OMA.S_mo_260884.partialArrows K2).map (SimplexCategory.δ j').op alpha0) = _
        have hsub : (OMA.S_mo_260884.partialArrows K2).map (SimplexCategory.δ j').op alpha0 =
            alphaZero (Opposite.op ⦋1⦌) := partialArrows_K2_1_subsingleton.allEq _ _
        rw [hsub, alphaZero_nat ψ.op, alphaZero_nat k]
    · by_cases h3s : (3 : Fin 4) ∉ Set.range ⇑(SSet.stdSimplex.asOrderHom s.1)
      · exfalso
        rcases not_not.mp h3ks with ⟨t, ht⟩
        exact h3s ⟨k.unop t, ht⟩
      · rw [dif_neg h3ks, dif_neg h3s, alphaZero_nat k]

def const1In1 (m : SimplexCategoryᵒᵖ) (v : Fin 2) : Δ[1].obj m :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun _ => v, fun _ _ _ => le_rfl⟩)

def const0In0 (m : SimplexCategoryᵒᵖ) : Δ[0].obj m :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩)

def idSimplex (n : ℕ) : (SSet.stdSimplex.obj ⦋n⦌).obj (Opposite.op ⦋n⦌) :=
  SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)

lemma comparison_K2_slices_eq (x y : ((ihom (Δ[1] : SSet.{0})).obj K2).obj (Opposite.op ⦋2⦌))
    (h : (OMA.S_mo_260884.comparison K2).app (Opposite.op ⦋2⦌) x =
         (OMA.S_mo_260884.comparison K2).app (Opposite.op ⦋2⦌) y) :
    ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)).app (Opposite.op ⦋2⦌)
        (const1In1 (Opposite.op ⦋2⦌) 0, idSimplex 2)).val 0 1 2 =
      ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm y)).app (Opposite.op ⦋2⦌)
        (const1In1 (Opposite.op ⦋2⦌) 0, idSimplex 2)).val 0 1 2 ∧
    ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)).app (Opposite.op ⦋2⦌)
        (const1In1 (Opposite.op ⦋2⦌) 1, idSimplex 2)).val 0 1 2 =
      ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm y)).app (Opposite.op ⦋2⦌)
        (const1In1 (Opposite.op ⦋2⦌) 1, idSimplex 2)).val 0 1 2 := by
  let X₂ := (ihom (SSet.stdSimplex.obj ⦋2⦌)).obj K2
  let ex := SSet.yonedaEquiv (MonoidalClosed.curry
    (OMA.S_mo_260884.swapProd (SSet.stdSimplex.obj ⦋2⦌) Δ[1] ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)))
  let ey := SSet.yonedaEquiv (MonoidalClosed.curry
    (OMA.S_mo_260884.swapProd (SSet.stdSimplex.obj ⦋2⦌) Δ[1] ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm y)))
  have hslice : ∀ (k : Fin 2),
      (X₂.map (SimplexCategory.δ k).op ex) = (X₂.map (SimplexCategory.δ k).op ey) := by
    intro k
    have hn := congr_arg ((nerveFunctor.obj (hoFunctor.obj X₂)).map (SimplexCategory.δ k).op) h
    change (nerveFunctor.obj (hoFunctor.obj X₂)).map (SimplexCategory.δ k).op
        ((nerveAdjunction.unit.app X₂).app (Opposite.op ⦋1⦌) ex) =
      (nerveFunctor.obj (hoFunctor.obj X₂)).map (SimplexCategory.δ k).op
        ((nerveAdjunction.unit.app X₂).app (Opposite.op ⦋1⦌) ey) at hn
    erw [← sset_nat_apply (nerveAdjunction.unit.app X₂) (SimplexCategory.δ k).op ex,
        ← sset_nat_apply (nerveAdjunction.unit.app X₂) (SimplexCategory.δ k).op ey] at hn
    exact nerveAdjunction_unit_zero_inj X₂ _ _ hn
  have hpt : ∀ (k : Fin 2) (v : Fin 2) (hv : SimplexCategory.δ k 0 = v),
      ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)).app (Opposite.op ⦋2⦌)
          (const1In1 (Opposite.op ⦋2⦌) v, idSimplex 2)).val 0 1 2 =
        ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm y)).app (Opposite.op ⦋2⦌)
          (const1In1 (Opposite.op ⦋2⦌) v, idSimplex 2)).val 0 1 2 := by
    intro k v hv
    have hs := congr_arg (fun z => (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm z)).app
      (Opposite.op ⦋2⦌) (idSimplex 2, const0In0 (Opposite.op ⦋2⦌))) (hslice k)
    rw [yonedaEquiv_symm_map (SimplexCategory.δ k), yonedaEquiv_symm_map (SimplexCategory.δ k),
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left] at hs
    dsimp [ex, ey] at hs
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry] at hs
    have harg : ((SSet.stdSimplex.obj ⦋2⦌ ◁ SSet.stdSimplex.map (SimplexCategory.δ k)) ≫
        OMA.S_mo_260884.swapProd (SSet.stdSimplex.obj ⦋2⦌) Δ[1]).app (Opposite.op ⦋2⦌)
          (idSimplex 2, const0In0 (Opposite.op ⦋2⦌)) =
        (const1In1 (Opposite.op ⦋2⦌) v, idSimplex 2) := by
      change (OMA.S_mo_260884.swapProd (SSet.stdSimplex.obj ⦋2⦌) Δ[1]).app _
          ((SSet.stdSimplex.obj ⦋2⦌ ◁ SSet.stdSimplex.map (SimplexCategory.δ k)).app _
            (idSimplex 2, const0In0 (Opposite.op ⦋2⦌))) = _
      erw [whiskerLeft_stdSimplex_app, swapProd_app]
      apply Prod.ext
      · apply stdSimplex_ext; intro t
        rw [stdSimplex_asOrderHom_objEquiv_symm]
        exact hv
      · rfl
    change ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)).app (Opposite.op ⦋2⦌))
        (((SSet.stdSimplex.obj ⦋2⦌ ◁ SSet.stdSimplex.map (SimplexCategory.δ k)) ≫
          OMA.S_mo_260884.swapProd (SSet.stdSimplex.obj ⦋2⦌) Δ[1]).app (Opposite.op ⦋2⦌)
          (idSimplex 2, const0In0 (Opposite.op ⦋2⦌))) =
      ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm y)).app (Opposite.op ⦋2⦌))
        (((SSet.stdSimplex.obj ⦋2⦌ ◁ SSet.stdSimplex.map (SimplexCategory.δ k)) ≫
          OMA.S_mo_260884.swapProd (SSet.stdSimplex.obj ⦋2⦌) Δ[1]).app (Opposite.op ⦋2⦌)
          (idSimplex 2, const0In0 (Opposite.op ⦋2⦌))) at hs
    rw [harg] at hs
    exact congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) hs
  exact ⟨hpt 1 0 rfl, hpt 0 1 rfl⟩

lemma boundary_ι_app_2 (m : Fin 4) :
    ((SSet.boundary.ι m).app (Opposite.op ⦋2⦌) (idSimplex 2)).1 =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ m) := by
  have h := CategoryTheory.ConcreteCategory.congr_hom
    (NatTrans.congr_app (SSet.boundary.ι_ι m) (Opposite.op ⦋2⦌)) (idSimplex 2)
  change ((SSet.boundary.ι m).app (Opposite.op ⦋2⦌) (idSimplex 2)).1 = _ at h
  rw [h]
  apply stdSimplex_ext
  intro t
  rfl

/-- Counterexample refuting the existence of global lifts of partial arrows into
`Δ[1] ⟹ R` for quasicategories `R`, using `R = K(ℤ/2ℤ, 2)` and `Q = ∂Δ[3]`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260884.main) := by
  intro hmain
  haveI : K2.Quasicategory := K2_quasicategory
  rcases hmain (∂Δ[3]).toSSet K2 alphaCounter with ⟨α', hα⟩
  let x_face : Fin 4 → ((ihom (Δ[1] : SSet.{0})).obj K2).obj (Opposite.op ⦋2⦌) :=
    fun m => α'.app (Opposite.op ⦋2⦌) ((SSet.boundary.ι m).app (Opposite.op ⦋2⦌) (idSimplex 2))
  let γ : Fin 4 → (Δ[1] ⊗ Δ[2] ⟶ K2) :=
    fun m => MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (x_face m))
  have hslice_012 : ∀ m : Fin 4, m ≠ 3 →
      ((γ m).app (Opposite.op ⦋2⦌) (const1In1 (Opposite.op ⦋2⦌) 0, idSimplex 2)).val 0 1 2 = 0 ∧
      ((γ m).app (Opposite.op ⦋2⦌) (const1In1 (Opposite.op ⦋2⦌) 1, idSimplex 2)).val 0 1 2 = 0 := by
    intro m hm3
    have hcmp := CategoryTheory.ConcreteCategory.congr_hom
      (NatTrans.congr_app hα (Opposite.op ⦋2⦌)) ((SSet.boundary.ι m).app (Opposite.op ⦋2⦌) (idSimplex 2))
    change (OMA.S_mo_260884.comparison K2).app (Opposite.op ⦋2⦌) (x_face m) =
      alphaCounter.app (Opposite.op ⦋2⦌) ((SSet.boundary.ι m).app (Opposite.op ⦋2⦌) (idSimplex 2)) at hcmp
    have hin : ¬ ((3 : Fin 4) ∉ Set.range ⇑(SSet.stdSimplex.asOrderHom
        ((SSet.boundary.ι m).app (Opposite.op ⦋2⦌) (idSimplex 2)).1)) := by
      push Not
      rw [boundary_ι_app_2 m]
      have hne3 : 3 ≠ m := hm3.symm
      rcases Fin.exists_succAbove_eq hne3 with ⟨t, ht⟩
      exact ⟨t, ht⟩
    change (OMA.S_mo_260884.comparison K2).app (Opposite.op ⦋2⦌) (x_face m) =
      alphaCounterFun (Opposite.op ⦋2⦌) ((SSet.boundary.ι m).app (Opposite.op ⦋2⦌) (idSimplex 2)) at hcmp
    unfold alphaCounterFun at hcmp
    rw [dif_neg hin] at hcmp
    have hsl := comparison_K2_slices_eq (x_face m) (zeroSimplex (Opposite.op ⦋2⦌)) hcmp
    dsimp [zeroSimplex] at hsl
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry] at hsl
    exact hsl
  have hslice_3 :
      ((γ 3).app (Opposite.op ⦋2⦌) (const1In1 (Opposite.op ⦋2⦌) 0, idSimplex 2)).val 0 1 2 = 0 ∧
      ((γ 3).app (Opposite.op ⦋2⦌) (const1In1 (Opposite.op ⦋2⦌) 1, idSimplex 2)).val 0 1 2 = 1 := by
    have hcmp := CategoryTheory.ConcreteCategory.congr_hom
      (NatTrans.congr_app hα (Opposite.op ⦋2⦌)) ((SSet.boundary.ι 3).app (Opposite.op ⦋2⦌) (idSimplex 2))
    change (OMA.S_mo_260884.comparison K2).app (Opposite.op ⦋2⦌) (x_face 3) =
      alphaCounter.app (Opposite.op ⦋2⦌) ((SSet.boundary.ι 3).app (Opposite.op ⦋2⦌) (idSimplex 2)) at hcmp
    have hout : (3 : Fin 4) ∉ Set.range ⇑(SSet.stdSimplex.asOrderHom
        ((SSet.boundary.ι 3).app (Opposite.op ⦋2⦌) (idSimplex 2)).1) := by
      rintro ⟨t, ht⟩
      rw [boundary_ι_app_2 3] at ht
      change (SimplexCategory.δ 3) t = 3 at ht
      exact Fin.succAbove_ne 3 t ht
    change (OMA.S_mo_260884.comparison K2).app (Opposite.op ⦋2⦌) (x_face 3) =
      alphaCounterFun (Opposite.op ⦋2⦌) ((SSet.boundary.ι 3).app (Opposite.op ⦋2⦌) (idSimplex 2)) at hcmp
    unfold alphaCounterFun at hcmp
    rw [dif_pos hout] at hcmp
    have hfac : factorFace3 ((SSet.boundary.ι 3).app (Opposite.op ⦋2⦌) (idSimplex 2)) hout = 𝟙 ⦋2⦌ := by
      ext t
      have ht := congr_arg (fun s => (SSet.stdSimplex.asOrderHom.{0} s t).val) (boundary_ι_app_2 3)
      have h3t : ((SSet.stdSimplex.asOrderHom.{0} (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 3))) t).val = t.val := by
        rw [stdSimplex_asOrderHom_objEquiv_symm]
        change (Fin.succAbove (3 : Fin 4) t).val = t.val
        have := t.isLt
        simp [Fin.succAbove, Fin.lt_def]
      change (factorFace3 _ hout t).val = t.val
      exact ht.trans h3t
    rw [hfac, op_id] at hcmp
    have hid := CategoryTheory.ConcreteCategory.congr_hom
      ((OMA.S_mo_260884.partialArrows K2).map_id (Opposite.op ⦋2⦌)) alpha0
    erw [hid] at hcmp
    change (OMA.S_mo_260884.comparison K2).app (Opposite.op ⦋2⦌) (x_face 3) =
      (OMA.S_mo_260884.comparison K2).app (Opposite.op ⦋2⦌) beta0_s at hcmp
    have hsl := comparison_K2_slices_eq (x_face 3) beta0_s hcmp
    dsimp [beta0_s] at hsl
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry] at hsl
    have hc0 : ∀ t : Fin 3, SSet.stdSimplex.asOrderHom.{0} (const1In1 (Opposite.op ⦋2⦌) 0) t = 0 :=
      fun t => by rw [const1In1, stdSimplex_asOrderHom_objEquiv_symm]; rfl
    have hc1 : ∀ t : Fin 3, SSet.stdSimplex.asOrderHom.{0} (const1In1 (Opposite.op ⦋2⦌) 1) t = 1 :=
      fun t => by rw [const1In1, stdSimplex_asOrderHom_objEquiv_symm]; rfl
    have hi2 : ∀ t : Fin 3, SSet.stdSimplex.asOrderHom.{0} (idSimplex 2) t = t :=
      fun t => by rw [idSimplex, stdSimplex_asOrderHom_objEquiv_symm]; rfl
    have hb0 : (beta0_prime.app (Opposite.op ⦋2⦌)
        (const1In1 (Opposite.op ⦋2⦌) 0, idSimplex 2)).val 0 1 2 = 0 := by
      change (let pt : Fin 3 → Fin 2 × Fin 3 := fun t =>
          (SSet.stdSimplex.asOrderHom (const1In1 (Opposite.op ⦋2⦌) 0) t,
           SSet.stdSimplex.asOrderHom (idSimplex 2) t);
        let v : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ZMod 2 := fun p q =>
          if (p = (1, 1) ∧ q = (1, 2)) ∨ (p = (1, 2) ∧ q = (1, 1)) then 1 else 0;
        v (pt 1) (pt 2) + v (pt 0) (pt 2) + v (pt 0) (pt 1)) = 0
      dsimp only
      rw [hc0 0, hc0 1, hc0 2, hi2 0, hi2 1, hi2 2]
      decide
    have hb1 : (beta0_prime.app (Opposite.op ⦋2⦌)
        (const1In1 (Opposite.op ⦋2⦌) 1, idSimplex 2)).val 0 1 2 = 1 := by
      change (let pt : Fin 3 → Fin 2 × Fin 3 := fun t =>
          (SSet.stdSimplex.asOrderHom (const1In1 (Opposite.op ⦋2⦌) 1) t,
           SSet.stdSimplex.asOrderHom (idSimplex 2) t);
        let v : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ZMod 2 := fun p q =>
          if (p = (1, 1) ∧ q = (1, 2)) ∨ (p = (1, 2) ∧ q = (1, 1)) then 1 else 0;
        v (pt 1) (pt 2) + v (pt 0) (pt 2) + v (pt 0) (pt 1)) = 1
      dsimp only
      rw [hc1 0, hc1 1, hc1 2, hi2 0, hi2 1, hi2 2]
      decide
    erw [hb0, hb1] at hsl
    exact hsl
  let mkEdge : ∀ (u v : Fin 4), u ≤ v → (∂Δ[3]).toSSet.obj (Opposite.op ⦋1⦌) :=
    fun u v huv => ⟨SSet.stdSimplex.objEquiv.symm (mk1Hom u v huv), fun hsurj =>
      absurd (Fintype.card_le_of_surjective _ hsurj) (by decide)⟩
  let edgeVal : ∀ (u v : Fin 4), u ≤ v → ZMod 2 := fun u v huv =>
    let η := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (α'.app (Opposite.op ⦋1⦌) (mkEdge u v huv)))
    (η.app (Opposite.op ⦋2⦌) p11A).val 0 1 2 + (η.app (Opposite.op ⦋2⦌) p11B).val 0 1 2
  have edge_face : ∀ (m : Fin 4) (k : Fin 3) (u v : Fin 4) (huv : u ≤ v)
      (hm : SimplexCategory.δ k ≫ SimplexCategory.δ m = mk1Hom u v huv),
      ((γ m).app (Opposite.op ⦋2⦌) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ k)).app (Opposite.op ⦋2⦌) p11A)).val 0 1 2 +
        ((γ m).app (Opposite.op ⦋2⦌) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ k)).app (Opposite.op ⦋2⦌) p11B)).val 0 1 2 =
        edgeVal u v huv := by
    intro m k u v huv hm
    have hbd : (∂Δ[3]).toSSet.map (SimplexCategory.δ k).op ((SSet.boundary.ι m).app (Opposite.op ⦋2⦌) (idSimplex 2)) =
        mkEdge u v huv := by
      apply Subtype.ext
      change Δ[3].map (SimplexCategory.δ k).op ((SSet.boundary.ι m).app (Opposite.op ⦋2⦌) (idSimplex 2)).1 = _
      rw [boundary_ι_app_2 m]
      apply stdSimplex_ext
      intro t
      rw [stdSimplex_asOrderHom_map, stdSimplex_asOrderHom_objEquiv_symm, stdSimplex_asOrderHom_objEquiv_symm]
      exact congr_arg (fun (φ : ⦋1⦌ ⟶ ⦋3⦌) => φ t) hm
    have hnat := sset_nat_apply α' (SimplexCategory.δ k).op ((SSet.boundary.ι m).app (Opposite.op ⦋2⦌) (idSimplex 2))
    rw [hbd] at hnat
    have hη := congr_arg (fun z => MonoidalClosed.uncurry (SSet.yonedaEquiv.symm z)) hnat
    change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (α'.app (Opposite.op ⦋1⦌) (mkEdge u v huv))) =
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{0})).obj K2).map (SimplexCategory.δ k).op (x_face m))) at hη
    rw [yonedaEquiv_symm_map (SimplexCategory.δ k), MonoidalClosed.uncurry_natural_left] at hη
    have hA : ((γ m).app (Opposite.op ⦋2⦌)
          ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ k)).app (Opposite.op ⦋2⦌) p11A)).val 0 1 2 =
        ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (α'.app (Opposite.op ⦋1⦌) (mkEdge u v huv)))).app (Opposite.op ⦋2⦌) p11A).val 0 1 2 :=
      congr_arg (fun (f : Δ[1] ⊗ Δ[1] ⟶ K2) => (f.app (Opposite.op ⦋2⦌) p11A).val 0 1 2) hη.symm
    have hB : ((γ m).app (Opposite.op ⦋2⦌)
          ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ k)).app (Opposite.op ⦋2⦌) p11B)).val 0 1 2 =
        ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (α'.app (Opposite.op ⦋1⦌) (mkEdge u v huv)))).app (Opposite.op ⦋2⦌) p11B).val 0 1 2 :=
      congr_arg (fun (f : Δ[1] ⊗ Δ[1] ⟶ K2) => (f.app (Opposite.op ⦋2⦌) p11B).val 0 1 2) hη.symm
    exact congr (congrArg (· + ·) hA) hB
  let P1 : (Δ[1] ⊗ Δ[2]).obj (Opposite.op ⦋3⦌) :=
    (SSet.stdSimplex.objEquiv.symm (mk3Hom 0 0 0 1 (by decide) (by decide) (by decide)),
     SSet.stdSimplex.objEquiv.symm (mk3Hom 0 1 2 2 (by decide) (by decide) (by decide)))
  let P2 : (Δ[1] ⊗ Δ[2]).obj (Opposite.op ⦋3⦌) :=
    (SSet.stdSimplex.objEquiv.symm (mk3Hom 0 0 1 1 (by decide) (by decide) (by decide)),
     SSet.stdSimplex.objEquiv.symm (mk3Hom 0 1 1 2 (by decide) (by decide) (by decide)))
  let P3 : (Δ[1] ⊗ Δ[2]).obj (Opposite.op ⦋3⦌) :=
    (SSet.stdSimplex.objEquiv.symm (mk3Hom 0 1 1 1 (by decide) (by decide) (by decide)),
     SSet.stdSimplex.objEquiv.symm (mk3Hom 0 0 1 2 (by decide) (by decide) (by decide)))
  have prism_sum : ∀ m : Fin 4,
      ((γ m).app (Opposite.op ⦋2⦌) (const1In1 (Opposite.op ⦋2⦌) 0, idSimplex 2)).val 0 1 2 +
      ((γ m).app (Opposite.op ⦋2⦌) (const1In1 (Opposite.op ⦋2⦌) 1, idSimplex 2)).val 0 1 2 +
      (((γ m).app (Opposite.op ⦋2⦌) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 2)).app (Opposite.op ⦋2⦌) p11A)).val 0 1 2 +
       ((γ m).app (Opposite.op ⦋2⦌) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 2)).app (Opposite.op ⦋2⦌) p11B)).val 0 1 2) +
      (((γ m).app (Opposite.op ⦋2⦌) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)).app (Opposite.op ⦋2⦌) p11A)).val 0 1 2 +
       ((γ m).app (Opposite.op ⦋2⦌) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)).app (Opposite.op ⦋2⦌) p11B)).val 0 1 2) +
      (((γ m).app (Opposite.op ⦋2⦌) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)).app (Opposite.op ⦋2⦌) p11A)).val 0 1 2 +
       ((γ m).app (Opposite.op ⦋2⦌) ((Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)).app (Opposite.op ⦋2⦌) p11B)).val 0 1 2) = 0 := by
    intro m
    have hc1 := ((γ m).app (Opposite.op ⦋3⦌) P1).closed 0 1 2 3
    have hc2 := ((γ m).app (Opposite.op ⦋3⦌) P2).closed 0 1 2 3
    have hc3 := ((γ m).app (Opposite.op ⦋3⦌) P3).closed 0 1 2 3
    have hf : ∀ (P : (Δ[1] ⊗ Δ[2]).obj (Opposite.op ⦋3⦌)) (d : Fin 4)
        (Q : (Δ[1] ⊗ Δ[2]).obj (Opposite.op ⦋2⦌))
        (a b c : Fin 4)
        (hPQ : (Δ[1] ⊗ Δ[2]).map (SimplexCategory.δ d).op P = Q)
        (ha : Fin.succAbove d 0 = a) (hb : Fin.succAbove d 1 = b) (hc : Fin.succAbove d 2 = c),
        ((γ m).app (Opposite.op ⦋2⦌) Q).val 0 1 2 =
          ((γ m).app (Opposite.op ⦋3⦌) P).val a b c := by
      intro P d Q a b c hPQ ha hb hc
      have hn := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply (γ m) (SimplexCategory.δ d).op P)
      rw [hPQ] at hn
      change ((γ m).app (Opposite.op ⦋2⦌) Q).val 0 1 2 =
        ((γ m).app (Opposite.op ⦋3⦌) P).val (Fin.succAbove d 0) (Fin.succAbove d 1) (Fin.succAbove d 2) at hn
      rw [ha, hb, hc] at hn
      exact hn
    have hP10 : (Δ[1] ⊗ Δ[2]).map (SimplexCategory.δ 0).op P1 =
        (Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)).app (Opposite.op ⦋2⦌) p11A := by
      rw [whiskerLeft_stdSimplex_app]
      apply Prod.ext <;> apply stdSimplex_ext <;> intro t <;> fin_cases t <;> rfl
    have hP11 : (Δ[1] ⊗ Δ[2]).map (SimplexCategory.δ 1).op P1 =
        (Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)).app (Opposite.op ⦋2⦌) p11A := by
      rw [whiskerLeft_stdSimplex_app]
      apply Prod.ext <;> apply stdSimplex_ext <;> intro t <;> fin_cases t <;> rfl
    have hP13 : (Δ[1] ⊗ Δ[2]).map (SimplexCategory.δ 3).op P1 =
        (const1In1 (Opposite.op ⦋2⦌) 0, idSimplex 2) := by
      apply Prod.ext <;> apply stdSimplex_ext <;> intro t <;> fin_cases t <;> rfl
    have hP20 : (Δ[1] ⊗ Δ[2]).map (SimplexCategory.δ 0).op P2 =
        (Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)).app (Opposite.op ⦋2⦌) p11B := by
      rw [whiskerLeft_stdSimplex_app]
      apply Prod.ext <;> apply stdSimplex_ext <;> intro t <;> fin_cases t <;> rfl
    have hP23 : (Δ[1] ⊗ Δ[2]).map (SimplexCategory.δ 3).op P2 =
        (Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 2)).app (Opposite.op ⦋2⦌) p11A := by
      rw [whiskerLeft_stdSimplex_app]
      apply Prod.ext <;> apply stdSimplex_ext <;> intro t <;> fin_cases t <;> rfl
    have hP30 : (Δ[1] ⊗ Δ[2]).map (SimplexCategory.δ 0).op P3 =
        (const1In1 (Opposite.op ⦋2⦌) 1, idSimplex 2) := by
      apply Prod.ext <;> apply stdSimplex_ext <;> intro t <;> fin_cases t <;> rfl
    have hP32 : (Δ[1] ⊗ Δ[2]).map (SimplexCategory.δ 2).op P3 =
        (Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)).app (Opposite.op ⦋2⦌) p11B := by
      rw [whiskerLeft_stdSimplex_app]
      apply Prod.ext <;> apply stdSimplex_ext <;> intro t <;> fin_cases t <;> rfl
    have hP33 : (Δ[1] ⊗ Δ[2]).map (SimplexCategory.δ 3).op P3 =
        (Δ[1] ◁ SSet.stdSimplex.map (SimplexCategory.δ 2)).app (Opposite.op ⦋2⦌) p11B := by
      rw [whiskerLeft_stdSimplex_app]
      apply Prod.ext <;> apply stdSimplex_ext <;> intro t <;> fin_cases t <;> rfl
    have hdiag1 : (Δ[1] ⊗ Δ[2]).map (SimplexCategory.δ 2).op P1 =
        (Δ[1] ⊗ Δ[2]).map (SimplexCategory.δ 2).op P2 := by
      apply Prod.ext <;> apply stdSimplex_ext <;> intro t <;> fin_cases t <;> rfl
    have hdiag2 : (Δ[1] ⊗ Δ[2]).map (SimplexCategory.δ 1).op P2 =
        (Δ[1] ⊗ Δ[2]).map (SimplexCategory.δ 1).op P3 := by
      apply Prod.ext <;> apply stdSimplex_ext <;> intro t <;> fin_cases t <;> rfl
    have hd1 : ((γ m).app (Opposite.op ⦋3⦌) P1).val 0 1 3 = ((γ m).app (Opposite.op ⦋3⦌) P2).val 0 1 3 := by
      have hn1 := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply (γ m) (SimplexCategory.δ 2).op P1)
      have hn2 := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply (γ m) (SimplexCategory.δ 2).op P2)
      rw [hdiag1] at hn1
      exact hn1.symm.trans hn2
    have hd2 : ((γ m).app (Opposite.op ⦋3⦌) P2).val 0 2 3 = ((γ m).app (Opposite.op ⦋3⦌) P3).val 0 2 3 := by
      have hn1 := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply (γ m) (SimplexCategory.δ 1).op P2)
      have hn2 := congr_arg (fun z : Cocycle2 2 => z.val 0 1 2) (sset_nat_apply (γ m) (SimplexCategory.δ 1).op P3)
      rw [hdiag2] at hn1
      exact hn1.symm.trans hn2
    rw [hf P1 3 _ 0 1 2 hP13 rfl rfl rfl,
        hf P3 0 _ 1 2 3 hP30 rfl rfl rfl,
        hf P2 3 _ 0 1 2 hP23 rfl rfl rfl,
        hf P3 3 _ 0 1 2 hP33 rfl rfl rfl,
        hf P1 1 _ 0 2 3 hP11 rfl rfl rfl,
        hf P3 2 _ 0 1 3 hP32 rfl rfl rfl,
        hf P1 0 _ 1 2 3 hP10 rfl rfl rfl,
        hf P2 0 _ 1 2 3 hP20 rfl rfl rfl]
    dsimp only at hc1 hc2 hc3
    have hadd := congr (congrArg (· + ·) (congr (congrArg (· + ·) hc1) hc2)) hc3
    rw [add_zero, add_zero] at hadd
    rw [hd1, hd2] at hadd
    have hre : (((γ m).app (Opposite.op ⦋3⦌) P1).val 1 2 3 + ((γ m).app (Opposite.op ⦋3⦌) P1).val 0 2 3 +
          ((γ m).app (Opposite.op ⦋3⦌) P2).val 0 1 3 + ((γ m).app (Opposite.op ⦋3⦌) P1).val 0 1 2 +
          (((γ m).app (Opposite.op ⦋3⦌) P2).val 1 2 3 + ((γ m).app (Opposite.op ⦋3⦌) P3).val 0 2 3 +
          ((γ m).app (Opposite.op ⦋3⦌) P2).val 0 1 3 + ((γ m).app (Opposite.op ⦋3⦌) P2).val 0 1 2) +
          (((γ m).app (Opposite.op ⦋3⦌) P3).val 1 2 3 + ((γ m).app (Opposite.op ⦋3⦌) P3).val 0 2 3 +
          ((γ m).app (Opposite.op ⦋3⦌) P3).val 0 1 3 + ((γ m).app (Opposite.op ⦋3⦌) P3).val 0 1 2)) =
        (((γ m).app (Opposite.op ⦋3⦌) P1).val 0 1 2 + ((γ m).app (Opposite.op ⦋3⦌) P3).val 1 2 3 +
          (((γ m).app (Opposite.op ⦋3⦌) P2).val 0 1 2 + ((γ m).app (Opposite.op ⦋3⦌) P3).val 0 1 2) +
          (((γ m).app (Opposite.op ⦋3⦌) P1).val 0 2 3 + ((γ m).app (Opposite.op ⦋3⦌) P3).val 0 1 3) +
          (((γ m).app (Opposite.op ⦋3⦌) P1).val 1 2 3 + ((γ m).app (Opposite.op ⦋3⦌) P2).val 1 2 3)) +
          ((((γ m).app (Opposite.op ⦋3⦌) P2).val 0 1 3 + ((γ m).app (Opposite.op ⦋3⦌) P2).val 0 1 3) +
           (((γ m).app (Opposite.op ⦋3⦌) P3).val 0 2 3 + ((γ m).app (Opposite.op ⦋3⦌) P3).val 0 2 3)) := by
      abel
    rw [hre, Cocycle2.add_self_zero, Cocycle2.add_self_zero, add_zero, add_zero] at hadd
    exact hadd
  have hm0 := prism_sum 0
  have hm1 := prism_sum 1
  have hm2 := prism_sum 2
  have hm3 := prism_sum 3
  rw [(hslice_012 0 (by decide)).1, (hslice_012 0 (by decide)).2,
      edge_face 0 2 1 2 (by decide) (by ext t; fin_cases t <;> rfl),
      edge_face 0 1 1 3 (by decide) (by ext t; fin_cases t <;> rfl),
      edge_face 0 0 2 3 (by decide) (by ext t; fin_cases t <;> rfl)] at hm0
  rw [(hslice_012 1 (by decide)).1, (hslice_012 1 (by decide)).2,
      edge_face 1 2 0 2 (by decide) (by ext t; fin_cases t <;> rfl),
      edge_face 1 1 0 3 (by decide) (by ext t; fin_cases t <;> rfl),
      edge_face 1 0 2 3 (by decide) (by ext t; fin_cases t <;> rfl)] at hm1
  rw [(hslice_012 2 (by decide)).1, (hslice_012 2 (by decide)).2,
      edge_face 2 2 0 1 (by decide) (by ext t; fin_cases t <;> rfl),
      edge_face 2 1 0 3 (by decide) (by ext t; fin_cases t <;> rfl),
      edge_face 2 0 1 3 (by decide) (by ext t; fin_cases t <;> rfl)] at hm2
  rw [hslice_3.1, hslice_3.2,
      edge_face 3 2 0 1 (by decide) (by ext t; fin_cases t <;> rfl),
      edge_face 3 1 0 2 (by decide) (by ext t; fin_cases t <;> rfl),
      edge_face 3 0 1 2 (by decide) (by ext t; fin_cases t <;> rfl)] at hm3
  have htot : (0 + 0 + edgeVal 1 2 (by decide) + edgeVal 1 3 (by decide) + edgeVal 2 3 (by decide) +
      (0 + 0 + edgeVal 0 2 (by decide) + edgeVal 0 3 (by decide) + edgeVal 2 3 (by decide))) +
      ((0 + 0 + edgeVal 0 1 (by decide) + edgeVal 0 3 (by decide) + edgeVal 1 3 (by decide)) +
      (0 + 1 + edgeVal 0 1 (by decide) + edgeVal 0 2 (by decide) + edgeVal 1 2 (by decide))) = 0 := by
    rw [hm0, hm1, hm2, hm3]
    decide
  have hre : (0 + 0 + edgeVal 1 2 (by decide) + edgeVal 1 3 (by decide) + edgeVal 2 3 (by decide) +
      (0 + 0 + edgeVal 0 2 (by decide) + edgeVal 0 3 (by decide) + edgeVal 2 3 (by decide))) +
      ((0 + 0 + edgeVal 0 1 (by decide) + edgeVal 0 3 (by decide) + edgeVal 1 3 (by decide)) +
      (0 + 1 + edgeVal 0 1 (by decide) + edgeVal 0 2 (by decide) + edgeVal 1 2 (by decide))) =
      1 + ((edgeVal 0 1 (by decide) + edgeVal 0 1 (by decide)) +
           (edgeVal 0 2 (by decide) + edgeVal 0 2 (by decide)) +
           (edgeVal 0 3 (by decide) + edgeVal 0 3 (by decide)) +
           (edgeVal 1 2 (by decide) + edgeVal 1 2 (by decide)) +
           (edgeVal 1 3 (by decide) + edgeVal 1 3 (by decide)) +
           (edgeVal 2 3 (by decide) + edgeVal 2 3 (by decide))) := by
    abel
  rw [hre] at htot
  simp only [Cocycle2.add_self_zero, add_zero] at htot
  exact absurd htot (by decide)
