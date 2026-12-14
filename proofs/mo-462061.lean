import OMAStatements.S_mo_462061
import Mathlib

open CategoryTheory Limits

namespace OMA.Aux462

universe u

inductive Tm (G : Type u) : Type u
  | var : G → Tm G
  | bot : Tm G
  | top : Tm G
  | and : Tm G → Tm G → Tm G
  | or : Tm G → Tm G → Tm G
  | imp : Tm G → Tm G → Tm G

def Tm.eval {G : Type u} {H : Type*} [HeytingAlgebra H] (v : G → H) : Tm G → H
  | .var g => v g
  | .bot => ⊥
  | .top => ⊤
  | .and a b => Tm.eval v a ⊓ Tm.eval v b
  | .or a b => Tm.eval v a ⊔ Tm.eval v b
  | .imp a b => Tm.eval v a ⇨ Tm.eval v b

section
variable (A B : HeytAlg.{u})

def Idx : Type (u+1) := Σ H : HeytAlg.{u}, (A ⟶ H) × (B ⟶ H)

def ev (t : Tm (A ⊕ B)) : ∀ i : Idx A B, i.1 :=
  fun i => t.eval (Sum.elim (fun a => i.2.1 a) (fun b => i.2.2 b))

def Cop : Type u := Quotient (Setoid.ker (ev A B))

variable {A B}

def mk (t : Tm (A ⊕ B)) : Cop A B := Quotient.mk _ t

def E : Cop A B → ∀ i : Idx A B, i.1 := Quotient.lift (ev A B) (fun _ _ h => h)

theorem E_inj : Function.Injective (E (A := A) (B := B)) := by
  rintro ⟨a⟩ ⟨b⟩ h
  exact Quotient.sound h

theorem ev_and (a b : Tm (A ⊕ B)) : ev A B (.and a b) = ev A B a ⊓ ev A B b := rfl
theorem ev_or (a b : Tm (A ⊕ B)) : ev A B (.or a b) = ev A B a ⊔ ev A B b := rfl
theorem ev_imp (a b : Tm (A ⊕ B)) : ev A B (.imp a b) = ev A B a ⇨ ev A B b := rfl

instance (priority := 10) : Max (Cop A B) := ⟨Quotient.map₂ Tm.or (fun a a' ha b b' hb => by
  have ha' : ev A B a = ev A B a' := ha
  have hb' : ev A B b = ev A B b' := hb
  show ev A B (.or a b) = ev A B (.or a' b')
  rw [ev_or, ev_or, ha', hb'])⟩

instance (priority := 10) : Min (Cop A B) := ⟨Quotient.map₂ Tm.and (fun a a' ha b b' hb => by
  have ha' : ev A B a = ev A B a' := ha
  have hb' : ev A B b = ev A B b' := hb
  show ev A B (.and a b) = ev A B (.and a' b')
  rw [ev_and, ev_and, ha', hb'])⟩

instance (priority := 10) : HImp (Cop A B) := ⟨Quotient.map₂ Tm.imp (fun a a' ha b b' hb => by
  have ha' : ev A B a = ev A B a' := ha
  have hb' : ev A B b = ev A B b' := hb
  show ev A B (.imp a b) = ev A B (.imp a' b')
  rw [ev_imp, ev_imp, ha', hb'])⟩

instance (priority := 10) : Top (Cop A B) := ⟨mk .top⟩
instance (priority := 10) : Bot (Cop A B) := ⟨mk .bot⟩
instance (priority := 10) : Compl (Cop A B) := ⟨fun x => x ⇨ mk .bot⟩
instance (priority := 10) : LE (Cop A B) := ⟨fun x y => E x ≤ E y⟩
instance (priority := 10) : LT (Cop A B) := ⟨fun x y => E x < E y⟩

theorem E_sup (x y : Cop A B) : E (x ⊔ y) = E x ⊔ E y := by
  induction x using Quotient.ind; induction y using Quotient.ind; rfl
theorem E_inf (x y : Cop A B) : E (x ⊓ y) = E x ⊓ E y := by
  induction x using Quotient.ind; induction y using Quotient.ind; rfl
theorem E_himp (x y : Cop A B) : E (x ⇨ y) = E x ⇨ E y := by
  induction x using Quotient.ind; induction y using Quotient.ind; rfl
theorem E_top : E (⊤ : Cop A B) = ⊤ := rfl
theorem E_bot : E (⊥ : Cop A B) = ⊥ := rfl
theorem E_compl (x : Cop A B) : E xᶜ = (E x)ᶜ := by
  rw [← himp_bot]; exact E_himp x ⊥

instance : HeytingAlgebra (Cop A B) :=
  E_inj.heytingAlgebra E Iff.rfl Iff.rfl E_sup E_inf E_top E_bot E_compl E_himp

theorem mk_and (a b : Tm (A ⊕ B)) : mk (.and a b) = mk a ⊓ mk b := rfl
theorem mk_or (a b : Tm (A ⊕ B)) : mk (.or a b) = mk a ⊔ mk b := rfl
theorem mk_imp (a b : Tm (A ⊕ B)) : mk (.imp a b) = mk a ⇨ mk b := rfl
theorem mk_top : mk (.top : Tm (A ⊕ B)) = ⊤ := rfl
theorem mk_bot : mk (.bot : Tm (A ⊕ B)) = ⊥ := rfl

theorem mk_eq {s t : Tm (A ⊕ B)} (h : ev A B s = ev A B t) : mk s = mk t := Quotient.sound h

def inlH : HeytingHom A (Cop A B) where
  toFun a := mk (.var (Sum.inl a))
  map_sup' a b := by
    show mk _ = mk (Tm.or _ _); apply mk_eq; funext i; simp [ev, Tm.eval]
  map_inf' a b := by
    show mk _ = mk (Tm.and _ _); apply mk_eq; funext i; simp [ev, Tm.eval]
  map_bot' := by
    show mk _ = mk Tm.bot; apply mk_eq; funext i; simp [ev, Tm.eval]
  map_himp' a b := by
    show mk _ = mk (Tm.imp _ _); apply mk_eq; funext i; simp [ev, Tm.eval]

def inrH : HeytingHom B (Cop A B) where
  toFun a := mk (.var (Sum.inr a))
  map_sup' a b := by
    show mk _ = mk (Tm.or _ _); apply mk_eq; funext i; simp [ev, Tm.eval]
  map_inf' a b := by
    show mk _ = mk (Tm.and _ _); apply mk_eq; funext i; simp [ev, Tm.eval]
  map_bot' := by
    show mk _ = mk Tm.bot; apply mk_eq; funext i; simp [ev, Tm.eval]
  map_himp' a b := by
    show mk _ = mk (Tm.imp _ _); apply mk_eq; funext i; simp [ev, Tm.eval]

def pt {T : HeytAlg.{u}} (f : A ⟶ T) (g : B ⟶ T) : Idx A B := ⟨T, f, g⟩

def descH {T : HeytAlg.{u}} (f : A ⟶ T) (g : B ⟶ T) : HeytingHom (Cop A B) T where
  toFun x := E x (pt f g)
  map_sup' x y := congrFun (E_sup x y) (pt f g)
  map_inf' x y := congrFun (E_inf x y) (pt f g)
  map_bot' := rfl
  map_himp' x y := congrFun (E_himp x y) (pt f g)

theorem uniq_aux {T : HeytAlg.{u}} (f : A ⟶ T) (g : B ⟶ T) (φ : HeytingHom (Cop A B) T)
    (h1 : ∀ a, φ (mk (.var (Sum.inl a))) = f a) (h2 : ∀ b, φ (mk (.var (Sum.inr b))) = g b) :
    ∀ t, φ (mk t) = ev A B t (pt f g) := by
  intro t
  induction t with
  | var v =>
    cases v with
    | inl a => exact h1 a
    | inr b => exact h2 b
  | bot => exact map_bot φ
  | top => exact map_top φ
  | and a b iha ihb =>
    have e : φ (mk (.and a b)) = φ (mk a) ⊓ φ (mk b) := φ.map_inf' (mk a) (mk b)
    rw [e, iha, ihb]; rfl
  | or a b iha ihb =>
    have e : φ (mk (.or a b)) = φ (mk a) ⊔ φ (mk b) := φ.map_sup' (mk a) (mk b)
    rw [e, iha, ihb]; rfl
  | imp a b iha ihb =>
    have e : φ (mk (.imp a b)) = φ (mk a) ⇨ φ (mk b) := φ.map_himp' (mk a) (mk b)
    rw [e, iha, ihb]; rfl

def cof : BinaryCofan A B :=
  BinaryCofan.mk (P := HeytAlg.of (Cop A B)) (HeytAlg.ofHom inlH) (HeytAlg.ofHom inrH)

def cofIsColimit : IsColimit (cof (A := A) (B := B)) :=
  BinaryCofan.IsColimit.mk _ (fun f g => HeytAlg.ofHom (descH f g))
    (fun f g => by ext a; rfl) (fun f g => by ext a; rfl)
    (fun {T} f g m h1 h2 => by
      ext x
      induction x using Quotient.ind with
      | _ t =>
        exact uniq_aux f g m.hom (fun a => by rw [← h1]; rfl) (fun b => by rw [← h2]; rfl) t)

end

instance germHA (β : Type*) [HeytingAlgebra β] :
    HeytingAlgebra (Filter.Germ (Filter.atTop : Filter ℕ) β) where
  __ := (inferInstance : DistribLattice (Filter.Germ (Filter.atTop : Filter ℕ) β))
  __ := (inferInstance : BoundedOrder (Filter.Germ (Filter.atTop : Filter ℕ) β))
  himp := Filter.Germ.map₂ (· ⇨ ·)
  le_himp_iff a b c := by
    refine Filter.Germ.inductionOn₃ a b c (fun f g h => ?_)
    show Filter.EventuallyLE _ f (fun x => g x ⇨ h x) ↔ Filter.EventuallyLE _ (fun x => f x ⊓ g x) h
    simp only [Filter.EventuallyLE, le_himp_iff]
  compl := Filter.Germ.map (·ᶜ)
  himp_bot a := by
    refine Filter.Germ.inductionOn a (fun f => ?_)
    show Filter.Germ.ofFun (fun x => f x ⇨ ⊥) = Filter.Germ.ofFun (fun x => (f x)ᶜ)
    congr 1; funext x; exact himp_bot _

structure RN : Type u where
  val : ℕ

instance : LE RN.{u} := ⟨fun x y => x.val = y.val ∨ x.val + 2 ≤ y.val⟩

theorem rn_le {x y : RN.{u}} : x ≤ y ↔ x.val = y.val ∨ x.val + 2 ≤ y.val := Iff.rfl

def L (n : ℕ) : LowerSet RN.{u} :=
  ⟨{w | w.val < n}, fun a b hab hb => by
    simp only [Set.mem_setOf_eq] at hb ⊢; rcases rn_le.1 hab with h | h <;> omega⟩

def M (n : ℕ) : LowerSet RN.{u} :=
  ⟨{w | w.val ≠ n ∧ w.val < n + 2}, fun a b hab hb => by
    simp only [Set.mem_setOf_eq] at hb ⊢; rcases rn_le.1 hab with h | h <;> omega⟩

theorem mem_L {n : ℕ} {w : RN.{u}} : w ∈ L n ↔ w.val < n := Iff.rfl
theorem mem_M {n : ℕ} {w : RN.{u}} : w ∈ M n ↔ w.val ≠ n ∧ w.val < n + 2 := Iff.rfl

theorem himp_eq_of {H : Type*} [HeytingAlgebra H] {a b c : H} (h : ∀ d, d ≤ c ↔ d ⊓ a ≤ b) :
    a ⇨ b = c :=
  le_antisymm ((h _).2 himp_inf_le) (le_himp_iff.2 ((h c).1 le_rfl))

theorem LM (n : ℕ) : L.{u} (n + 1) ⇨ L n = M n := by
  apply himp_eq_of
  intro D
  constructor
  · intro hD w hw
    have h1 := hD hw.1
    have h2 := hw.2
    rw [SetLike.mem_coe, mem_L]; rw [SetLike.mem_coe, mem_M] at h1
    rw [SetLike.mem_coe, mem_L] at h2; omega
  · intro hD w hw
    rw [SetLike.mem_coe, mem_M]
    by_cases h1 : w.val = n
    · have := hD (show w ∈ D ⊓ L (n + 1) from ⟨hw, by rw [SetLike.mem_coe, mem_L]; omega⟩)
      rw [SetLike.mem_coe, mem_L] at this; omega
    · refine ⟨h1, ?_⟩
      by_contra h2
      have hv : (⟨n⟩ : RN) ≤ w := rn_le.2 (Or.inr (by simp; omega))
      have := hD (show (⟨n⟩ : RN) ∈ D ⊓ L (n + 1) from
        ⟨D.lower hv hw, by rw [SetLike.mem_coe, mem_L]; exact Nat.lt_succ_self n⟩)
      rw [SetLike.mem_coe, mem_L] at this; exact Nat.lt_irrefl n this

def Qt {H : Type*} [HeytingAlgebra H] (p : H) : ℕ → H
  | 0 => ⊥
  | 1 => p
  | n + 2 => Qt p (n + 1) ⊔ (Qt p (n + 1) ⇨ Qt p n)

def p0 : LowerSet RN.{u} := L 1

theorem Qt_L (n : ℕ) : Qt p0.{u} n = L n ∧ Qt p0.{u} (n + 1) = L (n + 1) := by
  induction n with
  | zero =>
    refine ⟨?_, rfl⟩
    ext w; simp only [Qt, LowerSet.coe_bot, Set.mem_empty_iff_false, false_iff]
    intro h; exact absurd (mem_L.1 h) (Nat.not_lt_zero _)
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show Qt p0 (n + 1) ⊔ (Qt p0 (n + 1) ⇨ Qt p0 n) = L (n + 2)
    rw [ih.1, ih.2, LM]
    ext w
    simp only [LowerSet.coe_sup, Set.mem_union, SetLike.mem_coe, mem_L, mem_M]; omega

theorem L_mono {m n : ℕ} (h : m ≤ n) : L.{u} m ≤ L n := fun w hw => by
  rw [SetLike.mem_coe, mem_L] at hw ⊢; omega

theorem L_not (n : ℕ) : ¬ L.{u} (n + 1) ≤ L n := fun h => by
  have := h (show (⟨n⟩ : RN) ∈ L (n + 1) by rw [mem_L]; exact Nat.lt_succ_self n)
  rw [SetLike.mem_coe, mem_L] at this; exact Nat.lt_irrefl n this


section gen
variable {H : Type*} [HeytingAlgebra H]

theorem Qt_map {K : Type*} [HeytingAlgebra K] (φ : HeytingHom H K) (p : H) (n : ℕ) :
    φ (Qt p n) = Qt (φ p) n ∧ φ (Qt p (n + 1)) = Qt (φ p) (n + 1) := by
  induction n with
  | zero => exact ⟨map_bot φ, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show φ (Qt p (n + 1) ⊔ (Qt p (n + 1) ⇨ Qt p n)) = Qt (φ p) (n + 1) ⊔ (Qt (φ p) (n + 1) ⇨ Qt (φ p) n)
    rw [map_sup, map_himp, ih.1, ih.2]

theorem Qt_pi {ι : Type*} {X : Type*} [HeytingAlgebra X] (g : ι → X) (c : ι) (n : ℕ) :
    Qt g n c = Qt (g c) n ∧ Qt g (n + 1) c = Qt (g c) (n + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show (Qt g (n + 1) ⊔ (Qt g (n + 1) ⇨ Qt g n)) c = Qt (g c) (n + 1) ⊔ (Qt (g c) (n + 1) ⇨ Qt (g c) n)
    rw [Pi.sup_apply, Pi.himp_apply, ih.1, ih.2]

theorem key_himp (y a b : H) : y ⊓ (a ⇨ b) = y ⊓ (y ⊓ a ⇨ y ⊓ b) := by
  rw [himp_inf_distrib, himp_eq_top_iff.2 inf_le_left, top_inf_eq, ← himp_himp, inf_himp]

theorem cong_himp {y a a' b b' : H} (ha : y ⊓ a = y ⊓ a') (hb : y ⊓ b = y ⊓ b') :
    y ⊓ (a ⇨ b) = y ⊓ (a' ⇨ b') := by
  rw [key_himp y a b, key_himp y a' b', ha, hb]

theorem cong_sup {y a a' b b' : H} (ha : y ⊓ a = y ⊓ a') (hb : y ⊓ b = y ⊓ b') :
    y ⊓ (a ⊔ b) = y ⊓ (a' ⊔ b') := by
  rw [inf_sup_left, inf_sup_left, ha, hb]

theorem cong_Qt {y u u' : H} (h : y ⊓ u = y ⊓ u') (n : ℕ) :
    y ⊓ Qt u n = y ⊓ Qt u' n ∧ y ⊓ Qt u (n + 1) = y ⊓ Qt u' (n + 1) := by
  induction n with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    exact ⟨ih.2, cong_sup ih.2 (cong_himp ih.2 ih.1)⟩

theorem eq_of_le_bi {y u v : H} (h : y ≤ (u ⇨ v) ⊓ (v ⇨ u)) : y ⊓ u = y ⊓ v :=
  le_antisymm (le_inf inf_le_left (le_himp_iff.1 (h.trans inf_le_left)))
    (le_inf inf_le_left (le_himp_iff.1 (h.trans inf_le_right)))

end gen

abbrev AA : Type u := ℕ → LowerSet RN.{u}
abbrev BB : Type u := Filter.Germ (Filter.atTop : Filter ℕ) (LowerSet RN.{u})

def πH : HeytingHom AA.{u} BB.{u} where
  toFun a := (a : Filter.Germ _ _)
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_himp' _ _ := rfl

def g1 : AA.{u} := fun _ => p0
def g2 : AA.{u} := fun c => L c
def sq (n : ℕ) : AA.{u} := Qt g1 n ⇨ g2

theorem sq_apply (n c : ℕ) : sq.{u} n c = L n ⇨ L c := by
  show Qt g1 n c ⇨ L c = _
  rw [(Qt_pi g1 c n).1]; exact congrArg (· ⇨ L c) (Qt_L n).1

theorem sq_top {n c : ℕ} (h : n ≤ c) : sq.{u} n c = ⊤ := by
  rw [sq_apply]; exact himp_eq_top_iff.2 (L_mono h)

theorem sq_not (c : ℕ) : ¬ ⊤ ≤ sq.{u} (c + 1) c := by
  rw [sq_apply, top_le_iff, himp_eq_top_iff]; exact L_not c

theorem π_sq (n : ℕ) : πH.{u} (sq n) = ⊤ := by
  exact Filter.Germ.coe_eq.2 (Filter.eventually_atTop.2 ⟨n, fun c hc => sq_top hc⟩)

theorem key : ¬ (∀ (A B : HeytAlg.{u}) (c : BinaryCofan A B), IsColimit c →
    (∃ l : c.pt → A, GaloisConnection l c.inl)) := by
  intro hmain
  obtain ⟨l, hl⟩ := hmain (HeytAlg.of AA.{u}) (HeytAlg.of BB.{u}) cof cofIsColimit
  let I : HeytingHom AA.{u} (Cop (HeytAlg.of AA.{u}) (HeytAlg.of BB.{u})) := inlH (A := HeytAlg.of AA.{u}) (B := HeytAlg.of BB.{u})
  let J : HeytingHom BB.{u} (Cop (HeytAlg.of AA.{u}) (HeytAlg.of BB.{u})) := inrH (A := HeytAlg.of AA.{u}) (B := HeytAlg.of BB.{u})
  have hlI : ∀ a b, l a ≤ b ↔ a ≤ I b := hl
  let y := ((I g1 ⇨ J (πH g1)) ⊓ (J (πH g1) ⇨ I g1)) ⊓ ((I g2 ⇨ J (πH g2)) ⊓ (J (πH g2) ⇨ I g2))
  have hy1 : y ⊓ I g1 = y ⊓ J (πH g1) := eq_of_le_bi inf_le_left
  have hy2 : y ⊓ I g2 = y ⊓ J (πH g2) := eq_of_le_bi inf_le_right
  have hyn : ∀ n, y ≤ I (sq n) := by
    intro n
    have e1 : I (sq n) = Qt (I g1) n ⇨ I g2 := by
      show I (Qt g1 n ⇨ g2) = _; rw [map_himp, (Qt_map I g1 n).1]
    have e2 : J (πH (sq n)) = Qt (J (πH g1)) n ⇨ J (πH g2) := by
      show J (πH (Qt g1 n ⇨ g2)) = _
      rw [map_himp, map_himp, (Qt_map πH g1 n).1, (Qt_map J (πH g1) n).1]
    have e3 : y ⊓ I (sq n) = y ⊓ J (πH (sq n)) := by
      rw [e1, e2]; exact cong_himp (cong_Qt hy1 n).1 hy2
    rw [π_sq, map_top] at e3
    exact inf_eq_left.1 (e3.trans (inf_top_eq y))
  have hlow : ∀ n, l y ≤ sq n := fun n => (hlI y (sq n)).2 (hyn n)
  have hup : y ≤ I (l y) := (hlI y (l y)).1 le_rfl
  let φ : HeytingHom (Cop (HeytAlg.of AA.{u}) (HeytAlg.of BB.{u})) BB.{u} :=
    descH (T := HeytAlg.of BB.{u}) (HeytAlg.ofHom πH) (𝟙 _)
  have φI : ∀ a, φ (I a) = πH a := fun a => rfl
  have φJ : ∀ b, φ (J b) = b := fun b => rfl
  have φy : φ y = ⊤ := by
    simp only [y, map_inf, map_himp, φI, φJ, himp_self, inf_top_eq]
  have h1 : ⊤ ≤ πH (l y) := by
    rw [← φy, ← φI]; exact OrderHomClass.mono φ hup
  have h2 : πH (l y) = ⊤ := top_le_iff.1 h1
  have h3 : (l y : AA) =ᶠ[Filter.atTop] (⊤ : AA) := Filter.Germ.coe_eq.1 h2
  obtain ⟨c, hc⟩ := (h3.and (Filter.eventually_ge_atTop 0)).exists
  have h4 : l y c ≤ sq (c + 1) c := hlow (c + 1) c
  rw [hc.1] at h4
  exact sq_not c h4

end OMA.Aux462

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462061.main) := by
  intro h
  exact OMA.Aux462.key (fun A B c hc => (h A B c hc).1)
