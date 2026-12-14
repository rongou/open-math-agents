import OMAStatements.S_mo_487570
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_487570

universe v

theorem addfun_zero' {α β : Type v} [AddGroup α] [AddGroup β] (f : α → β)
    (h : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 :=
  (AddMonoidHom.mk' f h).map_zero

theorem addfun_neg' {α β : Type v} [AddGroup α] [AddGroup β] (f : α → β)
    (h : ∀ x y, f (x + y) = f x + f y) (x : α) : f (-x) = -f x :=
  (AddMonoidHom.mk' f h).map_neg x

section
variable {R : Type v} [Ring R]

def trO (C : CochainComplex R) {i j : ℤ} (h : i = j) (x : C.obj i) : C.obj j := h ▸ x

theorem trO_add (C : CochainComplex R) {i j : ℤ} (h : i = j) (x y : C.obj i) :
    trO C h (x + y) = trO C h x + trO C h y := by subst h; rfl

theorem trO_smul (C : CochainComplex R) {i j : ℤ} (h : i = j) (r : R) (x : C.obj i) :
    trO C h (r • x) = r • trO C h x := by subst h; rfl

theorem trO_zero (C : CochainComplex R) {i j : ℤ} (h : i = j) :
    trO C h (0 : C.obj i) = 0 := by subst h; rfl

theorem trO_trO (C : CochainComplex R) {i j l : ℤ} (h1 : i = j) (h2 : j = l) (x : C.obj i) :
    trO C h2 (trO C h1 x) = trO C (h1.trans h2) x := by subst h1; subst h2; rfl

theorem trO_self (C : CochainComplex R) {i : ℤ} (h : i = i) (x : C.obj i) :
    trO C h x = x := rfl

theorem d_trO (C : CochainComplex R) {i j : ℤ} (h : i = j) (x : C.obj i) :
    C.d j (trO C h x) = trO C (by rw [h]) (C.d i x) := by subst h; rfl

theorem cc_d_zero (C : CochainComplex R) (k : ℤ) : C.d k 0 = 0 :=
  addfun_zero' (C.d k) (C.d_add k)

theorem cc_d_neg (C : CochainComplex R) (k : ℤ) (x : C.obj k) : C.d k (-x) = -C.d k x :=
  addfun_neg' (C.d k) (C.d_add k) x

def Shift (C : CochainComplex R) : CochainComplex R where
  obj k := C.obj (k - 1)
  addCommGroup k := C.addCommGroup (k - 1)
  module k := C.module (k - 1)
  d k x := trO C (by omega : k - 1 + 1 = k + 1 - 1) (C.d (k - 1) x)
  d_add k x y := by
    show trO C _ (C.d (k - 1) (x + y)) = trO C _ (C.d (k - 1) x) + trO C _ (C.d (k - 1) y)
    rw [C.d_add, trO_add]
  d_smul k r x := by
    show trO C _ (C.d (k - 1) (r • x)) = r • trO C _ (C.d (k - 1) x)
    rw [C.d_smul, trO_smul]
  d_comp_d k x := by
    show trO C _ (C.d (k + 1 - 1) (trO C _ (C.d (k - 1) x))) = 0
    rw [d_trO, trO_trO, C.d_comp_d, trO_zero]

def DD (X : CochainComplex R) : CochainComplex R where
  obj k := X.obj k × X.obj (k + 1)
  addCommGroup k := inferInstance
  module k := inferInstance
  d k p := (-X.d k p.1 + p.2, X.d (k + 1) p.2)
  d_add k p q := by
    refine Prod.ext ?_ ?_
    · show -X.d k (p.1 + q.1) + (p.2 + q.2) = (-X.d k p.1 + p.2) + (-X.d k q.1 + q.2)
      rw [X.d_add]; abel
    · show X.d (k + 1) (p.2 + q.2) = X.d (k + 1) p.2 + X.d (k + 1) q.2
      rw [X.d_add]
  d_smul k r p := by
    refine Prod.ext ?_ ?_
    · show -X.d k (r • p.1) + r • p.2 = r • (-X.d k p.1 + p.2)
      rw [X.d_smul, smul_add, smul_neg]
    · show X.d (k + 1) (r • p.2) = r • X.d (k + 1) p.2
      rw [X.d_smul]
  d_comp_d k p := by
    refine Prod.ext ?_ ?_
    · show -X.d (k + 1) (-X.d k p.1 + p.2) + X.d (k + 1) p.2 = 0
      rw [X.d_add, cc_d_neg, X.d_comp_d]; abel
    · show X.d (k + 1 + 1) (X.d (k + 1) p.2) = 0
      rw [X.d_comp_d]

def PP (C D : CochainComplex R) : CochainComplex R where
  obj k := C.obj k × D.obj k
  addCommGroup k := inferInstance
  module k := inferInstance
  d k p := (C.d k p.1, D.d k p.2)
  d_add k p q := by
    refine Prod.ext ?_ ?_
    · exact C.d_add k p.1 q.1
    · exact D.d_add k p.2 q.2
  d_smul k r p := by
    refine Prod.ext ?_ ?_
    · exact C.d_smul k r p.1
    · exact D.d_smul k r p.2
  d_comp_d k p := by
    refine Prod.ext ?_ ?_
    · exact C.d_comp_d k p.1
    · exact D.d_comp_d k p.2

def phiM (C : CochainComplex R) : CochainMap (DD (Shift C)) C where
  map k p := trO C (by omega : k + 1 - 1 = k) p.2
  map_add k p q := trO_add C _ p.2 q.2
  map_smul k r p := trO_smul C _ r p.2
  comm k p := by
    have key : ∀ (b : C.obj (k + 1 - 1)) (h0 : k + 1 - 1 = k) (h1 : k + 1 - 1 + 1 = k + 1 + 1 - 1)
        (h2 : k + 1 + 1 - 1 = k + 1),
        C.d k (trO C h0 b) = trO C h2 (trO C h1 (C.d (k + 1 - 1) b)) := by
      intro b h0 h1 h2
      rw [d_trO, trO_trO]
    exact key p.2 _ _ _

theorem phiM_surj (C : CochainComplex R) (k : ℤ) : Function.Surjective ((phiM C).map k) := by
  intro c
  refine ⟨(0, trO C (by omega : k = k + 1 - 1) c), ?_⟩
  show trO C _ (trO C _ c) = c
  rw [trO_trO]
  rfl

def inlM (C D : CochainComplex R) : CochainMap C (PP C D) where
  map k x := (x, 0)
  map_add k x y := by
    refine Prod.ext rfl ?_
    show (0 : D.obj k) = 0 + 0
    rw [add_zero]
  map_smul k r x := by
    refine Prod.ext rfl ?_
    show (0 : D.obj k) = r • 0
    rw [smul_zero]
  comm k x := by
    refine Prod.ext rfl ?_
    show D.d k 0 = 0
    exact cc_d_zero D k

def fstM (C D : CochainComplex R) : CochainMap (PP C D) C where
  map k p := p.1
  map_add k p q := rfl
  map_smul k r p := rfl
  comm k p := rfl

def reflHtpy {C D : CochainComplex R} (f g : CochainMap C D)
    (h : ∀ k x, f.map k x = g.map k x) : ChainHomotopy f g where
  hom k x := 0
  hom_add k x y := (add_zero 0).symm
  hom_smul k r x := (smul_zero r).symm
  homotopy_eq k x := by
    rw [h, sub_self, cc_d_zero, add_zero]

end

def Restrict {R S : Type v} [Ring R] [Ring S] (f : R →+* S) (C : CochainComplex S) :
    CochainComplex R where
  obj := C.obj
  addCommGroup := C.addCommGroup
  module k := Module.compHom (C.obj k) f
  d := C.d
  d_add := C.d_add
  d_smul k r x := C.d_smul k (f r) x
  d_comp_d := C.d_comp_d

/-- contracting homotopy on `PP C (DD X)` relative to `inl ∘ fst` -/
def ppHtpy {R S : Type v} [Ring R] [Ring S] (f : R →+* S) (C : CochainComplex R)
    (X : CochainComplex S) :
    ChainHomotopy ((inlM C (Restrict f (DD X))).comp (fstM C (Restrict f (DD X))))
      (CochainMap.id (PP C (Restrict f (DD X)))) where
  hom k p := (0, -((0 : X.obj k), p.2.1))
  hom_add k p q := by
    refine Prod.ext (add_zero 0).symm ?_
    refine Prod.ext ?_ ?_
    · show -(0 : X.obj k) = -0 + -0
      simp
    · show -(p.2.1 + q.2.1) = -p.2.1 + -q.2.1
      rw [neg_add]
  hom_smul k r p := by
    refine Prod.ext (smul_zero r).symm ?_
    refine Prod.ext ?_ ?_
    · show -(0 : X.obj k) = f r • -0
      simp
    · show -(f r • p.2.1) = f r • -p.2.1
      rw [smul_neg]
  homotopy_eq k p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show p.1 - p.1 = C.d k 0 + 0
      rw [sub_self, cc_d_zero, add_zero]
    · show (0 : X.obj (k + 1)) - p.2.1 = -X.d k (-0) + -p.2.1 + -0
      rw [neg_zero, cc_d_zero]; abel
    · show (0 : X.obj (k + 1 + 1)) - p.2.2 = X.d (k + 1) (-p.2.1) +
        -(-X.d (k + 1) p.2.1 + p.2.2)
      rw [cc_d_neg]; abel

end OMA.S_mo_487570
namespace OMA.S_mo_487570

section
variable {R : Type v} [Ring R]

theorem cohom_comp {C D E : CochainComplex R} (g : CochainMap D E) (f : CochainMap C D) (k : ℤ) :
    cohomologyMap (g.comp f) k = cohomologyMap g k ∘ cohomologyMap f k := by
  funext q
  induction q using Quot.ind
  rfl

theorem cohom_id (C : CochainComplex R) (k : ℤ) :
    cohomologyMap (CochainMap.id C) k = id := by
  funext q
  induction q using Quot.ind
  rfl

theorem cohom_htpy {C D : CochainComplex R} (f g : CochainMap C D) (H : ChainHomotopy f g)
    (k : ℤ) : cohomologyMap f k = cohomologyMap g k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  funext q
  induction q using Quot.ind with
  | mk x =>
  apply Quot.sound
  refine ⟨j, rfl, H.hom j x.val, ?_⟩
  show D.d j (H.hom j x.val) = f.map (j + 1) x.val - g.map (j + 1) x.val
  rw [H.homotopy_eq, x.property, addfun_zero' (H.hom (j + 1)) (H.hom_add (j + 1)), add_zero]

theorem quasi_of_htpy {C D : CochainComplex R} (f : CochainMap C D)
    (hf : IsChainHomotopyEquiv f) : IsQuasiIso f := by
  obtain ⟨g, ⟨H1⟩, ⟨H2⟩⟩ := hf
  intro k
  have e1 := cohom_htpy _ _ H1 k
  have e2 := cohom_htpy _ _ H2 k
  rw [cohom_comp, cohom_id] at e1 e2
  constructor
  · intro a b hab
    have := congrFun e1 a
    have := congrFun e1 b
    simp only [Function.comp_apply, id] at *
    rw [← ‹cohomologyMap g k (cohomologyMap f k a) = a›,
      ← ‹cohomologyMap g k (cohomologyMap f k b) = b›, hab]
  · intro b
    exact ⟨cohomologyMap g k b, congrFun e2 b⟩

end

section
variable (A : InvRingSys.{v}) (K : InvComplex A)

def Mlev : (n : ℕ) → CochainComplex (A.ring n)
  | 0 => K.level 0
  | n + 1 => PP (K.level (n + 1)) (Restrict (A.map n) (DD (Shift (Mlev n))))

def psiL : (n : ℕ) → CochainMap (K.level n) (Mlev A K n)
  | 0 => CochainMap.id (K.level 0)
  | n + 1 => inlM (K.level (n + 1)) (Restrict (A.map n) (DD (Shift (Mlev A K n))))

def transF (n : ℕ) (k : ℤ)
    (p : (K.level (n + 1)).obj k × (DD (Shift (Mlev A K n))).obj k) : (Mlev A K n).obj k :=
  (psiL A K n).map k (K.trans n k p.1) + (phiM (Mlev A K n)).map k p.2

theorem transF_add (n : ℕ) (k : ℤ)
    (p q : (K.level (n + 1)).obj k × (DD (Shift (Mlev A K n))).obj k) :
    transF A K n k (p + q) = transF A K n k p + transF A K n k q := by
  unfold transF
  show (psiL A K n).map k (K.trans n k (p.1 + q.1)) + (phiM (Mlev A K n)).map k (p.2 + q.2) = _
  rw [K.trans_add, (psiL A K n).map_add, (phiM (Mlev A K n)).map_add]
  abel

theorem transF_smul (n : ℕ) (k : ℤ) (a : A.ring (n + 1))
    (p : (K.level (n + 1)).obj k × (DD (Shift (Mlev A K n))).obj k) :
    transF A K n k (a • p.1, A.map n a • p.2) = A.map n a • transF A K n k p := by
  unfold transF
  rw [K.trans_smul, (psiL A K n).map_smul, (phiM (Mlev A K n)).map_smul, smul_add]

theorem transF_d (n : ℕ) (k : ℤ)
    (p : (K.level (n + 1)).obj k × (DD (Shift (Mlev A K n))).obj k) :
    (Mlev A K n).d k (transF A K n k p) =
      transF A K n (k + 1) ((K.level (n + 1)).d k p.1, (DD (Shift (Mlev A K n))).d k p.2) := by
  unfold transF
  rw [(Mlev A K n).d_add, (psiL A K n).comm, (phiM (Mlev A K n)).comm, K.trans_d]

def Minv : InvComplex A where
  level := Mlev A K
  trans n k p := transF A K n k p
  trans_add n k p q := transF_add A K n k p q
  trans_smul n k a p := transF_smul A K n k a p
  trans_d n k p := transF_d A K n k p

def psiI : InvComplexMap K (Minv A K) where
  level := psiL A K
  comm_trans n k x := by
    show (psiL A K n).map k (K.trans n k x) + (phiM (Mlev A K n)).map k 0 = _
    rw [addfun_zero' _ ((phiM (Mlev A K n)).map_add k), add_zero]

theorem Minv_surj : (Minv A K).IsSurjective := by
  intro n k m
  obtain ⟨b, hb⟩ := phiM_surj (Mlev A K n) k m
  refine ⟨((0 : (K.level (n + 1)).obj k), b), ?_⟩
  show (psiL A K n).map k (K.trans n k 0) + (phiM (Mlev A K n)).map k b = m
  rw [addfun_zero' _ (K.trans_add n k), addfun_zero' _ ((psiL A K n).map_add k), zero_add, hb]

theorem psiI_lev : IsLevelwiseHomotopyEquiv (psiI A K) := by
  intro n
  cases n with
  | zero =>
    exact ⟨CochainMap.id _, ⟨reflHtpy _ _ (fun _ _ => rfl)⟩, ⟨reflHtpy _ _ (fun _ _ => rfl)⟩⟩
  | succ n =>
    refine ⟨fstM (K.level (n + 1)) (Restrict (A.map n) (DD (Shift (Mlev A K n)))),
      ⟨reflHtpy _ _ (fun _ _ => rfl)⟩, ?_⟩
    exact ⟨ppHtpy (A.map n) (K.level (n + 1)) _⟩

end

theorem part2 (A : InvRingSys.{v}) (K M : InvComplex A) (ψ : InvComplexMap K M) :
    IsLevelwiseHomotopyEquiv ψ → IsInvQuasiIso ψ :=
  fun h n => quasi_of_htpy _ (h n)

theorem part1 (A : InvRingSys.{v}) (K : InvComplex A) :
    ∃ (M : InvComplex A) (ψ : InvComplexMap K M),
        M.IsSurjective ∧ IsLevelwiseHomotopyEquiv ψ ∧ IsInvQuasiIso ψ :=
  ⟨Minv A K, psiI A K, Minv_surj A K, psiI_lev A K, part2 A K _ _ (psiI_lev A K)⟩

end OMA.S_mo_487570
namespace OMA.S_mo_487570

def Kz (n : ℕ) : CochainComplex (constIntRingSys.ring n) where
  obj _ := ℤ
  addCommGroup _ := (inferInstance : AddCommGroup ℤ)
  module _ := (inferInstance : Module ℤ ℤ)
  d _ _ := 0
  d_add _ _ _ := (add_zero 0).symm
  d_smul _ r _ := by
    show (0 : ℤ) = @id ℤ r * 0
    rw [mul_zero]
  d_comp_d _ _ := rfl

def Kc : InvComplex constIntRingSys where
  level := Kz
  trans _ _ x := (2 : ℤ) * @id ℤ x
  trans_add _ _ x y := by
    show (2 : ℤ) * (@id ℤ x + @id ℤ y) = 2 * @id ℤ x + 2 * @id ℤ y
    ring
  trans_smul _ _ a x := by
    show (2 : ℤ) * (@id ℤ a * @id ℤ x) = @id ℤ a * (2 * @id ℤ x)
    ring
  trans_d _ _ _ := by
    show (0 : ℤ) = 2 * 0
    ring

theorem Kc_not (M : InvComplex constIntRingSys) (φ : InvComplexMap Kc M)
    (hM : M.IsSurjective) : ¬ IsInvHomotopyEquiv φ := by
  rintro ⟨g, ⟨H⟩, _⟩
  have key : ∀ n (x : ℤ), (g.level n).map (0 + 1) ((φ.level n).map (0 + 1) x) = x := by
    intro n x
    have h := (H.level n).homotopy_eq 0 x
    have h0 : (H.level n).hom (0 + 1) 0 = 0 :=
      addfun_zero' _ ((H.level n).hom_add (0 + 1))
    have h2 : (Kc.level n).d 0 ((H.level n).hom 0 x) +
        (H.level n).hom (0 + 1) ((Kc.level n).d (0 + 1) x) = 0 := by
      show (0 : ℤ) + @id ℤ ((H.level n).hom (0 + 1) 0) = 0
      simp only [id, h0]; rfl
    rw [h2] at h
    exact sub_eq_zero.mp h
  obtain ⟨m1, hm1⟩ := hM 0 (0 + 1) ((φ.level 0).map (0 + 1) (1 : ℤ))
  have hc := g.comm_trans 0 (0 + 1) m1
  rw [hm1, key 0 1] at hc
  have hc' : ∃ z : ℤ, 2 * z = 1 := ⟨_, hc⟩
  obtain ⟨z, hz⟩ := hc'
  omega

theorem part3 : ∃ K : InvComplex constIntRingSys,
      (∀ (M : InvComplex constIntRingSys) (φ : InvComplexMap K M),
        M.IsSurjective → ¬ IsInvHomotopyEquiv φ) ∧
      (∃ (M : InvComplex constIntRingSys) (ψ : InvComplexMap K M),
        M.IsSurjective ∧ IsLevelwiseHomotopyEquiv ψ ∧ IsInvQuasiIso ψ ∧
        ¬ IsInvHomotopyEquiv ψ) := by
  refine ⟨Kc, Kc_not, ?_⟩
  obtain ⟨M, ψ, h1, h2, h3⟩ := part1 constIntRingSys Kc
  exact ⟨M, ψ, h1, h2, h3, Kc_not M ψ h1⟩

theorem full_sol :
    (∀ (A : InvRingSys.{v}) (K : InvComplex A),
      ∃ (M : InvComplex A) (ψ : InvComplexMap K M),
        M.IsSurjective ∧ IsLevelwiseHomotopyEquiv ψ ∧ IsInvQuasiIso ψ) ∧
    (∀ (A : InvRingSys.{v}) (K M : InvComplex A) (ψ : InvComplexMap K M),
      IsLevelwiseHomotopyEquiv ψ → IsInvQuasiIso ψ) ∧
    (∃ K : InvComplex constIntRingSys,
      (∀ (M : InvComplex constIntRingSys) (φ : InvComplexMap K M),
        M.IsSurjective → ¬ IsInvHomotopyEquiv φ) ∧
      (∃ (M : InvComplex constIntRingSys) (ψ : InvComplexMap K M),
        M.IsSurjective ∧ IsLevelwiseHomotopyEquiv ψ ∧ IsInvQuasiIso ψ ∧
        ¬ IsInvHomotopyEquiv ψ)) :=
  ⟨part1, part2, part3⟩

end OMA.S_mo_487570

theorem OMA.solution : type_of% @OMA.S_mo_487570.main := OMA.S_mo_487570.full_sol
