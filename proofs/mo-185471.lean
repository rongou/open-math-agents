import OMAStatements.S_mo_185471
import Mathlib

-- Problem: mo-185471
-- Upstream: https://mathoverflow.net/questions/185471
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_185471

open OMA.S_mo_185471

noncomputable section

universe u

variable {A B C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

def fstH : CStarHom (A × B) A :=
  ⟨NonUnitalStarAlgHom.fst ℂ A B, continuous_fst⟩

def sndH : CStarHom (A × B) B :=
  ⟨NonUnitalStarAlgHom.snd ℂ A B, continuous_snd⟩

def inlH : CStarHom A (A × B) :=
  ⟨NonUnitalStarAlgHom.inl ℂ A B, continuous_id.prodMk continuous_const⟩

def inrH : CStarHom B (A × B) :=
  ⟨NonUnitalStarAlgHom.inr ℂ A B, continuous_const.prodMk continuous_id⟩

def prodH (f : CStarHom A B) (g : CStarHom A C) : CStarHom A (B × C) :=
  ⟨f.toHom.prod g.toHom, f.continuous_toFun.prodMk g.continuous_toFun⟩

theorem hom_ext {f g : CStarHom A B} (h : ∀ a, f.toHom a = g.toHom a) : f = g := by
  cases f
  cases g
  congr
  exact NonUnitalStarAlgHom.ext h

def splitL : ShortExactSeq A (A × B) B where
  iota := inlH
  pi := sndH
  injective_iota := fun a b h => congrArg Prod.fst h
  surjective_pi := fun b => ⟨(0,b), rfl⟩
  exact := by
    rintro ⟨a,b⟩
    change b = 0 ↔ ∃ x, (x, (0 : B)) = (a,b)
    constructor
    · intro h
      subst b
      exact ⟨a,rfl⟩
    · rintro ⟨x,h⟩
      exact (congrArg Prod.snd h).symm

def splitR : ShortExactSeq B (A × B) A where
  iota := inrH
  pi := fstH
  injective_iota := fun a b h => congrArg Prod.snd h
  surjective_pi := fun a => ⟨(a,0), rfl⟩
  exact := by
    rintro ⟨a,b⟩
    change a = 0 ↔ ∃ x, ((0 : A), x) = (a,b)
    constructor
    · intro h
      subst a
      exact ⟨b,rfl⟩
    · rintro ⟨x,h⟩
      exact (congrArg Prod.fst h).symm

theorem decomp0 (K : CStarKTheory.{u}) (x : K.K0 (A × B)) :
    x = K.map0 inlH (K.map0 fstH x) + K.map0 inrH (K.map0 sndH x) := by
  have hl : ∀ y : K.K0 B, K.map0 (sndH : CStarHom (A × B) B) (K.map0 inrH y) = y := by
    intro y
    rw [← K.map0_comp]
    have hh : (sndH : CStarHom (A × B) B).comp inrH = CStarHom.id B :=
      hom_ext fun _ => rfl
    rw [hh, K.map0_id]
  have h : K.map0 (sndH : CStarHom (A × B) B)
      (x - K.map0 inrH (K.map0 sndH x)) = 0 := by
    rw [map_sub, hl, sub_self]
  obtain ⟨y,hy⟩ := (K.exact_K0_mid (splitL (A := A) (B := B)) _).mp h
  change K.map0 inlH y = x - K.map0 inrH (K.map0 sndH x) at hy
  have h1 : K.map0 (fstH : CStarHom (A × B) A) (K.map0 inlH y) = y := by
    rw [← K.map0_comp]
    have hh : (fstH : CStarHom (A × B) A).comp inlH = CStarHom.id A :=
      hom_ext fun _ => rfl
    rw [hh, K.map0_id]
  have h2 : K.map0 (fstH : CStarHom (A × B) A)
      (K.map0 inrH (K.map0 sndH x)) = 0 :=
    (K.exact_K0_mid (splitR (A := A) (B := B)) _).mpr ⟨_,rfl⟩
  rw [hy, map_sub, h2, sub_zero] at h1
  rw [h1, hy]
  abel

theorem decomp1 (K : CStarKTheory.{u}) (x : K.K1 (A × B)) :
    x = K.map1 inlH (K.map1 fstH x) + K.map1 inrH (K.map1 sndH x) := by
  have hl : ∀ y : K.K1 B, K.map1 (sndH : CStarHom (A × B) B) (K.map1 inrH y) = y := by
    intro y
    rw [← K.map1_comp]
    have hh : (sndH : CStarHom (A × B) B).comp inrH = CStarHom.id B :=
      hom_ext fun _ => rfl
    rw [hh, K.map1_id]
  have h : K.map1 (sndH : CStarHom (A × B) B)
      (x - K.map1 inrH (K.map1 sndH x)) = 0 := by
    rw [map_sub, hl, sub_self]
  obtain ⟨y,hy⟩ := (K.exact_K1_mid (splitL (A := A) (B := B)) _).mp h
  change K.map1 inlH y = x - K.map1 inrH (K.map1 sndH x) at hy
  have h1 : K.map1 (fstH : CStarHom (A × B) A) (K.map1 inlH y) = y := by
    rw [← K.map1_comp]
    have hh : (fstH : CStarHom (A × B) A).comp inlH = CStarHom.id A :=
      hom_ext fun _ => rfl
    rw [hh, K.map1_id]
  have h2 : K.map1 (fstH : CStarHom (A × B) A)
      (K.map1 inrH (K.map1 sndH x)) = 0 :=
    (K.exact_K1_mid (splitR (A := A) (B := B)) _).mpr ⟨_,rfl⟩
  rw [hy, map_sub, h2, sub_zero] at h1
  rw [h1, hy]
  abel

end


noncomputable section

variable {A B C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]
variable (G : Grid3x3.{u})

theorem seq_zero (E : ShortExactSeq A B C) (x : A) :
    E.pi.toHom (E.iota.toHom x) = 0 :=
  (E.exact _).mpr ⟨x,rfl⟩

def pull : NonUnitalStarSubalgebra ℂ (G.A21 × G.A12) :=
  NonUnitalStarAlgHom.equalizer
    (G.H2.pi.comp fstH).toHom (G.V2.pi.comp sndH).toHom

instance pullClosed : IsClosed (pull G : Set (G.A21 × G.A12)) :=
  isClosed_eq (G.H2.pi.continuous_toFun.comp continuous_fst)
    (G.V2.pi.continuous_toFun.comp continuous_snd)

abbrev P := ↥(pull G)

def restrictH (S : NonUnitalStarSubalgebra ℂ B) [IsClosed (S : Set B)]
    (f : CStarHom A B) (hf : ∀ x, f.toHom x ∈ S) : CStarHom A S :=
  ⟨NonUnitalStarAlgHom.codRestrict f.toHom S hf, f.continuous_toFun.subtype_mk hf⟩

def inclH (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] : CStarHom S A :=
  ⟨NonUnitalStarSubalgebraClass.subtype S, continuous_subtype_val⟩

def pL : CStarHom (P G) G.A21 := fstH.comp (inclH (pull G))
def pR : CStarHom (P G) G.A12 := sndH.comp (inclH (pull G))

theorem pull_eq (x : P G) : G.H2.pi.toHom x.val.1 = G.V2.pi.toHom x.val.2 :=
  x.property

def jD : CStarHom (G.A20 × G.A02) (P G) :=
  restrictH (pull G)
    (prodH (G.H2.iota.comp fstH) (G.V2.iota.comp sndH))
    (fun x => show G.H2.pi.toHom (G.H2.iota.toHom x.1) =
      G.V2.pi.toHom (G.V2.iota.toHom x.2) by rw [seq_zero, seq_zero])

def qP : CStarHom (P G) G.A22 := G.H2.pi.comp (pL G)

def E : ShortExactSeq (G.A20 × G.A02) (P G) G.A22 where
  iota := jD G
  pi := qP G
  injective_iota := by
    intro a b h
    apply Prod.ext
    · exact G.H2.injective_iota (congrArg (fun x : P G => x.val.1) h)
    · exact G.V2.injective_iota (congrArg (fun x : P G => x.val.2) h)
  surjective_pi := by
    intro x
    obtain ⟨a,ha⟩ := G.H2.surjective_pi x
    obtain ⟨b,hb⟩ := G.V2.surjective_pi x
    exact ⟨⟨(a,b),ha.trans hb.symm⟩,ha⟩
  exact := by
    intro x
    change G.H2.pi.toHom x.val.1 = 0 ↔ ∃ y, (jD G).toHom y = x
    constructor
    · intro h
      obtain ⟨a,ha⟩ := (G.H2.exact _).mp h
      obtain ⟨b,hb⟩ := (G.V2.exact _).mp ((pull_eq G x).symm.trans h)
      exact ⟨(a,b),Subtype.ext (Prod.ext ha hb)⟩
    · rintro ⟨y,hy⟩
      rw [← hy]
      exact seq_zero G.H2 y.1

def qMid : CStarHom G.A11 (P G) :=
  restrictH (pull G) (prodH G.V1.pi G.H1.pi) G.comm_11

def jMid : CStarHom G.A00 G.A11 := G.V1.iota.comp G.H0.iota

def E' : ShortExactSeq G.A00 G.A11 (P G) where
  iota := jMid G
  pi := qMid G
  injective_iota := G.V1.injective_iota.comp G.H0.injective_iota
  surjective_pi := by
    intro x
    obtain ⟨c,hc⟩ := G.V1.surjective_pi x.val.1
    have hz : G.V2.pi.toHom (x.val.2 - G.H1.pi.toHom c) = 0 := by
      rw [map_sub, ← G.comm_11, hc, pull_eq G x, sub_self]
    obtain ⟨b,hb⟩ := (G.V2.exact _).mp hz
    obtain ⟨a,ha⟩ := G.H0.surjective_pi b
    refine ⟨c + G.V1.iota.toHom a, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change G.V1.pi.toHom (c + G.V1.iota.toHom a) = x.val.1
      rw [map_add, seq_zero, add_zero, hc]
    · change G.H1.pi.toHom (c + G.V1.iota.toHom a) = x.val.2
      rw [map_add, ← G.comm_01, ha, hb]
      abel
  exact := by
    intro c
    constructor
    · intro h
      have h1 : G.V1.pi.toHom c = 0 := congrArg (fun x : P G => x.val.1) h
      have h2 : G.H1.pi.toHom c = 0 := congrArg (fun x : P G => x.val.2) h
      obtain ⟨a,ha⟩ := (G.V1.exact _).mp h1
      rw [← ha, ← G.comm_01] at h2
      have h3 : G.H0.pi.toHom a = 0 := G.V2.injective_iota (by rw [h2, map_zero])
      obtain ⟨b,hb⟩ := (G.H0.exact _).mp h3
      exact ⟨b, by change G.V1.iota.toHom (G.H0.iota.toHom b) = c; rw [hb, ha]⟩
    · rintro ⟨b,hb⟩
      rw [← hb]
      apply Subtype.ext
      apply Prod.ext
      · change G.V1.pi.toHom (G.V1.iota.toHom (G.H0.iota.toHom b)) = 0
        exact seq_zero G.V1 _
      · change G.H1.pi.toHom (G.V1.iota.toHom (G.H0.iota.toHom b)) = 0
        rw [← G.comm_01, seq_zero, map_zero]

def eL : SESMorphism (E G) G.H2 where
  fI := fstH
  fA := pL G
  fQ := CStarHom.id _
  comm_left := fun _ => rfl
  comm_right := fun _ => rfl

def eR : SESMorphism (E G) G.V2 where
  fI := sndH
  fA := pR G
  fQ := CStarHom.id _
  comm_left := fun _ => rfl
  comm_right := pull_eq G

def hL : SESMorphism G.V0 (E' G) where
  fI := CStarHom.id _
  fA := G.H1.iota
  fQ := (jD G).comp inlH
  comm_left := fun x => (G.comm_00 x).symm
  comm_right := by
    intro a
    apply Subtype.ext
    apply Prod.ext
    · exact G.comm_10 a
    · change G.V2.iota.toHom 0 = G.H1.pi.toHom (G.H1.iota.toHom a)
      rw [map_zero, seq_zero]

def hR : SESMorphism G.H0 (E' G) where
  fI := CStarHom.id _
  fA := G.V1.iota
  fQ := (jD G).comp inrH
  comm_left := fun _ => rfl
  comm_right := by
    intro a
    apply Subtype.ext
    apply Prod.ext
    · change G.H2.iota.toHom 0 = G.V1.pi.toHom (G.V1.iota.toHom a)
      rw [map_zero, seq_zero]
    · exact G.comm_01 a

end

end OMA.Aux_mo_185471

open OMA.S_mo_185471 OMA.Aux_mo_185471 in
theorem OMA.solution : type_of% @OMA.S_mo_185471.main := by
  intro K G
  constructor
  · intro g
    let x := K.delta1 (E G) g
    have hx : K.map0 (jD G) x = 0 :=
      (K.exact_K0_left (E G) x).mpr ⟨g,rfl⟩
    have xl := K.delta1_natural (eL G) g
    have xr := K.delta1_natural (eR G) g
    change K.map0 fstH x = K.delta1 G.H2 (K.map1 (CStarHom.id _) g) at xl
    change K.map0 sndH x = K.delta1 G.V2 (K.map1 (CStarHom.id _) g) at xr
    rw [K.map1_id] at xl xr
    have hdec := decomp0 K x
    rw [xl, xr] at hdec
    rw [hdec, map_add] at hx
    have hl := K.delta0_natural (hL G) (K.delta1 G.H2 g)
    have hr := K.delta0_natural (hR G) (K.delta1 G.V2 g)
    change K.map1 (CStarHom.id _) (K.delta0 G.V0 (K.delta1 G.H2 g)) =
      K.delta0 (E' G) (K.map0 ((jD G).comp inlH) (K.delta1 G.H2 g)) at hl
    change K.map1 (CStarHom.id _) (K.delta0 G.H0 (K.delta1 G.V2 g)) =
      K.delta0 (E' G) (K.map0 ((jD G).comp inrH) (K.delta1 G.V2 g)) at hr
    rw [K.map1_id, K.map0_comp] at hl hr
    have h := congrArg (K.delta0 (E' G)) hx
    rw [map_add, map_zero, ← hl, ← hr] at h
    exact eq_neg_of_add_eq_zero_left h
  · intro g
    let x := K.delta0 (E G) g
    have hx : K.map1 (jD G) x = 0 :=
      (K.exact_K1_left (E G) x).mpr ⟨g,rfl⟩
    have xl := K.delta0_natural (eL G) g
    have xr := K.delta0_natural (eR G) g
    change K.map1 fstH x = K.delta0 G.H2 (K.map0 (CStarHom.id _) g) at xl
    change K.map1 sndH x = K.delta0 G.V2 (K.map0 (CStarHom.id _) g) at xr
    rw [K.map0_id] at xl xr
    have hdec := decomp1 K x
    rw [xl, xr] at hdec
    rw [hdec, map_add] at hx
    have hl := K.delta1_natural (hL G) (K.delta0 G.H2 g)
    have hr := K.delta1_natural (hR G) (K.delta0 G.V2 g)
    change K.map0 (CStarHom.id _) (K.delta1 G.V0 (K.delta0 G.H2 g)) =
      K.delta1 (E' G) (K.map1 ((jD G).comp inlH) (K.delta0 G.H2 g)) at hl
    change K.map0 (CStarHom.id _) (K.delta1 G.H0 (K.delta0 G.V2 g)) =
      K.delta1 (E' G) (K.map1 ((jD G).comp inrH) (K.delta0 G.V2 g)) at hr
    rw [K.map0_id, K.map1_comp] at hl hr
    have h := congrArg (K.delta1 (E' G)) hx
    rw [map_add, map_zero, ← hl, ← hr] at h
    exact eq_neg_of_add_eq_zero_left h
