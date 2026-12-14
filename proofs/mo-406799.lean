import OMAStatements.S_mo_406799
import Mathlib

open OMA.S_mo_406799

namespace OMA.P_mo_406799

open PresentedGroup

theorem hnn_univ {H G : Type} [Group H] [Group G] {A B : Subgroup H}
    {φ : A ≃* B} (f : H →* G) (t : G)
    (h : ∀ a : A, t * f a.1 * t⁻¹ = f (φ a).1) :
    ∃ F : HNNGroup H A B φ →* G,
      (∀ x, F (of (some x)) = f x) ∧ F (hnnStable φ) = t := by
  let F := PresentedGroup.toGroup (rels := hnnRels H A B φ)
    (f := fun o => o.elim t f) (by
      rintro r (⟨x,y,rfl⟩ | ⟨a,rfl⟩)
      · simp
      · simp [h a])
  exact ⟨F, fun x => by simp [F], by simp [F, hnnStable]⟩

theorem hnn_embed (H : Type) [Group H] (A B : Subgroup H) (φ : A ≃* B) :
    ∃ ι : H →* HNNGroup H A B φ,
      (∀ h : H, ι h = of (some h)) ∧ Function.Injective ι ∧
      (∀ a : A, hnnStable φ * ι a.1 * (hnnStable φ)⁻¹ = ι (φ a).1) := by
  have hm (x y : H) : (of (rels := hnnRels H A B φ) (some x)) * of (some y) =
      of (some (x * y)) := by
    have hr := one_of_mem (rels := hnnRels H A B φ)
      (show _ ∈ hnnRels H A B φ from Or.inl ⟨x,y,rfl⟩)
    simp only [map_mul, map_inv] at hr
    exact eq_of_mul_inv_eq_one hr
  let ι : H →* HNNGroup H A B φ :=
    { toFun := fun x => of (some x)
      map_one' := by
        apply mul_left_cancel (a := of (some (1 : H)))
        simpa using (hm 1 1).symm.symm
      map_mul' := fun x y => (hm x y).symm }
  obtain ⟨F,hF,_⟩ := hnn_univ (φ := φ) HNNExtension.of HNNExtension.t
    (fun a => (HNNExtension.equiv_eq_conj (φ := φ) a).symm)
  refine ⟨ι, fun x => rfl, ?_, ?_⟩
  · intro x y hxy
    apply HNNExtension.of_injective (φ := φ)
    change of (some x) = of (some y) at hxy
    simpa only [hF] using congrArg F hxy
  · intro a
    have hr := one_of_mem (rels := hnnRels H A B φ)
      (show _ ∈ hnnRels H A B φ from Or.inr ⟨a,rfl⟩)
    simp only [map_mul, map_inv] at hr
    exact eq_of_mul_inv_eq_one hr

theorem cut_lift {g k : ℕ} {m : Fin k → ℕ} {G : Type} [Group G]
    (f : CutGen g k → G) (h : ∀ j, f (.c j) ^ m j = 1) :
    ∃ F : CutOrbifoldGroup g k m →* G, ∀ x, F (of x) = f x := by
  exact ⟨PresentedGroup.toGroup (f := f) (by rintro r ⟨j,rfl⟩; simpa using h j),
    fun _ => PresentedGroup.toGroup.of _⟩

theorem cone_rel {g k : ℕ} (m : Fin k → ℕ) (j : Fin k) :
    (of (rels := cutRels g k m) (.c j)) ^ m j = 1 := by
  simpa only [← map_pow, PresentedGroup.of] using
    (one_of_mem (rels := cutRels g k m) ⟨j,rfl⟩)

def tailProd {g k : ℕ} {G : Type} [Group G] (a b : Fin g → G) (c : Fin k → G) : G :=
  ((List.finRange g).map fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod *
  ((List.finRange k).map c).prod

theorem cut_eval {g k : ℕ} {G : Type} [Group G] (F : FreeGroup (CutGen g k) →* G) :
    F (cutTailWord g k) =
      tailProd (fun i => F (FreeGroup.of (.a i))) (fun i => F (FreeGroup.of (.b i)))
        (fun j => F (FreeGroup.of (.c j))) := by
  simp [cutTailWord, tailProd, fgComm, map_list_prod, List.map_map, Function.comp_def]

theorem orb_eval {g k : ℕ} {G : Type} [Group G] (F : FreeGroup (OrbGen g k) →* G) :
    F (orbTailWord g k) =
      tailProd (fun i => F (FreeGroup.of (.a i))) (fun i => F (FreeGroup.of (.b i)))
        (fun j => F (FreeGroup.of (.c j))) := by
  simp [orbTailWord, tailProd, fgComm, map_list_prod, List.map_map, Function.comp_def]

theorem cut_eval_mk {g k : ℕ} {m : Fin k → ℕ} {G : Type} [Group G]
    (F : CutOrbifoldGroup g k m →* G) :
    F (QuotientGroup.mk (cutTailWord g k)) =
      tailProd (fun i => F (of (.a i))) (fun i => F (of (.b i))) (fun j => F (of (.c j))) :=
  cut_eval (F.comp (PresentedGroup.mk _))

theorem cycle_eq {G : Type} [Group G] (x : G) (hx : HasInfiniteOrder x) :
    ∃ E : Multiplicative ℤ ≃* Subgroup.closure ({x} : Set G),
      ∀ n : ℤ, (E (Multiplicative.ofAdd n)).1 = x ^ n := by
  let F : Multiplicative ℤ →* Subgroup.closure ({x} : Set G) :=
    (zpowersHom G x).codRestrict _ (by
      intro n
      rw [← Subgroup.zpowers_eq_closure]
      exact ⟨n.toAdd,rfl⟩)
  have hF : Function.Bijective F := by
    constructor
    · intro n m h
      have hh : x ^ n.toAdd = x ^ m.toAdd := congrArg Subtype.val h
      apply Multiplicative.toAdd.injective
      by_contra hn
      apply hx (n.toAdd - m.toAdd) (sub_ne_zero.mpr hn)
      rw [zpow_sub, hh, mul_inv_cancel]
    · intro y
      have hy : y.1 ∈ Subgroup.zpowers x := by rw [Subgroup.zpowers_eq_closure]; exact y.2
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact ⟨Multiplicative.ofAdd n, Subtype.ext hn⟩
  exact ⟨MulEquiv.ofBijective F hF, fun _ => rfl⟩

end OMA.P_mo_406799

open OMA.P_mo_406799 PresentedGroup

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_406799.main := by
  classical
  refine ⟨hnn_embed, ?_⟩
  intro g k m hm
  let u := cutLeft g k m
  let v := cutRight g k m
  let W : CutOrbifoldGroup g k m := QuotientGroup.mk (cutTailWord g k)
  have hvdef : v = u * W⁻¹ := rfl
  change HasInfiniteOrder u ∧ HasInfiniteOrder v ∧ _
  obtain ⟨d,hd⟩ := cut_lift (g := g) (m := m) (G := Multiplicative ℤ)
    (fun x => match x with | .a0 => Multiplicative.ofAdd (-1) | _ => 1) (by simp)
  have hW : d W = 1 := by
    rw [show d W = _ from cut_eval_mk d]
    simp [tailProd, hd]
  have du : d u = Multiplicative.ofAdd 1 := by
    change d ((of (rels := cutRels g k m) .a0)⁻¹) = _
    rw [map_inv d, hd]
    rfl
  have dv : d v = Multiplicative.ofAdd 1 := by rw [hvdef, map_mul d, map_inv d, du, hW]; simp
  have hinf (x : CutOrbifoldGroup g k m) (hx : d x = Multiplicative.ofAdd 1) :
      HasInfiniteOrder x := by
    intro n hn he
    have he' := congrArg d he
    rw [map_zpow d, hx, map_one d] at he'
    apply hn
    simpa [Int.toAdd_zpow] using congrArg Multiplicative.toAdd he'
  have hu := hinf u du
  have hv := hinf v dv
  obtain ⟨Eu,hEu⟩ := cycle_eq u hu
  obtain ⟨Ev,hEv⟩ := cycle_eq v hv
  let φ := Eu.symm.trans Ev
  have hφ : (φ ⟨u, Subgroup.subset_closure rfl⟩).1 = v := by
    have h : Eu (Multiplicative.ofAdd 1) = ⟨u, Subgroup.subset_closure rfl⟩ := by
      ext
      simp [hEu]
    rw [← h]
    simp [φ, hEv]
  obtain ⟨ι,hι,hi,hconj⟩ := hnn_embed _ _ _ φ
  have horb (j : Fin k) : (of (rels := orbRels g k m) (.c j)) ^ m j = 1 := by
    simpa only [← map_pow, PresentedGroup.of] using
      (one_of_mem (rels := orbRels g k m) (Or.inr ⟨j,rfl⟩))
  obtain ⟨C,hC⟩ := cut_lift (m := m) (fun x => of (rels := orbRels g k m) (cutToOrbGen x))
    (by simpa [cutToOrbGen] using horb)
  let b := of (rels := orbRels g k m) .b0
  let a := of (rels := orbRels g k m) .a0
  have hrel : a * b * a⁻¹ * b⁻¹ * C W = 1 := by
    have h := one_of_mem (rels := orbRels g k m)
      (show _ ∈ orbRels g k m from Or.inl rfl)
    change PresentedGroup.mk _ (fgComm (FreeGroup.of .a0) (FreeGroup.of .b0) * orbTailWord g k) = 1 at h
    rw [map_mul, orb_eval] at h
    rw [show C W = _ from cut_eval_mk C]
    simp only [hC, cutToOrbGen]
    simpa [a,b,fgComm, PresentedGroup.of] using h
  have hcu : C u = a⁻¹ := by
    change C ((of (rels := cutRels g k m) .a0)⁻¹) = _
    rw [map_inv C, hC]
    rfl
  have hcv : C v = a⁻¹ * (C W)⁻¹ := by rw [hvdef, map_mul C, hcu, map_inv C]
  have hb : b * C u * b⁻¹ = C v := by
    rw [hcu,hcv]
    calc
      _ = a⁻¹ * (a * b * a⁻¹ * b⁻¹ * C W) * (C W)⁻¹ := by group
      _ = _ := by rw [hrel]; simp
  obtain ⟨P,hP,hPb⟩ := hnn_univ (φ := φ) C b (by
    intro x
    have hx : x.1 ∈ Subgroup.zpowers u := by rw [Subgroup.zpowers_eq_closure]; exact x.2
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hx
    have he : x = (⟨u,Subgroup.subset_closure rfl⟩ : Subgroup.closure {u}) ^ n :=
      Subtype.ext hn.symm
    rw [he, map_zpow]
    simp only [Subgroup.coe_zpow, map_zpow, hφ]
    change MulAut.conj b (C u ^ n) = C v ^ n
    rw [map_zpow]
    exact congrArg (fun y => y ^ n) hb)
  let f : OrbGen g k → HNNGroup _ _ _ φ := fun x =>
    match x with
    | .a0 => ι (of .a0)
    | .b0 => hnnStable φ
    | .a i => ι (of (.a i))
    | .b i => ι (of (.b i))
    | .c j => ι (of (.c j))
  have hcon := hconj ⟨u, Subgroup.subset_closure rfl⟩
  rw [hφ] at hcon
  have htu : ι u = (ι (of .a0))⁻¹ := map_inv ι _
  have htv : ι v = (ι (of .a0))⁻¹ * (ι W)⁻¹ := by
    refine (congrArg ι hvdef).trans ?_
    rw [map_mul ι, htu, map_inv ι]
  have hfrel : ∀ r ∈ orbRels g k m, FreeGroup.lift f r = 1 := by
    rintro r (rfl | ⟨j,rfl⟩)
    · rw [map_mul, orb_eval]
      simp only [fgComm,map_mul,map_inv,FreeGroup.lift_apply_of,f]
      rw [← show ι W = _ from cut_eval_mk ι]
      calc
        _ = ι (of .a0) * (hnnStable φ * (ι (of .a0))⁻¹ * (hnnStable φ)⁻¹) * ι W := by group
        _ = 1 := by rw [← htu, hcon, htv]; group
    · rw [map_pow, FreeGroup.lift_apply_of]
      change (ι (of (.c j))) ^ m j = 1
      rw [← map_pow, cone_rel, map_one]
  let E := PresentedGroup.toGroup hfrel
  have hE (x : OrbGen g k) : E (of x) = f x := PresentedGroup.toGroup.of _
  have hEC : E.comp C = ι := by
    apply PresentedGroup.ext
    intro x
    cases x <;> simp [MonoidHom.comp_apply, hC, hE, f, cutToOrbGen]
  have hEC' (x : CutOrbifoldGroup g k m) : E (C x) = ι x :=
    DFunLike.congr_fun hEC x
  have hPE : P.comp E = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro x
    cases x <;> simp [MonoidHom.comp_apply, hE, f, hι, hP, hPb, hC, cutToOrbGen, b]
  have hEP : E.comp P = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro x
    cases x with
    | none => change E (P (hnnStable φ)) = _; rw [hPb]; rfl
    | some x => simp [MonoidHom.comp_apply,hP,hEC',hι]
  let e := MonoidHom.toMulEquiv E P hPE hEP
  refine ⟨hu,hv,φ,C,e,hφ,hC,?_,?_,rfl,?_⟩
  · intro x y hxy
    apply hi
    simpa only [hEC'] using congrArg E hxy
  · intro x
    exact (hEC' x).trans (hι x)
  · intro j
    refine ⟨horb j, ?_⟩
    intro r hr hrm he
    obtain ⟨D,hD⟩ := cut_lift (g := g) (m := m) (G := Multiplicative (ZMod (m j)))
      (fun x => match x with | .c i => if i = j then Multiplicative.ofAdd 1 else 1 | _ => 1) (by
        intro i
        by_cases h : i = j
        · subst i
          simp only [if_pos rfl]
          change (Multiplicative.ofAdd (1 : ZMod (m j))) ^ m j = 1
          change Multiplicative.ofAdd (m j • (1 : ZMod (m j))) = 1
          simp
        · simp [h])
    have hc : (C (of (.c j))) ^ r = 1 := by simpa [hC,cutToOrbGen] using he
    have hc' : (of (rels := cutRels g k m) (.c j)) ^ r = 1 := by
      apply hi
      rw [← hEC', map_pow C, hc, map_one E, map_one ι]
    have hd' := congrArg D hc'
    simp only [map_pow,map_one,hD,if_pos rfl] at hd'
    have hdvd : m j ∣ r := by
      have hh := orderOf_dvd_iff_pow_eq_one.mpr hd'
      simpa [show orderOf (Multiplicative.ofAdd (1 : ZMod (m j))) = m j from ZMod.addOrderOf_one _] using hh
    exact (not_le_of_gt hrm) (Nat.le_of_dvd hr hdvd)
