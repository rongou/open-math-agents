import OMAStatements.S_mo_252279
import Mathlib

open OMA.S_mo_252279
open Finsupp

namespace OMA.P_mo_252279

noncomputable def e {m n : ℕ} (a : Fin m → Fin n) : TensorSpace m n := single a 1

lemma extE {m n : ℕ} {f g : Module.End ℚ (TensorSpace m n)}
    (h : ∀ a, f (e a) = g (e a)) : f = g := by
  apply Finsupp.lhom_ext
  intro a b
  have hb : single a b = b • e a := by simp [e, Finsupp.smul_single]
  rw [hb, map_smul, map_smul]
  exact congrArg (b • ·) (h a)

def l {m : ℕ} (i : Fin (m-1)) : Fin m := ⟨i.val, by omega⟩
def r {m : ℕ} (i : Fin (m-1)) : Fin m := ⟨i.val+1, by omega⟩

lemma lr {m : ℕ} (i : Fin (m-1)) : l i ≠ r i := by
  intro h
  have := congrArg Fin.val h
  dsimp [l,r] at this
  omega

lemma sl {m n : ℕ} (i : Fin (m-1)) (a : Fin m → Fin n) :
    swapIdx i a (l i) = a (r i) := by simp [swapIdx,l,r]
lemma sr {m n : ℕ} (i : Fin (m-1)) (a : Fin m → Fin n) :
    swapIdx i a (r i) = a (l i) := by simp [swapIdx,l,r]
lemma so {m n : ℕ} (i : Fin (m-1)) (a : Fin m → Fin n) {k : Fin m}
    (h : k ≠ l i) (h' : k ≠ r i) : swapIdx i a k = a k :=
  congrArg a (Equiv.swap_apply_of_ne_of_ne h h')

lemma ss {m n : ℕ} (i : Fin (m-1)) (a : Fin m → Fin n) :
    swapIdx i (swapIdx i a) = a := by
  funext k
  simp [swapIdx, Equiv.swap_apply_self]

lemma se {m n : ℕ} (i : Fin (m-1)) (a : Fin m → Fin n)
    (h : a (l i) = a (r i)) : swapIdx i a = a := by
  funext k
  by_cases hk : k = l i
  · subst k; rw [sl, h]
  by_cases hk' : k = r i
  · subst k; rw [sr, h]
  exact so i a hk hk'

lemma re {m n : ℕ} (q : ℚ) (i : Fin (m-1)) (a : Fin m → Fin n) :
    jimboCheckR q m n i (e a) =
    if a (l i) = a (r i) then q • e a else
    if a (l i) < a (r i) then e (swapIdx i a) + (q-q⁻¹) • e a else e (swapIdx i a) := by
  simp [jimboCheckR, e, Finsupp.lsum_single, l,r, Finsupp.smul_single]

lemma quad (q : ℚ) (hq : q ≠ 0) (m n : ℕ) (i : Fin (m-1)) :
    jimboCheckR q m n i * jimboCheckR q m n i =
      (q-q⁻¹) • jimboCheckR q m n i + 1 := by
  apply extE
  intro a
  rcases lt_trichotomy (a (l i)) (a (r i)) with h|h|h
  all_goals
    simp [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, re, sl, sr, ss, * , ne_of_lt, ne_of_gt, not_lt_of_ge, not_lt_of_gt]
  all_goals
    match_scalars <;> (try field_simp) <;> ring

lemma braid (q : ℚ) (hq : q ≠ 0) (m n : ℕ) (i j : Fin (m-1)) (hij : i.val+1=j.val) :
    jimboCheckR q m n i * jimboCheckR q m n j * jimboCheckR q m n i =
      jimboCheckR q m n j * jimboCheckR q m n i * jimboCheckR q m n j := by
  have hmid : r i = l j := Fin.ext hij
  have h1 : l i ≠ l j := by intro h; have := congrArg Fin.val h; dsimp [l] at this; omega
  have h2 : l i ≠ r j := by intro h; have := congrArg Fin.val h; dsimp [l,r] at this; omega
  have h3 : r j ≠ l j := (lr j).symm
  have si (a : Fin m → Fin n) : swapIdx i a (r j) = a (r j) :=
    so i a h2.symm (by rw [hmid]; exact h3)
  have sj (a : Fin m → Fin n) : swapIdx j a (l i) = a (l i) := so j a h1 h2
  have sim (a : Fin m → Fin n) : swapIdx i a (l j) = a (l i) := by rw [← hmid, sr]
  have sjm (a : Fin m → Fin n) : swapIdx j a (r i) = a (r j) := by rw [hmid, sl]
  have sb (a : Fin m → Fin n) :
      swapIdx i (swapIdx j (swapIdx i a)) = swapIdx j (swapIdx i (swapIdx j a)) := by
    funext k
    by_cases h : k = l i
    · subst k; simp [sl,sr,si,sj,sim,sjm,hmid]
    by_cases h' : k = l j
    · subst k; simp [sl,sr,si,sj,sim,sjm,hmid]
    by_cases h'' : k = r j
    · subst k; simp [sl,sr,si,sj,sim,sjm,hmid]
    simp [so, h,h',h'',hmid]
  apply extE
  intro a
  rcases lt_trichotomy (a (l i)) (a (l j)) with hab|hab|hab <;>
    rcases lt_trichotomy (a (l j)) (a (r j)) with hbc|hbc|hbc <;>
    rcases lt_trichotomy (a (l i)) (a (r j)) with hac|hac|hac
  all_goals try omega
  all_goals
    simp [Module.End.mul_apply, re, sl,sr,si,sj,sim,sjm,hmid, ss,sb,se,
      hab,hbc,hac, ne_of_lt, ne_of_gt, not_lt_of_ge, not_lt_of_gt]
  all_goals try { match_scalars <;> (try field_simp) <;> ring }

lemma far (q : ℚ) (m n : ℕ) (i j : Fin (m-1)) (hij : i.val+1<j.val) :
    jimboCheckR q m n i * jimboCheckR q m n j =
      jimboCheckR q m n j * jimboCheckR q m n i := by
  have h1 : l i ≠ l j := by intro h; have := congrArg Fin.val h; dsimp [l] at this; omega
  have h2 : l i ≠ r j := by intro h; have := congrArg Fin.val h; dsimp [l,r] at this; omega
  have h3 : r i ≠ l j := by intro h; have := congrArg Fin.val h; dsimp [l,r] at this; omega
  have h4 : r i ≠ r j := by intro h; have := congrArg Fin.val h; dsimp [r] at this; omega
  have sc (a : Fin m → Fin n) : swapIdx i (swapIdx j a) = swapIdx j (swapIdx i a) := by
    funext k
    by_cases h : k = l i
    · subst k; simp [sl,so,h1,h2,h3,h4]
    by_cases h' : k = r i
    · subst k; simp [sr,so,h1,h2,h3,h4]
    by_cases h'' : k = l j
    · subst k; simp [sl,so,h1.symm,h2.symm,h3.symm,h4.symm]
    by_cases h''' : k = r j
    · subst k; simp [sr,so,h1.symm,h2.symm,h3.symm,h4.symm]
    simp [so,h,h',h'',h''']
  apply extE
  intro a
  rcases lt_trichotomy (a (l i)) (a (r i)) with hi|hi|hi <;>
    rcases lt_trichotomy (a (l j)) (a (r j)) with hj|hj|hj <;>
    simp [Module.End.mul_apply, re, so, h1,h2,h3,h4,h1.symm,h2.symm,h3.symm,h4.symm,
      hi,hj, ne_of_lt, ne_of_gt, not_lt_of_ge, not_lt_of_gt,sc] <;> try module

lemma rep (q : ℚ) (hq : q ≠ 0) (m n : ℕ) :
    ∃ Φ : HeckeAlg q m →ₐ[ℚ] Module.End ℚ (TensorSpace m n),
      ∀ i, Φ (heckeGen q m i) = jimboCheckR q m n i := by
  let f := FreeAlgebra.lift ℚ (jimboCheckR q m n)
  have hf : ∀ ⦃x y⦄, HeckeRel q m x y → f x = f y := by
    intro x y h
    cases h
    · simpa [f] using quad q hq m n _
    · simpa [f] using braid q hq m n _ _ (by assumption)
    · simpa [f] using far q m n _ _ (by assumption)
  exact ⟨RingQuot.liftAlgHom ℚ ⟨f,hf⟩, fun i => by simp [heckeGen,f]⟩

@[simp] lemma pair0 {α : Type} (x y : α) : pair2 x y 0 = x := rfl
@[simp] lemma pair1 {α : Type} (x y : α) : pair2 x y 1 = y := rfl

lemma pair_eta {α : Type} (a : Fin 2 → α) : a = pair2 (a 0) (a 1) := by
  funext k; fin_cases k <;> rfl

lemma pswap {n : ℕ} (x y : Fin n) : swapIdx (0 : Fin (2-1)) (pair2 x y) = pair2 y x := by
  funext k; fin_cases k <;> rfl

lemma rpair (q : ℚ) (x y : Fin 2) :
    jimboCheckR q 2 2 0 (e (pair2 x y)) =
    if x=y then q • e (pair2 x y) else
      if x<y then e (pair2 y x) + (q-q⁻¹) • e (pair2 x y) else e (pair2 y x) := by
  rw [re, pswap]
  rfl

lemma epair (q : ℚ) (x y : Fin 2) :
    uqsl2DeltaE q (e (pair2 x y)) =
      (if x=1 then e (pair2 0 y) else 0) +
      (if y=1 then (if x=0 then q else q⁻¹) • e (pair2 x 0) else 0) := by
  fin_cases x <;> fin_cases y <;> norm_num [uqsl2DeltaE, e, lsum_single, Finsupp.smul_single]

lemma fpair (q : ℚ) (x y : Fin 2) :
    uqsl2DeltaF q (e (pair2 x y)) =
      (if x=0 then (if y=0 then q⁻¹ else q) • e (pair2 1 y) else 0) +
      (if y=0 then e (pair2 x 1) else 0) := by
  by_cases h : y=0 <;> simp [uqsl2DeltaF, e, lsum_single, Finsupp.smul_single,h]

lemma opair (x y : Fin 3) : orthoE (e (pair2 x y)) =
    if x=y then e (pair2 0 0) + e (pair2 1 1) + e (pair2 2 2) else 0 := by
  by_cases h : x=y <;> simp [orthoE,e,lsum_single,h]

lemma spair (x y : Fin 3) : swap3 (e (pair2 x y)) = e (pair2 y x) := by
  simp [swap3,e,lsum_single]

end OMA.P_mo_252279

open OMA.P_mo_252279

theorem OMA.solution : type_of% @OMA.S_mo_252279.main := by
  refine ⟨rep, ?_, ?_, ?_⟩
  · intro A _ _ q X Y hx hy hb u v
    simp only [baxterR, smul_sub, sub_sub_eq_add_sub, sub_mul, mul_sub, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
    rw [← pow_two X, ← pow_two Y, hx, hy, hb]
    module
  · intro q hq
    constructor <;> apply extE <;> intro a
    all_goals
      rw [pair_eta a]
      generalize a 0 = x
      generalize a 1 = y
      fin_cases x <;> fin_cases y <;>
        norm_num [Module.End.mul_apply,rpair,epair,fpair] <;>
        match_scalars <;> (try field_simp) <;> ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    all_goals try
      apply extE
      intro a
      rw [pair_eta a]
      generalize a 0 = x
      generalize a 1 = y
      fin_cases x <;> fin_cases y <;>
        norm_num [Module.End.mul_apply, LinearMap.smul_apply,opair,spair] <;> module
    intro a b c h
    have h₁ := congrArg (fun f : Module.End ℚ (TensorSpace 2 3) => f (e (pair2 0 1)) (pair2 0 1)) h
    have h₂ := congrArg (fun f : Module.End ℚ (TensorSpace 2 3) => f (e (pair2 0 1)) (pair2 1 0)) h
    have h₃ := congrArg (fun f : Module.End ℚ (TensorSpace 2 3) => f (e (pair2 0 0)) (pair2 1 1)) h
    have pinj (x y z w : Fin 3) : pair2 x y = pair2 z w ↔ x=z ∧ y=w := by
      constructor
      · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨rfl,rfl⟩; rfl
    norm_num [Module.End.one_apply, LinearMap.add_apply, LinearMap.smul_apply,opair,spair] at h₁ h₂ h₃
    norm_num [e, Finsupp.single_apply, pinj] at h₁ h₂ h₃
    have hh : (2 : Fin 3) ≠ 1 := by decide
    exact ⟨h₁,h₂,by simpa [hh] using h₃⟩
