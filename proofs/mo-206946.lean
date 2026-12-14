import OMAStatements.S_mo_206946

namespace OMAD206946
open OMA.S_mo_206946

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

def inK : DihedralGroup 4 → Bool
  | .r i => i.val % 2 == 0
  | .sr i => i.val % 2 == 0

def chi : DihedralGroup 4 → (ZMod 3)ˣ
  | .r i => if i = 0 then 1 else -1
  | .sr i => if i = 0 then -1 else 1

lemma inK_mul : ∀ g h : DihedralGroup 4, inK g = true → inK h = true →
    inK (g * h) = true := by
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide

lemma inK_inv : ∀ g : DihedralGroup 4, inK g = true → inK g⁻¹ = true := by
  rintro (i | i) <;> fin_cases i <;> decide

lemma chi_mul : ∀ g h : DihedralGroup 4, inK g = true → inK h = true →
    chi (g * h) = chi g * chi h := by
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide

def K : Subgroup (DihedralGroup 4) where
  carrier := {g | inK g = true}
  mul_mem' := fun ha hb => inK_mul _ _ ha hb
  one_mem' := rfl
  inv_mem' := fun ha => inK_inv _ ha

def phi : F →* DihedralGroup 4 :=
  FreeGroup.lift (fun n => if n = 0 then DihedralGroup.r 1 else DihedralGroup.sr 0)

def L : Subgroup F := K.comap phi

lemma L_fi : L.FiniteIndex := by
  have : Finite (DihedralGroup 4) := by
    let j : DihedralGroup 4 → Bool × Fin 4 := fun g => match g with
      | .r i => (false, i)
      | .sr i => (true, i)
    apply Finite.of_injective j
    rintro (x | x) (y | y) h <;> dsimp [j] at h <;> cases h <;> rfl
  constructor
  change (K.comap phi).index ≠ 0
  rw [Subgroup.index_comap, Subgroup.relIndex]
  exact Subgroup.index_ne_zero_of_finite

def u : L →* (ZMod 3)ˣ where
  toFun x := chi (phi x)
  map_one' := by
    change chi (phi 1) = 1
    rw [map_one]
    rfl
  map_mul' x y := by
    change chi (phi ((x : F) * y)) = _
    rw [map_mul]
    exact chi_mul _ _ x.2 y.2

def sigma : L →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 3) :=
  (Units.map (Matrix.scalar (Fin 1) : ZMod 3 →+* Matrix (Fin 1) (Fin 1) (ZMod 3)).toMonoidHom).comp u

abbrev V := Fin 1 → ZMod 3

lemma act_eq (x : L) (v : V) : act sigma x v = (↑(u x) : ZMod 3) • v := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change (Matrix.scalar (Fin 1) (↑(u x) : ZMod 3)).mulVec v 0 = (↑(u x) : ZMod 3) * v 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.scalar_apply]

lemma irred : IsIrred sigma := by
  refine ⟨by norm_num, fun W _ => ?_⟩
  by_cases h : W = ⊥
  · exact Or.inl h
  · right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have h0 : v 0 ≠ 0 := by
      intro hz
      apply hv0
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simpa [hi] using hz
    rw [eq_top_iff]
    intro w _
    have hw : (w 0 * (v 0)⁻¹) • v = w := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change w 0 * (v 0)⁻¹ * v 0 = w 0
      rw [mul_assoc, inv_mul_cancel₀ h0, mul_one]
    rw [← hw]
    exact W.smul_mem _ hv

lemma sq_mem (x : L) (hx : (↑(u x) : ZMod 3) = -1) :
    (x : F) * x ∈ M sigma := by
  refine ⟨(x * x).2, fun f hf => ?_⟩
  change f (x * x) = 0
  rw [hf x x, act_eq, hx, neg_one_smul, add_neg_cancel]

lemma cube_mem (x : L) (hx : (↑(u x) : ZMod 3) = 1) :
    (x : F) * ((x : F) * x) ∈ M sigma := by
  refine ⟨(x * (x * x)).2, fun f hf => ?_⟩
  change f (x * (x * x)) = 0
  rw [hf x (x * x), hf x x, act_eq, act_eq, hx, one_smul, one_smul]
  funext i
  change f x i + (f x i + f x i) = 0
  calc
    _ = (3 : ZMod 3) * f x i := by ring
    _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul]

lemma generates : Subgroup.closure (M sigma ∪ {FreeGroup.of 0}) = ⊤ := by
  let a : F := FreeGroup.of 0
  let S := Subgroup.closure (M sigma ∪ {a})
  have ha : a ∈ S := Subgroup.subset_closure (Or.inr rfl)
  change S = ⊤
  rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨n, rfl⟩
  by_cases hn : n = 0
  · simpa [hn] using ha
  let b : F := FreeGroup.of n
  let c := a * b * a⁻¹
  have hpa : phi a = DihedralGroup.r 1 := by simp [a, phi]
  have hpb : phi b = DihedralGroup.sr 0 := by simp [b, phi, hn]
  have hpc : phi c = DihedralGroup.sr 2 := by
    simp only [c, map_mul, map_inv, hpa, hpb]
    decide
  have hb : b ∈ L := by
    change inK (phi b) = true
    rw [hpb]
    rfl
  have hc : c ∈ L := by
    change inK (phi c) = true
    rw [hpc]
    rfl
  have hb2 : b * b ∈ S := Subgroup.subset_closure (Or.inl (sq_mem ⟨b, hb⟩ (by
    change (↑(chi (phi b)) : ZMod 3) = -1
    rw [hpb]
    rfl)))
  have hc3 : c * (c * c) ∈ S := Subgroup.subset_closure (Or.inl (cube_mem ⟨c, hc⟩ (by
    change (↑(chi (phi c)) : ZMod 3) = 1
    rw [hpc]
    rfl)))
  have hb3 : b * (b * b) ∈ S := by
    have hh := S.mul_mem (S.mul_mem (S.inv_mem ha) hc3) ha
    simpa [c, mul_assoc] using hh
  have hh := S.mul_mem hb3 (S.inv_mem hb2)
  simpa [mul_assoc] using hh

end OMAD206946

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206946.main) := by
  intro H
  exact H 3 1 OMAD206946.L OMAD206946.sigma Nat.prime_three OMAD206946.L_fi
    OMAD206946.irred ⟨FreeGroup.of 0, OMAD206946.generates⟩
