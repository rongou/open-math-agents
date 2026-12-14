import OMAStatements.S_mo_425175
import Mathlib.Tactic

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_425175_R1

open OMA.S_mo_425175

/-- The augmented ordinal endomorphism case, with disjoint ordinal sum and
pointwise order on monotone maps, in all finite sizes. -/
def H1 : Prop := IsStrict3Cat mndLData

/-- Strictness of the other two models and the specified Joyal embedding. -/
def H2 : Prop :=
  IsStrict3Cat adjLData ∧ IsStrict3Cat mndLCoData ∧
    ∃ J : Strict2Functor mndLCoData adjLData,
      J.mapObj PUnit.unit = .one ∧
      (∀ m : Nat, J.map1 (A := PUnit.unit) (B := PUnit.unit) m = m) ∧
      (∀ {m n} (α : mndLCoData.Hom2 (A := PUnit.unit) (B := PUnit.unit) m n),
        HEq (J.map2 α) (comndMap2 α))

/-- Representation of adjunctions and uniqueness of strict lifts. -/
def H3 : Prop :=
  ∀ (K : Strict3CatData), IsStrict3Cat K →
    (∀ (adj : AdjunctionIn K),
      ∃ Phi : Strict2Functor adjLData K,
        (Phi.mapObj .zero = adj.A ∧ Phi.mapObj .one = adj.B ∧
          HEq (Phi.map1 adjF) adj.F ∧ HEq (Phi.map1 adjG) adj.G ∧
          HEq (Phi.map2 adjEta) adj.eta ∧ HEq (Phi.map2 adjEps) adj.eps) ∧
        (∀ Phi' : Strict2Functor adjLData K,
          Phi'.mapObj .zero = adj.A → Phi'.mapObj .one = adj.B →
          HEq (Phi'.map1 adjF) adj.F → HEq (Phi'.map1 adjG) adj.G →
          HEq (Phi'.map2 adjEta) adj.eta → HEq (Phi'.map2 adjEps) adj.eps →
          Phi' = Phi)) ∧
    (∀ (Phi : Strict2Functor adjLData K) (Psi₁ Psi₂ : Strict3Functor adjLData K),
      Extends2Functor Phi Psi₁ → Extends2Functor Phi Psi₂ → Strict3FunctorEq Psi₁ Psi₂)

/-- The four extension criteria for a strict embedding with the specified Joyal action. -/
def H4 : Prop :=
  ∀ (J : Strict2Functor mndLCoData adjLData),
    J.mapObj PUnit.unit = .one →
    (∀ m : Nat, J.map1 (A := PUnit.unit) (B := PUnit.unit) m = m) →
    (∀ {m n} (α : mndLCoData.Hom2 (A := PUnit.unit) (B := PUnit.unit) m n),
      HEq (J.map2 α) (comndMap2 α)) →
    ∀ (K : Strict3CatData), IsStrict3Cat K → ∀ (Phi : Strict2Functor adjLData K),
      let E := ∃ Psi : Strict3Functor adjLData K, Extends2Functor Phi Psi
      (E ↔ HasFEtaRetractAdjoint Phi) ∧
      (E ↔ HasGEpsCoretractAdjoint Phi) ∧
      (E ↔ ∃ PsiM : Strict3Functor mndLData K,
        Extends2Functor (comp2Functor Phi mndEmbed2) PsiM) ∧
      (E ↔ ∃ PsiC : Strict3Functor mndLCoData K,
        Extends2Functor (comp2Functor Phi J) PsiC)

-- The combination uses one and the same Joyal embedding in all four criteria.
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_425175.main := by
  intro h₁ h₂ h₃ h₄
  obtain ⟨hadj, hco, J, hObj, hMap, hCell⟩ := h₂
  refine ⟨hadj, h₁, hco, J, hObj, hMap, hCell, ?_⟩
  intro K hK
  exact ⟨(h₃ K hK).1, (h₃ K hK).2, h₄ J hObj hMap hCell K hK⟩

private theorem ord_ext {m n : Nat} {f g : AdjHom2 .zero .zero m n}
    (h : ∀ i : Fin m, (f.toFun i).val = (g.toFun i).val) : f = g := by
  cases f with
  | mk f hf bf tf =>
    cases g with
    | mk g hg bg tg =>
      have e : f = g := funext (fun i => Fin.ext (h i))
      cases e
      rfl

private theorem ord_hext {m n m' n' : Nat} {f : AdjHom2 .zero .zero m n}
    {g : AdjHom2 .zero .zero m' n'} (hm : m = m') (hn : n = n')
    (h : ∀ (i : Fin m) (j : Fin m'), i.val = j.val →
      (f.toFun i).val = (g.toFun j).val) : HEq f g := by
  cases hm
  cases hn
  exact heq_of_eq (ord_ext (fun i => h i i rfl))

private theorem sum_left {a b c d : Nat} (f : AdjHom2 .zero .zero a b)
    (g : AdjHom2 .zero .zero c d) (i : Fin (a + c)) (j : Fin a)
    (e : i.val = j.val) : ((adjHcomp2 f g).toFun i).val = (f.toFun j).val := by
  have hi : i.val < a := e.symm ▸ j.isLt
  have hj : (⟨i.val, hi⟩ : Fin a) = j := Fin.ext e
  simp only [adjHcomp2, ordSize, dif_pos hi, hj]

private theorem sum_right {a b c d : Nat} (f : AdjHom2 .zero .zero a b)
    (g : AdjHom2 .zero .zero c d) (i : Fin (a + c)) (j : Fin c)
    (e : i.val = a + j.val) : ((adjHcomp2 f g).toFun i).val = b + (g.toFun j).val := by
  have hi : ¬ i.val < a := by omega
  have hj : ∀ h, (⟨i.val - a, h⟩ : Fin c) = j := fun h => Fin.ext (by
    change i.val - a = j.val
    omega)
  simp only [adjHcomp2, ordSize, dif_neg hi, hj]

private theorem sum_assoc {a b c d e f : Nat} (u : AdjHom2 .zero .zero a b)
    (v : AdjHom2 .zero .zero c d) (w : AdjHom2 .zero .zero e f) :
    HEq (adjHcomp2 (adjHcomp2 u v) w) (adjHcomp2 u (adjHcomp2 v w)) := by
  apply ord_hext (Nat.add_assoc a c e) (Nat.add_assoc b d f)
  intro i j hij
  have hi := i.isLt
  by_cases h₁ : i.val < a
  · let p : Fin a := ⟨i.val, h₁⟩
    let q : Fin (a + c) := ⟨i.val, by omega⟩
    rw [sum_left (adjHcomp2 u v) w i q rfl, sum_left u v q p rfl,
      sum_left u (adjHcomp2 v w) j p hij.symm]
  · by_cases h₂ : i.val < a + c
    · let p : Fin c := ⟨i.val - a, by omega⟩
      let q : Fin (a + c) := ⟨i.val, h₂⟩
      let r : Fin (c + e) := ⟨i.val - a, by omega⟩
      have hq : q.val = a + p.val := by dsimp [q, p]; omega
      have hj : j.val = a + r.val := by dsimp [r]; omega
      rw [sum_left (adjHcomp2 u v) w i q rfl, sum_right u v q p hq,
        sum_right u (adjHcomp2 v w) j r hj, sum_left v w r p rfl]
    · let p : Fin e := ⟨i.val - (a + c), by omega⟩
      let r : Fin (c + e) := ⟨i.val - a, by omega⟩
      have hp : i.val = (a + c) + p.val := by dsimp [p]; omega
      have hj : j.val = a + r.val := by dsimp [r]; omega
      have hr : r.val = c + p.val := by dsimp [r, p]; omega
      rw [sum_right (adjHcomp2 u v) w i p hp, sum_right u (adjHcomp2 v w) j r hj,
        sum_right v w r p hr]
      exact Nat.add_assoc b d _

private theorem sum_interchange {a b c d e f : Nat}
    (u : AdjHom2 .zero .zero b c) (v : AdjHom2 .zero .zero a b)
    (w : AdjHom2 .zero .zero e f) (x : AdjHom2 .zero .zero d e) :
    adjHcomp2 (adjVcomp2 u v) (adjVcomp2 w x) =
      adjVcomp2 (adjHcomp2 u w) (adjHcomp2 v x) := by
  apply ord_ext
  intro i
  have hi : i.val < a + d := i.isLt
  change ((adjHcomp2 (adjVcomp2 u v) (adjVcomp2 w x)).toFun i).val =
    ((adjHcomp2 u w).toFun ((adjHcomp2 v x).toFun i)).val
  by_cases h : i.val < a
  · let p : Fin a := ⟨i.val, h⟩
    rw [sum_left (adjVcomp2 u v) (adjVcomp2 w x) i p rfl,
      sum_left u w _ (v.toFun p) (sum_left v x i p rfl)]
    rfl
  · let p : Fin d := ⟨i.val - a, by omega⟩
    have hp : i.val = a + p.val := by dsimp [p]; omega
    rw [sum_right (adjVcomp2 u v) (adjVcomp2 w x) i p hp,
      sum_right u w _ (x.toFun p) (sum_right v x i p hp)]
    rfl

private theorem sum_id (a b : Nat) :
    adjHcomp2 (mndLData.id2 (A := PUnit.unit) (B := PUnit.unit) a)
      (mndLData.id2 (A := PUnit.unit) (B := PUnit.unit) b) =
        mndLData.id2 (A := PUnit.unit) (B := PUnit.unit) (a + b) := by
  let u : AdjHom2 .zero .zero a a := mndLData.id2 (A := PUnit.unit) (B := PUnit.unit) a
  let v : AdjHom2 .zero .zero b b := mndLData.id2 (A := PUnit.unit) (B := PUnit.unit) b
  apply ord_ext
  intro i
  have hi : i.val < a + b := i.isLt
  change ((adjHcomp2 u v).toFun i).val = i.val
  by_cases h : i.val < a
  · let p : Fin a := ⟨i.val, h⟩
    exact sum_left u v i p rfl
  · let p : Fin b := ⟨i.val - a, by omega⟩
    have hp : i.val = a + p.val := by dsimp [p]; omega
    exact (sum_right u v i p hp).trans hp.symm

private theorem sum_zero_left {a b : Nat} (u : AdjHom2 .zero .zero a b) :
    HEq (adjHcomp2 (mndLData.id2 (A := PUnit.unit) (B := PUnit.unit) (0 : Nat)) u) u := by
  apply ord_hext (Nat.zero_add a) (Nat.zero_add b)
  intro i j h
  exact (sum_right (mndLData.id2 (A := PUnit.unit) (B := PUnit.unit) (0 : Nat)) u i j
    (by omega)).trans (Nat.zero_add _)

private theorem sum_zero_right {a b : Nat} (u : AdjHom2 .zero .zero a b) :
    HEq (adjHcomp2 u (mndLData.id2 (A := PUnit.unit) (B := PUnit.unit) (0 : Nat))) u := by
  apply ord_hext (Nat.add_zero a) (Nat.add_zero b)
  intro i j h
  exact sum_left u _ i j h

-- Once both boundary maps are identified, the 3-cell is just a proof of pointwise order.
private theorem ord3_hext {m n m' n' : Nat} {u v : AdjHom2 .zero .zero m n}
    {u' v' : AdjHom2 .zero .zero m' n'} (hm : m = m') (hn : n = n')
    (hu : HEq u u') (hv : HEq v v')
    (t : mndLData.Hom3 (A := PUnit.unit) (B := PUnit.unit) u v)
    (t' : mndLData.Hom3 (A := PUnit.unit) (B := PUnit.unit) u' v') : HEq t t' := by
  cases hm
  cases hn
  cases eq_of_heq hu
  cases eq_of_heq hv
  cases t
  cases t'
  rfl

/-- The one-object calculation holds without any of the universal properties. -/
theorem ordinal_monoidal_strictness : H1 := by
  change IsStrict3Cat mndLData
  constructor
  case comp1_assoc => intro _ _ _ _ f g h; exact Nat.add_assoc f g h
  case comp1_id_left => intro _ _ f; exact Nat.zero_add f
  case comp1_id_right => intro _ _ f; exact Nat.add_zero f
  case vcomp2_assoc => intros; rfl
  case vcomp2_id_left => intros; rfl
  case vcomp2_id_right => intros; rfl
  case hcomp2_id2 => intro _ _ _ f g; exact sum_id f g
  case hcomp2_vcomp2 => intro _ _ _ _ _ _ _ _ _ u v w x; exact sum_interchange u v w x
  case hcomp2_assoc => intro _ _ _ _ _ _ _ _ _ _ u v w; exact sum_assoc u v w
  case hcomp2_id1_left => intro _ _ _ _ u; exact sum_zero_left u
  case hcomp2_id1_right => intro _ _ _ _ u; exact sum_zero_right u
  case mcomp3_assoc => intros; rfl
  case mcomp3_id_left => intros; rfl
  case mcomp3_id_right => intros; rfl
  case vcomp3_id3 => intros; rfl
  case vcomp3_mcomp3 => intros; rfl
  case vcomp3_assoc => intros; rfl
  case vcomp3_id2_left => intros; rfl
  case vcomp3_id2_right => intros; rfl
  case hcomp3_id3 => intros; rfl
  case hcomp3_mcomp3 => intros; rfl
  case hcomp3_vcomp3 =>
    intro _ _ _ _ _ _ _ _ _ u u' v v' w w' x x' t₁ t₂ s₁ s₂
    exact ord3_hext rfl rfl (heq_of_eq (sum_interchange u v w x))
      (heq_of_eq (sum_interchange u' v' w' x')) _ _
  case hcomp3_assoc =>
    intro _ _ _ _ a b c d e f u u' v v' w w' t s r
    exact ord3_hext (Nat.add_assoc a c e) (Nat.add_assoc b d f)
      (sum_assoc u v w) (sum_assoc u' v' w') _ _
  case hcomp3_id1_left =>
    intro _ _ a b u v t
    exact ord3_hext (Nat.zero_add a) (Nat.zero_add b) (sum_zero_left u) (sum_zero_left v) _ _
  case hcomp3_id1_right =>
    intro _ _ a b u v t
    exact ord3_hext (Nat.add_zero a) (Nat.add_zero b) (sum_zero_right u) (sum_zero_right v) _ _

end OMA.R_mo_425175_R1
