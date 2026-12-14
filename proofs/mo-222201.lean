import OMAStatements.S_mo_222201
import Mathlib

namespace OMA.Aux222201
open OMA.S_mo_222201 SimpleGraph

def G {n m : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ i ∈ A, e = s(a i, b i)}

def comp_eq {n m : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) :
    components a b A = Nat.card (G a b A).ConnectedComponent := rfl

def G_mono {n m : ℕ} (a b : Fin m → Fin n) {A B : Finset (Fin m)} (h : A ⊆ B) :
    G a b A ≤ G a b B := by
  intro x y hxy
  simp only [G, fromEdgeSet_adj, Set.mem_ofPred_eq] at hxy ⊢
  obtain ⟨⟨i, hi, he⟩, hne⟩ := hxy
  exact ⟨⟨i, h hi, he⟩, hne⟩

def comp_mono {n m : ℕ} (a b : Fin m → Fin n) {A B : Finset (Fin m)} (h : A ⊆ B) :
    components a b B ≤ components a b A :=
  ConnectedComponent.card_le_card_of_le (G_mono a b h)

def comp_empty_ge {n m : ℕ} (a b : Fin m → Fin n) : n ≤ components a b ∅ := by
  rw [comp_eq]
  have hG : G a b ∅ = ⊥ := by
    ext x y
    simp [G]
  have hinj : Function.Injective (fun x : Fin n => (G a b ∅).connectedComponentMk x) := by
    intro x y hxy
    have := ConnectedComponent.exact hxy
    rw [hG, reachable_bot] at this
    exact this
  have := Nat.card_le_card_of_injective _ hinj
  simpa using this

/-- reachability in a graph with one extra edge -/
def reach_insert {n m : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) (i : Fin m)
    (x y : Fin n) (h : (G a b (insert i A)).Reachable x y) :
    (G a b A).Reachable x y ∨
      (((G a b A).Reachable x (a i) ∨ (G a b A).Reachable x (b i)) ∧
       ((G a b A).Reachable y (a i) ∨ (G a b A).Reachable y (b i))) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl (Reachable.refl _)
  | @cons x z y hadj p ih =>
    simp only [G, fromEdgeSet_adj, Set.mem_ofPred_eq, Finset.mem_insert] at hadj
    obtain ⟨⟨j, hj, he⟩, hne⟩ := hadj
    rcases hj with rfl | hj
    · -- the new edge
      have hx : (G a b A).Reachable x (a j) ∨ (G a b A).Reachable x (b j) := by
        rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (h1 ▸ Reachable.refl _)
        · exact Or.inr (h1 ▸ Reachable.refl _)
      have hz : (G a b A).Reachable z (a j) ∨ (G a b A).Reachable z (b j) := by
        rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (h2 ▸ Reachable.refl _)
        · exact Or.inl (h2 ▸ Reachable.refl _)
      right
      refine ⟨hx, ?_⟩
      rcases ih with hzy | ⟨_, hy⟩
      · rcases hz with hz | hz
        · exact Or.inl (hzy.symm.trans hz)
        · exact Or.inr (hzy.symm.trans hz)
      · exact hy
    · have hxz : (G a b A).Reachable x z := by
        refine Adj.reachable ?_
        simp only [G, fromEdgeSet_adj, Set.mem_ofPred_eq]
        exact ⟨⟨j, hj, he⟩, hne⟩
      rcases ih with hzy | ⟨hz, hy⟩
      · exact Or.inl (hxz.trans hzy)
      · right
        refine ⟨?_, hy⟩
        rcases hz with hz | hz
        · exact Or.inl (hxz.trans hz)
        · exact Or.inr (hxz.trans hz)

def comp_insert {n m : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) (i : Fin m) :
    components a b A ≤ components a b (insert i A) + 1 := by
  classical
  rw [comp_eq, comp_eq]
  set H := G a b A
  set H' := G a b (insert i A)
  have hle : H ≤ H' := G_mono a b (Finset.subset_insert i A)
  let φ : H.ConnectedComponent → Option H'.ConnectedComponent := fun c =>
    if c = H.connectedComponentMk (b i) then none
    else some (c.map (Hom.ofLE hle))
  have hinj : Function.Injective φ := by
    intro c d hcd
    induction c using ConnectedComponent.ind with | h x => ?_
    induction d using ConnectedComponent.ind with | h y => ?_
    by_cases hx : H.connectedComponentMk x = H.connectedComponentMk (b i)
    · by_cases hy : H.connectedComponentMk y = H.connectedComponentMk (b i)
      · rw [hx, hy]
      · simp only [φ, if_pos hx, if_neg hy] at hcd; cases hcd
    · by_cases hy : H.connectedComponentMk y = H.connectedComponentMk (b i)
      · simp only [φ, if_neg hx, if_pos hy] at hcd; cases hcd
      · simp only [φ, hx, hy, if_false, Option.some.injEq, ConnectedComponent.map_mk] at hcd
        have hr : H'.Reachable x y := ConnectedComponent.exact hcd
        have hx' : ¬ H.Reachable x (b i) := fun h => hx (ConnectedComponent.sound h)
        have hy' : ¬ H.Reachable y (b i) := fun h => hy (ConnectedComponent.sound h)
        apply ConnectedComponent.sound
        rcases reach_insert a b A i x y hr with h | ⟨h1, h2⟩
        · exact h
        · rcases h1 with h1 | h1
          · rcases h2 with h2 | h2
            · exact h1.trans h2.symm
            · exact absurd h2 hy'
          · exact absurd h1 hx'
  have := Nat.card_le_card_of_injective φ hinj
  rw [Finite.card_option] at this; exact this

def card_add_comp {n m : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) :
    n ≤ A.card + components a b A := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using comp_empty_ge a b
  | insert i A hi ih =>
    have := comp_insert a b A i
    rw [Finset.card_insert_of_notMem hi]
    omega

def clause1 (n m : ℕ) (a b : Fin m → Fin n) (x y : ℝ) :
    randomCluster a b ((x - 1) * (y - 1)) (y - 1) =
      (x - 1) ^ components a b Finset.univ * (y - 1) ^ n * S_mo_222201.tutte a b x y := by
  unfold randomCluster S_mo_222201.tutte
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have h1 : components a b Finset.univ ≤ components a b A :=
    comp_mono a b (Finset.subset_univ A)
  have h2 := card_add_comp a b A
  set c := components a b A
  set cE := components a b Finset.univ
  set k := A.card
  have e1 : c = cE + (c - cE) := by omega
  have e2 : c + k = n + (k + c - n) := by omega
  calc ((x - 1) * (y - 1)) ^ c * (y - 1) ^ k
      = (x - 1) ^ c * (y - 1) ^ (c + k) := by rw [mul_pow, pow_add]; ring
    _ = (x - 1) ^ (cE + (c - cE)) * (y - 1) ^ (n + (k + c - n)) := by rw [← e1, ← e2]
    _ = _ := by rw [pow_add, pow_add]; ring

end OMA.Aux222201

namespace OMA.W149
open OMA.S_mo_222201

/-- series-parallel expressions; terminals x,y -/
inductive SP
  | empty | edge
  | par (a b : SP)
  | ser (a b : SP)

/-- (D, O) transfer: D = both terminals same colour, O = different colours -/
noncomputable def SP.DO : SP → ℝ → ℝ → ℝ × ℝ
  | .empty, _, _ => (1, 1)
  | .edge, _, v => (1 + v, 1)
  | .par a b, q, v => ((a.DO q v).1 * (b.DO q v).1, (a.DO q v).2 * (b.DO q v).2)
  | .ser a b, q, v =>
      ((a.DO q v).1 * (b.DO q v).1 + (q - 1) * (a.DO q v).2 * (b.DO q v).2,
       (a.DO q v).1 * (b.DO q v).2 + (a.DO q v).2 * (b.DO q v).1
         + (q - 2) * (a.DO q v).2 * (b.DO q v).2)

noncomputable def SP.D (N : SP) (q v : ℝ) : ℝ := (N.DO q v).1
noncomputable def SP.O (N : SP) (q v : ℝ) : ℝ := (N.DO q v).2

/-- closed form of Z of the graph H with every edge replaced by N -/
noncomputable def subst {n m : ℕ} (a b : Fin m → Fin n) (N : SP) (q v : ℝ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
    q ^ components a b A * (N.D q v - N.O q v) ^ A.card * (N.O q v) ^ (m - A.card)

section graphsec

open SimpleGraph Finset

/-- the graph of edge set A -/
def Gr {n m : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ i ∈ A, e = s(a i, b i)}

def consist_iff {n m q : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) (σ : Fin n → Fin q) :
    (∀ i ∈ A, σ (a i) = σ (b i)) ↔ ∀ u w, (Gr a b A).Reachable u w → σ u = σ w := by
  constructor
  · intro h u w ⟨p⟩
    induction p with
    | nil => rfl
    | @cons x z y hadj p ih =>
      rw [← ih]
      simp only [Gr, fromEdgeSet_adj, Set.mem_ofPred_eq] at hadj
      obtain ⟨⟨i, hi, he⟩, -⟩ := hadj
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; exact h i hi
      · subst h1; subst h2; exact (h i hi).symm
  · intro h i hi
    by_cases hab : a i = b i
    · rw [hab]
    · apply h
      apply Adj.reachable
      simp only [Gr, fromEdgeSet_adj, Set.mem_ofPred_eq]
      exact ⟨⟨i, hi, rfl⟩, hab⟩

noncomputable def consEquiv {n m q : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) :
    {σ : Fin n → Fin q // ∀ i ∈ A, σ (a i) = σ (b i)} ≃ ((Gr a b A).ConnectedComponent → Fin q) where
  toFun σ := Quot.lift σ.1 (fun u w h => (consist_iff a b A σ.1).mp σ.2 u w h)
  invFun f := ⟨fun u => f ((Gr a b A).connectedComponentMk u), by
    refine (consist_iff a b A (fun u => f ((Gr a b A).connectedComponentMk u))).mpr ?_
    intro u w h
    show f _ = f _
    rw [ConnectedComponent.sound h]⟩
  left_inv σ := by
    ext u; rfl
  right_inv f := by
    funext c
    induction c using ConnectedComponent.ind with
    | h u => rfl

def fk_count {n m : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) (q : ℕ) :
    (univ.filter (fun σ : Fin n → Fin q => ∀ i ∈ A, σ (a i) = σ (b i))).card
      = q ^ components a b A := by
  classical
  have h1 := Nat.card_congr (consEquiv (q := q) a b A)
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin q), Fintype.card_fin] at h1
  have h2 : components a b A = Nat.card (Gr a b A).ConnectedComponent := rfl
  rw [h2, ← h1, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- multivariate FK identity -/
def fk_multi {n m : ℕ} (a b : Fin m → Fin n) (q : ℕ) (α β : Fin m → ℝ) :
    ∑ σ : Fin n → Fin q, ∏ i, (α i + if σ (a i) = σ (b i) then β i else 0)
      = ∑ A ∈ (univ : Finset (Fin m)).powerset,
          (q : ℝ) ^ components a b A * (∏ i ∈ A, β i) * ∏ i ∈ univ \ A, α i := by
  classical
  have : ∀ σ : Fin n → Fin q, ∏ i, (α i + if σ (a i) = σ (b i) then β i else 0)
      = ∑ A ∈ (univ : Finset (Fin m)).powerset,
          (if ∀ i ∈ A, σ (a i) = σ (b i) then ∏ i ∈ A, β i else 0) * ∏ i ∈ univ \ A, α i := by
    intro σ
    simp_rw [add_comm (α _)]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_ite_zero]
    congr
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    fk_count]
  push_cast; ring

/-- FK at natural q for the statement's randomCluster -/
def fk_rc {n m : ℕ} (a b : Fin m → Fin n) (q : ℕ) (v : ℝ) :
    randomCluster a b (q : ℝ) v
      = ∑ σ : Fin n → Fin q, ∏ i, ((1 : ℝ) + if σ (a i) = σ (b i) then v else 0) := by
  rw [fk_multi a b q (fun _ => 1) (fun _ => v)]
  unfold randomCluster
  refine Finset.sum_congr rfl fun A _ => ?_
  simp



structure Net : Type 1 where
  I : Type
  E : Type
  fI : Fintype I
  dI : DecidableEq I
  fE : Fintype E
  s : E → Bool ⊕ I
  t : E → Bool ⊕ I

instance Net.instFI (N : Net) : Fintype N.I := N.fI
instance Net.instDI (N : Net) : DecidableEq N.I := N.dI
instance Net.instFE (N : Net) : Fintype N.E := N.fE

def col {q : ℕ} {I : Type} (c1 c2 : Fin q) (τ : I → Fin q) : Bool ⊕ I → Fin q :=
  Sum.elim (fun β => cond β c2 c1) τ

noncomputable def Net.T (N : Net) (q : ℕ) (v : ℝ) (c1 c2 : Fin q) : ℝ :=
  ∑ τ : N.I → Fin q, ∏ e : N.E,
    ((1 : ℝ) + if col c1 c2 τ (N.s e) = col c1 c2 τ (N.t e) then v else 0)

def Net.emp : Net := ⟨Empty, Empty, inferInstance, inferInstance, inferInstance,
  Empty.elim, Empty.elim⟩

def Net.edge : Net := ⟨Empty, Unit, inferInstance, inferInstance, inferInstance,
  fun _ => .inl false, fun _ => .inl true⟩

def Net.par (N1 N2 : Net) : Net where
  I := N1.I ⊕ N2.I
  E := N1.E ⊕ N2.E
  fI := inferInstance
  dI := inferInstance
  fE := inferInstance
  s := Sum.elim (fun e => Sum.map id Sum.inl (N1.s e)) (fun e => Sum.map id Sum.inr (N2.s e))
  t := Sum.elim (fun e => Sum.map id Sum.inl (N1.t e)) (fun e => Sum.map id Sum.inr (N2.t e))

def m1 {I1 I2 : Type} : Bool ⊕ I1 → Bool ⊕ Option (I1 ⊕ I2) :=
  Sum.elim (fun β => cond β (.inr none) (.inl false)) (fun u => .inr (some (.inl u)))
def m2 {I1 I2 : Type} : Bool ⊕ I2 → Bool ⊕ Option (I1 ⊕ I2) :=
  Sum.elim (fun β => cond β (.inl true) (.inr none)) (fun u => .inr (some (.inr u)))

def Net.ser (N1 N2 : Net) : Net where
  I := Option (N1.I ⊕ N2.I)
  E := N1.E ⊕ N2.E
  fI := inferInstance
  dI := inferInstance
  fE := inferInstance
  s := Sum.elim (fun e => m1 (N1.s e)) (fun e => m2 (N2.s e))
  t := Sum.elim (fun e => m1 (N1.t e)) (fun e => m2 (N2.t e))

def col_inl {q : ℕ} {I1 I2 : Type} (c1 c2 : Fin q) (τ : I1 ⊕ I2 → Fin q) (x : Bool ⊕ I1) :
    col c1 c2 τ (Sum.map id Sum.inl x) = col c1 c2 (τ ∘ Sum.inl) x := by
  cases x <;> rfl
def col_inr {q : ℕ} {I1 I2 : Type} (c1 c2 : Fin q) (τ : I1 ⊕ I2 → Fin q) (x : Bool ⊕ I2) :
    col c1 c2 τ (Sum.map id Sum.inr x) = col c1 c2 (τ ∘ Sum.inr) x := by
  cases x <;> rfl
def col_m1 {q : ℕ} {I1 I2 : Type} (c1 c2 : Fin q) (τ : Option (I1 ⊕ I2) → Fin q)
    (x : Bool ⊕ I1) :
    col c1 c2 τ (m1 x) = col c1 (τ none) (fun u => τ (some (.inl u))) x := by
  rcases x with (_ | _) | _ <;> rfl
def col_m2 {q : ℕ} {I1 I2 : Type} (c1 c2 : Fin q) (τ : Option (I1 ⊕ I2) → Fin q)
    (x : Bool ⊕ I2) :
    col c1 c2 τ (m2 x) = col (τ none) c2 (fun u => τ (some (.inr u))) x := by
  rcases x with (_ | _) | _ <;> rfl

def T_emp (q : ℕ) (v : ℝ) (c1 c2 : Fin q) : Net.emp.T q v c1 c2 = 1 := by
  unfold Net.T
  change ∑ τ : Empty → Fin q, ∏ e : Empty, _ = _
  rw [Fintype.sum_unique]; simp

def T_edge (q : ℕ) (v : ℝ) (c1 c2 : Fin q) :
    Net.edge.T q v c1 c2 = 1 + if c1 = c2 then v else 0 := by
  unfold Net.T
  change ∑ τ : Empty → Fin q, ∏ e : Unit, _ = _
  rw [Fintype.sum_unique]; simp [Net.edge, col]; congr

def T_par (N1 N2 : Net) (q : ℕ) (v : ℝ) (c1 c2 : Fin q) :
    (N1.par N2).T q v c1 c2 = N1.T q v c1 c2 * N2.T q v c1 c2 := by
  unfold Net.T
  rw [Finset.sum_mul_sum]
  change ∑ τ : N1.I ⊕ N2.I → Fin q, _ = _
  rw [← (Equiv.sumArrowEquivProdArrow N1.I N2.I (Fin q)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ1 _ => Finset.sum_congr rfl fun τ2 _ => ?_
  change ∏ e : N1.E ⊕ N2.E, _ = _
  rw [Fintype.prod_sum_type]
  simp only [Net.par, Sum.elim_inl, Sum.elim_inr, col_inl, col_inr]
  rfl

def T_ser (N1 N2 : Net) (q : ℕ) (v : ℝ) (c1 c2 : Fin q) :
    (N1.ser N2).T q v c1 c2 = ∑ c : Fin q, N1.T q v c1 c * N2.T q v c c2 := by
  unfold Net.T
  change ∑ τ : Option (N1.I ⊕ N2.I) → Fin q, _ = _
  rw [← (Equiv.piOptionEquivProd (β := fun _ => Fin q)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul_sum]
  rw [← (Equiv.sumArrowEquivProdArrow N1.I N2.I (Fin q)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ1 _ => Finset.sum_congr rfl fun τ2 _ => ?_
  change ∏ e : N1.E ⊕ N2.E, _ = _
  rw [Fintype.prod_sum_type]
  simp only [Net.ser, Sum.elim_inl, Sum.elim_inr, col_m1, col_m2]
  rfl



def SP.net : SP → Net
  | .empty => Net.emp
  | .edge => Net.edge
  | .par a b => a.net.par b.net
  | .ser a b => a.net.ser b.net

def sum_ser (q : ℕ) (c1 c2 : Fin q) (D1 O1 D2 O2 : ℝ) :
    ∑ c : Fin q, (if c1 = c then D1 else O1) * (if c = c2 then D2 else O2)
      = if c1 = c2 then D1 * D2 + ((q : ℝ) - 1) * O1 * O2
        else D1 * O2 + O1 * D2 + ((q : ℝ) - 2) * O1 * O2 := by
  split_ifs with h
  · subst h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c1)]
    have hc : ∀ c ∈ (univ : Finset (Fin q)).erase c1,
        (if c1 = c then D1 else O1) * (if c = c1 then D2 else O2) = O1 * O2 := by
      intro c hc
      have := Finset.ne_of_mem_erase hc
      rw [if_neg (Ne.symm this), if_neg this]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : 1 ≤ q := Fin.pos c1
    simp only [if_true]
    rw [Nat.cast_sub h1]; push_cast; ring
  · have hm : c2 ∈ (univ : Finset (Fin q)).erase c1 := Finset.mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c1), ← Finset.add_sum_erase _ _ hm]
    have hc : ∀ c ∈ ((univ : Finset (Fin q)).erase c1).erase c2,
        (if c1 = c then D1 else O1) * (if c = c2 then D2 else O2) = O1 * O2 := by
      intro c hc
      have h2 := Finset.ne_of_mem_erase hc
      have h3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
      rw [if_neg (Ne.symm h3), if_neg h2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem hm,
      Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : 2 ≤ q := by
      have := c1.isLt; have := c2.isLt
      have : c1.val ≠ c2.val := fun h' => h (Fin.ext h')
      omega
    simp only [if_true, if_neg h]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

def SP.T_eq (N : SP) (q : ℕ) (v : ℝ) (c1 c2 : Fin q) :
    N.net.T q v c1 c2 = if c1 = c2 then N.D q v else N.O q v := by
  induction N generalizing c1 c2 with
  | empty => rw [show SP.net .empty = Net.emp from rfl, T_emp]; simp [SP.D, SP.O, SP.DO]
  | edge =>
    rw [show SP.net .edge = Net.edge from rfl, T_edge]
    simp only [SP.D, SP.O, SP.DO]; split_ifs <;> ring
  | par a b iha ihb =>
    rw [show SP.net (.par a b) = a.net.par b.net from rfl, T_par, iha, ihb]
    simp only [SP.D, SP.O, SP.DO]; split_ifs <;> ring
  | ser a b iha ihb =>
    rw [show SP.net (.ser a b) = a.net.ser b.net from rfl, T_ser]
    simp_rw [iha, ihb]
    rw [sum_ser]
    simp only [SP.D, SP.O, SP.DO]


def ep {n m : ℕ} (a b : Fin m → Fin n) (N : Net) (i : Fin m) :
    Bool ⊕ N.I → Fin n ⊕ (Fin m × N.I) :=
  Sum.elim (fun β => cond β (.inl (b i)) (.inl (a i))) (fun u => .inr (i, u))

def spin_subst {n m : ℕ} (a b : Fin m → Fin n) (N : Net) (q : ℕ) (v : ℝ) :
    ∑ σ : Fin n ⊕ (Fin m × N.I) → Fin q, ∏ p : Fin m × N.E,
      ((1 : ℝ) + if σ (ep a b N p.1 (N.s p.2)) = σ (ep a b N p.1 (N.t p.2)) then v else 0)
    = ∑ σ0 : Fin n → Fin q, ∏ i, N.T q v (σ0 (a i)) (σ0 (b i)) := by
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ0 _ => ?_
  unfold Net.T
  rw [Fintype.prod_sum]
  rw [← (Equiv.curry _ _ _).symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e _ => ?_
  have key : ∀ y : Bool ⊕ N.I,
      (Equiv.sumArrowEquivProdArrow _ _ _).symm (σ0, (Equiv.curry _ _ _).symm x) (ep a b N i y)
        = col (σ0 (a i)) (σ0 (b i)) (x i) y := by
    rintro ((_ | _) | _) <;> rfl
  rw [key, key]

def T_split (N : SP) (q : ℕ) (v : ℝ) (c1 c2 : Fin q) :
    N.net.T q v c1 c2 = N.O q v + if c1 = c2 then N.D q v - N.O q v else 0 := by
  rw [SP.T_eq]; split_ifs <;> ring

def subst_nat {n m : ℕ} (a b : Fin m → Fin n) (N : SP) (q : ℕ) (v : ℝ) :
    subst a b N q v = ∑ σ0 : Fin n → Fin q, ∏ i, N.net.T q v (σ0 (a i)) (σ0 (b i)) := by
  simp_rw [T_split]
  rw [fk_multi a b q (fun _ => N.O q v) (fun _ => N.D q v - N.O q v)]
  unfold subst
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_const, Finset.prod_const, Finset.card_univ_sdiff, Fintype.card_fin]


def transport {V Ed : Type} [Fintype V] [DecidableEq V] [Fintype Ed] (src tgt : Ed → V) :
    ∃ (n' m' : ℕ) (a' b' : Fin m' → Fin n'), ∀ (q : ℕ) (v : ℝ),
      randomCluster a' b' (q : ℝ) v
        = ∑ σ : V → Fin q, ∏ p, ((1 : ℝ) + if σ (src p) = σ (tgt p) then v else 0) := by
  classical
  let eV := Fintype.equivFin V
  let eE := Fintype.equivFin Ed
  refine ⟨_, _, fun j => eV (src (eE.symm j)), fun j => eV (tgt (eE.symm j)), fun q v => ?_⟩
  rw [fk_rc]
  rw [← (eV.arrowCongr (Equiv.refl (Fin q))).sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Fintype.prod_equiv eE.symm _ _ (fun _ => rfl)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Equiv.arrowCongr_apply]


def IsPoly (f : ℝ → ℝ) : Prop := ∃ p : Polynomial ℝ, ∀ x, f x = p.eval x

def IsPoly.const (c : ℝ) : IsPoly (fun _ => c) := ⟨Polynomial.C c, fun _ => by simp⟩
def IsPoly.id : IsPoly (fun x => x) := ⟨Polynomial.X, fun _ => by simp⟩
def IsPoly.add {f g : ℝ → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨r, hr⟩ := hg; exact ⟨p + r, fun x => by simp [hp, hr]⟩
def IsPoly.sub {f g : ℝ → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x - g x) := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨r, hr⟩ := hg; exact ⟨p - r, fun x => by simp [hp, hr]⟩
def IsPoly.mul {f g : ℝ → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (fun x => f x * g x) := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨r, hr⟩ := hg; exact ⟨p * r, fun x => by simp [hp, hr]⟩
def IsPoly.pow {f : ℝ → ℝ} (hf : IsPoly f) (k : ℕ) : IsPoly (fun x => f x ^ k) := by
  obtain ⟨p, hp⟩ := hf; exact ⟨p ^ k, fun x => by simp [hp]⟩
def IsPoly.sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i, IsPoly (f i)) :
    IsPoly (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPoly.const 0
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]; exact (hf i).add ih

def poly_eq {f g : ℝ → ℝ} (hf : IsPoly f) (hg : IsPoly g) (N0 : ℕ)
    (h : ∀ k : ℕ, N0 ≤ k → f k = g k) (x : ℝ) : f x = g x := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨r, hr⟩ := hg
  have : p = r := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s := Set.range (fun k : ℕ => ((k + N0 : ℕ) : ℝ)))
    · rintro _ ⟨k, rfl⟩
      simp only [Set.mem_ofPred_eq]
      rw [← hp, ← hr]; exact h _ (by omega)
    · apply Set.infinite_range_of_injective
      intro k l hkl; simpa using hkl
  rw [hp, hr, this]

def SP.isPoly (N : SP) (v : ℝ) : IsPoly (fun q => N.D q v) ∧ IsPoly (fun q => N.O q v) := by
  induction N with
  | empty => exact ⟨IsPoly.const 1, IsPoly.const 1⟩
  | edge => exact ⟨IsPoly.const _, IsPoly.const 1⟩
  | par a b iha ihb => exact ⟨iha.1.mul ihb.1, iha.2.mul ihb.2⟩
  | ser a b iha ihb =>
    refine ⟨?_, ?_⟩
    · exact (iha.1.mul ihb.1).add (((IsPoly.id.sub (IsPoly.const 1)).mul iha.2).mul ihb.2)
    · exact ((iha.1.mul ihb.2).add (iha.2.mul ihb.1)).add
        (((IsPoly.id.sub (IsPoly.const 2)).mul iha.2).mul ihb.2)

def rc_isPoly {n m : ℕ} (a b : Fin m → Fin n) (v : ℝ) : IsPoly (fun q => randomCluster a b q v) :=
  IsPoly.sum _ fun _ => (IsPoly.id.pow _).mul (IsPoly.const _)

def subst_isPoly {n m : ℕ} (a b : Fin m → Fin n) (N : SP) (v : ℝ) :
    IsPoly (fun q => subst a b N q v) :=
  IsPoly.sum _ fun _ => ((IsPoly.id.pow _).mul (((N.isPoly v).1.sub (N.isPoly v).2).pow _)).mul
    ((N.isPoly v).2.pow _)


def realize {n m : ℕ} (a b : Fin m → Fin n) (N : SP) : ∃ (n' m' : ℕ) (a' b' : Fin m' → Fin n'),
    ∀ q v : ℝ, randomCluster a' b' q v = subst a b N q v := by
  obtain ⟨n', m', a', b', h⟩ := transport (V := Fin n ⊕ (Fin m × N.net.I))
    (Ed := Fin m × N.net.E) (fun p => ep a b N.net p.1 (N.net.s p.2))
    (fun p => ep a b N.net p.1 (N.net.t p.2))
  refine ⟨n', m', a', b', fun q v => ?_⟩
  refine poly_eq (rc_isPoly a' b' v) (subst_isPoly a b N v) 0 (fun k _ => ?_) q
  rw [h, spin_subst, subst_nat]

def subst_K2 (N : SP) (q v : ℝ) : subst (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) N q v
     = q * (N.D q v + (q - 1) * N.O q v) := by
  refine poly_eq (f := fun q => subst (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) N q v)
    (subst_isPoly _ _ N v) (IsPoly.id.mul ((N.isPoly v).1.add
      ((IsPoly.id.sub (IsPoly.const 1)).mul (N.isPoly v).2))) 0 (fun k _ => ?_) q
  rw [subst_nat]
  simp_rw [Fintype.prod_unique, SP.T_eq]
  rw [← (piFinTwoEquiv (fun _ => Fin k)).symm.sum_comp, Fintype.sum_prod_type]
  have : ∀ c1 : Fin k, ∑ c2 : Fin k, (if c1 = c2 then N.D k v else N.O k v)
      = N.D k v + ((k : ℝ) - 1) * N.O k v := by
    intro c1
    have := sum_ser k c1 c1 (N.D k v) (N.O k v) 1 1
    simp only [mul_one, if_true] at this
    rw [← this]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  have h01 : ∀ x y : Fin k, (piFinTwoEquiv fun _ => Fin k).symm (x, y) 0 = x := fun _ _ => rfl
  have h11 : ∀ x y : Fin k, (piFinTwoEquiv fun _ => Fin k).symm (x, y) 1 = y := fun _ _ => rfl
  simp_rw [h01, h11, this]
  simp; ring


def IsPoly.prod_range (n : ℕ) : IsPoly (fun x => ∏ i ∈ Finset.range n, (x - (i : ℝ))) := by
  induction n with
  | zero => simpa using IsPoly.const 1
  | succ n ih =>
    simp_rw [Finset.prod_range_succ]; exact ih.mul (IsPoly.id.sub (IsPoly.const _))

def desc_cast (k n : ℕ) (h : n ≤ k) :
    ((k.descFactorial n : ℕ) : ℝ) = ∏ i ∈ Finset.range n, ((k : ℝ) - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega),
      Nat.cast_sub (by omega)]
    ring

def Kn_chrom (n : ℕ) : ∃ (m : ℕ) (a b : Fin m → Fin n), ∀ q : ℝ,
    randomCluster a b q (-1) = ∏ i ∈ Finset.range n, (q - i) := by
  classical
  let Ed := {p : Fin n × Fin n // p.1 ≠ p.2}
  let eE := Fintype.equivFin Ed
  refine ⟨_, fun j => (eE.symm j).1.1, fun j => (eE.symm j).1.2, fun q => ?_⟩
  refine poly_eq (rc_isPoly _ _ (-1)) (IsPoly.prod_range n) n (fun k hk => ?_) q
  rw [fk_rc]
  have hfac : ∀ σ : Fin n → Fin k,
      ∏ j, ((1 : ℝ) + if σ (eE.symm j).1.1 = σ (eE.symm j).1.2 then -1 else 0)
        = if Function.Injective σ then 1 else 0 := by
    intro σ
    by_cases hi : Function.Injective σ
    · rw [if_pos hi]
      apply Finset.prod_eq_one
      intro j _
      rw [if_neg (fun h => (eE.symm j).2 (hi h))]; ring
    · rw [if_neg hi]
      obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hi
      apply Finset.prod_eq_zero (i := eE ⟨(i, j), hne⟩) (mem_univ _)
      rw [Equiv.symm_apply_apply]
      simp [hij]
  simp_rw [hfac]
  rw [Finset.sum_boole]
  have hc : (univ.filter (fun σ : Fin n → Fin k => Function.Injective σ)).card
      = k.descFactorial n := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  convert (congrArg (Nat.cast : ℕ → ℝ) hc).trans (desc_cast k n hk) using 3

end graphsec

namespace Dia

def D_par (a b : SP) (q v : ℝ) : (SP.par a b).D q v = a.D q v * b.D q v := rfl
def O_par (a b : SP) (q v : ℝ) : (SP.par a b).O q v = a.O q v * b.O q v := rfl
def D_ser (a b : SP) (q v : ℝ) :
    (SP.ser a b).D q v = a.D q v * b.D q v + (q - 1) * a.O q v * b.O q v := rfl
def O_ser (a b : SP) (q v : ℝ) :
    (SP.ser a b).O q v = a.D q v * b.O q v + a.O q v * b.D q v + (q - 2) * a.O q v * b.O q v := rfl
def D_edge (q v : ℝ) : SP.edge.D q v = 1 + v := rfl
def O_edge (q v : ℝ) : SP.edge.O q v = 1 := rfl
def D_empty (q v : ℝ) : SP.empty.D q v = 1 := rfl
def O_empty (q v : ℝ) : SP.empty.O q v = 1 := rfl

def dia (N : SP) : SP := .par (.ser N N) (.ser N N)

def iter (N0 : SP) : ℕ → SP
  | 0 => N0
  | k + 1 => dia (iter N0 k)

noncomputable def badf (N : SP) (q v : ℝ) : ℝ :=
  N.O q v * (SP.ser N N).O q v * ((SP.ser N N).D q v + (SP.ser N N).O q v)

def ser0_aux (q x y : ℝ) : x * y + (q - 1) * x * y = x * y + x * y + (q - 2) * x * y ∧
    x * y + x * y + (q - 2) * x * y = q * (x * y) := ⟨by ring, by ring⟩

def zero_v (q : ℝ) (hq : q ≠ 0) (N : SP) : N.D q 0 = N.O q 0 ∧ N.O q 0 ≠ 0 := by
  induction N with
  | empty => exact ⟨rfl, one_ne_zero⟩
  | edge => exact ⟨add_zero 1, one_ne_zero⟩
  | par a b iha ihb =>
    rw [D_par, O_par, iha.1, ihb.1]; exact ⟨rfl, mul_ne_zero iha.2 ihb.2⟩
  | ser a b iha ihb =>
    rw [D_ser, O_ser, iha.1, ihb.1, (ser0_aux q _ _).2]
    exact ⟨(ser0_aux q _ _).1.trans (ser0_aux q _ _).2, mul_ne_zero hq (mul_ne_zero iha.2 ihb.2)⟩

/-- polynomial (in v) version of the transfer -/
noncomputable def DOp (q : ℝ) : SP → Polynomial ℝ × Polynomial ℝ
  | .empty => (1, 1)
  | .edge => (1 + Polynomial.X, 1)
  | .par a b => ((DOp q a).1 * (DOp q b).1, (DOp q a).2 * (DOp q b).2)
  | .ser a b => ((DOp q a).1 * (DOp q b).1 + Polynomial.C (q - 1) * (DOp q a).2 * (DOp q b).2,
      (DOp q a).1 * (DOp q b).2 + (DOp q a).2 * (DOp q b).1
        + Polynomial.C (q - 2) * (DOp q a).2 * (DOp q b).2)

def DOp_eval (q v : ℝ) (N : SP) :
    (DOp q N).1.eval v = N.D q v ∧ (DOp q N).2.eval v = N.O q v := by
  induction N with
  | empty => exact ⟨Polynomial.eval_one, Polynomial.eval_one⟩
  | edge => simp only [DOp, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]; exact ⟨rfl, rfl⟩
  | par a b iha ihb =>
    simp only [DOp, Polynomial.eval_mul, iha.1, iha.2, ihb.1, ihb.2]; exact ⟨rfl, rfl⟩
  | ser a b iha ihb =>
    simp only [DOp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, iha.1, iha.2,
      ihb.1, ihb.2]
    exact ⟨rfl, rfl⟩

noncomputable def badfp (q : ℝ) (N : SP) : Polynomial ℝ :=
  (DOp q N).2 * (DOp q (.ser N N)).2 * ((DOp q (.ser N N)).1 + (DOp q (.ser N N)).2)

def badfp_eval (q v : ℝ) (N : SP) : (badfp q N).eval v = badf N q v := by
  have h1 := DOp_eval q v N
  have h2 := DOp_eval q v (.ser N N)
  simp only [badfp, Polynomial.eval_mul, Polynomial.eval_add, h1.2, h2.1, h2.2]
  rfl

def badf_zero (q : ℝ) (hq : q ≠ 0) (N : SP) : badf N q 0 ≠ 0 := by
  have h1 := zero_v q hq N
  have h2 := zero_v q hq (SP.ser N N)
  have e : badf N q 0 = N.O q 0 * (SP.ser N N).O q 0 * ((SP.ser N N).O q 0 * 2) := by
    show N.O q 0 * (SP.ser N N).O q 0 * ((SP.ser N N).D q 0 + (SP.ser N N).O q 0) = _
    rw [h2.1, mul_two]
  rw [e]
  exact mul_ne_zero (mul_ne_zero h1.2 h2.2) (mul_ne_zero h2.2 two_ne_zero)

def exists_nonroot (p : Polynomial ℝ) (hp : p ≠ 0) (a b : ℝ) (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, p.eval x ≠ 0 := by
  by_contra h
  push Not at h
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  exact (Set.Ioo_infinite hab).mono (fun x hx => h x hx)

/-- choose a perturbed v' where all degeneracy polynomials up to step K are nonzero -/
def choose_v (q : ℝ) (hq : q ≠ 0) (N0 : SP) (K : ℕ) (a b : ℝ) (hab : a < b) :
    ∃ v' ∈ Set.Ioo a b, v' ≠ -1 ∧ ∀ k < K, badf (iter N0 k) q v' ≠ 0 := by
  have hP : (∏ k ∈ Finset.range K, badfp q (iter N0 k)) * (Polynomial.X + 1) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, badfp_eval, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, zero_add, mul_one,
      Finset.prod_eq_zero_iff] at this
    obtain ⟨k, _, hk⟩ := this
    exact badf_zero q hq _ hk
  obtain ⟨x, hx, hpx⟩ := exists_nonroot _ hP a b hab
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, badfp_eval, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one] at hpx
  exact ⟨x, hx, fun h => hpx (by rw [h, neg_add_cancel, mul_zero]),
    fun k hk => (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hpx)) k (Finset.mem_range.mpr hk)⟩

def sq_lt_one_of (z : ℝ) (h1 : z < 1) (h2 : z ≠ -1) (h3 : z ^ 2 ≤ 1) : z ^ 2 < 1 := by
  refine lt_of_le_of_ne h3 fun h => ?_
  rcases mul_self_eq_one_iff.mp ((sq z).symm.trans h) with h | h
  · exact h1.ne h
  · exact h2 h

def step_w (q w O : ℝ) (hO : O ≠ 0) (hneg : w < 0)
    (hb : O * (O ^ 2 * (q + 2 * w)) * (O ^ 2 * (q + 2 * w + w ^ 2) + O ^ 2 * (q + 2 * w)) ≠ 0)
    (h1 : O ^ 2 * (q + 2 * w) ≠ 0 →
      O ^ 2 * (q + 2 * w + w ^ 2) / (O ^ 2 * (q + 2 * w)) ≤ 1)
    (h2 : O ^ 2 * (q + 2 * w) * (O ^ 2 * (q + 2 * w)) ≠ 0 →
      O ^ 2 * (q + 2 * w + w ^ 2) * (O ^ 2 * (q + 2 * w + w ^ 2)) /
        (O ^ 2 * (q + 2 * w) * (O ^ 2 * (q + 2 * w))) ≤ 1) :
    O ^ 2 * (q + 2 * w) * (O ^ 2 * (q + 2 * w)) ≠ 0 ∧ q + 2 * w < 0 ∧
      O ^ 2 * (q + 2 * w + w ^ 2) * (O ^ 2 * (q + 2 * w + w ^ 2)) /
        (O ^ 2 * (q + 2 * w) * (O ^ 2 * (q + 2 * w))) = (1 + w ^ 2 / (q + 2 * w)) ^ 2 ∧
      (1 + w ^ 2 / (q + 2 * w)) ^ 2 < 1 := by
  have hO2 : O ^ 2 ≠ 0 := pow_ne_zero 2 hO
  have hOs : O ^ 2 * (q + 2 * w) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hb)
  have hd : q + 2 * w ≠ 0 := right_ne_zero_of_mul hOs
  have hz : O ^ 2 * (q + 2 * w + w ^ 2) / (O ^ 2 * (q + 2 * w)) = 1 + w ^ 2 / (q + 2 * w) := by
    rw [mul_div_mul_left _ _ hO2, add_div, div_self hd]
  have hzz : O ^ 2 * (q + 2 * w + w ^ 2) * (O ^ 2 * (q + 2 * w + w ^ 2)) /
      (O ^ 2 * (q + 2 * w) * (O ^ 2 * (q + 2 * w))) = (1 + w ^ 2 / (q + 2 * w)) ^ 2 := by
    rw [mul_div_mul_comm, hz]; exact (sq _).symm
  have hw2 : 0 < w ^ 2 := by rw [sq]; exact mul_pos_of_neg_of_neg hneg hneg
  have g1 := hz.symm.trans_le (h1 hOs)
  have g2 := hzz.symm.trans_le (h2 (mul_ne_zero hOs hOs))
  rcases lt_or_gt_of_ne hd with hdn | hdp
  · have hne : 1 + w ^ 2 / (q + 2 * w) ≠ -1 := by
      rw [← hz]; intro h
      apply right_ne_zero_of_mul hb
      rw [(div_eq_iff hOs).mp h, neg_one_mul, neg_add_cancel]
    exact ⟨mul_ne_zero hOs hOs, hdn, hzz,
      sq_lt_one_of _ (add_lt_of_neg_right 1 (div_neg_of_pos_of_neg hw2 hdn)) hne g2⟩
  · exact absurd g1 (not_le.mpr (lt_add_of_pos_right 1 (div_pos hw2 hdp)))

def ser_w (q D O : ℝ) (hO : O ≠ 0) :
    D * D + (q - 1) * O * O = O ^ 2 * (q + 2 * (D / O - 1) + (D / O - 1) ^ 2) ∧
    D * O + O * D + (q - 2) * O * O = O ^ 2 * (q + 2 * (D / O - 1)) := by
  obtain ⟨w, rfl⟩ : ∃ w, D = O * (1 + w) := ⟨D / O - 1, by rw [add_sub_cancel, mul_div_cancel₀ _ hO]⟩
  rw [mul_div_cancel_left₀ _ hO, add_sub_cancel_left]
  constructor <;> ring

def core_step (q v : ℝ) (N : SP) (hO : N.O q v ≠ 0) (hneg : N.D q v / N.O q v - 1 < 0)
    (hb : badf N q v ≠ 0) (hno : ∀ A : SP, A.O q v ≠ 0 → A.D q v / A.O q v ≤ 1) :
    (dia N).O q v ≠ 0 ∧ q + 2 * (N.D q v / N.O q v - 1) < 0 ∧
      (dia N).D q v / (dia N).O q v - 1 =
        (1 + (N.D q v / N.O q v - 1) ^ 2 / (q + 2 * (N.D q v / N.O q v - 1))) ^ 2 - 1 ∧
      (dia N).D q v / (dia N).O q v - 1 < 0 := by
  obtain ⟨eD, eO⟩ := ser_w q (N.D q v) (N.O q v) hO
  have eDs : (SP.ser N N).D q v = N.O q v ^ 2 * (q + 2 * (N.D q v / N.O q v - 1) +
      (N.D q v / N.O q v - 1) ^ 2) := eD
  have eOs : (SP.ser N N).O q v = N.O q v ^ 2 * (q + 2 * (N.D q v / N.O q v - 1)) := eO
  have h1 := hno (SP.ser N N)
  have h2 := hno (dia N)
  have eDd : (dia N).D q v = (SP.ser N N).D q v * (SP.ser N N).D q v := rfl
  have eOd : (dia N).O q v = (SP.ser N N).O q v * (SP.ser N N).O q v := rfl
  have eb : badf N q v = N.O q v * (SP.ser N N).O q v *
      ((SP.ser N N).D q v + (SP.ser N N).O q v) := rfl
  rw [eDd, eOd, eDs, eOs] at h2 ⊢
  rw [eDs, eOs] at h1
  rw [eb, eDs, eOs] at hb
  generalize N.D q v / N.O q v - 1 = w at *
  generalize N.O q v = O at *
  obtain ⟨a1, a2, a3, a4⟩ := step_w q w O hO hneg hb h1 h2
  exact ⟨a1, a2, by rw [a3], by rw [a3]; linarith only [a4]⟩

def key_lem (q v c wlo : ℝ) (hc : 0 < c)
    (hinc : ∀ w, wlo ≤ w → w < 0 → q + 2 * w < 0 → w + c ≤ (1 + w ^ 2 / (q + 2 * w)) ^ 2 - 1)
    (N0 : SP) (K : ℕ) (hnd : ∀ k < K, badf (iter N0 k) q v ≠ 0)
    (hno : ∀ A : SP, A.O q v ≠ 0 → A.D q v / A.O q v ≤ 1)
    (hO0 : N0.O q v ≠ 0) (hw0 : wlo ≤ N0.D q v / N0.O q v - 1)
    (hw0' : N0.D q v / N0.O q v - 1 < 0) : ∀ k ≤ K, (iter N0 k).O q v ≠ 0 ∧
      wlo + k * c ≤ (iter N0 k).D q v / (iter N0 k).O q v - 1 ∧
      (iter N0 k).D q v / (iter N0 k).O q v - 1 < 0 := by
  intro k
  induction k with
  | zero => intro _; rw [Nat.cast_zero, zero_mul, add_zero]; exact ⟨hO0, hw0, hw0'⟩
  | succ k ih =>
    intro hk
    obtain ⟨hO, hlo, hneg⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨a1, a2, a3, a4⟩ := core_step q v (iter N0 k) hO hneg (hnd k (Nat.lt_of_succ_le hk)) hno
    have hkc : (0:ℝ) ≤ k * c := mul_nonneg (Nat.cast_nonneg k) hc.le
    have hi := hinc _ ((le_add_of_nonneg_right hkc).trans hlo) hneg a2
    refine ⟨a1, ?_, a4⟩
    show wlo + ((k + 1 : ℕ) : ℝ) * c ≤ (dia (iter N0 k)).D q v / (dia (iter N0 k)).O q v - 1
    rw [a3, Nat.cast_succ, add_one_mul, ← add_assoc]
    exact (add_le_add hlo le_rfl).trans hi

/-- the iteration core -/
def core (q v c wlo : ℝ) (hc : 0 < c)
    (hinc : ∀ w, wlo ≤ w → w < 0 → q + 2 * w < 0 → w + c ≤ (1 + w ^ 2 / (q + 2 * w)) ^ 2 - 1)
    (N0 : SP) (K : ℕ) (hK : 0 < wlo + K * c)
    (hnd : ∀ k < K, badf (iter N0 k) q v ≠ 0)
    (hO0 : N0.O q v ≠ 0) (hw0 : wlo ≤ N0.D q v / N0.O q v - 1)
    (hw0' : N0.D q v / N0.O q v - 1 < 0) :
    ∃ A : SP, A.O q v ≠ 0 ∧ 1 < A.D q v / A.O q v := by
  by_contra hno
  obtain ⟨_, h1, h2⟩ := key_lem q v c wlo hc hinc N0 K hnd
    (fun A hA => le_of_not_gt fun h => hno ⟨A, hA, h⟩) hO0 hw0 hw0' K le_rfl
  exact lt_asymm (hK.trans_le h1) h2

def inc_iden (q w : ℝ) (hdne : q + 2 * w ≠ 0) : (1 + w ^ 2 / (q + 2 * w)) ^ 2 - 1 - w
      = (-w) * (-(w ^ 3 - 2 * q * w - q ^ 2)) / (q + 2 * w) ^ 2 := by
  have e : 1 + w ^ 2 / (q + 2 * w) = (q + 2 * w + w ^ 2) / (q + 2 * w) := by
    rw [add_div, div_self hdne]
  rw [e, div_pow, eq_div_iff (pow_ne_zero 2 hdne), sub_mul, sub_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 hdne)]
  ring

def inc_pt (q wlo G w : ℝ) (hq : 0 < q) (hG : 0 < G) (hlo : wlo ≤ w) (hneg : w < 0)
    (hd : q + 2 * w < 0) (hgw : G ≤ -(w ^ 3 - 2 * q * w - q ^ 2)) :
    q * G / (2 * ((q + 2 * wlo) ^ 2 + 1)) ≤
      (-w) * (-(w ^ 3 - 2 * q * w - q ^ 2)) / (q + 2 * w) ^ 2 := by
  have hd2 : 0 < (q + 2 * w) ^ 2 := by
    have := mul_pos_of_neg_of_neg hd hd; rwa [← sq] at this
  have hd2le : (q + 2 * w) ^ 2 ≤ (q + 2 * wlo) ^ 2 + 1 := by
    have := sq_le_sq' (by linarith only [hlo] : -(-(q + 2 * wlo)) ≤ q + 2 * w)
      (by linarith only [hlo, hd] : q + 2 * w ≤ -(q + 2 * wlo))
    rw [neg_sq] at this
    linarith only [this]
  have hnum : q / 2 * G ≤ (-w) * (-(w ^ 3 - 2 * q * w - q ^ 2)) :=
    mul_le_mul (by linarith only [hd]) hgw hG.le (by linarith only [hneg])
  calc q * G / (2 * ((q + 2 * wlo) ^ 2 + 1)) = (q / 2 * G) / ((q + 2 * wlo) ^ 2 + 1) := by
        rw [div_mul_eq_mul_div, div_div, mul_comm 2]
    _ ≤ (q / 2 * G) / (q + 2 * w) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (half_pos hq).le hG.le) hd2 hd2le
    _ ≤ _ := div_le_div_of_nonneg_right hnum hd2.le

/-- increment bound from a lower bound on -g -/
def inc_generic (q wlo G : ℝ) (hq : 0 < q) (hG : 0 < G)
    (hg : ∀ w, wlo ≤ w → w < 0 → G ≤ -(w ^ 3 - 2 * q * w - q ^ 2)) :
    ∃ c > 0, ∀ w, wlo ≤ w → w < 0 → q + 2 * w < 0 →
      w + c ≤ (1 + w ^ 2 / (q + 2 * w)) ^ 2 - 1 := by
  refine ⟨q * G / (2 * ((q + 2 * wlo) ^ 2 + 1)), by positivity, fun w hlo hneg hd => ?_⟩
  have h1 := inc_iden q w hd.ne
  have h2 := inc_pt q wlo G w hq hG hlo hneg hd (hg w hlo hneg)
  linarith only [h1, h2]

def two_s3_lt (q s : ℝ) (hq : 32 / 27 < q) (hs2 : s ^ 2 = 2 * q / 3) :
    2 * s ^ 3 < q ^ 2 := by
  have h6 : (2 * s ^ 3) ^ 2 < (q ^ 2) ^ 2 := by
    have : (2 * s ^ 3) ^ 2 = 4 * (s ^ 2) ^ 3 := by ring
    rw [this, hs2]
    have hq3 : 0 < q ^ 3 := by positivity
    linarith only [mul_pos hq3 (sub_pos.mpr hq)]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h6

/-- case q > 32/27 : -g ≥ q^2 - 2 s^3 > 0 for w < 0 -/
def g_bound_big (q : ℝ) (hq : 32 / 27 < q) :
    ∃ G > 0, ∀ w : ℝ, w < 0 → G ≤ -(w ^ 3 - 2 * q * w - q ^ 2) := by
  have hs0 : 0 ≤ Real.sqrt (2 * q / 3) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (2 * q / 3) ^ 2 = 2 * q / 3 := Real.sq_sqrt (by linarith only [hq])
  generalize Real.sqrt (2 * q / 3) = s at hs0 hs2
  refine ⟨q ^ 2 - 2 * s ^ 3, by linarith only [two_s3_lt q s hq hs2], fun w hw => ?_⟩
  have ht : 0 ≤ (-w - s) ^ 2 * (-w + 2 * s) :=
    mul_nonneg (sq_nonneg _) (by linarith only [hw, hs0])
  have hsw : s ^ 2 * w = 2 * q / 3 * w := by rw [hs2]
  have hss : s ^ 2 * s = 2 * q / 3 * s := by rw [hs2]
  linarith only [ht, hsw, hss]

def r_sq_le (q r : ℝ) (hq : 0 < q) (hr : -Real.sqrt (2 * q / 3) ≤ r) (hr0 : r < 0) :
    r ^ 2 ≤ 2 * q / 3 := by
  rw [← Real.sq_sqrt (by linarith only [hq] : (0:ℝ) ≤ 2 * q / 3), ← neg_sq r]
  exact pow_le_pow_left₀ (neg_nonneg.mpr hr0.le) (neg_le.mp hr) 2

def g_bound_root (q r wlo : ℝ) (hq : 0 < q) (hr : -Real.sqrt (2 * q / 3) ≤ r) (hr0 : r < 0)
    (hg : r ^ 3 - 2 * q * r - q ^ 2 = 0) (hlo : r < wlo) (hlo0 : wlo < 0) :
    ∃ G > 0, ∀ w : ℝ, wlo ≤ w → w < 0 → G ≤ -(w ^ 3 - 2 * q * w - q ^ 2) := by
  have hr2 := r_sq_le q r hq hr hr0
  have ha := sq_lt_sq' (by rw [neg_neg]; exact hlo) (by linarith only [hlo0, hr0] : wlo < -r)
  rw [neg_sq] at ha
  have hb := mul_lt_mul_of_neg_right hlo hr0
  have hHpos : 0 < 2 * q - wlo ^ 2 - wlo * r - r ^ 2 := by
    linarith only [hr2, ha, hb]
  refine ⟨(wlo - r) * (2 * q - wlo ^ 2 - wlo * r - r ^ 2),
    mul_pos (sub_pos.mpr hlo) hHpos, fun w hw hw0 => ?_⟩
  have hfac : -(w ^ 3 - 2 * q * w - q ^ 2) = (w - r) * (2 * q - w ^ 2 - w * r - r ^ 2) := by
    rw [← sub_eq_zero.mp hg]; ring
  have hc := sq_le_sq' (by rw [neg_neg]; exact hw) (by linarith only [hw0, hlo0] : w ≤ -wlo)
  rw [neg_sq] at hc
  have hd := mul_le_mul_of_nonpos_right hw hr0.le
  rw [hfac]
  exact mul_le_mul (sub_le_sub_right hw r) (by linarith only [hc, hd]) hHpos.le
    (by linarith only [hw, hlo])

/-- the conclusion of `escape` -/
abbrev EGoal (q v ε : ℝ) : Prop :=
  ∃ q' v', |q'-q| < ε ∧ |v'-v| < ε ∧ v' ≠ -1 ∧ -2 < v' ∧ v' < 0 ∧ 0 < q' ∧
    ∃ A : SP, A.O q' v' ≠ 0 ∧ 1 < A.D q' v' / A.O q' v'

def small_v (ε lo hi v : ℝ) (hε : 0 < ε) (hlo : lo < v) (hhi : v < hi) :
    ∃ δ > 0, δ < ε ∧ lo < v - δ ∧ v + δ < hi := by
  have hm := lt_min hε (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi))
  have e1 := min_le_left ε (min (v - lo) (hi - v))
  have e2 := min_le_right ε (min (v - lo) (hi - v))
  have e3 := min_le_left (v - lo) (hi - v)
  have e4 := min_le_right (v - lo) (hi - v)
  exact ⟨_, half_pos hm, by linarith only [hm, e1], by linarith only [hm, e2, e3],
    by linarith only [hm, e2, e4]⟩

def fin_lem (q v ε δ : ℝ) (hq : 0 < q) (N0 : SP) (wlo G : ℝ) (hδ0 : 0 < δ) (hδε : δ < ε)
    (hlo : -2 ≤ v - δ) (hhi : v + δ ≤ 0) (hG : 0 < G)
    (hg : ∀ w, wlo ≤ w → w < 0 → G ≤ -(w ^ 3 - 2 * q * w - q ^ 2))
    (hN0 : ∀ v', v - δ < v' → v' < v + δ → N0.O q v' ≠ 0 ∧ wlo ≤ N0.D q v' / N0.O q v' - 1 ∧
          N0.D q v' / N0.O q v' - 1 < 0) :
    EGoal q v ε := by
  obtain ⟨c, hc, hinc⟩ := inc_generic q wlo G hq hG hg
  obtain ⟨K, hK⟩ := exists_nat_gt (-wlo / c)
  have hK' : 0 < wlo + K * c := by
    exact neg_lt_iff_pos_add'.mp ((div_lt_iff₀ hc).mp hK)
  obtain ⟨v', ⟨hv1, hv2⟩, hvm1, hnd⟩ := choose_v q hq.ne' N0 K (v - δ) (v + δ)
    ((sub_lt_self v hδ0).trans (lt_add_of_pos_right v hδ0))
  obtain ⟨h1, h2, h3⟩ := hN0 v' hv1 hv2
  refine ⟨q, v', by rw [sub_self, abs_zero]; exact hδ0.trans hδε,
    (abs_sub_lt_iff.mpr ⟨sub_lt_iff_lt_add'.mpr hv2, sub_lt_comm.mp hv1⟩).trans hδε, hvm1,
    lt_of_le_of_lt hlo hv1, lt_of_lt_of_le hv2 hhi, hq, core q v' c wlo hc hinc N0 K hK' hnd h1 h2 h3⟩

def edge_case (q v ε δ G : ℝ) (hq : 0 < q) (hδ0 : 0 < δ) (hδε : δ < ε)
    (hlo : -2 ≤ v - δ) (hhi : v + δ ≤ 0) (hG : 0 < G)
    (hg : ∀ w, v - δ ≤ w → w < 0 → G ≤ -(w ^ 3 - 2 * q * w - q ^ 2)) :
    EGoal q v ε := by
  refine fin_lem q v ε δ hq .edge (v - δ) G hδ0 hδε hlo hhi hG hg (fun v' h1 h2 => ?_)
  simp only [D_edge, O_edge, div_one, add_sub_cancel_left]
  exact ⟨one_ne_zero, h1.le, lt_of_lt_of_le h2 hhi⟩

def case_big (q v ε : ℝ) (hq : 32 / 27 < q) (hv : -2 < v) (hv0 : v < 0) (hε : 0 < ε) :
    EGoal q v ε := by
  obtain ⟨G, hG, hgb⟩ := g_bound_big q hq
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ3⟩ := small_v ε (-2) 0 v hε hv hv0
  exact edge_case q v ε δ G ((by norm_num : (0:ℝ) < 32 / 27).trans hq) hδ0 hδ1 hδ2.le hδ3.le hG
    (fun w _ hw => hgb w hw)

def case_high (q v ε r : ℝ) (hq : 0 < q) (hq2 : q < 2) (hv0 : v < 0) (hε : 0 < ε)
    (hr : -Real.sqrt (2 * q / 3) ≤ r) (hr0 : r < 0) (hg : r ^ 3 - 2 * q * r - q ^ 2 = 0)
    (hrv : r < v) :
    EGoal q v ε := by
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ3⟩ := small_v ε r 0 v hε hrv hv0
  obtain ⟨G, hG, hgb⟩ := g_bound_root q r (v - δ) hq hr hr0 hg hδ2
    (by linarith only [hδ0, hδ3])
  have hs : Real.sqrt (2 * q / 3) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hq2]⟩
  exact edge_case q v ε δ G hq hδ0 hδ1 (by linarith only [hs, hr, hδ2]) hδ3.le hG hgb

def case_low (q v ε r : ℝ) (hq : 0 < q) (hv : -2 < v) (hε : 0 < ε)
    (hr : -Real.sqrt (2 * q / 3) ≤ r) (hr0 : r < 0) (hg : r ^ 3 - 2 * q * r - q ^ 2 = 0)
    (hvu : v < q / r) :
    EGoal q v ε := by
  have hur : q / r * r = q := div_mul_cancel₀ q hr0.ne
  have hu0 : q / r < 0 := div_neg_of_pos_of_neg hq hr0
  have hrr := r_sq_le q r hq hr hr0
  generalize q / r = u at hur hu0 hvu
  have hu2 : u ^ 2 + 2 * u = r := by
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0.ne
    apply mul_left_cancel₀ hr2
    have e1 : r ^ 2 * (u ^ 2 + 2 * u) = (u * r) ^ 2 + 2 * (u * r) * r := by ring
    rw [e1, hur, ← sub_eq_zero.mp hg]
    ring
  have hum1 : u < -1 := by
    have h1 : r * r ≤ 2 * (u * r) / 3 := by rw [hur, ← sq]; exact hrr
    have h2 : 2 * u / 3 ≤ r := by
      by_contra h
      have := mul_pos (sub_pos.mpr (lt_of_not_ge h)) (neg_pos.mpr hr0)
      linarith only [this, h1]
    by_contra h
    have := mul_neg_of_neg_of_pos hu0 (by linarith only [h] : (0:ℝ) < u + 4 / 3)
    linarith only [this, h2, hu2]
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ3⟩ := small_v ε (-2) u v hε hv hvu
  have hwlo : r < (v + δ) * ((v + δ) + 2) := by
    have := mul_pos_of_neg_of_neg (sub_neg.mpr hδ3)
      (by linarith only [hδ3, hum1] : v + δ + u + 2 < 0)
    linarith only [this, hu2]
  have hwlo0 : (v + δ) * ((v + δ) + 2) < 0 :=
    mul_neg_of_neg_of_pos (hδ3.trans hu0) (by linarith only [hδ2, hδ0])
  obtain ⟨G, hG, hgb⟩ := g_bound_root q r ((v + δ) * ((v + δ) + 2)) hq hr hr0 hg hwlo hwlo0
  refine fin_lem q v ε δ hq (.par .edge .edge) ((v + δ) * ((v + δ) + 2)) G hδ0 hδ1 hδ2.le
    (hδ3.trans hu0).le hG hgb (fun v' h1 h2 => ?_)
  simp only [D_par, O_par, D_edge, O_edge, mul_one, div_one]
  refine ⟨one_ne_zero, ?_, ?_⟩
  · have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h2.le)
      (by linarith only [h2, hδ3, hum1] : v' + (v + δ) + 2 ≤ 0)
    linarith only [this]
  · have := mul_neg_of_neg_of_pos (by linarith only [h2, hδ3, hum1] : v' < 0)
      (by linarith only [h1, hδ2, hδ0] : 0 < v' + 2)
    linarith only [this]

def escape (q v : ℝ) (hq : 0 < q) (hq2 : q < 2) (hv : -2 < v) (hv0 : v < 0)
    (hreg : 32/27 < q ∨ ∃ w : ℝ, -Real.sqrt (2*q/3) ≤ w ∧ w < 0 ∧ w^3 - 2*q*w - q^2 = 0 ∧
      (v < q/w ∨ w < v)) :
    ∀ ε > 0, ∃ q' v', |q'-q| < ε ∧ |v'-v| < ε ∧ v' ≠ -1 ∧ -2 < v' ∧ v' < 0 ∧ 0 < q' ∧
      ∃ A : SP, A.O q' v' ≠ 0 ∧ 1 < A.D q' v' / A.O q' v' := by
  intro ε hε
  rcases hreg with hbig | ⟨r, hr, hr0, hg, hlow | hhigh⟩
  · exact case_big q v ε hbig hv hv0 hε
  · exact case_low q v ε r hq hv hε hr hr0 hg hlow
  · exact case_high q v ε r hq hq2 hv0 hε hr hr0 hg hhigh

end Dia
end OMA.W149

noncomputable section
namespace OMA.W149F
open OMA.S_mo_222201 Finset

def getL (P i : ℕ) : ℕ := (P >>> (4 * i)) % 2 ^ 4
def setL (P i x : ℕ) : ℕ := P ^^^ ((getL P i ^^^ x) <<< (4 * i))

def getL_lt (P i : ℕ) : getL P i < 16 := Nat.mod_lt _ (by norm_num)

def getL_setL (P i j x : ℕ) (hx : x < 16) :
    getL (setL P i x) j = if j = i then x else getL P j := by
  have hx' : ∀ t, 4 ≤ t → x.testBit t = false := fun t ht =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (by
      calc (16:ℕ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht))
  have hg : ∀ t, 4 ≤ t → (getL P i).testBit t = false := fun t ht =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (getL_lt P i) (by
      calc (16:ℕ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht))
  apply Nat.eq_of_testBit_eq; intro k
  split_ifs with h
  · subst h
    simp only [getL, setL, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_xor,
      Nat.testBit_shiftLeft]
    by_cases hk : k < 4
    · simp [hk]
    · simp [hk, hx' k (by omega)]
  · simp only [getL, setL, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_xor,
      Nat.testBit_shiftLeft]
    by_cases hk : k < 4
    · simp only [hk, decide_true, Bool.true_and]
      by_cases hji : 4 * j + k ≥ 4 * i
      · have h4 : 4 ≤ 4 * j + k - 4 * i := by omega
        have h5 : ¬ (4 * j + k - 4 * i < 4) := by omega
        simp [hji, hx' _ h4, h5]
      · simp [hji]
    · simp [hk]

/-- the graph of an edge set, as in `components` -/
abbrev G {n m : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ i ∈ A, e = s(a i, b i)}

def reach_edge {n m : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) (i : Fin m) (hi : i ∈ A) :
    (G a b A).Reachable (a i) (b i) := by
  by_cases h : a i = b i
  · rw [h]
  · exact SimpleGraph.Adj.reachable (by simp [G, SimpleGraph.fromEdgeSet_adj]; exact ⟨⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩, h⟩)

def cert {n m : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) (L : Fin n → Fin n)
    (h1 : ∀ i ∈ A, L (a i) = L (b i)) (h2 : ∀ x, (G a b A).Reachable x (L x)) :
    components a b A = (univ.filter (fun x => L x = x)).card := by
  have hconst : ∀ x y, (G a b A).Reachable x y → L x = L y := by
    intro x y ⟨p⟩
    induction p with
    | nil => rfl
    | @cons u w z hadj p ih =>
      rw [← ih]
      simp only [G, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at hadj
      obtain ⟨⟨i, hi, he⟩, -⟩ := hadj
      rcases Sym2.eq_iff.mp he with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [h1', h2']; exact h1 i hi
      · rw [h1', h2']; exact (h1 i hi).symm
  have hfix : ∀ x, L (L x) = L x := fun x => (hconst _ _ (h2 x)).symm
  let e : (G a b A).ConnectedComponent ≃ {x // L x = x} :=
    { toFun := fun c => ⟨c.lift (fun x => L x) (fun v w p _ => hconst v w p.reachable),
        by induction c using SimpleGraph.ConnectedComponent.ind with
          | h x => simp [hfix]⟩
      invFun := fun x => (G a b A).connectedComponentMk x.1
      left_inv := fun c => by
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h x => simp only [SimpleGraph.ConnectedComponent.lift_mk]
                 exact SimpleGraph.ConnectedComponent.sound (h2 x).symm
      right_inv := fun x => by
        apply Subtype.ext; simp [x.2] }
  unfold components
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]


def gF (P i : ℕ) : ℕ := Nat.mod (Nat.shiftRight P (Nat.mul 4 i)) 16
def sF (P i x : ℕ) : ℕ := Nat.xor P (Nat.shiftLeft (Nat.xor (gF P i) x) (Nat.mul 4 i))
def mF (a b : ℕ) : ℕ := Nat.sub b (Nat.sub b a)

def relaxE (ea eb : ℕ → ℕ) (mask P j : ℕ) : ℕ :=
  Bool.rec P (sF (sF P (ea j) (mF (gF P (ea j)) (gF P (eb j)))) (eb j)
      (mF (gF P (ea j)) (gF P (eb j))))
    (Nat.beq (Nat.mod (Nat.shiftRight mask j) 2) 1)

def relaxE_eq (ea eb : ℕ → ℕ) (mask P j : ℕ) : relaxE ea eb mask P j =
    if mask / 2 ^ j % 2 = 1 then
      setL (setL P (ea j) (min (getL P (ea j)) (getL P (eb j)))) (eb j)
        (min (getL P (ea j)) (getL P (eb j)))
    else P := by
  have hm : ∀ x y : ℕ, mF x y = min x y := fun x y => by
    show y - (y - x) = min x y; omega
  have hb : Nat.beq (Nat.mod (Nat.shiftRight mask j) 2) 1 = decide (mask / 2 ^ j % 2 = 1) := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]
    show mask >>> j % 2 = 1 ↔ _
    rw [Nat.shiftRight_eq_div_pow]
  unfold relaxE
  rw [hb, hm]
  by_cases h : mask / 2 ^ j % 2 = 1
  · simp only [h, decide_true, if_true]; rfl
  · simp only [h, decide_false, if_false]

def lab (R S : ℕ) (ea eb : ℕ → ℕ) (P0 mask : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) P0 (fun k acc => relaxE ea eb mask acc (gF S k)) R

def chk (m : ℕ) (ea eb : ℕ → ℕ) (mask L : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun j acc => Bool.and acc (Bool.or (Nat.beq (Nat.mod (Nat.shiftRight mask j) 2) 0)
      (Nat.beq (gF L (ea j)) (gF L (eb j))))) m

def ncomp (n L : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0
  (fun x acc => Nat.add acc (Bool.rec 0 1 (Nat.beq (gF L x) x))) n

def pop (m mask : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => Nat.add acc (Nat.mod (Nat.shiftRight mask j) 2)) m

def idxL (n m : ℕ) (ea eb : ℕ → ℕ) (mask L : ℕ) : ℕ :=
  Bool.rec 63 (Nat.add (Nat.mul 2 (Nat.add (ncomp n L) (pop m mask))) (Nat.mod (pop m mask) 2))
    (chk m ea eb mask L)

def idxL_eq (n m : ℕ) (ea eb : ℕ → ℕ) (mask L : ℕ) : idxL n m ea eb mask L =
    if chk m ea eb mask L = true then 2 * (ncomp n L + pop m mask) + pop m mask % 2 else 63 := by
  unfold idxL; cases chk m ea eb mask L <;> rfl

def idx (n m R S : ℕ) (ea eb : ℕ → ℕ) (P0 mask : ℕ) : ℕ := idxL n m ea eb mask (lab R S ea eb P0 mask)

def leaf (n m R S : ℕ) (ea eb : ℕ → ℕ) (P0 mask : ℕ) : ℕ := Nat.pow 1048576 (idx n m R S ea eb P0 mask)

def blk (n m R S : ℕ) (ea eb : ℕ → ℕ) (P0 lo len : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.add acc (leaf n m R S ea eb P0 (lo + i))) len

def Aof (m mask : ℕ) : Finset (Fin m) := univ.filter (fun i => mask / 2 ^ i.val % 2 = 1)


section
variable {n m : ℕ} (a b : Fin m → Fin n) (ea eb : ℕ → ℕ)

def Inv (A : Finset (Fin m)) (P : ℕ) : Prop :=
  ∀ x : Fin n, ∃ y : Fin n, getL P x.val = y.val ∧ (G a b A).Reachable x y

variable {a b ea eb}

def relax_inv (hn : n ≤ 16) (ha : ∀ j : Fin m, ea j = (a j).val) (hb : ∀ j : Fin m, eb j = (b j).val)
    (mask P j : ℕ) (hj : j < m) (hP : Inv a b (Aof m mask) P) :
    Inv a b (Aof m mask) (relaxE ea eb mask P j) := by
  rw [relaxE_eq]
  split_ifs with hbit
  · set J : Fin m := ⟨j, hj⟩
    have hJ : J ∈ Aof m mask := by simp [Aof, J, hbit]
    have hea : ea j = (a J).val := ha J
    have heb : eb j = (b J).val := hb J
    obtain ⟨ya, hya, ra⟩ := hP (a J)
    obtain ⟨yb, hyb, rb⟩ := hP (b J)
    have rab := reach_edge a b (Aof m mask) J hJ
    let ym : Fin n := if ya.val ≤ yb.val then ya else yb
    have hym : min (getL P (ea j)) (getL P (eb j)) = ym.val := by
      rw [hea, heb, hya, hyb]; simp only [ym]; split_ifs with h
      · exact min_eq_left h
      · exact min_eq_right (by omega)
    have rA : (G a b (Aof m mask)).Reachable (a J) ym := by
      simp only [ym]; split_ifs
      · exact ra
      · exact rab.trans rb
    have rB : (G a b (Aof m mask)).Reachable (b J) ym := rab.symm.trans rA
    have hlt : ym.val < 16 := lt_of_lt_of_le ym.2 hn
    intro x
    rw [hym, getL_setL _ _ _ _ hlt, getL_setL _ _ _ _ hlt]
    by_cases h2 : x.val = eb j
    · rw [if_pos h2]; refine ⟨ym, rfl, ?_⟩
      have : x = b J := Fin.ext (h2.trans heb)
      rw [this]; exact rB
    · rw [if_neg h2]
      by_cases h1 : x.val = ea j
      · rw [if_pos h1]; refine ⟨ym, rfl, ?_⟩
        have : x = a J := Fin.ext (h1.trans hea)
        rw [this]; exact rA
      · rw [if_neg h1]; exact hP x
  · exact hP

def lab_inv (hn : n ≤ 16) (ha : ∀ j : Fin m, ea j = (a j).val) (hb : ∀ j : Fin m, eb j = (b j).val)
    (P0 mask R S : ℕ) (hS : ∀ k < R, gF S k < m) (h0 : ∀ x : Fin n, getL P0 x.val = x.val) :
    Inv a b (Aof m mask) (lab R S ea eb P0 mask) := by
  induction R with
  | zero => intro x; exact ⟨x, h0 x, SimpleGraph.Reachable.refl _⟩
  | succ r ih =>
    exact relax_inv hn ha hb mask _ (gF S r) (hS r (by omega)) (ih fun k hk => hS k (by omega))

def chk_spec (mask L : ℕ) (h : chk m ea eb mask L = true) :
    ∀ j < m, mask / 2 ^ j % 2 = 1 → getL L (ea j) = getL L (eb j) := by
  have : ∀ k, chk k ea eb mask L = true →
      ∀ j < k, mask / 2 ^ j % 2 = 1 → getL L (ea j) = getL L (eb j) := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj hbit
      have hk' : (chk k ea eb mask L && (Nat.beq (Nat.mod (Nat.shiftRight mask k) 2) 0 ||
          Nat.beq (gF L (ea k)) (gF L (eb k)))) = true := hk
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hk'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · exact ih hk'.1 j hj hbit
      · subst hj; rcases hk'.2 with h' | h'
        · have h2 := Nat.eq_of_beq_eq_true h'
          have h3 : mask >>> j % 2 = 0 := h2
          rw [Nat.shiftRight_eq_div_pow] at h3; omega
        · exact Nat.eq_of_beq_eq_true h'
  exact this m h

def ncomp_eq (n L : ℕ) : ncomp n L = ∑ x ∈ range n, if getL L x = x then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    show ncomp n L + Bool.rec 0 1 (Nat.beq (gF L n) n) = _
    congr 1
    by_cases h : getL L n = n
    · rw [if_pos h, show Nat.beq (gF L n) n = true by
        rw [show gF L n = n from h]; exact Nat.beq_refl n]
    · rw [if_neg h, show Nat.beq (gF L n) n = false from
        Bool.eq_false_iff.mpr fun h' => h (Nat.eq_of_beq_eq_true h')]

def pop_eq (m mask : ℕ) : pop m mask = ∑ j ∈ range m, mask / 2 ^ j % 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    show pop m mask + mask >>> m % 2 = _
    rw [Nat.shiftRight_eq_div_pow]

def card_Aof (m mask : ℕ) : (Aof m mask).card = pop m mask := by
  rw [pop_eq, Aof, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.mod_two_eq_zero_or_one (mask / 2 ^ i.val) with h | h <;> simp [h]

def comp_eq (hn : n ≤ 16) (ha : ∀ j : Fin m, ea j = (a j).val) (hb : ∀ j : Fin m, eb j = (b j).val)
    (R S : ℕ) (hS : ∀ k < R, gF S k < m) (P0 mask : ℕ) (h0 : ∀ x : Fin n, getL P0 x.val = x.val)
    (hc : chk m ea eb mask (lab R S ea eb P0 mask) = true) :
    components a b (Aof m mask) = ncomp n (lab R S ea eb P0 mask) := by
  set Lp := lab R S ea eb P0 mask
  have hI := lab_inv hn ha hb P0 mask R S hS h0 (a := a) (b := b)
  choose L hL hR using hI
  rw [cert a b (Aof m mask) L ?_ hR, ncomp_eq, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have : (L x = x) ↔ (getL Lp x.val = x.val) := by
      rw [hL x]; exact Fin.val_inj.symm
    simp only [this]
  · intro i hi
    have hbit : mask / 2 ^ i.val % 2 = 1 := by simpa [Aof] using hi
    have := chk_spec mask Lp hc i.val i.2 hbit
    rw [ha i, hb i, hL, hL] at this
    exact Fin.ext this

end


def bit_iff (x k : ℕ) : x / 2 ^ k % 2 = 1 ↔ x.testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simp

def sum_map_val {m : ℕ} (A : Finset (Fin m)) :
    ∑ i ∈ A, 2 ^ i.val = ∑ k ∈ A.map Fin.valEmbedding, 2 ^ k := by
  rw [Finset.sum_map]; rfl

def bit_sum {m : ℕ} (A : Finset (Fin m)) (i : Fin m) :
    (∑ i ∈ A, 2 ^ i.val) / 2 ^ i.val % 2 = 1 ↔ i ∈ A := by
  rw [bit_iff, sum_map_val, ← Nat.mem_bitIndices, ← List.mem_toFinset,
    Finset.toFinset_bitIndices_sum_two_pow]
  simp only [Finset.mem_map, Fin.valEmbedding_apply]
  exact ⟨fun ⟨a, ha, h⟩ => (Fin.ext h) ▸ ha, fun h => ⟨i, h, rfl⟩⟩

def sum_Aof {m mask : ℕ} (hm : mask < 2 ^ m) : ∑ i ∈ Aof m mask, 2 ^ i.val = mask := by
  rw [sum_map_val]
  have : (Aof m mask).map Fin.valEmbedding = mask.bitIndices.toFinset := by
    ext k
    simp only [Finset.mem_map, Aof, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, List.mem_toFinset, Nat.mem_bitIndices]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact (bit_iff _ _).mp hi
    · intro h
      have hk : k < m := by
        by_contra hk
        have : mask < 2 ^ k := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.testBit_lt_two_pow this] at h; exact absurd h (by simp)
      exact ⟨⟨k, hk⟩, (bit_iff _ _).mpr h, rfl⟩
  rw [this, Finset.sum_toFinset_bitIndices_two_pow]

def sum_masks {m : ℕ} (F : Finset (Fin m) → ℝ) :
    ∑ A ∈ (univ : Finset (Fin m)).powerset, F A = ∑ mask ∈ range (2 ^ m), F (Aof m mask) := by
  apply Finset.sum_nbij' (fun A => ∑ i ∈ A, 2 ^ i.val) (fun mask => Aof m mask)
  · intro A _
    rw [Finset.mem_range, sum_map_val]
    exact Nat.geomSum_lt le_rfl (by simp)
  · intro _ _; simp
  · intro A _
    ext i; simp only [Aof, Finset.mem_filter, Finset.mem_univ, true_and]; exact bit_sum A i
  · intro mask hm; exact sum_Aof (Finset.mem_range.mp hm)
  · intro A _
    congr 1
    ext i; simp only [Aof, Finset.mem_filter, Finset.mem_univ, true_and]; exact (bit_sum A i).symm


def digsum_lt (B : ℕ) (hB : 0 < B) (c : ℕ → ℕ) (hc : ∀ j, c j < B) (J : ℕ) :
    ∑ j ∈ range J, c j * B ^ j < B ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := hc J
    have h1 : c J * B ^ J + B ^ J ≤ B ^ J * B := by nlinarith [pow_pos hB J]
    omega

def digit (B : ℕ) (hB : 0 < B) (c : ℕ → ℕ) (hc : ∀ j, c j < B) (J i : ℕ) (hi : i < J) :
    (∑ j ∈ range J, c j * B ^ j) / B ^ i % B = c i := by
  induction J with
  | zero => omega
  | succ J ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · have e : c J * B ^ J = (c J * B ^ (J - i)) * B ^ i := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
      rw [e, Nat.add_mul_div_right _ _ (pow_pos hB i), Nat.add_mod]
      have : c J * B ^ (J - i) % B = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        exact Dvd.dvd.mul_left (dvd_pow_self B (by omega)) _
      rw [this, add_zero, Nat.mod_mod, ih hi]
    · subst hi
      rw [Nat.add_mul_div_right _ _ (pow_pos hB i), Nat.div_eq_of_lt (digsum_lt B hB c hc i),
        zero_add, Nat.mod_eq_of_lt (hc i)]


def blk_eq (n m R S : ℕ) (ea eb : ℕ → ℕ) (P0 N : ℕ) :
    blk n m R S ea eb P0 0 N = ∑ mask ∈ range N, (2 ^ 20) ^ idx n m R S ea eb P0 mask := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    show blk n m R S ea eb P0 0 N + 1048576 ^ idx n m R S ea eb P0 (0 + N) = _
    rw [Nat.zero_add]; norm_num

def blk_add (n m R S : ℕ) (ea eb : ℕ → ℕ) (P0 lo x y : ℕ) :
    blk n m R S ea eb P0 lo (x + y) = blk n m R S ea eb P0 lo x + blk n m R S ea eb P0 (lo + x) y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    show blk n m R S ea eb P0 lo (x + y) + leaf n m R S ea eb P0 (lo + (x + y)) =
      blk n m R S ea eb P0 lo x + (blk n m R S ea eb P0 (lo + x) y + leaf n m R S ea eb P0 (lo + x + y))
    rw [ih, Nat.add_assoc lo x y]; ring

def ncomp_le (n L : ℕ) : ncomp n L ≤ n := by
  rw [ncomp_eq]
  calc ∑ x ∈ range n, (if getL L x = x then 1 else 0) ≤ ∑ x ∈ range n, 1 :=
        Finset.sum_le_sum fun x _ => by split_ifs <;> omega
    _ = n := by simp

def pop_le (m mask : ℕ) : pop m mask ≤ m := by
  rw [pop_eq]
  calc ∑ j ∈ range m, mask / 2 ^ j % 2 ≤ ∑ j ∈ range m, 1 :=
        Finset.sum_le_sum fun x _ => by have := Nat.mod_lt (mask / 2 ^ x) (show 2 > 0 by norm_num); omega
    _ = m := by simp

def rc_formula {n m : ℕ} (a b : Fin m → Fin n) (ea eb : ℕ → ℕ) (hn : n ≤ 16) (hnm : n + m ≤ 31)
    (hm20 : 2 ^ m < 2 ^ 20)
    (ha : ∀ j : Fin m, ea j = (a j).val) (hb : ∀ j : Fin m, eb j = (b j).val)
    (R S : ℕ) (hS : ∀ k < R, gF S k < m) (P0 : ℕ) (h0 : ∀ x : Fin n, getL P0 x.val = x.val) (V : ℕ)
    (hV : blk n m R S ea eb P0 0 (2 ^ m) = V) (hfail : V / (2 ^ 20) ^ 63 % 2 ^ 20 = 0) (q : ℝ) :
    randomCluster a b q (-q) =
      ∑ j ∈ range 64, ((V / (2 ^ 20) ^ j % 2 ^ 20 : ℕ) : ℝ) * ((-1) ^ (j % 2) * q ^ (j / 2)) := by
  set B : ℕ := 2 ^ 20 with hBdef
  have hB : 0 < B := by positivity
  set N : ℕ := 2 ^ m
  let g : ℕ → ℕ := fun mask => idx n m R S ea eb P0 mask
  have hg : ∀ mask ∈ range N, g mask ∈ range 64 := by
    intro mask _
    simp only [g, idx, idxL_eq, Finset.mem_range]
    have := ncomp_le n (lab R S ea eb P0 mask); have := pop_le m mask
    split_ifs <;> omega
  let cnt : ℕ → ℕ := fun j => ((range N).filter (fun mask => g mask = j)).card
  have hcnt : ∀ j, cnt j < B := fun j =>
    lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (by simp)) hm20
  have hVsum : V = ∑ j ∈ range 64, cnt j * B ^ j := by
    rw [← hV, blk_eq, ← Finset.sum_fiberwise_of_maps_to' hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_const, smul_eq_mul]
  have hdig : ∀ j < 64, V / B ^ j % B = cnt j := fun j hj => by
    rw [hVsum]; exact digit B hB cnt hcnt 64 j hj
  have h63 : cnt 63 = 0 := by rw [← hdig 63 (by norm_num)]; exact hfail
  have hpass : ∀ mask ∈ range N, chk m ea eb mask (lab R S ea eb P0 mask) = true := by
    intro mask hmask
    by_contra hc
    have : mask ∈ (range N).filter (fun mask => g mask = 63) := by
      rw [Finset.mem_filter]
      refine ⟨hmask, ?_⟩
      simp [g, idx, idxL_eq, hc]
    have := Finset.card_pos.mpr ⟨mask, this⟩
    simp only [cnt] at h63; omega
  let T : ℕ → ℝ := fun j => (-1) ^ (j % 2) * q ^ (j / 2)
  have hterm : ∀ mask ∈ range N,
      q ^ components a b (Aof m mask) * (-q) ^ (Aof m mask).card = T (g mask) := by
    intro mask hmask
    rw [comp_eq hn ha hb R S hS P0 mask h0 (hpass mask hmask), card_Aof]
    simp only [T, g, idx, idxL_eq, hpass mask hmask, if_true]
    set k := ncomp n (lab R S ea eb P0 mask)
    set p := pop m mask
    have e1 : (2 * (k + p) + p % 2) % 2 = p % 2 := by omega
    have e2 : (2 * (k + p) + p % 2) / 2 = k + p := by omega
    rw [e1, e2, neg_pow, neg_one_pow_eq_pow_mod_two (R := ℝ) p, pow_add]; ring
  unfold randomCluster
  rw [sum_masks (fun A => q ^ components a b A * (-q) ^ A.card)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_fiberwise_of_maps_to' hg]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_const, nsmul_eq_mul, hdig j (Finset.mem_range.mp hj)]

end OMA.W149F

namespace OMA.W149
open OMA.S_mo_222201 OMA.W149F Finset

def k4A : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def k4B : Fin 6 → Fin 4 := ![1,2,3,2,3,3]
def k4ea (j : ℕ) : ℕ := gF 2166784 j
def k4eb (j : ℕ) : ℕ := gF 3351329 j
abbrev k4S : ℕ := 893603858

def k4_blk : blk 4 6 8 k4S k4ea k4eb 12816 0 (2 ^ 6) = 1942680008266295860014233340530118499485523406335290534450548261847159482217045950464 := by decide +kernel

def k4_flow (q : ℝ) : randomCluster k4A k4B q (-q) = q^4 * ((q-1)*(q-2)*(q-3)) := by
  rw [rc_formula k4A k4B k4ea k4eb (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) 8 k4S (by decide) 12816 (by decide) _ k4_blk (by norm_num) q]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

end OMA.W149

namespace OMA.W149
open OMA.S_mo_222201 OMA.W149F Finset

def petA : Fin 15 → Fin 10 := ![0,1,2,3,4,5,6,7,8,9,0,1,2,3,4]
def petB : Fin 15 → Fin 10 := ![1,2,3,4,0,7,8,9,5,6,5,6,7,8,9]
def pea (j : ℕ) : ℕ := gF 302322371993547280 j
def peb (j : ℕ) : ℕ := gF 686628955220886305 j
abbrev peS : ℕ := 3450308436661993688620733825908106632309616194414990336965498890
abbrev P0p : ℕ := 654820258320

def pc0 : blk 10 15 53 peS pea peb P0p 0 64 = 2977134254012510926147303352200075812716490799933439576994108980220805536663900089412814688626943673879610499920946805544102978239556747264 := by decide +kernel
def pc1 : blk 10 15 53 peS pea peb P0p 0 128 = 5954268508025021852294606704400151625432981599866879153988217960441611073327800178825629377253887347759220999841893611088205956479113494528 := by
  rw [show (128 : ℕ) = 64 + 64 from rfl, blk_add, pc0]; decide +kernel
def pc2 : blk 10 15 53 peS pea peb P0p 0 192 = 8931402762037532778441910056600227438149472399800318730982326940662416609991700268238444065880831021638831499762840416632308934718670241792 := by
  rw [show (192 : ℕ) = 128 + 64 from rfl, blk_add, pc1]; decide +kernel
def pc3 : blk 10 15 53 peS pea peb P0p 0 256 = 11908537016050043704589213408800303250865963199733758307976435920883222146655600357651258754507774695518441999683787222176411912958226989056 := by
  rw [show (256 : ℕ) = 192 + 64 from rfl, blk_add, pc2]; decide +kernel
def pc4 : blk 10 15 53 peS pea peb P0p 0 320 = 14885671270062554630736516761000379063582453999667197884970544901104027683319500447064073443134718369398052499604734027720514891197783736320 := by
  rw [show (320 : ℕ) = 256 + 64 from rfl, blk_add, pc3]; decide +kernel
def pc5 : blk 10 15 53 peS pea peb P0p 0 384 = 17862805524075065556883820113200454876298944799600637461964653881324833219983400536476888131761662043277662999525680833264617869437340483584 := by
  rw [show (384 : ℕ) = 320 + 64 from rfl, blk_add, pc4]; decide +kernel
def pc6 : blk 10 15 53 peS pea peb P0p 0 448 = 20839939778087576483031123465400530689015435599534077038958762861545638756647300625889702820388605717157273499446627638808720847676897230848 := by
  rw [show (448 : ℕ) = 384 + 64 from rfl, blk_add, pc5]; decide +kernel
def pc7 : blk 10 15 53 peS pea peb P0p 0 512 = 23817074032100087409178426817600606501731926399467516615952871841766444293311200715302517509015549391036883999367574444352823825916453978112 := by
  rw [show (512 : ℕ) = 448 + 64 from rfl, blk_add, pc6]; decide +kernel
def pc8 : blk 10 15 53 peS pea peb P0p 0 576 = 26794208286112598335325730169800682314448417199400956192946980821987249829975100804715332197642493064916494499288521249896926804156010725376 := by
  rw [show (576 : ℕ) = 512 + 64 from rfl, blk_add, pc7]; decide +kernel
def pc9 : blk 10 15 53 peS pea peb P0p 0 640 = 29771342540125109261473033522000758127164907999334395769941089802208055366639000894128146886269436738796104999209468055441029782395567472640 := by
  rw [show (640 : ℕ) = 576 + 64 from rfl, blk_add, pc8]; decide +kernel
def pc10 : blk 10 15 53 peS pea peb P0p 0 704 = 32748476794137620187620336874200833939881398799267835346935198782428860903302900983540961574896380412675715499130414860985132760635124219904 := by
  rw [show (704 : ℕ) = 640 + 64 from rfl, blk_add, pc9]; decide +kernel
def pc11 : blk 10 15 53 peS pea peb P0p 0 768 = 35725611048150131113767640226400909752597889599201274923929307762649666439966801072953776263523324086555325999051361666529235738874680967168 := by
  rw [show (768 : ℕ) = 704 + 64 from rfl, blk_add, pc10]; decide +kernel
def pc12 : blk 10 15 53 peS pea peb P0p 0 832 = 38702745302162642039914943578600985565314380399134714500923416742870471976630701162366590952150267760434936498972308472073338717114237714432 := by
  rw [show (832 : ℕ) = 768 + 64 from rfl, blk_add, pc11]; decide +kernel
def pc13 : blk 10 15 53 peS pea peb P0p 0 896 = 41679879556175152966062246930801061378030871199068154077917525723091277513294601251779405640777211434314546998893255277617441695353794461696 := by
  rw [show (896 : ℕ) = 832 + 64 from rfl, blk_add, pc12]; decide +kernel
def pc14 : blk 10 15 53 peS pea peb P0p 0 960 = 44657013810187663892209550283001137190747361999001593654911634703312083049958501341192220329404155108194157498814202083161544673593351208960 := by
  rw [show (960 : ℕ) = 896 + 64 from rfl, blk_add, pc13]; decide +kernel
def pc15 : blk 10 15 53 peS pea peb P0p 0 1024 = 3121843818606440817861507924572887916429073788707185940508930931198366343960993346242935218109880039936030999956145436865707205236822223590785024 := by
  rw [show (1024 : ℕ) = 960 + 64 from rfl, blk_add, pc14]; decide +kernel
def pc16 : blk 10 15 53 peS pea peb P0p 0 1088 = 3121846795740694830372434071876240116504886505197985873948507925307346564766530010143024630924568666879704879566645357812512749339800463147532288 := by
  rw [show (1088 : ℕ) = 1024 + 64 from rfl, blk_add, pc15]; decide +kernel
def pc17 : blk 10 15 53 peS pea peb P0p 0 1152 = 3121849772874948842883360219179592316580699221688785807388084919416326785572066674043114043739257293823378759177145278759318293442778702704279552 := by
  rw [show (1152 : ℕ) = 1088 + 64 from rfl, blk_add, pc16]; decide +kernel
def pc18 : blk 10 15 53 peS pea peb P0p 0 1216 = 3121852750009202855394286366482944516656511938179585740827661913525307006377603337943203456553945920767052638787645199706123837545756942261026816 := by
  rw [show (1216 : ℕ) = 1152 + 64 from rfl, blk_add, pc17]; decide +kernel
def pc19 : blk 10 15 53 peS pea peb P0p 0 1280 = 3121855727143456867905212513786296716732324654670385674267238907634287227183140001843292869368634547710726518398145120652929381648735181817774080 := by
  rw [show (1280 : ℕ) = 1216 + 64 from rfl, blk_add, pc18]; decide +kernel
def pc20 : blk 10 15 53 peS pea peb P0p 0 1344 = 3121858704277710880416138661089648916808137371161185607706815901743267447988676665743382282183323174654400398008645041599734925751713421374521344 := by
  rw [show (1344 : ℕ) = 1280 + 64 from rfl, blk_add, pc19]; decide +kernel
def pc21 : blk 10 15 53 peS pea peb P0p 0 1408 = 3121861681411964892927064808393001116883950087651985541146392895852247668794213329643471694998011801598074277619144962546540469854691660931268608 := by
  rw [show (1408 : ℕ) = 1344 + 64 from rfl, blk_add, pc20]; decide +kernel
def pc22 : blk 10 15 53 peS pea peb P0p 0 1472 = 3121864658546218905437990955696353316959762804142785474585969889961227889599749993543561107812700428541748157229644883493346013957669900488015872 := by
  rw [show (1472 : ℕ) = 1408 + 64 from rfl, blk_add, pc21]; decide +kernel
def pc23 : blk 10 15 53 peS pea peb P0p 0 1536 = 3121867635680472917948917102999705517035575520633585408025546884070208110405286657443650520627389055485422036840144804440151558060648140044763136 := by
  rw [show (1536 : ℕ) = 1472 + 64 from rfl, blk_add, pc22]; decide +kernel
def pc24 : blk 10 15 53 peS pea peb P0p 0 1600 = 3121870612814726930459843250303057717111388237124385341465123878179188331210823321343739933442077682429095916450644725386957102163626379601510400 := by
  rw [show (1600 : ℕ) = 1536 + 64 from rfl, blk_add, pc23]; decide +kernel
def pc25 : blk 10 15 53 peS pea peb P0p 0 1664 = 3121873589948980942970769397606409917187200953615185274904700872288168552016359985243829346256766309372769796061144646333762646266604619158257664 := by
  rw [show (1664 : ℕ) = 1600 + 64 from rfl, blk_add, pc24]; decide +kernel
def pc26 : blk 10 15 53 peS pea peb P0p 0 1728 = 3121876567083234955481695544909762117263013670105985208344277866397148772821896649143918759071454936316443675671644567280568190369582858715004928 := by
  rw [show (1728 : ℕ) = 1664 + 64 from rfl, blk_add, pc25]; decide +kernel
def pc27 : blk 10 15 53 peS pea peb P0p 0 1792 = 3121879544217488967992621692213114317338826386596785141783854860506128993627433313044008171886143563260117555282144488227373734472561098271752192 := by
  rw [show (1792 : ℕ) = 1728 + 64 from rfl, blk_add, pc26]; decide +kernel
def pc28 : blk 10 15 53 peS pea peb P0p 0 1856 = 3121882521351742980503547839516466517414639103087585075223431854615109214432969976944097584700832190203791434892644409174179278575539337828499456 := by
  rw [show (1856 : ℕ) = 1792 + 64 from rfl, blk_add, pc27]; decide +kernel
def pc29 : blk 10 15 53 peS pea peb P0p 0 1920 = 3121885498485996993014473986819818717490451819578385008663008848724089435238506640844186997515520817147465314503144330120984822678517577385246720 := by
  rw [show (1920 : ℕ) = 1856 + 64 from rfl, blk_add, pc28]; decide +kernel
def pc30 : blk 10 15 53 peS pea peb P0p 0 1984 = 3121888475620251005525400134123170917566264536069184942102585842833069656044043304744276410330209444091139194113644251067790366781495816941993984 := by
  rw [show (1984 : ℕ) = 1920 + 64 from rfl, blk_add, pc29]; decide +kernel
def pc31 : blk 10 15 53 peS pea peb P0p 0 2048 = 3273393729829274509751594667840933191588717270027555716553270272892134661906123007563496725097850688626671487715209266980453357933811738382390733570048 := by
  rw [show (2048 : ℕ) = 1984 + 64 from rfl, blk_add, pc30]; decide +kernel
def pc32 : blk 10 15 53 peS pea peb P0p 0 2112 = 3273393729832251644005607178767080494940917345840272207353203712469128770886343813100160625187263503315298431389088877480374304739355841360630290317312 := by
  rw [show (2112 : ℕ) = 2048 + 64 from rfl, blk_add, pc31]; decide +kernel
def pc33 : blk 10 15 53 peS pea peb P0p 0 2176 = 3273393729835228778259619689693227798293117421652988698153137152046122879866564618636824525276676318003925375062968487980295251544899944338869847064576 := by
  rw [show (2176 : ℕ) = 2112 + 64 from rfl, blk_add, pc32]; decide +kernel
def pc34 : blk 10 15 53 peS pea peb P0p 0 2240 = 3273393729838205912513632200619375101645317497465705188953070591623116988846785424173488425366089132692552318736848098480216198350444047317109403811840 := by
  rw [show (2240 : ℕ) = 2176 + 64 from rfl, blk_add, pc33]; decide +kernel
def pc35 : blk 10 15 53 peS pea peb P0p 0 2304 = 3273393729841183046767644711545522404997517573278421679753004031200111097827006229710152325455501947381179262410727708980137145155988150295348960559104 := by
  rw [show (2304 : ℕ) = 2240 + 64 from rfl, blk_add, pc34]; decide +kernel
def pc36 : blk 10 15 53 peS pea peb P0p 0 2368 = 3273393729844160181021657222471669708349717649091138170552937470777105206807227035246816225544914762069806206084607319480058091961532253273588517306368 := by
  rw [show (2368 : ℕ) = 2304 + 64 from rfl, blk_add, pc35]; decide +kernel
def pc37 : blk 10 15 53 peS pea peb P0p 0 2432 = 3273393729847137315275669733397817011701917724903854661352870910354099315787447840783480125634327576758433149758486929979979038767076356251828074053632 := by
  rw [show (2432 : ℕ) = 2368 + 64 from rfl, blk_add, pc36]; decide +kernel
def pc38 : blk 10 15 53 peS pea peb P0p 0 2496 = 3273393729850114449529682244323964315054117800716571152152804349931093424767668646320144025723740391447060093432366540479899985572620459230067630800896 := by
  rw [show (2496 : ℕ) = 2432 + 64 from rfl, blk_add, pc37]; decide +kernel
def pc39 : blk 10 15 53 peS pea peb P0p 0 2560 = 3273393729853091583783694755250111618406317876529287642952737789508087533747889451856807925813153206135687037106246150979820932378164562208307187548160 := by
  rw [show (2560 : ℕ) = 2496 + 64 from rfl, blk_add, pc38]; decide +kernel
def pc40 : blk 10 15 53 peS pea peb P0p 0 2624 = 3273393729856068718037707266176258921758517952342004133752671229085081642728110257393471825902566020824313980780125761479741879183708665186546744295424 := by
  rw [show (2624 : ℕ) = 2560 + 64 from rfl, blk_add, pc39]; decide +kernel
def pc41 : blk 10 15 53 peS pea peb P0p 0 2688 = 3273393729859045852291719777102406225110718028154720624552604668662075751708331062930135725991978835512940924454005371979662825989252768164786301042688 := by
  rw [show (2688 : ℕ) = 2624 + 64 from rfl, blk_add, pc40]; decide +kernel
def pc42 : blk 10 15 53 peS pea peb P0p 0 2752 = 3273393729862022986545732288028553528462918103967437115352538108239069860688551868466799626081391650201567868127884982479583772794796871143025857789952 := by
  rw [show (2752 : ℕ) = 2688 + 64 from rfl, blk_add, pc41]; decide +kernel
def pc43 : blk 10 15 53 peS pea peb P0p 0 2816 = 3273393729865000120799744798954700831815118179780153606152471547816063969668772674003463526170804464890194811801764592979504719600340974121265414537216 := by
  rw [show (2816 : ℕ) = 2752 + 64 from rfl, blk_add, pc42]; decide +kernel
def pc44 : blk 10 15 53 peS pea peb P0p 0 2880 = 3273393729867977255053757309880848135167318255592870096952404987393058078648993479540127426260217279578821755475644203479425666405885077099504971284480 := by
  rw [show (2880 : ℕ) = 2816 + 64 from rfl, blk_add, pc43]; decide +kernel
def pc45 : blk 10 15 53 peS pea peb P0p 0 2944 = 3273393729870954389307769820806995438519518331405586587752338426970052187629214285076791326349630094267448699149523813979346613211429180077744528031744 := by
  rw [show (2944 : ℕ) = 2880 + 64 from rfl, blk_add, pc44]; decide +kernel
def pc46 : blk 10 15 53 peS pea peb P0p 0 3008 = 3273393729873931523561782331733142741871718407218303078552271866547046296609435090613455226439042908956075642823403424479267560016973283055984084779008 := by
  rw [show (3008 : ℕ) = 2944 + 64 from rfl, blk_add, pc45]; decide +kernel
def pc47 : blk 10 15 53 peS pea peb P0p 0 3072 = 6546784337814730413062371474173941810289518110981322725920600036853338125445902054133647207260483267373303039399418577815469850160418239942557876355072 := by
  rw [show (3072 : ℕ) = 3008 + 64 from rfl, blk_add, pc46]; decide +kernel
def pc48 : blk 10 15 53 peS pea peb P0p 0 3136 = 6546784337817707547316383985100089113641718186794039216720533476430332234426122859670311107349896082061929983073298188315390796965962342920797433102336 := by
  rw [show (3136 : ℕ) = 3072 + 64 from rfl, blk_add, pc47]; decide +kernel
def pc49 : blk 10 15 53 peS pea peb P0p 0 3200 = 6546784337820684681570396496026236416993918262606755707520466916007326343406343665206975007439308896750556926747177798815311743771506445899036989849600 := by
  rw [show (3200 : ℕ) = 3136 + 64 from rfl, blk_add, pc48]; decide +kernel
def pc50 : blk 10 15 53 peS pea peb P0p 0 3264 = 6546784337823661815824409006952383720346118338419472198320400355584320452386564470743638907528721711439183870421057409315232690577050548877276546596864 := by
  rw [show (3264 : ℕ) = 3200 + 64 from rfl, blk_add, pc49]; decide +kernel
def pc51 : blk 10 15 53 peS pea peb P0p 0 3328 = 6546784337826638950078421517878531023698318414232188689120333795161314561366785276280302807618134526127810814094937019815153637382594651855516103344128 := by
  rw [show (3328 : ℕ) = 3264 + 64 from rfl, blk_add, pc50]; decide +kernel
def pc52 : blk 10 15 53 peS pea peb P0p 0 3392 = 6546784337829616084332434028804678327050518490044905179920267234738308670347006081816966707707547340816437757768816630315074584188138754833755660091392 := by
  rw [show (3392 : ℕ) = 3328 + 64 from rfl, blk_add, pc51]; decide +kernel
def pc53 : blk 10 15 53 peS pea peb P0p 0 3456 = 9820178067521942418400752884201434637885175777371160592724030816646055513740610483156053623569953299345153597910654899300863700286293436688340411744256 := by
  rw [show (3456 : ℕ) = 3392 + 64 from rfl, blk_add, pc52]; decide +kernel
def pc54 : blk 10 15 53 peS pea peb P0p 0 3520 = 9820178067524919552654765395127581941237375853183877083523964256223049622720831288692717523659366114033780541584534509800784647091837539666579968491520 := by
  rw [show (3520 : ℕ) = 3456 + 64 from rfl, blk_add, pc53]; decide +kernel
def pc55 : blk 10 15 53 peS pea peb P0p 0 3584 = 13093571797217245886723084250524338252072033140510132496327727838130796466114435690031804439521772072562496381726372778786573763189992221521164720144384 := by
  rw [show (3584 : ℕ) = 3520 + 64 from rfl, blk_add, pc54]; decide +kernel
def pc56 : blk 10 15 53 peS pea peb P0p 0 3648 = 13093571797220223020977096761450485555424233216322848987127661277707790575094656495568468339611184887251123325400252389286494709995536324499404276891648 := by
  rw [show (3648 : ℕ) = 3584 + 64 from rfl, blk_add, pc55]; decide +kernel
def pc57 : blk 10 15 53 peS pea peb P0p 0 3712 = 13093571797223200155231109272376632858776433292135565477927594717284784684074877301105132239700597701939750269074131999786415656801080427477643833638912 := by
  rw [show (3712 : ℕ) = 3648 + 64 from rfl, blk_add, pc56]; decide +kernel
def pc58 : blk 10 15 53 peS pea peb P0p 0 3776 = 13093574919001521805245044648806197492527739139542436788456892382671431575164186282537658265108501446235892915622147081982602909162314161950933412478976 := by
  rw [show (3776 : ℕ) = 3712 + 64 from rfl, blk_add, pc57]; decide +kernel
def pc59 : blk 10 15 53 peS pea peb P0p 0 3840 = 16366965526918503623553440638699536472963290655274537381531291738769525636448702507980883055652416475157093052889849879272125719704779212310468142039040 := by
  rw [show (3840 : ℕ) = 3776 + 64 from rfl, blk_add, pc58]; decide +kernel
def pc60 : blk 10 15 53 peS pea peb P0p 0 3904 = 16366965526921480757807453149625683776315490731087253872331225178346519745428923313517546955741829289845719996563729489772046666510323315288707698786304 := by
  rw [show (3904 : ℕ) = 3840 + 64 from rfl, blk_add, pc59]; decide +kernel
def pc61 : blk 10 15 53 peS pea peb P0p 0 3968 = 19640359256613807091875772005022440087150148018413509285134988760254266588822527714856633871604235248374435836705567758757835782608477997143292450439168 := by
  rw [show (3968 : ℕ) = 3904 + 64 from rfl, blk_add, pc60]; decide +kernel
def pc62 : blk 10 15 53 peS pea peb P0p 0 4032 = 22913749864530788910184167994915779067585699534145609878209388116352360650107043940299858662148150277295635973973270556047358593150943047502827179999232 := by
  rw [show (4032 : ℕ) = 3968 + 64 from rfl, blk_add, pc61]; decide +kernel
def pc63 : blk 10 15 53 peS pea peb P0p 0 4096 = 3432454477743100631230660733888309267880427559594553537135031224154938280070848448343709950671738847701651700299081993241024601682063879953964832042722000896 := by
  rw [show (4096 : ℕ) = 4032 + 64 from rfl, blk_add, pc62]; decide +kernel
def pc64 : blk 10 15 53 peS pea peb P0p 0 4160 = 3432454477743100634207794987900820194027730911794629349851522024088377857064957428564515487335638937114466388926025667120635101603010685498067810282278748160 := by
  rw [show (4160 : ℕ) = 4096 + 64 from rfl, blk_add, pc63]; decide +kernel
def pc65 : blk 10 15 53 peS pea peb P0p 0 4224 = 3432454477743100637184929241913331120175034263994705162568012824021817434059066408785321023999539026527281077552969341000245601523957491042170788521835495424 := by
  rw [show (4224 : ℕ) = 4160 + 64 from rfl, blk_add, pc64]; decide +kernel
def pc66 : blk 10 15 53 peS pea peb P0p 0 4288 = 3432454477743100640162063495925842046322337616194780975284503623955257011053175389006126560663439115940095766179913014879856101444904296586273766761392242688 := by
  rw [show (4288 : ℕ) = 4224 + 64 from rfl, blk_add, pc65]; decide +kernel
def pc67 : blk 10 15 53 peS pea peb P0p 0 4352 = 3432454477743100643139197749938352972469640968394856788000994423888696588047284369226932097327339205352910454806856688759466601365851102130376745000948989952 := by
  rw [show (4352 : ℕ) = 4288 + 64 from rfl, blk_add, pc66]; decide +kernel
def pc68 : blk 10 15 53 peS pea peb P0p 0 4416 = 3432454477743100646116332003950863898616944320594932600717485223822136165041393349447737633991239294765725143433800362639077101286797907674479723240505737216 := by
  rw [show (4416 : ℕ) = 4352 + 64 from rfl, blk_add, pc67]; decide +kernel
def pc69 : blk 10 15 53 peS pea peb P0p 0 4480 = 3432454477743100649093466257963374824764247672795008413433976023755575742035502329668543170655139384178539832060744036518687601207744713218582701480062484480 := by
  rw [show (4480 : ℕ) = 4416 + 64 from rfl, blk_add, pc68]; decide +kernel
def pc70 : blk 10 15 53 peS pea peb P0p 0 4544 = 3432454477743100652070600511975885750911551024995084226150466823689015319029611309889348707319039473591354520687687710398298101128691518762685679719619231744 := by
  rw [show (4544 : ℕ) = 4480 + 64 from rfl, blk_add, pc69]; decide +kernel
def pc71 : blk 10 15 53 peS pea peb P0p 0 4608 = 3432454477743100655047734765988396677058854377195160038866957623622454896023720290110154243982939563004169209314631384277908601049638324306788657959175979008 := by
  rw [show (4608 : ℕ) = 4544 + 64 from rfl, blk_add, pc70]; decide +kernel
def pc72 : blk 10 15 53 peS pea peb P0p 0 4672 = 3432454477743100658024869020000907603206157729395235851583448423555894473017829270330959780646839652416983897941575058157519100970585129850891636198732726272 := by
  rw [show (4672 : ℕ) = 4608 + 64 from rfl, blk_add, pc71]; decide +kernel
def pc73 : blk 10 15 53 peS pea peb P0p 0 4736 = 3432454477743100661002003274013418529353461081595311664299939223489334050011938250551765317310739741829798586568518732037129600891531935394994614438289473536 := by
  rw [show (4736 : ℕ) = 4672 + 64 from rfl, blk_add, pc72]; decide +kernel
def pc74 : blk 10 15 53 peS pea peb P0p 0 4800 = 3432454477743100663979137528025929455500764433795387477016430023422773627006047230772570853974639831242613275195462405916740100812478740939097592677846220800 := by
  rw [show (4800 : ℕ) = 4736 + 64 from rfl, blk_add, pc73]; decide +kernel
def pc75 : blk 10 15 53 peS pea peb P0p 0 4864 = 3432454477743100666956271782038440381648067785995463289732920823356213204000156210993376390638539920655427963822406079796350600733425546483200570917402968064 := by
  rw [show (4864 : ℕ) = 4800 + 64 from rfl, blk_add, pc74]; decide +kernel
def pc76 : blk 10 15 53 peS pea peb P0p 0 4928 = 3432454477743100669933406036050951307795371138195539102449411623289652780994265191214181927302440010068242652449349753675961100654372352027303549156959715328 := by
  rw [show (4928 : ℕ) = 4864 + 64 from rfl, blk_add, pc75]; decide +kernel
def pc77 : blk 10 15 53 peS pea peb P0p 0 4992 = 3432454477743100672910540290063462233942674490395614915165902423223092357988374171434987463966340099481057341076293427555571600575319157571406527396516462592 := by
  rw [show (4992 : ℕ) = 4928 + 64 from rfl, blk_add, pc76]; decide +kernel
def pc78 : blk 10 15 53 peS pea peb P0p 0 5056 = 3432454477743100675887674544075973160089977842595690727882393223156531934982483151655793000630240188893872029703237101435182100496265963115509505636073209856 := by
  rw [show (5056 : ℕ) = 4992 + 64 from rfl, blk_add, pc77]; decide +kernel
def pc79 : blk 10 15 53 peS pea peb P0p 0 5120 = 3432457751133708616686564044665115600889046260395394490902040591484702241274311988122756520822221010334230446930633677450335436698556106560466392209864785920 := by
  rw [show (5120 : ℕ) = 5056 + 64 from rfl, blk_add, pc78]; decide +kernel
def pc80 : blk 10 15 53 peS pea peb P0p 0 5184 = 3432457751136830386076811296822897283731584644529715396355533330468354808407115052297011035782465125508479792969201488844803133462830295036228025023499075584 := by
  rw [show (5184 : ℕ) = 5120 + 64 from rfl, blk_add, pc79]; decide +kernel
def pc81 : blk 10 15 53 peS pea peb P0p 0 5248 = 3432461024527438294127226843441292430348469712909704627038308614553698086987088311678509561441474376694013764065260019926985923562662664743305544082284085248 := by
  rw [show (5248 : ℕ) = 5184 + 64 from rfl, blk_add, pc80]; decide +kernel
def pc82 : blk 10 15 53 peS pea peb P0p 0 5312 = 3432464297918046202177642390059687576965354781289693857721083898639041365567061571060008087100483627879547735161318551009168713662495034450383063141069094912 := by
  rw [show (5312 : ℕ) = 5248 + 64 from rfl, blk_add, pc81]; decide +kernel
def pc83 : blk 10 15 53 peS pea peb P0p 0 5376 = 3432464297921167971567889642217469259807893165424014763174576637622693932699864635234262602060727743053797081199886362403636410426769222926144695954703384576 := by
  rw [show (5376 : ℕ) = 5312 + 64 from rfl, blk_add, pc82]; decide +kernel
def pc84 : blk 10 15 53 peS pea peb P0p 0 5440 = 3432467571311775879618305188835864406424778233804003993857351921708037211279837894615761127719736994239331052295944893485819200526601592633222215013488394240 := by
  rw [show (5440 : ℕ) = 5376 + 64 from rfl, blk_add, pc83]; decide +kernel
def pc85 : blk 10 15 53 peS pea peb P0p 0 5504 = 3432467571314897649008552440993646089267316617938324899310844660691689778412640958790015642679981109413580398334512704880286897290875781108983847827122683904 := by
  rw [show (5504 : ℕ) = 5440 + 64 from rfl, blk_add, pc84]; decide +kernel
def pc86 : blk 10 15 53 peS pea peb P0p 0 5568 = 3432467571318019418398799693151427772109855002072645804764337399675342345545444022964270157640225224587829744373080516274754594055149969584745480640756973568 := by
  rw [show (5568 : ℕ) = 5504 + 64 from rfl, blk_add, pc85]; decide +kernel
def pc87 : blk 10 15 53 peS pea peb P0p 0 5632 = 3432470844708627326449215239769822918726740070452635035447112683760685624125417282345768683299234475773363715469139047356937384154982339291822999699541983232 := by
  rw [show (5632 : ℕ) = 5568 + 64 from rfl, blk_add, pc86]; decide +kernel
def pc88 : blk 10 15 53 peS pea peb P0p 0 5696 = 3432474118099235234499630786388218065343625138832624266129887967846028902705390541727267208958243726958897686565197578439120174254814708998900518758326992896 := by
  rw [show (5696 : ℕ) = 5632 + 64 from rfl, blk_add, pc87]; decide +kernel
def pc89 : blk 10 15 53 peS pea peb P0p 0 5760 = 3432474118102357003889878038545999748186163522966945171583380706829681469838193605901521723918487842133147032603765389833587871019088897474662151571961282560 := by
  rw [show (5760 : ℕ) = 5696 + 64 from rfl, blk_add, pc88]; decide +kernel
def pc90 : blk 10 15 53 peS pea peb P0p 0 5824 = 3432474118105478773280125290703781431028701907101266077036873445813334036970996670075776238878731957307396378642333201228055567783363085950423784385595572224 := by
  rw [show (5824 : ℕ) = 5760 + 64 from rfl, blk_add, pc89]; decide +kernel
def pc91 : blk 10 15 53 peS pea peb P0p 0 5888 = 3432477391496086681330540837322176577645586975481255307719648729898677315550969929457274764537741208492930349738391732310238357883195455657501303444380581888 := by
  rw [show (5888 : ℕ) = 5824 + 64 from rfl, blk_add, pc90]; decide +kernel
def pc92 : blk 10 15 53 peS pea peb P0p 0 5952 = 3432477391499208450720788089479958260488125359615576213173141468882329882683772993631529279497985323667179695776959543704706054647469644133262936258014871552 := by
  rw [show (5952 : ℕ) = 5888 + 64 from rfl, blk_add, pc91]; decide +kernel
def pc93 : blk 10 15 53 peS pea peb P0p 0 6016 = 3432480664889816358771203636098353407105010427995565443855916752967673161263746253013027805156994574852713666873018074786888844747302013840340455316799881216 := by
  rw [show (6016 : ℕ) = 5952 + 64 from rfl, blk_add, pc92]; decide +kernel
def pc94 : blk 10 15 53 peS pea peb P0p 0 6080 = 3432483938280424266821619182716748553721895496375554674538692037053016439843719512394526330816003826038247637969076605869071634847134383547417974375584890880 := by
  rw [show (6080 : ℕ) = 6016 + 64 from rfl, blk_add, pc93]; decide +kernel
def pc95 : blk 10 15 53 peS pea peb P0p 0 6144 = 6864905682092471433186811716181950694827663530471837046714345895039603668007034990564412337846752597552614773926676271272782222910769826096191281694710431744 := by
  rw [show (6144 : ℕ) = 6080 + 64 from rfl, blk_add, pc94]; decide +kernel
def pc96 : blk 10 15 53 peS pea peb P0p 0 6208 = 6864905682092471436163945970194461620974966882671912859430836694973043245001143970785217874510652686965429462553619945152392722831716631640294259934267179008 := by
  rw [show (6208 : ℕ) = 6144 + 64 from rfl, blk_add, pc95]; decide +kernel
def pc97 : blk 10 15 53 peS pea peb P0p 0 6272 = 6864905682092471439141080224206972547122270234871988672147327494906482821995252951006023411174552776378244151180563619032003222752663437184397238173823926272 := by
  rw [show (6272 : ℕ) = 6208 + 64 from rfl, blk_add, pc96]; decide +kernel
def pc98 : blk 10 15 53 peS pea peb P0p 0 6336 = 6864905682092471442118214478219483473269573587072064484863818294839922398989361931226828947838452865791058839807507292911613722673610242728500216413380673536 := by
  rw [show (6336 : ℕ) = 6272 + 64 from rfl, blk_add, pc97]; decide +kernel
def pc99 : blk 10 15 53 peS pea peb P0p 0 6400 = 6864905682092471445095348732231994399416876939272140297580309094773361975983470911447634484502352955203873528434450966791224222594557048272603194652937420800 := by
  rw [show (6400 : ℕ) = 6336 + 64 from rfl, blk_add, pc98]; decide +kernel
def pc100 : blk 10 15 53 peS pea peb P0p 0 6464 = 6864905682092471448072482986244505325564180291472216110296799894706801552977579891668440021166253044616688217061394640670834722515503853816706172892494168064 := by
  rw [show (6464 : ℕ) = 6400 + 64 from rfl, blk_add, pc99]; decide +kernel
def pc101 : blk 10 15 53 peS pea peb P0p 0 6528 = 6864905682095593226394133000179881755128814042778063517168110424004466939624470980977421453692278452520432513204041188685916918702756215050440646182073008128 := by
  rw [show (6528 : ℕ) = 6464 + 64 from rfl, blk_add, pc100]; decide +kernel
def pc102 : blk 10 15 53 peS pea peb P0p 0 6592 = 6864905682095593229371267254192392681276117394978139329884601223937906516618579961198226990356178541933247201830984862565527418623703020594543624421629755392 := by
  rw [show (6592 : ℕ) = 6528 + 64 from rfl, blk_add, pc101]; decide +kernel
def pc103 : blk 10 15 53 peS pea peb P0p 0 6656 = 6864908955486201146353085562588382574615097830529655061985194298337262614712641245714452433580969085848276123031122130268324708146513563059593983956359315456 := by
  rw [show (6656 : ℕ) = 6592 + 64 from rfl, blk_add, pc102]; decide +kernel
def pc104 : blk 10 15 53 peS pea peb P0p 0 6720 = 6864908955486201149330219816600893500762401182729730874701685098270702191706750225935257970244869175261090811658065804147935208067460368603696962195916062720 := by
  rw [show (6720 : ℕ) = 6656 + 64 from rfl, blk_add, pc103]; decide +kernel
def pc105 : blk 10 15 53 peS pea peb P0p 0 6784 = 6864908955486201152307354070613404426909704534929806687418175898204141768700859206156063506908769264673905500285009478027545707988407174147799940435472809984 := by
  rw [show (6784 : ℕ) = 6720 + 64 from rfl, blk_add, pc104]; decide +kernel
def pc106 : blk 10 15 53 peS pea peb P0p 0 6848 = 6864912228879930844633688138932259823666015369587094013673588701967723676447702599760464845995685127079864029000849619865814693777523272302481795020224462848 := by
  rw [show (6848 : ℕ) = 6784 + 64 from rfl, blk_add, pc105]; decide +kernel
def pc107 : blk 10 15 53 peS pea peb P0p 0 6912 = 6864915502273660536960022207251115220422326204244381339929001505731305584194545993364866185082600989485822557716689761704083679566639370457163649604976115712 := by
  rw [show (6912 : ℕ) = 6848 + 64 from rfl, blk_add, pc106]; decide +kernel
def pc108 : blk 10 15 53 peS pea peb P0p 0 6976 = 6864915502273660539937156461263626146569629556444457152645492305664745161188654973585671721746501078898637246343633435583694179487586176001266627844532862976 := by
  rw [show (6976 : ℕ) = 6912 + 64 from rfl, blk_add, pc107]; decide +kernel
def pc109 : blk 10 15 53 peS pea peb P0p 0 7040 = 6864918775664268456918974769659616039908609991995972884746085380064101259282716258101897164971291622813666167543770703286491469010396718466316987379262423040 := by
  rw [show (7040 : ℕ) = 6976 + 64 from rfl, blk_add, pc108]; decide +kernel
def pc110 : blk 10 15 53 peS pea peb P0p 0 7104 = 6864922049057998149245308837978471436664920826653260211001498183827683167029559651706298504058207485219624696259610845124760454799512816620998841964014075904 := by
  rw [show (7104 : ℕ) = 7040 + 64 from rfl, blk_add, pc109]; decide +kernel
def pc111 : blk 10 15 53 peS pea peb P0p 0 7168 = 10297353613051234249687059387698785788766280800548279602526651198594505094739757993006068154871284184770999100922718865095229009122983545631916171179556077568 := by
  rw [show (7168 : ℕ) = 7104 + 64 from rfl, blk_add, pc110]; decide +kernel
def pc112 : blk 10 15 53 peS pea peb P0p 0 7232 = 10297356886441842157737474934317180935383165868928268833209426482679848373319731252387566680530293435956533072018777396177411799222815915338993690238341087232 := by
  rw [show (7232 : ℕ) = 7168 + 64 from rfl, blk_add, pc111]; decide +kernel
def pc113 : blk 10 15 53 peS pea peb P0p 0 7296 = 10297356886444963927127722186474962618225704253062589738662919221663500940452534316561821195490537551130782418057345207571879495987090103814755323051975376896 := by
  rw [show (7296 : ℕ) = 7232 + 64 from rfl, blk_add, pc112]; decide +kernel
def pc114 : blk 10 15 53 peS pea peb P0p 0 7360 = 10297356886448085696517969438632744301068242637196910644116411960647153507585337380736075710450781666305031764095913018966347192751364292290516955865609666560 := by
  rw [show (7360 : ℕ) = 7296 + 64 from rfl, blk_add, pc113]; decide +kernel
def pc115 : blk 10 15 53 peS pea peb P0p 0 7424 = 10297360159838693604568384985251139447685127705576899874799187244732496786165310640117574236109790917490565735191971550048529982851196661997594474924394676224 := by
  rw [show (7424 : ℕ) = 7360 + 64 from rfl, blk_add, pc114]; decide +kernel
def pc116 : blk 10 15 53 peS pea peb P0p 0 7488 = 10297360159841815373958632237408921130527666089711220780252679983716149353298113704291828751070035032664815081230539361442997679615470850473356107738028965888 := by
  rw [show (7488 : ℕ) = 7424 + 64 from rfl, blk_add, pc115]; decide +kernel
def pc117 : blk 10 15 53 peS pea peb P0p 0 7552 = 3599141333004537141739786631005382757328397804919972556470849347375454143252229787780300343046817392677629005756266495557404839222751954864228934805294459442429952 := by
  rw [show (7552 : ℕ) = 7488 + 64 from rfl, blk_add, pc116]; decide +kernel
def pc118 : blk 10 15 53 peS pea peb P0p 0 7616 = 3599141333007810532347694681420929375723544421805040936460080030150738228595508367753559724545343051686880191290237591615935921405542054696598641882813518227439616 := by
  rw [show (7616 : ℕ) = 7552 + 64 from rfl, blk_add, pc117]; decide +kernel
def pc119 : blk 10 15 53 peS pea peb P0p 0 7680 = 3599144765429554341273109519168895111212729570330658175158888970039160779771135076054480756993531187500610740057262060772035502000480531506086480931152826392903680 := by
  rw [show (7680 : ℕ) = 7616 + 64 from rfl, blk_add, pc118]; decide +kernel
def pc120 : blk 10 15 53 peS pea peb P0p 0 7744 = 3599144765429554344394878909416147268994412412869042309479794423531899763423702208857544931248046147744725914306608099339846896468177295780274956692785640027193344 := by
  rw [show (7744 : ℕ) = 7680 + 64 from rfl, blk_add, pc119]; decide +kernel
def pc121 : blk 10 15 53 peS pea peb P0p 0 7808 = 3599144765432827735002786959831693887389559029754110689469025106307183848766980788830804312746571806753977099840579195398377978650967395612644663770304698812203008 := by
  rw [show (7808 : ℕ) = 7744 + 64 from rfl, blk_add, pc120]; decide +kernel
def pc122 : blk 10 15 53 peS pea peb P0p 0 7872 = 7198275801077205034927199632204839235796826307007993534719094201002654275869857278497400363964638129396573440781764460416421374876039735006023125219491420225667072 := by
  rw [show (7872 : ℕ) = 7808 + 64 from rfl, blk_add, pc121]; decide +kernel
def pc123 : blk 10 15 53 peS pea peb P0p 0 7936 = 7198279233498948843852614469952804971286011455533610773417903140891076827045483986798321396412826265210303989548788929572520955470978211815510964267830728391131136 := by
  rw [show (7936 : ℕ) = 7872 + 64 from rfl, blk_add, pc122]; decide +kernel
def pc124 : blk 10 15 53 peS pea peb P0p 0 8000 = 7198279233502222234460522520368351589681158072418679153407133823666360912388762566771580777911351924219555175082760025631052037653768311647880671345349787176140800 := by
  rw [show (8000 : ℕ) = 7936 + 64 from rfl, blk_add, pc123]; decide +kernel
def pc125 : blk 10 15 53 peS pea peb P0p 0 8064 = 7198282665923966043385937358116317325170343220944296392105942763554783463564389275072501810359540060033285723849784494787151618248706788457368510393689095341604864 := by
  rw [show (8064 : ℕ) = 8000 + 64 from rfl, blk_add, pc124]; decide +kernel
def pc126 : blk 10 15 53 peS pea peb P0p 0 8128 = 7198286098345709852311352195864283060659528369469913630804751703443206014740015983373422842807728195847016272616808963943251198843645265266856349442028403507068928 := by
  rw [show (8128 : ℕ) = 8064 + 64 from rfl, blk_add, pc125]; decide +kernel
def pc127 : blk 10 15 53 peS pea peb P0p 0 8192 = 3957286423587668248200130628829759893488178792077150587813941337059571545436132290764293582789305972523373774221728129888784273364027952358735909962619371150255547027650772992 := by
  rw [show (8192 : ℕ) = 8128 + 64 from rfl, blk_add, pc126]; decide +kernel
def pc128 : blk 10 15 53 peS pea peb P0p 0 8256 = 3957286423587668248200130628829759896465313046089661513961244689259647358152623090697733159783414952744179310885628219301598961990971626238346409883566176694358525267207520256 := by
  rw [show (8256 : ℕ) = 8192 + 64 from rfl, blk_add, pc127]; decide +kernel
def pc129 : blk 10 15 53 peS pea peb P0p 0 8320 = 3957286423587668248200130628829759899442447300102172440108548041459723170869113890631172736777523932964984847549528308714413650617915300117956909804512982238461503506764267520 := by
  rw [show (8320 : ℕ) = 8256 + 64 from rfl, blk_add, pc128]; decide +kernel
def pc130 : blk 10 15 53 peS pea peb P0p 0 8384 = 3957286423587668248200130628829759902419581554114683366255851393659798983585604690564612313771632913185790384213428398127228339244858973997567409725459787782564481746321014784 := by
  rw [show (8384 : ℕ) = 8320 + 64 from rfl, blk_add, pc129]; decide +kernel
def pc131 : blk 10 15 53 peS pea peb P0p 0 8448 = 3957286423587668248200130628829759905396715808127194292403154745859874796302095490498051890765741893406595920877328487540043027871802647877177909646406593326667459985877762048 := by
  rw [show (8448 : ℕ) = 8384 + 64 from rfl, blk_add, pc130]; decide +kernel
def pc132 : blk 10 15 53 peS pea peb P0p 0 8512 = 3957286423587668248200130628829759908373850062139705218550458098059950609018586290431491467759850873627401457541228576952857716498746321756788409567353398870770438225434509312 := by
  rw [show (8512 : ℕ) = 8448 + 64 from rfl, blk_add, pc131]; decide +kernel
def pc133 : blk 10 15 53 peS pea peb P0p 0 8576 = 3957286423587668248200130628829759911350984316152216144697761450260026421735077090364931044753959853848206994205128666365672405125689995636398909488300204414873416464991256576 := by
  rw [show (8576 : ℕ) = 8512 + 64 from rfl, blk_add, pc132]; decide +kernel
def pc134 : blk 10 15 53 peS pea peb P0p 0 8640 = 3957286423587668248200130628829759914328118570164727070845064802460102234451567890298370621748068834069012530869028755778487093752633669516009409409247009958976394704548003840 := by
  rw [show (8640 : ℕ) = 8576 + 64 from rfl, blk_add, pc133]; decide +kernel
def pc135 : blk 10 15 53 peS pea peb P0p 0 8704 = 3957286423587668248200130628829759917305252824177237996992368154660178047168058690231810198742177814289818067532928845191301782379577343395619909330193815503079372944104751104 := by
  rw [show (8704 : ℕ) = 8640 + 64 from rfl, blk_add, pc134]; decide +kernel
def pc136 : blk 10 15 53 peS pea peb P0p 0 8768 = 3957286423587668248200130628829759920282387078189748923139671506860253859884549490165249775736286794510623604196828934604116471006521017275230409251140621047182351183661498368 := by
  rw [show (8768 : ℕ) = 8704 + 64 from rfl, blk_add, pc135]; decide +kernel
def pc137 : blk 10 15 53 peS pea peb P0p 0 8832 = 3957286423587668248200130628829759923259521332202259849286974859060329672601040290098689352730395774731429140860729024016931159633464691154840909172087426591285329423218245632 := by
  rw [show (8832 : ℕ) = 8768 + 64 from rfl, blk_add, pc136]; decide +kernel
def pc138 : blk 10 15 53 peS pea peb P0p 0 8896 = 3957286423587668248200130628829759926236655586214770775434278211260405485317531090032128929724504754952234677524629113429745848260408365034451409093034232135388307662774992896 := by
  rw [show (8896 : ℕ) = 8832 + 64 from rfl, blk_add, pc137]; decide +kernel
def pc139 : blk 10 15 53 peS pea peb P0p 0 8960 = 3957286423587668248200130628829759929213789840227281701581581563460481298034021889965568506718613735173040214188529202842560536887352038914061909013981037679491285902331740160 := by
  rw [show (8960 : ℕ) = 8896 + 64 from rfl, blk_add, pc138]; decide +kernel
def pc140 : blk 10 15 53 peS pea peb P0p 0 9024 = 3957286423587668248200130628829759932190924094239792627728884915660557110750512689899008083712722715393845750852429292255375225514295712793672408934927843223594264141888487424 := by
  rw [show (9024 : ℕ) = 8960 + 64 from rfl, blk_add, pc139]; decide +kernel
def pc141 : blk 10 15 53 peS pea peb P0p 0 9088 = 3957286423587668248200130628829759935168058348252303553876188267860632923467003489832447660706831695614651287516329381668189914141239386673282908855874648767697242381445234688 := by
  rw [show (9088 : ℕ) = 9024 + 64 from rfl, blk_add, pc140]; decide +kernel
def pc142 : blk 10 15 53 peS pea peb P0p 0 9152 = 3957286423587668248200130628829759938145192602264814480023491620060708736183494289765887237700940675835456824180229471081004602768183060552893408776821454311800220621001981952 := by
  rw [show (9152 : ℕ) = 9088 + 64 from rfl, blk_add, pc141]; decide +kernel
def pc143 : blk 10 15 53 peS pea peb P0p 0 9216 = 3957286423587668248200133902220367878944082102853956920822560037860412499203141658094057543992769512302420344372210292521363019995579636568046744979111597756757107194793558016 := by
  rw [show (9216 : ℕ) = 9152 + 64 from rfl, blk_add, pc142]; decide +kernel
def pc144 : blk 10 15 53 peS pea peb P0p 0 9280 = 3957286423587668248200133902220367881921216356866467846969863390060488311919632458027497120986878492523225881036110381934177708622523310447657244900058403300860085434350305280 := by
  rw [show (9280 : ℕ) = 9216 + 64 from rfl, blk_add, pc143]; decide +kernel
def pc145 : blk 10 15 53 peS pea peb P0p 0 9344 = 3957286423587668248200133902220367884898350610878978773117166742260564124636123257960936697980987472744031417700010471346992397249466984327267744821005208844963063673907052544 := by
  rw [show (9344 : ℕ) = 9280 + 64 from rfl, blk_add, pc144]; decide +kernel
def pc146 : blk 10 15 53 peS pea peb P0p 0 9408 = 3957286423587668248200133902220367887875484864891489699264470094460639937352614057894376274975096452964836954363910560759807085876410658206878244741952014389066041913463799808 := by
  rw [show (9408 : ℕ) = 9344 + 64 from rfl, blk_add, pc145]; decide +kernel
def pc147 : blk 10 15 53 peS pea peb P0p 0 9472 = 3957286423587668248200133902220367890852619118904000625411773446660715750069104857827815851969205433185642491027810650172621774503354332086488744662898819933169020153020547072 := by
  rw [show (9472 : ℕ) = 9408 + 64 from rfl, blk_add, pc146]; decide +kernel
def pc148 : blk 10 15 53 peS pea peb P0p 0 9536 = 3957286423587668248200137175614097565316147663667666528723893546974950073488882080963372120687872776520589994983163927119590403011037000683528731606058572571905193785883099136 := by
  rw [show (9536 : ℕ) = 9472 + 64 from rfl, blk_add, pc147]; decide +kernel
def pc149 : blk 10 15 53 peS pea peb P0p 0 9600 = 3957286423587668248200140449007827239779676208431332432036013647289184396908659304098928389406540119855537498938517204066559031518719669280568718549218325210641367418745651200 := by
  rw [show (9600 : ℕ) = 9536 + 64 from rfl, blk_add, pc148]; decide +kernel
def pc150 : blk 10 15 53 peS pea peb P0p 0 9664 = 3957286423587668248200143722401556914243204753194998335348133747603418720328436527234484658125207463190485002893870481013527660026402337877608705492378077849377541051608203264 := by
  rw [show (9664 : ℕ) = 9600 + 64 from rfl, blk_add, pc149]; decide +kernel
def pc151 : blk 10 15 53 peS pea peb P0p 0 9728 = 3957286423587668248200146995795286588706733297958664238660253847917653043748213750370040926843874806525432506849223757960496288534085006474648692435537830488113714684470755328 := by
  rw [show (9728 : ℕ) = 9664 + 64 from rfl, blk_add, pc150]; decide +kernel
def pc152 : blk 10 15 53 peS pea peb P0p 0 9792 = 3957286423587668248200146995795286591683867551971175164807557200117728856464704550303480503837983786746238043513123847373310977161028680354259192356484636032216692924027502592 := by
  rw [show (9792 : ℕ) = 9728 + 64 from rfl, blk_add, pc151]; decide +kernel
def pc153 : blk 10 15 53 peS pea peb P0p 0 9856 = 3957286423587668248200146995795286594661001805983686090954860552317804669181195350236920080832092766967043580177023936786125665787972354233869692277431441576319671163584249856 := by
  rw [show (9856 : ℕ) = 9792 + 64 from rfl, blk_add, pc152]; decide +kernel
def pc154 : blk 10 15 53 peS pea peb P0p 0 9920 = 3957286423587668248200146995795286597638136059996197017102163904517880481897686150170359657826201747187849116840924026198940354414916028113480192198378247120422649403140997120 := by
  rw [show (9920 : ℕ) = 9856 + 64 from rfl, blk_add, pc153]; decide +kernel
def pc155 : blk 10 15 53 peS pea peb P0p 0 9984 = 3957286423587668248200150269185894505688551606614592163719048972897869712580461434255702936406175006569347642499933277384474325510974559195662982298210616827500168461926006784 := by
  rw [show (9984 : ℕ) = 9920 + 64 from rfl, blk_add, pc154]; decide +kernel
def pc156 : blk 10 15 53 peS pea peb P0p 0 10048 = 3957286423587668248200153542579624180152080151378258067031169073212104036000238657391259205124842349904295146455286554331442954018657227792702969241370369466236342094788558848 := by
  rw [show (10048 : ℕ) = 9984 + 64 from rfl, blk_add, pc155]; decide +kernel
def pc157 : blk 10 15 53 peS pea peb P0p 0 10112 = 3957286423587668248200156815973353854615608696141923970343289173526338359420015880526815473843509693239242650410639831278411582526339896389742956184530122104972515727651110912 := by
  rw [show (10112 : ℕ) = 10048 + 64 from rfl, blk_add, pc156]; decide +kernel
def pc158 : blk 10 15 53 peS pea peb P0p 0 10176 = 3957286423587668248200160089367083529079137240905589873655409273840572682839793103662371742562177036574190154365993108225380211034022564986782943127689874743708689360513662976 := by
  rw [show (10176 : ℕ) = 10112 + 64 from rfl, blk_add, pc157]; decide +kernel
def pc159 : blk 10 15 53 peS pea peb P0p 0 10240 = 3957286423587668251632581833179130695444329774370792014761177307936855055015446961648958970725492514744076161396741879739747346991622230390493531191325317292481996679639203840 := by
  rw [show (10240 : ℕ) = 10176 + 64 from rfl, blk_add, pc158]; decide +kernel
def pc160 : blk 10 15 53 peS pea peb P0p 0 10304 = 3957286423587668251632581833179130698421464028383302940908480660136930867731937761582398547719601494964881698060641969152562035618565904270104031112272122836584974919195951104 := by
  rw [show (10304 : ℕ) = 10240 + 64 from rfl, blk_add, pc159]; decide +kernel
def pc161 : blk 10 15 53 peS pea peb P0p 0 10368 = 3957286423587668251632585106572860372884992573146968844220600760451165191151714984717954816438268838299829202015995246099530664126248572867144018055431875475321148552058503168 := by
  rw [show (10368 : ℕ) = 10304 + 64 from rfl, blk_add, pc160]; decide +kernel
def pc162 : blk 10 15 53 peS pea peb P0p 0 10432 = 3957286423587668251632585106572860375862126827159479770367904112651241003868205784651394393432377818520634738679895335512345352753192246746754517976378681019424126791615250432 := by
  rw [show (10432 : ℕ) = 10368 + 64 from rfl, blk_add, pc161]; decide +kernel
def pc163 : blk 10 15 53 peS pea peb P0p 0 10496 = 3957286423587668251632588379966590050325655371923145673680024212965475327287983007786950662151045161855582242635248612459313981260874915343794504919538433658160300424477802496 := by
  rw [show (10496 : ℕ) = 10432 + 64 from rfl, blk_add, pc162]; decide +kernel
def pc164 : blk 10 15 53 peS pea peb P0p 0 10560 = 3957286423587668251632588379966590053302789625935656599827327565165551140004473807720390239145154142076387779299148701872128669887818589223405004840485239202263278664034549760 := by
  rw [show (10560 : ℕ) = 10496 + 64 from rfl, blk_add, pc163]; decide +kernel
def pc165 : blk 10 15 53 peS pea peb P0p 0 10624 = 3957286423587668251632591653360319727766318170699322503139447665479785463424251030855946507863821485411335283254501978819097298395501257820444991783644991840999452296897101824 := by
  rw [show (10624 : ℕ) = 10560 + 64 from rfl, blk_add, pc164]; decide +kernel
def pc166 : blk 10 15 53 peS pea peb P0p 0 10688 = 3957286423587668251632591653360319730743452424711833429286751017679861276140741830789386084857930465632140819918402068231911987022444931700055491704591797385102430536453849088 := by
  rw [show (10688 : ℕ) = 10624 + 64 from rfl, blk_add, pc165]; decide +kernel
def pc167 : blk 10 15 53 peS pea peb P0p 0 10752 = 3957286423587668251632594926754049405206980969475499332598871117994095599560519053924942353576597808967088323873755345178880615530127600297095478647751550023838604169316401152 := by
  rw [show (10752 : ℕ) = 10688 + 64 from rfl, blk_add, pc166]; decide +kernel
def pc168 : blk 10 15 53 peS pea peb P0p 0 10816 = 3957286423587668251632594926754049408184115223488010258746174470194171412277009853858381930570706789187893860537655434591695304157071274176705978568698355567941582408873148416 := by
  rw [show (10816 : ℕ) = 10752 + 64 from rfl, blk_add, pc167]; decide +kernel
def pc169 : blk 10 15 53 peS pea peb P0p 0 10880 = 3957286423587668251632598200147779082647643768251676162058294570508405735696787076993938199289374132522841364493008711538663932664753942773745965511858108206677756041735700480 := by
  rw [show (10880 : ℕ) = 10816 + 64 from rfl, blk_add, pc168]; decide +kernel
def pc170 : blk 10 15 53 peS pea peb P0p 0 10944 = 3957286423587668251632598200147779085624778022264187088205597922708481548413277876927377776283483112743646901156908800951478621291697616653356465432804913750780734281292447744 := by
  rw [show (10944 : ℕ) = 10880 + 64 from rfl, blk_add, pc169]; decide +kernel
def pc171 : blk 10 15 53 peS pea peb P0p 0 11008 = 3957286423587668251632601473541508760088306567027852991517718023022715871833055100062934045002150456078594405112262077898447249799380285250396452375964666389516907914154999808 := by
  rw [show (11008 : ℕ) = 10944 + 64 from rfl, blk_add, pc170]; decide +kernel
def pc172 : blk 10 15 53 peS pea peb P0p 0 11072 = 3957286423587668251632601473541508763065440821040363917665021375222791684549545899996373621996259436299399941776162167311261938426323959130006952296911471933619886153711747072 := by
  rw [show (11072 : ℕ) = 11008 + 64 from rfl, blk_add, pc171]; decide +kernel
def pc173 : blk 10 15 53 peS pea peb P0p 0 11136 = 3957286423587668251632604746935238437528969365804029820977141475537026007969323123131929890714926779634347445731515444258230566934006627727046939240071224572356059786574299136 := by
  rw [show (11136 : ℕ) = 11072 + 64 from rfl, blk_add, pc172]; decide +kernel
def pc174 : blk 10 15 53 peS pea peb P0p 0 11200 = 3957286423587668251632608020325846345579384912422424967594026543917015238652098407217273169294900039015845971390524695443764538030065158809229729339903594279433578845359308800 := by
  rw [show (11200 : ℕ) = 11136 + 64 from rfl, blk_add, pc173]; decide +kernel
def pc175 : blk 10 15 53 peS pea peb P0p 0 11264 = 3957286423587668255065029764137893511944577445887627108699794578013297610827752265203860397458215517185731978421273466958131673987664824212940317403539036828206886164484849664 := by
  rw [show (11264 : ℕ) = 11200 + 64 from rfl, blk_add, pc174]; decide +kernel
def pc176 : blk 10 15 53 peS pea peb P0p 0 11328 = 3957286423587668255065029764137893514921711699900138034847097930213373423544243065137299974452324497406537515085173556370946362614608498092550817324485842372309864404041596928 := by
  rw [show (11328 : ℕ) = 11264 + 64 from rfl, blk_add, pc175]; decide +kernel
def pc177 : blk 10 15 53 peS pea peb P0p 0 11392 = 3957286423587668255065033037531623189385240244663803938159218030527607746964020288272856243170991840741485019040526833317914991122291166689590804267645595011046038036904148992 := by
  rw [show (11392 : ℕ) = 11328 + 64 from rfl, blk_add, pc176]; decide +kernel
def pc178 : blk 10 15 53 peS pea peb P0p 0 11456 = 3957286423587668255065033037531623192362374498676314864306521382727683559680511088206295820165100820962290555704426922730729679749234840569201304188592400555149016276460896256 := by
  rw [show (11456 : ℕ) = 11392 + 64 from rfl, blk_add, pc177]; decide +kernel
def pc179 : blk 10 15 53 peS pea peb P0p 0 11520 = 3957286423587668255065036310925352866825903043439980767618641483041917883100288311341852088883768164297238059659780199677698308256917509166241291131752153193885189909323448320 := by
  rw [show (11520 : ℕ) = 11456 + 64 from rfl, blk_add, pc178]; decide +kernel
def pc180 : blk 10 15 53 peS pea peb P0p 0 11584 = 3957286423587668255065039584319082541289431588203646670930761583356152206520065534477408357602435507632185563615133476624666936764600177763281278074911905832621363542186000384 := by
  rw [show (11584 : ℕ) = 11520 + 64 from rfl, blk_add, pc179]; decide +kernel
def pc181 : blk 10 15 53 peS pea peb P0p 0 11648 = 3957286423591267389533095885246743387088846620131946252603168955583655745399570519171948486688971055691528049798455322417078438645928609190660325595441816337007687056068968448 := by
  rw [show (11648 : ℕ) = 11584 + 64 from rfl, blk_add, pc180]; decide +kernel
def pc182 : blk 10 15 53 peS pea peb P0p 0 11712 = 3957286423591267389533099158640473061552375164895612155915289055897890068819347742307504755407638399026475553753808599364047067153611277787700312538601568975743860688931520512 := by
  rw [show (11712 : ℕ) = 11648 + 64 from rfl, blk_add, pc181]; decide +kernel
def pc183 : blk 10 15 53 peS pea peb P0p 0 11776 = 3957286423594866524001155459568133907351790196823911737587696428125393607698852727002044884494173947085818039937130445156458569034939709215079360059131479480130184202814488576 := by
  rw [show (11776 : ℕ) = 11712 + 64 from rfl, blk_add, pc182]; decide +kernel
def pc184 : blk 10 15 53 peS pea peb P0p 0 11840 = 3957286423594866524001155459568133910328924450836422663734999780325469420415343526935484461488282927306623576601030534569273257661883383094689859980078285024233162442371235840 := by
  rw [show (11840 : ℕ) = 11776 + 64 from rfl, blk_add, pc183]; decide +kernel
def pc185 : blk 10 15 53 peS pea peb P0p 0 11904 = 3957286423594866524001158732961863584792452995600088567047119880639703743835120750071040730206950270641571080556383811516241886169566051691729846923238037662969336075233787904 := by
  rw [show (11904 : ℕ) = 11840 + 64 from rfl, blk_add, pc184]; decide +kernel
def pc186 : blk 10 15 53 peS pea peb P0p 0 11968 = 3957286423594866524001162006352471501774271303996078460386100316191219475935713824470396828301011555157796523781174355431270807369703319394527136446048580128019695609963347968 := by
  rw [show (11968 : ℕ) = 11904 + 64 from rfl, blk_add, pc185]; decide +kernel
def pc187 : blk 10 15 53 peS pea peb P0p 0 12032 = 3957286423594866527433580476767667262988430502535602161813999919658812777007951404447481402312930163345556579757097483904873792166277897498921586746601466388380520476712108032 := by
  rw [show (12032 : ℕ) = 11968 + 64 from rfl, blk_add, pc186]; decide +kernel
def pc188 : blk 10 15 53 peS pea peb P0p 0 12096 = 3957286423594866527433583750161396937451959047299268065126120019973047100427728627583037671031597506680504083712450760851842420673960566095961573689761219027116694109574660096 := by
  rw [show (12096 : ℕ) = 12032 + 64 from rfl, blk_add, pc187]; decide +kernel
def pc189 : blk 10 15 53 peS pea peb P0p 0 12160 = 3957286423598465661901640051089057783251374079227567646798527392200550639307233612277577800118133054739846569895772606644253922555288997523340621210291129531503017623457628160 := by
  rw [show (12160 : ℕ) = 12096 + 64 from rfl, blk_add, pc188]; decide +kernel
def pc190 : blk 10 15 53 peS pea peb P0p 0 12224 = 3957286423598465665334058521504253544465533277767091348226426995668143940379471192254662374130051662927606625871695735117856907351863575627735071510844015791863842490206388224 := by
  rw [show (12224 : ℕ) = 12160 + 64 from rfl, blk_add, pc189]; decide +kernel
def pc191 : blk 10 15 53 peS pea peb P0p 0 12288 = 7914572847175336492967806779916419155745696850265991907747455114524589553737233357373648885507763496703037597771717412075916846428973911476447218243174862346546262012579545088 := by
  rw [show (12288 : ℕ) = 12224 + 64 from rfl, blk_add, pc190]; decide +kernel
def pc192 : blk 10 15 53 peS pea peb P0p 0 12352 = 7914572847175336492967806779916419158722831104278502833894758466724665366453724157307088462501872476923843134435617501488731535055917585356057718164121667890649240252136292352 := by
  rw [show (12352 : ℕ) = 12288 + 64 from rfl, blk_add, pc191]; decide +kernel
def pc193 : blk 10 15 53 peS pea peb P0p 0 12416 = 7914572847175336492967806779916419161699965358291013760042061818924741179170214957240528039495981457144648671099517590901546223682861259235668218085068473434752218491693039616 := by
  rw [show (12416 : ℕ) = 12352 + 64 from rfl, blk_add, pc192]; decide +kernel
def pc194 : blk 10 15 53 peS pea peb P0p 0 12480 = 7914572847175336492967806779916419164677099612303524686189365171124816991886705757173967616490090437365454207763417680314360912309804933115278718006015278978855196731249786880 := by
  rw [show (12480 : ℕ) = 12416 + 64 from rfl, blk_add, pc193]; decide +kernel
def pc195 : blk 10 15 53 peS pea peb P0p 0 12544 = 7914572847175336492967806779916419167654233866316035612336668523324892804603196557107407193484199417586259744427317769727175600936748606994889217926962084522958174970806534144 := by
  rw [show (12544 : ℕ) = 12480 + 64 from rfl, blk_add, pc194]; decide +kernel
def pc196 : blk 10 15 53 peS pea peb P0p 0 12608 = 7914572847175336492967810053307027084636052174712025505675648958876408536703789631506763291578260702102485187652108313642204522136885874697686507449772626988008534505536094208 := by
  rw [show (12608 : ℕ) = 12544 + 64 from rfl, blk_add, pc195]; decide +kernel
def pc197 : blk 10 15 53 peS pea peb P0p 0 12672 = 7914572847175336492967810053310148862957702188647401935240282710182255943575100160804428678225151791411466620178133721545948818279532422712768703637024988221743007795114934272 := by
  rw [show (12672 : ℕ) = 12608 + 64 from rfl, blk_add, pc196]; decide +kernel
def pc198 : blk 10 15 53 peS pea peb P0p 0 12736 = 7914572847175336492967810053313270641279352202582778364804916461488103350446410690102094064872042880720448052704159129449693114422178970727850899824277349455477481084693774336 := by
  rw [show (12736 : ℕ) = 12672 + 64 from rfl, blk_add, pc197]; decide +kernel
def pc199 : blk 10 15 53 peS pea peb P0p 0 12800 = 7914572847175336492967813326703878558261170510978768258143896897039619082547003764501450162966104165236673495928949673364722035622316238430648189347087891920527840619423334400 := by
  rw [show (12800 : ℕ) = 12736 + 64 from rfl, blk_add, pc198]; decide +kernel
def pc200 : blk 10 15 53 peS pea peb P0p 0 12864 = 7914572847175336492967813326703878561238304764991279184291200249239694895263494564434889739960213145457479032592849762777536724249259912310258689268034697464630818858980081664 := by
  rw [show (12864 : ℕ) = 12800 + 64 from rfl, blk_add, pc199]; decide +kernel
def pc201 : blk 10 15 53 peS pea peb P0p 0 12928 = 7914572847175336492967813326703878564215439019003790110438503601439770707979985364368329316954322125678284569256749852190351412876203586189869189188981503008733797098536828928 := by
  rw [show (12928 : ℕ) = 12864 + 64 from rfl, blk_add, pc200]; decide +kernel
def pc202 : blk 10 15 53 peS pea peb P0p 0 12992 = 7914572847175336492967813326703878567192573273016301036585806953639846520696476164301768893948431105899090105920649941603166101503147260069479689109928308552836775338093576192 := by
  rw [show (12992 : ℕ) = 12928 + 64 from rfl, blk_add, pc201]; decide +kernel
def pc203 : blk 10 15 53 peS pea peb P0p 0 13056 = 7914572847175336492967816600097608259518907341335156433342117788297133846951888968065350801695274499503491445007565804009124630218987401907748674899044406707518629922845229056 := by
  rw [show (13056 : ℕ) = 12992 + 64 from rfl, blk_add, pc202]; decide +kernel
def pc204 : blk 10 15 53 peS pea peb P0p 0 13120 = 7914572847175336492967816600100730037840557355270532862906751539602981253823199497363016188342165588812472877533591211912868926361633949922830871086296767941253103212424069120 := by
  rw [show (13120 : ℕ) = 13056 + 64 from rfl, blk_add, pc203]; decide +kernel
def pc205 : blk 10 15 53 peS pea peb P0p 0 13184 = 7914572847175336492967819873491337954822375663666522756245731975154496985923792571762372286436226873328698320758381755827897847561771217625628160609107310406303462747153629184 := by
  rw [show (13184 : ℕ) = 13120 + 64 from rfl, blk_add, pc204]; decide +kernel
def pc206 : blk 10 15 53 peS pea peb P0p 0 13248 = 7914572847175336492967823146881945871804193972062512649584712410706012718024385646161728384530288157844923763983172299742926768761908485328425450131917852871353822281883189248 := by
  rw [show (13248 : ℕ) = 13184 + 64 from rfl, blk_add, pc205]; decide +kernel
def pc207 : blk 10 15 53 peS pea peb P0p 0 13312 = 7914572847175336496400254710875181972245944521782827001686072384601032109549538660928550312240486499144693414796248999294301173425016505298894004455388581882271151497425190912 := by
  rw [show (13312 : ℕ) = 13248 + 64 from rfl, blk_add, pc206]; decide +kernel
def pc208 : blk 10 15 53 peS pea peb P0p 0 13376 = 7914572847175336496400257984265789880296360068401222148302957452981021340232313945013893590820459758526191940455258250479835144521075036381076794555220951589348670556210200576 := by
  rw [show (13376 : ℕ) = 13312 + 64 from rfl, blk_add, pc207]; decide +kernel
def pc209 : blk 10 15 53 peS pea peb P0p 0 13440 = 7914572847175336496400257984268911649686607320559003831145495837115342245685806683997546157953262822700446455415502365654084490559642847775544491319495140065110303369844490240 := by
  rw [show (13440 : ℕ) = 13376 + 64 from rfl, blk_add, pc208]; decide +kernel
def pc210 : blk 10 15 53 peS pea peb P0p 0 13504 = 7914572847175336496400257984272033419076854572716785513988034221249663151139299422981198725086065886874700970375746480828333836598210659170012188083769328540871936183478779904 := by
  rw [show (13504 : ℕ) = 13440 + 64 from rfl, blk_add, pc209]; decide +kernel
def pc211 : blk 10 15 53 peS pea peb P0p 0 13568 = 7914572847175336496400261257662641327127270119335180660604919289629652381822074707066542003666039146256199496034755732013867807694269190252194978183601698247949455242263789568 := by
  rw [show (13568 : ℕ) = 13504 + 64 from rfl, blk_add, pc210]; decide +kernel
def pc212 : blk 10 15 53 peS pea peb P0p 0 13632 = 7914572847175336499832679728077837088341429317874704362032818893097245682894312287043626577677957754443959552010678860487470792490843768356589428484154584508310280109012549632 := by
  rw [show (13632 : ℕ) = 13568 + 64 from rfl, blk_add, pc211]; decide +kernel
def pc213 : blk 10 15 53 peS pea peb P0p 0 13696 = 7914572847178935630868320831984031847390213696027146145589446762171390244121356914896638401471242037650489486173430854753247938083280290276614012647291361391071952389009309696 := by
  rw [show (13696 : ℕ) = 13632 + 64 from rfl, blk_add, pc212]; decide +kernel
def pc214 : blk 10 15 53 peS pea peb P0p 0 13760 = 7914572847182534761903961935890226606438998074179587929146074631245534805348401542749650225264526320857019420336182849019025083675716812196638596810428138273833624669006069760 := by
  rw [show (13760 : ℕ) = 13696 + 64 from rfl, blk_add, pc213]; decide +kernel
def pc215 : blk 10 15 53 peS pea peb P0p 0 13824 = 7914572847182534765336380406305422367653157272719111630573974234713128106420639122726734799276444929044779476312105977492628068472291390301033047110981024534194449535754829824 := by
  rw [show (13824 : ℕ) = 13760 + 64 from rfl, blk_add, pc214]; decide +kernel
def pc216 : blk 10 15 53 peS pea peb P0p 0 13888 = 7914572847182534765336380406308544137043404524876893313416512618847449011874131861710387366409247993219033991272350092666877414510859201695500743875255213009956082349389119488 := by
  rw [show (13888 : ℕ) = 13824 + 64 from rfl, blk_add, pc215]; decide +kernel
def pc217 : blk 10 15 53 peS pea peb P0p 0 13952 = 7914572847182534765336383679699152045093820071495288460033397687227438242556907145795730644989221252600532516931359343852411385606917732777683533975087582717033601408174129152 := by
  rw [show (13952 : ℕ) = 13888 + 64 from rfl, blk_add, pc216]; decide +kernel
def pc218 : blk 10 15 53 peS pea peb P0p 0 14016 = 7914572847182534765336386953089759953144235618113683606650282755607427473239682429881073923569194511982031042590368595037945356702976263859866324074919952424111120466959138816 := by
  rw [show (14016 : ℕ) = 13952 + 64 from rfl, blk_add, pc217]; decide +kernel
def pc219 : blk 10 15 53 peS pea peb P0p 0 14080 = 7914572847182534768768805423504955723289797578430802054800277726246547275729737800172171317095201145304518016132073016241043291603629578584875273798451011442444785809652449280 := by
  rw [show (14080 : ℕ) = 14016 + 64 from rfl, blk_add, pc218]; decide +kernel
def pc220 : blk 10 15 53 peS pea peb P0p 0 14144 = 7914572847186133899804446527411150482338581956583243838356905595320691836956782428025183140888485428511047950294825010506820437196066100504899857961587788325206458089649209344 := by
  rw [show (14144 : ℕ) = 14080 + 64 from rfl, blk_add, pc219]; decide +kernel
def pc221 : blk 10 15 53 peS pea peb P0p 0 14208 = 7914572847186133903236864997826346243552741155122767539784805198788285138029020008002267714900404036698808006270748138980423421992640678609294308262140674585567282956397969408 := by
  rw [show (14208 : ℕ) = 14144 + 64 from rfl, blk_add, pc220]; decide +kernel
def pc222 : blk 10 15 53 peS pea peb P0p 0 14272 = 7914572847186133906669283468241542004766900353662291241212704802255878439101257587979352288912322644886568062246671267454026406789215256713688758562693560845928107823146729472 := by
  rw [show (14272 : ℕ) = 14208 + 64 from rfl, blk_add, pc221]; decide +kernel
def pc223 : blk 10 15 53 peS pea peb P0p 0 14336 = 11871859270763004734303031726653707616047063926161191800733732921112324052459019753098338800290034478661999034146692944412086345866325592562400905295024407400610527345519886336 := by
  rw [show (14336 : ℕ) = 14272 + 64 from rfl, blk_add, pc222]; decide +kernel
def pc224 : blk 10 15 53 peS pea peb P0p 0 14400 = 11871859270763004734303031726653707619024198180173702726881036273312399865175510553031778377284143458882804570810593033824901034493269266442011405215971212944713505585076633600 := by
  rw [show (14400 : ℕ) = 14336 + 64 from rfl, blk_add, pc223]; decide +kernel
def pc225 : blk 10 15 53 peS pea peb P0p 0 14464 = 11871859270763004734303035000047437293487726724937368630193156373626634188595287776167334646002810802217752074765946310771869663000951935039051392159130965583449679217939185664 := by
  rw [show (14464 : ℕ) = 14400 + 64 from rfl, blk_add, pc224]; decide +kernel
def pc226 : blk 10 15 53 peS pea peb P0p 0 14528 = 11871859270763004734303035000047437296464860978949879556340459725826710001311778576100774222996919782438557611429846400184684351627895608918661892080077771127552657457495932928 := by
  rw [show (14528 : ℕ) = 14464 + 64 from rfl, blk_add, pc225]; decide +kernel
def pc227 : blk 10 15 53 peS pea peb P0p 0 14592 = 11871859270763004734303038273441166970928389523713545459652579826140944324731555799236330491715587125773505115385199677131652980135578277515701879023237523766288831090358484992 := by
  rw [show (14592 : ℕ) = 14528 + 64 from rfl, blk_add, pc226]; decide +kernel
def pc228 : blk 10 15 53 peS pea peb P0p 0 14656 = 11871859270763004734303038273444288749250039537648921889217213577446791731602866328533995878362478215082486547911225085035397276278224825530784075210489885000023304379937325056 := by
  rw [show (14656 : ℕ) = 14592 + 64 from rfl, blk_add, pc227]; decide +kernel
def pc229 : blk 10 15 53 peS pea peb P0p 0 14720 = 11871859270766603865338682650744213152991009921219734409772372093120515299279744008647085935338056785998977696668086388646843511439164132306394648126905090703499650625406238720 := by
  rw [show (14720 : ℕ) = 14656 + 64 from rfl, blk_add, pc228]; decide +kernel
def pc230 : blk 10 15 53 peS pea peb P0p 0 14784 = 11871859270766603865338685924134821069972828229615724303111352528672031031380337083046442033432118070515203139892876932561872432639301400009191937649715633168550010160135798784 := by
  rw [show (14784 : ℕ) = 14720 + 64 from rfl, blk_add, pc229]; decide +kernel
def pc231 : blk 10 15 53 peS pea peb P0p 0 14848 = 11871859270766603868771107667943746475879173433573618741537782778739203338902407715283604840626330966412924410462909370381144507004378762969172376703546948249625508992356712448 := by
  rw [show (14848 : ℕ) = 14784 + 64 from rfl, blk_add, pc230]; decide +kernel
def pc232 : blk 10 15 53 peS pea peb P0p 0 14912 = 11871859270766603868771107667943746478856307687586129667685086130939279151618898515217044417620439946633729947126809459793959195631322436848782876624493753793728487231913459712 := by
  rw [show (14912 : ℕ) = 14848 + 64 from rfl, blk_add, pc231]; decide +kernel
def pc233 : blk 10 15 53 peS pea peb P0p 0 14976 = 11871859270766603868771110941337476153319836232349795570997206231253513475038675738352600686339107289968677451082162736740927824139005105445822863567653506432464660864776011776 := by
  rw [show (14976 : ℕ) = 14912 + 64 from rfl, blk_add, pc232]; decide +kernel
def pc234 : blk 10 15 53 peS pea peb P0p 0 15040 = 11871859270766603868771114214731205845646170300668650967753517065910800801294088542116182594085950683573078790169078599146886352854845247284091849356769604587146515449527664640 := by
  rw [show (15040 : ℕ) = 14976 + 64 from rfl, blk_add, pc233]; decide +kernel
def pc235 : blk 10 15 53 peS pea peb P0p 0 15104 = 11871859270770203003239177062446325980829957343433692023422985731337462353073259631330879189537074807052343705540619063630636033873179248422642874383856372732962186894354939904 := by
  rw [show (15104 : ℕ) = 15040 + 64 from rfl, blk_add, pc234]; decide +kernel
def pc236 : blk 10 15 53 peS pea peb P0p 0 15168 = 11871859270770203003239180335836933897811775651829681916761966166888978085173852705730235287631136091568569148765409607545664955073316516125440163906666915198012546429084499968 := by
  rw [show (15168 : ℕ) = 15104 + 64 from rfl, blk_add, pc235]; decide +kernel
def pc237 : blk 10 15 53 peS pea peb P0p 0 15232 = 11871859270770203006671602079645859303718120855787576355188396416956150392695923337967398094825348987466290419335442045364937029438393879085420602960498230279088045261305413632 := by
  rw [show (15232 : ℕ) = 15168 + 64 from rfl, blk_add, pc236]; decide +kernel
def pc238 : blk 10 15 53 peS pea peb P0p 0 15296 = 11871859270770203010104023823454784718555868821523065540336922034194849201635811760518573721533649908498738607471255775913704053907549978666015541437307718118136384569470877696 := by
  rw [show (15296 : ℕ) = 15232 + 64 from rfl, blk_add, pc237]; decide +kernel
def pc239 : blk 10 15 53 peS pea peb P0p 0 15360 = 15829145694350672972205808742432233259848183330539556599781393457623615995368500845268127288339582458179304653497136889529871518307634679825907806134660232918949903193614581760 := by
  rw [show (15360 : ℕ) = 15296 + 64 from rfl, blk_add, pc238]; decide +kernel
def pc240 : blk 10 15 53 peS pea peb P0p 0 15424 = 15829145694350672972205808742435355029238430582697338282623931841757936900821993584251779855472385522353559168457381004704120864346202491220375502898934421394711536007248871424 := by
  rw [show (15424 : ℕ) = 15360 + 64 from rfl, blk_add, pc239]; decide +kernel
def pc241 : blk 10 15 53 peS pea peb P0p 0 15488 = 15829145694354272103241446572950941892145336430021490592433073361823694545500571518266900797193893551534123031190805129926673677573602892558442296306163806872471507943961919488 := by
  rw [show (15488 : ℕ) = 15424 + 64 from rfl, blk_add, pc240]; decide +kernel
def pc242 : blk 10 15 53 peS pea peb P0p 0 15552 = 15829145694354272103241449846341549800195751976639885739049958430203683776183346802352244075773866810915621556849814381112207648669661423640625086405996176579549027002746929152 := by
  rw [show (15552 : ℕ) = 15488 + 64 from rfl, blk_add, pc241]; decide +kernel
def pc243 : blk 10 15 53 peS pea peb P0p 0 15616 = 15829145694354272106673868316753623803928200938811733430504718368908558485936400233593128479161179360284659552095174776553870926158690600850776839286199852666224037771362697216 := by
  rw [show (15616 : ℕ) = 15552 + 64 from rfl, blk_add, pc242]; decide +kernel
def pc244 : blk 10 15 53 peS pea peb P0p 0 15680 = 15829145694357871237709509420659818562976985316964175214061346237982703047163444861446140302954463643491189486257926770819648071751127122770801423449336629548985710051359457280 := by
  rw [show (15680 : ℕ) = 15616 + 64 from rfl, blk_add, pc243]; decide +kernel
def pc245 : blk 10 15 53 peS pea peb P0p 0 15744 = 15829149468341890848897084201913939001621621491910825925304011261918531792714229255268787711009632964038492186494948980546908316005425722005083364996259390268348533615775186944 := by
  rw [show (15744 : ℕ) = 15680 + 64 from rfl, blk_add, pc244]; decide +kernel
def pc246 : blk 10 15 53 peS pea peb P0p 0 15808 = 15829149468341890852329502672329134762835780690450349626731910865386125093786466835245872285021551572226252242470872109020511300802000300109477815296812276528709358482523947008 := by
  rw [show (15808 : ℕ) = 15744 + 64 from rfl, blk_add, pc245]; decide +kernel
def pc247 : blk 10 15 53 peS pea peb P0p 0 15872 = 19786435891915162548927616373625686694681721764486152745686299646111349540440377873656905895476043336112226735218320711700526873955381869934521502572248655127778761810139676672 := by
  rw [show (15872 : ℕ) = 15808 + 64 from rfl, blk_add, pc246]; decide +kernel
def pc248 : blk 10 15 53 peS pea peb P0p 0 15936 = 19786435891915162548927619647016294602732137311104547892303184714491338771123153157742249174056016595493725260877329962886060845051440401016704292672081024834856280868924686336 := by
  rw [show (15936 : ℕ) = 15872 + 64 from rfl, blk_add, pc247]; decide +kernel
def pc249 : blk 10 15 53 peS pea peb P0p 0 16000 = 19786435891915162552360038117428368606464586273276395583757944653196213480876206588983133577443329144862763256122690358327724122540469578226856045552284700921531291637540454400 := by
  rw [show (16000 : ℕ) = 15936 + 64 from rfl, blk_add, pc248]; decide +kernel
def pc250 : blk 10 15 53 peS pea peb P0p 0 16064 = 19786435891915162555792459861237294021302334239011884768906470270434912289816095011534309204151630065895211444258504088876491147009625677807450984029094188760579630945705918464 := by
  rw [show (16064 : ℕ) = 16000 + 64 from rfl, blk_add, pc249]; decide +kernel
def pc251 : blk 10 15 53 peS pea peb P0p 0 16128 = 23743722315488434252390576835927575597840461318466058624859389697759715742919839102205421047788416117491147151600062000902175809731510032488080660057808996180363708238793801728 := by
  rw [show (16128 : ℕ) = 16064 + 64 from rfl, blk_add, pc250]; decide +kernel
def pc252 : blk 10 15 53 peS pea peb P0p 0 16192 = 23743722315488434255822995306342771359054620517005582326287289301227309043992076682182505621800334725678907207575985129375778794528084610592475110358361882440724533105542561792 := by
  rw [show (16192 : ℕ) = 16128 + 64 from rfl, blk_add, pc251]; decide +kernel
def pc253 : blk 10 15 53 peS pea peb P0p 0 16256 = 27701008739061705952421109007639323290900561591041385445241678081952533490645987720593539232254826489564881700323433732055794367681466180417518797633798261039793936433158291456 := by
  rw [show (16256 : ℕ) = 16192 + 64 from rfl, blk_add, pc252]; decide +kernel
def pc254 : blk 10 15 53 peS pea peb P0p 0 16320 = 31658295162634977649019222708935875222746502665077188564196066862677757937299898759004572842709318253450856193070882334735809940834847750242562484909234639638863339760774021120 := by
  rw [show (16320 : ℕ) = 16256 + 64 from rfl, blk_add, pc253]; decide +kernel
def pc255 : blk 10 15 53 peS pea peb P0p 0 16384 = 4149570970898470988346720428682353135317470198513644344855331614493712661603296152538316743133988046813327369870550202681421272969704153123716997622147742711030533479636809426141184 := by
  rw [show (16384 : ℕ) = 16320 + 64 from rfl, blk_add, pc254]; decide +kernel
def pc256 : blk 10 15 53 peS pea peb P0p 0 16448 = 4149570970898470988346720428682353135317473175647898357366257761797064861679108869029116676573565040922307590676086866581510685784392780067390877232647663657836077582615048982888448 := by
  rw [show (16448 : ℕ) = 16384 + 64 from rfl, blk_add, pc255]; decide +kernel
def pc257 : blk 10 15 53 peS pea peb P0p 0 16512 = 4149570970898470988346720428682353135317476152782152369877183909100417061754921585519916610013142035031287811481623530481600098599081407011064756843147584604641621685593288539635712 := by
  rw [show (16512 : ℕ) = 16448 + 64 from rfl, blk_add, pc256]; decide +kernel
def pc258 : blk 10 15 53 peS pea peb P0p 0 16576 = 4149570970898470988346720428682353135317479129916406382388110056403769261830734302010716543452719029140268032287160194381689511413770033954738636453647505551447165788571528096382976 := by
  rw [show (16576 : ℕ) = 16512 + 64 from rfl, blk_add, pc257]; decide +kernel
def pc259 : blk 10 15 53 peS pea peb P0p 0 16640 = 4149570970898470988346720428682353135317482107050660394899036203707121461906547018501516476892296023249248253092696858281778924228458660898412516064147426498252709891549767653130240 := by
  rw [show (16640 : ℕ) = 16576 + 64 from rfl, blk_add, pc258]; decide +kernel
def pc260 : blk 10 15 53 peS pea peb P0p 0 16704 = 4149570970898470988346720428682353135317485084184914407409962351010473661982359734992316410331873017358228473898233522181868337043147287842086395674647347445058253994528007209877504 := by
  rw [show (16704 : ℕ) = 16640 + 64 from rfl, blk_add, pc259]; decide +kernel
def pc261 : blk 10 15 53 peS pea peb P0p 0 16768 = 4149570970898470988346720428682353135317488061319168419920888498313825862058172451483116343771450011467208694703770186081957749857835914785760275285147268391863798097506246766624768 := by
  rw [show (16768 : ℕ) = 16704 + 64 from rfl, blk_add, pc260]; decide +kernel
def pc262 : blk 10 15 53 peS pea peb P0p 0 16832 = 4149570970898470988346720428682353135317491038453422432431814645617178062133985167973916277211027005576188915509306849982047162672524541729434154895647189338669342200484486323372032 := by
  rw [show (16832 : ℕ) = 16768 + 64 from rfl, blk_add, pc261]; decide +kernel
def pc263 : blk 10 15 53 peS pea peb P0p 0 16896 = 4149570970898470988346720428682353135317494015587676444942740792920530262209797884464716210650603999685169136314843513882136575487213168673108034506147110285474886303462725880119296 := by
  rw [show (16896 : ℕ) = 16832 + 64 from rfl, blk_add, pc262]; decide +kernel
def pc264 : blk 10 15 53 peS pea peb P0p 0 16960 = 4149570970898470988346720428682353135317496992721930457453666940223882462285610600955516144090180993794149357120380177782225988301901795616781914116647031232280430406440965436866560 := by
  rw [show (16960 : ℕ) = 16896 + 64 from rfl, blk_add, pc263]; decide +kernel
def pc265 : blk 10 15 53 peS pea peb P0p 0 17024 = 4149570970898470988346720428682353135317499969856184469964593087527234662361423317446316077529757987903129577925916841682315401116590422560455793727146952179085974509419204993613824 := by
  rw [show (17024 : ℕ) = 16960 + 64 from rfl, blk_add, pc264]; decide +kernel
def pc266 : blk 10 15 53 peS pea peb P0p 0 17088 = 4149570970898470988346720428682353135317502946990438482475519234830586862437236033937116010969334982012109798731453505582404813931279049504129673337646873125891518612397444550361088 := by
  rw [show (17088 : ℕ) = 17024 + 64 from rfl, blk_add, pc265]; decide +kernel
def pc267 : blk 10 15 53 peS pea peb P0p 0 17152 = 4149570970898470988346720428682353135317505924124692494986445382133939062513048750427915944408911976121090019536990169482494226745967676447803552948146794072697062715375684107108352 := by
  rw [show (17152 : ℕ) = 17088 + 64 from rfl, blk_add, pc266]; decide +kernel
def pc268 : blk 10 15 53 peS pea peb P0p 0 17216 = 4149570970898470988346720428682353135317508901258946507497371529437291262588861466918715877848488970230070240342526833382583639560656303391477432558646715019502606818353923663855616 := by
  rw [show (17216 : ℕ) = 17152 + 64 from rfl, blk_add, pc267]; decide +kernel
def pc269 : blk 10 15 53 peS pea peb P0p 0 17280 = 4149570970898470988346720428682353135317511878393200520008297676740643462664674183409515811288065964339050461148063497282673052375344930335151312169146635966308150921332163220602880 := by
  rw [show (17280 : ℕ) = 17216 + 64 from rfl, blk_add, pc268]; decide +kernel
def pc270 : blk 10 15 53 peS pea peb P0p 0 17344 = 4149570970898470988346720428682353135317514855527454532519223824043995662740486899900315744727642958448030681953600161182762465190033557278825191779646556913113695024310402777350144 := by
  rw [show (17344 : ℕ) = 17280 + 64 from rfl, blk_add, pc269]; decide +kernel
def pc271 : blk 10 15 53 peS pea peb P0p 0 17408 = 4149570970898470988346720428685626525925455654416955121661664623112413462444249919547684072897949250276867148917120353163583905548450784675401206932982759203257139981196976568926208 := by
  rw [show (17408 : ℕ) = 17344 + 64 from rfl, blk_add, pc270]; decide +kernel
def pc272 : blk 10 15 53 peS pea peb P0p 0 17472 = 4149570970898470988346720428685626525925458631551209134172590770415765662520062636038484006337526244385847369722657017063673318363139411619075086543482680150062684084175216125673472 := by
  rw [show (17472 : ℕ) = 17408 + 64 from rfl, blk_add, pc271]; decide +kernel
def pc273 : blk 10 15 53 peS pea peb P0p 0 17536 = 4149570970898470988346720428685626525925461608685463146683516917719117862595875352529283939777103238494827590528193680963762731177828038562748966153982601096868228187153455682420736 := by
  rw [show (17536 : ℕ) = 17472 + 64 from rfl, blk_add, pc272]; decide +kernel
def pc274 : blk 10 15 53 peS pea peb P0p 0 17600 = 4149570970898470988346720428688899916533378590503771542673410256699553414111607453122358339133201332556112106753636905754306646206749238700016668951272123907410693237512990411980800 := by
  rw [show (17600 : ℕ) = 17536 + 64 from rfl, blk_add, pc273]; decide +kernel
def pc275 : blk 10 15 53 peS pea peb P0p 0 17664 = 4149570970898470988346720428688899919655156912153785478049839821333304719959014324432887636798587979447201415735069431779714549951045381346564684033468311159771926971986279990820864 := by
  rw [show (17664 : ℕ) = 17600 + 64 from rfl, blk_add, pc274]; decide +kernel
def pc276 : blk 10 15 53 peS pea peb P0p 0 17728 = 4149570970898470988346720428688899919655159889288039490560765968636656920034827040923687570238164973556181636540606095679803962765734008290238563643968232106577471074964519547568128 := by
  rw [show (17728 : ℕ) = 17664 + 64 from rfl, blk_add, pc275]; decide +kernel
def pc277 : blk 10 15 53 peS pea peb P0p 0 17792 = 4149570970898470988346720428688899919655162866422293503071692115940009120110639757414487503677741967665161857346142759579893375580422635233912443254468153053383015177942759104315392 := by
  rw [show (17792 : ℕ) = 17728 + 64 from rfl, blk_add, pc276]; decide +kernel
def pc278 : blk 10 15 53 peS pea peb P0p 0 17856 = 4149570970898470988346720428688899922776941188072307438448121680573760425958046628725016801343128614556251166327575285605301279324718777880460458336664340305744248912416048683155456 := by
  rw [show (17856 : ℕ) = 17792 + 64 from rfl, blk_add, pc277]; decide +kernel
def pc279 : blk 10 15 53 peS pea peb P0p 0 17920 = 4149570970898470988346720428692173313384858169890615834438015019554195977473778729318091200699226708617535682553018510395845194353639978017728161133953863116286713962775583412715520 := by
  rw [show (17920 : ℕ) = 17856 + 64 from rfl, blk_add, pc278]; decide +kernel
def pc280 : blk 10 15 53 peS pea peb P0p 0 17984 = 4149570970898470988346720428692173313384861147024869846948941166857548177549591445808891134138803702726515903358555174295934607168328604961402040744453784063092258065753822969462784 := by
  rw [show (17984 : ℕ) = 17920 + 64 from rfl, blk_add, pc279]; decide +kernel
def pc281 : blk 10 15 53 peS pea peb P0p 0 18048 = 4149570970898470988346720428692173313384864124159123859459867314160900377625404162299691067578380696835496124164091838196024019983017231905075920354953705009897802168732062526210048 := by
  rw [show (18048 : ℕ) = 17984 + 64 from rfl, blk_add, pc280]; decide +kernel
def pc282 : blk 10 15 53 peS pea peb P0p 0 18112 = 4149570970898470988346720428692173316506642445809137794836296878794651683472811033610220365243767343726585433145524364221431923727313374551623935437149892262259035903205352105050112 := by
  rw [show (18112 : ℕ) = 18048 + 64 from rfl, blk_add, pc281]; decide +kernel
def pc283 : blk 10 15 53 peS pea peb P0p 0 18176 = 4149570970898470988346720428695446707114559427627446190826190217775087234988543134203294764599865437787869949370967589011975838756234574688891638234439415072801500953564886834610176 := by
  rw [show (18176 : ℕ) = 18112 + 64 from rfl, blk_add, pc282]; decide +kernel
def pc284 : blk 10 15 53 peS pea peb P0p 0 18240 = 4149570970898470988346720428695446707114562404761700203337116365078439435064355850694094698039442431896850170176504252912065251570923201632565517844939336019607045056543126391357440 := by
  rw [show (18240 : ℕ) = 18176 + 64 from rfl, blk_add, pc283]; decide +kernel
def pc285 : blk 10 15 53 peS pea peb P0p 0 18304 = 4149570970898470988346720428698720100844254731095768522192513121389274092351682106106898461621350178740243774577843339827927657529451917472707356113925125135705199738397711143010304 := by
  rw [show (18304 : ℕ) = 18240 + 64 from rfl, blk_add, pc284]; decide +kernel
def pc286 : blk 10 15 53 peS pea peb P0p 0 18368 = 4149570970898470988346720428701993491452171712914076918182406460369709643867414206699972860977448272801528290803286564618471572558373117609975058911214647946247664788757245872570368 := by
  rw [show (18368 : ℕ) = 18304 + 64 from rfl, blk_add, pc285]; decide +kernel
def pc287 : blk 10 15 53 peS pea peb P0p 0 18432 = 4149570970898470988346723861133557484688272154664626638496758561729683538886805731852987627799375982999869590572937377695171123932777780717995029379768971416976675706086461414572032 := by
  rw [show (18432 : ℕ) = 18368 + 64 from rfl, blk_add, pc286]; decide +kernel
def pc288 : blk 10 15 53 peS pea peb P0p 0 18496 = 4149570970898470988346723861133557484688275131798880651007684709033035738962618448343787561238952977108849811378474041595260536747466407661668908990268892363782219809064700971319296 := by
  rw [show (18496 : ℕ) = 18432 + 64 from rfl, blk_add, pc287]; decide +kernel
def pc289 : blk 10 15 53 peS pea peb P0p 0 18560 = 4149570970898470988346723861133557484688278108933134663518610856336387939038431164834587494678529971217830032184010705495349949562155034605342788600768813310587763912042940528066560 := by
  rw [show (18560 : ℕ) = 18496 + 64 from rfl, blk_add, pc288]; decide +kernel
def pc290 : blk 10 15 53 peS pea peb P0p 0 18624 = 4149570970898470988346723861133557484688281086067388676029537003639740139114243881325387428118106965326810252989547369395439362376843661549016668211268734257393308015021180084813824 := by
  rw [show (18624 : ℕ) = 18560 + 64 from rfl, blk_add, pc289]; decide +kernel
def pc291 : blk 10 15 53 peS pea peb P0p 0 18688 = 4149570970898470988346723861133557484688284063201642688540463150943092339190056597816187361557683959435790473795084033295528775191532288492690547821768655204198852117999419641561088 := by
  rw [show (18688 : ℕ) = 18624 + 64 from rfl, blk_add, pc290]; decide +kernel
def pc292 : blk 10 15 53 peS pea peb P0p 0 18752 = 4149570970898470988346723861133557484688287040335896701051389298246444539265869314306987294997260953544770694600620697195618188006220915436364427432268576151004396220977659198308352 := by
  rw [show (18752 : ℕ) = 18688 + 64 from rfl, blk_add, pc291]; decide +kernel
def pc293 : blk 10 15 53 peS pea peb P0p 0 18816 = 4149570970898470988346723861133557484688290017470150713562315445549796739341682030797787228436837947653750915406157361095707600820909542380038307042768497097809940323955898755055616 := by
  rw [show (18816 : ℕ) = 18752 + 64 from rfl, blk_add, pc292]; decide +kernel
def pc294 : blk 10 15 53 peS pea peb P0p 0 18880 = 4149570970898470988346723861133557484688292994604404726073241592853148939417494747288587161876414941762731136211694024995797013635598169323712186653268418044615484426934138311802880 := by
  rw [show (18880 : ℕ) = 18816 + 64 from rfl, blk_add, pc293]; decide +kernel
def pc295 : blk 10 15 53 peS pea peb P0p 0 18944 = 4149570970898470988346723861136830875296201045019951344468388209738217319406725430063871247219693521735990517710219684005048199169569265382243268836058517876985191504453197096812544 := by
  rw [show (18944 : ℕ) = 18880 + 64 from rfl, blk_add, pc294]; decide +kernel
def pc296 : blk 10 15 53 peS pea peb P0p 0 19008 = 4149570970898470988346723861140104269025875508548496108134291521858317633641048849841094382775962240403333852657723639358325146138197773064911865876045461036737830240626829959364608 := by
  rw [show (19008 : ℕ) = 18944 + 64 from rfl, blk_add, pc295]; decide +kernel
def pc297 : blk 10 15 53 peS pea peb P0p 0 19072 = 4149570970898470988346723861143377662755549972077040871800194833978417947875372269618317518332230959070677187605227594711602093106826280747580462916032404196490468976800462821916672 := by
  rw [show (19072 : ℕ) = 19008 + 64 from rfl, blk_add, pc296]; decide +kernel
def pc298 : blk 10 15 53 peS pea peb P0p 0 19136 = 4149570970898470988346723861146651056485224435605585635466098146098518262109695689395540653888499677738020522552731550064879040075454788430249059956019347356243107712974095684468736 := by
  rw [show (19136 : ℕ) = 19072 + 64 from rfl, blk_add, pc297]; decide +kernel
def pc299 : blk 10 15 53 peS pea peb P0p 0 19200 = 4149570970898470988346723861149924450214898899134130399132001458218618576344019109172763789444768396405363857500235505418155987044083296112917656996006290515995746449147728547020800 := by
  rw [show (19200 : ℕ) = 19136 + 64 from rfl, blk_add, pc298]; decide +kernel
def pc300 : blk 10 15 53 peS pea peb P0p 0 19264 = 4149570970898470988346723861153197843944573362662675162797904770338718890578342528949986925001037115072707192447739460771432934012711803795586254035993233675748385185321361409572864 := by
  rw [show (19264 : ℕ) = 19200 + 64 from rfl, blk_add, pc299]; decide +kernel
def pc301 : blk 10 15 53 peS pea peb P0p 0 19328 = 4149570970898470988346723861156471237674247826191219926463808082458819204812665948727210060557305833740050527395243416124709880981340311478254851075980176835501023921494994272124928 := by
  rw [show (19328 : ℕ) = 19264 + 64 from rfl, blk_add, pc300]; decide +kernel
def pc302 : blk 10 15 53 peS pea peb P0p 0 19392 = 4149570970898470988346723861159744631403922289719764690129711394578919519046989368504433196113574552407393862342747371477986827949968819160923448115967119995253662657668627134676992 := by
  rw [show (19392 : ℕ) = 19328 + 64 from rfl, blk_add, pc301]; decide +kernel
def pc303 : blk 10 15 53 peS pea peb P0p 0 19456 = 4149570970898470988346727293581488443451088654912298155331852500346953615329361544158291182700802715722872032228754402226758342317104776760588851826555183630696211430975946260217856 := by
  rw [show (19456 : ℕ) = 19392 + 64 from rfl, blk_add, pc302]; decide +kernel
def pc304 : blk 10 15 53 peS pea peb P0p 0 19520 = 4149570970898470988346727293581488443451091632046552167842778647650305815405174260649091116140379709831852253034291066126847755131793403704262731437055104577501755533954185816965120 := by
  rw [show (19520 : ℕ) = 19456 + 64 from rfl, blk_add, pc303]; decide +kernel
def pc305 : blk 10 15 53 peS pea peb P0p 0 19584 = 4149570970898470988346727293581488443451094609180806180353704794953658015480986977139891049579956703940832473839827730026937167946482030647936611047555025524307299636932425373712384 := by
  rw [show (19584 : ℕ) = 19520 + 64 from rfl, blk_add, pc304]; decide +kernel
def pc306 : blk 10 15 53 peS pea peb P0p 0 19648 = 4149570970898470988346727293581488446572872930830820115730134359587409321328393848450420347245343350831921782821260256052345071690778173294484626129751212776668533371405714952552448 := by
  rw [show (19648 : ℕ) = 19584 + 64 from rfl, blk_add, pc305]; decide +kernel
def pc307 : blk 10 15 53 peS pea peb P0p 0 19712 = 4149570970898470988346727293584761837180789912649128511720027698567844872844125949043494746601441444893206299046703480842888986719699373431752328927040735587210998421765249682112512 := by
  rw [show (19712 : ℕ) = 19648 + 64 from rfl, blk_add, pc306]; decide +kernel
def pc308 : blk 10 15 53 peS pea peb P0p 0 19776 = 4149570970898470988346727293584761837180792889783382524230953845871197072919938665534294680041018439002186519852240144742978399534388000375426208537540656534016542524743489238859776 := by
  rw [show (19776 : ℕ) = 19712 + 64 from rfl, blk_add, pc307]; decide +kernel
def pc309 : blk 10 15 53 peS pea peb P0p 0 19840 = 4149570970898470988346727293588035230910485216117450843086350602182031730207264920947098443622926185845580124253579231658840805492916716215568046806526445650114697206598073990512640 := by
  rw [show (19840 : ℕ) = 19776 + 64 from rfl, blk_add, pc308]; decide +kernel
def pc310 : blk 10 15 53 peS pea peb P0p 0 19904 = 4149570970898470988346727293591308621518402197935759239076243941162467281722997021540172842979024279906864640479022456449384720521837916352835749603815968460657162256957608720072704 := by
  rw [show (19904 : ℕ) = 19840 + 64 from rfl, blk_add, pc309]; decide +kernel
def pc311 : blk 10 15 53 peS pea peb P0p 0 19968 = 4149570970898470988346730726013052430443817035683724974565429089688084520421805961428595394154650988207785672927210592263115269288862385508935330198754445270145001305296916885536768 := by
  rw [show (19968 : ℕ) = 19904 + 64 from rfl, blk_add, pc310]; decide +kernel
def pc312 : blk 10 15 53 peS pea peb P0p 0 20032 = 4149570970898470988346730726016325824173491499212269738231332401808184834656129381205818529710919706875129007874714547616392216257490893191603927238741388429897640041470549748088832 := by
  rw [show (20032 : ℕ) = 19968 + 64 from rfl, blk_add, pc311]; decide +kernel
def pc313 : blk 10 15 53 peS pea peb P0p 0 20096 = 4149570970898470988346730726019599217903165962740814501897235713928285148890452800983041665267188425542472342822218502969669163226119400874272524278728331589650278777644182610640896 := by
  rw [show (20096 : ℕ) = 20032 + 64 from rfl, blk_add, pc312]; decide +kernel
def pc314 : blk 10 15 53 peS pea peb P0p 0 20160 = 4149570970898470991945861761663976517827569703711198072709756269086800822614020477860721778357245401121043259313367259830972774672354561813579299889301248004855982253990428079554560 := by
  rw [show (20160 : ℕ) = 20096 + 64 from rfl, blk_add, pc313]; decide +kernel
def pc315 : blk 10 15 53 peS pea peb P0p 0 20224 = 4149570970898470991945865194085720326752975610056402030604194695517050889786327999931354015520052595333939157034637829863410593944428926890942259869740301836171063329489260300468224 := by
  rw [show (20224 : ℕ) = 20160 + 64 from rfl, blk_add, pc314]; decide +kernel
def pc316 : blk 10 15 53 peS pea peb P0p 0 20288 = 4149570970898470991945865194088993720482650073584946794270098007637151204020651419708577151076321314001282491982141785216687540913057434573610856909727244995923702065662893163020288 := by
  rw [show (20288 : ℕ) = 20224 + 64 from rfl, blk_add, pc315]; decide +kernel
def pc317 : blk 10 15 53 peS pea peb P0p 0 20352 = 4149570970898470995544999662151841435602785257371989559311153677105816630682203198879666365772916765125405971247057156757152024662738452907611995460752272082691847881334337990295552 := by
  rw [show (20352 : ℕ) = 20288 + 64 from rfl, blk_add, pc316]; decide +kernel
def pc318 : blk 10 15 53 peS pea peb P0p 0 20416 = 4149570970898470995545003094573585244528191163717193517205592103536066697854510720950298602935723959338301868968327726789589843934812817984974955441191325914006928956833170211209216 := by
  rw [show (20416 : ℕ) = 20352 + 64 from rfl, blk_add, pc317]; decide +kernel
def pc319 : blk 10 15 53 peS pea peb P0p 0 20480 = 4149574928184894576014965196358504221976732456031702533696651548007490126621304453639383352489290765270851549534373752670703460102277218069676115333456023266521729770351794354913280 := by
  rw [show (20480 : ℕ) = 20416 + 64 from rfl, blk_add, pc318]; decide +kernel
def pc320 : blk 10 15 53 peS pea peb P0p 0 20544 = 4149574928184894576014965196358504221976735433165956546207577695310842326697117170130183285928867759379831770339910416570792872916965845013349994943955944213327273873330033911660544 := by
  rw [show (20544 : ℕ) = 20480 + 64 from rfl, blk_add, pc319]; decide +kernel
def pc321 : blk 10 15 53 peS pea peb P0p 0 20608 = 4149574928184894576014965196358504221976738410300210558718503842614194526772929886620983219368444753488811991145447080470882285731654471957023874554455865160132817976308273468407808 := by
  rw [show (20608 : ℕ) = 20544 + 64 from rfl, blk_add, pc320]; decide +kernel
def pc322 : blk 10 15 53 peS pea peb P0p 0 20672 = 4149574928184894576014965196361777615706412873828755322384407154734294841007253306398206354924713472156155326092951035824159232700282979639692471594442808319885456712481906330959872 := by
  rw [show (20672 : ℕ) = 20608 + 64 from rfl, blk_add, pc321]; decide +kernel
def pc323 : blk 10 15 53 peS pea peb P0p 0 20736 = 4149574928184894576014965196365051009436087337357300086050310466854395155241576726175429490480982190823498661040454991177436179668911487322361068634429751479638095448655539193511936 := by
  rw [show (20736 : ℕ) = 20672 + 64 from rfl, blk_add, pc322]; decide +kernel
def pc324 : blk 10 15 53 peS pea peb P0p 0 20800 = 4149574928184894576014965196365051009436090314491554098561236614157747355317389442666229423920559184932478881845991655077525592483600114266034948244929672426443639551633778750259200 := by
  rw [show (20800 : ℕ) = 20736 + 64 from rfl, blk_add, pc323]; decide +kernel
def pc325 : blk 10 15 53 peS pea peb P0p 0 20864 = 4149574928184894576014965196365051009436093291625808111072162761461099555393202159157029357360136179041459102651528318977615005298288741209708827855429593373249183654612018307006464 := by
  rw [show (20864 : ℕ) = 20800 + 64 from rfl, blk_add, pc324]; decide +kernel
def pc326 : blk 10 15 53 peS pea peb P0p 0 20928 = 4149574928184894576014965196368324403165767755154352874738066073581199869627525578934252492916404897708802437599032274330891952266917248892377424895416536533001822390785651169558528 := by
  rw [show (20928 : ℕ) = 20864 + 64 from rfl, blk_add, pc325]; decide +kernel
def pc327 : blk 10 15 53 peS pea peb P0p 0 20992 = 4149574928184894576014965196371597796895442218682897638403969385701300183861848998711475628472673616376145772546536229684168899235545756575046021935403479692754461126959284032110592 := by
  rw [show (20992 : ℕ) = 20928 + 64 from rfl, blk_add, pc326]; decide +kernel
def pc328 : blk 10 15 53 peS pea peb P0p 0 21056 = 4149574928184894576014965196371597796895445195817151650914895533004652383937661715202275561912250610485125993352072893584258312050234383518719901545903400639560005229937523588857856 := by
  rw [show (21056 : ℕ) = 20992 + 64 from rfl, blk_add, pc327]; decide +kernel
def pc329 : blk 10 15 53 peS pea peb P0p 0 21120 = 4149574928184894576014965196371597796895448172951405663425821680308004584013474431693075495351827604594106214157609557484347724864923010462393781156403321586365549332915763145605120 := by
  rw [show (21120 : ℕ) = 21056 + 64 from rfl, blk_add, pc328]; decide +kernel
def pc330 : blk 10 15 53 peS pea peb P0p 0 21184 = 4149574928184894576014965196374871190625122636479950427091724992428104898247797851470298630908096323261449549105113512837624671833551518145062378196390264746118188069089396008157184 := by
  rw [show (21184 : ℕ) = 21120 + 64 from rfl, blk_add, pc329]; decide +kernel
def pc331 : blk 10 15 53 peS pea peb P0p 0 21248 = 4149574928184894576014965196378144584354797100008495190757628304548205212482121271247521766464365041928792884052617468190901618802180025827730975236377207905870826805263028870709248 := by
  rw [show (21248 : ℕ) = 21184 + 64 from rfl, blk_add, pc330]; decide +kernel
def pc332 : blk 10 15 53 peS pea peb P0p 0 21312 = 4149574928184894576014965196378144584354800077142749203268554451851557412557933987738321699903942036037773104858154132090991031616868652771404854846877128852676370908241268427456512 := by
  rw [show (21312 : ℕ) = 21248 + 64 from rfl, blk_add, pc331]; decide +kernel
def pc333 : blk 10 15 53 peS pea peb P0p 0 21376 = 4149574928184894576014965196381417974962708127558295821663701068736625792547164670513605785247220616011032486356679791100242217150839748829935937029667228685046077985760327212466176 := by
  rw [show (21376 : ℕ) = 21312 + 64 from rfl, blk_add, pc332]; decide +kernel
def pc334 : blk 10 15 53 peS pea peb P0p 0 21440 = 4149574928184894576014965196384691368692382591086840585329604380856726106781488090290828920803489334678375821304183746453519164119468256512604534069654171844798716721933960075018240 := by
  rw [show (21440 : ℕ) = 21376 + 64 from rfl, blk_add, pc333]; decide +kernel
def pc335 : blk 10 15 53 peS pea peb P0p 0 21504 = 4149574928184894576014968628806435180739548956279374050531745486624760203063860265944686907390717497993853991190190777202290678486604214112269937780242235480241265495241279200559104 := by
  rw [show (21504 : ℕ) = 21440 + 64 from rfl, blk_add, pc334]; decide +kernel
def pc336 : blk 10 15 53 peS pea peb P0p 0 21568 = 4149574928184894576014968628809708571347457006694920668926892103509828583053090948719970992733996077967113372688716436211541864020575310170801019963032335312610972572760337985568768 := by
  rw [show (21568 : ℕ) = 21504 + 64 from rfl, blk_add, pc335]; decide +kernel
def pc337 : blk 10 15 53 peS pea peb P0p 0 21632 = 4149574928184894576014968628809708574469226396942172826708574946048212717373996402212709976386563210770177546943231396455657038269921348738612414430729099586799448334393151619858432 := by
  rw [show (21632 : ℕ) = 21568 + 64 from rfl, blk_add, pc336]; decide +kernel
def pc338 : blk 10 15 53 peS pea peb P0p 0 21696 = 4149574928184894576014972061228178989664987611101371366232276373947816184967297474450289953471137222688785734703287372378785511872906145313190518825179400139685708695218018368618496 := by
  rw [show (21696 : ℕ) = 21632 + 64 from rfl, blk_add, pc337]; decide +kernel
def pc339 : blk 10 15 53 peS pea peb P0p 0 21760 = 4149574928184894579614103096869282895859746659885749518674059930575685259111858701494917806482961015973068941233221535130779777650051737749712438849763563276462591456890298365378560 := by
  rw [show (21760 : ℕ) = 21696 + 64 from rfl, blk_add, pc338]; decide +kernel
def pc340 : blk 10 15 53 peS pea peb P0p 0 21824 = 4149574928184894579614103096869282898981516050133001676455742773114069393432764154987656790135528148776133115487736495374894951899397776317523833317460327550651067218523111999668224 := by
  rw [show (21824 : ℕ) = 21760 + 64 from rfl, blk_add, pc339]; decide +kernel
def pc341 : blk 10 15 53 peS pea peb P0p 0 21888 = 4149574928184894579614103096872556289589424100548548294850889389999137773421994837762940875478806728749392496986262154384146137433368872376054915500250427383020774296042170784677888 := by
  rw [show (21888 : ℕ) = 21824 + 64 from rfl, blk_add, pc340]; decide +kernel
def pc342 : blk 10 15 53 peS pea peb P0p 0 21952 = 4149574928184894583213234132513660195784183149332926447292672946627006847566556064807568728490630522033675703516196317136140403210514464812576835524834590519797657057714450781437952 := by
  rw [show (21952 : ℕ) = 21888 + 64 from rfl, blk_add, pc341]; decide +kernel
def pc343 : blk 10 15 53 peS pea peb P0p 0 22016 = 4149574928184894583213237564932130610979944363492124986816374374526610315159857137045148705575204533952283891276252293059268876813499261387154939919284891072683917418539317530198016 := by
  rw [show (22016 : ℕ) = 21952 + 64 from rfl, blk_add, pc342]; decide +kernel
def pc344 : blk 10 15 53 peS pea peb P0p 0 22080 = 4149574928184894583213237564932130614101713753739377144598057217064994449480762590537887689227771666755348065530767253303384051062845299954966334386981655346872393180172131164487680 := by
  rw [show (22080 : ℕ) = 22016 + 64 from rfl, blk_add, pc343]; decide +kernel
def pc345 : blk 10 15 53 peS pea peb P0p 0 22144 = 4149574928184894583213237564935404004709621804154923762993203833950062829469993273313171774571050246728607447029292912312635236596816396013497416569771755179242100257691189949497344 := by
  rw [show (22144 : ℕ) = 22080 + 64 from rfl, blk_add, pc344]; decide +kernel
def pc346 : blk 10 15 53 peS pea peb P0p 0 22208 = 4149574928184894586812368600576507910904380852939301915434987390577931903614554500357799627582874040012890653559227075064629502373961988450019336594355918316018983019363469946257408 := by
  rw [show (22208 : ℕ) = 22144 + 64 from rfl, blk_add, pc345]; decide +kernel
def pc347 : blk 10 15 53 peS pea peb P0p 0 22272 = 4149574928184894586812372032994978326100142067098500454958688818477535371207855572595379604667448051931498841319283050987757975976946785024597440988806218868905243380188336695017472 := by
  rw [show (22272 : ℕ) = 22208 + 64 from rfl, blk_add, pc346]; decide +kernel
def pc348 : blk 10 15 53 peS pea peb P0p 0 22336 = 4149574928184894586812372032998251716708050117514047073353835435362603751197086255370663690010726631904758222817808709997009161510917881083128523171596318701274950457707395480027136 := by
  rw [show (22336 : ℕ) = 22272 + 64 from rfl, blk_add, pc347]; decide +kernel
def pc349 : blk 10 15 53 peS pea peb P0p 0 22400 = 4149574928184894586812375465416722131903820263076007390472283585357574390316888745426033981108120157911391545304782251701430364608852781736443248180546042232333968791372738173337600 := by
  rw [show (22400 : ℕ) = 22336 + 64 from rfl, blk_add, pc348]; decide +kernel
def pc350 : blk 10 15 53 peS pea peb P0p 0 22464 = 4149574928184894586812378897835192547099581477235205929995985013257177857910189817663613958192694169829999733064838227624558838211837578311021352574996342785220229152197604922097664 := by
  rw [show (22464 : ℕ) = 22400 + 64 from rfl, blk_add, pc349]; decide +kernel
def pc351 : blk 10 15 53 peS pea peb P0p 0 22528 = 4149578885471318163683206531583450959265192757398778428896544534285296714355803175425779077179205547541833508495810127646235796271776655421357201287143075116066783834617127295254528 := by
  rw [show (22528 : ℕ) = 22464 + 64 from rfl, blk_add, pc350]; decide +kernel
def pc352 : blk 10 15 53 peS pea peb P0p 0 22592 = 4149578885471318163683206531583450959265195734533032441407470681588648914431615891916579010618782541650813729301346791546325209086465282365031080897642996062872327937595366852001792 := by
  rw [show (22592 : ℕ) = 22528 + 64 from rfl, blk_add, pc351]; decide +kernel
def pc353 : blk 10 15 53 peS pea peb P0p 0 22656 = 4149578885471318163683206531583450959265198711667286453918396828892001114507428608407378944058359535759793950106883455446414621901153909308704960508142917009677872040573606408749056 := by
  rw [show (22656 : ℕ) = 22592 + 64 from rfl, blk_add, pc352]; decide +kernel
def pc354 : blk 10 15 53 peS pea peb P0p 0 22720 = 4149578885471318163683206531586724352994873175195831217584300141012101428741752028184602079614628254427137285054387410799691568869782416991373557548129860169430510776747239271301120 := by
  rw [show (22720 : ℕ) = 22656 + 64 from rfl, blk_add, pc353]; decide +kernel
def pc355 : blk 10 15 53 peS pea peb P0p 0 22784 = 4149578885471318163683206531589997746724547638724375981250203453132201742976075447961825215170896973094480620001891366152968515838410924674042154588116803329183149512920872133853184 := by
  rw [show (22784 : ℕ) = 22720 + 64 from rfl, blk_add, pc354]; decide +kernel
def pc356 : blk 10 15 53 peS pea peb P0p 0 22848 = 4149578885471318163683206531589997746724550615858629993761129600435553943051888164452625148610473967203460840807428030053057928653099551617716034198616724275988693615899111690600448 := by
  rw [show (22848 : ℕ) = 22784 + 64 from rfl, blk_add, pc355]; decide +kernel
def pc357 : blk 10 15 53 peS pea peb P0p 0 22912 = 4149578885471318163683206531593271137332467597676938389751022939415989494567620265045699547966572061264745357032871254843601843682020751754983736995906247086531158666258646420160512 := by
  rw [show (22912 : ℕ) = 22848 + 64 from rfl, blk_add, pc356]; decide +kernel
def pc358 : blk 10 15 53 peS pea peb P0p 0 22976 = 4149578885471318163683206531596544531062142061205483153416926251536089808801943684822922683522840779932088691980375210196878790650649259437652334035893190246283797402432279282712576 := by
  rw [show (22976 : ℕ) = 22912 + 64 from rfl, blk_add, pc357]; decide +kernel
def pc359 : blk 10 15 53 peS pea peb P0p 0 23040 = 4149578885471318163683209964015014946257903275364681692940627679435693276395244757060502660607414791850696879740431186120007264253634056012230438430343490799170057763257146031472640 := by
  rw [show (23040 : ℕ) = 22976 + 64 from rfl, blk_add, pc358]; decide +kernel
def pc360 : blk 10 15 53 peS pea peb P0p 0 23104 = 4149578885471318163683209964018288339987577738893226456606530991555793590629568176837725796163683510518040214687935141473284211222262563694899035470330433958922696499430778894024704 := by
  rw [show (23104 : ℕ) = 23040 + 64 from rfl, blk_add, pc359]; decide +kernel
def pc361 : blk 10 15 53 peS pea peb P0p 0 23168 = 4149578885471318163683209964021561733717252202421771220272434303675893904863891596614948931719952229185383549635439096826561158190891071377567632510317377118675335235604411756576768 := by
  rw [show (23168 : ℕ) = 23104 + 64 from rfl, blk_add, pc360]; decide +kernel
def pc362 : blk 10 15 53 peS pea peb P0p 0 23232 = 4149578885471318167282344432077862661378098001836803148572015976083266132367430476119933626260081315720931608977925280148406950602392952705999059889364897648585839621927925639544832 := by
  rw [show (23232 : ℕ) = 23168 + 64 from rfl, blk_add, pc361]; decide +kernel
def pc363 : blk 10 15 53 peS pea peb P0p 0 23296 = 4149578885471318170881478900134163589038943801251835076871597648490638359870969355624918320800210402256479668320411463470252743013894834034430487268412418178496344008251439522512896 := by
  rw [show (23296 : ℕ) = 23232 + 64 from rfl, blk_add, pc362]; decide +kernel
def pc364 : blk 10 15 53 peS pea peb P0p 0 23360 = 4149578885471318170881478900137436982768618264780379840537500960610738674105292775402141456356479120923823003267915418823529689982523341717099084308399361338248982744425072385064960 := by
  rw [show (23360 : ℕ) = 23296 + 64 from rfl, blk_add, pc363]; decide +kernel
def pc365 : blk 10 15 53 peS pea peb P0p 0 23424 = 4149578885471318170881482332555907397964379478939578380061202388510342141698593847639721433441053132842431191027971394746658163585508138291677188702849661891135243105249939133825024 := by
  rw [show (23424 : ℕ) = 23360 + 64 from rfl, blk_add, pc364]; decide +kernel
def pc366 : blk 10 15 53 peS pea peb P0p 0 23488 = 4149578885471318174480616800612208325625225278354610308360784060917714369202132727144706127981182219377979250370457578068503955997010019620108616081897182421045747491573453016793088 := by
  rw [show (23488 : ℕ) = 23424 + 64 from rfl, blk_add, pc365]; decide +kernel
def pc367 : blk 10 15 53 peS pea peb P0p 0 23552 = 4149582842757741751351444434360466737790836558518182807261343581945833225647746084906871246967693597089813025801429478090180914056949096730444464794043914751892302173992975389949952 := by
  rw [show (23552 : ℕ) = 23488 + 64 from rfl, blk_add, pc366]; decide +kernel
def pc368 : blk 10 15 53 peS pea peb P0p 0 23616 = 4149582842757741751351444434360466740912605948765434965043026424484217359968651538399610230620260729892877200055944438334296088306295135298255859261740679026080777935625789024239616 := by
  rw [show (23616 : ℕ) = 23552 + 64 from rfl, blk_add, pc367]; decide +kernel
def pc369 : blk 10 15 53 peS pea peb P0p 0 23680 = 4149582842757741751351444434363740131520513999180981583438173041369285739957882221174894315963539309866136581554470097343547273840266231356786941444530778858450485013144847809249280 := by
  rw [show (23680 : ℕ) = 23616 + 64 from rfl, blk_add, pc368]; decide +kernel
def pc370 : blk 10 15 53 peS pea peb P0p 0 23744 = 4149582842757741754950575470004844037715273047965359735879956597997154814102443448219522168975363103150419788084404260095541539617411823793308861469114941995227367774817127806009344 := by
  rw [show (23744 : ℕ) = 23680 + 64 from rfl, blk_add, pc369]; decide +kernel
def pc371 : blk 10 15 53 peS pea peb P0p 0 23808 = 4149582842757741754950578902423314452911034262124558275403658025896758281695744520457102146059937115069027975844460236018670013220396620367886965863565242548113628135641994554769408 := by
  rw [show (23808 : ℕ) = 23744 + 64 from rfl, blk_add, pc370]; decide +kernel
def pc372 : blk 10 15 53 peS pea peb P0p 0 23872 = 4149582842757741754950578902426587843518942312540104893798804642781826661684975203232386231403215695042287357342985895027921198754367716426418048046355342380483335213161053339779072 := by
  rw [show (23872 : ℕ) = 23808 + 64 from rfl, blk_add, pc371]; decide +kernel
def pc373 : blk 10 15 53 peS pea peb P0p 0 23936 = 4149582842757741754950582334848331652444357150288070629287989791307443900383784143120808782578842403343208389791174030841651747521392185582517628641293819189971174261500361505243136 := by
  rw [show (23936 : ℕ) = 23872 + 64 from rfl, blk_add, pc372]; decide +kernel
def pc374 : blk 10 15 53 peS pea peb P0p 0 24000 = 4149582842757741754950585767266802067640118364447269168811691219207047367977085215358388759663416415261816577551230006764780221124376982157095733035744119742857434622325228254003200 := by
  rw [show (24000 : ℕ) = 23936 + 64 from rfl, blk_add, pc373]; decide +kernel
def pc375 : blk 10 15 53 peS pea peb P0p 0 24064 = 4149586800044165328222282365380503364192050210388343204614810173595828093201531869269427170697026869753580463525722754213382901139950135538665558079431395179236033691728555869732864 := by
  rw [show (24064 : ℕ) = 24000 + 64 from rfl, blk_add, pc374]; decide +kernel
def pc376 : blk 10 15 53 peS pea peb P0p 0 24128 = 4149586800044165331821413401018333879778913117294190528767119982737348158959176547847361185817968591261609644089585487637508123692763362939066896146224802408621511451700492582780928 := by
  rw [show (24128 : ℕ) = 24064 + 64 from rfl, blk_add, pc375]; decide +kernel
def pc377 : blk 10 15 53 peS pea peb P0p 0 24192 = 4149586800044165331821416833436804291852916849743152700614811437497286863833886300900792426702371978574159013127580732997903565356040851968244106297977682612297598126711261198548992 := by
  rw [show (24192 : ℕ) = 24128 + 64 from rfl, blk_add, pc376]; decide +kernel
def pc378 : blk 10 15 53 peS pea peb P0p 0 24256 = 4149586800047939315841028021011585545973355494379327647265522680162310799662631851685186249349780033743479560430280970020113292616285106266843340579919229535058317489534825614278656 := by
  rw [show (24256 : ℕ) = 24192 + 64 from rfl, blk_add, pc377]; decide +kernel
def pc379 : blk 10 15 53 peS pea peb P0p 0 24320 = 4149590757334362889112724619125286842525287340320401683068641634551091524887078505596224660383390488235243446404773717468715972631858259648413165623606504971436916558938153230008320 := by
  rw [show (24320 : ℕ) = 24256 + 64 from rfl, blk_add, pc378]; decide +kernel
def pc380 : blk 10 15 53 peS pea peb P0p 0 24384 = 4149590757334362889112728051543757254599291072769363854916333089311030229761788258649655901267793875547792815442768962829111414295135748677590375775359385175113003233948921845776384 := by
  rw [show (24384 : ℕ) = 24320 + 64 from rfl, blk_add, pc379]; decide +kernel
def pc381 : blk 10 15 53 peS pea peb P0p 0 24448 = 4149594714620786462384424649660731944880867610896443309090189042230457554565241362393746572379637512333844411378476304387023439979798470561945056405035413889920423018026214933659648 := by
  rw [show (24448 : ℕ) = 24384 + 64 from rfl, blk_add, pc380]; decide +kernel
def pc382 : blk 10 15 53 peS pea peb P0p 0 24512 = 4149598671907210035656121247774433241432799456837517344893307996619238279789688016304784983413247966825608297352969051835626119995371623943514881448722689326299022087429542549389312 := by
  rw [show (24512 : ℕ) = 24448 + 64 from rfl, blk_add, pc381]; decide +kernel
def pc383 : blk 10 15 53 peS pea peb P0p 0 24576 = 8299137984510518389025192657234077440875046908848496612560075415046088263635046868944342721974393304320682216367326183634712657155134942219481636508385522802689916703726591201509376 := by
  rw [show (24576 : ℕ) = 24512 + 64 from rfl, blk_add, pc382]; decide +kernel
def pc384 : blk 10 15 53 peS pea peb P0p 0 24640 = 8299137984510518389025192657234077440875049885982750625071001562349440463710859585435142655413970298429662437172862847534802069969823569163155516118885443749495460806704830758256640 := by
  rw [show (24640 : ℕ) = 24576 + 64 from rfl, blk_add, pc383]; decide +kernel
def pc385 : blk 10 15 53 peS pea peb P0p 0 24704 = 8299137984510518389025192657234077440875052863117004637581927709652792663786672301925942588853547292538642657978399511434891482784512196106829395729385364696301004909683070315003904 := by
  rw [show (24704 : ℕ) = 24640 + 64 from rfl, blk_add, pc384]; decide +kernel
def pc386 : blk 10 15 53 peS pea peb P0p 0 24768 = 8299137984510518389025192657234077440875055840251258650092853856956144863862485018416742522293124286647622878783936175334980895599200823050503275339885285643106549012661309871751168 := by
  rw [show (24768 : ℕ) = 24704 + 64 from rfl, blk_add, pc385]; decide +kernel
def pc387 : blk 10 15 53 peS pea peb P0p 0 24832 = 8299137984510518389025192657234077440875058817385512662603780004259497063938297734907542455732701280756603099589472839235070308413889449994177154950385206589912093115639549428498432 := by
  rw [show (24832 : ℕ) = 24768 + 64 from rfl, blk_add, pc386]; decide +kernel
def pc388 : blk 10 15 53 peS pea peb P0p 0 24896 = 8299137984510518389025192657234077440875061794519766675114706151562849264014110451398342389172278274865583320395009503135159721228578076937851034560885127536717637218617788985245696 := by
  rw [show (24896 : ℕ) = 24832 + 64 from rfl, blk_add, pc387]; decide +kernel
def pc389 : blk 10 15 53 peS pea peb P0p 0 24960 = 8299137984510518389025192657234077440875064771654020687625632298866201464089923167889142322611855268974563541200546167035249134043266703881524914171385048483523181321596028541992960 := by
  rw [show (24960 : ℕ) = 24896 + 64 from rfl, blk_add, pc388]; decide +kernel
def pc390 : blk 10 15 53 peS pea peb P0p 0 25024 = 8299137984510518389025192657234077443996843093304034623002061863499952769937330039199671620277241915865652850181978693060657037787562846528072929253581235735884415056069318120833024 := by
  rw [show (25024 : ℕ) = 24960 + 64 from rfl, blk_add, pc389]; decide +kernel
def pc391 : blk 10 15 53 peS pea peb P0p 0 25088 = 8299137984510518389025192657237350834604760075122343018991955202480388321453062139792746019633340009926937366407421917851200952816484046665340632050870758546426880106428852850393088 := by
  rw [show (25088 : ℕ) = 25024 + 64 from rfl, blk_add, pc390]; decide +kernel
def pc392 : blk 10 15 53 peS pea peb P0p 0 25152 = 8299137984510518389025192657237350834604763052256597031502881349783740521528874856283545953072917004035917587212958581751290365631172673609014511661370679493232424209407092407140352 := by
  rw [show (25152 : ℕ) = 25088 + 64 from rfl, blk_add, pc391]; decide +kernel
def pc393 : blk 10 15 53 peS pea peb P0p 0 25216 = 8299137984510518389025192657240624228334455378590665350358278106094575178816201111696349716654824750879311191614297668667152771589701389449156349930356468609330578891261677158793216 := by
  rw [show (25216 : ℕ) = 25152 + 64 from rfl, blk_add, pc392]; decide +kernel
def pc394 : blk 10 15 53 peS pea peb P0p 0 25280 = 8299137984510518389025192657240624228334458355724919362869204253397927378892013828187149650094401744988291412419834332567242184404390016392830229540856389556136122994239916715540480 := by
  rw [show (25280 : ℕ) = 25216 + 64 from rfl, blk_add, pc393]; decide +kernel
def pc395 : blk 10 15 53 peS pea peb P0p 0 25344 = 8299137984510518389025192657243897622064150682058987681724601009708762036179340083599953413676309491831685016821173419483104590362918732232972067809842178672234277676094501467193344 := by
  rw [show (25344 : ℕ) = 25280 + 64 from rfl, blk_add, pc394]; decide +kernel
def pc396 : blk 10 15 53 peS pea peb P0p 0 25408 = 8299137984510518389025192657243897622064153659193241694235527157012114236255152800090753347115886485940665237626710083383194003177607359176645947420342099619039821779072741023940608 := by
  rw [show (25408 : ℕ) = 25344 + 64 from rfl, blk_add, pc395]; decide +kernel
def pc397 : blk 10 15 53 peS pea peb P0p 0 25472 = 8299137984510518389025192657247171015793845985527310013090923913322948893542479055503557110697794232784058842028049170299056409136136075016787785689327888735137976460927325775593472 := by
  rw [show (25472 : ℕ) = 25408 + 64 from rfl, blk_add, pc396]; decide +kernel
def pc398 : blk 10 15 53 peS pea peb P0p 0 25536 = 8299137984510518389025192657250444406401762967345618409080817252303384445058211156096631510053892326845343358253492395089600324165057275154055488486617411545680441511286860505153536 := by
  rw [show (25536 : ℕ) = 25472 + 64 from rfl, blk_add, pc397]; decide +kernel
def pc399 : blk 10 15 53 peS pea peb P0p 0 25600 = 8299137984510518389025196089682008399637863409096168129395169353663358340077602681249646276875820037043684658023143208166299875539461938262075458955171735016409452428616076047155200 := by
  rw [show (25600 : ℕ) = 25536 + 64 from rfl, blk_add, pc398]; decide +kernel
def pc400 : blk 10 15 53 peS pea peb P0p 0 25664 = 8299137984510518389025196089682008399637866386230422141906095500966710540153415397740446210315397031152664878828679872066389288354150565205749338565671655963214996531594315603902464 := by
  rw [show (25664 : ℕ) = 25600 + 64 from rfl, blk_add, pc399]; decide +kernel
def pc401 : blk 10 15 53 peS pea peb P0p 0 25728 = 8299137984510518389025196089682008399637869363364676154417021648270062740229228114231246143754974025261645099634216535966478701168839192149423218176171576910020540634572555160649728 := by
  rw [show (25728 : ℕ) = 25664 + 64 from rfl, blk_add, pc400]; decide +kernel
def pc402 : blk 10 15 53 peS pea peb P0p 0 25792 = 8299137984510518389025196089682008402759647685014690089793451212903814046076634985541775441420360672152734408615649061991886604913135334795971233258367764162381774369045844739489792 := by
  rw [show (25792 : ℕ) = 25728 + 64 from rfl, blk_add, pc401]; decide +kernel
def pc403 : blk 10 15 53 peS pea peb P0p 0 25856 = 8299137984510518389025196089685281793367564666832998485783344551884249597592367086134849840776458766214018924841092286782430519942056534933238936055657286972924239419405379469049856 := by
  rw [show (25856 : ℕ) = 25792 + 64 from rfl, blk_add, pc402]; decide +kernel
def pc404 : blk 10 15 53 peS pea peb P0p 0 25920 = 8299137984510518389025196089688555187097239130361543249449247864004349911826690505912072976332727484881362259788596242135707466910685042615907533095644230132676878155579012331601920 := by
  rw [show (25920 : ℕ) = 25856 + 64 from rfl, blk_add, pc403]; decide +kernel
def pc405 : blk 10 15 53 peS pea peb P0p 0 25984 = 8299137984510518389025196089691828580826913593890088013115151176124450226061013925689296111888996203548705594736100197488984413879313550298576130135631173292429516891752645194153984 := by
  rw [show (25984 : ℕ) = 25920 + 64 from rfl, blk_add, pc404]; decide +kernel
def pc406 : blk 10 15 53 peS pea peb P0p 0 26048 = 8299137984510518392624327125336205880751317334860471583927671731282965899784581602566976224979053179127276511227248954350288025325548711237882905746204089707635220368098890663067648 := by
  rw [show (26048 : ℕ) = 25984 + 64 from rfl, blk_add, pc405]; decide +kernel
def pc407 : blk 10 15 53 peS pea peb P0p 0 26112 = 8299137984510518392624330557757949689676723241205675541822110157713215966956889124637608462141860373340172408948519524382725844597623076315245865726643143538950301443597722883981312 := by
  rw [show (26112 : ℕ) = 26048 + 64 from rfl, blk_add, pc406]; decide +kernel
def pc408 : blk 10 15 53 peS pea peb P0p 0 26176 = 8299137984510518392624330557757949689676726218339929554333036305016568167032701841128408395581437367449152629754056188282815257412311703258919745337143064485755845546575962440728576 := by
  rw [show (26176 : ℕ) = 26112 + 64 from rfl, blk_add, pc407]; decide +kernel
def pc409 : blk 10 15 53 peS pea peb P0p 0 26240 = 8299137984510518392624330557761223083406418544673997873188433061327402824320028096541212159163345114292546234155395275198677663370840419099061583606128853601854000228430547192381440 := by
  rw [show (26240 : ℕ) = 26176 + 64 from rfl, blk_add, pc408]; decide +kernel
def pc410 : blk 10 15 53 peS pea peb P0p 0 26304 = 8299137984510518392624330557764496474014335526492306269178326400307838375835760197134286558519443208353830750380838499989221578399761619236329286403418376412396465278790081921941504 := by
  rw [show (26304 : ℕ) = 26240 + 64 from rfl, blk_add, pc409]; decide +kernel
def pc411 : blk 10 15 53 peS pea peb P0p 0 26368 = 8299137984510518392624333990186240282939750364240272004667511548833455614534569137022709109695069916654751782829026635802952127166786088392428866998356853221884304327129390087405568 := by
  rw [show (26368 : ℕ) = 26304 + 64 from rfl, blk_add, pc410]; decide +kernel
def pc412 : blk 10 15 53 peS pea peb P0p 0 26432 = 8299137984510518392624333990189513676669424827768816768333414860953555928768892556799932245251338635322095117776530591156229074135414596075097464038343796381636943063303022949957632 := by
  rw [show (26432 : ℕ) = 26368 + 64 from rfl, blk_add, pc411]; decide +kernel
def pc413 : blk 10 15 53 peS pea peb P0p 0 26496 = 8299137984510518396223468458252361391789560011555859533374470530422221355430444335971021459947934086446218597041445962696693557885095614409098602589368823468405088878974467777232896 := by
  rw [show (26496 : ℕ) = 26432 + 64 from rfl, blk_add, pc412]; decide +kernel
def pc414 : blk 10 15 53 peS pea peb P0p 0 26560 = 8299137984510518396223471890674105200714965917901063491268908956852471422602751858041653697110741280659114494762716532729131377157169979486461562569807877299720169954473299998146560 := by
  rw [show (26560 : ℕ) = 26496 + 64 from rfl, blk_add, pc413]; decide +kernel
def pc415 : blk 10 15 53 peS pea peb P0p 0 26624 = 8299141941796941976693433992459024178163507210215572507759968401323894851369545590730738446664308086591664175328762558610244993324634379571162722462072574652234970767991924141850624 := by
  rw [show (26624 : ℕ) = 26560 + 64 from rfl, blk_add, pc414]; decide +kernel
def pc416 : blk 10 15 53 peS pea peb P0p 0 26688 = 8299141941796941976693433992459024178163510187349826520270894548627247051445358307221538380103885080700644396134299222510334406139323006514836602072572495599040514870970163698597888 := by
  rw [show (26688 : ℕ) = 26624 + 64 from rfl, blk_add, pc415]; decide +kernel
def pc417 : blk 10 15 53 peS pea peb P0p 0 26752 = 8299141941796941976693433992462297571893184650878371283936797860747347365679681726998761515660153799367987731081803177863611353107951514197505199112559438758793153607143796561149952 := by
  rw [show (26752 : ℕ) = 26688 + 64 from rfl, blk_add, pc416]; decide +kernel
def pc418 : blk 10 15 53 peS pea peb P0p 0 26816 = 8299141941796941976693433992462297571893187628012625296447724008050699565755494443489561449099730793476967951887339841763700765922640141141179078723059359705598697710122036117897216 := by
  rw [show (26816 : ℕ) = 26752 + 64 from rfl, blk_add, pc417]; decide +kernel
def pc419 : blk 10 15 53 peS pea peb P0p 0 26880 = 8299141941796941976693433992465570965622862091541170060113627320170799879989817863266784584655999512144311286834843797116977712891268648823847675763046302865351336446295668980449280 := by
  rw [show (26880 : ℕ) = 26816 + 64 from rfl, blk_add, pc418]; decide +kernel
def pc420 : blk 10 15 53 peS pea peb P0p 0 26944 = 8299141941796941976693433992465570965622865068675424072624553467474152080065630579757584518095576506253291507640380461017067125705957275767521555373546223812156880549273908537196544 := by
  rw [show (26944 : ℕ) = 26880 + 64 from rfl, blk_add, pc419]; decide +kernel
def pc421 : blk 10 15 53 peS pea peb P0p 0 27008 = 8299141941796941976693433992468844359352539532203968836290456779594252394299953999534807653651845224920634842587884416370344072674585783450190152413533166971909519285447541399748608 := by
  rw [show (27008 : ℕ) = 26944 + 64 from rfl, blk_add, pc420]; decide +kernel
def pc422 : blk 10 15 53 peS pea peb P0p 0 27072 = 8299141941796941976693433992472117749960456514022277232280350118574687945815686100127882053007943318981919358813327641160887987703506983587457855210822689782451984335807076129308672 := by
  rw [show (27072 : ℕ) = 27008 + 64 from rfl, blk_add, pc421]; decide +kernel
def pc423 : blk 10 15 53 peS pea peb P0p 0 27136 = 8299141941796941976693437424890588165156217728181475771804051546474291413408987172365462030092517330900527546573383617084016461306491780162035959605272990335338244696631942878068736 := by
  rw [show (27136 : ℕ) = 27072 + 64 from rfl, blk_add, pc422]; decide +kernel
def pc424 : blk 10 15 53 peS pea peb P0p 0 27200 = 8299141941796941976693437424893861558885892191710020535469954858594391727643310592142685165648786049567870881520887572437293408275120287844704556645259933495090883432805575740620800 := by
  rw [show (27200 : ℕ) = 27136 + 64 from rfl, blk_add, pc423]; decide +kernel
def pc425 : blk 10 15 53 peS pea peb P0p 0 27264 = 8299141941796941980292571892950162486546737991125052463769536531001763955146849471647669860188915136103418940863373755759139200686622169173135984024307454025001387819129089623588864 := by
  rw [show (27264 : ℕ) = 27200 + 64 from rfl, blk_add, pc424]; decide +kernel
def pc426 : blk 10 15 53 peS pea peb P0p 0 27328 = 8299141941796941980292571892953435880276412454653597227435439843121864269381172891424892995745183854770762275810877711112416147655250676855804581064294397184754026555302722486140928 := by
  rw [show (27328 : ℕ) = 27264 + 64 from rfl, blk_add, pc425]; decide +kernel
def pc427 : blk 10 15 53 peS pea peb P0p 0 27392 = 8299141941796941983891706361009736807937258254068629155735021515529236496884711770929877690285312941306310335153363894434261940066752558184236008443341917714664530941626236369108992 := by
  rw [show (27392 : ℕ) = 27328 + 64 from rfl, blk_add, pc426]; decide +kernel
def pc428 : blk 10 15 53 peS pea peb P0p 0 27456 = 8299141941796941983891706361013010201666932717597173919400924827649336811119035190707100825841581659973653670100867849787538887035381065866904605483328860874417169677799869231661056 := by
  rw [show (27456 : ℕ) = 27392 + 64 from rfl, blk_add, pc427]; decide +kernel
def pc429 : blk 10 15 53 peS pea peb P0p 0 27520 = 8299141941796941987490840829069311129327778517012205847700506500056709038622574070212085520381710746509201729443354033109384679446882947195336032862376381404327674064123383114629120 := by
  rw [show (27520 : ℕ) = 27456 + 64 from rfl, blk_add, pc428]; decide +kernel
def pc430 : blk 10 15 53 peS pea peb P0p 0 27584 = 8299141941796941987490844261487781544523539731171404387224207927956312506215875142449665497466284758427809917203410009032513153049867743769914137256826681957213934424948249863389184 := by
  rw [show (27584 : ℕ) = 27520 + 64 from rfl, blk_add, pc429]; decide +kernel
def pc431 : blk 10 15 53 peS pea peb P0p 0 27648 = 8299145899083365564361671895236039956689151011334976886124767448984431362661488500211830616452796136139643692634381909054190111109806820880249985968973414288060489107367772236546048 := by
  rw [show (27648 : ℕ) = 27584 + 64 from rfl, blk_add, pc430]; decide +kernel
def pc432 : blk 10 15 53 peS pea peb P0p 0 27712 = 8299145899083365564361671895236039956689153988469230898635693596287783562737301216702630549892373130248623913439918572954279523924495447823923865579473335234866033210346011793293312 := by
  rw [show (27712 : ℕ) = 27648 + 64 from rfl, blk_add, pc431]; decide +kernel
def pc433 : blk 10 15 53 peS pea peb P0p 0 27776 = 8299145899083365564361671895239313350418828451997775662301596908407883876971624636479853685448641848915967248387422528307556470893123955506592462619460278394618671946519644655845376 := by
  rw [show (27776 : ℕ) = 27712 + 64 from rfl, blk_add, pc432]; decide +kernel
def pc434 : blk 10 15 53 peS pea peb P0p 0 27840 = 8299145899083365564361671895242586741026745433816084058291490247388319428487356737072928084804739942977251764612865753098100385922045155643860165416749801205161136996879179385405440 := by
  rw [show (27840 : ℕ) = 27776 + 64 from rfl, blk_add, pc433]; decide +kernel
def pc435 : blk 10 15 53 peS pea peb P0p 0 27904 = 8299145899083365564361675327661057156222506647975282597815191675287922896080657809310508061889313954895859952372921729021228859525029952218438269811200101758047397357704046134165504 := by
  rw [show (27904 : ℕ) = 27840 + 64 from rfl, blk_add, pc434]; decide +kernel
def pc436 : blk 10 15 53 peS pea peb P0p 0 27968 = 8299145899083365564361675327664330549952181111503827361481094987408023210314981229087731197445582673563203287320425684374505806493658459901106866851187044917800036093877678996717568 := by
  rw [show (27968 : ℕ) = 27904 + 64 from rfl, blk_add, pc435]; decide +kernel
def pc437 : blk 10 15 53 peS pea peb P0p 0 28032 = 8299145899083365567960809795720631477613026910918859289780676659815395437818520108592715891985711760098751346662911867696351598905160341229538294230234565447710540480201192879685632 := by
  rw [show (28032 : ℕ) = 27968 + 64 from rfl, blk_add, pc436]; decide +kernel
def pc438 : blk 10 15 53 peS pea peb P0p 0 28096 = 8299145899083365567960813228142375286538432817264063247675115086245645504990827630663348129148518954311647244384182437728789418177234706306901254210673619279025621555700025100599296 := by
  rw [show (28096 : ℕ) = 28032 + 64 from rfl, blk_add, pc437]; decide +kernel
def pc439 : blk 10 15 53 peS pea peb P0p 0 28160 = 8299149856369789141232509826256076583090364663205137283478234040634426230215274284574386540182129408803411130358675185177392098192807859688471079254360894715404220625103352716328960 := by
  rw [show (28160 : ℕ) = 28096 + 64 from rfl, blk_add, pc438]; decide +kernel
def pc440 : blk 10 15 53 peS pea peb P0p 0 28224 = 8299149856369789141232509826259349976820039126733682047144137352754526544449597704351609675738398127470754465306179140530669045161436367371139676294347837875156859361276985578881024 := by
  rw [show (28224 : ℕ) = 28160 + 64 from rfl, blk_add, pc439]; decide +kernel
def pc441 : blk 10 15 53 peS pea peb P0p 0 28288 = 8299149856369789144831644294315650904480884926148713975443719025161898771953136583856594370278527214006302524648665323852514837572938248699571103673395358405067363747600499461849088 := by
  rw [show (28288 : ℕ) = 28224 + 64 from rfl, blk_add, pc440]; decide +kernel
def pc442 : blk 10 15 53 peS pea peb P0p 0 28352 = 8299149856369789144831647726737394713406290832493917933338157451592148839125444105927226607441334408219198422369935893884952656845012613776934063653834412236382444823099331682762752 := by
  rw [show (28352 : ℕ) = 28288 + 64 from rfl, blk_add, pc441]; decide +kernel
def pc443 : blk 10 15 53 peS pea peb P0p 0 28416 = 8299153813656212718103344324851096009958222678434991969141276405980929564349890759838265018474944862710962308344428641333555336860585767158503888697521687672761043892502659298492416 := by
  rw [show (28416 : ℕ) = 28352 + 64 from rfl, blk_add, pc442]; decide +kernel
def pc444 : blk 10 15 53 peS pea peb P0p 0 28480 = 8299153813656212721702478792904123543889414854261256701475374357762288020747921771692407138924021252864197522998782664764799054108047975905413839876081031946069969591311731764756480 := by
  rw [show (28480 : ℕ) = 28416 + 64 from rfl, blk_add, pc443]; decide +kernel
def pc445 : blk 10 15 53 peS pea peb P0p 0 28544 = 8299157770946410275394652110536305166900939545423473755629622882408720454297575096882854678064910675989733896933489465913765668972363502257151471822662333775298783637215109913247744 := by
  rw [show (28544 : ℕ) = 28480 + 64 from rfl, blk_add, pc444]; decide +kernel
def pc446 : blk 10 15 53 peS pea peb P0p 0 28608 = 8299161728232833848666348708650006460331113909654311423756731863657836416803430431609744352898350505875438964185921482799635317048229348093320402623652188862467209020804339395985408 := by
  rw [show (28608 : ℕ) = 28544 + 64 from rfl, blk_add, pc445]; decide +kernel
def pc447 : blk 10 15 53 peS pea peb P0p 0 28672 = 12448701040836142202035420118109650659773361361665290691423499282084686400648789284249302091459495843370512883200278614598721854207992666369287157683315022338858103637101388048105472 := by
  rw [show (28672 : ℕ) = 28608 + 64 from rfl, blk_add, pc446]; decide +kernel
def pc448 : blk 10 15 53 peS pea peb P0p 0 28736 = 12448701040836142202035420118109650659773364338799544703934425429388038600724602000740102024899072837479493104005815278498811267022681293312961037293814943285663647740079627604852736 := by
  rw [show (28736 : ℕ) = 28672 + 64 from rfl, blk_add, pc447]; decide +kernel
def pc449 : blk 10 15 53 peS pea peb P0p 0 28800 = 12448701040836142202035420118109650659773367315933798716445351576691390800800414717230901958338649831588473324811351942398900679837369920256634916904314864232469191843057867161600000 := by
  rw [show (28800 : ℕ) = 28736 + 64 from rfl, blk_add, pc448]; decide +kernel
def pc450 : blk 10 15 53 peS pea peb P0p 0 28864 = 12448701040836142202035420118112924053503041779462343480111254888811491115034738137008125093894918550255816659758855897752177626805998427939303513944301807392221830579231500024152064 := by
  rw [show (28864 : ℕ) = 28800 + 64 from rfl, blk_add, pc449]; decide +kernel
def pc451 : blk 10 15 53 peS pea peb P0p 0 28928 = 12448701040836142202035420118116197447232716242990888243777158200931591429269061556785348229451187268923159994706359853105454573774626935621972110984288750551974469315405132886704128 := by
  rw [show (28928 : ℕ) = 28864 + 64 from rfl, blk_add, pc450]; decide +kernel
def pc452 : blk 10 15 53 peS pea peb P0p 0 28992 = 12448701040836142202035420118116197450354494564640902179153587765565342735116468428095877527116573915814249303687792379130862477518923078268520126066484937804335703049878422465544192 := by
  rw [show (28992 : ℕ) = 28928 + 64 from rfl, blk_add, pc451]; decide +kernel
def pc453 : blk 10 15 53 peS pea peb P0p 0 29056 = 12448701040836142202035420118119470840962411546459210575143481104545778286632200528688951926472672009875533819913235603921406392547844278405787828863774460614878168100237957195104256 := by
  rw [show (29056 : ℕ) = 28992 + 64 from rfl, blk_add, pc452]; decide +kernel
def pc454 : blk 10 15 53 peS pea peb P0p 0 29120 = 12448701040836142205634551153763848140886815287429594145956001659704293960355768205566632039562728985454104736404384360782710003994079439345094604474347377030083871576584202664017920 := by
  rw [show (29120 : ℕ) = 29056 + 64 from rfl, blk_add, pc453]; decide +kernel
def pc455 : blk 10 15 53 peS pea peb P0p 0 29184 = 12448701040836142205634554586185591949812221193774798103850440086134544027528075727637264276725536179667000634125654930815147823266153804422457564454786430861398952652083034884931584 := by
  rw [show (29184 : ℕ) = 29120 + 64 from rfl, blk_add, pc454]; decide +kernel
def pc456 : blk 10 15 53 peS pea peb P0p 0 29248 = 12448701040836142205634554586185591949812224170909052116361366233437896227603888444128064210165113173775980854931191594715237236080842431366131444065286351808204496755061274441678848 := by
  rw [show (29248 : ℕ) = 29184 + 64 from rfl, blk_add, pc455]; decide +kernel
def pc457 : blk 10 15 53 peS pea peb P0p 0 29312 = 12448701040836142205634554586188865343541916497243120435216762989748730884891214699540867973747020920619374459332530681631099642039371147206273282334272140924302651436915859193331712 := by
  rw [show (29312 : ℕ) = 29248 + 64 from rfl, blk_add, pc456]; decide +kernel
def pc458 : blk 10 15 53 peS pea peb P0p 0 29376 = 12448701040836142205634554586192138737271590960771665198882666301868831199125538119318091109303289639286717794280034636984376589007999654888941879374259084084055290173089492055883776 := by
  rw [show (29376 : ℕ) = 29312 + 64 from rfl, blk_add, pc457]; decide +kernel
def pc459 : blk 10 15 53 peS pea peb P0p 0 29440 = 12448701040836142209233689054254986452391726144558707963923721971337496625787089898489180323999885090410841273544950008524841072757680673222943017925284111170823435988760936883159040 := by
  rw [show (29440 : ℕ) = 29376 + 64 from rfl, blk_add, pc458]; decide +kernel
def pc460 : blk 10 15 53 peS pea peb P0p 0 29504 = 12448701040836142209233689054258259842999643126377016359913615310317932177302821999082254723355983184472125789770393233315384987786601873360210720722573633981365901039120471612719104 := by
  rw [show (29504 : ℕ) = 29440 + 64 from rfl, blk_add, pc459]; decide +kernel
def pc461 : blk 10 15 53 peS pea peb P0p 0 29568 = 12448701040836142209233692486680003651925057964124982095402800458843549416001630938970677274531609892773046822218581369129115536553626342516310301317512110790853740087459779778183168 := by
  rw [show (29568 : ℕ) = 29504 + 64 from rfl, blk_add, pc460]; decide +kernel
def pc462 : blk 10 15 53 peS pea peb P0p 0 29632 = 12448701040836142209233695919101747460850463870470186053297238885273799483173938461041309511694417086985942719939851939161553355825700707593673261297951164622168821162958611999096832 := by
  rw [show (29632 : ℕ) = 29568 + 64 from rfl, blk_add, pc461]; decide +kernel
def pc463 : blk 10 15 53 peS pea peb P0p 0 29696 = 12448704998122565789703658020886666438299005162784695069788298329745222911940732193730394261247983892918492400505897965042666971993165107678374421190215861974683621976477236142800896 := by
  rw [show (29696 : ℕ) = 29632 + 64 from rfl, blk_add, pc462]; decide +kernel
def pc464 : blk 10 15 53 peS pea peb P0p 0 29760 = 12448704998122565789703658020886666441420774553031947227569981172283607046261637647223133244900551025721556574760412925286782146242511146246185815657912626248872097738110049777090560 := by
  rw [show (29760 : ℕ) = 29696 + 64 from rfl, blk_add, pc463]; decide +kernel
def pc465 : blk 10 15 53 peS pea peb P0p 0 29824 = 12448704998122565789703658020889939832028682603447493845965127789168675426250868329998417330243829605694815956258938584296033331776482242304716897840702726081241804815629108562100224 := by
  rw [show (29824 : ℕ) = 29760 + 64 from rfl, blk_add, pc464]; decide +kernel
def pc466 : blk 10 15 53 peS pea peb P0p 0 29888 = 12448704998122565793302789056531043738223441652231871998406911345796544500395429557043045183255653398979099162788872747048027597553627834741238817865286889218018687577301388558860288 := by
  rw [show (29888 : ℕ) = 29824 + 64 from rfl, blk_add, pc465]; decide +kernel
def pc467 : blk 10 15 53 peS pea peb P0p 0 29952 = 12448704998122565793302792488949514153419202866391070537930612773696147967988730629280625160340227410897707350548928722971156071156612631315816922259737189770904947938126255307620352 := by
  rw [show (29952 : ℕ) = 29888 + 64 from rfl, blk_add, pc466]; decide +kernel
def pc468 : blk 10 15 53 peS pea peb P0p 0 30016 = 12448704998122565796901923524590618059613961915175448690372396330324017042133291856325253013352051204181990557078862885723150336933758223752338842284321352907681830699798535304380416 := by
  rw [show (30016 : ℕ) = 29952 + 64 from rfl, blk_add, pc467]; decide +kernel
def pc469 : blk 10 15 53 peS pea peb P0p 0 30080 = 12448704998122565796901926957009088474809723129334647229896097758223620509726592928562832990436625216100598744838918861646278810536743020326916946678771653460568091060623402053140480 := by
  rw [show (30080 : ℕ) = 30016 + 64 from rfl, blk_add, pc468]; decide +kernel
def pc470 : blk 10 15 53 peS pea peb P0p 0 30144 = 12448704998126339780921538144580596338322265632092291348257335253402295437168421930880532975193151199493665266175547669340619494572654909589395599002922444475937405421746623185158144 := by
  rw [show (30144 : ℕ) = 30080 + 64 from rfl, blk_add, pc469]; decide +kernel
def pc471 : blk 10 15 53 peS pea peb P0p 0 30208 = 12448708955412763354193234742694297631752439996323129016384444234651411399674277265607422650026591029379370333427979686226489142648520755425564529803912299563105830805335852667895808 := by
  rw [show (30208 : ℕ) = 30144 + 64 from rfl, blk_add, pc470]; decide +kernel
def pc472 : blk 10 15 53 peS pea peb P0p 0 30272 = 12448708955412763354193234742697571022360348046738675634779590851536479779663507948382706735369869609352629714926505345235740328182491851484095611986702399395475537882854911452905472 := by
  rw [show (30272 : ℕ) = 30208 + 64 from rfl, blk_add, pc471]; decide +kernel
def pc473 : blk 10 15 53 peS pea peb P0p 0 30336 = 12448708955412763354193238175116041437556118192300635951898039001531450418783310438438077026467263135359263037413478886940161531280426752137410336995652122926534556216520254146215936 := by
  rw [show (30336 : ℕ) = 30272 + 64 from rfl, blk_add, pc472]; decide +kernel
def pc474 : blk 10 15 53 peS pea peb P0p 0 30400 = 12448708955412763354193241607534511852751879406459834491421740429431053886376611510675657003551837147277871225173534862863290004883411548711988441390102423479420816577345120894976000 := by
  rw [show (30400 : ℕ) = 30336 + 64 from rfl, blk_add, pc473]; decide +kernel
def pc475 : blk 10 15 53 peS pea peb P0p 0 30464 = 12448712912699186927464938205651486543033455944586913945595596382350481211180064614419747674663680784063922821109242204421202030568074270596343122019778452194228236361422413982859264 := by
  rw [show (30464 : ℕ) = 30400 + 64 from rfl, blk_add, pc474]; decide +kernel
def pc476 : blk 10 15 53 peS pea peb P0p 0 30528 = 12448712912699186927464941638069956958229217158746112485119297810250084678773365686657327651748254795982531008869298180344330504171059067170921226414228752747114496722247280731619328 := by
  rw [show (30528 : ℕ) = 30464 + 64 from rfl, blk_add, pc475]; decide +kernel
def pc477 : blk 10 15 53 peS pea peb P0p 0 30592 = 12448716869985610500736638236186931648510793696873191939293153763169512003576818790401418322860098432768582604805005521902242529855721789055275907043904781461921916506324573819502592 := by
  rw [show (30592 : ℕ) = 30528 + 64 from rfl, blk_add, pc476]; decide +kernel
def pc478 : blk 10 15 53 peS pea peb P0p 0 30656 = 12448720827272034074008334834300632941940968061104029607420262744418627966082674125128307997693538262654287672057437538788112177931587634891444837844894636549090341889913803302240256 := by
  rw [show (30656 : ℕ) = 30592 + 64 from rfl, blk_add, pc477]; decide +kernel
def pc479 : blk 10 15 53 peS pea peb P0p 0 30720 = 16598260139875342427377406243760277141383215513115008875087030162845477949928032977767865736254683600149361591071794670587198715091350953167411592904557470025481236506210851954360320 := by
  rw [show (30720 : ℕ) = 30656 + 64 from rfl, blk_add, pc478]; decide +kernel
def pc480 : blk 10 15 53 peS pea peb P0p 0 30784 = 16598260139875342427377406243760277141383218490249262887597956310148830150003845694258665669694260594258341811877331334487288127906039580111085472515057390972286780609189091511107584 := by
  rw [show (30784 : ℕ) = 30720 + 64 from rfl, blk_add, pc479]; decide +kernel
def pc481 : blk 10 15 53 peS pea peb P0p 0 30848 = 16598260139875342427377406243763550535112892953777807651263859622268930464238169114035888805250529312925685146824835289840565074874668087793754069555044334132039419345362724373659648 := by
  rw [show (30848 : ℕ) = 30784 + 64 from rfl, blk_add, pc480]; decide +kernel
def pc482 : blk 10 15 53 peS pea peb P0p 0 30912 = 16598260139875342427377406243766823928842567417306352414929762934389030778472492533813111940806798031593028481772339245193842021843296595476422666595031277291792058081536357236211712 := by
  rw [show (30912 : ℕ) = 30848 + 64 from rfl, blk_add, pc481]; decide +kernel
def pc483 : blk 10 15 53 peS pea peb P0p 0 30976 = 16598260139875342430976540711819851462773759593132617147263860886170389234870523545667254061255874421746263696426693268625085739090758804223332617773590621565100983780345429702475776 := by
  rw [show (30976 : ℕ) = 30912 + 64 from rfl, blk_add, pc482]; decide +kernel
def pc484 : blk 10 15 53 peS pea peb P0p 0 31040 = 16598260139875342430976540711823124853381676574950925543253754225150824786386255646260328460611972515807548212652136493415629654119680004360600320570880144375643448830704964432035840 := by
  rw [show (31040 : ℕ) = 30976 + 64 from rfl, blk_add, pc483]; decide +kernel
def pc485 : blk 10 15 53 peS pea peb P0p 0 31104 = 16598260139875342430976544144244868662307082481296129501148192651581074853558563168330960697774779710020444110373407063448067473391754369437963280551319198206958529906203796652949504 := by
  rw [show (31104 : ℕ) = 31040 + 64 from rfl, blk_add, pc484]; decide +kernel
def pc486 : blk 10 15 53 peS pea peb P0p 0 31168 = 16598260139875342430976547576666612471232488387641333459042631078011324920730870690401592934937586904233340008094677633480505292663828734515326240531758252038273610981702628873863168 := by
  rw [show (31168 : ℕ) = 31104 + 64 from rfl, blk_add, pc485]; decide +kernel
def pc487 : blk 10 15 53 peS pea peb P0p 0 31232 = 16598264097161766004248244174780313764662662751872171127169740059260440883236726025128482609771026734119045075347109650366374940739694580351495171332748107125442036365291858356600832 := by
  rw [show (31232 : ℕ) = 31168 + 64 from rfl, blk_add, pc486]; decide +kernel
def pc488 : blk 10 15 53 peS pea peb P0p 0 31296 = 16598264097161766004248244174783587158392337215400715890835643371380541197471049444905705745327295452786388410294613605719651887708323088034163768372735050285194675101465491219152896 := by
  rw [show (31296 : ℕ) = 31232 + 64 from rfl, blk_add, pc487]; decide +kernel
def pc489 : blk 10 15 53 peS pea peb P0p 0 31360 = 16598264097161766007847378642839888086053183014815747819135225043787913424974588324410690439867424539321936469637099789041497680119824969362595195751782570815105179487789005102120960 := by
  rw [show (31360 : ℕ) = 31296 + 64 from rfl, blk_add, pc488]; decide +kernel
def pc490 : blk 10 15 53 peS pea peb P0p 0 31424 = 16598264097161766011446513110896189013714028814230779747434806716195285652478127203915675134407553625857484528979585972363343472531326850691026623130830091345015683874112518985089024 := by
  rw [show (31424 : ℕ) = 31360 + 64 from rfl, blk_add, pc489]; decide +kernel
def pc491 : blk 10 15 53 peS pea peb P0p 0 31488 = 16598268054451963565138686428528370636725553505392996801589055240841718086027780529106122673548443048983020902914292773512310087395642377042764255077411393174244497920015897133580288 := by
  rw [show (31488 : ℕ) = 31424 + 64 from rfl, blk_add, pc490]; decide +kernel
def pc492 : blk 10 15 53 peS pea peb P0p 0 31552 = 16598268054451963565138689860946841051921314719552195341112756668741321553621081601343702650633017060901629090674348749435438560998627173617342359471861693727130758280840763882340352 := by
  rw [show (31552 : ℕ) = 31488 + 64 from rfl, blk_add, pc491]; decide +kernel
def pc493 : blk 10 15 53 peS pea peb P0p 0 31616 = 16598272011738387138410386459060542348473246565493269376915875623130102278845528255254741061666627515393392976648841496884041241014200326998912184515548969163509357350244091498070016 := by
  rw [show (31616 : ℕ) = 31552 + 64 from rfl, blk_add, pc492]; decide +kernel
def pc494 : blk 10 15 53 peS pea peb P0p 0 31680 = 16598275969024810711682083057174243645025178411434343412718994577518883004069974909165779472700237969885156862623334244332643921029773480380482009559236244599887956419647419113799680 := by
  rw [show (31680 : ℕ) = 31616 + 64 from rfl, blk_add, pc493]; decide +kernel
def pc495 : blk 10 15 53 peS pea peb P0p 0 31744 = 20747815281628119065051154466633887844467425863445322680385761995945732987915333761805337211261383307380230781637691376131730458189536798656448764618899078076278851035944467765919744 := by
  rw [show (31744 : ℕ) = 31680 + 64 from rfl, blk_add, pc494]; decide +kernel
def pc496 : blk 10 15 53 peS pea peb P0p 0 31808 = 20747815281628119065051154466637161235075333913860869298780908612830801367904564444580621296604661887353490163136217035140981643723507894714979846801689177908648558113463526550929408 := by
  rw [show (31808 : ℕ) = 31744 + 64 from rfl, blk_add, pc495]; decide +kernel
def pc497 : blk 10 15 53 peS pea peb P0p 0 31872 = 20747815281628119065051157899055631647149337646309831470628600067590740072779274197634052537489065274666039532174212280501377085386785383744157056953442058112324644788474295166697472 := by
  rw [show (31872 : ℕ) = 31808 + 64 from rfl, blk_add, pc496]; decide +kernel
def pc498 : blk 10 15 53 peS pea peb P0p 0 31936 = 20747815281628119065051161331474102062345098860469030010152301495490343540372575269871632514573639286584647719934268256424505558989770180318735161347892358665210905149299161915457536 := by
  rw [show (31936 : ℕ) = 31872 + 64 from rfl, blk_add, pc497]; decide +kernel
def pc499 : blk 10 15 53 peS pea peb P0p 0 32000 = 20747819238914542634723726893956519630769486955218806903839750951388351113652707114815012306120809920530013470253616819911569309090248182485357100950761923310385485909578151152844800 := by
  rw [show (32000 : ℕ) = 31936 + 64 from rfl, blk_add, pc498]; decide +kernel
def pc500 : blk 10 15 53 peS pea peb P0p 0 32064 = 20747819238914542634723730326374990045965248169378005443363452379287954581246008187052592283205383932448621658013672795834697782693232979059935205345212223863271746270403017901604864 := by
  rw [show (32064 : ℕ) = 32000 + 64 from rfl, blk_add, pc499]; decide +kernel
def pc501 : blk 10 15 53 peS pea peb P0p 0 32128 = 20747823196200966207995426924488691342517180015319079479166571333676735306470454840963630694238994386940385543988165543283300462708806132441505030388899499299650345339806345517334528 := by
  rw [show (32128 : ℕ) = 32064 + 64 from rfl, blk_add, pc500]; decide +kernel
def pc502 : blk 10 15 53 peS pea peb P0p 0 32192 = 20747827153487389781267123522602392635947354379549917147293680314925851268976310175690520369072434216826090611240597560169170110784671978277673961189889354386818770723395575000072192 := by
  rw [show (32192 : ℕ) = 32128 + 64 from rfl, blk_add, pc501]; decide +kernel
def pc503 : blk 10 15 53 peS pea peb P0p 0 32256 = 24897366466086924157814852680583490464820832163232127602857599127826583858813085946045205434759987741187838519953210463301597751272196326617057252997115292944501807483997629402054656 := by
  rw [show (32256 : ℕ) = 32192 + 64 from rfl, blk_add, pc502]; decide +kernel
def pc504 : blk 10 15 53 peS pea peb P0p 0 32320 = 24897366466086924157814856113001960876894835895681089774705290582586522563687795699098636675644391128500387888991205708661993192935473815646234463148868173148177894159008398017822720 := by
  rw [show (32320 : ℕ) = 32256 + 64 from rfl, blk_add, pc503]; decide +kernel
def pc505 : blk 10 15 53 peS pea peb P0p 0 32384 = 24897370423373347727487421675484378448440981472141103036068750011624194899686518863226165203391732387051812458032615002711789974975659125358257296994435158142562648605101485388201984 := by
  rw [show (32384 : ℕ) = 32320 + 64 from rfl, blk_add, pc504]; decide +kernel
def pc506 : blk 10 15 53 peS pea peb P0p 0 32448 = 24897374380659771300759118273598079744992913318082177071871868966012975624910965517137203614425342841543576344007107750160392654991232278739827122038122433578941247674504813003931648 := by
  rw [show (32448 : ℕ) = 32384 + 64 from rfl, blk_add, pc505]; decide +kernel
def pc507 : blk 10 15 53 peS pea peb P0p 0 32512 = 29046913693259305680905978467210461298872177371245448301875447304264816603973464777275398563399165561845663569652804106691626193454144470748757405043468662578618129058417107651264512 := by
  rw [show (32512 : ℕ) = 32448 + 64 from rfl, blk_add, pc506]; decide +kernel
def pc508 : blk 10 15 53 peS pea peb P0p 0 32576 = 29046917650545729250578544029692878867296565465995225195562896760162824177253596622218778354946336195791029319972152670178689943554622472915379344646338227223792709818696096888651776 := by
  rw [show (32576 : ℕ) = 32512 + 64 from rfl, blk_add, pc507]; decide +kernel
def pc509 : blk 10 15 53 peS pea peb P0p 0 32640 = 33196456963145263630725404223305260421175829519158496425566475098414665156316095882356973303920158916093116545617849026709923482017534664924309627651684456223469591202608391535984640 := by
  rw [show (32640 : ℕ) = 32576 + 64 from rfl, blk_add, pc508]; decide +kernel
def pc510 : blk 10 15 53 peS pea peb P0p 0 32704 = 37345996275744798007273133381286358250049307302840706881130393911315397746152871652711658369607712440454864454330461929842351122505059013263692919458910394781152627963210445937967104 := by
  rw [show (32704 : ℕ) = 32640 + 64 from rfl, blk_add, pc509]; decide +kernel
def pc511 : blk 10 15 53 peS pea peb P0p 0 32768 = 4784065733063811035825034205945897979727065707280738014432192448543086874369873580123960043803430256105296052111561815721196641334203244774181475933393029517537696056255824888684993294149725473210368 := by
  rw [show (32768 : ℕ) = 32704 + 64 from rfl, blk_add, pc510]; decide +kernel

def pet_flow (q : ℝ) : randomCluster petA petB q (-q) =
    -q^10 * (q^6 - 15*q^5 + 95*q^4 - 325*q^3 + 624*q^2 - 620*q + 240) := by
  rw [rc_formula petA petB pea peb (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) 53 peS (by decide) P0p (by decide) _ pc511 (by norm_num) q]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

end OMA.W149

end
namespace OMA.W149
open OMA.S_mo_222201

def SP.pw (X : SP) : ℕ → SP
  | 0 => .empty
  | k + 1 => .par X (X.pw k)

def SP.D_par (X Y : SP) (q v : ℝ) : (SP.par X Y).D q v = X.D q v * Y.D q v := rfl
def SP.O_par (X Y : SP) (q v : ℝ) : (SP.par X Y).O q v = X.O q v * Y.O q v := rfl
def SP.D_edge (q v : ℝ) : SP.edge.D q v = 1 + v := rfl
def SP.O_edge (q v : ℝ) : SP.edge.O q v = 1 := rfl
def SP.D_ser (X Y : SP) (q v : ℝ) : (SP.ser X Y).D q v =
    X.D q v * Y.D q v + (q - 1) * X.O q v * Y.O q v := rfl
def SP.O_ser (X Y : SP) (q v : ℝ) : (SP.ser X Y).O q v =
    X.D q v * Y.O q v + X.O q v * Y.D q v + (q - 2) * X.O q v * Y.O q v := rfl

def SP.D_pw (X : SP) (k : ℕ) (q v : ℝ) : (X.pw k).D q v = X.D q v ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [SP.pw, SP.D_par, ih, pow_succ]; ring
def SP.O_pw (X : SP) (k : ℕ) (q v : ℝ) : (X.pw k).O q v = X.O q v ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [SP.pw, SP.O_par, ih, pow_succ]; ring

def SP.cont (N : SP) (v : ℝ) : Continuous (fun q => N.D q v) ∧ Continuous (fun q => N.O q v) := by
  induction N with
  | empty => exact ⟨continuous_const, continuous_const⟩
  | edge => exact ⟨continuous_const, continuous_const⟩
  | par X Y hX hY =>
    exact ⟨hX.1.mul hY.1, hX.2.mul hY.2⟩
  | ser X Y hX hY =>
    refine ⟨?_, ?_⟩
    · show Continuous (fun q => X.D q v * Y.D q v + (q - 1) * X.O q v * Y.O q v)
      exact (hX.1.mul hY.1).add (((continuous_id.sub continuous_const).mul hX.2).mul hY.2)
    · show Continuous (fun q => X.D q v * Y.O q v + X.O q v * Y.D q v
          + (q - 2) * X.O q v * Y.O q v)
      exact ((hX.1.mul hY.2).add (hX.2.mul hY.1)).add
        (((continuous_id.sub continuous_const).mul hX.2).mul hY.2)

def rc_cont_q {n m : ℕ} (a b : Fin m → Fin n) (v : ℝ) :
    Continuous (fun q => randomCluster a b q v) := by
  unfold randomCluster; fun_prop

def rc_cont_v {n m : ℕ} (a b : Fin m → Fin n) (q : ℝ) :
    Continuous (fun v => randomCluster a b q v) := by
  unfold randomCluster; fun_prop

def rc_pos {n m : ℕ} (a b : Fin m → Fin n) {q w : ℝ} (hq : 0 < q) (hw : 0 ≤ w) :
    0 < randomCluster a b q w := by
  unfold randomCluster
  have h0 : (∅ : Finset (Fin m)) ∈ (Finset.univ : Finset (Fin m)).powerset := by simp
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun A => q ^ components a b A * w ^ A.card)
    (fun A _ => by positivity) h0)
  simp only [Finset.card_empty, pow_zero, mul_one]; positivity

def subst_eq {n m : ℕ} (a b : Fin m → Fin n) (N : SP) (q v : ℝ) (hO : N.O q v ≠ 0) :
    subst a b N q v = N.O q v ^ m * randomCluster a b q (N.D q v / N.O q v - 1) := by
  unfold subst randomCluster
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hc : A.card ≤ m := by
    simpa using Finset.card_le_univ A
  have : N.D q v / N.O q v - 1 = (N.D q v - N.O q v) / N.O q v := by field_simp
  rw [this, div_pow]
  have e : N.O q v ^ m = N.O q v ^ (m - A.card) * N.O q v ^ A.card := by
    rw [← pow_add, Nat.sub_add_cancel hc]
  rw [e]; field_simp

def prod_neg (n : ℕ) (q : ℝ) (h1 : (n:ℝ) - 2 < q) (h2 : q < (n:ℝ) - 1) (hn : 1 ≤ n) :
    ∏ i ∈ Finset.range n, (q - i) < 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Finset.prod_range_succ]
  push_cast at h1 h2
  have hpos : 0 < ∏ i ∈ Finset.range k, (q - i) := by
    apply Finset.prod_pos
    intro i hi
    have : (i:ℝ) ≤ (k:ℝ) - 1 := by
      have := Finset.mem_range.mp hi
      have : (i:ℝ) + 1 ≤ k := by exact_mod_cast this
      linarith
    linarith
  exact mul_neg_of_pos_of_neg hpos (by linarith)

/-- K_n negativity near weight -1 -/
def Kn_neg (n : ℕ) (hn : 1 ≤ n) {m : ℕ} (a b : Fin m → Fin n)
    (hK : ∀ q : ℝ, randomCluster a b q (-1) = ∏ i ∈ Finset.range n, (q - i))
    (q : ℝ) (h1 : (n:ℝ) - 2 < q) (h2 : q < (n:ℝ) - 1) :
    ∃ δ > 0, ∀ y : ℝ, 0 < y → y < δ → randomCluster a b q (y - 1) < 0 := by
  have hneg : randomCluster a b q (-1) < 0 := by rw [hK]; exact prod_neg n q h1 h2 hn
  have hc := (rc_cont_v a b q).continuousAt (x := -1)
  have hev : ∀ᶠ w in nhds (-1 : ℝ), randomCluster a b q w < 0 :=
    hc.eventually (gt_mem_nhds hneg)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun y hy hyd => hball ?_⟩
  rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith

/-- integer choice (Thomassen) -/
def ic_side (s r t h β : ℝ) (hb : 0 < -β) (key : s * r - t < h) :
    s * (r * (-β)) + t * β < h * (-β) := by
  have := mul_lt_mul_of_pos_right key hb
  linarith

def int_choice (α1 α2 β1 β2 g1 g2 : ℝ) (ha1 : 0 < α1) (ha2 : 0 < α2) (hb1 : β1 < 0) (hb2 : β2 < 0)
    (hr : α2 * β1 < α1 * β2) :
    ∃ s t : ℕ, (s:ℝ) * α1 + t * β1 < g1 ∧ g2 < (s:ℝ) * α2 + t * β2 := by
  have nb1 : 0 < -β1 := by linarith
  have nb2 : 0 < -β2 := by linarith
  obtain ⟨r1, hr1d⟩ : ∃ r, r = α1 / (-β1) := ⟨_, rfl⟩
  obtain ⟨r2, hr2d⟩ : ∃ r, r = α2 / (-β2) := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ h, h = g1 / (-β1) := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ h, h = g2 / (-β2) := ⟨_, rfl⟩
  have e1 : α1 = r1 * (-β1) := by rw [hr1d, div_mul_cancel₀ _ nb1.ne']
  have e2 : α2 = r2 * (-β2) := by rw [hr2d, div_mul_cancel₀ _ nb2.ne']
  have f1 : g1 = h1 * (-β1) := by rw [hh1, div_mul_cancel₀ _ nb1.ne']
  have f2 : g2 = h2 * (-β2) := by rw [hh2, div_mul_cancel₀ _ nb2.ne']
  have hr12 : r1 < r2 := by
    rw [hr1d, hr2d, div_lt_div_iff₀ nb1 nb2]; linarith [mul_neg α1 β2, mul_neg α2 β1]
  have hr1 : 0 < r1 := hr1d ▸ div_pos ha1 nb1
  obtain ⟨s, hs⟩ := exists_nat_gt ((|h1| + |h2| + 2) / (r2 - r1) + (|h1| + 1) / r1 + 1)
  have p1 : 0 ≤ (|h1| + 1) / r1 := div_nonneg (by positivity) hr1.le
  have p2 : 0 ≤ (|h1| + |h2| + 2) / (r2 - r1) := div_nonneg (by positivity) (by linarith)
  have hsr : |h1| + |h2| + 2 < s * (r2 - r1) :=
    (div_lt_iff₀ (by linarith)).mp (by linarith)
  have hsr1 : |h1| + 1 < s * r1 := (div_lt_iff₀ hr1).mp (by linarith)
  have a1 := le_abs_self h1
  have a2 := le_abs_self h2
  have a3 := neg_abs_le h1
  have hX : 0 < s * r1 - h1 := by linarith
  have ht : s * r1 - h1 < ((⌊s * r1 - h1⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have ht' : ((⌊s * r1 - h1⌋₊ + 1 : ℕ) : ℝ) ≤ s * r1 - h1 + 1 := by
    push_cast; linarith [Nat.floor_le hX.le]
  have hsr2 : s * (r2 - r1) = s * r2 - s * r1 := mul_sub _ _ _
  refine ⟨s, ⌊s * r1 - h1⌋₊ + 1, ?_, ?_⟩
  · rw [e1, f1]; exact ic_side _ _ _ _ _ nb1 (by linarith)
  · rw [e2, f2]
    have := mul_lt_mul_of_pos_right (show h2 < s * r2 - ((⌊s * r1 - h1⌋₊ + 1 : ℕ) : ℝ) by linarith) nb2
    linarith

def ivt_q {n m : ℕ} (a b : Fin m → Fin n) (v q1 q2 : ℝ)
    (h : randomCluster a b q1 v * randomCluster a b q2 v < 0) :
    ∃ q ∈ Set.uIcc q1 q2, randomCluster a b q v = 0 := by
  have hc := (rc_cont_q a b v).continuousOn (s := Set.uIcc q1 q2)
  have := intermediate_value_uIcc hc
  rcases lt_or_gt_of_ne (show randomCluster a b q1 v ≠ 0 by intro h0; simp [h0] at h) with h1 | h1
  · have h2 : 0 < randomCluster a b q2 v := by
      by_contra hh; push_neg at hh; nlinarith
    exact this (Set.mem_uIcc.mpr (Or.inl ⟨h1.le, h2.le⟩))
  · have h2 : randomCluster a b q2 v < 0 := by
      by_contra hh; push_neg at hh; nlinarith
    exact this (Set.mem_uIcc.mpr (Or.inr ⟨h2.le, h1.le⟩))


noncomputable def SP.y (N : SP) (q v : ℝ) : ℝ := N.D q v / N.O q v

def ev_sign {f : ℝ → ℝ} (hf : Continuous f) {q : ℝ} (h : f q ≠ 0) :
    ∀ᶠ x in nhds q, 0 < f x * f q := by
  have hc : ContinuousAt (fun x => f x * f q) q := (hf.mul continuous_const).continuousAt
  exact hc.eventually (lt_mem_nhds (mul_self_pos.mpr h))

def ycont (N : SP) (v q : ℝ) (h : N.O q v ≠ 0) : ContinuousAt (fun x => N.y x v) q :=
  ((N.cont v).1.continuousAt).div ((N.cont v).2.continuousAt) h

def y_par_pw (A B : SP) (s t : ℕ) (q v : ℝ) :
    (SP.par (A.pw s) (B.pw t)).y q v = A.y q v ^ s * B.y q v ^ t := by
  simp only [SP.y, SP.D_par, SP.O_par, SP.D_pw, SP.O_pw, div_pow]
  rw [mul_div_mul_comm]

def O_par_pw (A B : SP) (s t : ℕ) (q v : ℝ) :
    (SP.par (A.pw s) (B.pw t)).O q v = A.O q v ^ s * B.O q v ^ t := by
  simp only [SP.O_par, SP.O_pw]

/-- the auxiliary q-dependent network C = P2 || P2 -/
def P2 : SP := .ser .edge .edge
def C2 : SP := .par P2 P2

def P2_D (q v : ℝ) : P2.D q v = (1 + v) * (1 + v) + (q - 1) := by
  simp [P2, SP.D_ser, SP.D_edge, SP.O_edge]
def P2_O (q v : ℝ) : P2.O q v = q + 2 * v := by
  simp [P2, SP.O_ser, SP.D_edge, SP.O_edge]; ring

/-- exponents: with logs -/
def y_pow_exp (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (s t : ℕ) :
    a ^ s * b ^ t = Real.exp (s * Real.log a + t * Real.log b) := by
  rw [Real.exp_add, ← Real.rpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos ha,
    Real.rpow_def_of_pos hb]; ring_nf


def two_point (a1 a2 b1 b2 L1 L2 U1 U2 : ℝ) (ha1 : 1 < a1) (ha2 : 1 < a2)
    (hb1 : 0 < b1) (hb1' : b1 < 1) (hb2 : 0 < b2) (hb2' : b2 < 1)
    (hL1 : 0 < L1) (hL2 : 0 < L2) (hU1 : 0 < U1) (hU2 : 0 < U2)
    (hlog : Real.log a1 * Real.log b2 ≠ Real.log a2 * Real.log b1) :
    ∃ s t : ℕ, (a1 ^ s * b1 ^ t < L1 ∧ U2 < a2 ^ s * b2 ^ t) ∨
      (a2 ^ s * b2 ^ t < L2 ∧ U1 < a1 ^ s * b1 ^ t) := by
  have la1 : 0 < Real.log a1 := Real.log_pos ha1
  have la2 : 0 < Real.log a2 := Real.log_pos ha2
  have lb1 : Real.log b1 < 0 := Real.log_neg hb1 hb1'
  have lb2 : Real.log b2 < 0 := Real.log_neg hb2 hb2'
  rcases lt_or_gt_of_ne hlog with h | h
  · -- α1 β2 < α2 β1 : orientation small at 2
    obtain ⟨s, t, h1, h2⟩ := int_choice (Real.log a2) (Real.log a1) (Real.log b2) (Real.log b1)
      (Real.log L2) (Real.log U1) la2 la1 lb2 lb1 h
    refine ⟨s, t, Or.inr ⟨?_, ?_⟩⟩
    · rw [y_pow_exp a2 b2 (by linarith) hb2]
      calc Real.exp _ < Real.exp (Real.log L2) := Real.exp_lt_exp.mpr h1
        _ = L2 := Real.exp_log hL2
    · rw [y_pow_exp a1 b1 (by linarith) hb1]
      calc U1 = Real.exp (Real.log U1) := (Real.exp_log hU1).symm
        _ < _ := Real.exp_lt_exp.mpr h2
  · obtain ⟨s, t, h1, h2⟩ := int_choice (Real.log a1) (Real.log a2) (Real.log b1) (Real.log b2)
      (Real.log L1) (Real.log U2) la1 la2 lb1 lb2 h
    refine ⟨s, t, Or.inl ⟨?_, ?_⟩⟩
    · rw [y_pow_exp a1 b1 (by linarith) hb1]
      calc Real.exp _ < Real.exp (Real.log L1) := Real.exp_lt_exp.mpr h1
        _ = L1 := Real.exp_log hL1
    · rw [y_pow_exp a2 b2 (by linarith) hb2]
      calc U2 = Real.exp (Real.log U2) := (Real.exp_log hU2).symm
        _ < _ := Real.exp_lt_exp.mpr h2

/-- closing with K_2 for q < 0 -/
def finish_neg (v qs qb : ℝ) (N : SP) (hs : qs < 0) (hb : qb < 0)
    (hO : 0 < N.O qs v * N.O qb v) (hys : N.y qs v < 1 - qs) (hyb : 1 - qb < N.y qb v) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n), ∃ q ∈ Set.uIcc qs qb, randomCluster a b q v = 0 := by
  obtain ⟨n', m', a', b', h⟩ := realize (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) N
  refine ⟨n', m', a', b', ivt_q a' b' v qs qb ?_⟩
  rw [h, h, subst_K2, subst_K2]
  have hOs : N.O qs v ≠ 0 := by intro h0; rw [h0] at hO; simp at hO
  have hOb : N.O qb v ≠ 0 := by intro h0; rw [h0] at hO; simp at hO
  have es : N.D qs v = N.y qs v * N.O qs v := by unfold SP.y; field_simp
  have eb : N.D qb v = N.y qb v * N.O qb v := by unfold SP.y; field_simp
  rw [es, eb]
  have h1 : 0 < qs * qb := mul_pos_of_neg_of_neg hs hb
  have h2 : (N.y qs v + qs - 1) * (N.y qb v + qb - 1) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have : qs * (N.y qs v * N.O qs v + (qs - 1) * N.O qs v) *
      (qb * (N.y qb v * N.O qb v + (qb - 1) * N.O qb v)) =
      (qs * qb) * (N.O qs v * N.O qb v) * ((N.y qs v + qs - 1) * (N.y qb v + qb - 1)) := by ring
  rw [this]
  exact mul_neg_of_pos_of_neg (mul_pos h1 hO) h2

/-- closing with K_n for q > 0 -/
def finish_pos (n : ℕ) {m : ℕ} (a b : Fin m → Fin n) (v qs qb : ℝ) (N : SP)
    (hO : 0 < N.O qs v * N.O qb v) (hqb : 0 < qb)
    (hs : randomCluster a b qs (N.y qs v - 1) < 0) (hyb : 1 ≤ N.y qb v) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n), ∃ q ∈ Set.uIcc qs qb, randomCluster a b q v = 0 := by
  obtain ⟨n', m', a', b', h⟩ := realize a b N
  refine ⟨n', m', a', b', ivt_q a' b' v qs qb ?_⟩
  have hOs : N.O qs v ≠ 0 := by intro h0; rw [h0] at hO; simp at hO
  have hOb : N.O qb v ≠ 0 := by intro h0; rw [h0] at hO; simp at hO
  rw [h, h, subst_eq a b N qs v hOs, subst_eq a b N qb v hOb]
  have hp : 0 < randomCluster a b qb (N.D qb v / N.O qb v - 1) :=
    rc_pos a b hqb (by unfold SP.y at hyb; linarith)
  have : N.O qs v ^ m * randomCluster a b qs (N.D qs v / N.O qs v - 1) *
      (N.O qb v ^ m * randomCluster a b qb (N.D qb v / N.O qb v - 1)) =
      (N.O qs v * N.O qb v) ^ m * (randomCluster a b qs (N.y qs v - 1) *
        randomCluster a b qb (N.D qb v / N.O qb v - 1)) := by unfold SP.y; ring
  rw [this]
  exact mul_neg_of_pos_of_neg (pow_pos hO m) (mul_neg_of_neg_of_pos hs hp)


def core (v q1 q2 : ℝ) (A B : SP)
    (hsgn : (q1 < 0 ∧ q2 < 0) ∨ ∃ n : ℕ, 2 ≤ n ∧ (n:ℝ) - 2 < q1 ∧ q1 < (n:ℝ) - 1 ∧
      (n:ℝ) - 2 < q2 ∧ q2 < (n:ℝ) - 1)
    (hOA : 0 < A.O q1 v * A.O q2 v) (hOB : 0 < B.O q1 v * B.O q2 v)
    (ha1 : 1 < A.y q1 v) (ha2 : 1 < A.y q2 v)
    (hb1 : 0 < B.y q1 v) (hb1' : B.y q1 v < 1) (hb2 : 0 < B.y q2 v) (hb2' : B.y q2 v < 1)
    (hlog : Real.log (A.y q1 v) * Real.log (B.y q2 v) ≠ Real.log (A.y q2 v) * Real.log (B.y q1 v)) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n), ∃ q ∈ Set.uIcc q1 q2, randomCluster a b q v = 0 := by
  have hON : ∀ s t : ℕ, 0 < (SP.par (A.pw s) (B.pw t)).O q1 v * (SP.par (A.pw s) (B.pw t)).O q2 v := by
    intro s t
    rw [O_par_pw, O_par_pw]
    have : A.O q1 v ^ s * B.O q1 v ^ t * (A.O q2 v ^ s * B.O q2 v ^ t) =
      (A.O q1 v * A.O q2 v) ^ s * (B.O q1 v * B.O q2 v) ^ t := by ring
    rw [this]; exact mul_pos (pow_pos hOA s) (pow_pos hOB t)
  rcases hsgn with ⟨h1, h2⟩ | ⟨n, hn, h1, h1', h2, h2'⟩
  · obtain ⟨s, t, hst⟩ := two_point _ _ _ _ (1 - q1) (1 - q2) (1 - q1) (1 - q2) ha1 ha2 hb1 hb1' hb2 hb2'
      (by linarith) (by linarith) (by linarith) (by linarith) hlog
    rcases hst with ⟨hs, hb⟩ | ⟨hs, hb⟩
    · rw [← y_par_pw] at hs hb
      exact finish_neg v q1 q2 _ h1 h2 (hON s t) hs hb
    · rw [← y_par_pw] at hs hb
      obtain ⟨n', m', a', b', q, hq, hz⟩ :=
        finish_neg v q2 q1 _ h2 h1 (by rw [mul_comm]; exact hON s t) hs hb
      exact ⟨n', m', a', b', q, Set.uIcc_comm q1 q2 ▸ hq, hz⟩
  · obtain ⟨m, a, b, hK⟩ := Kn_chrom n
    obtain ⟨δ1, hδ1, hK1⟩ := Kn_neg n (by omega) a b hK q1 h1 h1'
    obtain ⟨δ2, hδ2, hK2⟩ := Kn_neg n (by omega) a b hK q2 h2 h2'
    have hq1 : 0 < q1 := by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                            linarith
    have hq2 : 0 < q2 := by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                            linarith
    have ypos : ∀ s t : ℕ, ∀ q, 1 < A.y q v → 0 < B.y q v →
        0 < (SP.par (A.pw s) (B.pw t)).y q v := by
      intro s t q ha hb; rw [y_par_pw]; positivity
    obtain ⟨s, t, hst⟩ := two_point _ _ _ _ δ1 δ2 1 1 ha1 ha2 hb1 hb1' hb2 hb2'
      hδ1 hδ2 one_pos one_pos hlog
    rcases hst with ⟨hs, hb⟩ | ⟨hs, hb⟩
    · rw [← y_par_pw] at hs hb
      exact finish_pos n a b v q1 q2 _ (hON s t) hq2
        (hK1 _ (ypos s t q1 ha1 hb1) hs) hb.le
    · rw [← y_par_pw] at hs hb
      obtain ⟨n', m', a', b', q, hq, hz⟩ :=
        finish_pos n a b v q2 q1 _ (by rw [mul_comm]; exact hON s t) hq1
          (hK2 _ (ypos s t q2 ha2 hb2) hs) hb.le
      exact ⟨n', m', a', b', q, Set.uIcc_comm q1 q2 ▸ hq, hz⟩


def y_par (X Y : SP) (q v : ℝ) : (SP.par X Y).y q v = X.y q v * Y.y q v := by
  simp only [SP.y, SP.D_par, SP.O_par]; rw [mul_div_mul_comm]
def y_pw (X : SP) (j : ℕ) (q v : ℝ) : (X.pw j).y q v = X.y q v ^ j := by
  simp only [SP.y, SP.D_pw, SP.O_pw, div_pow]
def y_dip (k : ℕ) (q q' v : ℝ) : (SP.edge.pw k).y q v = (SP.edge.pw k).y q' v := by
  simp only [SP.y, SP.D_pw, SP.O_pw, SP.D_edge, SP.O_edge]
def O_dip (k : ℕ) (q v : ℝ) : (SP.edge.pw k).O q v = 1 := by
  simp [SP.O_pw, SP.O_edge]
def C2_O (q v : ℝ) : C2.O q v = (q + 2 * v) ^ 2 := by
  simp only [C2, SP.O_par, P2_O]; ring
def C2_y (q v : ℝ) : C2.y q v = ((q + v * (v + 2)) / (q + 2 * v)) ^ 2 := by
  rw [C2, y_par]; simp only [SP.y, P2_D, P2_O]; ring

/-- c differs at two distinct points where the Moebius map keeps its sign -/
def C2_ne (v q1 q2 : ℝ) (hv : v ≠ 0) (hne : q1 ≠ q2)
    (h6 : 0 < (q1 + 2 * v) * (q2 + 2 * v)) (h7 : 0 < (q1 + v * (v + 2)) * (q2 + v * (v + 2))) :
    C2.y q1 v ≠ C2.y q2 v := by
  rw [C2_y, C2_y]
  intro h
  have d1 : q1 + 2 * v ≠ 0 := by intro h0; rw [h0] at h6; simp at h6
  have d2 : q2 + 2 * v ≠ 0 := by intro h0; rw [h0] at h6; simp at h6
  have hpos : 0 < (q1 + v * (v + 2)) / (q1 + 2 * v) * ((q2 + v * (v + 2)) / (q2 + 2 * v)) := by
    rw [div_mul_div_comm]; exact div_pos h7 h6
  have e : (q1 + v * (v + 2)) / (q1 + 2 * v) = (q2 + v * (v + 2)) / (q2 + 2 * v) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h' | h'
    · exact h'
    · rw [h'] at hpos; nlinarith [sq_nonneg ((q2 + v * (v + 2)) / (q2 + 2 * v))]
  rw [div_eq_div_iff d1 d2] at e
  have : (q1 - q2) * v ^ 2 = 0 := by linear_combination -e
  rcases mul_eq_zero.mp this with h0 | h0
  · exact hne (by linarith)
  · exact hv (pow_eq_zero_iff (by norm_num) |>.mp h0)


def Good (q v : ℝ) : Prop :=
  v ≠ 0 ∧ q + 2 * v ≠ 0 ∧ q + v * (v + 2) ≠ 0 ∧ (q < 0 ∨ (0 < q ∧ ∀ k : ℕ, q ≠ k)) ∧
  ∃ (A B : SP) (k : ℕ), (A = SP.edge.pw k ∨ B = SP.edge.pw k) ∧ A.O q v ≠ 0 ∧ B.O q v ≠ 0 ∧
    1 < A.y q v ∧ 0 < B.y q v ∧ B.y q v < 1

def jt_Opw (v q1 q2 : ℝ) (X : SP) (j : ℕ) (hOC : 0 < C2.O q1 v * C2.O q2 v)
    (hX : 0 < X.O q1 v * X.O q2 v) :
    0 < (SP.par (X.pw j) C2).O q1 v * (SP.par (X.pw j) C2).O q2 v := by
  simp only [SP.O_par, SP.O_pw]
  have : X.O q1 v ^ j * C2.O q1 v * (X.O q2 v ^ j * C2.O q2 v) =
    (X.O q1 v * X.O q2 v) ^ j * (C2.O q1 v * C2.O q2 v) := by ring
  rw [this]; exact mul_pos (pow_pos hX j) hOC

def jt_ylog (v : ℝ) (X : SP) (j : ℕ) (q : ℝ) (hX : 0 < X.y q v) (hC : 0 < C2.y q v) :
    Real.log ((SP.par (X.pw j) C2).y q v) = j * Real.log (X.y q v) + Real.log (C2.y q v) := by
  rw [y_par, y_pw, Real.log_mul (pow_pos hX j).ne' hC.ne', Real.log_pow]

def jt_ypos (v : ℝ) (X : SP) (j : ℕ) (q : ℝ) (hX : 0 < X.y q v) (hC : 0 < C2.y q v) :
    0 < (SP.par (X.pw j) C2).y q v := by
  rw [y_par, y_pw]; exact mul_pos (pow_pos hX j) hC

/-- choose j with j*L + c1 and j*L + c2 both of the sign of L, and distinct-log at the end -/
def jt_choose (L c1 c2 : ℝ) (hL : L ≠ 0) :
    ∃ j : ℕ, 0 < L * (j * L + c1) ∧ 0 < L * (j * L + c2) := by
  have hL2 : 0 < L * L := mul_self_pos.mpr hL
  obtain ⟨j, hj⟩ := exists_nat_gt ((|L * c1| + |L * c2| + 1) / (L * L))
  have hjj := (div_lt_iff₀ hL2).mp hj
  have a1 := neg_abs_le (L * c1)
  have a2 := neg_abs_le (L * c2)
  have e1 : L * (j * L + c1) = j * (L * L) + L * c1 := by ring
  have e2 : L * (j * L + c2) = j * (L * L) + L * c2 := by ring
  have a3 := abs_nonneg (L * c1)
  have a4 := abs_nonneg (L * c2)
  exact ⟨j, by rw [e1]; linarith, by rw [e2]; linarith⟩

def jtrick (v q1 q2 : ℝ) (A B : SP) (k : ℕ) (hk : A = SP.edge.pw k ∨ B = SP.edge.pw k)
    (hOA : 0 < A.O q1 v * A.O q2 v) (hOB : 0 < B.O q1 v * B.O q2 v)
    (ha1 : 1 < A.y q1 v) (ha2 : 1 < A.y q2 v)
    (hb1 : 0 < B.y q1 v) (hb1' : B.y q1 v < 1) (hb2 : 0 < B.y q2 v) (hb2' : B.y q2 v < 1)
    (hc1 : 0 < C2.y q1 v) (hc2 : 0 < C2.y q2 v) (hc : C2.y q1 v ≠ C2.y q2 v)
    (hOC : 0 < C2.O q1 v * C2.O q2 v) :
    ∃ A' B' : SP, 0 < A'.O q1 v * A'.O q2 v ∧ 0 < B'.O q1 v * B'.O q2 v ∧
      1 < A'.y q1 v ∧ 1 < A'.y q2 v ∧ 0 < B'.y q1 v ∧ B'.y q1 v < 1 ∧ 0 < B'.y q2 v ∧
      B'.y q2 v < 1 ∧
      Real.log (A'.y q1 v) * Real.log (B'.y q2 v) ≠ Real.log (A'.y q2 v) * Real.log (B'.y q1 v) := by
  by_cases hl : Real.log (A.y q1 v) * Real.log (B.y q2 v) ≠ Real.log (A.y q2 v) * Real.log (B.y q1 v)
  · exact ⟨A, B, hOA, hOB, ha1, ha2, hb1, hb1', hb2, hb2', hl⟩
  push_neg at hl
  have hlc : Real.log (C2.y q1 v) ≠ Real.log (C2.y q2 v) := fun h =>
    hc (Real.log_injOn_pos hc1 hc2 h)
  have la : 0 < Real.log (A.y q1 v) := Real.log_pos ha1
  have lb : Real.log (B.y q1 v) < 0 := Real.log_neg hb1 hb1'
  rcases hk with hA | hB
  · have ha : A.y q1 v = A.y q2 v := by rw [hA]; exact y_dip k q1 q2 v
    have hb : Real.log (B.y q1 v) = Real.log (B.y q2 v) := by
      rw [ha] at hl la
      exact (mul_left_cancel₀ la.ne' hl).symm
    obtain ⟨j, h1, h2⟩ := jt_choose (Real.log (B.y q1 v)) (Real.log (C2.y q1 v))
      (Real.log (C2.y q2 v)) lb.ne
    have p1 := jt_ypos v B j q1 hb1 hc1
    have p2 := jt_ypos v B j q2 hb2 hc2
    refine ⟨A, SP.par (B.pw j) C2, hOA, jt_Opw v q1 q2 B j hOC hOB, ha1, ha2, p1, ?_, p2, ?_, ?_⟩
    · rw [← Real.log_neg_iff p1, jt_ylog v B j q1 hb1 hc1]
      exact neg_of_mul_pos_right h1 lb.le
    · rw [← Real.log_neg_iff p2, jt_ylog v B j q2 hb2 hc2, ← hb]
      exact neg_of_mul_pos_right h2 lb.le
    · rw [← ha, jt_ylog v B j q1 hb1 hc1, jt_ylog v B j q2 hb2 hc2, ← hb]
      intro h
      exact hlc (add_left_cancel (mul_left_cancel₀ la.ne' h)).symm
  · have hb : B.y q1 v = B.y q2 v := by rw [hB]; exact y_dip k q1 q2 v
    have ha : Real.log (A.y q1 v) = Real.log (A.y q2 v) := by
      rw [hb] at hl; rw [← hb] at hl
      exact mul_right_cancel₀ lb.ne hl
    have a1 : 0 < A.y q1 v := by linarith
    have a2 : 0 < A.y q2 v := by linarith
    obtain ⟨j, h1, h2⟩ := jt_choose (Real.log (A.y q1 v)) (Real.log (C2.y q1 v))
      (Real.log (C2.y q2 v)) la.ne'
    have p1 := jt_ypos v A j q1 a1 hc1
    have p2 := jt_ypos v A j q2 a2 hc2
    refine ⟨SP.par (A.pw j) C2, B, jt_Opw v q1 q2 A j hOC hOA, hOB, ?_, ?_, hb1, hb1', hb2, hb2', ?_⟩
    · rw [← Real.log_pos_iff p1.le, jt_ylog v A j q1 a1 hc1]
      exact pos_of_mul_pos_right h1 la.le
    · rw [← Real.log_pos_iff p2.le, jt_ylog v A j q2 a2 hc2, ← ha]
      exact pos_of_mul_pos_right h2 la.le
    · rw [← hb, jt_ylog v A j q1 a1 hc1, jt_ylog v A j q2 a2 hc2, ← ha]
      intro h
      exact hlc (add_left_cancel (mul_right_cancel₀ lb.ne h))


def eng_int (q : ℝ) (hq : q < 0 ∨ (0 < q ∧ ∀ k : ℕ, q ≠ k)) :
    ∃ P : ℝ → Prop, P q ∧ (∀ᶠ x in nhds q, P x) ∧ (∀ x y, P x → P y →
      ((x < 0 ∧ y < 0) ∨ ∃ n : ℕ, 2 ≤ n ∧ (n:ℝ) - 2 < x ∧ x < (n:ℝ) - 1 ∧
        (n:ℝ) - 2 < y ∧ y < (n:ℝ) - 1)) ∧ (∀ x, P x → x ≠ 0) := by
  rcases hq with hq | ⟨hq, hnat⟩
  · refine ⟨fun x => x < 0, hq, gt_mem_nhds hq, fun x y hx hy => Or.inl ⟨hx, hy⟩,
      fun x hx => hx.ne⟩
  · have hfl : (⌊q⌋₊ : ℝ) < q := lt_of_le_of_ne (Nat.floor_le hq.le) (hnat _).symm
    have hfl2 : q < (⌊q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one q
    have e : ((⌊q⌋₊ + 2 : ℕ) : ℝ) = ⌊q⌋₊ + 2 := by push_cast; ring
    have h0 := Nat.cast_nonneg (α := ℝ) ⌊q⌋₊
    refine ⟨fun x => ((⌊q⌋₊ + 2 : ℕ) : ℝ) - 2 < x ∧ x < ((⌊q⌋₊ + 2 : ℕ) : ℝ) - 1,
      ⟨by rw [e]; linarith, by rw [e]; linarith⟩,
      (lt_mem_nhds (by rw [e]; linarith)).and (gt_mem_nhds (by rw [e]; linarith)),
      fun x y hx hy => Or.inr ⟨_, Nat.le_add_left 2 _, hx.1, hx.2, hy.1, hy.2⟩, fun x hx => ?_⟩
    have h1 := hx.1
    rw [e] at h1
    exact (by linarith : (0:ℝ) < x).ne'

def engine (q v : ℝ) (hG : Good q v) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' : ℝ),
      |q' - q| < ε ∧ q' ≠ 0 ∧ randomCluster a b q' v = 0 := by
  obtain ⟨hv, h2v, hvv, hq, A, B, k, hk, hOA, hOB, ha, hb, hb'⟩ := hG
  -- interval condition
  obtain ⟨P, hPq, hPev, hPsgn, hP0⟩ := eng_int q hq
  have contA := (A.cont v).2
  have contB := (B.cont v).2
  have e1 := ev_sign contA hOA
  have e2 := ev_sign contB hOB
  have e3 : ∀ᶠ x in nhds q, 1 < A.y x v := (ycont A v q hOA).eventually (lt_mem_nhds ha)
  have e4 : ∀ᶠ x in nhds q, 0 < B.y x v := (ycont B v q hOB).eventually (lt_mem_nhds hb)
  have e5 : ∀ᶠ x in nhds q, B.y x v < 1 := (ycont B v q hOB).eventually (gt_mem_nhds hb')
  have e6 := ev_sign (f := fun x => x + 2 * v) (by fun_prop) h2v
  have e7 := ev_sign (f := fun x => x + v * (v + 2)) (by fun_prop) hvv
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((((((e1.and e2).and e3).and e4).and e5).and e6).and (e7.and hPev))
  set q2 := q + min ρ ε / 2
  have hm : 0 < min ρ ε := lt_min hρ hε
  have hq2 : dist q2 q < ρ := by
    rw [Real.dist_eq]; simp only [q2, add_sub_cancel_left]
    rw [abs_of_pos (by positivity)]; linarith [min_le_left ρ ε]
  obtain ⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7, f8⟩ := hball hq2
  have hne : q ≠ q2 := by simp only [q2]; intro h; linarith
  -- C2 data
  have nz6 : q2 + 2 * v ≠ 0 := by intro h0; rw [h0] at f6; simp at f6
  have nz7 : q2 + v * (v + 2) ≠ 0 := by intro h0; rw [h0] at f7; simp at f7
  have cpos : ∀ x, x + 2 * v ≠ 0 → x + v * (v + 2) ≠ 0 → 0 < C2.y x v := by
    intro x h1 h2; rw [C2_y]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (div_ne_zero h2 h1)))
  have hc1 := cpos q h2v hvv
  have hc2 := cpos q2 nz6 nz7
  have hc : C2.y q v ≠ C2.y q2 v :=
    C2_ne v q q2 hv hne (by rw [mul_comm]; exact f6) (by rw [mul_comm]; exact f7)
  have hOC : 0 < C2.O q v * C2.O q2 v := by
    rw [C2_O, C2_O, ← mul_pow]; exact pow_pos (by rw [mul_comm]; exact f6) 2
  obtain ⟨A', B', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
    jtrick v q q2 A B k hk (by rw [mul_comm]; exact f1) (by rw [mul_comm]; exact f2) ha f3 hb hb'
      f4 f5 hc1 hc2 hc hOC
  obtain ⟨n, m, a, b, q', hq', hz⟩ :=
    core v q q2 A' B' (hPsgn q q2 hPq f8) g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hd : |q' - q| ≤ |q2 - q| := by
    rcases Set.mem_uIcc.mp hq' with ⟨l, r⟩ | ⟨l, r⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hq2' : |q2 - q| < min ρ ε := by
    simp only [q2, add_sub_cancel_left]; rw [abs_of_pos (by positivity)]; linarith
  refine ⟨n, m, a, b, q', by linarith [min_le_right ρ ε], ?_, hz⟩
  have hPq' : P q' := (hball (by rw [Real.dist_eq]; linarith [min_le_left ρ ε])).2.2
  exact hP0 q' hPq'


def T (q v : ℝ) : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' v' : ℝ),
    |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧ randomCluster a b q' v' = 0

def T_of_good {q v : ℝ} (h : Good q v) : T q v := by
  intro ε hε
  obtain ⟨n, m, a, b, q', h1, h2, h3⟩ := engine q v h ε hε
  exact ⟨n, m, a, b, q', v, h1, by simpa using hε, h2, h.1, h3⟩

def T_of_approx {q v : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ q' v', |q' - q| < ε ∧ |v' - v| < ε ∧ T q' v') : T q v := by
  intro ε hε
  obtain ⟨q', v', h1, h2, hT⟩ := h (ε / 2) (by linarith)
  obtain ⟨n, m, a, b, q'', v'', g1, g2, g3, g4, g5⟩ := hT (ε / 2) (by linarith)
  refine ⟨n, m, a, b, q'', v'', ?_, ?_, g3, g4, g5⟩
  · calc |q'' - q| = |(q'' - q') + (q' - q)| := by ring_nf
      _ ≤ |q'' - q'| + |q' - q| := abs_add_le _ _
      _ < ε := by linarith
  · calc |v'' - v| = |(v'' - v') + (v' - v)| := by ring_nf
      _ ≤ |v'' - v'| + |v' - v| := abs_add_le _ _
      _ < ε := by linarith

/-- choose among three candidates one avoiding two bad values -/
def avoid2 (c x1 x2 : ℝ) (d : ℝ) (hd : 0 < d) :
    ∃ t, 0 < t ∧ t < d ∧ c + t ≠ x1 ∧ c + t ≠ x2 := by
  by_cases h1 : c + d / 2 ≠ x1 ∧ c + d / 2 ≠ x2
  · exact ⟨d / 2, by linarith, by linarith, h1.1, h1.2⟩
  by_cases h2 : c + d / 3 ≠ x1 ∧ c + d / 3 ≠ x2
  · exact ⟨d / 3, by linarith, by linarith, h2.1, h2.2⟩
  have q2 : d / 3 < d / 2 := by linarith
  have q4 : d / 4 < d / 3 := by linarith
  refine ⟨d / 4, by linarith, by linarith, fun h => h1 ⟨fun e => ?_, fun e => ?_⟩, fun h => ?_⟩
  · linarith
  · exact h2 ⟨fun e' => by linarith, fun e' => by linarith⟩
  · rcases eq_or_ne (c + d / 2) x1 with e1 | e1
    · exact h2 ⟨fun e' => by linarith, fun e' => by linarith⟩
    · exact h1 ⟨e1, fun e => by linarith⟩

def nonint_shift (q t : ℝ) (hq : 0 < q) (ht0 : 0 < t) (hle : t < (⌊q⌋₊ : ℝ) + 1 - q)
    (k : ℕ) : q + t ≠ k := by
  intro hk
  have hfl := Nat.floor_le hq.le
  have k1 : ⌊q⌋₊ < k := by exact_mod_cast (show (⌊q⌋₊ : ℝ) < k by linarith)
  have k2 : k < ⌊q⌋₊ + 1 := by exact_mod_cast (show (k : ℝ) < ⌊q⌋₊ + 1 by linarith)
  omega

def T_of_pre {q v : ℝ} (hv : v ≠ 0) (hq : q ≠ 0) (A B : SP) (k : ℕ)
    (hk : A = SP.edge.pw k ∨ B = SP.edge.pw k) (hOA : A.O q v ≠ 0) (hOB : B.O q v ≠ 0)
    (ha : 1 < A.y q v) (hb : 0 < B.y q v) (hb' : B.y q v < 1) : T q v := by
  apply T_of_approx
  intro ε hε
  have e1 := ev_sign (A.cont v).2 hOA
  have e2 := ev_sign (B.cont v).2 hOB
  have e3 : ∀ᶠ x in nhds q, 1 < A.y x v := (ycont A v q hOA).eventually (lt_mem_nhds ha)
  have e4 : ∀ᶠ x in nhds q, 0 < B.y x v := (ycont B v q hOB).eventually (lt_mem_nhds hb)
  have e5 : ∀ᶠ x in nhds q, B.y x v < 1 := (ycont B v q hOB).eventually (gt_mem_nhds hb')
  have e6 : ∀ᶠ x in nhds q, 0 < x * q :=
    ev_sign (f := fun x => x) continuous_id hq
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (((((e1.and e2).and e3).and e4).and e5).and e6)
  -- room without integers above q
  set d0 := min (min ρ ε) (if 0 < q then (⌊q⌋₊ : ℝ) + 1 - q else 1)
  have hd0 : 0 < d0 := by
    apply lt_min (lt_min hρ hε)
    split_ifs with h
    · linarith [Nat.lt_floor_add_one q]
    · norm_num
  obtain ⟨t, ht0, htd, ht1, ht2⟩ := avoid2 q (-2 * v) (-(v * (v + 2))) d0 hd0
  have hdist : dist (q + t) q < ρ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]
    linarith [min_le_left (min ρ ε) (if 0 < q then (⌊q⌋₊ : ℝ) + 1 - q else 1), min_le_left ρ ε]
  obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩ := hball hdist
  refine ⟨q + t, v, ?_, by simpa using hε, T_of_good ⟨hv, ?_, ?_, ?_, A, B, k, hk, ?_, ?_, f3, f4, f5⟩⟩
  · rw [add_sub_cancel_left, abs_of_pos ht0]
    linarith [min_le_left (min ρ ε) (if 0 < q then (⌊q⌋₊ : ℝ) + 1 - q else 1), min_le_right ρ ε]
  · intro h; apply ht1; linarith
  · intro h; apply ht2; linarith
  · rcases lt_or_gt_of_ne hq with hq' | hq'
    · left; nlinarith
    · right
      refine ⟨by nlinarith, nonint_shift q t hq' ht0
        (lt_of_lt_of_le htd (by simp only [d0, if_pos hq']; exact min_le_right _ _))⟩
  · intro h; rw [h] at f1; simp at f1
  · intro h; rw [h] at f2; simp at f2



noncomputable def SP.P (N : SP) (q v : ℝ) : ℝ := N.D q v + (q - 1) * N.O q v
noncomputable def SP.M (N : SP) (q v : ℝ) : ℝ := N.D q v - N.O q v

def SP.spw (X : SP) : ℕ → SP
  | 0 => X
  | k + 1 => .ser X (X.spw k)

def P_ser (X Y : SP) (q v : ℝ) : (SP.ser X Y).P q v = X.P q v * Y.P q v := by
  simp only [SP.P, SP.D_ser, SP.O_ser]; ring
def M_ser (X Y : SP) (q v : ℝ) : (SP.ser X Y).M q v = X.M q v * Y.M q v := by
  simp only [SP.M, SP.D_ser, SP.O_ser]; ring
def P_spw (X : SP) (k : ℕ) (q v : ℝ) : (X.spw k).P q v = X.P q v ^ (k + 1) := by
  induction k with
  | zero => simp [SP.spw]
  | succ k ih => rw [SP.spw, P_ser, ih]; ring
def M_spw (X : SP) (k : ℕ) (q v : ℝ) : (X.spw k).M q v = X.M q v ^ (k + 1) := by
  induction k with
  | zero => simp [SP.spw]
  | succ k ih => rw [SP.spw, M_ser, ih]; ring

/-- y and O from P, M -/
def y_PM (N : SP) (q v : ℝ) (hq : q ≠ 0) (h : N.P q v ≠ N.M q v) :
    N.O q v ≠ 0 ∧ N.y q v = 1 + q / (N.P q v / N.M q v - 1) ∨ N.M q v = 0 := by
  by_cases hM : N.M q v = 0
  · exact Or.inr hM
  left
  have hO : N.O q v = (N.P q v - N.M q v) / q := by
    simp only [SP.P, SP.M]; field_simp; ring
  have hO' : N.O q v ≠ 0 := by
    rw [hO]; exact div_ne_zero (sub_ne_zero.mpr h) hq
  refine ⟨hO', ?_⟩
  have hD : N.D q v = N.M q v + N.O q v := by simp only [SP.M]; ring
  unfold SP.y
  rw [hD]
  have hPM : N.P q v / N.M q v - 1 = (N.P q v - N.M q v) / N.M q v := by field_simp
  rw [hPM, hO]
  have : N.P q v - N.M q v ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

def edge_P (q v : ℝ) : SP.edge.P q v = q + v := by simp [SP.P, SP.D_edge, SP.O_edge]; ring
def edge_M (q v : ℝ) : SP.edge.M q v = v := by simp [SP.M, SP.D_edge, SP.O_edge]

/-- generic: a network with x = P/M satisfying x < 1 - q (q>0) or x - 1 > -q... gives y in (0,1) -/
def y_from_x (N : SP) (q v : ℝ) (hq : q ≠ 0) (hM : N.M q v ≠ 0)
    (hx : (0 < q ∧ N.P q v / N.M q v < 1 - q) ∨ (q < 0 ∧ 1 - q < N.P q v / N.M q v)) :
    N.O q v ≠ 0 ∧ 0 < N.y q v ∧ N.y q v < 1 := by
  have hne : N.P q v ≠ N.M q v := by
    intro h; rw [h, div_self hM] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  rcases y_PM N q v hq hne with ⟨hO, hy⟩ | h
  · refine ⟨hO, ?_⟩
    rw [hy]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hX : N.P q v / N.M q v - 1 < -q := by linarith
      have hneg : N.P q v / N.M q v - 1 < 0 := by linarith
      constructor
      · have : -1 < q / (N.P q v / N.M q v - 1) := by
          rw [lt_div_iff_of_neg hneg]; linarith
        linarith
      · have : q / (N.P q v / N.M q v - 1) < 0 := div_neg_of_pos_of_neg h1 hneg
        linarith
    · have hX : -q < N.P q v / N.M q v - 1 := by linarith
      have hpos : 0 < N.P q v / N.M q v - 1 := by linarith
      constructor
      · have : -1 < q / (N.P q v / N.M q v - 1) := by
          rw [lt_div_iff₀ hpos]; linarith
        linarith
      · have : q / (N.P q v / N.M q v - 1) < 0 := div_neg_of_neg_of_pos h1 hpos
        linarith
  · exact absurd h hM


def dip_y (k : ℕ) (q v : ℝ) : (SP.edge.pw k).y q v = (1 + v) ^ k := by
  simp [SP.y, SP.D_pw, SP.O_pw, SP.D_edge, SP.O_edge]

def one_lt_sq_of (v : ℝ) (hv : v < -2) : 1 < (1 + v) ^ 2 := by nlinarith
def sq_lt_one_of (y : ℝ) (h1 : -1 < y) (h2 : y < 0) : y * y < 1 := by nlinarith
def dip2_a (v : ℝ) (h2 : v < -1) : 0 < (1 + v) ^ 2 := by nlinarith
def dip2_b (v : ℝ) (h1 : -2 < v) (h2 : v < -1) : (1 + v) ^ 2 < 1 := by nlinarith

def path_x (k : ℕ) (q v : ℝ) (hv : v ≠ 0) :
    (SP.edge.spw k).P q v / (SP.edge.spw k).M q v = ((q + v) / v) ^ (k + 1) := by
  rw [P_spw, M_spw, edge_P, edge_M, div_pow]

def path_M (k : ℕ) (q v : ℝ) (hv : v ≠ 0) : (SP.edge.spw k).M q v ≠ 0 := by
  rw [M_spw, edge_M]; exact pow_ne_zero _ hv

/-- S1: q<0, v<-2 -/
def T_S1 (q v : ℝ) (hq : q < 0) (hv : v < -2) : T q v := by
  have hρ : 1 < (q + v) / v := by rw [lt_div_iff_of_neg (by linarith)]; linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 - q) hρ
  have hk' : 1 - q < ((q + v) / v) ^ (k + 1) :=
    lt_of_lt_of_le hk (pow_le_pow_right₀ hρ.le (Nat.le_succ k))
  obtain ⟨hO, hb, hb'⟩ := y_from_x (SP.edge.spw k) q v hq.ne (path_M k q v (by linarith))
    (Or.inr ⟨hq, by rw [path_x k q v (by linarith)]; exact hk'⟩)
  refine T_of_pre (by linarith) hq.ne (SP.edge.pw 2) (SP.edge.spw k) 2 (Or.inl rfl)
    (by rw [O_dip]; norm_num) hO ?_ hb hb'
  rw [dip_y]; nlinarith

/-- S2: q<0, 0<v<-q/2 -/
def T_S2 (q v : ℝ) (hq : q < 0) (hv : 0 < v) (hv2 : v < -q / 2) : T q v := by
  have hρ : (q + v) / v < -1 := by rw [div_lt_iff₀ hv]; linarith
  have hρ2 : 1 < ((q + v) / v) ^ 2 := by nlinarith
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 - q) hρ2
  have hj' : 1 - q < ((q + v) / v) ^ (2 * j + 1 + 1) := by
    have : ((q + v) / v) ^ (2 * j + 1 + 1) = (((q + v) / v) ^ 2) ^ (j + 1) := by
      rw [← pow_mul]; ring_nf
    rw [this]; exact lt_of_lt_of_le hj (pow_le_pow_right₀ hρ2.le (Nat.le_succ j))
  obtain ⟨hO, hb, hb'⟩ := y_from_x (SP.edge.spw (2 * j + 1)) q v hq.ne
    (path_M _ q v hv.ne') (Or.inr ⟨hq, by rw [path_x _ q v hv.ne']; exact hj'⟩)
  refine T_of_pre hv.ne' hq.ne (SP.edge.pw 1) (SP.edge.spw (2 * j + 1)) 1 (Or.inl rfl)
    (by rw [O_dip]; norm_num) hO ?_ hb hb'
  rw [dip_y]; linarith

/-- S3: 0<q<1, v<-2 -/
def T_S3 (q v : ℝ) (hq : 0 < q) (hq1 : q < 1) (hv : v < -2) : T q v := by
  have hρ0 : 0 < (q + v) / v := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hρ1 : (q + v) / v < 1 := by rw [div_lt_iff_of_neg (by linarith)]; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by linarith : (0:ℝ) < 1 - q) hρ1
  have hk' : ((q + v) / v) ^ (k + 1) < 1 - q :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ k)) hk
  obtain ⟨hO, hb, hb'⟩ := y_from_x (SP.edge.spw k) q v hq.ne' (path_M k q v (by linarith))
    (Or.inl ⟨hq, by rw [path_x k q v (by linarith)]; exact hk'⟩)
  refine T_of_pre (by linarith) hq.ne' (SP.edge.pw 2) (SP.edge.spw k) 2 (Or.inl rfl)
    (by rw [O_dip]; norm_num) hO ?_ hb hb'
  rw [dip_y]; exact one_lt_sq_of v hv

def s4_y (q X : ℝ) (hq : 1 < q) (hX0 : 0 < X) (hX : X < 1 - q / 2) :
    -1 < 1 + q / (X - 1) ∧ 1 + q / (X - 1) < 0 := by
  have hneg : X - 1 < 0 := by linarith
  have h1 : -2 < q / (X - 1) := by rw [lt_div_iff_of_neg hneg]; linarith
  have h2 : q / (X - 1) < -1 := by rw [div_lt_iff_of_neg hneg]; linarith
  exact ⟨by linarith, by linarith⟩

/-- S4: 1<q<2, v<-2 -/
def T_S4 (q v : ℝ) (hq : 1 < q) (hq2 : q < 2) (hv : v < -2) : T q v := by
  have hρ0 : 0 < (q + v) / v := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hρ1 : (q + v) / v < 1 := by rw [div_lt_iff_of_neg (by linarith)]; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by linarith : (0:ℝ) < 1 - q / 2) hρ1
  have hk' : ((q + v) / v) ^ (k + 1) < 1 - q / 2 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ k)) hk
  have hx := path_x k q v (by linarith)
  have hM := path_M k q v (by linarith)
  have hne : (SP.edge.spw k).P q v ≠ (SP.edge.spw k).M q v := by
    intro h; rw [h, div_self hM] at hx; linarith
  rcases y_PM _ q v (by linarith) hne with ⟨hO, hy⟩ | h
  · rw [hx] at hy
    obtain ⟨y1, y2⟩ := s4_y q _ hq (pow_pos hρ0 _) hk'
    rw [← hy] at y1 y2
    refine T_of_pre (by linarith) (by linarith) (SP.edge.pw 2) (SP.par _ _) 2 (Or.inl rfl)
      (by rw [O_dip]; norm_num) (by rw [SP.O_par]; exact mul_ne_zero hO hO) ?_ ?_ ?_
    · rw [dip_y]; exact one_lt_sq_of v hv
    · rw [y_par]; exact mul_pos_of_neg_of_neg y2 y2
    · rw [y_par]; exact sq_lt_one_of _ y1 y2
  · exact absurd h hM

/-- S5: q>2, -q<v<-2 -/
def T_S5 (q v : ℝ) (hq : 2 < q) (hv : v < -2) (hv2 : -q < v) : T q v := by
  set F := SP.edge.pw 2
  have hFP : F.P q v = (1 + v) ^ 2 + q - 1 := by
    simp [F, SP.P, SP.D_pw, SP.O_pw, SP.D_edge, SP.O_edge]; ring
  have hFM : F.M q v = (1 + v) ^ 2 - 1 := by
    simp [F, SP.M, SP.D_pw, SP.O_pw, SP.D_edge, SP.O_edge]
  have hM0 : 0 < (1 + v) ^ 2 - 1 := by nlinarith
  have hxF : 1 < F.P q v / F.M q v := by
    rw [hFP, hFM, lt_div_iff₀ hM0]; linarith
  have hxe : (q + v) / v < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt ((1 - q) / ((q + v) / v)) hxF
  have hs' : (1 - q) / ((q + v) / v) < (F.P q v / F.M q v) ^ (s + 1) :=
    lt_of_lt_of_le hs (pow_le_pow_right₀ hxF.le (Nat.le_succ s))
  set N := SP.ser SP.edge (F.spw s)
  have hNM : N.M q v ≠ 0 := by
    rw [M_ser, M_spw, edge_M, hFM]; exact mul_ne_zero (by linarith) (pow_ne_zero _ hM0.ne')
  have hNx : N.P q v / N.M q v = (q + v) / v * (F.P q v / F.M q v) ^ (s + 1) := by
    rw [P_ser, M_ser, P_spw, M_spw, edge_P, edge_M, div_pow, mul_div_mul_comm]
  have hlt : N.P q v / N.M q v < 1 - q := by
    rw [hNx]
    have := (div_lt_iff_of_neg hxe).mp hs'
    linarith [mul_comm ((q + v) / v) ((F.P q v / F.M q v) ^ (s + 1))]
  obtain ⟨hO, hb, hb'⟩ := y_from_x N q v (by linarith) hNM (Or.inl ⟨by linarith, hlt⟩)
  refine T_of_pre (by linarith) (by linarith) (SP.edge.pw 2) N 2 (Or.inl rfl)
    (by rw [O_dip]; norm_num) hO ?_ hb hb'
  rw [dip_y]; exact one_lt_sq_of v hv

def P2_y (q v : ℝ) : P2.y q v = (q + v * (v + 2)) / (q + 2 * v) := by
  simp only [SP.y, P2_D, P2_O]; ring_nf

/-- S7/S8: -2<v<0, v≠-1, q+2v>0 -/
def T_S78 (q v : ℝ) (hv : -2 < v) (hv0 : v < 0) (hv1 : v ≠ -1) (hq : 0 < q + 2 * v) : T q v := by
  have hA : 1 < P2.y q v := by
    rw [P2_y, lt_div_iff₀ hq]; nlinarith
  have hAO : P2.O q v ≠ 0 := by rw [P2_O]; linarith
  rcases lt_or_gt_of_ne hv1 with h | h
  · refine T_of_pre hv0.ne (by linarith) P2 (SP.edge.pw 2) 2 (Or.inr rfl) hAO
      (by rw [O_dip]; norm_num) hA ?_ ?_
    · rw [dip_y]; exact dip2_a v h
    · rw [dip_y]; exact dip2_b v hv h
  · refine T_of_pre hv0.ne (by linarith) P2 (SP.edge.pw 1) 1 (Or.inr rfl) hAO
      (by rw [O_dip]; norm_num) hA ?_ ?_
    · rw [dip_y]; linarith
    · rw [dip_y]; linarith

/-- S9 (VI): 2<q, -2<v<-1, q+2v<0 -/
def T_S9 (q v : ℝ) (hq2 : 2 < q) (hv : -2 < v) (hv1 : v < -1) (hq : q + 2 * v < 0) : T q v := by
  have hAO : P2.O q v ≠ 0 := by rw [P2_O]; linarith
  have hy : P2.y q v < -1 := by
    rw [P2_y, div_lt_iff_of_neg hq]; nlinarith
  refine T_of_pre (by linarith) (by linarith) (SP.par P2 P2) (SP.edge.pw 2) 2 (Or.inr rfl)
    (by rw [SP.O_par]; exact mul_ne_zero hAO hAO) (by rw [O_dip]; norm_num) ?_ ?_ ?_
  · rw [y_par]; nlinarith
  · rw [dip_y]; exact dip2_a v hv1
  · rw [dip_y]; exact dip2_b v hv hv1



def ivt_ray {n m : ℕ} (a b : Fin m → Fin n) (lam v1 v2 : ℝ)
    (h : randomCluster a b (lam * v1) v1 * randomCluster a b (lam * v2) v2 < 0) :
    ∃ u ∈ Set.uIcc v1 v2, randomCluster a b (lam * u) u = 0 := by
  have hc : Continuous (fun u => randomCluster a b (lam * u) u) := by
    unfold randomCluster; fun_prop
  have := intermediate_value_uIcc (hc.continuousOn (s := Set.uIcc v1 v2))
  rcases lt_or_gt_of_ne (show randomCluster a b (lam * v1) v1 ≠ 0 by
      intro h0; simp [h0] at h) with h1 | h1
  · have h2 : 0 < randomCluster a b (lam * v2) v2 := by
      by_contra hh; push_neg at hh; nlinarith
    exact this (Set.mem_uIcc.mpr (Or.inl ⟨h1.le, h2.le⟩))
  · have h2 : randomCluster a b (lam * v2) v2 < 0 := by
      by_contra hh; push_neg at hh; nlinarith
    exact this (Set.mem_uIcc.mpr (Or.inr ⟨h2.le, h1.le⟩))

/-- continuity of Z_H near w = -q gives a threshold on x -/
def near_flow {n m : ℕ} (a b : Fin m → Fin n) (q σ : ℝ) (hq : 0 < q)
    (hs : σ * randomCluster a b q (-q) < 0) :
    ∃ δ > 0, δ < 1 / 2 ∧ ∀ x : ℝ, 0 < x → x < δ → σ * randomCluster a b q (q / (x - 1)) < 0 := by
  have hc : Continuous (fun w => σ * randomCluster a b q w) := continuous_const.mul (rc_cont_v a b q)
  obtain ⟨δ', hδ', hb⟩ := Metric.eventually_nhds_iff.mp (hc.continuousAt (x := -q) |>.eventually
    (gt_mem_nhds hs))
  refine ⟨min (1/4) (δ' / (4 * q)), by positivity, by
    have := min_le_left (1/4 : ℝ) (δ' / (4 * q)); linarith, fun x hx hxd => hb ?_⟩
  have hx1 : x < 1 / 4 := lt_of_lt_of_le hxd (min_le_left _ _)
  have hx2 : x < δ' / (4 * q) := lt_of_lt_of_le hxd (min_le_right _ _)
  rw [Real.dist_eq]
  have hneg : x - 1 < 0 := by linarith
  have hne1 : x - 1 ≠ 0 := hneg.ne
  have e : q / (x - 1) - -q = q * x / (x - 1) := by field_simp; ring
  rw [e, abs_div, abs_of_neg hneg, abs_of_pos (by positivity)]
  rw [div_lt_iff₀ (by linarith)]
  have : 4 * q * x < δ' := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hx2
  nlinarith

def O_from_PM (N : SP) (q v : ℝ) (hq : q ≠ 0) : N.O q v = (N.P q v - N.M q v) / q := by
  simp only [SP.P, SP.M]; field_simp; ring

def fd_sign (Os Ob Zs Zb : ℝ) (m : ℕ) (hOO : Os * Ob < 0) (hZs : (-1) ^ m * Zs < 0)
    (hZb : 0 < Zb) : Os ^ m * Zs * (Ob ^ m * Zb) < 0 := by
  have h1 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have e : Os ^ m * Zs * (Ob ^ m * Zb) = (-(Os * Ob)) ^ m * ((-1) ^ m * Zs) * Zb := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
    linear_combination (-(Os ^ m * Ob ^ m * Zs * Zb)) * h1
  rw [e]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos (by linarith) m) hZs) hZb

def fd_OO (Ps Ms Pb Mb qs qb : ℝ) (hM : 0 < Ms * Mb) (hqs : 0 < qs) (hqb : 0 < qb)
    (hxs : Ps / Ms < 1) (hxb : 1 < Pb / Mb) : (Ps - Ms) / qs * ((Pb - Mb) / qb) < 0 := by
  have hMs : Ms ≠ 0 := left_ne_zero_of_mul hM.ne'
  have hMb : Mb ≠ 0 := right_ne_zero_of_mul hM.ne'
  have e1 : Ps - Ms = Ms * (Ps / Ms - 1) := by field_simp
  have e2 : Pb - Mb = Mb * (Pb / Mb - 1) := by field_simp
  have e3 : Ms * (Ps / Ms - 1) * (Mb * (Pb / Mb - 1)) = (Ms * Mb) * ((Ps / Ms - 1) * (Pb / Mb - 1)) := by
    ring
  rw [e1, e2, div_mul_div_comm, e3]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hM (mul_neg_of_neg_of_pos (by linarith) (by linarith))) (mul_pos hqs hqb)

/-- closing with a graph H whose Z(q,-q) has sign -σ, σ = (-1)^m -/
def finish_dual {n m : ℕ} (a b : Fin m → Fin n) (lam vs vb : ℝ) (N : SP)
    (hqs : 0 < lam * vs) (hqb : 0 < lam * vb)
    (hM : 0 < N.M (lam * vs) vs * N.M (lam * vb) vb)
    (δ : ℝ) (hδ : ∀ x : ℝ, 0 < x → x < δ →
      (-1) ^ m * randomCluster a b (lam * vs) ((lam * vs) / (x - 1)) < 0)
    (hxs0 : 0 < N.P (lam * vs) vs / N.M (lam * vs) vs)
    (hxs : N.P (lam * vs) vs / N.M (lam * vs) vs < δ) (hδ1 : δ < 1)
    (hxb : 1 < N.P (lam * vb) vb / N.M (lam * vb) vb) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n), ∃ u ∈ Set.uIcc vs vb, randomCluster a b (lam * u) u = 0 := by
  obtain ⟨n', m', a', b', h⟩ := realize a b N
  refine ⟨n', m', a', b', ivt_ray a' b' lam vs vb ?_⟩
  set qs := lam * vs
  set qb := lam * vb
  have hMs : N.M qs vs ≠ 0 := by intro h0; rw [h0] at hM; simp at hM
  have hMb : N.M qb vb ≠ 0 := by intro h0; rw [h0] at hM; simp at hM
  have hns : N.P qs vs ≠ N.M qs vs := by
    intro e; rw [e, div_self hMs] at hxs; linarith
  have hnb : N.P qb vb ≠ N.M qb vb := by
    intro e; rw [e, div_self hMb] at hxb; linarith
  obtain ⟨hOs, hys⟩ := (y_PM N qs vs hqs.ne' hns).resolve_right hMs
  obtain ⟨hOb, hyb⟩ := (y_PM N qb vb hqb.ne' hnb).resolve_right hMb
  rw [h, h, subst_eq a b N qs vs hOs, subst_eq a b N qb vb hOb]
  have es : N.D qs vs / N.O qs vs - 1 = qs / (N.P qs vs / N.M qs vs - 1) := by
    have := hys; unfold SP.y at this; linarith
  have eb : N.D qb vb / N.O qb vb - 1 = qb / (N.P qb vb / N.M qb vb - 1) := by
    have := hyb; unfold SP.y at this; linarith
  rw [es, eb]
  refine fd_sign _ _ _ _ m ?_ (hδ _ hxs0 hxs) (rc_pos a b hqb (div_nonneg hqb.le (by linarith)))
  rw [O_from_PM N qs vs hqs.ne', O_from_PM N qb vb hqb.ne']
  exact fd_OO _ _ _ _ _ _ hM hqs hqb (by linarith) hxb


def pow_aux (A B C D : ℝ) (s t : ℕ) :
    A ^ (s + 1) * B ^ (t + 1) * (C ^ (s + 1) * D ^ (t + 1)) = (A * C) ^ (s + 1) * (B * D) ^ (t + 1) := by
  ring

def F2 : SP := SP.edge.pw 2

def F2_P (q u : ℝ) : F2.P q u = (1 + u) ^ 2 + q - 1 := by
  simp [F2, SP.P, SP.D_pw, SP.O_pw, SP.D_edge, SP.O_edge]; ring

def F2_M (q u : ℝ) : F2.M q u = u * (u + 2) := by
  simp [F2, SP.M, SP.D_pw, SP.O_pw, SP.D_edge, SP.O_edge]; ring

def iv_xF (lam u : ℝ) (hu : u < -2) :
    F2.P (lam * u) u / F2.M (lam * u) u = 1 + lam / (u + 2) := by
  rw [F2_P, F2_M]
  have h1 : u ≠ 0 := by linarith
  have h2 : u + 2 ≠ 0 := by linarith
  field_simp; ring

def iv_xE (lam u : ℝ) (hu : u < 0) : SP.edge.P (lam * u) u / SP.edge.M (lam * u) u = 1 + lam := by
  have : u ≠ 0 := hu.ne
  rw [edge_P, edge_M]; field_simp; ring

def NIV (s t : ℕ) : SP := SP.ser (F2.spw s) (SP.edge.spw t)

def iv_xN (lam u : ℝ) (s t : ℕ) (hu : u < -2) :
    (NIV s t).P (lam * u) u / (NIV s t).M (lam * u) u =
      (1 + lam / (u + 2)) * (1 + lam) * ((1 + lam / (u + 2)) ^ s * (1 + lam) ^ t) := by
  rw [NIV, P_ser, M_ser, P_spw, M_spw, P_spw, M_spw, mul_div_mul_comm, ← div_pow, ← div_pow,
    iv_xF lam u hu, iv_xE lam u (by linarith)]
  ring

def iv_MN (q1 q2 u w : ℝ) (s t : ℕ) (hu : u < -2) (hw : w < -2) :
    0 < (NIV s t).M q1 u * (NIV s t).M q2 w := by
  rw [NIV, M_ser, M_ser, M_spw, M_spw, M_spw, M_spw, F2_M, F2_M, edge_M, edge_M, pow_aux]
  have h1 : 0 < u * w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have h2 : 0 < u * (u + 2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have h3 : 0 < w * (w + 2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  exact mul_pos (pow_pos (mul_pos h2 h3) _) (pow_pos h1 _)

def iv_pos (lam u : ℝ) (s t : ℕ) (hl0 : lam < 0) (hl1 : -1 < lam) (hu : u < -2) :
    0 < (NIV s t).P (lam * u) u / (NIV s t).M (lam * u) u := by
  rw [iv_xN lam u s t hu]
  have h1 : 0 < 1 + lam / (u + 2) := by
    have := div_pos_of_neg_of_neg hl0 (by linarith : u + 2 < 0); linarith
  have h2 : 0 < 1 + lam := by linarith
  positivity

def iv_log (lam v v2 : ℝ) (hl0 : lam < 0) (hl1 : -1 < lam) (hv : v < -2) (hv2 : v2 < v) :
    Real.log (1 + lam / (v + 2)) * Real.log (1 + lam) ≠
      Real.log (1 + lam / (v2 + 2)) * Real.log (1 + lam) := by
  have ha1 : 0 < 1 + lam / (v + 2) := by
    have := div_pos_of_neg_of_neg hl0 (by linarith : v + 2 < 0); linarith
  have ha2 : 0 < 1 + lam / (v2 + 2) := by
    have := div_pos_of_neg_of_neg hl0 (by linarith : v2 + 2 < 0); linarith
  intro h
  have h1 := mul_right_cancel₀ (Real.log_neg (by linarith) (by linarith)).ne h
  have h2 := Real.log_injOn_pos (Set.mem_Ioi.mpr ha1) (Set.mem_Ioi.mpr ha2) h1
  have h' : lam / (v + 2) = lam / (v2 + 2) := by linarith
  rw [div_eq_div_iff (by linarith) (by linarith)] at h'
  have : lam * (v - v2) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0 <;> linarith

def iv_fin {n m : ℕ} (a b : Fin m → Fin n) (lam q v v2 ε : ℝ) (s t : ℕ)
    (hl0 : lam < 0) (hl1 : -1 < lam) (hqv : q = lam * v) (hv0 : v < 0) (hv12 : v2 < v) (hvε : v - v2 < ε)
    (vs vb : ℝ) (hvs : vs < -2) (hvb : vb < -2) (hI : Set.uIcc vs vb = Set.uIcc v v2)
    (δ : ℝ) (hδ : ∀ x : ℝ, 0 < x → x < δ →
        (-1) ^ m * randomCluster a b (lam * vs) ((lam * vs) / (x - 1)) < 0) (hδ1 : δ < 1)
    (hs : (NIV s t).P (lam * vs) vs / (NIV s t).M (lam * vs) vs < δ)
    (hb : 1 < (NIV s t).P (lam * vb) vb / (NIV s t).M (lam * vb) vb) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' v' : ℝ),
      |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧ randomCluster a b q' v' = 0 := by
  obtain ⟨n', m', a', b', u, hu, hz⟩ := finish_dual a b lam vs vb (NIV s t)
    (mul_pos_of_neg_of_neg hl0 (by linarith)) (mul_pos_of_neg_of_neg hl0 (by linarith))
    (iv_MN _ _ vs vb s t hvs hvb) δ hδ (iv_pos lam vs s t hl0 hl1 hvs) hs hδ1 hb
  rw [hI] at hu
  rcases Set.mem_uIcc.mp hu with ⟨l, r⟩ | ⟨l, r⟩
  · exact absurd (l.trans r) (not_le.mpr hv12)
  · have hd : |u - v| < ε := by rw [abs_of_nonpos (by linarith)]; linarith
    have hu2 : u < 0 := by linarith
    refine ⟨n', m', a', b', lam * u, u, ?_, hd, (mul_pos_of_neg_of_neg hl0 hu2).ne', hu2.ne, hz⟩
    rw [hqv, ← mul_sub, abs_mul, abs_of_neg hl0]
    have := abs_nonneg (u - v)
    nlinarith

def T_IV {n m : ℕ} (a b : Fin m → Fin n) (lo hi : ℝ)
    (hH : ∀ q', lo < q' → q' < hi → (-1) ^ m * randomCluster a b q' (-q') < 0)
    (q v : ℝ) (hlo : lo < q) (hhi : q < hi) (hq : 0 < q) (hv : v < -q) (hv2 : v < -2) : T q v := by
  intro ε hε
  have hv0 : v < 0 := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = q / v := ⟨_, rfl⟩
  have hl0 : lam < 0 := hlam ▸ div_neg_of_pos_of_neg hq hv0
  have hl1 : -1 < lam := by rw [hlam, lt_div_iff_of_neg hv0]; linarith
  have hqv : q = lam * v := by rw [hlam, div_mul_cancel₀ q hv0.ne]
  obtain ⟨η, hη, hηε, hηh⟩ : ∃ η : ℝ, 0 < η ∧ η < ε ∧ η ≤ (hi - q) / 2 :=
    ⟨min (ε / 2) ((hi - q) / 2), lt_min (by linarith) (by linarith),
      lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
  have hq2lo : lo < lam * (v - η) := by nlinarith
  have hq2hi : lam * (v - η) < hi := by nlinarith
  have hv2' : v - η < -2 := by linarith
  have ha1 : 1 < 1 + lam / (v + 2) := by
    have := div_pos_of_neg_of_neg hl0 (by linarith : v + 2 < 0); linarith
  have ha2 : 1 < 1 + lam / (v - η + 2) := by
    have := div_pos_of_neg_of_neg hl0 (by linarith : v - η + 2 < 0); linarith
  have hb0 : 0 < 1 + lam := by linarith
  have hb1 : 1 + lam < 1 := by linarith
  obtain ⟨δ1, hδ1, hδ1', hf1⟩ := near_flow a b (lam * v) ((-1) ^ m) (hqv ▸ hq)
    (hH _ (hqv ▸ hlo) (hqv ▸ hhi))
  obtain ⟨δ2, hδ2, hδ2', hf2⟩ := near_flow a b (lam * (v - η)) ((-1) ^ m)
    (mul_pos_of_neg_of_neg hl0 (by linarith)) (hH _ hq2lo hq2hi)
  have hc1 : 0 < (1 + lam / (v + 2)) * (1 + lam) := mul_pos (by linarith) hb0
  have hc2 : 0 < (1 + lam / (v - η + 2)) * (1 + lam) := mul_pos (by linarith) hb0
  obtain ⟨s, t, hst⟩ := two_point _ _ _ _ (δ1 / ((1 + lam / (v + 2)) * (1 + lam)))
    (δ2 / ((1 + lam / (v - η + 2)) * (1 + lam))) (1 / ((1 + lam / (v + 2)) * (1 + lam)))
    (1 / ((1 + lam / (v - η + 2)) * (1 + lam)))
    ha1 ha2 hb0 hb1 hb0 hb1 (div_pos hδ1 hc1) (div_pos hδ2 hc2) (one_div_pos.mpr hc1)
    (one_div_pos.mpr hc2) (iv_log lam v (v - η) hl0 hl1 (by linarith) (by linarith))
  rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine iv_fin a b lam q v (v - η) ε s t hl0 hl1 hqv hv0 (by linarith) (by linarith) v (v - η)
      (by linarith) hv2' rfl δ1 hf1 (by linarith) ?_ ?_
    · rw [iv_xN lam v s t (by linarith)]; rw [lt_div_iff₀ hc1] at h1; linarith
    · rw [iv_xN lam (v - η) s t hv2']; rw [div_lt_iff₀ hc2] at h2; linarith
  · refine iv_fin a b lam q v (v - η) ε s t hl0 hl1 hqv hv0 (by linarith) (by linarith) (v - η) v
      hv2' (by linarith) (Set.uIcc_comm _ _) δ2 hf2 (by linarith) ?_ ?_
    · rw [iv_xN lam (v - η) s t hv2']; rw [lt_div_iff₀ hc2] at h1; linarith
    · rw [iv_xN lam v s t (by linarith)]; rw [div_lt_iff₀ hc1] at h2; linarith


def T_esc (q v : ℝ) (hq : 0 < q) (hq2 : q < 2) (hv : -2 < v) (hv0 : v < 0)
    (hreg : 32/27 < q ∨ ∃ w : ℝ, -Real.sqrt (2*q/3) ≤ w ∧ w < 0 ∧ w^3 - 2*q*w - q^2 = 0 ∧
      (v < q/w ∨ w < v)) : T q v := by
  apply T_of_approx
  intro ε hε
  obtain ⟨q', v', h1, h2, hv1, hv2, hv3, hq', A, hA, hy⟩ := Dia.escape q v hq hq2 hv hv0 hreg ε hε
  refine ⟨q', v', h1, h2, ?_⟩
  rcases lt_or_gt_of_ne hv1 with h | h
  · refine T_of_pre hv3.ne hq'.ne' A (SP.edge.pw 2) 2 (Or.inr rfl) hA
      (by rw [O_dip]; norm_num) hy ?_ ?_
    · rw [dip_y]; exact dip2_a v' h
    · rw [dip_y]; exact dip2_b v' hv2 h
  · refine T_of_pre hv3.ne hq'.ne' A (SP.edge.pw 1) 1 (Or.inr rfl) hA
      (by rw [O_dip]; norm_num) hy ?_ ?_
    · rw [dip_y]; linarith
    · rw [dip_y]; linarith

/-- a nearby point helper: shifting one coordinate by d with |d| < ε -/
def T_shift_q {q v d : ℝ} (hd : ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ T (q + d * t) v)
    (hd1 : |d| ≤ 1) : T q v := by
  apply T_of_approx; intro ε hε
  obtain ⟨t, ht, htε, hT⟩ := hd ε hε
  refine ⟨q + d * t, v, ?_, by simpa using hε, hT⟩
  rw [add_sub_cancel_left, abs_mul, abs_of_pos ht]; nlinarith [abs_nonneg d]

def T_shift_v {q v d : ℝ} (hd : ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ T q (v + d * t))
    (hd1 : |d| ≤ 1) : T q v := by
  apply T_of_approx; intro ε hε
  obtain ⟨t, ht, htε, hT⟩ := hd ε hε
  refine ⟨q, v + d * t, by simpa using hε, ?_, hT⟩
  rw [add_sub_cancel_left, abs_mul, abs_of_pos ht]; nlinarith [abs_nonneg d]

def T_shift_q' {q v d c : ℝ} (hc : 0 < c) (hd1 : |d| ≤ 1)
    (h : ∀ t, 0 < t → t < c → T (q + d * t) v) : T q v :=
  T_shift_q (fun ε hε => ⟨min ε c / 2, half_pos (lt_min hε hc),
    lt_of_lt_of_le (half_lt_self (lt_min hε hc)) (min_le_left _ _),
    h _ (half_pos (lt_min hε hc)) (lt_of_lt_of_le (half_lt_self (lt_min hε hc)) (min_le_right _ _))⟩) hd1

def T_shift_v' {q v d c : ℝ} (hc : 0 < c) (hd1 : |d| ≤ 1)
    (h : ∀ t, 0 < t → t < c → T q (v + d * t)) : T q v :=
  T_shift_v (fun ε hε => ⟨min ε c / 2, half_pos (lt_min hε hc),
    lt_of_lt_of_le (half_lt_self (lt_min hε hc)) (min_le_left _ _),
    h _ (half_pos (lt_min hε hc)) (lt_of_lt_of_le (half_lt_self (lt_min hε hc)) (min_le_right _ _))⟩) hd1

def T_low (q v : ℝ) (hq : 0 < q) (hq2 : q < 2) (hv : v < -2) : T q v := by
  rcases lt_trichotomy q 1 with h | h | h
  · exact T_S3 q v hq h hv
  · subst h
    exact T_shift_q' (d := 1) (c := 1/2) (by norm_num) (by norm_num)
      (fun t ht htc => T_S4 _ v (by linarith) (by linarith) hv)
  · exact T_S4 q v h hq2 hv

def T_low2 (q v : ℝ) (hq : 0 < q) (hq2 : q < 2) (hv : v ≤ -2) : T q v := by
  rcases hv.lt_or_eq with h | h
  · exact T_low q v hq hq2 h
  · subst h
    exact T_shift_v' (d := -1) (c := 1) one_pos (by norm_num)
      (fun t ht _ => T_low q _ hq hq2 (by linarith))

def T_mid (q v : ℝ) (hq : 2 < q) (hv : -2 < v) (hv0 : v < 0) : T q v := by
  have main : ∀ v, -2 < v → v < 0 → v ≠ -1 → q + 2 * v ≠ 0 → T q v := by
    intro v hv hv0 hv1 h2
    rcases lt_or_gt_of_ne h2 with h | h
    · exact T_S9 q v hq hv (by linarith) h
    · exact T_S78 q v hv hv0 hv1 h
  by_cases hv1 : v = -1
  · subst hv1
    exact T_shift_v' (d := 1) (c := 1/2) (by norm_num) (by norm_num) (fun t ht htc =>
      main _ (by linarith) (by linarith) (fun h => by linarith) (fun h => by linarith))
  by_cases h2 : q + 2 * v = 0
  · exact T_shift_v' (d := 1) (c := (-1 - v) / 2) (by linarith) (by norm_num) (fun t ht htc =>
      main _ (by linarith) (by linarith) (fun h => by linarith) (fun h => by linarith))
  exact main v hv hv0 hv1 h2

def T_V2 (q v : ℝ) (hq : 2 < q) (hv : v ≤ -2) (hv2 : -q ≤ v) : T q v := by
  rcases hv.lt_or_eq with h | h
  · rcases hv2.lt_or_eq with h' | h'
    · exact T_S5 q v hq h h'
    · subst h'
      exact T_shift_v' (d := 1) (c := (q - 2) / 2) (by linarith) (by norm_num)
        (fun t ht htc => T_S5 q _ hq (by linarith) (by linarith))
  · subst h
    exact T_shift_v' (d := -1) (c := (q - 2) / 2) (by linarith) (by norm_num)
      (fun t ht htc => T_S5 q _ hq (by linarith) (by linarith))

def K4_sign (q : ℝ) (h1 : 2 < q) (h2 : q < 3) : (-1) ^ 6 * randomCluster k4A k4B q (-q) < 0 := by
  rw [k4_flow]
  have : 0 < q ^ 4 := by positivity
  have : (q - 1) * (q - 2) * (q - 3) < 0 := by
    apply mul_neg_of_pos_of_neg (by nlinarith) (by linarith)
  nlinarith

def Pet_sign (q : ℝ) (h1 : 3 < q) (h2 : q < 4) : (-1) ^ 15 * randomCluster petA petB q (-q) < 0 := by
  rw [pet_flow]
  have e : q^6 - 15*q^5 + 95*q^4 - 325*q^3 + 624*q^2 - 620*q + 240 =
      ((q - 1) * (q - 2) * (q - 3)) * ((q - 4) * (q ^ 2 - 5 * q + 10)) := by ring
  rw [e]
  have : 0 < q ^ 10 := by positivity
  have hA : 0 < (q - 1) * (q - 2) * (q - 3) := by
    apply mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hB : (q - 4) * (q ^ 2 - 5 * q + 10) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
  have : (q - 1) * (q - 2) * (q - 3) * ((q - 4) * (q ^ 2 - 5 * q + 10)) < 0 :=
    mul_neg_of_pos_of_neg hA hB
  norm_num; nlinarith

def T_IVall (q v : ℝ) (hq : 2 < q) (hq4 : q < 4) (hv : v < -q) : T q v := by
  have hIV : ∀ q, 2 < q → q < 4 → q ≠ 3 → v < -q → T q v := by
    intro q h1 h2 h3 hv
    rcases lt_or_gt_of_ne h3 with h | h
    · exact T_IV k4A k4B 2 3 (fun q' a b => K4_sign q' a b) q v h1 h (by linarith) hv (by linarith)
    · exact T_IV petA petB 3 4 (fun q' a b => Pet_sign q' a b) q v h h2 (by linarith) hv (by linarith)
  by_cases h3 : q = 3
  · subst h3
    exact T_shift_q (d := -1) (fun ε hε => ⟨min ε (1/2) / 2, by positivity, by
      have := min_le_left ε (1/2); linarith, hIV _ (by
        have := min_le_right ε (1/2); linarith) (by
        have : 0 < min ε (1/2) := by positivity
        linarith) (by have : 0 < min ε (1/2) := by positivity
                      intro h; linarith) (by
        have : 0 < min ε (1/2) := by positivity
        linarith)⟩) (by norm_num)
  · exact hIV q hq hq4 h3 hv

def T_c (q v : ℝ) (hq : 32/27 < q) (hq4 : q < 4) (hv : v < 0) : T q v := by
  have below : ∀ q, 32/27 < q → q < 2 → T q v := by
    intro q h1 h2
    rcases le_or_gt v (-2) with h | h
    · exact T_low2 q v (by linarith) h2 h
    · exact T_esc q v (by linarith) h2 h hv (Or.inl h1)
  rcases lt_trichotomy q 2 with h | h | h
  · exact below q hq h
  · subst h
    exact T_shift_q (d := -1) (fun ε hε => ⟨min ε (1/2) / 2, by positivity, by
      have := min_le_left ε (1/2); linarith, below _ (by
        have := min_le_right ε (1/2); norm_num; linarith) (by
        have : 0 < min ε (1/2) := by positivity
        linarith)⟩) (by norm_num)
  · rcases lt_or_ge v (-q) with h1 | h1
    · exact T_IVall q v h hq4 h1
    · rcases le_or_gt v (-2) with h2 | h2
      · exact T_V2 q v h h2 h1
      · exact T_mid q v h h2 hv

def density_T (q v : ℝ) (h : DensityRegion q v) : T q v := by
  rcases h with ⟨hq, hv | ⟨hv1, hv2⟩⟩ | ⟨hq, hq2, w, hw1, hw2, hw3, hv⟩ | ⟨hq, hq4, hv⟩ |
      ⟨hq, hv1, hv2⟩
  · exact T_S1 q v hq hv
  · exact T_S2 q v hq hv1 hv2
  · have hv0 : v < 0 := by
      rcases hv with h | h
      · have : q / w < 0 := div_neg_of_pos_of_neg hq hw2
        linarith
      · exact h.2
    rcases le_or_gt v (-2) with h | h
    · exact T_low2 q v hq (by linarith) h
    · refine T_esc q v hq (by linarith) h hv0 (Or.inr ⟨w, hw1, hw2, hw3, ?_⟩)
      rcases hv with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'.1
  · exact T_c q v hq hq4 hv
  · rcases le_or_gt v (-2) with h | h
    · exact T_V2 q v (by linarith) h hv1.le
    · exact T_mid q v (by linarith) h hv2

end OMA.W149

theorem OMA.solution : type_of% @OMA.S_mo_222201.main :=
  ⟨OMA.Aux222201.clause1, fun q v h ε hε => OMA.W149.density_T q v h ε hε⟩
