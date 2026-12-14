import OMAStatements.S_mo_159627

open scoped BigOperators
open Function
universe u
namespace OMA.S_mo_159627

abbrev V := ULift.{u} (Fin 10)

def V.val (v : V) : ℕ := v.down.val

instance vNum (n : ℕ) : OfNat V n where
  ofNat := ⟨OfNat.ofNat n⟩

theorem vCard : Nat.card V = 10 := by
  rw [Nat.card_congr (Equiv.ulift : V ≃ Fin 10), Nat.card_fin]

def piece (i : Fin 2) (x : V) : Prop :=
  x.val < 2 ∨ x.val = i.val + 2 ∨ (4 + 3*i.val ≤ x.val ∧ x.val < 7 + 3*i.val)

instance pieceDec (i : Fin 2) : DecidablePred (piece i) := fun x => by
  unfold piece
  infer_instance

def cross (x y : V) : Prop := (x.val < 4) ≠ (y.val < 4)

instance crossDec : DecidableRel cross := fun x y => by
  unfold cross
  infer_instance

def host : SimpleGraph V where
  Adj x y := cross x y ∧ (∃ i : Fin 2, piece i x ∧ piece i y)
  symm.symm _ _ h := ⟨Ne.symm h.1, h.2.elim fun i hi => ⟨i, hi.2, hi.1⟩⟩
  loopless.irrefl _ h := h.1 rfl

instance hostDec : DecidableRel host.Adj := fun x y => by
  change Decidable (cross x y ∧ ∃ i : Fin 2, piece i x ∧ piece i y)
  infer_instance

def parts (i : Fin 2) : host.Subgraph := (⊤ : host.Subgraph).induce (piece i)

instance vertsDec (i : Fin 2) : DecidablePred (· ∈ (parts i).verts) := pieceDec i

instance partDec (i : Fin 2) : DecidableRel (parts i).coe.Adj := fun x y => by
  change Decidable (piece i x.val ∧ piece i y.val ∧ host.Adj x.val y.val)
  infer_instance

theorem dartEdge {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card G.Dart = 2 * G.edgeSet.ncard := by
  rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]

theorem hostE : host.{u}.edgeSet.ncard = 18 := by
  have h := dartEdge host.{u}
  have hc : Nat.card host.{u}.Dart = 36 := by rw [Nat.card_eq_fintype_card]; decide
  omega

theorem partD (i : Fin 2) : Nat.card (parts i).coe.Dart = 18 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases i <;> decide

theorem partE (i : Fin 2) : (parts.{u} i).coe.edgeSet.ncard = 9 := by
  have h := dartEdge (parts.{u} i).coe
  have hc := partD.{u} i
  omega

theorem partV (i : Fin 2) : Nat.card (parts i).verts = 6 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases i <;> decide

theorem partsOK (i j : Fin 2) (hij : i ≠ j) :
    Disjoint (parts.{u} i).edgeSet (parts.{u} j).edgeSet ∧
      ((parts.{u} i).verts ∩ (parts.{u} j).verts).ncard ≤ 2 := by
  constructor
  · rw [Set.disjoint_left]
    intro e
    refine e.ind ?_
    intro x y
    simp only [SimpleGraph.Subgraph.mem_edgeSet]
    have h : ∀ (i j : Fin 2) (x y : V.{u}), i ≠ j → (parts i).Adj x y → ¬ (parts j).Adj x y := by
      change ∀ (i j : Fin 2) (x y : V.{u}), i ≠ j →
        (piece i x ∧ piece i y ∧ host.Adj x y) → ¬ (piece j x ∧ piece j y ∧ host.Adj x y)
      decide
    exact h i j x y hij
  · have h : (parts i).verts ∩ (parts j).verts = ({0,1} : Set V.{u}) := by
      ext x
      change (piece i x ∧ piece j x) ↔ x = 0 ∨ x = 1
      revert i j x
      decide
    simp [h, Set.ncard_pair (show (0 : V.{u}) ≠ 1 by decide)]

theorem connFrom {W : Type*} (G : SimpleGraph W) (r : W)
    (h : ∀ x, G.Adj r x ∨ ∃ y, G.Adj r y ∧ G.Adj y x) : Nat.card G.ConnectedComponent = 1 := by
  have hr (x : W) : G.Reachable r x := by
    rcases h x with ha | ⟨y, ha, hb⟩
    · exact ha.reachable
    · exact ha.reachable.trans hb.reachable
  have he (c : G.ConnectedComponent) : G.connectedComponentMk r = c := by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h x => exact SimpleGraph.ConnectedComponent.sound (hr x)
  rw [Nat.card_congr (show G.ConnectedComponent ≃ Unit from
    ⟨fun _ => (), fun _ => G.connectedComponentMk r, he, fun ⟨⟩ => rfl⟩)]
  simp

def root (i : Fin 2) : (parts.{u} i).verts := ⟨0, Or.inl (by decide : (0 : V.{u}).val < 2)⟩

theorem hostC : Nat.card host.ConnectedComponent = 1 := connFrom host 0 (by decide)
theorem partC (i : Fin 2) : Nat.card (parts i).coe.ConnectedComponent = 1 :=
  connFrom _ (root i) (by fin_cases i <;> decide)

theorem noIso {W : Type*} (G : SimpleGraph W) (h : ∀ x, ∃ y, G.Adj x y) : (G.supportᶜ).ncard = 0 := by
  have he : G.supportᶜ = ∅ := by ext x; simp [SimpleGraph.mem_support, h x]
  simp [he]

theorem hostI : (host.supportᶜ).ncard = 0 := noIso host (by decide)
theorem partI (i : Fin 2) : ((parts i).coe.supportᶜ).ncard = 0 := noIso _ (by fin_cases i <;> decide)

def turn (x y : V.{u}) : V.{u} :=
  match x.val, y.val with
  | 0, 4 => 8 | 0, 5 => 6 | 0, 6 => 7 | 0, 7 => 4 | 0, 8 => 9 | 0, 9 => 5
  | 1, 4 => 8 | 1, 5 => 9 | 1, 6 => 4 | 1, 7 => 6 | 1, 8 => 5 | 1, 9 => 7
  | 2, 4 => 6 | 2, 6 => 5 | 2, 5 => 4
  | 3, 7 => 9 | 3, 9 => 8 | 3, 8 => 7
  | 4, 0 | 5, 0 | 7, 0 | 8, 0 => 1
  | 4, 1 | 5, 1 => 2
  | 7, 1 | 8, 1 => 3
  | 6, 0 => 2 | 9, 0 => 3
  | 6, 2 | 9, 3 => 1
  | _, _ => 0

theorem turnOK : ∀ x y : V, host.Adj x y → host.Adj x (turn x y) := by decide

def hstep (d : host.{u}.Dart) : host.{u}.Dart := ⟨(d.fst, turn d.fst d.snd), turnOK _ _ d.adj⟩

def pturn (i : Fin 2) (x y : V.{u}) : V.{u} :=
  if x.val < 4 then ⟨⟨4 + 3*i.val + (y.val - (4 + 3*i.val) + 1) % 3, by omega⟩⟩
  else if y.val = 0 then 1 else if y.val = 1 then ⟨⟨i.val + 2, by omega⟩⟩ else 0

theorem pturnOK : ∀ (i : Fin 2) (x y : V.{u}), (parts i).Adj x y → (parts i).Adj x (pturn i x y) := by
  change ∀ (i : Fin 2) (x y : V.{u}), (piece i x ∧ piece i y ∧ host.Adj x y) →
    (piece i x ∧ piece i (pturn i x y) ∧ host.Adj x (pturn i x y))
  decide

def pstep (i : Fin 2) (d : (parts.{u} i).coe.Dart) : (parts.{u} i).coe.Dart :=
  let h := pturnOK i d.fst.val d.snd.val d.adj
  ⟨(d.fst, ⟨pturn i d.fst.val d.snd.val, h.2.1⟩), h⟩

def rot {α : Type*} (step : α → α) (h : ∀ a, (step^[6]) a = a) : Equiv.Perm α where
  toFun := step
  invFun := step^[5]
  left_inv a := h a
  right_inv a := by simpa only [Function.iterate_succ_apply'] using h a

def hrot : Equiv.Perm host.{u}.Dart := rot hstep.{u} (by decide)

def prot (i : Fin 2) : Equiv.Perm (parts.{u} i).coe.Dart :=
  rot (pstep.{u} i) (by fin_cases i <;> decide)

abbrev Cyc {α : Type*} (p : Equiv.Perm α) := Quotient (Equiv.Perm.SameCycle.setoid p)

theorem iterCycle {α : Type*} (p : Equiv.Perm α) (n : ℕ) (x : α) :
    p.SameCycle x ((p^[n]) x) := by
  exact ⟨(n : ℤ), by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩

theorem cycInv {α β : Type*} [Finite α] (p : Equiv.Perm α) (f : α → β)
    (h : ∀ d, f (p d) = f d) {x y : α} (hxy : p.SameCycle x y) : f x = f y := by
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  rw [← hn, ← Equiv.Perm.iterate_eq_pow]
  clear hn hxy y
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', h, ← ih]

theorem rotOK {W : Type*} (G : SimpleGraph W) [Finite G.Dart] (p : Equiv.Perm G.Dart)
    (h : ∀ d, (p d).fst = d.fst)
    (hr : ∀ d e : G.Dart, d.fst = e.fst → ∃ n : Fin 6, (p^[n.val]) d = e) :
    IsRotation G p := by
  intro d e
  refine ⟨cycInv p (fun a => a.fst) h, ?_⟩
  intro he
  obtain ⟨n, hn⟩ := hr d e he
  rw [← hn]
  apply iterCycle

set_option maxHeartbeats 4000000 in
theorem hostRotOK : IsRotation host.{u} hrot :=
  rotOK host hrot (fun _ => rfl) (by decide)

theorem partRotOK (i : Fin 2) : IsRotation (parts.{u} i).coe (prot i) :=
  rotOK _ (prot i) (fun _ => rfl) (by fin_cases i <;> decide)

theorem cycleCount {α : Type*} [Finite α] {m : ℕ} (p : Equiv.Perm α)
    (f : α → Fin m) (r : Fin m → α) (h : ∀ d, f (p d) = f d)
    (hr : ∀ j, f (r j) = j) (hc : ∀ d, ∃ n : Fin 6, (p^[n.val]) (r (f d)) = d) :
    Nat.card (Cyc p) = m := by
  let e : Cyc p ≃ Fin m :=
    { toFun := Quotient.lift f (fun _ _ hxy => cycInv p f h hxy)
      invFun := fun j => Quotient.mk _ (r j)
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | _ d =>
          apply Quotient.sound
          change p.SameCycle (r (f d)) d
          obtain ⟨n, hn⟩ := hc d
          exact Eq.mp (congrArg (fun y => p.SameCycle (r (f d)) y) hn) (iterCycle p n.val (r (f d)))
      right_inv := hr }
  simpa using Nat.card_congr e

def hleft (x y : V.{u}) : Fin 8 :=
  match x.val, y.val with
  | 0, 4 | 1, 8 | 3, 7 => 0
  | 0, 5 | 1, 9 => 1
  | 0, 6 | 2, 5 => 2
  | 0, 7 | 1, 6 => 3
  | 0, 8 | 1, 5 | 2, 4 => 4
  | 0, 9 | 3, 8 => 5
  | 1, 4 | 2, 6 => 6
  | _, _ => 7

def hlabel (d : host.Dart) : Fin 8 :=
  if d.fst.val < 4 then hleft d.fst d.snd else hleft d.snd (turn d.snd d.fst)

def hpivot (j : Fin 8) : V.{u} × V.{u} := if h : j.val < 6 then (0, ⟨⟨j.val + 4, by omega⟩⟩)
  else if j.val = 6 then (1, 4) else (1, 7)

theorem hpivotOK : ∀ j : Fin 8, host.Adj (hpivot.{u} j).1 (hpivot.{u} j).2 := by decide

def hrep (j : Fin 8) : host.{u}.Dart := ⟨hpivot j, hpivotOK j⟩

theorem hostF : Nat.card (Cyc (facePerm host hrot.{u})) = 8 :=
  cycleCount _ hlabel hrep (by decide) (by decide) (by decide)

def pleft (i : Fin 2) (x y : V.{u}) : Fin 3 :=
  ⟨(y.val - (4+3*i.val) + 3 - (if x.val < 2 then x.val else 2)) % 3, Nat.mod_lt _ (by decide)⟩

def plabel (i : Fin 2) (d : (parts i).coe.Dart) : Fin 3 :=
  if d.fst.val.val < 4 then pleft i d.fst.val d.snd.val
  else pleft i d.snd.val (pturn i d.snd.val d.fst.val)

def target (i : Fin 2) (j : Fin 3) : V.{u} := ⟨⟨4 + 3*i.val + j.val, by omega⟩⟩

theorem targetOK : ∀ (i : Fin 2) (j : Fin 3), (parts.{u} i).Adj 0 (target i j) := by
  change ∀ (i : Fin 2) (j : Fin 3), piece i 0 ∧ piece i (target.{u} i j) ∧ host.Adj 0 (target.{u} i j)
  decide

def prep (i : Fin 2) (j : Fin 3) : (parts.{u} i).coe.Dart :=
  ⟨(root i, ⟨target i j, (targetOK i j).2.1⟩), targetOK i j⟩

theorem partF (i : Fin 2) : Nat.card (Cyc (facePerm (parts i).coe (prot.{u} i))) = 3 :=
  cycleCount _ (plabel i) (prep i) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)

theorem fixedOn {α : Type*} [Finite α] (p : Equiv.Perm α) {x y : α}
    (h : p x = x) (hxy : p.SameCycle x y) : y = x := by
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  rw [← hn, ← Equiv.Perm.iterate_eq_pow]
  clear hn hxy y
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h]

theorem noShort {W : Type*} (G : SimpleGraph W) [Finite G.Dart]
    (p : Equiv.Perm G.Dart) (hs : IsRotation G p)
    (b : W → Prop) (hb : ∀ d : G.Dart, b d.fst ≠ b d.snd)
    (hd : ∀ d : G.Dart, ∃ e : G.Dart, d.fst = e.fst ∧ d ≠ e) :
    ∀ d : G.Dart, facePerm G p d ≠ d ∧ (facePerm G p)^[2] d ≠ d ∧ (facePerm G p)^[3] d ≠ d := by
  let q := facePerm G p
  have hq (d : G.Dart) : (q d).fst = d.snd :=
    ((hs d.symm (p d.symm)).mp (iterCycle p 1 d.symm)).symm
  have ht (d : G.Dart) : b d.fst ≠ b (q d).fst := by rw [hq]; exact hb d
  intro d
  change q d ≠ d ∧ q (q d) ≠ d ∧ q (q (q d)) ≠ d
  refine ⟨fun he => G.irrefl (show G.Adj d.fst d.fst from (he ▸ hq d) ▸ d.adj), ?_, ?_⟩
  · intro he
    have h1 : (q d).snd = d.fst := (hq (q d)).symm.trans (congrArg (fun e : G.Dart => e.fst) he)
    have h2 : q d = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext (hq d) h1)
    obtain ⟨e, h3, h4⟩ := hd d.symm
    exact h4 (fixedOn p h2 ((hs _ _).mpr h3)).symm
  · intro he
    have h1 := ht d
    have h2 := ht (q d)
    have h3 := ht (q (q d))
    rw [he] at h3
    simp only [ne_eq, eq_iff_iff] at h1 h2 h3
    tauto

theorem inj4 {α : Type*} (p : Equiv.Perm α) (d : α)
    (h1 : p d ≠ d) (h2 : p (p d) ≠ d) (h3 : p (p (p d)) ≠ d) :
    Function.Injective (fun a : Fin 4 => (p^[a.val]) d) := by
  intro a b h
  change (p^[a.val]) d = (p^[b.val]) d at h
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p.injective.eq_iff] at h
    first | exact (h1 h).elim | exact (h1 h.symm).elim | exact (h2 h).elim |
      exact (h2 h.symm).elim | exact (h3 h).elim | exact (h3 h.symm).elim

theorem faceBound {α : Type*} [Finite α] (p : Equiv.Perm α)
    (hs : ∀ d : α, p d ≠ d ∧ (p^[2]) d ≠ d ∧ (p^[3]) d ≠ d) :
    4 * Nat.card (Cyc p) ≤ Nat.card α := by
  let f : Fin 4 × Cyc p → α := fun a => (p^[a.1.val]) a.2.out
  have hf (a : Fin 4 × Cyc p) : Quotient.mk (Equiv.Perm.SameCycle.setoid p) (f a) = a.2 :=
    (Quotient.sound (iterCycle p a.1.val a.2.out).symm).trans (Quotient.out_eq a.2)
  have hi : Function.Injective f := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    have huv : u = v := (hf (a,u)).symm.trans ((congrArg (Quotient.mk _) h).trans (hf (b,v)))
    subst v
    obtain ⟨h1,h2,h3⟩ := hs u.out
    exact Prod.ext (inj4 p u.out h1 h2 h3 h) rfl
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective f hi

abbrev GenSet {W : Type*} (G : SimpleGraph W) : Set ℕ :=
  {g | ∃ p : Equiv.Perm G.Dart, IsRotation G p ∧
    2*g + Nat.card W + Nat.card (Cyc (facePerm G p)) + (G.supportᶜ).ncard =
    2*Nat.card G.ConnectedComponent + G.edgeSet.ncard}

theorem genus_eq_sInf {W : Type*} [Finite W] (G : SimpleGraph W) : genus G = sInf (GenSet G) := by
  unfold genus
  congr 1
  ext g
  simp only [GenSet, Set.mem_ofPred_eq, numFaces, Cyc]
  have he : {v : W | ∀ w : W, ¬ G.Adj v w} = G.supportᶜ := by
    ext v
    simp [SimpleGraph.mem_support]
  rw [he]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  omega

theorem hostUpper : genus host.{u} ≤ 1 := by
  rw [genus_eq_sInf]
  apply Nat.sInf_le (s := GenSet host.{u})
  refine ⟨hrot, hostRotOK, ?_⟩
  rw [vCard, hostF, hostI, hostC, hostE]

theorem partOne (i : Fin 2) : 1 ∈ GenSet (parts i).coe := by
  refine ⟨prot i, partRotOK i, ?_⟩
  rw [partV, partF, partC, partI, partE]

theorem partLower (i : Fin 2) : 1 ≤ genus (parts.{u} i).coe := by
  have hm := Nat.sInf_mem (show (GenSet (parts.{u} i).coe).Nonempty from ⟨1, partOne i⟩)
  rw [← genus_eq_sInf] at hm
  obtain ⟨p, hp, he⟩ := hm
  have hb := faceBound (facePerm _ p) (noShort _ p hp (fun x => x.val.val < 4)
    (fun d => d.adj.2.2.1) (by fin_cases i <;> decide))
  change 2 * genus (parts i).coe + Nat.card (parts i).verts + Nat.card (Cyc (facePerm _ p)) + _ = _ at he
  rw [partV, partI, partC, partE] at he
  rw [partD] at hb
  omega

theorem counter : ¬ ((∑ i : Fin 2, genus (parts.{u} i).coe) ≤ genus host.{u}) := by
  intro hh
  rw [Fin.sum_univ_two] at hh
  have ha := partLower.{u} 0
  have hb := partLower.{u} 1
  have hc := hostUpper.{u}
  omega

end OMA.S_mo_159627

open OMA.S_mo_159627 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159627.main) := by
  intro h
  exact counter.{0} (h V.{0} host.{0} 2 parts.{0} partsOK.{0})
