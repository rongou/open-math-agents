import OMAStatements.S_mo_239464
import Mathlib.Logic.Godel.GodelBetaFunction
import Mathlib.Topology.Order
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Nat.Bitwise

/-
Crux
private theorem uniform_independence :
    ∃ C : Set ℕ, SetTuringReducible C (zeroJump 4) ∧
      ∀ (σ : arith.Formula (Fin 1)) (T : arith.Theory) (y : ℕ),
        ArithmeticalClass true 4 σ → DefinesAxioms σ T →
        (Nat.pair (unaryCode σ) y ∈ C ↔
          ∃ φ : arith.Sentence, sentenceCode φ = y ∧ Independent T φ)
-/

open OMA.S_mo_239464 FirstOrder Filter

namespace OMA.Mo239464

private noncomputable def initialBits (A : Set ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map (oracleBit A)

private def Agrees {α : Type} (A : Set ℕ) (F : List ℕ → Part α) (f : Part α) : Prop :=
  (∀ k y, y ∈ F (initialBits A k) → y ∈ f) ∧
  ∀ y ∈ f, ∀ᶠ k in atTop, y ∈ F (initialBits A k)

private theorem agrees_const {α : Type} (A : Set ℕ) (x : Part α) :
    Agrees A (fun _ => x) x :=
  ⟨fun _ _ h => h, fun _ h => Eventually.of_forall fun _ => h⟩

private theorem agrees_bind {α β : Type} {A : Set ℕ}
    {F : List ℕ → Part α} {f : Part α} {G : List ℕ → α → Part β} {g : α → Part β}
    (hf : Agrees A F f) (hg : ∀ a, Agrees A (fun l => G l a) (g a)) :
    Agrees A (fun l => (F l).bind (G l)) (f.bind g) := by
  constructor
  · intro k y hy
    obtain ⟨a, ha, hay⟩ := Part.mem_bind_iff.mp hy
    exact Part.mem_bind (hf.1 k a ha) ((hg a).1 k y hay)
  · intro y hy
    obtain ⟨a, ha, hay⟩ := Part.mem_bind_iff.mp hy
    filter_upwards [hf.2 a ha, (hg a).2 y hay] with _ h₁ h₂
    exact Part.mem_bind h₁ h₂

private theorem agrees_map {α β : Type} {A : Set ℕ}
    {F : List ℕ → Part α} {f : Part α} (hf : Agrees A F f) (g : α → β) :
    Agrees A (fun l => (F l).map g) (f.map g) := by
  simpa only [Part.bind_some_eq_map] using
    agrees_bind (G := fun _ a => Part.some (g a)) hf
      (fun a => agrees_const A (Part.some (g a)))

private theorem agrees_rfind {A : Set ℕ} {F : List ℕ → ℕ →. Bool} {f : ℕ →. Bool}
    (h : ∀ n, Agrees A (fun l => F l n) (f n)) :
    Agrees A (fun l => Nat.rfind (F l)) (Nat.rfind f) := by
  constructor
  · intro k y hy
    obtain ⟨hy, hlt⟩ := Nat.mem_rfind.mp hy
    exact Nat.mem_rfind.mpr ⟨(h y).1 k true hy, fun {n} hn => (h n).1 k false (hlt hn)⟩
  · intro y hy
    obtain ⟨hy, hlt⟩ := Nat.mem_rfind.mp hy
    have hall : ∀ᶠ k in atTop, ∀ n : Fin y, false ∈ F (initialBits A k) n :=
      Filter.eventually_all.mpr fun n => (h n).2 false (hlt n.isLt)
    filter_upwards [(h y).2 true hy, hall] with _ hyes hno
    exact Nat.mem_rfind.mpr ⟨hyes, fun {n} hn => hno ⟨n, hn⟩⟩

private theorem agrees_lookup (A : Set ℕ) (x : ℕ) :
    Agrees A (fun l => Part.ofOption l[x]?) (Part.some (oracleBit A x)) := by
  have hget (k : ℕ) : (initialBits A k)[x]? = if x < k then some (oracleBit A x) else none := by
    by_cases hx : x < k
    · rw [if_pos hx]
      apply List.getElem?_eq_some_iff.mpr
      exact ⟨by simpa [initialBits], by simp [initialBits]⟩
    · rw [if_neg hx]
      exact List.getElem?_eq_none_iff.mpr (by simpa [initialBits] using Nat.le_of_not_gt hx)
  constructor
  · intro k y hy
    rw [Part.mem_ofOption, hget] at hy
    split at hy
    · exact Part.mem_some_iff.mpr (by simpa [eq_comm] using hy)
    · simp at hy
  · intro y hy
    have hy' := Part.mem_some_iff.mp hy
    subst y
    filter_upwards [eventually_gt_atTop x] with k hk
    simp [Part.mem_ofOption, hget, hk]

set_option maxHeartbeats 800000 in
private theorem recursiveIn_simulation {A : Set ℕ} {f : ℕ →. ℕ}
    (h : Nat.RecursiveIn {fun n => Part.some (oracleBit A n)} f) :
    ∃ F : List ℕ → ℕ →. ℕ, Partrec₂ F ∧ ∀ n, Agrees A (fun l => F l n) (f n) := by
  induction h with
  | zero =>
    exact ⟨fun _ _ => Part.some 0, Primrec.const 0 |>.to_comp, fun _ => agrees_const _ _⟩
  | succ =>
    exact ⟨fun _ n => Part.some n.succ, (Primrec.succ.comp Primrec.snd).to_comp,
      fun _ => agrees_const _ _⟩
  | left =>
    exact ⟨fun _ n => Part.some n.unpair.1,
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to_comp, fun _ => agrees_const _ _⟩
  | right =>
    exact ⟨fun _ n => Part.some n.unpair.2,
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to_comp, fun _ => agrees_const _ _⟩
  | oracle g hg =>
    have eqg : g = (fun n => Part.some (oracleBit A n)) := Set.mem_singleton_iff.mp hg
    subst g
    exact ⟨fun l n => Part.ofOption l[n]?, Computable.ofOption Computable.list_getElem?,
      agrees_lookup A⟩
  | @pair f g _ _ ihf ihg =>
    obtain ⟨F, hF, aF⟩ := ihf
    obtain ⟨G, hG, aG⟩ := ihg
    use fun l n => (F l n).bind fun x => (G l n).map (Nat.pair x)
    constructor
    · have hG' : Partrec (fun p : (List ℕ × ℕ) × ℕ => G p.1.1 p.1.2) :=
        hG.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)
      have hp : Computable₂ (fun (p : (List ℕ × ℕ) × ℕ) (y : ℕ) => Nat.pair p.2 y) :=
        Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd
      exact hF.bind (hG'.map hp).to₂
    · intro n
      have hp : (Nat.pair <$> f n <*> g n) =
          (f n).bind (fun x => (g n).map (Nat.pair x)) := by
        rw [seq_eq_bind_map, Part.bind_eq_bind]
        change (Part.map Nat.pair (f n)).bind _ = _
        rw [Part.bind_map]
        rfl
      change Agrees A _ (Nat.pair <$> f n <*> g n)
      exact hp.symm ▸ (agrees_bind (aF n) fun x => agrees_map (aG n) (Nat.pair x))
  | comp _ _ ihf ihg =>
    obtain ⟨F, hF, aF⟩ := ihf
    obtain ⟨G, hG, aG⟩ := ihg
    exact ⟨fun l n => (G l n).bind (F l),
      hG.bind (hF.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂,
      fun n => agrees_bind (aG n) aF⟩
  | @prec f g _ _ ihf ihg =>
    obtain ⟨F, hF, aF⟩ := ihf
    obtain ⟨G, hG, aG⟩ := ihg
    let R (l : List ℕ) (a n : ℕ) : Part ℕ :=
      n.rec (F l a) fun y ih => ih.bind fun i => G l (Nat.pair a (Nat.pair y i))
    use fun l x => R l x.unpair.1 x.unpair.2
    constructor
    · have cx : Computable (fun p : List ℕ × ℕ => p.2.unpair) :=
        Primrec.unpair.to_comp.comp Computable.snd
      have step : Partrec₂ fun (p : List ℕ × ℕ) (q : ℕ × ℕ) =>
          G p.1 (Nat.pair p.2.unpair.1 (Nat.pair q.1 q.2)) :=
        hG.comp (Computable.fst.comp Computable.fst)
          (Primrec₂.natPair.to_comp.comp (Computable.fst.comp (cx.comp Computable.fst))
            (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.snd)
              (Computable.snd.comp Computable.snd)))
      exact Partrec.nat_rec (Computable.snd.comp cx) (hF.comp Computable.fst (Computable.fst.comp cx)) step
    · intro n
      cases he : Nat.unpair n with
      | mk a b =>
        simp only [he]
        change Agrees A (fun l => R l a b)
          (b.rec (f a) fun y ih => ih.bind fun i => g (Nat.pair a (Nat.pair y i)))
        clear he n
        induction b with
        | zero => exact aF a
        | succ b ih => exact agrees_bind ih fun i => aG (Nat.pair a (Nat.pair b i))
  | rfind _ ih =>
    obtain ⟨F, hF, aF⟩ := ih
    use fun l x => Nat.rfind fun n => (F l (Nat.pair x n)).map fun m => decide (m = 0)
    constructor
    · apply Partrec.rfind
      exact (hF.comp (Computable.fst.comp Computable.fst)
        (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)).map
          (Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide.to_comp
    · exact fun x => agrees_rfind fun n => agrees_map (aF (Nat.pair x n)) (fun m => decide (m = 0))

private theorem recursiveIn_domain {A : Set ℕ} {f : ℕ →. ℕ}
    (h : Nat.RecursiveIn {fun n => Part.some (oracleBit A n)} f) :
    SetComputablyEnumerableRelativeTo {n | (f n).Dom} A := by
  obtain ⟨F, hF, ha⟩ := recursiveIn_simulation h
  have hc : Partrec fun z : ℕ =>
      (Part.ofOption (Encodable.decode (α := List ℕ) z.unpair.2)).bind fun l => F l z.unpair.1 :=
    (Computable.ofOption (Computable.decode.comp
      (Computable.snd.comp Primrec.unpair.to_comp))).bind
      (hF.comp Computable.snd (Computable.fst.comp (Primrec.unpair.to_comp.comp Computable.fst))).to₂
  obtain ⟨c, ec⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hc)
  refine ⟨c, fun n => ?_⟩
  simp only [Set.mem_setOf_eq, ec, Nat.unpair_pair, Encodable.encodek, Part.ofOption, Part.bind_some]
  constructor
  · intro hn
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hn
    obtain ⟨k, hk⟩ := ((ha n).2 y hy).exists
    exact ⟨k, Part.dom_iff_mem.mpr ⟨y, hk⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hk
    exact Part.dom_iff_mem.mpr ⟨y, (ha n).1 k y hy⟩

private theorem total_primrec {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (h : Primrec f) :
    Nat.RecursiveIn O (fun n => Part.some (f n)) :=
  (Primrec.nat_iff.mp h).recursiveIn

private theorem total_comp {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : Nat.RecursiveIn O (fun n => Part.some (f n)))
    (hg : Nat.RecursiveIn O (fun n => Part.some (g n))) :
    Nat.RecursiveIn O (fun n => Part.some (f (g n))) :=
  (hf.comp hg).of_eq fun n => by simp [Part.bind_eq_bind]

private theorem total_pair {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : Nat.RecursiveIn O (fun n => Part.some (f n)))
    (hg : Nat.RecursiveIn O (fun n => Part.some (g n))) :
    Nat.RecursiveIn O (fun n => Part.some (Nat.pair (f n) (g n))) :=
  (hf.pair hg).of_eq fun n => by simp [seq_eq_bind_map, Part.bind_eq_bind]

private theorem ce_of_zero {A : Set ℕ} {g : ℕ → ℕ}
    (h : Nat.RecursiveIn {fun n => Part.some (oracleBit A n)} (fun n => Part.some (g n))) :
    SetComputablyEnumerableRelativeTo {n | g n = 0} A := by
  have ht := (total_comp h Nat.RecursiveIn.left).rfind
  have ht' : Nat.RecursiveIn {fun n => Part.some (oracleBit A n)}
      (fun n => Nat.rfind fun _ => Part.some (decide (g n = 0))) :=
    ht.of_eq fun n => by simp [Nat.unpair_pair]
  have hs := recursiveIn_domain ht'
  have he : {n | (Nat.rfind fun _ => Part.some (decide (g n = 0))).Dom} =
      {n | g n = 0} := by
    ext n
    change (Nat.rfind fun _ => Part.some (decide (g n = 0))).Dom ↔ g n = 0
    constructor
    · intro hdom
      obtain ⟨_, hy, _⟩ := Nat.rfind_dom.mp hdom
      exact of_decide_eq_true (Part.mem_some_iff.mp hy).symm
    · intro hz
      exact Nat.rfind_dom.mpr ⟨0, by simp [hz], fun {_} hn => (Nat.not_lt_zero _ hn).elim⟩
  rwa [he] at hs

private theorem ce_of_reducible {A B : Set ℕ} (h : SetTuringReducible A B) :
    SetComputablyEnumerableRelativeTo A B := by
  have hA : Nat.RecursiveIn {fun n => Part.some (oracleBit B n)}
      (fun n => Part.some (oracleBit A n)) := RecursiveIn.iff_nat.mp h
  have hs := ce_of_zero
    (total_comp (total_primrec (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)) hA)
  have he : {n | 1 - oracleBit A n = 0} = A := by
    ext n
    by_cases hn : n ∈ A <;> simp [oracleBit, hn]
  change SetComputablyEnumerableRelativeTo {n | 1 - oracleBit A n = 0} B at hs
  rwa [he] at hs

private theorem ce_reducible_jump {A B : Set ℕ} (h : SetComputablyEnumerableRelativeTo A B) :
    SetTuringReducible A (jump B) := by
  obtain ⟨c, hc⟩ := h
  let d := Nat.Partrec.Code.comp c (.pair .left (.comp .right .right))
  let idx (n : ℕ) := Encodable.encode (d.curry n)
  have hp : Primrec idx :=
    Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const d) Primrec.id)
  have hbit : Nat.RecursiveIn {fun n => Part.some (oracleBit (jump B) n)}
      (fun n => Part.some (oracleBit (jump B) n)) :=
    .oracle _ (Set.mem_singleton _)
  apply RecursiveIn.iff_nat.mpr
  refine (total_comp hbit (total_primrec hp)).of_eq fun n => ?_
  have he : Nat.Partrec.Code.ofNatCode (idx n) = d.curry n := Denumerable.ofNat_encode (d.curry n)
  have hj : idx n ∈ jump B ↔ n ∈ A := by
    rw [hc]
    change (∃ k, ((Nat.Partrec.Code.ofNatCode (idx n)).eval (Nat.pair (idx n)
      (Encodable.encode (initialBits B k)))).Dom) ↔
      ∃ k, (c.eval (Nat.pair n (Encodable.encode (initialBits B k)))).Dom
    have hd (a b v : ℕ) : d.eval (Nat.pair a (Nat.pair b v)) = c.eval (Nat.pair a v) := by
      have hpair : (Nat.Partrec.Code.pair .left (.comp .right .right)).eval
          (Nat.pair a (Nat.pair b v)) = Part.some (Nat.pair a v) := by
        change Nat.pair <$> Part.some (Nat.pair a (Nat.pair b v)).unpair.1 <*>
          ((Part.some (Nat.pair a (Nat.pair b v)).unpair.2).bind
            (fun x => Part.some x.unpair.2)) = _
        simp [Nat.unpair_pair, seq_eq_bind_map, Part.bind_eq_bind]
      change ((Nat.Partrec.Code.pair .left (.comp .right .right)).eval
        (Nat.pair a (Nat.pair b v))).bind c.eval = _
      rw [hpair]
      exact Part.bind_some (Nat.pair a v) (fun n => c.eval n)
    simp only [he, Nat.Partrec.Code.eval_curry, hd]
  by_cases hn : n ∈ A
  · simp [oracleBit, hn, hj.mpr hn]
  · have hn' : idx n ∉ jump B := fun hh => hn (hj.mp hh)
    simp [oracleBit, hn, hn']

private theorem reducible_compl {A B : Set ℕ} (h : SetTuringReducible A B) :
    SetTuringReducible Aᶜ B := by
  apply RecursiveIn.iff_nat.mpr
  have hA := RecursiveIn.iff_nat.mp h
  refine (total_comp
    (total_primrec (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)) hA).of_eq ?_
  intro n
  by_cases hn : n ∈ A <;> simp [oracleBit, hn]

private theorem ce_exists {C A : Set ℕ} (hC : SetTuringReducible C A) :
    SetComputablyEnumerableRelativeTo {n | ∃ y, Nat.pair n y ∈ C} A := by
  classical
  have h' : Nat.RecursiveIn {fun n => Part.some (oracleBit A n)}
      (fun n => Part.some (1 - oracleBit C n)) :=
    total_comp (total_primrec (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id))
      (RecursiveIn.iff_nat.mp hC)
  have hs := recursiveIn_domain h'.rfind
  have he : {n | (Nat.rfind (fun i =>
      (Part.some (1 - oracleBit C (Nat.pair n i))).map fun m => decide (m = 0))).Dom} =
      {n | ∃ y, Nat.pair n y ∈ C} := by
    ext n
    simp only [Set.mem_setOf_eq, Nat.rfind_dom, Part.map_some, Part.mem_some_iff]
    have hd (j : ℕ) : true = decide (1 - oracleBit C (Nat.pair n j) = 0) ↔
        Nat.pair n j ∈ C := by
      by_cases hj : Nat.pair n j ∈ C <;> simp [oracleBit, hj]
    constructor
    · rintro ⟨k, hk, _⟩
      exact ⟨k, (hd k).mp (Part.mem_some_iff.mp hk)⟩
    · intro hk
      refine ⟨Nat.find hk, Part.mem_some_iff.mpr ((hd _).mpr (Nat.find_spec hk)), fun {j} hj => ?_⟩
      have hneg : Nat.pair n j ∉ C := Nat.find_min hk hj
      simp [oracleBit, hneg]
  rw [← he]
  exact hs

private theorem reducible_exists_jump {C A : Set ℕ} (hC : SetTuringReducible C A) :
    SetTuringReducible {n | ∃ y, Nat.pair n y ∈ C} (jump A) :=
  ce_reducible_jump (ce_exists hC)

private theorem reducible_forall_jump {C A : Set ℕ} (hC : SetTuringReducible C A) :
    SetTuringReducible {n | ∀ y, Nat.pair n y ∈ C} (jump A) := by
  have h := reducible_compl (reducible_exists_jump (reducible_compl hC))
  have e : {n | ∃ y, Nat.pair n y ∈ Cᶜ}ᶜ = {n | ∀ y, Nat.pair n y ∈ C} := by
    classical
    ext n
    simp
  rwa [e] at h

private theorem jump_increasing (A : Set ℕ) : SetTuringReducible A (jump A) :=
  ce_reducible_jump (ce_of_reducible (TuringReducible.refl _))

private theorem jump_strict (A : Set ℕ) : ¬ SetTuringReducible (jump A) A := by
  intro h
  have hj : Nat.RecursiveIn {fun n => Part.some (oracleBit A n)}
      (fun n => Part.some (oracleBit (jump A) n)) := RecursiveIn.iff_nat.mp h
  obtain ⟨c, hc⟩ := ce_of_zero hj
  let e := Encodable.encode c
  have he : Nat.Partrec.Code.ofNatCode e = c := Denumerable.ofNat_encode c
  have j : e ∈ jump A ↔ ∃ length : ℕ, (c.eval (Nat.pair e
      (Encodable.encode ((List.range length).map (oracleBit A))))).Dom := by
    change (∃ length : ℕ, ((Nat.Partrec.Code.ofNatCode e).eval (Nat.pair e
      (Encodable.encode ((List.range length).map (oracleBit A))))).Dom) ↔ _
    rw [he]
  have hh := (hc e).trans j.symm
  change oracleBit (jump A) e = 0 ↔ e ∈ jump A at hh
  by_cases hmem : e ∈ jump A <;> simp_all [oracleBit]

private noncomputable def chooseLeast (C : Set ℕ) (n : ℕ) : Part ℕ := by
  classical
  exact ⟨∃ y, Nat.pair n y ∈ C, fun h => Nat.find h⟩

private theorem mem_chooseLeast {C : Set ℕ} {n y : ℕ} :
    y ∈ chooseLeast C n ↔ Nat.pair n y ∈ C ∧ ∀ z < y, Nat.pair n z ∉ C := by
  classical
  change (∃ h : ∃ z, Nat.pair n z ∈ C, Nat.find h = y) ↔ _
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨Nat.find_spec h, fun z hz => Nat.find_min h hz⟩
  · rintro ⟨hy, hlt⟩
    let h : ∃ z, Nat.pair n z ∈ C := ⟨y, hy⟩
    exact ⟨h, le_antisymm (Nat.find_min' h hy)
      (le_of_not_gt fun h' => hlt _ h' (Nat.find_spec h))⟩

private noncomputable def countChoices (C : Set ℕ) (n y : ℕ) : ℕ :=
  ∑ i ∈ Finset.range y, oracleBit C (Nat.pair n i)

private theorem countChoices_eq_zero {C : Set ℕ} {n y : ℕ} :
    countChoices C n y = 0 ↔ ∀ i < y, Nat.pair n i ∉ C := by
  classical
  simp [countChoices, Finset.sum_eq_zero_iff, oracleBit]

private theorem graph_chooseLeast {C A : Set ℕ} (hC : SetTuringReducible C A) :
    SetTuringReducible (graph (chooseLeast C)) A := by
  apply RecursiveIn.iff_nat.mpr
  let O : Set (ℕ →. ℕ) := {fun n => Part.some (oracleBit A n)}
  have hC' : Nat.RecursiveIn O (fun n => Part.some (oracleBit C n)) :=
    RecursiveIn.iff_nat.mp hC
  have hi : Primrec (fun n : ℕ => (Nat.unpair (Nat.unpair n).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have ha : Primrec (fun n : ℕ => (Nat.unpair (Nat.unpair n).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hq := Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair) hi
  have hadd : Nat.RecursiveIn O (fun n : ℕ => Part.some ((Nat.unpair n).1 + (Nat.unpair n).2)) :=
    total_primrec (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))
  have hstep : Nat.RecursiveIn O (fun p : ℕ => Part.some
      (p.unpair.2.unpair.2 + oracleBit C (Nat.pair p.unpair.1 p.unpair.2.unpair.1))) := by
    refine (total_comp hadd (total_pair (total_primrec ha)
      (total_comp hC' (total_primrec hq)))).of_eq fun n => ?_
    rw [Nat.unpair_pair]
  have hcount : Nat.RecursiveIn O (fun n => Part.some (countChoices C n.unpair.1 n.unpair.2)) := by
    refine (Nat.RecursiveIn.zero.prec hstep).of_eq fun n => ?_
    cases he : Nat.unpair n with
    | mk a b =>
      simp only [he]
      clear he n
      induction b with
      | zero =>
        have hz : countChoices C a 0 = 0 := by simp [countChoices]
        change (0 : Part ℕ) = Part.some (countChoices C a 0)
        rw [hz]
        rfl
      | succ b ih =>
        dsimp only [Part.bind_eq_bind] at ih ⊢
        simp only [Nat.unpair_pair] at ih ⊢
        rw [ih, Part.bind_some]
        congr 1
        exact (Finset.sum_range_succ _ _).symm
  have hgap := total_comp
    (total_primrec (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)) hcount
  have hmul : Nat.RecursiveIn O (fun n : ℕ => Part.some ((Nat.unpair n).1 * (Nat.unpair n).2)) :=
    total_primrec (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))
  refine (total_comp hmul (total_pair hC' hgap)).of_eq fun n => ?_
  have hp : Nat.pair n.unpair.1 n.unpair.2 = n := Nat.pair_unpair n
  have hg : n ∈ graph (chooseLeast C) ↔ n ∈ C ∧ countChoices C n.unpair.1 n.unpair.2 = 0 := by
    change n.unpair.2 ∈ chooseLeast C n.unpair.1 ↔ _
    rw [mem_chooseLeast, hp, countChoices_eq_zero]
  by_cases hn : n ∈ C
  · by_cases hz : countChoices C n.unpair.1 n.unpair.2 = 0
    · simp [oracleBit, hn, hz, hg]
    · have hsub : 1 - countChoices C n.unpair.1 n.unpair.2 = 0 := by omega
      simp [oracleBit, hn, hsub, hg, hz]
  · simp [oracleBit, hn, hg]

open FirstOrder.Language in
section

private abbrev modelZero (M : Type) [arith.Structure M] : M :=
  Structure.funMap (L := arith) ArithFunction.zero Fin.elim0

private abbrev modelSucc {M : Type} [arith.Structure M] (x : M) : M :=
  Structure.funMap (L := arith) ArithFunction.succ ![x]

private abbrev modelAdd {M : Type} [arith.Structure M] (x y : M) : M :=
  Structure.funMap (L := arith) ArithFunction.add ![x, y]

private abbrev modelMul {M : Type} [arith.Structure M] (x y : M) : M :=
  Structure.funMap (L := arith) ArithFunction.mul ![x, y]

private abbrev modelLe {M : Type} [arith.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := arith) ArithRelation.le ![x, y]

private theorem interpret_zero {α M : Type} [arith.Structure M] (v : α → M) :
    (zeroTerm : arith.Term α).realize v = modelZero M := by
  change Structure.funMap (L := arith) ArithFunction.zero
    (fun i : Fin 0 => (Fin.elim0 i : arith.Term α).realize v) = _
  exact congrArg (Structure.funMap (L := arith) ArithFunction.zero)
    (Subsingleton.elim _ _)

private theorem interpret_succ {α M : Type} [arith.Structure M] (v : α → M)
    (t : arith.Term α) : (succTerm t).realize v = modelSucc (t.realize v) := by
  change Structure.funMap (L := arith) ArithFunction.succ
    (fun i => (![t] i).realize v) = _
  congr 1
  funext i
  fin_cases i
  rfl

private theorem interpret_add {α M : Type} [arith.Structure M] (v : α → M)
    (s t : arith.Term α) :
    (addTerm s t).realize v = modelAdd (s.realize v) (t.realize v) := by
  change Structure.funMap (L := arith) ArithFunction.add
    (fun i => (![s, t] i).realize v) = _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem interpret_mul {α M : Type} [arith.Structure M] (v : α → M)
    (s t : arith.Term α) :
    (mulTerm s t).realize v = modelMul (s.realize v) (t.realize v) := by
  change Structure.funMap (L := arith) ArithFunction.mul
    (fun i => (![s, t] i).realize v) = _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem interpret_le {α M : Type} [arith.Structure M] {n : ℕ}
    (v : α → M) (xs : Fin n → M) (s t : arith.Term (α ⊕ Fin n)) :
    (leFormula s t).Realize v xs ↔
      modelLe (s.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) := by
  change Structure.RelMap (L := arith) ArithRelation.le
    (fun i => (![s, t] i).realize (Sum.elim v xs)) ↔ _
  unfold modelLe
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

private structure RobinsonLaws (M : Type) [arith.Structure M] : Prop where
  succ_ne_zero : ∀ x : M, modelSucc x ≠ modelZero M
  succ_injective : Function.Injective (modelSucc (M := M))
  add_zero : ∀ x : M, modelAdd x (modelZero M) = x
  add_succ : ∀ x y : M, modelAdd x (modelSucc y) = modelSucc (modelAdd x y)
  mul_zero : ∀ x : M, modelMul x (modelZero M) = modelZero M
  mul_succ : ∀ x y : M, modelMul x (modelSucc y) = modelAdd (modelMul x y) x
  le_iff : ∀ x y : M, modelLe x y ↔ ∃ z : M, modelAdd z x = y

private theorem realize_alls_of_entails {T : arith.Theory} (M : Theory.ModelType.{0, 0, 0} T)
    {n : ℕ} {φ : arith.BoundedFormula Empty n} (h : T ⊨ᵇ φ.alls) (xs : Fin n → M) :
    φ.Realize Empty.elim xs :=
  BoundedFormula.realize_alls.mp (h M Empty.elim Fin.elim0) xs

private theorem robinson_laws {T : arith.Theory}
    (hQ : ∀ ax ∈ robinson, T ⊨ᵇ ax) (M : Theory.ModelType.{0, 0, 0} T) : RobinsonLaws M := by
  let x₁ : arith.Term (Empty ⊕ Fin 1) := .var (.inr 0)
  let x₂ : arith.Term (Empty ⊕ Fin 2) := .var (.inr 0)
  let y₂ : arith.Term (Empty ⊕ Fin 2) := .var (.inr 1)
  let x₃ : arith.Term (Empty ⊕ Fin 3) := .var (.inr 0)
  let y₃ : arith.Term (Empty ⊕ Fin 3) := .var (.inr 1)
  let z₃ : arith.Term (Empty ⊕ Fin 3) := .var (.inr 2)
  have h₁ : T ⊨ᵇ ((succTerm x₁).bdEqual zeroTerm).not.alls :=
    hQ _ (by simp [robinson, x₁])
  have h₂ : T ⊨ᵇ (((succTerm x₂).bdEqual (succTerm y₂)).imp (x₂.bdEqual y₂)).alls :=
    hQ _ (by simp [robinson, x₂, y₂])
  have h₄ : T ⊨ᵇ ((addTerm x₁ zeroTerm).bdEqual x₁).alls :=
    hQ _ (by simp [robinson, x₁])
  have h₅ : T ⊨ᵇ ((addTerm x₂ (succTerm y₂)).bdEqual (succTerm (addTerm x₂ y₂))).alls :=
    hQ _ (by simp [robinson, x₂, y₂])
  have h₆ : T ⊨ᵇ ((mulTerm x₁ zeroTerm).bdEqual zeroTerm).alls :=
    hQ _ (by simp [robinson, x₁])
  have h₇ : T ⊨ᵇ ((mulTerm x₂ (succTerm y₂)).bdEqual (addTerm (mulTerm x₂ y₂) x₂)).alls :=
    hQ _ (by simp [robinson, x₂, y₂])
  have h₈ : T ⊨ᵇ ((leFormula x₂ y₂).iff ((addTerm z₃ x₃).bdEqual y₃).ex).alls :=
    hQ _ (by simp [robinson, x₂, y₂, x₃, y₃, z₃])
  refine ⟨fun x => ?_, fun {x y} => ?_, fun x => ?_, fun x y => ?_,
    fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · simpa [x₁, interpret_succ, interpret_zero] using
      (realize_alls_of_entails M h₁ ![x])
  · simpa [x₂, y₂, interpret_succ, BoundedFormula.realize_imp] using
      (realize_alls_of_entails M h₂ ![x, y])
  · simpa [x₁, interpret_add, interpret_zero] using (realize_alls_of_entails M h₄ ![x])
  · simpa [x₂, y₂, interpret_add, interpret_succ] using
      (realize_alls_of_entails M h₅ ![x, y])
  · simpa [x₁, interpret_mul, interpret_zero] using (realize_alls_of_entails M h₆ ![x])
  · simpa [x₂, y₂, interpret_mul, interpret_add, interpret_succ] using
      (realize_alls_of_entails M h₇ ![x, y])
  · have h := BoundedFormula.realize_iff.mp (realize_alls_of_entails M h₈ ![x, y])
    rw [BoundedFormula.realize_ex] at h
    simpa [x₂, y₂, x₃, y₃, z₃, interpret_le, interpret_add] using h

private def numVal (M : Type) [arith.Structure M] : ℕ → M
  | 0 => modelZero M
  | n + 1 => modelSucc (numVal M n)

private theorem realize_numeral {α M : Type} [arith.Structure M] (x : α → M) (n : ℕ) :
    (numeral n).realize x = numVal M n := by
  induction n with
  | zero => exact interpret_zero x
  | succ n ih =>
    change (succTerm (numeral n)).realize x = modelSucc (numVal M n)
    rw [interpret_succ, ih]

private theorem numVal_nat (n : ℕ) : numVal ℕ n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (numVal ℕ n).succ = n.succ
    rw [ih]

private theorem numVal_injective {M : Type} [arith.Structure M] (h : RobinsonLaws M) :
    Function.Injective (numVal M) := by
  intro a
  induction a with
  | zero =>
    intro b hab
    cases b with
    | zero => rfl
    | succ b => exact (h.succ_ne_zero _ hab.symm).elim
  | succ a ih =>
    intro b hab
    cases b with
    | zero => exact (h.succ_ne_zero _ hab).elim
    | succ b => exact congrArg Nat.succ (ih (h.succ_injective hab))

private theorem numVal_add {M : Type} [arith.Structure M] (h : RobinsonLaws M) (a b : ℕ) :
    modelAdd (numVal M a) (numVal M b) = numVal M (a + b) := by
  induction b with
  | zero => exact h.add_zero _
  | succ b ih =>
    change modelAdd _ (modelSucc (numVal M b)) = modelSucc (numVal M (a + b))
    rw [h.add_succ, ih]

private theorem numVal_mul {M : Type} [arith.Structure M] (h : RobinsonLaws M) (a b : ℕ) :
    modelMul (numVal M a) (numVal M b) = numVal M (a * b) := by
  induction b with
  | zero => exact h.mul_zero _
  | succ b ih =>
    rw [Nat.mul_succ, numVal, h.mul_succ, ih, numVal_add h]

private theorem add_numVal_le {M : Type} [arith.Structure M] (h : RobinsonLaws M)
    (z : M) {a b : ℕ} (e : modelAdd z (numVal M a) = numVal M b) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    rw [numVal, h.add_succ] at e
    cases b with
    | zero => exact (h.succ_ne_zero _ e).elim
    | succ b => exact Nat.succ_le_succ (ih (h.succ_injective e))

private theorem numVal_le {M : Type} [arith.Structure M] (h : RobinsonLaws M) (a b : ℕ) :
    modelLe (numVal M a) (numVal M b) ↔ a ≤ b := by
  rw [h.le_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact add_numVal_le h z hz
  · intro hab
    exact ⟨numVal M (b - a), by rw [numVal_add h, Nat.sub_add_cancel hab]⟩

private def numEmbedding {M : Type} [arith.Structure M] (h : RobinsonLaws M) :
    ℕ ↪[arith] M where
  toFun := numVal M
  inj' := numVal_injective h
  map_fun' := by
    intro n f xs
    cases f with
    | zero =>
      change numVal M 0 = Structure.funMap (L := arith) ArithFunction.zero (numVal M ∘ xs)
      rw [show numVal M ∘ xs = (Fin.elim0 : Fin 0 → M) from Subsingleton.elim _ _]
      rfl
    | succ =>
      change numVal M ((xs 0).succ) = Structure.funMap (L := arith) ArithFunction.succ (numVal M ∘ xs)
      have he : numVal M ∘ xs = ![numVal M (xs 0)] := by
        ext i
        fin_cases i
        rfl
      rw [he]
      rfl
    | add =>
      change numVal M (xs 0 + xs 1) = Structure.funMap (L := arith) ArithFunction.add (numVal M ∘ xs)
      have he : numVal M ∘ xs = ![numVal M (xs 0), numVal M (xs 1)] := by
        ext i
        fin_cases i <;> rfl
      rw [he]
      exact (numVal_add h _ _).symm
    | mul =>
      change numVal M (xs 0 * xs 1) = Structure.funMap (L := arith) ArithFunction.mul (numVal M ∘ xs)
      have he : numVal M ∘ xs = ![numVal M (xs 0), numVal M (xs 1)] := by
        ext i
        fin_cases i <;> rfl
      rw [he]
      exact (numVal_mul h _ _).symm
  map_rel' := by
    intro n r xs
    cases r
    change Structure.RelMap (L := arith) ArithRelation.le (numVal M ∘ xs) ↔ xs 0 ≤ xs 1
    have he : numVal M ∘ xs = ![numVal M (xs 0), numVal M (xs 1)] := by
      ext i
      fin_cases i <;> rfl
    rw [he]
    exact numVal_le h _ _

private theorem omega_realize_all {T : arith.Theory}
    (hc : ∀ φ : arith.Sentence, T ⊨ᵇ φ ∨ T ⊨ᵇ φ.not) (ho : OmegaConsistent T)
    (ψ : arith.Formula (Fin 1))
    (hn : ∀ (M : Theory.ModelType.{0, 0, 0} T) (n : ℕ), ψ.Realize (fun _ => numVal M n))
    (M : Theory.ModelType.{0, 0, 0} T) (x : M) : ψ.Realize (fun _ => x) := by
  classical
  let bad : arith.Sentence :=
    (BoundedFormula.relabel (Sum.inr : Fin 1 → Empty ⊕ Fin 1) ψ.not).ex
  have no_bad : ¬(T ⊨ᵇ bad) := by
    intro hb
    apply ho ψ.not
    refine ⟨hb, fun n N v xs => ?_⟩
    rw [BoundedFormula.realize_not, BoundedFormula.realize_subst, BoundedFormula.realize_not]
    simp only [realize_numeral, Formula.boundedFormula_realize_eq_realize, not_not]
    exact hn N n
  have hneg := (hc bad).resolve_left no_bad
  apply Classical.byContradiction
  intro hx
  apply (Sentence.realize_not M).mp (Theory.models_sentence_iff.mp hneg M)
  change BoundedFormula.Realize bad (default : Empty → M) (default : Fin 0 → M)
  apply BoundedFormula.realize_ex.mpr
  refine ⟨x, ?_⟩
  rw [Formula.realize_relabel_sumInr, Formula.realize_not]
  have he : Fin.snoc (default : Fin 0 → M) x = fun _ => x := by
    funext i
    fin_cases i
    rfl
  simpa only [he] using hx

private def fixParameters {α : Type} {n : ℕ} (φ : arith.BoundedFormula α (n + 1))
    (v : α → ℕ) (w : Fin n → ℕ) : arith.Formula (Fin 1) :=
  φ.toFormula.subst (Sum.elim (fun i => numeral (v i))
    (Fin.lastCases (.var 0) (fun i => numeral (w i))))

private theorem realize_fixParameters {α M : Type} [arith.Structure M] {n : ℕ}
    (φ : arith.BoundedFormula α (n + 1)) (v : α → ℕ) (w : Fin n → ℕ) (x : M) :
    (fixParameters φ v w).Realize (fun _ => x) ↔
      φ.Realize (numVal M ∘ v) (Fin.snoc (numVal M ∘ w) x) := by
  unfold fixParameters Formula.Realize
  rw [BoundedFormula.realize_subst, Formula.boundedFormula_realize_eq_realize,
    BoundedFormula.realize_toFormula]
  have hleft : (fun i : α => (numeral (v i) : arith.Term (Fin 1)).realize (fun _ => x)) =
      numVal M ∘ v := by
    funext i
    exact realize_numeral _ _
  have hright : (fun i : Fin (n + 1) =>
      (Fin.lastCases (motive := fun _ => arith.Term (Fin 1)) (.var 0) (fun j => numeral (w j)) i).realize
        (fun _ => x)) = Fin.snoc (numVal M ∘ w) x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Term.realize]
    · simp [realize_numeral, Function.comp_def]
  change φ.Realize _ _ ↔ _
  simpa only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, hleft, hright]

private theorem realize_standard_of_complete {T : arith.Theory}
    (hQ : ∀ ax ∈ robinson, T ⊨ᵇ ax)
    (hc : ∀ φ : arith.Sentence, T ⊨ᵇ φ ∨ T ⊨ᵇ φ.not) (ho : OmegaConsistent T)
    {α : Type} {n : ℕ} (φ : arith.BoundedFormula α n)
    (M : Theory.ModelType.{0, 0, 0} T) (v : α → ℕ) (w : Fin n → ℕ) :
    φ.Realize (numVal M ∘ v) (numVal M ∘ w) ↔ φ.Realize v w := by
  induction φ generalizing M with
  | falsum => rfl
  | equal t s =>
    let e := numEmbedding (robinson_laws hQ M)
    change t.realize (Sum.elim (numVal M ∘ v) (numVal M ∘ w)) =
      s.realize (Sum.elim (numVal M ∘ v) (numVal M ∘ w)) ↔ _
    rw [show Sum.elim (numVal M ∘ v) (numVal M ∘ w) =
      e ∘ Sum.elim v w by funext i; cases i <;> rfl, HomClass.realize_term, HomClass.realize_term]
    exact e.injective.eq_iff
  | rel R ts =>
    let e := numEmbedding (robinson_laws hQ M)
    change Structure.RelMap R (fun i => (ts i).realize
      (Sum.elim (numVal M ∘ v) (numVal M ∘ w))) ↔ _
    rw [show Sum.elim (numVal M ∘ v) (numVal M ∘ w) =
      e ∘ Sum.elim v w by funext i; cases i <;> rfl]
    simp only [HomClass.realize_term]
    exact StrongHomClass.map_rel e R _
  | imp a b iha ihb =>
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, iha, ihb]
  | all φ ih =>
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    have hsnoc (N : Theory.ModelType.{0, 0, 0} T) (k : ℕ) :
        Fin.snoc (numVal N ∘ w) (numVal N k) = numVal N ∘ Fin.snoc w k := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
    constructor
    · intro h k
      apply (ih M (Fin.snoc w k)).mp
      rw [← hsnoc]
      exact h _
    · intro h x
      apply (realize_fixParameters φ v w x).mp
      apply omega_realize_all hc ho
      intro N k
      apply (realize_fixParameters φ v w _).mpr
      rw [hsnoc]
      exact (ih N (Fin.snoc w k)).mpr (h k)

private theorem entails_standard_of_complete {T : arith.Theory}
    (hQ : ∀ ax ∈ robinson, T ⊨ᵇ ax)
    (hc : ∀ φ : arith.Sentence, T ⊨ᵇ φ ∨ T ⊨ᵇ φ.not) (ho : OmegaConsistent T)
    (φ : arith.Sentence) : (T ⊨ᵇ φ) ↔ ℕ ⊨ φ := by
  have hne : Nonempty (Theory.ModelType.{0, 0, 0} T) := by
    apply Classical.byContradiction
    intro hn
    have hall (ψ : arith.Sentence) : T ⊨ᵇ ψ :=
      Theory.models_sentence_iff.mpr fun M => (hn ⟨M⟩).elim
    exact ho (⊥ : arith.Formula (Fin 1)) ⟨hall _, fun _ => hall _⟩
  have hr (M : Theory.ModelType.{0, 0, 0} T) : M ⊨ φ ↔ ℕ ⊨ φ := by
    have hs := realize_standard_of_complete hQ hc ho φ M Empty.elim Fin.elim0
    rw [show numVal M ∘ (Empty.elim : Empty → ℕ) = Empty.elim from Subsingleton.elim _ _,
      show numVal M ∘ (Fin.elim0 : Fin 0 → ℕ) = Fin.elim0 from Subsingleton.elim _ _] at hs
    have eM : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    have eN : @default (Empty → ℕ) Unique.instInhabited = Empty.elim := Subsingleton.elim _ _
    unfold Sentence.Realize
    simpa only [Formula.boundedFormula_realize_eq_realize, ← eM, ← eN] using hs
  rw [Theory.models_sentence_iff]
  exact ⟨fun h => hne.elim fun M => (hr M).mp (h M), fun h M => (hr M).mpr h⟩

private def ArithmeticPredicate {α : Type} (P : (α → ℕ) → Prop) : Prop :=
  ∃ φ : arith.Formula α, ∀ v, φ.Realize v ↔ P v

private theorem ap_iff {α : Type} {P Q : (α → ℕ) → Prop}
    (h : ArithmeticPredicate P) (e : ∀ v, P v ↔ Q v) : ArithmeticPredicate Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun v => (hφ v).trans (e v)⟩

private theorem ap_not {α : Type} {P : (α → ℕ) → Prop}
    (h : ArithmeticPredicate P) : ArithmeticPredicate (fun v => ¬P v) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.not, fun v => Formula.realize_not.trans (not_congr (hφ v))⟩

private theorem ap_and {α : Type} {P Q : (α → ℕ) → Prop}
    (h : ArithmeticPredicate P) (j : ArithmeticPredicate Q) :
    ArithmeticPredicate (fun v => P v ∧ Q v) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := j
  exact ⟨φ ⊓ ψ, fun v => Formula.realize_inf.trans (and_congr (hφ v) (hψ v))⟩

private theorem ap_or {α : Type} {P Q : (α → ℕ) → Prop}
    (h : ArithmeticPredicate P) (j : ArithmeticPredicate Q) :
    ArithmeticPredicate (fun v => P v ∨ Q v) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := j
  exact ⟨φ ⊔ ψ, fun v => Formula.realize_sup.trans (or_congr (hφ v) (hψ v))⟩

private theorem ap_relabel {α β : Type} {P : (α → ℕ) → Prop}
    (h : ArithmeticPredicate P) (f : α → β) :
    ArithmeticPredicate (fun v => P (v ∘ f)) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.relabel f, fun v => Formula.realize_relabel.trans (hφ (v ∘ f))⟩

private theorem ap_subst {α β : Type} {P : (α → ℕ) → Prop}
    (h : ArithmeticPredicate P) (f : α → arith.Term β) :
    ArithmeticPredicate (fun v => P (fun a => (f a).realize v)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.subst f, fun v => ?_⟩
  simp only [Formula.Realize, BoundedFormula.realize_subst]
  exact hφ _

private def bindVariable {α : Type} : Option α → α ⊕ Fin 1
  | none => .inr 0
  | some a => .inl a

private theorem ap_ex {α : Type} {P : (Option α → ℕ) → Prop}
    (h : ArithmeticPredicate P) :
    ArithmeticPredicate (fun v : α → ℕ => ∃ n : ℕ, P (fun a => a.elim n v)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨(BoundedFormula.relabel bindVariable φ).ex, fun v => ?_⟩
  change BoundedFormula.Realize ((BoundedFormula.relabel bindVariable φ).ex) v
    (default : Fin 0 → ℕ) ↔ _
  rw [BoundedFormula.realize_ex]
  apply exists_congr
  intro n
  rw [BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize]
  have hv : Sum.elim v (Fin.snoc (default : Fin 0 → ℕ) n ∘ Fin.castAdd 0) ∘
      bindVariable = fun a => a.elim n v := by
    funext a
    cases a
    · change (Fin.snoc (default : Fin 0 → ℕ) n : Fin 1 → ℕ) (Fin.castAdd 0 (0 : Fin 1)) = n
      rfl
    · rfl
  exact hv ▸ hφ _

private theorem ap_all {α : Type} {P : (Option α → ℕ) → Prop}
    (h : ArithmeticPredicate P) :
    ArithmeticPredicate (fun v : α → ℕ => ∀ n : ℕ, P (fun a => a.elim n v)) :=
  ap_iff (ap_not (ap_ex (ap_not h))) fun _ => not_exists_not

private theorem ap_eq {α : Type} (s t : arith.Term α) :
    ArithmeticPredicate (fun v => s.realize v = t.realize v) :=
  ⟨s.equal t, fun _ => Formula.realize_equal⟩

private theorem ap_le {α : Type} (s t : arith.Term α) :
    ArithmeticPredicate (fun v => s.realize v ≤ t.realize v) :=
  ⟨Relations.formula₂ (L := arith) ArithRelation.le s t, fun _ =>
    Formula.realize_rel₂.trans Iff.rfl⟩

private theorem nat_realize_zero {α : Type} (v : α → ℕ) :
    (zeroTerm : arith.Term α).realize v = 0 := rfl

private theorem nat_realize_succ {α : Type} (t : arith.Term α) (v : α → ℕ) :
    (succTerm t).realize v = (t.realize v).succ := rfl

private theorem nat_realize_add {α : Type} (s t : arith.Term α) (v : α → ℕ) :
    (addTerm s t).realize v = s.realize v + t.realize v := rfl

private theorem nat_realize_mul {α : Type} (s t : arith.Term α) (v : α → ℕ) :
    (mulTerm s t).realize v = s.realize v * t.realize v := rfl

private theorem ap_pair {α : Type} (s t u : arith.Term α) :
    ArithmeticPredicate (fun v => Nat.pair (s.realize v) (t.realize v) = u.realize v) := by
  let sq (t : arith.Term α) := mulTerm t t
  refine ap_iff (ap_or
    (ap_and (ap_le (succTerm s) t) (ap_eq (addTerm (sq t) s) u))
    (ap_and (ap_le t s) (ap_eq (addTerm (addTerm (sq s) s) t) u))) ?_
  intro v
  simp only [sq, nat_realize_succ, nat_realize_add, nat_realize_mul, Nat.succ_le_iff, Nat.pair]
  by_cases h : s.realize v < t.realize v
  · simp [h, Nat.not_le_of_lt h]
  · simp [h, Nat.le_of_not_gt h]

private def embedTerm {α : Type} (t : arith.Term α) : arith.Term (Option α) :=
  t.relabel some

private theorem realize_embedTerm {α : Type} (t : arith.Term α)
    (v : α → ℕ) (n : ℕ) :
    (embedTerm t).realize (fun a => a.elim n v) = t.realize v := by
  rw [embedTerm, Term.realize_relabel]
  rfl

private theorem ap_remainder {α : Type} (s t r : arith.Term α) :
    ArithmeticPredicate (fun v => r.realize v < t.realize v ∧
      r.realize v = s.realize v % t.realize v) := by
  have hm := ap_ex (ap_eq (embedTerm s)
    (addTerm (embedTerm r) (mulTerm (embedTerm t) (.var none))))
  refine ap_iff (ap_and (ap_le (succTerm r) t) hm) ?_
  intro v
  simp only [nat_realize_succ, Nat.succ_le_iff, nat_realize_mul, nat_realize_add,
    realize_embedTerm, Term.realize_var, Option.elim_none, Option.elim_some]
  apply and_congr_right
  intro hlt
  constructor
  · rintro ⟨k, e⟩
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · intro hr
    exact ⟨s.realize v / t.realize v, by rw [hr, Nat.mod_add_div]⟩

private theorem ap_beta {α : Type} (n i y : arith.Term α) :
    ArithmeticPredicate (fun v => Nat.beta (n.realize v) (i.realize v) = y.realize v) := by
  let A : arith.Term (Option (Option α)) := .var none
  let B : arith.Term (Option (Option α)) := .var (some none)
  let lift (t : arith.Term α) : arith.Term (Option (Option α)) := embedTerm (embedTerm t)
  refine ap_iff (ap_ex (ap_ex (ap_and (ap_pair A B (lift n))
    (ap_remainder A (succTerm (mulTerm (succTerm (lift i)) B)) (lift y))))) ?_
  intro v
  simp only [A, B, lift, nat_realize_succ, nat_realize_mul, realize_embedTerm,
    Term.realize_var, Option.elim_none, Option.elim_some, Nat.beta]
  constructor
  · rintro ⟨b, a, hab, _, he⟩
    have hu := congrArg Nat.unpair hab
    rw [Nat.unpair_pair] at hu
    rw [← hu]
    exact he.symm
  · intro e
    refine ⟨(n.realize v).unpair.2, (n.realize v).unpair.1, Nat.pair_unpair _, ?_, e.symm⟩
    rw [← e]
    exact Nat.mod_lt _ (Nat.zero_lt_succ _)

private theorem exists_beta_of_sequence (f : ℕ → ℕ) (n : ℕ) :
    ∃ l : ℕ, ∀ j < n, Nat.beta l j = f j := by
  refine ⟨Nat.unbeta (List.ofFn fun j : Fin n => f j), fun j hj => ?_⟩
  simpa using Nat.beta_unbeta_coe (List.ofFn fun j : Fin n => f j)
    ⟨j, by simpa using hj⟩


private def RepresentsFunction (f : ℕ → ℕ) : Prop :=
  ∀ {α : Type} (s t : arith.Term α), ArithmeticPredicate
    (fun v => f (s.realize v) = t.realize v)

private theorem ap_let {α : Type} {P : (Option α → ℕ) → Prop} {f : (α → ℕ) → ℕ}
    (hf : ArithmeticPredicate (fun v : Option α → ℕ => f (v ∘ some) = v none))
    (hP : ArithmeticPredicate P) :
    ArithmeticPredicate (fun v => P (fun a => a.elim (f v) v)) := by
  refine ap_iff (ap_ex (ap_and hf hP)) ?_
  intro v
  simp only [Function.comp_def, Option.elim_none, Option.elim_some]
  exact ⟨fun ⟨k, hk, h⟩ => hk.symm ▸ h, fun h => ⟨f v, rfl, h⟩⟩

private theorem rep_left : RepresentsFunction (fun n => n.unpair.1) := by
  intro α s t
  refine ap_iff (ap_ex (ap_pair (embedTerm t) (.var none) (embedTerm s))) ?_
  intro v
  simp only [realize_embedTerm, Term.realize_var, Option.elim_none]
  constructor
  · rintro ⟨b, e⟩
    have := congrArg (fun n => n.unpair.1) e
    simpa using this.symm
  · intro e
    exact ⟨(s.realize v).unpair.2, e ▸ Nat.pair_unpair (s.realize v)⟩

private theorem rep_right : RepresentsFunction (fun n => n.unpair.2) := by
  intro α s t
  refine ap_iff (ap_ex (ap_pair (.var none) (embedTerm t) (embedTerm s))) ?_
  intro v
  simp only [realize_embedTerm, Term.realize_var, Option.elim_none]
  constructor
  · rintro ⟨a, e⟩
    have := congrArg (fun n => n.unpair.2) e
    simpa using this.symm
  · intro e
    exact ⟨(s.realize v).unpair.1, e ▸ Nat.pair_unpair (s.realize v)⟩

private theorem rep_pair {f g : ℕ → ℕ} (hf : RepresentsFunction f)
    (hg : RepresentsFunction g) : RepresentsFunction (fun n => Nat.pair (f n) (g n)) := by
  intro α s t
  have hinner : ArithmeticPredicate (fun v : Option α → ℕ =>
      Nat.pair (v none) (g ((embedTerm s).realize v)) = (embedTerm t).realize v) := by
    refine ap_iff (ap_let (f := fun v => g ((embedTerm s).realize v))
      (ap_iff (hg (embedTerm (embedTerm s)) (.var none)) (fun _ => by simp only [embedTerm, Term.realize_relabel, Term.realize_var, nat_realize_succ, nat_realize_zero]))
      (ap_pair (.var (some none)) (.var none) (embedTerm (embedTerm t)))) ?_
    intro v
    simp only [realize_embedTerm, Term.realize_var, Option.elim_none, Option.elim_some]
  refine ap_iff (ap_let (f := fun v => f (s.realize v))
    (ap_iff (hf (embedTerm s) (.var none)) (fun _ => by simp only [embedTerm, Term.realize_relabel, Term.realize_var, nat_realize_succ, nat_realize_zero])) hinner) ?_
  intro v
  simp only [realize_embedTerm, Term.realize_var, Option.elim_none, Option.elim_some]

private theorem rep_comp {f g : ℕ → ℕ} (hf : RepresentsFunction f)
    (hg : RepresentsFunction g) : RepresentsFunction (f ∘ g) := by
  intro α s t
  refine ap_iff
    (ap_let (f := fun v => g (s.realize v)) (ap_iff (hg (embedTerm s) (.var none)) (fun _ => by simp only [embedTerm, Term.realize_relabel, Term.realize_var, nat_realize_succ, nat_realize_zero]))
      (hf (.var none) (embedTerm t))) ?_
  intro v
  simp only [realize_embedTerm, Term.realize_var, Option.elim_none, Function.comp_def]

private theorem beta_steps_iff (f g : ℕ → ℕ) (a n y : ℕ) :
    (∃ b : ℕ, Nat.beta b 0 = f a ∧ Nat.beta b n = y ∧
      ∀ j < n, Nat.beta b (j + 1) = g (Nat.pair a (Nat.pair j (Nat.beta b j)))) ↔
      n.rec (f a) (fun j x => g (Nat.pair a (Nat.pair j x))) = y := by
  let r (i : ℕ) : ℕ := i.rec (f a) (fun j x => g (Nat.pair a (Nat.pair j x)))
  constructor
  · rintro ⟨b, h₀, hₙ, hs⟩
    have he (i : ℕ) : i ≤ n → Nat.beta b i = r i := by
      induction i with
      | zero => exact fun _ => h₀
      | succ i ih =>
        intro hi
        rw [hs i (Nat.lt_of_succ_le hi), ih (Nat.le_of_succ_le hi)]
    exact (he n le_rfl).symm.trans hₙ
  · intro he
    obtain ⟨b, hb⟩ := exists_beta_of_sequence r (n + 1)
    exact ⟨b, hb 0 (Nat.zero_lt_succ n), (hb n (Nat.lt_succ_self n)).trans he,
      fun j hj => by rw [hb _ (Nat.succ_lt_succ hj), hb _ (Nat.lt.step hj)]⟩


private theorem ap_imp {α : Type} {P Q : (α → ℕ) → Prop}
    (h : ArithmeticPredicate P) (j : ArithmeticPredicate Q) :
    ArithmeticPredicate (fun v => P v → Q v) :=
  ap_iff (ap_or (ap_not h) j) fun _ => imp_iff_not_or.symm

private theorem ap_apply_pair {α : Type} {f : ℕ → ℕ} (hf : RepresentsFunction f)
    (a b y : arith.Term α) :
    ArithmeticPredicate (fun v => f (Nat.pair (a.realize v) (b.realize v)) = y.realize v) := by
  refine ap_iff (ap_let
    (f := fun v => Nat.pair (a.realize v) (b.realize v))
    (ap_iff (ap_pair (embedTerm a) (embedTerm b) (.var none)) (fun _ => by simp only [embedTerm, Term.realize_relabel, Term.realize_var, nat_realize_succ, nat_realize_zero]))
    (hf (.var none) (embedTerm y))) ?_
  intro v
  simp only [realize_embedTerm, Term.realize_var, Option.elim_none]

private theorem ap_step {α : Type} {g : ℕ → ℕ} (hg : RepresentsFunction g)
    (a l j : arith.Term α) :
    ArithmeticPredicate (fun v => Nat.beta (l.realize v) ((j.realize v).succ) =
      g (Nat.pair (a.realize v) (Nat.pair (j.realize v) (Nat.beta (l.realize v) (j.realize v))))) := by
  let E (t : arith.Term α) := embedTerm (embedTerm t)
  have hmid : ArithmeticPredicate (fun v : Option (Option α) → ℕ =>
      g (Nat.pair ((E a).realize v) (Nat.pair ((E j).realize v) (v (some none)))) = v none) := by
    refine ap_iff (ap_let
      (f := fun v => Nat.pair ((E j).realize v) (v (some none)))
      (ap_iff (ap_pair (embedTerm (E j)) (.var (some (some none))) (.var none))
        (fun _ => by simp only [E, embedTerm, Term.realize_relabel, Term.realize_var, nat_realize_succ, nat_realize_zero, Function.comp_apply]))
      (ap_apply_pair hg (embedTerm (E a)) (.var none) (.var (some none)))) ?_
    intro v
    simp only [realize_embedTerm, Term.realize_var, Option.elim_none, Option.elim_some]
  have hl : ArithmeticPredicate (fun v : Option α → ℕ =>
      g (Nat.pair ((embedTerm a).realize v)
        (Nat.pair ((embedTerm j).realize v) (v none))) =
          Nat.beta ((embedTerm l).realize v) (((embedTerm j).realize v).succ)) := by
    refine ap_iff (ap_let
      (f := fun v => Nat.beta ((embedTerm l).realize v) (((embedTerm j).realize v).succ))
      (ap_iff (ap_beta (E l) (succTerm (E j)) (.var none)) (fun _ => by simp only [E, embedTerm, Term.realize_relabel, Term.realize_var, nat_realize_succ, nat_realize_zero, Function.comp_apply])) hmid) ?_
    intro v
    simp only [E, realize_embedTerm, Option.elim_none, Option.elim_some]
  refine ap_iff (ap_let
    (f := fun v => Nat.beta (l.realize v) (j.realize v))
    (ap_iff (ap_beta (embedTerm l) (embedTerm j) (.var none)) (fun _ => by simp only [E, embedTerm, Term.realize_relabel, Term.realize_var, nat_realize_succ, nat_realize_zero, Function.comp_apply])) hl) ?_
  intro v
  simp only [realize_embedTerm, Option.elim_none, eq_comm]

private theorem ap_start {α : Type} {f : ℕ → ℕ} (hf : RepresentsFunction f)
    (a l : arith.Term α) :
    ArithmeticPredicate (fun v => Nat.beta (l.realize v) 0 = f (a.realize v)) := by
  refine ap_iff (ap_let (f := fun v => Nat.beta (l.realize v) 0)
    (ap_iff (ap_beta (embedTerm l) zeroTerm (.var none)) (fun _ => by simp only [embedTerm, Term.realize_relabel, Term.realize_var, nat_realize_succ, nat_realize_zero]))
    (hf (embedTerm a) (.var none))) ?_
  intro v
  simp only [realize_embedTerm, Term.realize_var, Option.elim_none, eq_comm]

private theorem ap_recursion {α : Type} {f g : ℕ → ℕ}
    (hf : RepresentsFunction f) (hg : RepresentsFunction g) (a n y : arith.Term α) :
    ArithmeticPredicate (fun v => (n.realize v).rec (f (a.realize v))
      (fun j x => g (Nat.pair (a.realize v) (Nat.pair j x))) = y.realize v) := by
  let l : arith.Term (Option α) := .var none
  let j : arith.Term (Option (Option α)) := .var none
  refine ap_iff (ap_ex (ap_and (ap_start hf (embedTerm a) l)
    (ap_and (ap_beta l (embedTerm n) (embedTerm y)) (ap_all
      (ap_imp (ap_le (succTerm j) (embedTerm (embedTerm n)))
        (ap_step hg (embedTerm (embedTerm a)) (embedTerm l) j)))))) ?_
  intro v
  simp only [l, j, realize_embedTerm, Term.realize_var, Option.elim_none,
    Option.elim_some, nat_realize_succ, Nat.succ_le_iff]
  exact beta_steps_iff f g _ _ _

private theorem rep_prec {f g : ℕ → ℕ} (hf : RepresentsFunction f)
    (hg : RepresentsFunction g) : RepresentsFunction
      (Nat.unpaired fun a n => n.rec (f a) fun j x => g (Nat.pair a (Nat.pair j x))) := by
  intro α s t
  let a : arith.Term (Option (Option α)) := .var (some none)
  let n : arith.Term (Option (Option α)) := .var none
  have h : ArithmeticPredicate (fun v : Option α → ℕ =>
      ((embedTerm s).realize v).unpair.2.rec (f (v none))
        (fun j x => g (Nat.pair (v none) (Nat.pair j x))) = (embedTerm t).realize v) := by
    refine ap_iff (ap_let (f := fun v => ((embedTerm s).realize v).unpair.2)
      (ap_iff (rep_right (embedTerm (embedTerm s)) n) (fun _ => by simp only [n, embedTerm, Term.realize_relabel, Term.realize_var]))
      (ap_recursion hf hg a n (embedTerm (embedTerm t)))) ?_
    intro v
    simp only [a, n, realize_embedTerm, Term.realize_var, Option.elim_none, Option.elim_some]
  refine ap_iff (ap_let (f := fun v => (s.realize v).unpair.1)
    (ap_iff (rep_left (embedTerm s) (.var none)) (fun _ => by simp only [embedTerm, Term.realize_relabel, Term.realize_var, nat_realize_succ, nat_realize_zero])) h) ?_
  intro v
  simp only [realize_embedTerm, Option.elim_none, Nat.unpaired]

private theorem rep_primrec {f : ℕ → ℕ} (h : Nat.Primrec f) : RepresentsFunction f := by
  induction h with
  | zero =>
    intro α s t
    exact ap_iff (ap_eq zeroTerm t) (fun _ => by simp only [embedTerm, Term.realize_relabel, Term.realize_var, nat_realize_succ, nat_realize_zero])
  | succ =>
    intro α s t
    exact ap_iff (ap_eq (succTerm s) t) (fun _ => by simp only [embedTerm, Term.realize_relabel, Term.realize_var, nat_realize_succ, nat_realize_zero])
  | left => exact rep_left
  | right => exact rep_right
  | pair _ _ ihf ihg => exact rep_pair ihf ihg
  | comp _ _ ihf ihg => exact rep_comp ihf ihg
  | prec _ _ ihf ihg => exact rep_prec ihf ihg

private theorem ap_partrec {α : Type} {f : ℕ →. ℕ} (hf : Nat.Partrec f)
    (s t : arith.Term α) : ArithmeticPredicate (fun v => t.realize v ∈ f (s.realize v)) := by
  obtain ⟨c, rfl⟩ := Nat.Partrec.Code.exists_code.mp hf
  let F (p : ℕ) := Encodable.encode (c.evaln p.unpair.1 p.unpair.2)
  have hu : Primrec (fun p : ℕ => ((p.unpair.1, c), p.unpair.2)) :=
    ((Primrec.fst.comp Primrec.unpair).pair (Primrec.const c)).pair
      (Primrec.snd.comp Primrec.unpair)
  have hp : Nat.Primrec F :=
    Primrec.nat_iff.mp (Primrec.encode.comp (Nat.Partrec.Code.primrec_evaln.comp hu))
  refine ap_iff (ap_ex (ap_apply_pair (rep_primrec hp) (.var none) (embedTerm s)
    (succTerm (embedTerm t)))) ?_
  intro v
  simp only [F, nat_realize_succ, realize_embedTerm, Term.realize_var, Option.elim_none,
    Nat.unpair_pair, Nat.Partrec.Code.evaln_complete]
  apply exists_congr
  intro k
  change Encodable.encode (c.evaln k (s.realize v)) =
    Encodable.encode (some (t.realize v)) ↔ c.evaln k (s.realize v) = some (t.realize v)
  exact Encodable.encode_inj

private theorem entails_iff_valid_list {T : arith.Theory} (φ : arith.Sentence) :
    (T ⊨ᵇ φ) ↔ ∃ l : List arith.Sentence, (∀ ψ ∈ l, ψ ∈ T) ∧
      ((∅ : arith.Theory) ⊨ᵇ l.foldr BoundedFormula.imp φ) := by
  classical
  have hvalid (l : List arith.Sentence) :
      ((∅ : arith.Theory) ⊨ᵇ l.foldr BoundedFormula.imp φ) ↔
      ((↑l.toFinset : arith.Theory) ⊨ᵇ φ) := by
    rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
    constructor
    · intro h M
      let N : Theory.ModelType.{0, 0, 0} (∅ : arith.Theory) :=
        Theory.ModelType.of ∅ M
      have hv := h N
      unfold Sentence.Realize Formula.Realize at hv
      rw [BoundedFormula.realize_foldr_imp] at hv
      apply hv
      intro ψ hψ
      exact Theory.realize_sentence_of_mem (M := M) (↑l.toFinset : arith.Theory) (by simpa using hψ)
    · intro h M
      unfold Sentence.Realize Formula.Realize
      rw [BoundedFormula.realize_foldr_imp]
      intro hl
      haveI : M ⊨ (↑l.toFinset : arith.Theory) :=
        (Theory.model_iff (M := M) (↑l.toFinset : arith.Theory)).mpr fun ψ hψ => hl ψ (by simpa using hψ)
      exact h (Theory.ModelType.of _ M)
  rw [Theory.models_iff_finset_models]
  constructor
  · rintro ⟨F, hF, hφ⟩
    refine ⟨F.toList, fun ψ hψ => hF (by simpa using hψ), (hvalid _).mpr ?_⟩
    simpa using hφ
  · rintro ⟨l, hL, hφ⟩
    exact ⟨l.toFinset, fun ψ hψ => hL ψ (by simpa using hψ), (hvalid _).mp hφ⟩


private theorem not_definable_unary_truth (code : arith.Formula (Fin 1) → ℕ) :
    ¬ ∃ θ : arith.Formula (Fin 2),
      ∀ (φ : arith.Formula (Fin 1)) (n : ℕ),
        θ.Realize ![code φ, n] ↔ φ.Realize (fun _ => n) := by
  rintro ⟨θ, hθ⟩
  let d : arith.Formula (Fin 1) := (θ.relabel (fun _ => (0 : Fin 1))).not
  let k := code d
  have hdiag : d.Realize (fun _ => k) ↔ ¬θ.Realize ![k, k] := by
    rw [show d = (θ.relabel (fun _ => (0 : Fin 1))).not from rfl,
      Formula.realize_not, Formula.realize_relabel]
    have he : (fun _ : Fin 2 => k) = ![k, k] := by
      funext i
      fin_cases i <;> rfl
    exact not_congr (he ▸ Iff.rfl)
  have h := (hθ d k).trans hdiag
  exact (fun ht => h.mp ht ht) (h.mpr (fun ht => h.mp ht ht))


private theorem formulaCode_sound {α M : Type} [arith.Structure M]
    (index : α → ℕ) (φ ψ : arith.Formula α) (h : formulaCode index φ = formulaCode index ψ)
    (v : ℕ → M) :
    φ.Realize (v ∘ index) ↔ ψ.Realize (v ∘ index) := by
  have hl : (φ.relabel index).listEncode = (ψ.relabel index).listEncode :=
    Encodable.encode_injective h
  have hs :
      (⟨0, φ.relabel index⟩ : Σ n, arith.BoundedFormula ℕ n) =
        ⟨0, ψ.relabel index⟩ := BoundedFormula.listEncode_sigma_injective hl
  have he : φ.relabel index = ψ.relabel index := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  rw [← Formula.realize_relabel, he, Formula.realize_relabel]

private theorem sentenceCode_sound {M : Type} [Nonempty M] [arith.Structure M]
    (φ ψ : arith.Sentence) (h : sentenceCode φ = sentenceCode ψ) : (M ⊨ φ) ↔ (M ⊨ ψ) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have hh := formulaCode_sound Empty.elim φ ψ h (fun _ => m)
  unfold Sentence.Realize
  convert hh using 2 <;> exact Subsingleton.elim _ _

private theorem realize_embedTerm_comp {α : Type} (t : arith.Term α) (v : Option α → ℕ) :
    (embedTerm t).realize v = t.realize (v ∘ some) :=
  Term.realize_relabel

private def ArithmeticSet (A : Set ℕ) : Prop :=
  ∀ {α : Type} (s : arith.Term α), ArithmeticPredicate (fun v => s.realize v ∈ A)

private theorem ap_domain {α : Type} {f : ℕ →. ℕ} (hf : Nat.Partrec f)
    (s : arith.Term α) : ArithmeticPredicate (fun v => (f (s.realize v)).Dom) := by
  refine ap_iff (ap_ex (ap_partrec hf (embedTerm s) (.var none))) fun v => ?_
  simp only [realize_embedTerm, Term.realize_var, Option.elim_none]
  exact Part.dom_iff_mem.symm

private theorem ap_primrec_predicate {α : Type} {P : ℕ → Prop} [DecidablePred P]
    (h : Nat.Primrec (fun n => if P n then 1 else 0)) (s : arith.Term α) :
    ArithmeticPredicate (fun v => P (s.realize v)) := by
  refine ap_iff (rep_primrec h s (succTerm zeroTerm)) fun v => ?_
  simp only [nat_realize_succ, nat_realize_zero]
  by_cases hP : P (s.realize v) <;> simp [hP]

private theorem ap_primrec_let {α : Type} {P : (Option α → ℕ) → Prop}
    {f : ℕ → ℕ} (hf : Primrec f) (s : arith.Term α) (h : ArithmeticPredicate P) :
    ArithmeticPredicate (fun v => P (fun a => a.elim (f (s.realize v)) v)) := by
  apply ap_let _ h
  exact ap_iff (rep_primrec (Primrec.nat_iff.mp hf) (embedTerm s) (.var none))
    (fun v => by simp only [realize_embedTerm_comp, Term.realize_var])

private theorem ap_pair_let {α : Type} {P : (Option α → ℕ) → Prop}
    (s t : arith.Term α) (h : ArithmeticPredicate P) :
    ArithmeticPredicate (fun v => P (fun a => a.elim (Nat.pair (s.realize v) (t.realize v)) v)) := by
  refine ap_let (ap_iff (ap_pair (embedTerm s) (embedTerm t) (.var none)) ?_) h
  intro v
  simp only [realize_embedTerm_comp, Term.realize_var]

private def numList (n : ℕ) : List ℕ := (Encodable.decode n).getD []

private theorem primrec_numList : Primrec numList :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

private theorem numList_encode (l : List ℕ) : numList (Encodable.encode l) = l := by
  simp [numList]

private theorem ap_ce {A B : Set ℕ} (hB : ArithmeticSet B)
    (h : SetComputablyEnumerableRelativeTo A B) : ArithmeticSet A := by
  obtain ⟨c, hc⟩ := h
  intro α s
  let l : arith.Term (Option α) := .var none
  let i : arith.Term (Option (Option α)) := .var none
  let ell : arith.Term (Option (Option α)) := embedTerm l
  let lookup (n : ℕ) := ((numList n.unpair.1)[n.unpair.2]?).getD 0
  have hlk : Primrec lookup :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (primrec_numList.comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.snd.comp Primrec.unpair)) (Primrec.const 0)
  have hlen : Primrec (fun n => (numList n).length) :=
    Primrec.list_length.comp primrec_numList
  have hbit : ArithmeticPredicate (fun v : Option (Option α) → ℕ =>
      lookup (Nat.pair (ell.realize v) (i.realize v)) = oracleBit B (i.realize v)) := by
    let ix : arith.Term (Option (Option (Option (Option α)))) := embedTerm (embedTerm i)
    let b : arith.Term (Option (Option (Option (Option α)))) := .var none
    have hh : ArithmeticPredicate (fun v : Option (Option (Option α)) → ℕ =>
        lookup (v none) = oracleBit B (v (some none))) := by
      refine ap_iff (ap_primrec_let hlk (.var none)
        (ap_or (ap_and (hB ix) (ap_eq b (succTerm zeroTerm)))
          (ap_and (ap_not (hB ix)) (ap_eq b zeroTerm)))) ?_
      intro v
      simp only [b, ix, i, realize_embedTerm_comp, Function.comp_apply, Term.realize_var,
        Option.elim_none, Option.elim_some, nat_realize_succ, nat_realize_zero]
      by_cases hi : v (some none) ∈ B <;> simp [hi, oracleBit, eq_comm]
    exact ap_iff (ap_pair_let ell i hh) fun v => by
      simp only [i, Option.elim_none, Option.elim_some, Term.realize_var]
  have hbound : ArithmeticPredicate (fun v : Option (Option α) → ℕ =>
      i.realize v < (numList (ell.realize v)).length) := by
    refine ap_iff (ap_primrec_let hlen ell
      (ap_le (succTerm (embedTerm i)) (.var none))) ?_
    intro v
    simp only [nat_realize_succ, realize_embedTerm, Term.realize_var, Option.elim_none,
      Nat.succ_le_iff]
  have hpref : ArithmeticPredicate (fun v : Option α → ℕ => ∀ j,
      j < (numList (l.realize v)).length →
      lookup (Nat.pair (l.realize v) j) = oracleBit B j) := by
    refine ap_iff (ap_all (ap_imp hbound hbit)) ?_
    intro v
    simp only [i, ell, realize_embedTerm, Term.realize_var, l, Option.elim_none, Option.elim_some]
  let norm (p : ℕ) := Nat.pair p.unpair.1 (Encodable.encode (numList p.unpair.2))
  have hnorm : Primrec norm := Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.encode.comp (primrec_numList.comp (Primrec.snd.comp Primrec.unpair)))
  have hrun : Nat.Partrec (fun p => c.eval (norm p)) :=
    Partrec.nat_iff.mp ((Nat.Partrec.Code.eval_part.comp (Computable.const c)
      hnorm.to_comp))
  refine ap_iff (ap_ex (ap_and hpref (ap_pair_let (embedTerm s) l
    (ap_domain hrun (.var none))))) ?_
  intro v
  simp only [l, Term.realize_var, Option.elim_none, realize_embedTerm, norm, Nat.unpair_pair]
  rw [hc]
  constructor
  · rintro ⟨m, hm, hdom⟩
    let k := (numList m).length
    have heq : numList m = initialBits B k := by
      apply List.ext_getElem
      · simp [initialBits, k]
      · intro j hj hj'
        have hjk : j < k := hj
        have hh := hm j hj
        simpa [lookup, initialBits, Nat.unpair_pair, hjk, List.getElem?_eq_getElem hj] using hh
    refine ⟨k, ?_⟩
    change (c.eval (Nat.pair (s.realize v) (Encodable.encode (initialBits B k)))).Dom
    rwa [← heq]
  · rintro ⟨k, hk⟩
    refine ⟨Encodable.encode (initialBits B k), ?_, by simpa only [numList_encode, initialBits] using hk⟩
    intro j hj
    simp only [numList_encode, initialBits, List.length_map, List.length_range] at hj
    simp [lookup, Nat.unpair_pair, numList_encode, initialBits, hj, List.getElem?_eq_getElem]

private theorem jump_ce (A : Set ℕ) : SetComputablyEnumerableRelativeTo (jump A) A := by
  have hp : Partrec (fun n : ℕ => (Nat.Partrec.Code.ofNatCode n.unpair.1).eval n) :=
    Nat.Partrec.Code.eval_part.comp
      ((Computable.ofNat Nat.Partrec.Code).comp
        (Computable.fst.comp Primrec.unpair.to_comp)) Computable.id
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hp)
  refine ⟨c, fun n => ?_⟩
  change _ ↔ ∃ k, (c.eval (Nat.pair n (Encodable.encode (initialBits A k)))).Dom
  rw [hc]
  simp only [Nat.unpair_pair]
  rfl

private theorem arithmetic_zeroJump (k : ℕ) : ArithmeticSet (zeroJump k) := by
  induction k with
  | zero =>
    intro α s
    exact ap_iff (ap_not (ap_eq s s)) (fun _ => by simp [zeroJump])
  | succ k ih => exact ap_ce ih (jump_ce _)
private theorem encode_map_encode {α : Type} [Encodable α] (l : List α) :
    Encodable.encode (l.map Encodable.encode) = Encodable.encode l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private def numeralsOfFormula {n : ℕ} (φ : arith.BoundedFormula Empty n) : List ℕ :=
  (φ.relabel (fun x => Sum.inl (Empty.elim x) : Empty → ℕ ⊕ Fin 0)).listEncode.map
    Encodable.encode

private theorem sentenceCode_numerals (φ : arith.Sentence) :
    Encodable.encode (numeralsOfFormula φ) = sentenceCode φ :=
  encode_map_encode _

private theorem numeralsOfFormula_imp {n : ℕ} (φ ψ : arith.BoundedFormula Empty n) :
    numeralsOfFormula (φ.imp ψ) = (3 :: numeralsOfFormula φ) ++ numeralsOfFormula ψ := by
  simp only [numeralsOfFormula, BoundedFormula.relabel_imp, BoundedFormula.listEncode,
    List.map_append, List.map_cons]
  rfl

private theorem numeralsOfFormula_all {n : ℕ} (φ : arith.BoundedFormula Empty (n + 1)) :
    numeralsOfFormula φ.all = 7 :: numeralsOfFormula φ := by
  simp only [numeralsOfFormula, BoundedFormula.relabel_all, BoundedFormula.listEncode,
    List.map_cons]
  rfl

private def impCode (a b : ℕ) : ℕ :=
  Encodable.encode ((3 :: numList a) ++ numList b)

private theorem primrec_impCode : Primrec₂ impCode :=
  Primrec.encode.comp₂ (Primrec.list_append.comp₂
    (Primrec.list_cons.comp₂ (Primrec₂.const 3) (primrec_numList.comp₂ Primrec₂.left))
    (primrec_numList.comp₂ Primrec₂.right))

private theorem impCode_sentence (φ ψ : arith.Sentence) :
    impCode (sentenceCode φ) (sentenceCode ψ) = sentenceCode (φ.imp ψ) := by
  simp only [← sentenceCode_numerals, impCode, numList_encode, numeralsOfFormula_imp]

private def foldedCode (l y : ℕ) : ℕ := (numList l).foldr impCode y

private theorem primrec_foldedCode : Primrec₂ foldedCode :=
  (Primrec.list_foldr (primrec_numList.comp Primrec.fst) Primrec.snd
    (primrec_impCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).to₂

private theorem foldedCode_sentence (l : List arith.Sentence) (φ : arith.Sentence) :
    foldedCode (Encodable.encode (l.map sentenceCode)) (sentenceCode φ) =
      sentenceCode (l.foldr BoundedFormula.imp φ) := by
  simp only [foldedCode, numList_encode]
  induction l with
  | nil => rfl
  | cons ψ l ih =>
    simp only [List.map_cons, List.foldr_cons, ih, impCode_sentence]

private def openBody (φ : arith.Formula (Fin 1)) : arith.BoundedFormula Empty 1 :=
  BoundedFormula.relabel (Sum.inr : Fin 1 → Empty ⊕ Fin 1) φ

private def openCode (φ : arith.Formula (Fin 1)) : ℕ :=
  Encodable.encode (numeralsOfFormula (openBody φ))

private def numeralTokens (n : ℕ) : List ℕ :=
  n.rec [1] fun _ l => 3 :: l

private theorem primrec_numeralTokens : Primrec numeralTokens := by
  exact Primrec.nat_rec₁ [1] (Primrec.list_cons.comp (Primrec.const 3) Primrec.snd).to₂

private theorem numeral_code {α : Type} [Encodable α] (n : ℕ) :
    Encodable.encode (numeral (α := α) n) = Encodable.encode (numeralTokens n) := by
  change Encodable.encode (numeral (α := α) n).listEncode = _
  rw [← encode_map_encode]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr : List.finRange 1 = [0] := by decide
    simp only [numeral, succTerm, Term.listEncode, hr, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_cons, Matrix.cons_val_zero, ih]
    rfl

private def instanceSentence (φ : arith.Formula (Fin 1)) (n : ℕ) : arith.Sentence :=
  (((Term.var (.inr 0) : arith.Term (Empty ⊕ Fin 1)).bdEqual (numeral n)).imp
    (openBody φ)).all

private def instCode (a n : ℕ) : ℕ :=
  Encodable.encode (7 :: 3 :: 100 :: (2 * Nat.pair 1 (Encodable.encode (numeralTokens n))) ::
    numList a)

private theorem primrec_instCode : Primrec₂ instCode := by
  have ht : Primrec (fun n => 2 * Nat.pair 1 (Encodable.encode (numeralTokens n))) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp (Primrec.const 1)
      (Primrec.encode.comp primrec_numeralTokens))
  exact (Primrec.encode.comp (Primrec.list_cons.comp (Primrec.const 7)
    (Primrec.list_cons.comp (Primrec.const 3) (Primrec.list_cons.comp (Primrec.const 100)
      (Primrec.list_cons.comp (ht.comp Primrec.snd) (primrec_numList.comp Primrec.fst)))))).to₂

private theorem numeral_relabel {α β : Type} (f : α → β) (n : ℕ) :
    (numeral n).relabel f = numeral n := by
  induction n with
  | zero =>
    change Term.func ArithFunction.zero (fun j => (Fin.elim0 j : arith.Term α).relabel f) =
      Term.func ArithFunction.zero Fin.elim0
    congr
    exact Subsingleton.elim _ _
  | succ n ih =>
    change Term.func ArithFunction.succ (fun j => (![numeral n] j : arith.Term α).relabel f) =
      Term.func ArithFunction.succ ![numeral n]
    congr
    funext j
    fin_cases j
    exact ih

private theorem instCode_sentence (φ : arith.Formula (Fin 1)) (n : ℕ) :
    instCode (openCode φ) n = sentenceCode (instanceSentence φ n) := by
  simp only [← sentenceCode_numerals, instanceSentence, numeralsOfFormula_all,
    numeralsOfFormula_imp, instCode, openCode, numList_encode]
  congr 1
  simp only [numeralsOfFormula, Term.bdEqual, BoundedFormula.relabel,
    BoundedFormula.mapTermRel, BoundedFormula.listEncode, List.map_cons, List.map_nil,
    Term.relabel, numeral_relabel, Encodable.encode_inl, Encodable.encode_sigma_val, numeral_code]
  rfl

private theorem realize_instanceSentence (φ : arith.Formula (Fin 1)) (n : ℕ) :
    (ℕ ⊨ instanceSentence φ n) ↔ φ.Realize (fun _ => n) := by
  unfold Sentence.Realize Formula.Realize instanceSentence
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, realize_numeral, numVal_nat, openBody]
  change (∀ (x : ℕ), x = n → _) ↔ _
  simp only [Formula.realize_relabel_sumInr]
  have he (x : ℕ) : (Fin.snoc (default : Fin 0 → ℕ) x : Fin 1 → ℕ) = fun _ => x := by
    funext i
    fin_cases i
    rfl
  change (∀ x : ℕ, x = n → φ.Realize (Fin.snoc (default : Fin 0 → ℕ) x)) ↔ _
  simp only [he, forall_eq, Formula.boundedFormula_realize_eq_realize]

private theorem independent_congr_code {T : arith.Theory} {φ ψ : arith.Sentence}
    (h : sentenceCode φ = sentenceCode ψ) : Independent T φ ↔ Independent T ψ := by
  unfold Independent
  simp only [Theory.models_sentence_iff]
  refine and_congr (not_congr (forall_congr' fun M => sentenceCode_sound φ ψ h))
    (not_congr (forall_congr' fun M => ?_))
  simp only [Sentence.realize_not]
  exact not_congr (sentenceCode_sound φ ψ h)

private def separator : arith.Sentence :=
  zeroTerm.bdEqual (succTerm zeroTerm)

private theorem separator_independent : Independent ∅ separator := by
  letI : arith.Structure Unit := ⟨fun _ _ => (), fun _ _ => False⟩
  have htrue : Unit ⊨ separator := by
    unfold separator Sentence.Realize Formula.Realize
    rw [BoundedFormula.realize_bdEqual]
  have hfalse : ¬ℕ ⊨ separator := by
    unfold separator Sentence.Realize Formula.Realize
    simp only [BoundedFormula.realize_bdEqual, nat_realize_zero, nat_realize_succ]
    decide
  constructor
  · intro h
    exact hfalse (Theory.models_sentence_iff.mp h (Theory.ModelType.of ∅ ℕ))
  · intro h
    exact ((Sentence.realize_not Unit).mp (Theory.models_sentence_iff.mp h
      (Theory.ModelType.of ∅ Unit))) htrue

private theorem valid_iff_independent_tests (φ : arith.Sentence) :
    ((∅ : arith.Theory) ⊨ᵇ φ) ↔
      ¬ Independent ∅ φ ∧ ¬ Independent ∅ (separator.imp φ) := by
  classical
  rw [Theory.models_sentence_iff]
  constructor
  · intro h
    refine ⟨fun hI => hI.1 (Theory.models_sentence_iff.mpr h), fun hI => hI.1 ?_⟩
    rw [Theory.models_sentence_iff]
    exact fun M => (Sentence.realize_imp M).mpr (fun _ => h M)
  · rintro ⟨h₁, h₂⟩
    by_contra h
    have hn : ∀ M : Theory.ModelType.{0, 0, 0} (∅ : arith.Theory), M ⊨ φ.not := by
      by_contra hn
      exact h₁ ⟨fun H => h (Theory.models_sentence_iff.mp H),
        fun H => hn (Theory.models_sentence_iff.mp H)⟩
    apply h₂
    rw [Independent, Theory.models_sentence_iff, Theory.models_sentence_iff]
    refine ⟨fun hi => separator_independent.2 (Theory.models_sentence_iff.mpr fun M => ?_),
      fun hi => separator_independent.1 (Theory.models_sentence_iff.mpr fun M => ?_)⟩
    · exact (Sentence.realize_not M).mpr fun hs =>
        (Sentence.realize_not M).mp (hn M) ((Sentence.realize_imp M).mp (hi M) hs)
    · by_contra hs
      exact (Sentence.realize_not M).mp (hi M) ((Sentence.realize_imp M).mpr fun H => (hs H).elim)

private def validFrom (C : Set ℕ) (n : ℕ) : Prop :=
  Nat.pair (unaryCode (⊥ : arith.Formula (Fin 1))) n ∉ C ∧
  Nat.pair (unaryCode (⊥ : arith.Formula (Fin 1))) (impCode (sentenceCode separator) n) ∉ C

private theorem arithmetic_validFrom (C : Set ℕ) (hC : ArithmeticSet C) :
    ArithmeticSet {n | validFrom C n} := by
  intro α s
  let e : arith.Term α := numeral (unaryCode (⊥ : arith.Formula (Fin 1)))
  have he (v : α → ℕ) :
      e.realize v = unaryCode (⊥ : arith.Formula (Fin 1)) :=
    (realize_numeral v _).trans (numVal_nat _)
  have hp : Primrec (fun n => impCode (sentenceCode separator) n) :=
    primrec_impCode.comp (Primrec.const _) Primrec.id
  have h₁ := ap_not (ap_pair_let e s (hC (.var none)))
  have h₂ := ap_primrec_let hp s (ap_not (ap_pair_let (embedTerm e) (.var none) (hC (.var none))))
  refine ap_iff (ap_and h₁ h₂) ?_
  intro v
  simp only [Set.mem_setOf_eq, validFrom, Term.realize_var, Option.elim_none, realize_embedTerm, he]

private theorem validFrom_sentence {C : Set ℕ} (hI : ∀ y : ℕ,
    Nat.pair (unaryCode (⊥ : arith.Formula (Fin 1))) y ∈ C ↔
      ∃ φ : arith.Sentence, sentenceCode φ = y ∧ Independent ∅ φ)
    (φ : arith.Sentence) : validFrom C (sentenceCode φ) ↔ ((∅ : arith.Theory) ⊨ᵇ φ) := by
  have h (ψ : arith.Sentence) :
      Nat.pair (unaryCode (⊥ : arith.Formula (Fin 1))) (sentenceCode ψ) ∈ C ↔
        Independent ∅ ψ := (hI _).trans ⟨fun ⟨χ, he, hi⟩ => (independent_congr_code he).mp hi,
          fun hi => ⟨ψ, rfl, hi⟩⟩
  rw [validFrom, impCode_sentence, h, h, valid_iff_independent_tests]

private theorem ap_unary (σ : arith.Formula (Fin 1)) {α : Type} (t : arith.Term α) :
    ArithmeticPredicate (fun v => σ.Realize (fun _ => t.realize v)) :=
  ap_subst (P := fun v => σ.Realize v) ⟨σ, fun _ => Iff.rfl⟩ (fun _ => t)

private theorem ap_list_mem {α : Type} (x l : arith.Term α) :
    ArithmeticPredicate (fun v => x.realize v ∈ numList (l.realize v)) := by
  have h : PrimrecRel (fun (L : List ℕ) (n : ℕ) => n ∈ L) :=
    PrimrecRel.of_eq (PrimrecRel.exists_mem_list (Primrec.eq : PrimrecRel (fun a b : ℕ => a = b)))
      (fun L n => by simp)
  have hp : PrimrecPred (fun n : ℕ => n.unpair.1 ∈ numList n.unpair.2) :=
    h.comp (primrec_numList.comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.fst.comp Primrec.unpair)
  refine ap_iff (ap_pair_let x l
    (ap_primrec_predicate (Primrec.nat_iff.mp (Primrec.ite hp (Primrec.const 1) (Primrec.const 0)))
      (.var none))) ?_
  intro v
  simp only [Term.realize_var, Option.elim_none, Nat.unpair_pair]

private def codedEntails (σ : arith.Formula (Fin 1)) (V : Set ℕ) (n : ℕ) : Prop :=
  ∃ l : ℕ, (∀ x ∈ numList l, σ.Realize (fun _ => x)) ∧ foldedCode l n ∈ V

private theorem arithmetic_codedEntails (σ : arith.Formula (Fin 1)) {V : Set ℕ}
    (hV : ArithmeticSet V) : ArithmeticSet {n | codedEntails σ V n} := by
  intro α s
  let l : arith.Term (Option α) := .var none
  let x : arith.Term (Option (Option α)) := .var none
  have hL := ap_all (ap_imp (ap_list_mem x (embedTerm l)) (ap_unary σ x))
  have hp : Primrec (fun q : ℕ => foldedCode q.unpair.1 q.unpair.2) :=
    primrec_foldedCode.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  have hF := ap_pair_let l (embedTerm s) (ap_primrec_let hp (.var none) (hV (.var none)))
  refine ap_iff (ap_ex (ap_and hL hF)) ?_
  intro v
  simp only [codedEntails, Set.mem_setOf_eq, l, x, realize_embedTerm, Term.realize_var,
    Option.elim_none, Option.elim_some, Nat.unpair_pair]

private theorem codedEntails_iff {σ : arith.Formula (Fin 1)} {T : arith.Theory}
    (hd : DefinesAxioms σ T) {V : Set ℕ}
    (hV : ∀ φ : arith.Sentence, sentenceCode φ ∈ V ↔ ((∅ : arith.Theory) ⊨ᵇ φ))
    (φ : arith.Sentence) : codedEntails σ V (sentenceCode φ) ↔ T ⊨ᵇ φ := by
  rw [entails_iff_valid_list]
  constructor
  · rintro ⟨l, hl, hv⟩
    have liftList (xs : List ℕ) (hxs : ∀ x ∈ xs, σ.Realize (fun _ => x)) :
        ∃ L : List arith.Sentence, (∀ ψ ∈ L, ψ ∈ T) ∧ L.map sentenceCode = xs := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨ψ, hm, he⟩ := (hd x).mp (hxs x (List.mem_cons_self ..))
        obtain ⟨L, hL, hLc⟩ := ih fun y hy => hxs y (List.mem_cons_of_mem x hy)
        exact ⟨ψ :: L, by simpa [hm] using hL, by simp [he, hLc]⟩
    obtain ⟨L, hL, hc⟩ := liftList (numList l) hl
    refine ⟨L, hL, (hV _).mp ?_⟩
    rwa [← foldedCode_sentence, foldedCode, numList_encode, hc]
  · rintro ⟨L, hL, hv⟩
    refine ⟨Encodable.encode (L.map sentenceCode), ?_, ?_⟩
    · rw [numList_encode]
      intro x hx
      obtain ⟨ψ, hm, rfl⟩ := List.mem_map.mp hx
      exact (hd _).mpr ⟨ψ, hL ψ hm, rfl⟩
    · exact foldedCode_sentence L φ ▸ (hV _).mpr hv


private def henkinSucc (x : ℕ) : ℕ := 5 * x + 1
private def henkinAdd (x y : ℕ) : ℕ := 5 * Nat.pair x y + 2
private def henkinMul (x y : ℕ) : ℕ := 5 * Nat.pair x y + 3
private def henkinWitness (p l : ℕ) : ℕ := 5 * Nat.pair p l + 4

private def henkinOps : arith.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .succ, x => henkinSucc (x 0)
    | .add, x => henkinAdd (x 0) (x 1)
    | .mul, x => henkinMul (x 0) (x 1)
  RelMap := fun _ _ => False

private def henkinTerm {n : ℕ} (t : arith.Term (Empty ⊕ Fin n)) (w : Fin n → ℕ) : ℕ :=
  letI := henkinOps
  t.realize (Sum.elim Empty.elim w)

private def envCode {n : ℕ} (w : Fin n → ℕ) : ℕ := Encodable.encode (List.ofFn w)

private def bodyCode {n : ℕ} (φ : arith.BoundedFormula Empty n) : ℕ :=
  Encodable.encode (numeralsOfFormula φ)

private def henkinEq (p : ℕ → Prop) (a b : ℕ) : Prop := p (3 * Nat.pair a b)
private def henkinLe (p : ℕ → Prop) (a b : ℕ) : Prop := p (3 * Nat.pair a b + 1)

private def henkinTrue (p : ℕ → Prop) {n : ℕ} (φ : arith.BoundedFormula Empty n)
    (w : Fin n → ℕ) : Prop := p (3 * Nat.pair (bodyCode φ) (envCode w) + 2)

private structure HenkinDiagram (p : ℕ → Prop) : Prop where
  equiv : Equivalence (henkinEq p)
  succ : ∀ {a b}, henkinEq p a b → henkinEq p (henkinSucc a) (henkinSucc b)
  add : ∀ {a b c d}, henkinEq p a c → henkinEq p b d →
    henkinEq p (henkinAdd a b) (henkinAdd c d)
  mul : ∀ {a b c d}, henkinEq p a c → henkinEq p b d →
    henkinEq p (henkinMul a b) (henkinMul c d)
  le : ∀ {a b c d}, henkinEq p a c → henkinEq p b d →
    (henkinLe p a b ↔ henkinLe p c d)
  falsum : ∀ {n} (w : Fin n → ℕ), ¬henkinTrue p ⊥ w
  equal : ∀ {n} (t s : arith.Term (Empty ⊕ Fin n)) (w : Fin n → ℕ),
    henkinTrue p (t.bdEqual s) w ↔ henkinEq p (henkinTerm t w) (henkinTerm s w)
  rel : ∀ {n} (t s : arith.Term (Empty ⊕ Fin n)) (w : Fin n → ℕ),
    henkinTrue p (leFormula t s) w ↔ henkinLe p (henkinTerm t w) (henkinTerm s w)
  imp : ∀ {n} (φ ψ : arith.BoundedFormula Empty n) (w : Fin n → ℕ),
    henkinTrue p (φ.imp ψ) w ↔ (henkinTrue p φ w → henkinTrue p ψ w)
  allElim : ∀ {n} (φ : arith.BoundedFormula Empty (n + 1)) (w : Fin n → ℕ) (x : ℕ),
    henkinTrue p φ.all w → henkinTrue p φ (Fin.snoc w x)
  allIntro : ∀ {n} (φ : arith.BoundedFormula Empty (n + 1)) (w : Fin n → ℕ),
    henkinTrue p φ (Fin.snoc w (henkinWitness (bodyCode φ) (envCode w))) → henkinTrue p φ.all w

private def henkinSetoid {p : ℕ → Prop} (h : HenkinDiagram p) : Setoid ℕ :=
  ⟨henkinEq p, h.equiv⟩

private def HenkinModel {p : ℕ → Prop} (h : HenkinDiagram p) : Type :=
  Quotient (henkinSetoid h)

private def henkinMk {p : ℕ → Prop} (h : HenkinDiagram p) (x : ℕ) : HenkinModel h :=
  Quotient.mk _ x

private theorem henkinMk_eq {p : ℕ → Prop} (h : HenkinDiagram p) (a b : ℕ) :
    henkinMk h a = henkinMk h b ↔ henkinEq p a b :=
  ⟨fun hq => @Quotient.exact ℕ (henkinSetoid h) _ _ hq,
    fun he => @Quotient.sound ℕ (henkinSetoid h) _ _ he⟩

private def henkinStructure {p : ℕ → Prop} (h : HenkinDiagram p) :
    arith.Structure (HenkinModel h) where
  funMap
    | .zero, _ => henkinMk h 0
    | .succ, x => Quotient.lift (fun a => henkinMk h (henkinSucc a))
        (fun _ _ he => Quotient.sound (h.succ he)) (x 0)
    | .add, x => Quotient.liftOn₂ (x 0) (x 1) (fun a b => henkinMk h (henkinAdd a b))
        (fun _ _ _ _ ha hb => Quotient.sound (h.add ha hb))
    | .mul, x => Quotient.liftOn₂ (x 0) (x 1) (fun a b => henkinMk h (henkinMul a b))
        (fun _ _ _ _ ha hb => Quotient.sound (h.mul ha hb))
  RelMap
    | .le, x => Quotient.liftOn₂ (x 0) (x 1) (henkinLe p)
        (fun _ _ _ _ ha hb => propext (h.le ha hb))

private theorem henkinTerm_realize {p : ℕ → Prop} (h : HenkinDiagram p) {n : ℕ}
    (t : arith.Term (Empty ⊕ Fin n)) (w : Fin n → ℕ) :
    letI := henkinStructure h
    t.realize (Sum.elim Empty.elim (henkinMk h ∘ w)) =
      henkinMk h (henkinTerm t w) := by
  letI := henkinStructure h
  change t.realize (Sum.elim Empty.elim (henkinMk h ∘ w)) = _
  induction t with
  | var a => cases a with
    | inl a => exact a.elim
    | inr a => rfl
  | func f ts ih =>
    simp only [Term.realize, henkinTerm] at *
    rw [show (fun i => (ts i).realize (Sum.elim Empty.elim (henkinMk h ∘ w))) =
      (fun i => henkinMk h (@Term.realize arith ℕ henkinOps _ (Sum.elim Empty.elim w) (ts i))) from funext ih]
    cases f <;> rfl

private theorem henkin_realize {p : ℕ → Prop} (h : HenkinDiagram p) {n : ℕ}
    (φ : arith.BoundedFormula Empty n) (w : Fin n → ℕ) :
    letI := henkinStructure h
    φ.Realize Empty.elim (henkinMk h ∘ w) ↔
      henkinTrue p φ w := by
  letI := henkinStructure h
  change φ.Realize Empty.elim (henkinMk h ∘ w) ↔ _
  induction φ with
  | falsum => exact (iff_false_intro (h.falsum w)).symm
  | equal t s =>
    change (t.bdEqual s).Realize Empty.elim (henkinMk h ∘ w) ↔
      henkinTrue p (t.bdEqual s) w
    rw [BoundedFormula.realize_bdEqual, henkinTerm_realize, henkinTerm_realize,
      henkinMk_eq, h.equal]
  | rel r ts =>
    cases r
    have ht : (![ts 0, ts 1] : Fin 2 → _) = ts := by
      funext i
      fin_cases i <;> rfl
    rw [← ht]
    change (leFormula _ _).Realize Empty.elim (henkinMk h ∘ w) ↔
      henkinTrue p (leFormula _ _) w
    rw [h.rel]
    rw [interpret_le, henkinTerm_realize, henkinTerm_realize]
    rfl
  | imp φ ψ ihφ ihψ => rw [BoundedFormula.realize_imp, ihφ, ihψ, h.imp]
  | all φ ih =>
    rw [BoundedFormula.realize_all]
    have hsnoc (x : ℕ) : Fin.snoc (henkinMk h ∘ w) (henkinMk h x) =
        henkinMk h ∘ Fin.snoc w x := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
    constructor
    · intro hall
      apply h.allIntro
      exact (ih _).mp (hsnoc _ ▸ hall _)
    · intro ht x
      induction x using Quotient.inductionOn with
      | _ x =>
        change φ.Realize Empty.elim (Fin.snoc (henkinMk h ∘ w) (henkinMk h x))
        rw [hsnoc]
        exact (ih _).mpr (h.allElim φ w x ht)

private theorem countermodel_of_henkin (φ : arith.Sentence) (p : ℕ → Prop)
    (h : HenkinDiagram p) (hf : ¬henkinTrue p φ Fin.elim0) :
    ¬ ((∅ : arith.Theory) ⊨ᵇ φ) := by
  letI := henkinStructure h
  haveI : Nonempty (HenkinModel h) := ⟨henkinMk h 0⟩
  intro hv
  have hr := Theory.models_sentence_iff.mp hv (Theory.ModelType.of ∅ (HenkinModel h))
  apply hf
  apply (henkin_realize h φ Fin.elim0).mp
  have he : (henkinMk h ∘ (Fin.elim0 : Fin 0 → ℕ)) = default :=
    Subsingleton.elim _ _
  have he' : (Empty.elim : Empty → HenkinModel h) = default :=
    Subsingleton.elim _ _
  rw [he, he', Formula.boundedFormula_realize_eq_realize]
  exact hr


private def asNaturalFormula {n : ℕ} (φ : arith.BoundedFormula Empty n) :
    arith.BoundedFormula ℕ (0 + n) :=
  φ.relabel (fun x => Sum.inl (Empty.elim x) : Empty → ℕ ⊕ Fin 0)

private noncomputable def formulaFromCode (p : ℕ) : Σ n, arith.BoundedFormula ℕ n := by
  classical
  exact if h : ∃ φ : Σ n, arith.BoundedFormula ℕ n, Encodable.encode φ.2.listEncode = p
    then h.choose else ⟨0, ⊥⟩

private theorem formulaFromCode_encode {n : ℕ} (φ : arith.BoundedFormula ℕ n) :
    formulaFromCode (Encodable.encode φ.listEncode) = ⟨n, φ⟩ := by
  classical
  unfold formulaFromCode
  have h : ∃ ψ : Σ i, arith.BoundedFormula ℕ i,
      Encodable.encode ψ.2.listEncode = Encodable.encode φ.listEncode := ⟨⟨n, φ⟩, rfl⟩
  rw [dif_pos h]
  exact BoundedFormula.listEncode_sigma_injective (Encodable.encode_injective h.choose_spec)

private theorem formulaFromCode_bodyCode {n : ℕ} (φ : arith.BoundedFormula Empty n) :
    formulaFromCode (bodyCode φ) = ⟨0 + n, asNaturalFormula φ⟩ := by
  change formulaFromCode (Encodable.encode ((asNaturalFormula φ).listEncode.map
    Encodable.encode)) = _
  rw [encode_map_encode, formulaFromCode_encode]

private theorem realize_asNaturalFormula {M : Type} [arith.Structure M] {n : ℕ}
    (φ : arith.BoundedFormula Empty n) (v : ℕ → M) (w : Fin (0 + n) → M) :
    (asNaturalFormula φ).Realize v w ↔ φ.Realize Empty.elim (w ∘ Fin.natAdd 0) := by
  unfold asNaturalFormula
  rw [BoundedFormula.realize_relabel]
  have he : Sum.elim v (w ∘ Fin.castAdd n) ∘ (fun x : Empty => Sum.inl (Empty.elim x)) =
      (Empty.elim : Empty → M) := Subsingleton.elim _ _
  rw [he]

private theorem entry_le_listCode (l : List ℕ) (i : ℕ) :
    (l[i]?).getD 0 ≤ Encodable.encode l := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => simpa using (Nat.left_le_pair a (Encodable.encode l)).trans (Nat.le_succ _)
    | succ i =>
      simpa using (ih i).trans ((Nat.right_le_pair a (Encodable.encode l)).trans (Nat.le_succ _))

private theorem entry_le_numList (n i : ℕ) : ((numList n)[i]?).getD 0 ≤ n := by
  rw [numList, Denumerable.decode_eq_ofNat]
  change ((Denumerable.ofNat (List ℕ) n)[i]?).getD 0 ≤ n
  simpa only [Denumerable.encode_ofNat] using entry_le_listCode (Denumerable.ofNat (List ℕ) n) i

private noncomputable def henkinCounter {M : Type} [Nonempty M] [arith.Structure M]
    (φ : Σ n, arith.BoundedFormula ℕ n) (v : ℕ → M) (w : ℕ → M) : M := by
  classical
  exact match φ with
  | ⟨0, _⟩ => Classical.choice inferInstance
  | ⟨_ + 1, ψ⟩ =>
    if h : ∃ m, ¬ψ.Realize v (Fin.snoc (fun i => w i) m)
    then h.choose else Classical.choice inferInstance

private theorem henkinCounter_spec {M : Type} [Nonempty M] [arith.Structure M] {n : ℕ}
    (φ : arith.BoundedFormula ℕ (n + 1)) (v : ℕ → M) (w : ℕ → M) :
    φ.Realize v (Fin.snoc (fun i => w i) (henkinCounter ⟨n + 1, φ⟩ v w)) →
      ∀ m, φ.Realize v (Fin.snoc (fun i => w i) m) := by
  classical
  change φ.Realize v (Fin.snoc (fun i => w i)
    (if h : ∃ m, ¬φ.Realize v (Fin.snoc (fun i => w i) m)
      then h.choose else Classical.choice inferInstance)) → _
  split
  · rename_i h
    exact fun ht => (h.choose_spec ht).elim
  · rename_i h
    exact fun _ m => of_not_not (fun hm => h ⟨m, hm⟩)

private noncomputable def henkinValue (M : Type) [Nonempty M] [arith.Structure M] (n : ℕ) : M :=
  if h1 : n % 5 = 1 then
    modelSucc (henkinValue M (n / 5))
  else if h2 : n % 5 = 2 then
    modelAdd (henkinValue M (n / 5).unpair.1) (henkinValue M (n / 5).unpair.2)
  else if h3 : n % 5 = 3 then
    modelMul (henkinValue M (n / 5).unpair.1) (henkinValue M (n / 5).unpair.2)
  else if h4 : n % 5 = 4 then
    henkinCounter (formulaFromCode (n / 5).unpair.1)
      (fun _ => modelZero M)
      (fun i => henkinValue M (((numList (n / 5).unpair.2)[i]?).getD 0))
  else modelZero M
termination_by n
decreasing_by
  · omega
  · exact (Nat.unpair_left_le _).trans_lt (by omega)
  · exact (Nat.unpair_right_le _).trans_lt (by omega)
  · exact (Nat.unpair_left_le _).trans_lt (by omega)
  · exact (Nat.unpair_right_le _).trans_lt (by omega)
  · exact (entry_le_numList _ _).trans_lt ((Nat.unpair_right_le _).trans_lt (by omega))

private theorem henkinValue_zero (M : Type) [Nonempty M] [arith.Structure M] :
    henkinValue M 0 = modelZero M := by
  rw [henkinValue]
  rfl

private theorem henkinValue_succ (M : Type) [Nonempty M] [arith.Structure M] (x : ℕ) :
    henkinValue M (henkinSucc x) = modelSucc (henkinValue M x) := by
  rw [henkinValue, henkinSucc]
  have he : (5 * x + 1) / 5 = x := by omega
  have hm : (5 * x + 1) % 5 = 1 := by omega
  simp only [he, hm, ↓reduceDIte]

private theorem henkinValue_add (M : Type) [Nonempty M] [arith.Structure M] (x y : ℕ) :
    henkinValue M (henkinAdd x y) = modelAdd (henkinValue M x) (henkinValue M y) := by
  rw [henkinValue, henkinAdd]
  have he : (5 * Nat.pair x y + 2) / 5 = Nat.pair x y := by omega
  have hm : (5 * Nat.pair x y + 2) % 5 = 2 := by omega
  simp only [he, hm, Nat.reduceEqDiff, ↓reduceDIte, Nat.unpair_pair]

private theorem henkinValue_mul (M : Type) [Nonempty M] [arith.Structure M] (x y : ℕ) :
    henkinValue M (henkinMul x y) = modelMul (henkinValue M x) (henkinValue M y) := by
  rw [henkinValue, henkinMul]
  have he : (5 * Nat.pair x y + 3) / 5 = Nat.pair x y := by omega
  have hm : (5 * Nat.pair x y + 3) % 5 = 3 := by omega
  simp only [he, hm, Nat.reduceEqDiff, ↓reduceDIte, Nat.unpair_pair]

private theorem henkinValue_witness (M : Type) [Nonempty M] [arith.Structure M] (p l : ℕ) :
    henkinValue M (henkinWitness p l) =
      henkinCounter (formulaFromCode p) (fun _ => modelZero M)
        (fun i => henkinValue M (((numList l)[i]?).getD 0)) := by
  rw [henkinValue, henkinWitness]
  have he : (5 * Nat.pair p l + 4) / 5 = Nat.pair p l := by omega
  have hm : (5 * Nat.pair p l + 4) % 5 = 4 := by omega
  simp only [he, hm, Nat.reduceEqDiff, ↓reduceDIte, Nat.unpair_pair]

private theorem henkinValue_term (M : Type) [Nonempty M] [arith.Structure M] {n : ℕ}
    (t : arith.Term (Empty ⊕ Fin n)) (w : Fin n → ℕ) :
    henkinValue M (henkinTerm t w) = t.realize (Sum.elim Empty.elim (henkinValue M ∘ w)) := by
  induction t with
  | var a => cases a with
    | inl a => exact a.elim
    | inr a => rfl
  | func f ts ih =>
    simp only [Term.realize, henkinTerm] at *
    have hz (v : Fin 0 → M) : v = Fin.elim0 := Subsingleton.elim _ _
    have hs (v : Fin 1 → M) : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    have hb (v : Fin 2 → M) : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    cases f with
    | zero =>
      rw [hz (fun i => (ts i).realize (Sum.elim Empty.elim (henkinValue M ∘ w)))]
      exact henkinValue_zero M
    | succ =>
      rw [hs (fun i => (ts i).realize (Sum.elim Empty.elim (henkinValue M ∘ w)))]
      exact (henkinValue_succ M _).trans (congrArg modelSucc (ih 0))
    | add =>
      rw [hb (fun i => (ts i).realize (Sum.elim Empty.elim (henkinValue M ∘ w)))]
      exact (henkinValue_add M _ _).trans (congrArg₂ modelAdd (ih 0) (ih 1))
    | mul =>
      rw [hb (fun i => (ts i).realize (Sum.elim Empty.elim (henkinValue M ∘ w)))]
      exact (henkinValue_mul M _ _).trans (congrArg₂ modelMul (ih 0) (ih 1))

private noncomputable def modelDiagram (M : Type) [Nonempty M] [arith.Structure M] (i : ℕ) : Prop :=
  let (a, b) := (i / 3).unpair
  if i % 3 = 0 then henkinValue M a = henkinValue M b
  else if i % 3 = 1 then modelLe (henkinValue M a) (henkinValue M b)
  else
    let φ := formulaFromCode a
    φ.2.Realize (fun _ => modelZero M)
      (fun j => henkinValue M (((numList b)[j.val]?).getD 0))

private theorem modelDiagram_eq (M : Type) [Nonempty M] [arith.Structure M] (a b : ℕ) :
    henkinEq (modelDiagram M) a b ↔ henkinValue M a = henkinValue M b := by
  unfold henkinEq modelDiagram
  have he : 3 * Nat.pair a b / 3 = Nat.pair a b := by omega
  have hm : 3 * Nat.pair a b % 3 = 0 := by omega
  simp [he, hm]

private theorem modelDiagram_le (M : Type) [Nonempty M] [arith.Structure M] (a b : ℕ) :
    henkinLe (modelDiagram M) a b ↔ modelLe (henkinValue M a) (henkinValue M b) := by
  unfold henkinLe modelDiagram
  have he : (3 * Nat.pair a b + 1) / 3 = Nat.pair a b := by omega
  have hm : (3 * Nat.pair a b + 1) % 3 = 1 := by omega
  simp [he, hm]

private theorem envCode_get {n : ℕ} (w : Fin n → ℕ) (j : Fin n) :
    ((numList (envCode w))[j.val]?).getD 0 = w j := by
  have hj : j.val < (List.ofFn w).length := by simpa using j.isLt
  rw [envCode, numList_encode, List.getElem?_eq_getElem hj]
  simp

private theorem modelDiagram_true (M : Type) [Nonempty M] [arith.Structure M]
    {n : ℕ} (φ : arith.BoundedFormula Empty n) (w : Fin n → ℕ) :
    henkinTrue (modelDiagram M) φ w ↔ φ.Realize Empty.elim (henkinValue M ∘ w) := by
  unfold henkinTrue modelDiagram
  have he : (3 * Nat.pair (bodyCode φ) (envCode w) + 2) / 3 =
      Nat.pair (bodyCode φ) (envCode w) := by omega
  have hm : (3 * Nat.pair (bodyCode φ) (envCode w) + 2) % 3 = 2 := by omega
  simp only [he, hm, Nat.unpair_pair, Nat.reduceEqDiff, ↓reduceIte]
  rw [he, Nat.unpair_pair, formulaFromCode_bodyCode, realize_asNaturalFormula]
  have hw : (fun j : Fin (0 + n) => henkinValue M (((numList (envCode w))[j.val]?).getD 0)) ∘
      Fin.natAdd 0 = henkinValue M ∘ w := by
    funext j
    simp only [Function.comp_apply]
    have hj : (Fin.natAdd 0 j).val = j.val := Nat.zero_add _
    rw [hj, envCode_get]
  rw [hw]

private theorem modelDiagram_isDiagram (M : Type) [Nonempty M] [arith.Structure M] :
    HenkinDiagram (modelDiagram M) := by
  constructor
  · constructor
    · intro a
      rw [modelDiagram_eq]
    · intro a b
      simpa only [modelDiagram_eq] using Eq.symm (α := M) (a := henkinValue M a) (b := henkinValue M b)
    · intro a b c
      simpa only [modelDiagram_eq] using
        Eq.trans (α := M) (a := henkinValue M a) (b := henkinValue M b) (c := henkinValue M c)
  · intro a b
    simp only [modelDiagram_eq, henkinValue_succ]
    exact congrArg modelSucc
  · intro a b c d
    simp only [modelDiagram_eq, henkinValue_add]
    intro ha hb
    rw [ha, hb]
  · intro a b c d
    simp only [modelDiagram_eq, henkinValue_mul]
    intro ha hb
    rw [ha, hb]
  · intro a b c d
    simp only [modelDiagram_eq, modelDiagram_le]
    intro ha hb
    rw [ha, hb]
  · intro n w
    rw [modelDiagram_true]
    exact id
  · intro n t s w
    rw [modelDiagram_true, BoundedFormula.realize_bdEqual, modelDiagram_eq,
      henkinValue_term, henkinValue_term]
  · intro n t s w
    rw [modelDiagram_true, interpret_le, modelDiagram_le, henkinValue_term, henkinValue_term]
  · intro n φ ψ w
    rw [modelDiagram_true, modelDiagram_true, modelDiagram_true, BoundedFormula.realize_imp]
  · intro n φ w x
    rw [modelDiagram_true, modelDiagram_true, BoundedFormula.realize_all]
    intro ha
    have he : henkinValue M ∘ Fin.snoc w x =
        Fin.snoc (henkinValue M ∘ w) (henkinValue M x) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
    rw [he]
    exact ha _
  · intro n φ w
    rw [modelDiagram_true, modelDiagram_true, BoundedFormula.realize_all]
    let x := henkinWitness (bodyCode φ) (envCode w)
    have he : henkinValue M ∘ Fin.snoc w x =
        Fin.snoc (henkinValue M ∘ w) (henkinValue M x) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
    change φ.Realize Empty.elim (henkinValue M ∘ Fin.snoc w x) → _
    rw [he]
    dsimp only [x]
    rw [henkinValue_witness, formulaFromCode_bodyCode]
    have hs := henkinCounter_spec (n := 0 + n) (asNaturalFormula φ) (fun _ => modelZero M)
      (fun i => henkinValue M (((numList (envCode w))[i]?).getD 0))
    simp only [realize_asNaturalFormula] at hs
    have hw (m : M) : Fin.snoc (fun j : Fin (0 + n) =>
        henkinValue M (((numList (envCode w))[j.val]?).getD 0)) m ∘ Fin.natAdd 0 =
        Fin.snoc (henkinValue M ∘ w) m := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have hi : Fin.natAdd 0 (Fin.last n) = Fin.last (0 + n) := Fin.ext (by simp [Fin.natAdd])
        simp only [Function.comp_apply, hi, Fin.snoc_last]
      · have hi : Fin.natAdd 0 i.castSucc = (Fin.natAdd 0 i).castSucc := Fin.ext (by simp [Fin.natAdd])
        simp only [Function.comp_apply, hi, Fin.snoc_castSucc]
        have hi' : (Fin.natAdd 0 i).val = i.val := Nat.zero_add _
        rw [hi', envCode_get]
    simp only [hw] at hs
    exact hs

private theorem countermodel_iff_henkin (φ : arith.Sentence) :
    ¬ ((∅ : arith.Theory) ⊨ᵇ φ) ↔
      ∃ p : ℕ → Prop, HenkinDiagram p ∧ ¬henkinTrue p φ Fin.elim0 := by
  classical
  refine ⟨fun h => ?_, fun ⟨p, hp, hf⟩ => countermodel_of_henkin φ p hp hf⟩
  rw [Theory.models_sentence_iff, not_forall] at h
  obtain ⟨M, hM⟩ := h
  refine ⟨modelDiagram M, modelDiagram_isDiagram M, ?_⟩
  rw [modelDiagram_true]
  have he : (henkinValue M ∘ (Fin.elim0 : Fin 0 → ℕ)) = default :=
    Subsingleton.elim _ _
  have he' : (Empty.elim : Empty → M) = default :=
    Subsingleton.elim _ _
  rw [he, he', Formula.boundedFormula_realize_eq_realize]
  exact hM


private theorem closed_of_prefix {P : (ℕ → Bool) → Prop} (n : ℕ)
    (h : ∀ p q : ℕ → Bool, (∀ i < n, p i = q i) → (P p ↔ P q)) :
    IsClosed {p | P p} := by
  classical
  let extend (p : Fin n → Bool) (i : ℕ) : Bool := if hi : i < n then p ⟨i, hi⟩ else false
  let restrict (p : ℕ → Bool) (i : Fin n) : Bool := p i
  have hc : Continuous restrict := continuous_pi fun i => continuous_apply (i : ℕ)
  have he : {p | P p} = restrict ⁻¹' {q | P (extend q)} := by
    ext p
    change P p ↔ P (extend (restrict p))
    apply h
    intro i hi
    simp [extend, restrict, hi]
  rw [he]
  exact (isClosed_discrete _).preimage hc

private theorem diagram_compact (P : ℕ → (ℕ → Bool) → Prop) (bound : ℕ → ℕ)
    (h : ∀ j (p q : ℕ → Bool), (∀ i < bound j, p i = q i) → (P j p ↔ P j q)) :
    (∃ p, ∀ j, P j p) ↔ ∀ m, ∃ p, ∀ j < m, P j p := by
  refine ⟨fun ⟨p, hp⟩ m => ⟨p, fun j _ => hp j⟩, fun hf => ?_⟩
  let t (m : ℕ) : Set (ℕ → Bool) := {p | ∀ j < m, P j p}
  have hd : Directed (· ⊇ ·) t := by
    intro x y
    refine ⟨max x y, ?_, ?_⟩
    · intro p hp j hj
      exact hp j (hj.trans_le (le_max_left _ _))
    · intro p hp j hj
      exact hp j (hj.trans_le (le_max_right _ _))
  have hc (m : ℕ) : IsClosed (t m) := by
    have he : t m = ⋂ j : Fin m, {p | P (j : ℕ) p} := by
      ext p
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      exact ⟨fun hp j => hp j j.isLt, fun hp j hj => hp ⟨j, hj⟩⟩
    rw [he]
    exact isClosed_iInter fun j => closed_of_prefix (bound j) (h j)
  obtain ⟨p, hp⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      t hd hf (fun m => (hc m).isCompact) hc
  exact ⟨p, fun j => (Set.mem_iInter.mp hp (j + 1)) j (Nat.lt_succ_self j)⟩

private theorem bits_realize (n : ℕ) (p : ℕ → Bool) :
    ∃ a < 2 ^ n, ∀ i < n, a.testBit i = p i := by
  induction n generalizing p with
  | zero => exact ⟨0, by simp, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨a, ha, hp⟩ := ih (fun i => p (i + 1))
    refine ⟨Nat.bit (p 0) a, ?_, ?_⟩
    · rw [pow_succ]
      cases h : p 0 <;> simp [Nat.bit, h] <;> omega
    · intro i hi
      cases i with
      | zero => exact Nat.testBit_bit_zero _ _
      | succ i => rw [Nat.testBit_bit_succ, hp i (Nat.lt_of_succ_lt_succ hi)]

private def prefixBound (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (List.range n).foldr (fun j k => max (f j) k) 0

private theorem le_prefixBound (f : ℕ → ℕ) {n j : ℕ} (hj : j < n) :
    f j ≤ prefixBound f n := by
  have h : j ∈ List.range n := List.mem_range.mpr hj
  unfold prefixBound
  generalize List.range n = l at *
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem diagram_compact_bits (P : ℕ → (ℕ → Bool) → Prop) (bound : ℕ → ℕ)
    (h : ∀ j (p q : ℕ → Bool), (∀ i < bound j, p i = q i) → (P j p ↔ P j q)) :
    (∃ p, ∀ j, P j p) ↔
      ∀ m, ∃ a < 2 ^ prefixBound bound m, ∀ j < m, P j a.testBit := by
  rw [diagram_compact P bound h]
  refine ⟨fun hf m => ?_, fun hf m => ?_⟩
  · obtain ⟨p, hp⟩ := hf m
    obtain ⟨a, ha, he⟩ := bits_realize (prefixBound bound m) p
    exact ⟨a, ha, fun j hj => (h j _ _ (fun i hi => he i (hi.trans_le (le_prefixBound bound hj)))).mpr (hp j hj)⟩
  · obtain ⟨a, _, ha⟩ := hf m
    exact ⟨a.testBit, ha⟩

private theorem primrec_prefixBound {f : ℕ → ℕ} (hf : Primrec f) : Primrec (prefixBound f) :=
  Primrec.list_foldr Primrec.list_range (Primrec.const 0)
    (Primrec.nat_max.comp (hf.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private theorem primrec_sat_prefix (R : ℕ → ℕ → Prop) (hR : PrimrecRel R)
    (bound : ℕ → ℕ) (hb : Primrec bound) :
    PrimrecPred (fun m => ∃ a < 2 ^ prefixBound bound m, ∀ j < m, R j a) := by
  have hall : PrimrecRel (fun a m => ∀ j < m, R j a) :=
    hR.forall_lt.comp Primrec.snd Primrec.fst
  exact hall.exists_lt.comp (primrec_pow.comp (Primrec.const 2) (primrec_prefixBound hb))
    Primrec.id

private theorem primrec_testBit : Primrec₂ Nat.testBit := by
  let f (a i : ℕ) := a / 2 ^ i % 2
  have hf : Primrec₂ f :=
    Primrec.nat_mod.comp₂
      (Primrec.nat_div.comp₂ Primrec₂.left
        (primrec_pow.comp₂ (Primrec₂.const 2) Primrec₂.right)) (Primrec₂.const 2)
  have he : Primrec₂ (fun a i => decide (f a i = 1)) :=
    (Primrec.eq.comp hf (Primrec.const 1)).decide
  refine he.of_eq fun a i => ?_
  simp only [f, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.land_comm 1, Nat.and_one_is_mod]
  have hz : a / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcases : a / 2 ^ i % 2 = 0 ∨ a / 2 ^ i % 2 = 1 := by omega
  rcases hcases with h | h <;> simp [h]


private inductive CodeDerives (rule : ℕ → List ℕ → Bool) : ℕ → Prop
  | step (j : ℕ) (js : List ℕ) :
      rule j js = true → (∀ k ∈ js, CodeDerives rule k) → CodeDerives rule j

private def certStep (rule : ℕ → List ℕ → Bool) (r : ℕ × List ℕ) (known : List ℕ) : List ℕ :=
  if rule r.1 r.2 = true ∧ (∀ k ∈ r.2, k ∈ known) then r.1 :: known else known

private def certCheck (rule : ℕ → List ℕ → Bool) (rows : List (ℕ × List ℕ)) : List ℕ :=
  rows.foldr (certStep rule) []

private theorem mem_certStep_of_mem {rule : ℕ → List ℕ → Bool} (r : ℕ × List ℕ)
    {known : List ℕ} {k : ℕ} (h : k ∈ known) : k ∈ certStep rule r known := by
  simp [certStep, apply_ite (k ∈ ·), h]

private theorem certStep_mono {rule : ℕ → List ℕ → Bool} (r : ℕ × List ℕ)
    {known more : List ℕ} (h : known ⊆ more) :
    certStep rule r known ⊆ certStep rule r more := by
  intro k hk
  unfold certStep at *
  split at hk
  · rename_i hr
    have hm : rule r.1 r.2 = true ∧ (∀ j ∈ r.2, j ∈ more) :=
      ⟨hr.1, fun j hj => h (hr.2 j hj)⟩
    rw [if_pos hm]
    exact List.mem_cons.mpr ((List.mem_cons.mp hk).imp id (fun hk => h hk))
  · exact mem_certStep_of_mem r (h hk)

private theorem certCheck_append_left (rule : ℕ → List ℕ → Bool) (a b : List (ℕ × List ℕ)) :
    certCheck rule a ⊆ certCheck rule (a ++ b) := by
  induction a with
  | nil => simp [certCheck]
  | cons r a ih => exact certStep_mono r ih

private theorem certCheck_append_right (rule : ℕ → List ℕ → Bool) (a b : List (ℕ × List ℕ)) :
    certCheck rule b ⊆ certCheck rule (a ++ b) := by
  induction a with
  | nil => exact List.Subset.refl _
  | cons r a ih => exact fun _ h => mem_certStep_of_mem r (ih h)

private theorem certCheck_sound {rule : ℕ → List ℕ → Bool} {j : ℕ}
    (rows : List (ℕ × List ℕ)) (h : j ∈ certCheck rule rows) : CodeDerives rule j := by
  induction rows generalizing j with
  | nil => simp [certCheck] at h
  | cons r rows ih =>
    change j ∈ certStep rule r (certCheck rule rows) at h
    unfold certStep at h
    split at h
    · rename_i hr
      rcases List.mem_cons.mp h with hj | hj
      · subst j
        exact .step _ _ hr.1 (fun k hk => ih (hr.2 k hk))
      · exact ih hj
    · exact ih h

private theorem certCheck_cover {rule : ℕ → List ℕ → Bool} (js : List ℕ)
    (h : ∀ j ∈ js, ∃ rows, j ∈ certCheck rule rows) :
    ∃ rows, ∀ j ∈ js, j ∈ certCheck rule rows := by
  induction js with
  | nil => exact ⟨[], by simp⟩
  | cons j js ih =>
    obtain ⟨a, ha⟩ := h j (by simp)
    obtain ⟨b, hb⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    refine ⟨a ++ b, fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact certCheck_append_left rule a b ha
    · exact certCheck_append_right rule a b (hb k hk)

private theorem certCheck_complete {rule : ℕ → List ℕ → Bool} {j : ℕ}
    (h : CodeDerives rule j) : ∃ rows, j ∈ certCheck rule rows := by
  induction h with
  | step j js hr _ ih =>
    obtain ⟨rows, hp⟩ := certCheck_cover js ih
    refine ⟨(j, js) :: rows, ?_⟩
    change j ∈ certStep rule (j, js) (certCheck rule rows)
    unfold certStep
    exact if_pos (show rule j js = true ∧ (∀ k ∈ js, k ∈ certCheck rule rows) from ⟨hr, hp⟩) ▸
      List.mem_cons_self

private theorem derives_iff_cert {rule : ℕ → List ℕ → Bool} {j : ℕ} :
    CodeDerives rule j ↔ ∃ rows : List (ℕ × List ℕ), j ∈ certCheck rule rows :=
  ⟨certCheck_complete, fun ⟨rs, hs⟩ => certCheck_sound rs hs⟩

private theorem primrec_certStep {rule : ℕ → List ℕ → Bool} (hr : Primrec₂ rule) :
    Primrec₂ (certStep rule) := by
  have hm : PrimrecRel (fun (k : ℕ) (l : List ℕ) => k ∈ l) :=
    ((Primrec.eq : PrimrecRel (fun a b : ℕ => a = b)).exists_mem_list.comp₂
      Primrec₂.right Primrec₂.left).of_eq (by simp)
  have hr' : PrimrecPred (fun x : (ℕ × List ℕ) × List ℕ =>
      rule x.1.1 x.1.2 = true) :=
    Primrec.eq.comp (hr.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (Primrec.const true)
  have hs : PrimrecPred (fun x : (ℕ × List ℕ) × List ℕ =>
      ∀ k ∈ x.1.2, k ∈ x.2) :=
    hm.forall_mem_list.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  refine (Primrec.ite (hr'.and hs)
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) Primrec.snd).of_eq ?_
  rintro ⟨⟨j, js⟩, known⟩
  simp [certStep, Bool.and_eq_true, List.all_eq_true]

private theorem primrec_certCheck {rule : ℕ → List ℕ → Bool} (hr : Primrec₂ rule) :
    Primrec (certCheck rule) :=
  Primrec.list_foldr Primrec.id (Primrec.const [])
    ((primrec_certStep hr).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂


private def termCode {α : Type} [Encodable α] {n : ℕ} (t : arith.Term (α ⊕ Fin n)) : ℕ :=
  Encodable.encode t.listEncode

private def termVarCode (tag i : ℕ) : ℕ :=
  Encodable.encode [4 * i + tag]

private def termZeroCode : ℕ := Encodable.encode ([1] : List ℕ)

private def termSuccCode (a : ℕ) : ℕ := Encodable.encode (3 :: numList a)

private def termBinCode (tag a b : ℕ) : ℕ :=
  Encodable.encode ((tag :: numList a) ++ numList b)

private theorem termCode_free {f n : ℕ} (i : Fin f) :
    termCode (.var (.inl i) : arith.Term (Fin f ⊕ Fin n)) = termVarCode 0 i := by
  rw [termCode, ← encode_map_encode]
  apply congrArg (Encodable.encode : List ℕ → ℕ)
  apply congrArg (fun x : ℕ => [x])
  change 2 * (2 * i.val) = 4 * i.val + 0
  omega

private theorem termCode_bound {α : Type} [Encodable α] {n : ℕ} (i : Fin n) :
    termCode (.var (.inr i) : arith.Term (α ⊕ Fin n)) = termVarCode 2 i := by
  rw [termCode, ← encode_map_encode]
  apply congrArg (Encodable.encode : List ℕ → ℕ)
  apply congrArg (fun x : ℕ => [x])
  change 2 * (2 * i.val + 1) = 4 * i.val + 2
  omega

private theorem termCode_zero {α : Type} [Encodable α] {n : ℕ} :
    termCode (zeroTerm : arith.Term (α ⊕ Fin n)) = termZeroCode := rfl

private theorem termCode_succ {α : Type} [Encodable α] {n : ℕ} (t : arith.Term (α ⊕ Fin n)) :
    termCode (succTerm t) = termSuccCode (termCode t) := by
  have ht : List.finRange 1 = [0] := by decide
  simp only [termCode, termSuccCode, ← encode_map_encode (t.listEncode), numList_encode]
  rw [← encode_map_encode]
  simp only [succTerm, Term.listEncode, ht, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, Matrix.cons_val_zero]
  rfl

private theorem termCode_add {α : Type} [Encodable α] {n : ℕ} (s t : arith.Term (α ⊕ Fin n)) :
    termCode (addTerm s t) = termBinCode 5 (termCode s) (termCode t) := by
  have ht : List.finRange 2 = [0, 1] := by decide
  simp only [termCode, termBinCode, ← encode_map_encode (s.listEncode),
    ← encode_map_encode (t.listEncode), numList_encode]
  rw [← encode_map_encode]
  simp only [addTerm, Term.listEncode, ht, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_append, Matrix.cons_val_zero]
  rfl

private theorem termCode_mul {α : Type} [Encodable α] {n : ℕ} (s t : arith.Term (α ⊕ Fin n)) :
    termCode (mulTerm s t) = termBinCode 7 (termCode s) (termCode t) := by
  have ht : List.finRange 2 = [0, 1] := by decide
  simp only [termCode, termBinCode, ← encode_map_encode (s.listEncode),
    ← encode_map_encode (t.listEncode), numList_encode]
  rw [← encode_map_encode]
  simp only [mulTerm, Term.listEncode, ht, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_append, Matrix.cons_val_zero]
  rfl

private def termJudgment (f n a : ℕ) : ℕ := Nat.pair f (Nat.pair n a)

private def termLocal (j : ℕ) (js : List ℕ) : Prop :=
  let f := j.unpair.1
  let n := j.unpair.2.unpair.1
  let a := j.unpair.2.unpair.2
  let u := (js[0]?).getD 0
  let v := (js[1]?).getD 0
  let x := u.unpair.2.unpair.2
  let y := v.unpair.2.unpair.2
  (js = [] ∧ (a = termZeroCode ∨ (∃ i < f, a = termVarCode 0 i) ∨
    (∃ i < n, a = termVarCode 2 i))) ∨
  (js = [u] ∧ u = termJudgment f n x ∧ a = termSuccCode x) ∨
  (js = [u, v] ∧ u = termJudgment f n x ∧ v = termJudgment f n y ∧
    (a = termBinCode 5 x y ∨ a = termBinCode 7 x y))

private noncomputable def termRule (j : ℕ) (js : List ℕ) : Bool := by
  classical
  exact decide (termLocal j js)

private theorem termRule_iff (j : ℕ) (js : List ℕ) :
    termRule j js = true ↔ termLocal j js :=
  by
    classical
    exact decide_eq_true_iff

private theorem termDerives_of_code {f n : ℕ} (t : arith.Term (Fin f ⊕ Fin n)) :
    CodeDerives termRule (termJudgment f n (termCode t)) := by
  induction t with
  | var a =>
    apply CodeDerives.step _ []
    · apply (termRule_iff _ _).mpr
      cases a with
      | inl i =>
        simp only [termLocal, termJudgment, Nat.unpair_pair, termCode_free]
        exact Or.inl ⟨trivial, Or.inr (Or.inl ⟨i, i.isLt, rfl⟩)⟩
      | inr i =>
        simp only [termLocal, termJudgment, Nat.unpair_pair, termCode_bound]
        exact Or.inl ⟨trivial, Or.inr (Or.inr ⟨i, i.isLt, rfl⟩)⟩
    · simp
  | func fn ts ih =>
    cases fn with
    | zero =>
      change CodeDerives termRule (termJudgment f n termZeroCode)
      exact .step _ [] ((termRule_iff _ _).mpr (by simp [termLocal, termJudgment])) (by simp)
    | succ =>
      have he : ts = ![ts 0] := by
        funext i
        fin_cases i
        rfl
      have h : termCode (.func ArithFunction.succ ts) = termSuccCode (termCode (ts 0)) := by
        conv_lhs => rw [he]
        exact termCode_succ _
      rw [h]
      exact .step _ [termJudgment f n (termCode (ts 0))]
        ((termRule_iff _ _).mpr (by
          simp [termLocal, termJudgment]))
        (by simpa using ih 0)
    | add =>
      have he : ts = ![ts 0, ts 1] := by
        funext i
        fin_cases i <;> rfl
      have h : termCode (.func ArithFunction.add ts) =
          termBinCode 5 (termCode (ts 0)) (termCode (ts 1)) := by
        conv_lhs => rw [he]
        exact termCode_add _ _
      rw [h]
      exact .step _ [termJudgment f n (termCode (ts 0)), termJudgment f n (termCode (ts 1))]
        ((termRule_iff _ _).mpr (by simp [termLocal, termJudgment]))
        (by simpa using And.intro (ih 0) (ih 1))
    | mul =>
      have he : ts = ![ts 0, ts 1] := by
        funext i
        fin_cases i <;> rfl
      have h : termCode (.func ArithFunction.mul ts) =
          termBinCode 7 (termCode (ts 0)) (termCode (ts 1)) := by
        conv_lhs => rw [he]
        exact termCode_mul _ _
      rw [h]
      exact .step _ [termJudgment f n (termCode (ts 0)), termJudgment f n (termCode (ts 1))]
        ((termRule_iff _ _).mpr (by simp [termLocal, termJudgment]))
        (by simpa using And.intro (ih 0) (ih 1))

private def TermHasCode (j : ℕ) : Prop :=
  ∃ t : arith.Term (Fin j.unpair.1 ⊕ Fin j.unpair.2.unpair.1),
    termCode t = j.unpair.2.unpair.2

private theorem termHasCode_pair (f n a : ℕ) :
    TermHasCode (termJudgment f n a) ↔
      ∃ t : arith.Term (Fin f ⊕ Fin n), termCode t = a := by
  unfold TermHasCode termJudgment
  rw [Nat.unpair_pair, Nat.unpair_pair]

private theorem termHasCode_step (j : ℕ) (js : List ℕ) (hr : termLocal j js)
    (ih : ∀ k ∈ js, TermHasCode k) : TermHasCode j := by
  let f := j.unpair.1
  let n := j.unpair.2.unpair.1
  let a := j.unpair.2.unpair.2
  let u := (js[0]?).getD 0
  let v := (js[1]?).getD 0
  let x := u.unpair.2.unpair.2
  let y := v.unpair.2.unpair.2
  change (js = [] ∧ (a = termZeroCode ∨ (∃ i < f, a = termVarCode 0 i) ∨
    (∃ i < n, a = termVarCode 2 i))) ∨
    (js = [u] ∧ u = termJudgment f n x ∧ a = termSuccCode x) ∨
    (js = [u, v] ∧ u = termJudgment f n x ∧ v = termJudgment f n y ∧
      (a = termBinCode 5 x y ∨ a = termBinCode 7 x y)) at hr
  have hm {k q : ℕ} (hk : k ∈ js) (he : k = termJudgment f n q) :
      ∃ t : arith.Term (Fin f ⊕ Fin n), termCode t = q :=
    (termHasCode_pair f n q).mp (he ▸ ih k hk)
  change ∃ t : arith.Term (Fin f ⊕ Fin n), termCode t = a
  rcases hr with ⟨_, hz | ⟨i, hi, he⟩ | ⟨i, hi, he⟩⟩ | ⟨hs, hu, he⟩ | ⟨hs, hu, hv, he⟩
  · exact ⟨zeroTerm, termCode_zero.trans hz.symm⟩
  · exact ⟨.var (.inl ⟨i, hi⟩), (termCode_free ⟨i, hi⟩).trans he.symm⟩
  · exact ⟨.var (.inr ⟨i, hi⟩), (termCode_bound ⟨i, hi⟩).trans he.symm⟩
  · have hmem : u ∈ js := (congrArg (fun s => u ∈ s) hs).mpr List.mem_cons_self
    obtain ⟨t, ht⟩ := hm hmem hu
    exact ⟨succTerm t, (termCode_succ t).trans ((congrArg termSuccCode ht).trans he.symm)⟩
  · have hmem : u ∈ js := (congrArg (fun s => u ∈ s) hs).mpr List.mem_cons_self
    have hmem' : v ∈ js := (congrArg (fun s => v ∈ s) hs).mpr
      (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨s, hs'⟩ := hm hmem hu
    obtain ⟨t, ht⟩ := hm hmem' hv
    rcases he with he | he
    · exact ⟨addTerm s t, (termCode_add s t).trans ((congrArg₂ (termBinCode 5) hs' ht).trans he.symm)⟩
    · exact ⟨mulTerm s t, (termCode_mul s t).trans ((congrArg₂ (termBinCode 7) hs' ht).trans he.symm)⟩

private theorem code_of_termDerives {j : ℕ} (h : CodeDerives termRule j) : TermHasCode j := by
  induction h with
  | step j js hr _ ih => exact termHasCode_step j js ((termRule_iff _ _).mp hr) ih

private theorem primrec_termVarCode (tag : ℕ) : Primrec (termVarCode tag) :=
  Primrec.encode.comp (Primrec.list_cons.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const tag)) (Primrec.const []))

private theorem primrec_termSuccCode : Primrec termSuccCode :=
  Primrec.encode.comp (Primrec.list_cons.comp (Primrec.const 3) primrec_numList)

private theorem primrec_termBinCode (tag : ℕ) : Primrec₂ (termBinCode tag) :=
  Primrec.encode.comp₂ (Primrec.list_append.comp₂
    (Primrec.list_cons.comp₂ (Primrec₂.const tag) (primrec_numList.comp₂ Primrec₂.left))
    (primrec_numList.comp₂ Primrec₂.right))

private theorem primrec_termLocal : PrimrecRel termLocal := by
  let J := ℕ × List ℕ
  let F (r : J) := r.1.unpair.1
  let N (r : J) := r.1.unpair.2.unpair.1
  let A (r : J) := r.1.unpair.2.unpair.2
  let U (r : J) := (r.2[0]?).getD 0
  let V (r : J) := (r.2[1]?).getD 0
  let X (r : J) := (U r).unpair.2.unpair.2
  let Y (r : J) := (V r).unpair.2.unpair.2
  have left : Primrec (fun n : ℕ => n.unpair.1) := Primrec.fst.comp Primrec.unpair
  have right : Primrec (fun n : ℕ => n.unpair.2) := Primrec.snd.comp Primrec.unpair
  have hF : Primrec F := left.comp Primrec.fst
  have hN : Primrec N := left.comp (right.comp Primrec.fst)
  have hA : Primrec A := right.comp (right.comp Primrec.fst)
  have hlookup (i : ℕ) : Primrec (fun r : J => (r.2[i]?).getD 0) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.const i)) (Primrec.const 0)
  have hU : Primrec U := hlookup 0
  have hV : Primrec V := hlookup 1
  have hX : Primrec X := right.comp (right.comp hU)
  have hY : Primrec Y := right.comp (right.comp hV)
  have var (tag : ℕ) : PrimrecRel (fun i a : ℕ => a = termVarCode tag i) :=
    Primrec.eq.comp Primrec.snd ((primrec_termVarCode tag).comp Primrec.fst)
  have judg {g : J → ℕ} (hg : Primrec g) : Primrec (fun r => termJudgment (F r) (N r) (g r)) :=
    Primrec₂.natPair.comp hF (Primrec₂.natPair.comp hN hg)
  change PrimrecPred (fun r : J =>
    (r.2 = [] ∧ (A r = termZeroCode ∨ (∃ i < F r, A r = termVarCode 0 i) ∨
      (∃ i < N r, A r = termVarCode 2 i))) ∨
    (r.2 = [U r] ∧ U r = termJudgment (F r) (N r) (X r) ∧ A r = termSuccCode (X r)) ∨
    (r.2 = [U r, V r] ∧ U r = termJudgment (F r) (N r) (X r) ∧
      V r = termJudgment (F r) (N r) (Y r) ∧
      (A r = termBinCode 5 (X r) (Y r) ∨ A r = termBinCode 7 (X r) (Y r))))
  have hu := Primrec.eq.comp hU (judg hX)
  have hv := Primrec.eq.comp hV (judg hY)
  exact ((Primrec.eq.comp Primrec.snd (Primrec.const [])).and
      ((Primrec.eq.comp hA (Primrec.const termZeroCode)).or
        (((var 0).exists_lt.comp hF hA).or ((var 2).exists_lt.comp hN hA)))).or
    (((Primrec.eq.comp Primrec.snd (Primrec.list_cons.comp hU (Primrec.const []))).and
      (hu.and (Primrec.eq.comp hA (primrec_termSuccCode.comp hX)))).or
      ((Primrec.eq.comp Primrec.snd (Primrec.list_cons.comp hU
        (Primrec.list_cons.comp hV (Primrec.const [])))).and
        (hu.and (hv.and
          ((Primrec.eq.comp hA ((primrec_termBinCode 5).comp hX hY)).or
            (Primrec.eq.comp hA ((primrec_termBinCode 7).comp hX hY)))))))

private theorem primrec_termRule : Primrec₂ termRule := by
  classical
  refine primrec_termLocal.decide.of_eq fun j js => ?_
  cases h : termRule j js
  · have hn : ¬termLocal j js := by simpa [h] using (termRule_iff j js).mpr
    simp [hn]
  · simp [(termRule_iff j js).mp h]

private def formulaWord {α : Type} [Encodable α] {n : ℕ} (φ : arith.BoundedFormula α n) : ℕ :=
  Encodable.encode φ.listEncode

private def termToken (n a : ℕ) : ℕ := 2 * Nat.pair n a

private def falsumWord (n : ℕ) : ℕ := Encodable.encode [4 * n + 11]

private def equalWord (n a b : ℕ) : ℕ := Encodable.encode [termToken n a, termToken n b]

private def leWord (n a b : ℕ) : ℕ :=
  Encodable.encode [1, 4 * n + 3, termToken n a, termToken n b]

private def allWord (a : ℕ) : ℕ := Encodable.encode (7 :: numList a)

private theorem formulaWord_falsum (α : Type) [Encodable α] (n : ℕ) :
    formulaWord (⊥ : arith.BoundedFormula α n) = falsumWord n := by
  rw [formulaWord, ← encode_map_encode]
  change Encodable.encode [2 * (2 * (n + 2) + 1) + 1] = Encodable.encode [4 * n + 11]
  rw [show 2 * (2 * (n + 2) + 1) + 1 = 4 * n + 11 by omega]

private theorem formulaWord_equal {α : Type} [Encodable α] {n : ℕ} (t s : arith.Term (α ⊕ Fin n)) :
    formulaWord (t.bdEqual s) = equalWord n (termCode t) (termCode s) := by
  rw [formulaWord, ← encode_map_encode]
  rfl

private theorem formulaWord_le {α : Type} [Encodable α] {n : ℕ} (t s : arith.Term (α ⊕ Fin n)) :
    formulaWord (leFormula t s) = leWord n (termCode t) (termCode s) := by
  have he : List.finRange 2 = [0, 1] := by decide
  rw [formulaWord, ← encode_map_encode]
  simp only [leFormula, BoundedFormula.listEncode, he, List.map_cons, List.map_nil,
    List.cons_append]
  change Encodable.encode [1, 2 * (2 * n + 1) + 1, termToken n (termCode t),
    termToken n (termCode s)] = leWord n (termCode t) (termCode s)
  rw [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by omega]
  rfl

private theorem formulaWord_imp {α : Type} [Encodable α] {n : ℕ} (φ ψ : arith.BoundedFormula α n) :
    formulaWord (φ.imp ψ) = impCode (formulaWord φ) (formulaWord ψ) := by
  unfold formulaWord impCode
  rw [← encode_map_encode φ.listEncode, ← encode_map_encode ψ.listEncode]
  simp only [numList_encode]
  rw [← encode_map_encode]
  simp only [BoundedFormula.listEncode, List.map_append, List.map_cons]
  rfl

private theorem formulaWord_all {α : Type} [Encodable α] {n : ℕ} (φ : arith.BoundedFormula α (n + 1)) :
    formulaWord φ.all = allWord (formulaWord φ) := by
  unfold formulaWord allWord
  rw [← encode_map_encode φ.listEncode]
  simp only [numList_encode]
  rw [← encode_map_encode]
  rfl

private theorem primrec_termToken : Primrec₂ termToken :=
  Primrec.nat_mul.comp₂ (Primrec₂.const 2) Primrec₂.natPair

private theorem primrec_falsumWord : Primrec falsumWord :=
  Primrec.encode.comp (Primrec.list_cons.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 11)) (Primrec.const []))

private theorem primrec_equalWord {α : Type} [Primcodable α] {n a b : α → ℕ}
    (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => equalWord (n x) (a x) (b x)) :=
  Primrec.encode.comp (Primrec.list_cons.comp (primrec_termToken.comp hn ha)
    (Primrec.list_cons.comp (primrec_termToken.comp hn hb) (Primrec.const [])))

private theorem primrec_leWord {α : Type} [Primcodable α] {n a b : α → ℕ}
    (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => leWord (n x) (a x) (b x)) :=
  Primrec.encode.comp (Primrec.list_cons.comp (Primrec.const 1)
    (Primrec.list_cons.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hn)
      (Primrec.const 3)) (Primrec.list_cons.comp (primrec_termToken.comp hn ha)
        (Primrec.list_cons.comp (primrec_termToken.comp hn hb) (Primrec.const [])))))

private theorem primrec_allWord : Primrec allWord :=
  Primrec.encode.comp (Primrec.list_cons.comp (Primrec.const 7) primrec_numList)


private theorem term_numerals_relabel {α β : Type} [Encodable α] [Encodable β]
    (g : α → β) (hg : ∀ x, Encodable.encode (g x) = Encodable.encode x)
    (t : arith.Term α) :
    (t.relabel g).listEncode.map Encodable.encode = t.listEncode.map Encodable.encode := by
  induction t with
  | var x => simp [Term.relabel, Term.listEncode, hg]
  | func f ts ih =>
    simp only [Term.relabel, Term.listEncode, List.map_cons, List.map_flatMap, ih]
    rfl

private theorem relabelAux_preserves_encode {α β : Type} [Encodable α] [Encodable β]
    (g : α → β) (hg : ∀ x, Encodable.encode (g x) = Encodable.encode x) (n : ℕ)
    (x : α ⊕ Fin n) :
    Encodable.encode (BoundedFormula.relabelAux
      (fun a => Sum.inl (g a) : α → β ⊕ Fin 0) n x) = Encodable.encode x := by
  cases x with
  | inl x => simpa [BoundedFormula.relabelAux] using hg x
  | inr i =>
    change 2 * (0 + i.val) + 1 = 2 * i.val + 1
    simp

private theorem formula_numerals_relabel {α β : Type} [Encodable α] [Encodable β]
    (g : α → β) (hg : ∀ x, Encodable.encode (g x) = Encodable.encode x)
    {n : ℕ} (φ : arith.BoundedFormula α n) :
    (φ.relabel (fun a => Sum.inl (g a) : α → β ⊕ Fin 0)).listEncode.map Encodable.encode =
      φ.listEncode.map Encodable.encode := by
  let r : α → β ⊕ Fin 0 := fun a => Sum.inl (g a)
  change (φ.relabel r).listEncode.map Encodable.encode = _
  have ht {m : ℕ} (t : arith.Term (α ⊕ Fin m)) :
      Encodable.encode (t.relabel (BoundedFormula.relabelAux r m)) =
        Encodable.encode t := by
    change Encodable.encode (t.relabel (BoundedFormula.relabelAux r m)).listEncode =
      Encodable.encode t.listEncode
    rw [← encode_map_encode (t.relabel _).listEncode, ← encode_map_encode t.listEncode,
      term_numerals_relabel _ (relabelAux_preserves_encode g hg m)]
  induction φ with
  | falsum => simp [BoundedFormula.listEncode]
  | equal t s =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.listEncode,
      List.map_cons, List.map_nil, Encodable.encode_inl, Encodable.encode_sigma_val, Nat.zero_add, ht]
  | rel R ts =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.listEncode,
      List.map_append, List.map_cons, List.map_nil, Encodable.encode_inr, Encodable.encode_inl,
      List.map_map, Function.comp_def, Encodable.encode_sigma_val, Nat.zero_add, ht]
    rfl
  | imp φ ψ ihφ ihψ =>
    simp only [BoundedFormula.relabel_imp, BoundedFormula.listEncode, List.map_append,
      List.map_cons, ihφ, ihψ]
    rfl
  | all φ ih =>
    simp only [BoundedFormula.relabel_all, BoundedFormula.listEncode, List.map_cons, ih]
    rfl

private theorem unaryCode_formulaWord (φ : arith.Formula (Fin 1)) :
    unaryCode φ = formulaWord φ := by
  change formulaCode Fin.val φ = _
  unfold formulaCode Formula.relabel formulaWord
  rw [← encode_map_encode (BoundedFormula.relabel (Sum.inl ∘ Fin.val : Fin 1 → ℕ ⊕ Fin 0) φ).listEncode,
    ← encode_map_encode φ.listEncode]
  exact congrArg (Encodable.encode : List ℕ → ℕ) (formula_numerals_relabel Fin.val (fun _ => rfl) φ)

private theorem prLeft : Primrec (fun n : ℕ => n.unpair.1) :=
  Primrec.fst.comp Primrec.unpair

private theorem prRight : Primrec (fun n : ℕ => n.unpair.2) :=
  Primrec.snd.comp Primrec.unpair

private def atD (l : List ℕ) (i : ℕ) : ℕ := (l[i]?).getD 0

private theorem prAtD : Primrec₂ atD :=
  Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const 0)

private theorem prCons {α β : Type} [Primcodable α] [Primcodable β] {x : α → β} {l : α → List β}
    (hx : Primrec x) (hl : Primrec l) : Primrec (fun a => x a :: l a) :=
  Primrec.list_cons.comp hx hl

private def termStep (s : ℕ → ℕ) (a m : ℕ → ℕ → ℕ)
    (free bound : List ℕ) (k : ℕ) (l : List ℕ) : List ℕ :=
  if k % 4 = 0 then atD free (k / 4) :: l
  else if k % 4 = 2 then atD bound (k / 4) :: l
  else if k = 1 then 0 :: l
  else if k = 3 then s (atD l 0) :: l.drop 1
  else if k = 5 then a (atD l 0) (atD l 1) :: l.drop 2
  else m (atD l 0) (atD l 1) :: l.drop 2

private def termEval (s : ℕ → ℕ) (a m : ℕ → ℕ → ℕ)
    (free bound : List ℕ) (c : ℕ) : ℕ :=
  atD ((numList c).foldr (termStep s a m free bound) []) 0

private theorem prTermStep {s : ℕ → ℕ} {a m : ℕ → ℕ → ℕ}
    (hs : Primrec s) (ha : Primrec₂ a) (hm : Primrec₂ m)
    {α : Type} [Primcodable α] {f b : α → List ℕ} (hf : Primrec f) (hb : Primrec b) :
    Primrec₂ (fun (x : α) (kl : ℕ × List ℕ) => termStep s a m (f x) (b x) kl.1 kl.2) := by
  let k := fun p : α × (ℕ × List ℕ) => p.2.1
  let l := fun p : α × (ℕ × List ℕ) => p.2.2
  have hk : Primrec k := Primrec.fst.comp Primrec.snd
  have hl : Primrec l := Primrec.snd.comp Primrec.snd
  have hp : Primrec (fun p => k p % 4) := Primrec.nat_mod.comp hk (Primrec.const 4)
  have hi : Primrec (fun p => k p / 4) := Primrec.nat_div.comp hk (Primrec.const 4)
  have hg (n : ℕ) : Primrec (fun p => atD (l p) n) := prAtD.comp hl (Primrec.const n)
  have hd (n : ℕ) : Primrec (fun p => (l p).drop n) := Primrec.list_drop.comp (Primrec.const n) hl
  exact Primrec.ite (Primrec.eq.comp hp (Primrec.const 0))
    (prCons (prAtD.comp (hf.comp Primrec.fst) hi) hl)
    (Primrec.ite (Primrec.eq.comp hp (Primrec.const 2))
      (prCons (prAtD.comp (hb.comp Primrec.fst) hi) hl)
      (Primrec.ite (Primrec.eq.comp hk (Primrec.const 1))
        (prCons (Primrec.const 0) hl)
        (Primrec.ite (Primrec.eq.comp hk (Primrec.const 3))
          (prCons (hs.comp (hg 0)) (hd 1))
          (Primrec.ite (Primrec.eq.comp hk (Primrec.const 5))
            (prCons (ha.comp (hg 0) (hg 1)) (hd 2))
            (prCons (hm.comp (hg 0) (hg 1)) (hd 2))))))

private theorem prTermEval {s : ℕ → ℕ} {a m : ℕ → ℕ → ℕ}
    (hs : Primrec s) (ha : Primrec₂ a) (hm : Primrec₂ m)
    {α : Type} [Primcodable α] {f b : α → List ℕ} {c : α → ℕ}
    (hf : Primrec f) (hb : Primrec b) (hc : Primrec c) :
    Primrec (fun x => termEval s a m (f x) (b x) (c x)) :=
  prAtD.comp (Primrec.list_foldr (primrec_numList.comp hc) (Primrec.const [])
    (prTermStep hs ha hm hf hb)) (Primrec.const 0)

private theorem eval_termWord {f n : ℕ} (t : arith.Term (Fin f ⊕ Fin n))
    (S : arith.Structure ℕ) (s : ℕ → ℕ) (a m : ℕ → ℕ → ℕ)
    (hz : S.funMap ArithFunction.zero Fin.elim0 = 0)
    (hs : ∀ xs, S.funMap ArithFunction.succ xs = s (xs 0))
    (ha : ∀ xs, S.funMap ArithFunction.add xs = a (xs 0) (xs 1))
    (hm : ∀ xs, S.funMap ArithFunction.mul xs = m (xs 0) (xs 1))
    (u : Fin f → ℕ) (w : Fin n → ℕ) (l : List ℕ) :
    (numList (termCode t)).foldr (termStep s a m (List.ofFn u) (List.ofFn w)) l =
      @Term.realize arith ℕ S _ (Sum.elim u w) t :: l := by
  induction t generalizing l with
  | var t =>
    cases t with
    | inl i =>
      rw [termCode_free]
      unfold termVarCode
      rw [numList_encode]
      have he : (4 * i.val + 0) % 4 = 0 := by omega
      have hd : (4 * i.val + 0) / 4 = i.val := by omega
      simp [termStep, atD, he, hd, Term.realize]
    | inr i =>
      rw [termCode_bound]
      have he : (4 * i.val + 2) % 4 = 2 := by omega
      have hd : (4 * i.val + 2) / 4 = i.val := by omega
      unfold termVarCode
      rw [numList_encode]
      simp [termStep, atD, he, hd, Term.realize]
  | func fn ts ih =>
    cases fn with
    | zero =>
      have he : ts = (Fin.elim0 : Fin 0 → _) := Subsingleton.elim _ _
      rw [he]
      change (numList (termCode (zeroTerm : arith.Term (Fin f ⊕ Fin n)))).foldr
        (termStep s a m (List.ofFn u) (List.ofFn w)) l = _ 
      rw [termCode_zero]
      unfold termZeroCode
      rw [numList_encode]
      simp only [List.foldr_cons, List.foldr_nil, termStep, Nat.reduceMod, Nat.reduceEqDiff,
        ↓reduceIte, Term.realize]
      have hh : (fun i : Fin 0 => @Term.realize arith ℕ S _ (Sum.elim u w) (Fin.elim0 i)) =
          Fin.elim0 := Subsingleton.elim _ _
      rw [hh, hz]
    | succ =>
      have he : ts = ![ts 0] := by funext i; fin_cases i; rfl
      have hw : termCode (.func ArithFunction.succ ts) = termSuccCode (termCode (ts 0)) := by
        conv_lhs => rw [he]
        exact termCode_succ _
      rw [hw]
      unfold termSuccCode
      rw [numList_encode]
      simp [ih, Term.realize, hs, termStep, atD]
    | add =>
      have he : ts = ![ts 0, ts 1] := by funext i; fin_cases i <;> rfl
      have hw : termCode (.func ArithFunction.add ts) = termBinCode 5 (termCode (ts 0)) (termCode (ts 1)) := by
        conv_lhs => rw [he]
        exact termCode_add _ _
      rw [hw]
      unfold termBinCode
      rw [numList_encode]
      simp [List.foldr_append, ih, Term.realize, ha, termStep, atD]
    | mul =>
      have he : ts = ![ts 0, ts 1] := by funext i; fin_cases i <;> rfl
      have hw : termCode (.func ArithFunction.mul ts) = termBinCode 7 (termCode (ts 0)) (termCode (ts 1)) := by
        conv_lhs => rw [he]
        exact termCode_mul _ _
      rw [hw]
      unfold termBinCode
      rw [numList_encode]
      simp [List.foldr_append, ih, Term.realize, hm, termStep, atD]

private theorem eval_termCode {f n : ℕ} (t : arith.Term (Fin f ⊕ Fin n))
    (S : arith.Structure ℕ) (s : ℕ → ℕ) (a m : ℕ → ℕ → ℕ)
    (hz : S.funMap ArithFunction.zero Fin.elim0 = 0)
    (hs : ∀ xs, S.funMap ArithFunction.succ xs = s (xs 0))
    (ha : ∀ xs, S.funMap ArithFunction.add xs = a (xs 0) (xs 1))
    (hm : ∀ xs, S.funMap ArithFunction.mul xs = m (xs 0) (xs 1))
    (u : Fin f → ℕ) (w : Fin n → ℕ) :
    termEval s a m (List.ofFn u) (List.ofFn w) (termCode t) =
      @Term.realize arith ℕ S _ (Sum.elim u w) t := by
  simp [termEval, eval_termWord t S s a m hz hs ha hm, atD]

private def synTerm (f n a : ℕ) : ℕ := 2 * termJudgment f n a
private def synForm (f n a : ℕ) : ℕ := 2 * termJudgment f n a + 1
private def synFree (j : ℕ) : ℕ := (j / 2).unpair.1
private def synDepth (j : ℕ) : ℕ := (j / 2).unpair.2.unpair.1
private def synWord (j : ℕ) : ℕ := (j / 2).unpair.2.unpair.2

private theorem synTerm_parts (f n a : ℕ) :
    synTerm f n a % 2 = 0 ∧ synTerm f n a / 2 = termJudgment f n a := by
  unfold synTerm
  omega

private theorem synForm_parts (f n a : ℕ) :
    synForm f n a % 2 = 1 ∧ synForm f n a / 2 = termJudgment f n a := by
  unfold synForm
  omega

private theorem syn_form_fields (f n a : ℕ) :
    synFree (synForm f n a) = f ∧ synDepth (synForm f n a) = n ∧
      synWord (synForm f n a) = a := by
  simp [synFree, synDepth, synWord, (synForm_parts _ _ _).2, termJudgment]

private theorem syn_term_fields (f n a : ℕ) :
    synFree (synTerm f n a) = f ∧ synDepth (synTerm f n a) = n ∧
      synWord (synTerm f n a) = a := by
  simp [synFree, synDepth, synWord, (synTerm_parts _ _ _).2, termJudgment]

private def formulaLocal (j : ℕ) (js : List ℕ) : Prop :=
  let f := synFree j
  let n := synDepth j
  let c := synWord j
  let u := atD js 0
  let v := atD js 1
  let a := synWord u
  let b := synWord v
  (js = [] ∧ c = falsumWord n) ∨
  (js = [u, v] ∧ u = synTerm f n a ∧ v = synTerm f n b ∧
    (c = equalWord n a b ∨ c = leWord n a b)) ∨
  (js = [u, v] ∧ u = synForm f n a ∧ v = synForm f n b ∧ c = impCode a b) ∨
  (js = [u] ∧ u = synForm f (n + 1) a ∧ c = allWord a)

private def grammarLocal (j : ℕ) (js : List ℕ) : Prop :=
  if j % 2 = 0 then (∀ k ∈ js, k % 2 = 0) ∧ termLocal (j / 2) (js.map (· / 2))
  else formulaLocal j js

private noncomputable def grammarRule (j : ℕ) (js : List ℕ) : Bool := by
  classical
  exact decide (grammarLocal j js)

private theorem grammarRule_iff (j : ℕ) (js : List ℕ) :
    grammarRule j js = true ↔ grammarLocal j js := by
  classical
  exact decide_eq_true_iff

private def GrammarHasCode (j : ℕ) : Prop :=
  if j % 2 = 0 then TermHasCode (j / 2)
  else ∃ φ : arith.BoundedFormula (Fin (synFree j)) (synDepth j), formulaWord φ = synWord j

private theorem grammarHasCode_term (f n a : ℕ) :
    GrammarHasCode (synTerm f n a) ↔ ∃ t : arith.Term (Fin f ⊕ Fin n), termCode t = a := by
  simp [GrammarHasCode, (synTerm_parts f n a).1, (synTerm_parts f n a).2, termHasCode_pair]

private theorem grammarHasCode_form (f n a : ℕ) :
    GrammarHasCode (synForm f n a) ↔ ∃ φ : arith.BoundedFormula (Fin f) n, formulaWord φ = a := by
  obtain ⟨h₁, h₂, h₃⟩ := syn_form_fields f n a
  unfold GrammarHasCode
  rw [if_neg (by simp [(synForm_parts f n a).1])]
  rw [h₁, h₂, h₃]

private theorem grammarDerives_termLift {j : ℕ} (h : CodeDerives termRule j) :
    CodeDerives grammarRule (2 * j) := by
  induction h with
  | step j js h _ ih =>
    refine .step _ (js.map (2 * ·)) ((grammarRule_iff _ _).mpr ?_) ?_
    · have he (k : ℕ) : 2 * k / 2 = k := by omega
      simp only [grammarLocal, Nat.mul_mod_right, if_pos rfl, he, List.map_map, Function.comp_def,
        List.map_id', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine ⟨?_, ?_⟩
      · simp
      · exact (termRule_iff _ _).mp h
    · intro k hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
      exact ih i hi

private theorem grammarDerives_term {f n : ℕ} (t : arith.Term (Fin f ⊕ Fin n)) :
    CodeDerives grammarRule (synTerm f n (termCode t)) :=
  grammarDerives_termLift (termDerives_of_code t)

private theorem grammarStep_form (f n c : ℕ) (js : List ℕ)
    (h : formulaLocal (synForm f n c) js) (ih : ∀ j ∈ js, CodeDerives grammarRule j) :
    CodeDerives grammarRule (synForm f n c) :=
  .step _ js ((grammarRule_iff _ _).mpr (by simpa [grammarLocal, (synForm_parts _ _ _).1])) ih

private theorem grammarDerives_form {f n : ℕ} (φ : arith.BoundedFormula (Fin f) n) :
    CodeDerives grammarRule (synForm f n (formulaWord φ)) := by
  induction φ with
  | @falsum d =>
    change CodeDerives grammarRule (synForm f d (formulaWord (⊥ : arith.BoundedFormula (Fin f) d)))
    rw [formulaWord_falsum]
    refine grammarStep_form _ _ _ [] ?_ (by simp)
    simp [formulaLocal, (syn_form_fields _ _ _).1, (syn_form_fields _ _ _).2.1,
      (syn_form_fields _ _ _).2.2]
  | equal t s =>
    change CodeDerives grammarRule (synForm f _ (formulaWord (t.bdEqual s)))
    rw [formulaWord_equal]
    refine grammarStep_form _ _ _ [synTerm _ _ (termCode t), synTerm _ _ (termCode s)] ?_
      (by simpa using ⟨grammarDerives_term t, grammarDerives_term s⟩)
    simp [formulaLocal, atD, (syn_form_fields _ _ _).1, (syn_form_fields _ _ _).2.1,
      (syn_form_fields _ _ _).2.2, (syn_term_fields _ _ _).2.2]
  | @rel d ar R ts =>
    cases R
    have he : ts = ![ts 0, ts 1] := by funext i; fin_cases i <;> rfl
    have hw : formulaWord (.rel ArithRelation.le ts) =
        leWord d (termCode (ts 0)) (termCode (ts 1)) := by
      conv_lhs => rw [he]
      exact formulaWord_le _ _
    rw [hw]
    refine grammarStep_form _ _ _ [synTerm _ _ (termCode (ts 0)), synTerm _ _ (termCode (ts 1))] ?_
      (by simpa using ⟨grammarDerives_term (ts 0), grammarDerives_term (ts 1)⟩)
    simp [formulaLocal, atD, (syn_form_fields _ _ _).1, (syn_form_fields _ _ _).2.1,
      (syn_form_fields _ _ _).2.2, (syn_term_fields _ _ _).2.2]
  | imp φ ψ hp hq =>
    rw [formulaWord_imp]
    refine grammarStep_form _ _ _ [synForm _ _ (formulaWord φ), synForm _ _ (formulaWord ψ)] ?_
      (by simpa using ⟨hp, hq⟩)
    simp [formulaLocal, atD, (syn_form_fields _ _ _).1, (syn_form_fields _ _ _).2.1,
      (syn_form_fields _ _ _).2.2]
  | all φ hp =>
    rw [formulaWord_all]
    refine grammarStep_form _ _ _ [synForm _ _ (formulaWord φ)] ?_ (by simpa using hp)
    simp [formulaLocal, atD, (syn_form_fields _ _ _).1, (syn_form_fields _ _ _).2.1,
      (syn_form_fields _ _ _).2.2]

private theorem grammarHasCode_step (j : ℕ) (js : List ℕ) (hr : grammarLocal j js)
    (ih : ∀ k ∈ js, GrammarHasCode k) : GrammarHasCode j := by
  unfold grammarLocal at hr
  unfold GrammarHasCode
  by_cases h : j % 2 = 0
  · rw [if_pos h] at hr ⊢
    apply termHasCode_step _ _ hr.2
    intro k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    simpa only [GrammarHasCode, if_pos (hr.1 i hi)] using ih i hi
  · rw [if_neg h] at hr ⊢
    let f := synFree j
    let n := synDepth j
    let c := synWord j
    let u := atD js 0
    let v := atD js 1
    let a := synWord u
    let b := synWord v
    have ht {k x : ℕ} (hm : k ∈ js) (he : k = synTerm f n x) :
        ∃ t : arith.Term (Fin f ⊕ Fin n), termCode t = x :=
      (grammarHasCode_term f n x).mp (he ▸ ih k hm)
    have hf {k d x : ℕ} (hm : k ∈ js) (he : k = synForm f d x) :
        ∃ φ : arith.BoundedFormula (Fin f) d, formulaWord φ = x :=
      (grammarHasCode_form f d x).mp (he ▸ ih k hm)
    change (js = [] ∧ c = falsumWord n) ∨
      (js = [u, v] ∧ u = synTerm f n a ∧ v = synTerm f n b ∧
        (c = equalWord n a b ∨ c = leWord n a b)) ∨
      (js = [u, v] ∧ u = synForm f n a ∧ v = synForm f n b ∧ c = impCode a b) ∨
      (js = [u] ∧ u = synForm f (n + 1) a ∧ c = allWord a) at hr
    change ∃ φ : arith.BoundedFormula (Fin f) n, formulaWord φ = c
    rcases hr with ⟨_, he⟩ | ⟨hjs, hu, hv, he⟩ | ⟨hjs, hu, hv, he⟩ | ⟨hjs, hu, he⟩
    · exact ⟨⊥, (formulaWord_falsum (Fin f) n).trans he.symm⟩
    · obtain ⟨t, ht'⟩ := ht (by rw [hjs]; simp) hu
      obtain ⟨s, hs⟩ := ht (by rw [hjs]; simp) hv
      rcases he with he | he
      · exact ⟨t.bdEqual s, by rw [formulaWord_equal, ht', hs, he]⟩
      · exact ⟨leFormula t s, by rw [formulaWord_le, ht', hs, he]⟩
    · obtain ⟨φ, hp⟩ := hf (by rw [hjs]; simp) hu
      obtain ⟨ψ, hq⟩ := hf (by rw [hjs]; simp) hv
      exact ⟨φ.imp ψ, by rw [formulaWord_imp, hp, hq, he]⟩
    · obtain ⟨φ, hp⟩ := hf (by rw [hjs]; simp) hu
      exact ⟨φ.all, by rw [formulaWord_all, hp, he]⟩

private theorem grammarDerives_sound {j : ℕ} (h : CodeDerives grammarRule j) : GrammarHasCode j := by
  induction h with
  | step j js hr _ ih => exact grammarHasCode_step j js ((grammarRule_iff _ _).mp hr) ih

private theorem grammarDerives_iff_form (f n a : ℕ) :
    CodeDerives grammarRule (synForm f n a) ↔
      ∃ φ : arith.BoundedFormula (Fin f) n, formulaWord φ = a :=
  ⟨fun h => (grammarHasCode_form f n a).mp (grammarDerives_sound h),
    fun ⟨φ, h⟩ => h ▸ grammarDerives_form φ⟩

private theorem primrec_synTerm {α : Type} [Primcodable α] {f n a : α → ℕ}
    (hf : Primrec f) (hn : Primrec n) (ha : Primrec a) :
    Primrec (fun x => synTerm (f x) (n x) (a x)) :=
  Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp hf (Primrec₂.natPair.comp hn ha))

private theorem primrec_synForm {α : Type} [Primcodable α] {f n a : α → ℕ}
    (hf : Primrec f) (hn : Primrec n) (ha : Primrec a) :
    Primrec (fun x => synForm (f x) (n x) (a x)) :=
  Primrec.succ.comp (primrec_synTerm hf hn ha)

private theorem prHalf : Primrec (fun j : ℕ => j / 2) :=
  Primrec.nat_div.comp Primrec.id (Primrec.const 2)

private theorem prEven : PrimrecPred (fun j : ℕ => j % 2 = 0) :=
  Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)

private theorem prSynFree : Primrec synFree := prLeft.comp prHalf
private theorem prSynDepth : Primrec synDepth := prLeft.comp (prRight.comp prHalf)
private theorem prSynWord : Primrec synWord := prRight.comp (prRight.comp prHalf)

private theorem primrec_formulaLocal : PrimrecRel formulaLocal := by
  let J := ℕ × List ℕ
  have hf : Primrec (fun p : J => synFree p.1) := prSynFree.comp Primrec.fst
  have hn : Primrec (fun p : J => synDepth p.1) := prSynDepth.comp Primrec.fst
  have hc : Primrec (fun p : J => synWord p.1) := prSynWord.comp Primrec.fst
  have hu : Primrec (fun p : J => atD p.2 0) := prAtD.comp Primrec.snd (Primrec.const 0)
  have hv : Primrec (fun p : J => atD p.2 1) := prAtD.comp Primrec.snd (Primrec.const 1)
  have ha := prSynWord.comp hu
  have hb := prSynWord.comp hv
  have hnil := Primrec.eq.comp (Primrec.snd : Primrec (fun p : J => p.2)) (Primrec.const [])
  have hone := Primrec.eq.comp Primrec.snd (prCons hu (Primrec.const []))
  have htwo := Primrec.eq.comp Primrec.snd (prCons hu (prCons hv (Primrec.const [])))
  exact (hnil.and (Primrec.eq.comp hc (primrec_falsumWord.comp hn))).or
    ((htwo.and ((Primrec.eq.comp hu (primrec_synTerm hf hn ha)).and
      ((Primrec.eq.comp hv (primrec_synTerm hf hn hb)).and
        ((Primrec.eq.comp hc (primrec_equalWord hn ha hb)).or
          (Primrec.eq.comp hc (primrec_leWord hn ha hb)))))).or
      ((htwo.and ((Primrec.eq.comp hu (primrec_synForm hf hn ha)).and
        ((Primrec.eq.comp hv (primrec_synForm hf hn hb)).and
          (Primrec.eq.comp hc (primrec_impCode.comp ha hb))))).or
        (hone.and ((Primrec.eq.comp hu (primrec_synForm hf (Primrec.succ.comp hn) ha)).and
          (Primrec.eq.comp hc (primrec_allWord.comp ha))))))

private theorem primrec_grammarLocal : PrimrecRel grammarLocal := by
  have hall : PrimrecPred (fun p : ℕ × List ℕ => ∀ k ∈ p.2, k % 2 = 0) :=
    prEven.forall_mem_list.comp Primrec.snd
  have ht : PrimrecPred (fun p : ℕ × List ℕ => termLocal (p.1 / 2) (p.2.map (· / 2))) :=
    primrec_termLocal.comp (prHalf.comp Primrec.fst)
      (Primrec.list_map Primrec.snd (prHalf.comp Primrec.snd).to₂)
  exact (((prEven.comp Primrec.fst).and (hall.and ht)).or
    ((prEven.comp Primrec.fst).not.and primrec_formulaLocal)).of_eq (by
      rintro ⟨j, js⟩
      by_cases h : j % 2 = 0 <;> simp [grammarLocal, h])

private theorem primrec_grammarRule : Primrec₂ grammarRule := by
  classical
  refine primrec_grammarLocal.decide.of_eq fun j js => ?_
  cases h : grammarRule j js
  · have hn : ¬grammarLocal j js := by simpa [h] using (grammarRule_iff j js).mpr
    simp [hn]
  · simp [(grammarRule_iff j js).mp h]

private theorem bodyCode_formulaWord {n : ℕ} (φ : arith.BoundedFormula Empty n) :
    bodyCode φ = formulaWord φ := by
  unfold bodyCode numeralsOfFormula formulaWord
  rw [← encode_map_encode φ.listEncode, formula_numerals_relabel Empty.elim (fun e => e.elim)]

private theorem sentenceCode_formulaWord (φ : arith.Sentence) :
    sentenceCode φ = formulaWord φ :=
  (sentenceCode_numerals φ).symm.trans (bodyCode_formulaWord φ)

private def emptyFin : Empty ≃ Fin 0 :=
  ⟨Empty.elim, Fin.elim0, fun e => e.elim, fun e => Fin.elim0 e⟩

private theorem termCode_relabel {α β : Type} [Encodable α] [Encodable β]
    (g : α → β) (hg : ∀ x, Encodable.encode (g x) = Encodable.encode x)
    {n : ℕ} (t : arith.Term (α ⊕ Fin n)) :
    termCode (t.relabel (Sum.map g id)) = termCode t := by
  unfold termCode
  rw [← encode_map_encode (t.relabel _).listEncode, ← encode_map_encode t.listEncode]
  congr 1
  apply term_numerals_relabel
  intro x
  cases x <;> simp [hg]

private theorem formulaWord_relabelEquiv {α β : Type} [Encodable α] [Encodable β]
    (g : α ≃ β) (hg : ∀ x, Encodable.encode (g x) = Encodable.encode x)
    {n : ℕ} (φ : arith.BoundedFormula α n) :
    formulaWord (BoundedFormula.relabelEquiv g φ) = formulaWord φ := by
  have ht {n : ℕ} (t : arith.Term (α ⊕ Fin n)) :
      termCode ((Term.relabelEquiv (g.sumCongr (Equiv.refl _))) t) = termCode t :=
    termCode_relabel g hg t
  induction φ with
  | @falsum d =>
    change formulaWord (⊥ : arith.BoundedFormula β d) = formulaWord (⊥ : arith.BoundedFormula α d)
    rw [formulaWord_falsum, formulaWord_falsum]
  | equal t s =>
    change formulaWord (((Term.relabelEquiv (g.sumCongr (Equiv.refl _))) t).bdEqual
      ((Term.relabelEquiv (g.sumCongr (Equiv.refl _))) s)) = formulaWord (t.bdEqual s)
    rw [formulaWord_equal, formulaWord_equal, ht, ht]
  | rel R ts =>
    cases R
    have he : ts = ![ts 0, ts 1] := by funext i; fin_cases i <;> rfl
    rw [he]
    change formulaWord (leFormula ((Term.relabelEquiv (g.sumCongr (Equiv.refl _))) (ts 0))
      ((Term.relabelEquiv (g.sumCongr (Equiv.refl _))) (ts 1))) = formulaWord (leFormula (ts 0) (ts 1))
    rw [formulaWord_le, formulaWord_le, ht, ht]
  | imp φ ψ hp hq =>
    change formulaWord ((BoundedFormula.relabelEquiv g φ).imp (BoundedFormula.relabelEquiv g ψ)) = _
    rw [formulaWord_imp, formulaWord_imp, hp, hq]
  | all φ hp =>
    change formulaWord (BoundedFormula.relabelEquiv g φ).all = _
    rw [formulaWord_all, formulaWord_all, hp]

private theorem grammarCert_formEmpty (n c : ℕ) :
    CodeDerives grammarRule (synForm 0 n c) ↔ ∃ φ : arith.BoundedFormula Empty n, formulaWord φ = c := by
  rw [grammarDerives_iff_form]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨BoundedFormula.relabelEquiv emptyFin.symm φ,
      formulaWord_relabelEquiv emptyFin.symm (fun e => Fin.elim0 e) φ⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨BoundedFormula.relabelEquiv emptyFin φ,
      formulaWord_relabelEquiv emptyFin (fun e => e.elim) φ⟩

private theorem grammarCert_termEmpty (n c : ℕ) :
    CodeDerives grammarRule (synTerm 0 n c) ↔ ∃ t : arith.Term (Empty ⊕ Fin n), termCode t = c := by
  constructor
  · intro h
    obtain ⟨t, rfl⟩ := (grammarHasCode_term 0 n c).mp (grammarDerives_sound h)
    exact ⟨t.relabel (Sum.map Fin.elim0 id), termCode_relabel Fin.elim0 (fun e => Fin.elim0 e) t⟩
  · rintro ⟨t, rfl⟩
    have h := grammarDerives_term (t.relabel (Sum.map (Empty.elim : Empty → Fin 0) id))
    rwa [termCode_relabel Empty.elim (fun e => e.elim)] at h

private theorem grammarCert_sentence (c : ℕ) :
    CodeDerives grammarRule (synForm 0 0 c) ↔ ∃ φ : arith.Sentence, sentenceCode φ = c := by
  rw [grammarCert_formEmpty]
  simp only [sentenceCode_formulaWord]

private theorem henkinTerm_eval {n : ℕ} (t : arith.Term (Empty ⊕ Fin n)) (w : Fin n → ℕ) :
    termEval henkinSucc henkinAdd henkinMul [] (List.ofFn w) (termCode t) = henkinTerm t w := by
  let g : Empty ⊕ Fin n → Fin 0 ⊕ Fin n := Sum.map Empty.elim id
  have hc : termCode (t.relabel g) = termCode t := termCode_relabel Empty.elim (fun e => e.elim) t
  have hf : List.ofFn (Fin.elim0 : Fin 0 → ℕ) = [] := by simp
  rw [← hc, ← hf, eval_termCode _ henkinOps henkinSucc henkinAdd henkinMul rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
  letI := henkinOps
  rw [Term.realize_relabel]
  congr 1
  funext i
  cases i with
  | inl i => exact i.elim
  | inr i => rfl

private theorem primrec_henkinSucc : Primrec henkinSucc :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id) (Primrec.const 1)

private theorem primrec_henkinAdd : Primrec₂ henkinAdd :=
  Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ (Primrec₂.const 5) Primrec₂.natPair) (Primrec₂.const 2)

private theorem primrec_henkinMul : Primrec₂ henkinMul :=
  Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ (Primrec₂.const 5) Primrec₂.natPair) (Primrec₂.const 3)

private theorem primrec_henkinWitness : Primrec₂ henkinWitness :=
  Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ (Primrec₂.const 5) Primrec₂.natPair) (Primrec₂.const 4)

private theorem envCode_snoc {n : ℕ} (w : Fin n → ℕ) (x : ℕ) :
    envCode (Fin.snoc w x) = Encodable.encode (List.ofFn w ++ [x]) := by
  rw [envCode, List.ofFn_succ']
  simp [Function.comp_def]

private theorem reducible_primrecPred {A : Set ℕ} {P : ℕ → Prop} (h : PrimrecPred P) :
    SetTuringReducible {n | P n} A := by
  classical
  refine RecursiveIn.iff_nat.mpr ((total_primrec (Primrec.ite h
    (Primrec.const 1) (Primrec.const 0))).of_eq ?_)
  intro n
  by_cases hn : P n <;> simp [oracleBit, hn]

private theorem reducible_preimage {A B : Set ℕ} (h : SetTuringReducible A B)
    {g : ℕ → ℕ} (hg : Primrec g) : SetTuringReducible {n | g n ∈ A} B := by
  refine RecursiveIn.iff_nat.mpr ((total_comp (RecursiveIn.iff_nat.mp h) (total_primrec hg)).of_eq ?_)
  intro n
  rfl

private theorem reducible_inter {A B Z : Set ℕ} (hA : SetTuringReducible A Z)
    (hB : SetTuringReducible B Z) : SetTuringReducible (A ∩ B) Z := by
  refine RecursiveIn.iff_nat.mpr ((total_comp (total_primrec
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)))
    (total_pair (RecursiveIn.iff_nat.mp hA) (RecursiveIn.iff_nat.mp hB))).of_eq ?_)
  intro n
  rw [Nat.unpair_pair]
  by_cases ha : n ∈ A <;> by_cases hb : n ∈ B <;> simp [oracleBit, ha, hb]

private theorem reducible_below_zeroJump (A : Set ℕ) {i j : ℕ} (h : i ≤ j)
    (hA : SetTuringReducible A (zeroJump i)) : SetTuringReducible A (zeroJump j) := by
  induction h with
  | refl => exact hA
  | step h ih => exact TuringReducible.trans ih (jump_increasing _)

private theorem ce_derives {rule : ℕ → List ℕ → Bool} (hr : Primrec₂ rule) (A : Set ℕ) :
    SetComputablyEnumerableRelativeTo {j | CodeDerives rule j} A := by
  let Q : Set ℕ := {p | p.unpair.1 ∈ certCheck rule ((Encodable.decode p.unpair.2).getD [])}
  have hm : PrimrecRel (fun k (l : List ℕ) => k ∈ l) :=
    ((Primrec.eq : PrimrecRel (fun a b : ℕ => a = b)).exists_mem_list.comp₂
      Primrec₂.right Primrec₂.left).of_eq (by simp)
  have hQ : PrimrecPred (fun n => n ∈ Q) :=
    hm.comp (Primrec.fst.comp Primrec.unpair) ((primrec_certCheck hr).comp
      (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
        (Primrec.const [])))
  have he : {j | ∃ y, Nat.pair j y ∈ Q} = {j | CodeDerives rule j} := by
    ext j
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, derives_iff_cert]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(Encodable.decode y).getD [], by simpa [Q] using hy⟩
    · rintro ⟨rows, hr⟩
      exact ⟨Encodable.encode rows, by simpa [Q] using hr⟩
  rw [← he]
  exact ce_exists (reducible_primrecPred hQ)

private theorem ce_diagram_unsat (P : ℕ → ℕ → (ℕ → Bool) → Prop) (b : ℕ → ℕ → ℕ)
    (hl : ∀ q j (p r : ℕ → Bool), (∀ i < b q j, p i = r i) → (P q j p ↔ P q j r))
    (hP : PrimrecRel (fun (qj : ℕ × ℕ) (a : ℕ) => P qj.1 qj.2 a.testBit))
    (hb : Primrec₂ b) (A : Set ℕ) :
    SetComputablyEnumerableRelativeTo {q | ¬∃ p, ∀ j, P q j p} A := by
  let bad : Set ℕ := {w | ¬∃ a < 2 ^ prefixBound (b w.unpair.1) w.unpair.2,
    ∀ j < w.unpair.2, P w.unpair.1 j a.testBit}
  let width (w : ℕ) := prefixBound (b w.unpair.1) w.unpair.2
  have hwidth : Primrec width :=
    Primrec.list_foldr (Primrec.list_range.comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.const 0) (Primrec.nat_max.comp
        (hb.comp ((Primrec.fst.comp Primrec.unpair).comp Primrec.fst)
          (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  have hrow : PrimrecRel (fun j (qa : ℕ) => P qa.unpair.1 j qa.unpair.2.testBit) :=
    hP.comp₂ ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair Primrec.fst).to₂
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to₂
  have hall' : PrimrecRel (fun (m qa : ℕ) => ∀ j < m, P qa.unpair.1 j qa.unpair.2.testBit) :=
    PrimrecRel.forall_lt hrow
  have hm : Primrec₂ (fun (_ : ℕ) (w : ℕ) => w.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to₂
  have hqa : Primrec₂ (fun (a w : ℕ) => Nat.pair w.unpair.1 a) :=
    Primrec₂.natPair.comp₂ (Primrec.fst.comp₂ (Primrec.unpair.comp₂ Primrec₂.right)) Primrec₂.left
  have hall : PrimrecRel (fun (a w : ℕ) => ∀ j < w.unpair.2, P w.unpair.1 j a.testBit) :=
    (PrimrecRel.comp₂ hall' hm hqa).of_eq (by simp)
  have hbad : PrimrecPred (fun w => w ∈ bad) :=
    (hall.exists_lt.comp (primrec_pow.comp (Primrec.const 2) hwidth) Primrec.id).not
  have he : {q | ∃ y, Nat.pair q y ∈ bad} = {q | ¬∃ p, ∀ j, P q j p} := by
    classical
    ext q
    simp only [Set.mem_setOf_eq, bad, Nat.unpair_pair, diagram_compact_bits (P q) (b q) (hl q),
      not_forall]
  rw [← he]
  exact ce_exists (reducible_primrecPred hbad)

private theorem recursive_initialBits (A : Set ℕ) :
    Nat.RecursiveIn {fun n => Part.some (oracleBit A n)}
      (fun n => Part.some (Encodable.encode (initialBits A n))) := by
  let O : Set (ℕ →. ℕ) := {fun n => Part.some (oracleBit A n)}
  have hA : Nat.RecursiveIn O (fun n => Part.some (oracleBit A n)) :=
    .oracle _ (Set.mem_singleton _)
  let cat (l b : ℕ) := Encodable.encode (numList l ++ [b])
  have hcat : Primrec₂ cat :=
    Primrec.encode.comp₂ (Primrec.list_append.comp₂ (primrec_numList.comp₂ Primrec₂.left)
      (Primrec.list_cons.comp₂ Primrec₂.right (Primrec₂.const [])))
  have hi : Primrec (fun n : ℕ => n.unpair.2.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)
  have hx : Primrec (fun n : ℕ => n.unpair.2.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)
  have hs : Nat.RecursiveIn O (fun n => Part.some (cat n.unpair.2.unpair.2
      (oracleBit A n.unpair.2.unpair.1))) := by
    refine (total_comp (total_primrec (Primrec₂.unpaired.mpr hcat))
      (total_pair (total_primrec hx) (total_comp hA (total_primrec hi)))).of_eq ?_
    intro n
    rw [Nat.unpaired, Nat.unpair_pair]
  have hpair : Nat.RecursiveIn O (fun n => Part.some (Encodable.encode (initialBits A n.unpair.2))) := by
    refine (Nat.RecursiveIn.zero.prec hs).of_eq ?_
    intro n
    cases h : n.unpair with
    | mk a b =>
      simp only [h]
      clear h n
      induction b with
      | zero => rfl
      | succ b ih =>
        dsimp only [Part.bind_eq_bind] at ih ⊢
        simp only [Nat.unpair_pair] at ih ⊢
        rw [ih, Part.bind_some]
        congr 1
        simp [initialBits, cat, numList_encode, List.range_succ]
  refine (total_comp hpair (total_primrec (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id))).of_eq ?_
  intro n
  rw [Nat.unpair_pair]
  rfl

private theorem ce_iff_reducible_witness (S A : Set ℕ) :
    SetComputablyEnumerableRelativeTo S A ↔
      ∃ R : Set ℕ, SetTuringReducible R A ∧ ∀ n, n ∈ S ↔ ∃ t, Nat.pair n t ∈ R := by
  constructor
  · rintro ⟨c, hc⟩
    let R : Set ℕ := {p | (c.evaln p.unpair.2.unpair.2
      (Nat.pair p.unpair.1 (Encodable.encode (initialBits A p.unpair.2.unpair.1)))).isSome}
    refine ⟨R, ?_, fun n => ?_⟩
    · let O : Set (ℕ →. ℕ) := {fun n => Part.some (oracleBit A n)}
      have hl : Primrec (fun n : ℕ => n.unpair.1) := Primrec.fst.comp Primrec.unpair
      have hr : Primrec (fun n : ℕ => n.unpair.2) := Primrec.snd.comp Primrec.unpair
      have harg : Nat.RecursiveIn O (fun p => Part.some
          (Nat.pair p.unpair.1 (Encodable.encode (initialBits A p.unpair.2.unpair.1)))) :=
        total_pair (total_primrec hl)
          (total_comp (recursive_initialBits A) (total_primrec (hl.comp hr)))
      let test (p : ℕ) := if (c.evaln p.unpair.1 p.unpair.2).isSome then 1 else 0
      have htest : Primrec test := Primrec.ite
        (Primrec.eq.comp (Primrec.option_isSome.comp
          (Nat.Partrec.Code.primrec_evaln.comp
            (((Primrec.fst.comp Primrec.unpair).pair (Primrec.const c)).pair
              (Primrec.snd.comp Primrec.unpair)))) (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0)
      refine RecursiveIn.iff_nat.mpr ((total_comp (total_primrec htest)
        (total_pair (total_primrec (hr.comp hr)) harg)).of_eq ?_)
      intro p
      simp only [test, Nat.unpair_pair]
      unfold oracleBit
      classical
      simp only [R, Set.mem_setOf_eq]
    · rw [hc]
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hk
        obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hv
        refine ⟨Nat.pair k t, ?_⟩
        simpa only [R, Set.mem_setOf_eq, Nat.unpair_pair, Option.isSome_iff_exists, initialBits]
          using ⟨v, ht⟩
      · rintro ⟨w, hw⟩
        simp only [R, Set.mem_setOf_eq, Nat.unpair_pair, Option.isSome_iff_exists] at hw
        obtain ⟨v, hv⟩ := hw
        exact ⟨w.unpair.1, Part.dom_iff_mem.mpr
          ⟨v, Nat.Partrec.Code.evaln_complete.mpr ⟨w.unpair.2, hv⟩⟩⟩
  · rintro ⟨R, hR, h⟩
    have he : S = {n | ∃ t, Nat.pair n t ∈ R} := Set.ext h
    rw [he]
    exact ce_exists hR

private theorem recursive_countChoices {C A : Set ℕ} (hC : SetTuringReducible C A) :
    Nat.RecursiveIn {fun n => Part.some (oracleBit A n)}
      (fun n => Part.some (countChoices C n.unpair.1 n.unpair.2)) := by
  let O : Set (ℕ →. ℕ) := {fun n => Part.some (oracleBit A n)}
  have hC' : Nat.RecursiveIn O (fun n => Part.some (oracleBit C n)) :=
    RecursiveIn.iff_nat.mp hC
  have hi : Primrec (fun n : ℕ => (Nat.unpair (Nat.unpair n).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have ha : Primrec (fun n : ℕ => (Nat.unpair (Nat.unpair n).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hq := Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair) hi
  have hadd : Nat.RecursiveIn O (fun n : ℕ => Part.some ((Nat.unpair n).1 + (Nat.unpair n).2)) :=
    total_primrec (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))
  have hstep : Nat.RecursiveIn O (fun p : ℕ => Part.some
      (p.unpair.2.unpair.2 + oracleBit C (Nat.pair p.unpair.1 p.unpair.2.unpair.1))) := by
    refine (total_comp hadd (total_pair (total_primrec ha)
      (total_comp hC' (total_primrec hq)))).of_eq fun n => ?_
    rw [Nat.unpair_pair]
  have hcount : Nat.RecursiveIn O (fun n => Part.some (countChoices C n.unpair.1 n.unpair.2)) := by
    refine (Nat.RecursiveIn.zero.prec hstep).of_eq fun n => ?_
    cases he : Nat.unpair n with
    | mk a b =>
      simp only [he]
      clear he n
      induction b with
      | zero =>
        have hz : countChoices C a 0 = 0 := by simp [countChoices]
        change (0 : Part ℕ) = Part.some (countChoices C a 0)
        rw [hz]
        rfl
      | succ b ih =>
        dsimp only [Part.bind_eq_bind] at ih ⊢
        simp only [Nat.unpair_pair] at ih ⊢
        rw [ih, Part.bind_some]
        congr 1
        exact (Finset.sum_range_succ _ _).symm
  exact hcount

private theorem reducible_bounded_forall {R A : Set ℕ} (hR : SetTuringReducible R A) :
    SetTuringReducible {n | ∀ i < n.unpair.2, Nat.pair n.unpair.1 i ∈ R} A := by
  have hc := recursive_countChoices (reducible_compl hR)
  have hz : Primrec (fun n : ℕ => if n = 0 then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1) (Primrec.const 0)
  refine RecursiveIn.iff_nat.mpr ((total_comp (total_primrec hz) hc).of_eq ?_)
  intro n
  have he : countChoices Rᶜ n.unpair.1 n.unpair.2 = 0 ↔
      n ∈ {v | ∀ i < v.unpair.2, Nat.pair v.unpair.1 i ∈ R} := by
    classical
    simp [countChoices_eq_zero, Set.mem_compl_iff]
  change Part.some (if countChoices Rᶜ n.unpair.1 n.unpair.2 = 0 then 1 else 0) = _
  by_cases hn : countChoices Rᶜ n.unpair.1 n.unpair.2 = 0
  · simp [hn, oracleBit, he.mp hn]
  · simp [hn, oracleBit, mt he.mpr hn]

private theorem ce_bounded_forall {S A : Set ℕ} (hS : SetComputablyEnumerableRelativeTo S A) :
    SetComputablyEnumerableRelativeTo {n | ∀ i < n.unpair.2, Nat.pair n.unpair.1 i ∈ S} A := by
  obtain ⟨R, hR, hs⟩ := (ce_iff_reducible_witness S A).mp hS
  let req (x : ℕ) := Nat.pair (Nat.pair x.unpair.1.unpair.1 x.unpair.2)
    (((numList x.unpair.1.unpair.2)[x.unpair.2]?).getD 0)
  let Q : Set ℕ := {x | req x ∈ R}
  have hl : Primrec (fun n : ℕ => n.unpair.1) := Primrec.fst.comp Primrec.unpair
  have hr : Primrec (fun n : ℕ => n.unpair.2) := Primrec.snd.comp Primrec.unpair
  have hreq : Primrec req :=
    Primrec₂.natPair.comp (Primrec₂.natPair.comp (hl.comp hl) hr)
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (primrec_numList.comp (hr.comp hl)) hr) (Primrec.const 0))
  have hQ : SetTuringReducible Q A := reducible_preimage hR hreq
  let input (x : ℕ) := Nat.pair (Nat.pair x.unpair.1.unpair.1 x.unpair.2) x.unpair.1.unpair.2
  let W : Set ℕ := {x | ∀ i < (input x).unpair.2, Nat.pair (input x).unpair.1 i ∈ Q}
  have hinput : Primrec input :=
    Primrec₂.natPair.comp (Primrec₂.natPair.comp (hl.comp hl) hr) (hr.comp hl)
  have hW : SetTuringReducible W A := reducible_preimage (reducible_bounded_forall hQ) hinput
  refine (ce_iff_reducible_witness _ A).mpr ⟨W, hW, fun n => ?_⟩
  simp only [Set.mem_setOf_eq, W, Q, input, req, Nat.unpair_pair, hs]
  constructor
  · intro h
    classical
    let w (i : Fin n.unpair.2) := (h i i.isLt).choose
    refine ⟨Encodable.encode (List.ofFn w), fun i hi => ?_⟩
    have hw := envCode_get w ⟨i, hi⟩
    rw [envCode] at hw
    rw [hw]
    exact (h i hi).choose_spec
  · rintro ⟨w, hw⟩ i hi
    exact ⟨_, hw i hi⟩

private theorem ce_preimage {S A : Set ℕ} (hS : SetComputablyEnumerableRelativeTo S A)
    {f : ℕ → ℕ} (hf : Primrec f) : SetComputablyEnumerableRelativeTo {n | f n ∈ S} A := by
  obtain ⟨R, hR, he⟩ := (ce_iff_reducible_witness S A).mp hS
  let Q : Set ℕ := {n | Nat.pair (f n.unpair.1) n.unpair.2 ∈ R}
  refine (ce_iff_reducible_witness _ A).mpr ⟨Q, reducible_preimage hR
    (Primrec₂.natPair.comp (hf.comp prLeft) prRight), fun n => ?_⟩
  simpa only [Q, Set.mem_setOf_eq, Nat.unpair_pair] using he (f n)

private theorem ce_inter {S T A : Set ℕ} (hS : SetComputablyEnumerableRelativeTo S A)
    (hT : SetComputablyEnumerableRelativeTo T A) : SetComputablyEnumerableRelativeTo (S ∩ T) A := by
  obtain ⟨R, hR, hr⟩ := (ce_iff_reducible_witness S A).mp hS
  obtain ⟨Q, hQ, hq⟩ := (ce_iff_reducible_witness T A).mp hT
  let W₁ : Set ℕ := {n | Nat.pair n.unpair.1 n.unpair.2.unpair.1 ∈ R}
  let W₂ : Set ℕ := {n | Nat.pair n.unpair.1 n.unpair.2.unpair.2 ∈ Q}
  have hW₁ : SetTuringReducible W₁ A :=
    reducible_preimage hR (Primrec₂.natPair.comp prLeft (prLeft.comp prRight))
  have hW₂ : SetTuringReducible W₂ A :=
    reducible_preimage hQ (Primrec₂.natPair.comp prLeft (prRight.comp prRight))
  refine (ce_iff_reducible_witness _ A).mpr ⟨W₁ ∩ W₂, reducible_inter hW₁ hW₂, fun n => ?_⟩
  simp only [W₁, W₂, Set.mem_inter_iff, Set.mem_setOf_eq, hr, hq, Nat.unpair_pair]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨Nat.pair x y, by simpa using And.intro hx hy⟩
  · rintro ⟨w, h₁, h₂⟩
    exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩

private theorem reducible_union {R Q A : Set ℕ} (hR : SetTuringReducible R A)
    (hQ : SetTuringReducible Q A) : SetTuringReducible (R ∪ Q) A := by
  have h := reducible_compl (reducible_inter (reducible_compl hR) (reducible_compl hQ))
  simpa only [← Set.compl_union, compl_compl] using h

private theorem ce_union {S T A : Set ℕ} (hS : SetComputablyEnumerableRelativeTo S A)
    (hT : SetComputablyEnumerableRelativeTo T A) : SetComputablyEnumerableRelativeTo (S ∪ T) A := by
  obtain ⟨R, hR, hr⟩ := (ce_iff_reducible_witness S A).mp hS
  obtain ⟨Q, hQ, hq⟩ := (ce_iff_reducible_witness T A).mp hT
  refine (ce_iff_reducible_witness _ A).mpr ⟨R ∪ Q, reducible_union hR hQ, fun n => ?_⟩
  simp only [Set.mem_union, hr, hq, exists_or]

private theorem ce_project {S A : Set ℕ} (hS : SetComputablyEnumerableRelativeTo S A) :
    SetComputablyEnumerableRelativeTo {n | ∃ w, Nat.pair n w ∈ S} A := by
  obtain ⟨R, hR, hr⟩ := (ce_iff_reducible_witness S A).mp hS
  let Q : Set ℕ := {n | Nat.pair (Nat.pair n.unpair.1 n.unpair.2.unpair.1) n.unpair.2.unpair.2 ∈ R}
  have hQ : SetTuringReducible Q A := reducible_preimage hR
    (Primrec₂.natPair.comp (Primrec₂.natPair.comp prLeft (prLeft.comp prRight)) (prRight.comp prRight))
  refine (ce_iff_reducible_witness _ A).mpr ⟨Q, hQ, fun n => ?_⟩
  simp only [Q, Set.mem_setOf_eq, hr, Nat.unpair_pair]
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨Nat.pair x y, by simpa⟩
  · rintro ⟨z, h⟩
    exact ⟨_, _, h⟩

private theorem ce_list_forall {S A : Set ℕ} (hS : SetComputablyEnumerableRelativeTo S A)
    {l : ℕ → List ℕ} (hl : Primrec l) :
    SetComputablyEnumerableRelativeTo {n | ∀ x ∈ l n, x ∈ S} A := by
  let Q : Set ℕ := {w | atD (l w.unpair.1) w.unpair.2 ∈ S}
  have hQ : SetComputablyEnumerableRelativeTo Q A :=
    ce_preimage hS (prAtD.comp (hl.comp prLeft) prRight)
  have h := ce_preimage (ce_bounded_forall hQ)
    (Primrec₂.natPair.comp Primrec.id (Primrec.list_length.comp hl))
  refine (show {n | ∀ x ∈ l n, x ∈ S} =
      {n | Nat.pair n (l n).length ∈ {w | ∀ i < w.unpair.2, Nat.pair w.unpair.1 i ∈ Q}} from ?_) ▸ h
  ext n
  simp only [Set.mem_setOf_eq, Nat.unpair_pair, Q]
  constructor
  · intro h i hi
    apply h
    unfold atD
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem _
  · intro h x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    have hlt : i < (l n).length := (List.getElem?_eq_some_iff.mp hi).choose
    simpa [atD, hi] using h i hlt

private theorem ce_primrecPred {A : Set ℕ} {P : ℕ → Prop} (hP : PrimrecPred P) :
    SetComputablyEnumerableRelativeTo {n | P n} A :=
  ce_of_reducible (reducible_primrecPred hP)

private theorem ce_at_higher_level {S : Set ℕ} {i j : ℕ} (hij : i ≤ j)
    (hS : SetComputablyEnumerableRelativeTo S (zeroJump i)) :
    SetComputablyEnumerableRelativeTo S (zeroJump j) := by
  obtain ⟨R,hR,he⟩ := (ce_iff_reducible_witness S (zeroJump i)).mp hS
  exact (ce_iff_reducible_witness S (zeroJump j)).mpr ⟨R, reducible_below_zeroJump _ hij hR, he⟩

private abbrev Clause := List ℕ × List ℕ

private def ClauseHolds (p : ℕ → Prop) (c : Clause) : Prop :=
  (∀ i ∈ c.1, p i) → ∃ i ∈ c.2, p i

private def eqIdx (a b : ℕ) : ℕ := 3 * Nat.pair a b
private def leIdx (a b : ℕ) : ℕ := 3 * Nat.pair a b + 1
private def frmIdx (a e : ℕ) : ℕ := 3 * Nat.pair a e + 2

private theorem prEqIdx : Primrec₂ eqIdx :=
  Primrec.nat_mul.comp₂ (Primrec₂.const 3) Primrec₂.natPair
private theorem prLeIdx : Primrec₂ leIdx := Primrec.succ.comp prEqIdx
private theorem prFrmIdx : Primrec₂ frmIdx := Primrec.succ.comp (Primrec.succ.comp prEqIdx)

private def fixEnv (n e : ℕ) : List ℕ :=
  (List.range n).map (atD (numList e))

private theorem fixEnv_eq {n : ℕ} (e : ℕ) :
    fixEnv n e = List.ofFn (fun i : Fin n => atD (numList e) i) := by
  apply List.ext_getElem
  · simp [fixEnv]
  · intro i hi hj
    simp [fixEnv]

private theorem fixEnv_code {n : ℕ} (w : Fin n → ℕ) :
    fixEnv n (envCode w) = List.ofFn w := by
  rw [fixEnv_eq]
  congr 1
  funext i
  exact envCode_get w i

private theorem prFixEnv : Primrec₂ fixEnv :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (prAtD.comp ((primrec_numList.comp Primrec.snd).comp Primrec.fst) Primrec.snd).to₂

private theorem prInList : PrimrecRel (fun (a : ℕ) (l : List ℕ) => a ∈ l) :=
  ((Primrec.eq : PrimrecRel (fun a b : ℕ => a = b)).exists_mem_list.comp₂
    Primrec₂.right Primrec₂.left).of_eq (by simp)

private noncomputable def certNodes (s : ℕ) : List ℕ :=
  certCheck grammarRule ((Encodable.decode s).getD [])

private theorem primrec_certNodes : Primrec certNodes :=
  (primrec_certCheck primrec_grammarRule).comp
    (Primrec.option_getD.comp Primrec.decode (Primrec.const []))

private theorem certNodes_sound {s k : ℕ} (h : k ∈ certNodes s) : CodeDerives grammarRule k :=
  certCheck_sound _ h

private theorem certNodes_cover (js : List ℕ) (h : ∀ j ∈ js, CodeDerives grammarRule j) :
    ∃ s, ∀ j ∈ js, j ∈ certNodes s := by
  obtain ⟨rows, hr⟩ := certCheck_cover js (fun j hj => certCheck_complete (h j hj))
  exact ⟨Encodable.encode rows, by simpa [certNodes] using hr⟩

private def congruenceRows (a b c d : ℕ) : List Clause :=
  [([], [eqIdx a a]), ([eqIdx a b], [eqIdx b a]),
    ([eqIdx a b, eqIdx b c], [eqIdx a c]),
    ([eqIdx a b], [eqIdx (henkinSucc a) (henkinSucc b)]),
    ([eqIdx a c, eqIdx b d], [eqIdx (henkinAdd a b) (henkinAdd c d)]),
    ([eqIdx a c, eqIdx b d], [eqIdx (henkinMul a b) (henkinMul c d)]),
    ([eqIdx a c, eqIdx b d, leIdx a b], [leIdx c d]),
    ([eqIdx a c, eqIdx b d, leIdx c d], [leIdx a b])]

private def eqRows (a b : ℕ) : List Clause := [([a], [b]), ([b], [a])]

private noncomputable def diagramRows (r : List ℕ) : List Clause :=
  let a := atD r 0
  let b := atD r 1
  let c := atD r 2
  let d := atD r 3
  let n := atD r 4
  let u := atD r 5
  let v := atD r 6
  let x := atD r 7
  let w := fixEnv n (atD r 8)
  let e := Encodable.encode w
  let s := certNodes (atD r 9)
  let t := termEval henkinSucc henkinAdd henkinMul [] w u
  let z := termEval henkinSucc henkinAdd henkinMul [] w v
  congruenceRows a b c d ++ [([frmIdx (falsumWord n) e], [])] ++
    (if synTerm 0 n u ∈ s ∧ synTerm 0 n v ∈ s then
      eqRows (frmIdx (equalWord n u v) e) (eqIdx t z) ++
        eqRows (frmIdx (leWord n u v) e) (leIdx t z)
      else []) ++
    (if synForm 0 n u ∈ s ∧ synForm 0 n v ∈ s then
      let i := frmIdx (impCode u v) e
      let j := frmIdx u e
      let k := frmIdx v e
      [([i,j], [k]), ([], [j,i]), ([k], [i])]
      else []) ++
    (if synForm 0 (n + 1) u ∈ s then
      let i := frmIdx (allWord u) e
      let j := frmIdx u (Encodable.encode (w ++ [x]))
      let k := frmIdx u (Encodable.encode (w ++ [henkinWitness u e]))
      [([i], [j]), ([k], [i])]
      else [])

set_option maxHeartbeats 1000000 in
private theorem primrec_congruenceRows {α : Type} [Primcodable α]
    {a b c d : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Primrec (fun r => congruenceRows (a r) (b r) (c r) (d r)) := by
  unfold congruenceRows
  repeat first
    | apply prCons
    | apply Primrec.pair
    | apply prEqIdx.comp
    | apply prLeIdx.comp
    | apply primrec_henkinSucc.comp
    | apply primrec_henkinAdd.comp
    | apply primrec_henkinMul.comp
    | exact ha
    | exact hb
    | exact hc
    | exact hd
    | exact Primrec.const []

private theorem primrec_eqRows {α : Type} [Primcodable α]
    {a b : α → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun r => eqRows (a r) (b r)) := by
  unfold eqRows
  repeat first
    | apply prCons
    | apply Primrec.pair
    | exact ha
    | exact hb
    | exact Primrec.const []

set_option maxHeartbeats 1300000 in
private theorem primrec_diagramRows : Primrec diagramRows := by
  have h (i : ℕ) : Primrec (fun r => atD r i) := prAtD.comp Primrec.id (Primrec.const i)
  have hw : Primrec (fun r => fixEnv (atD r 4) (atD r 8)) := prFixEnv.comp (h 4) (h 8)
  have ht (i : ℕ) : Primrec (fun r =>
      termEval henkinSucc henkinAdd henkinMul [] (fixEnv (atD r 4) (atD r 8)) (atD r i)) :=
    prTermEval primrec_henkinSucc primrec_henkinAdd primrec_henkinMul (Primrec.const []) hw (h i)
  have he := Primrec.encode.comp hw
  have hs := primrec_certNodes.comp (h 9)
  unfold diagramRows
  dsimp only
  repeat first
    | apply Primrec.list_append.comp
    | exact primrec_congruenceRows (h 0) (h 1) (h 2) (h 3)
    | apply Primrec.ite
    | apply PrimrecPred.and
    | apply prInList.comp
    | apply primrec_synTerm (Primrec.const 0)
    | apply primrec_synForm (Primrec.const 0)
    | apply primrec_eqRows
    | apply prCons
    | apply Primrec.pair
    | apply prEqIdx.comp
    | apply prLeIdx.comp
    | apply prFrmIdx.comp
    | apply primrec_equalWord
    | apply primrec_leWord
    | apply primrec_falsumWord.comp
    | apply primrec_impCode.comp
    | apply primrec_allWord.comp
    | apply primrec_henkinWitness.comp
    | exact he
    | exact hw
    | exact hs
    | exact ht _
    | exact h _
    | exact Primrec.const []
    | exact Primrec.succ.comp (h 4)
    | apply Primrec.encode.comp

private theorem clausesHolds_append (p : ℕ → Prop) (a b : List Clause) :
    (∀ c ∈ a ++ b, ClauseHolds p c) ↔
      (∀ c ∈ a, ClauseHolds p c) ∧ (∀ c ∈ b, ClauseHolds p c) := by
  simp [or_imp, forall_and]

private theorem clausesHolds_ite (p : ℕ → Prop) (h : Prop) [Decidable h] (a : List Clause) :
    (∀ c ∈ (if h then a else []), ClauseHolds p c) ↔ (h → ∀ c ∈ a, ClauseHolds p c) := by
  by_cases h' : h <;> simp [h']

private theorem eqRows_holds (p : ℕ → Prop) (a b : ℕ) :
    (∀ c ∈ eqRows a b, ClauseHolds p c) ↔ (p a ↔ p b) := by
  simp [eqRows, ClauseHolds]
  tauto

set_option maxHeartbeats 1400000 in
private theorem congruenceRows_holds (p : ℕ → Prop) (a b c d : ℕ) :
    (∀ C ∈ congruenceRows a b c d, ClauseHolds p C) ↔
      henkinEq p a a ∧ (henkinEq p a b → henkinEq p b a) ∧
      (henkinEq p a b → henkinEq p b c → henkinEq p a c) ∧
      (henkinEq p a b → henkinEq p (henkinSucc a) (henkinSucc b)) ∧
      (henkinEq p a c → henkinEq p b d → henkinEq p (henkinAdd a b) (henkinAdd c d)) ∧
      (henkinEq p a c → henkinEq p b d → henkinEq p (henkinMul a b) (henkinMul c d)) ∧
      (henkinEq p a c → henkinEq p b d → (henkinLe p a b ↔ henkinLe p c d)) := by
  simp [congruenceRows, ClauseHolds, henkinEq, henkinLe, eqIdx, leIdx]
  tauto

private theorem impRows_holds (p : ℕ → Prop) (i j k : ℕ) :
    (∀ c ∈ ([([i,j], [k]), ([], [j,i]), ([k], [i])] : List Clause), ClauseHolds p c) ↔
      (p i ↔ (p j → p k)) := by
  classical
  simp [ClauseHolds]
  tauto

private theorem allRows_holds (p : ℕ → Prop) (i j k : ℕ) :
    (∀ c ∈ ([([i], [j]), ([k], [i])] : List Clause), ClauseHolds p c) ↔
      (p i → p j) ∧ (p k → p i) := by
  simp [ClauseHolds]

private theorem henkinTrue_idx (p : ℕ → Prop) {n : ℕ} (φ : arith.BoundedFormula Empty n)
    (w : Fin n → ℕ) :
    henkinTrue p φ w ↔ p (frmIdx (formulaWord φ) (envCode w)) := by
  rw [henkinTrue, bodyCode_formulaWord, frmIdx]

private theorem diagramRows_holds (p : ℕ → Prop) (a b c d n u v x : ℕ) (w : Fin n → ℕ) (s : ℕ) :
    (∀ C ∈ diagramRows [a,b,c,d,n,u,v,x,envCode w,s], ClauseHolds p C) ↔
      (∀ C ∈ congruenceRows a b c d, ClauseHolds p C) ∧
      ¬p (frmIdx (falsumWord n) (envCode w)) ∧
      (synTerm 0 n u ∈ certNodes s ∧ synTerm 0 n v ∈ certNodes s →
        (p (frmIdx (equalWord n u v) (envCode w)) ↔
          p (eqIdx (termEval henkinSucc henkinAdd henkinMul [] (List.ofFn w) u)
            (termEval henkinSucc henkinAdd henkinMul [] (List.ofFn w) v))) ∧
        (p (frmIdx (leWord n u v) (envCode w)) ↔
          p (leIdx (termEval henkinSucc henkinAdd henkinMul [] (List.ofFn w) u)
            (termEval henkinSucc henkinAdd henkinMul [] (List.ofFn w) v)))) ∧
      (synForm 0 n u ∈ certNodes s ∧ synForm 0 n v ∈ certNodes s →
        (p (frmIdx (impCode u v) (envCode w)) ↔
          (p (frmIdx u (envCode w)) → p (frmIdx v (envCode w))))) ∧
      (synForm 0 (n + 1) u ∈ certNodes s →
        (p (frmIdx (allWord u) (envCode w)) → p (frmIdx u (envCode (Fin.snoc w x)))) ∧
        (p (frmIdx u (envCode (Fin.snoc w (henkinWitness u (envCode w))))) →
          p (frmIdx (allWord u) (envCode w)))) := by
  simp only [diagramRows, List.append_assoc, clausesHolds_append,
    clausesHolds_ite, eqRows_holds, impRows_holds, allRows_holds]
  dsimp only [atD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [fixEnv_code w]
  simp only [List.mem_singleton, forall_eq, ClauseHolds, List.mem_nil_iff,
    false_and, exists_false, envCode_snoc]
  rfl

private theorem diagramRows_normalize (r : List ℕ) :
    diagramRows r = diagramRows [atD r 0, atD r 1, atD r 2, atD r 3, atD r 4, atD r 5,
      atD r 6, atD r 7, envCode (fun i : Fin (atD r 4) => atD (numList (atD r 8)) i), atD r 9] := by
  unfold diagramRows
  simp only [atD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [fixEnv_code]
  have he := @fixEnv_eq (atD r 4) (atD r 8)
  simp only [atD] at he
  exact congrArg (fun w =>
    congruenceRows (atD r 0) (atD r 1) (atD r 2) (atD r 3) ++
      [([frmIdx (falsumWord (atD r 4)) (Encodable.encode w)], [])] ++
      (if synTerm 0 (atD r 4) (atD r 5) ∈ certNodes (atD r 9) ∧
          synTerm 0 (atD r 4) (atD r 6) ∈ certNodes (atD r 9) then
        eqRows (frmIdx (equalWord (atD r 4) (atD r 5) (atD r 6)) (Encodable.encode w))
          (eqIdx (termEval henkinSucc henkinAdd henkinMul [] w (atD r 5))
            (termEval henkinSucc henkinAdd henkinMul [] w (atD r 6))) ++
        eqRows (frmIdx (leWord (atD r 4) (atD r 5) (atD r 6)) (Encodable.encode w))
          (leIdx (termEval henkinSucc henkinAdd henkinMul [] w (atD r 5))
            (termEval henkinSucc henkinAdd henkinMul [] w (atD r 6)))
        else []) ++
      (if synForm 0 (atD r 4) (atD r 5) ∈ certNodes (atD r 9) ∧
          synForm 0 (atD r 4) (atD r 6) ∈ certNodes (atD r 9) then
        let i := frmIdx (impCode (atD r 5) (atD r 6)) (Encodable.encode w)
        let j := frmIdx (atD r 5) (Encodable.encode w)
        let k := frmIdx (atD r 6) (Encodable.encode w)
        [([i,j], [k]), ([], [j,i]), ([k], [i])]
        else []) ++
      (if synForm 0 (atD r 4 + 1) (atD r 5) ∈ certNodes (atD r 9) then
        let i := frmIdx (allWord (atD r 5)) (Encodable.encode w)
        let j := frmIdx (atD r 5) (Encodable.encode (w ++ [atD r 7]))
        let k := frmIdx (atD r 5) (Encodable.encode (w ++ [henkinWitness (atD r 5) (Encodable.encode w)]))
        [([i], [j]), ([k], [i])]
        else [])) he

set_option maxHeartbeats 1500000 in
private theorem diagramRows_iff (p : ℕ → Prop) :
    (∀ r : List ℕ, ∀ c ∈ diagramRows r, ClauseHolds p c) ↔ HenkinDiagram p := by
  classical
  constructor
  · intro h
    have hc (a b c d : ℕ) := (congruenceRows_holds p a b c d).mp
      ((diagramRows_holds p a b c d 0 0 0 0 Fin.elim0 0).mp (h _)).1
    have ht (n u v : ℕ) (w : Fin n → ℕ)
        (hu : CodeDerives grammarRule (synTerm 0 n u)) (hv : CodeDerives grammarRule (synTerm 0 n v)) :
        (p (frmIdx (equalWord n u v) (envCode w)) ↔
          p (eqIdx (termEval henkinSucc henkinAdd henkinMul [] (List.ofFn w) u)
            (termEval henkinSucc henkinAdd henkinMul [] (List.ofFn w) v))) ∧
        (p (frmIdx (leWord n u v) (envCode w)) ↔
          p (leIdx (termEval henkinSucc henkinAdd henkinMul [] (List.ofFn w) u)
            (termEval henkinSucc henkinAdd henkinMul [] (List.ofFn w) v))) := by
      obtain ⟨s, hs⟩ := certNodes_cover [synTerm 0 n u, synTerm 0 n v] (by simpa using ⟨hu,hv⟩)
      exact ((diagramRows_holds p 0 0 0 0 n u v 0 w s).mp (h _)).2.2.1
        ⟨hs _ (by simp), hs _ (by simp)⟩
    have hf (n u v : ℕ) (w : Fin n → ℕ)
        (hu : CodeDerives grammarRule (synForm 0 n u)) (hv : CodeDerives grammarRule (synForm 0 n v)) :
        (p (frmIdx (impCode u v) (envCode w)) ↔
          (p (frmIdx u (envCode w)) → p (frmIdx v (envCode w)))) := by
      obtain ⟨s, hs⟩ := certNodes_cover [synForm 0 n u, synForm 0 n v] (by simpa using ⟨hu,hv⟩)
      exact ((diagramRows_holds p 0 0 0 0 n u v 0 w s).mp (h _)).2.2.2.1
        ⟨hs _ (by simp), hs _ (by simp)⟩
    have hall (n u x : ℕ) (w : Fin n → ℕ) (hu : CodeDerives grammarRule (synForm 0 (n + 1) u)) :
        (p (frmIdx (allWord u) (envCode w)) → p (frmIdx u (envCode (Fin.snoc w x)))) ∧
        (p (frmIdx u (envCode (Fin.snoc w (henkinWitness u (envCode w))))) →
          p (frmIdx (allWord u) (envCode w))) := by
      obtain ⟨s, hs⟩ := certNodes_cover [synForm 0 (n + 1) u] (by simpa using hu)
      exact ((diagramRows_holds p 0 0 0 0 n u 0 x w s).mp (h _)).2.2.2.2 (hs _ (by simp))
    refine ⟨⟨fun a => (hc a 0 0 0).1, fun {a b} => (hc a b 0 0).2.1,
      fun {a b c} => (hc a b c 0).2.2.1⟩, fun {a b} => (hc a b 0 0).2.2.2.1,
      fun {a b c d} => (hc a b c d).2.2.2.2.1,
      fun {a b c d} => (hc a b c d).2.2.2.2.2.1,
      fun {a b c d} => (hc a b c d).2.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n w
      rw [henkinTrue_idx, formulaWord_falsum]
      exact ((diagramRows_holds p 0 0 0 0 n 0 0 0 w 0).mp (h _)).2.1
    · intro n t z w
      have h' := ht n (termCode t) (termCode z) w
        ((grammarCert_termEmpty _ _).mpr ⟨t, rfl⟩) ((grammarCert_termEmpty _ _).mpr ⟨z, rfl⟩)
      rw [henkinTrue_idx, formulaWord_equal]
      simpa only [henkinTerm_eval, henkinEq, eqIdx] using h'.1
    · intro n t z w
      have h' := ht n (termCode t) (termCode z) w
        ((grammarCert_termEmpty _ _).mpr ⟨t, rfl⟩) ((grammarCert_termEmpty _ _).mpr ⟨z, rfl⟩)
      rw [henkinTrue_idx, formulaWord_le]
      simpa only [henkinTerm_eval, henkinLe, leIdx] using h'.2
    · intro n φ ψ w
      rw [henkinTrue_idx, henkinTrue_idx, henkinTrue_idx, formulaWord_imp]
      exact hf n (formulaWord φ) (formulaWord ψ) w
        ((grammarCert_formEmpty _ _).mpr ⟨φ, rfl⟩) ((grammarCert_formEmpty _ _).mpr ⟨ψ, rfl⟩)
    · intro n φ w x
      rw [henkinTrue_idx, henkinTrue_idx, formulaWord_all]
      exact (hall n (formulaWord φ) x w ((grammarCert_formEmpty _ _).mpr ⟨φ, rfl⟩)).1
    · intro n φ w
      rw [henkinTrue_idx, henkinTrue_idx, formulaWord_all, bodyCode_formulaWord]
      exact (hall n (formulaWord φ) 0 w ((grammarCert_formEmpty _ _).mpr ⟨φ, rfl⟩)).2
  · intro h r
    rw [diagramRows_normalize r]
    apply (diagramRows_holds p _ _ _ _ _ _ _ _ _ _).mpr
    refine ⟨(congruenceRows_holds p _ _ _ _).mpr ⟨h.equiv.refl _, h.equiv.symm,
      h.equiv.trans, h.succ, h.add, h.mul, h.le⟩, ?_, ?_, ?_, ?_⟩
    · exact (fun hh => h.falsum _ ((henkinTrue_idx p ⊥ _).mpr
        ((formulaWord_falsum Empty _).symm ▸ hh)))
    · rintro ⟨hu, hv⟩
      obtain ⟨t, ht⟩ := (grammarCert_termEmpty _ _).mp (certNodes_sound hu)
      obtain ⟨z, hz⟩ := (grammarCert_termEmpty _ _).mp (certNodes_sound hv)
      rw [← ht, ← hz, henkinTerm_eval, henkinTerm_eval, ← formulaWord_equal, ← formulaWord_le,
        ← henkinTrue_idx p, ← henkinTrue_idx p]
      exact ⟨h.equal _ _ _, h.rel _ _ _⟩
    · rintro ⟨hu, hv⟩
      obtain ⟨φ, hp⟩ := (grammarCert_formEmpty _ _).mp (certNodes_sound hu)
      obtain ⟨ψ, hq⟩ := (grammarCert_formEmpty _ _).mp (certNodes_sound hv)
      rw [← hp, ← hq, ← formulaWord_imp, ← henkinTrue_idx p, ← henkinTrue_idx p, ← henkinTrue_idx p]
      exact h.imp _ _ _
    · intro hu
      obtain ⟨φ, hp⟩ := (grammarCert_formEmpty _ _).mp (certNodes_sound hu)
      rw [← hp, ← formulaWord_all]
      simp only [← henkinTrue_idx p]
      rw [← bodyCode_formulaWord]
      exact ⟨h.allElim _ _ _, h.allIntro _ _⟩

private def negWord (n q : ℕ) : ℕ := impCode q (falsumWord n)

private theorem formulaWord_not {α : Type} [Encodable α] {n : ℕ}
    (φ : arith.BoundedFormula α n) : formulaWord φ.not = negWord n (formulaWord φ) := by
  change formulaWord (φ.imp (⊥ : arith.BoundedFormula α n)) = _
  rw [formulaWord_imp, formulaWord_falsum, negWord]

private theorem primrec_negWord {α : Type} [Primcodable α] {n q : α → ℕ}
    (hn : Primrec n) (hq : Primrec q) : Primrec (fun a => negWord (n a) (q a)) :=
  primrec_impCode.comp hq (primrec_falsumWord.comp hn)

private theorem sentenceCode_not (φ : arith.Sentence) :
    sentenceCode φ.not = negWord 0 (sentenceCode φ) := by
  simp only [sentenceCode_formulaWord, formulaWord_not]

private theorem uniform_independence_of_truth
    (S V : Set ℕ) (hs : SetComputablyEnumerableRelativeTo S (zeroJump 3))
    (hv : SetComputablyEnumerableRelativeTo V (zeroJump 3))
    (hS : ∀ (σ : arith.Formula (Fin 1)) (n : ℕ), ArithmeticalClass true 4 σ →
      (Nat.pair (unaryCode σ) n ∈ S ↔ σ.Realize (fun _ => n)))
    (hV : ∀ φ : arith.Sentence, sentenceCode φ ∈ V ↔ (∅ : arith.Theory) ⊨ᵇ φ) :
    ∃ C : Set ℕ, SetTuringReducible C (zeroJump 4) ∧
      ∀ (σ : arith.Formula (Fin 1)) (T : arith.Theory) (y : ℕ),
        ArithmeticalClass true 4 σ → DefinesAxioms σ T →
        (Nat.pair (unaryCode σ) y ∈ C ↔
          ∃ φ : arith.Sentence, sentenceCode φ = y ∧ Independent T φ) := by
  let L : ℕ → List ℕ := fun p =>
    (numList p.unpair.2).map (Nat.pair p.unpair.1.unpair.1)
  have hL : Primrec L :=
    Primrec.list_map (primrec_numList.comp prRight)
      (Primrec₂.natPair.comp (prLeft.comp (prLeft.comp Primrec.fst)) Primrec.snd).to₂
  let U : Set ℕ := {p | ∀ x ∈ L p, x ∈ S}
  let W : Set ℕ := {p | foldedCode p.unpair.2 p.unpair.1.unpair.2 ∈ V}
  have hW : SetComputablyEnumerableRelativeTo W (zeroJump 3) :=
    ce_preimage hv (primrec_foldedCode.comp prRight (prRight.comp prLeft))
  let E : Set ℕ := {p | ∃ l, Nat.pair p l ∈ U ∩ W}
  have hE : SetTuringReducible E (zeroJump 4) :=
    ce_reducible_jump (ce_project (ce_inter (ce_list_forall hs hL) hW))
  have hEnt (σ : arith.Formula (Fin 1)) (T : arith.Theory)
      (hc : ArithmeticalClass true 4 σ) (hd : DefinesAxioms σ T) (φ : arith.Sentence) :
      Nat.pair (unaryCode σ) (sentenceCode φ) ∈ E ↔ T ⊨ᵇ φ := by
    refine Iff.trans ?_ (codedEntails_iff hd hV φ)
    simp [E, U, W, L, codedEntails, hS σ _ hc]
  let P : Set ℕ := {p | CodeDerives grammarRule (synForm 0 0 p.unpair.2)}
  have hP : SetTuringReducible P (zeroJump 4) := ce_reducible_jump
    (ce_preimage (ce_derives primrec_grammarRule (zeroJump 3))
      (primrec_synForm (Primrec.const 0) (Primrec.const 0) prRight))
  let neg (p : ℕ) := Nat.pair p.unpair.1 (negWord 0 p.unpair.2)
  have hn : Primrec neg := Primrec₂.natPair.comp prLeft (primrec_negWord (Primrec.const 0) prRight)
  let C := P ∩ Eᶜ ∩ {p | neg p ∈ Eᶜ}
  refine ⟨C, reducible_inter (reducible_inter hP (reducible_compl hE))
    (reducible_preimage (reducible_compl hE) hn), ?_⟩
  intro σ T y hc hd
  have he (φ : arith.Sentence) := hEnt σ T hc hd φ
  have hi (φ : arith.Sentence) :
      Nat.pair (unaryCode σ) (sentenceCode φ) ∈ C ↔ Independent T φ := by
    simp only [C, P, neg, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq,
      Nat.unpair_pair, grammarCert_sentence, ← sentenceCode_not, he, Independent]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨⟨φ, rfl⟩, h.1⟩, h.2⟩⟩
  constructor
  · intro hy
    have hp : Nat.pair (unaryCode σ) y ∈ P := hy.1.1
    obtain ⟨φ, rfl⟩ := (grammarCert_sentence y).mp (by simpa only [P, Set.mem_setOf_eq,
      Nat.unpair_pair] using hp)
    exact ⟨φ, rfl, (hi φ).mp hy⟩
  · rintro ⟨φ, rfl, hφ⟩
    exact (hi φ).mpr hφ

private inductive RuleDerives (out : ℕ → ℕ) (req : ℕ → List ℕ) (ok : ℕ → Prop) : ℕ → Prop
  | step (e : ℕ) : ok e → (∀ j ∈ req e, RuleDerives out req ok j) → RuleDerives out req ok (out e)

private def ruleTape (out : ℕ → ℕ) (req : ℕ → List ℕ) (l : List ℕ) : List ℕ :=
  certCheck (fun _ _ => true) (l.map (fun e => (out e, req e)))

private theorem priRuleTape (out : ℕ → ℕ) (req : ℕ → List ℕ)
    (hout : Primrec out) (hreq : Primrec req) : Primrec (ruleTape out req) :=
  (primrec_certCheck (Primrec₂.const true)).comp
    (Primrec.list_map Primrec.id ((hout.comp Primrec.snd).pair (hreq.comp Primrec.snd)).to₂)

private theorem ruleTape_sound {out req ok} (l : List ℕ) (hok : ∀ e ∈ l, ok e)
    {j : ℕ} (h : j ∈ ruleTape out req l) : RuleDerives out req ok j := by
  induction l generalizing j with
  | nil => simp [ruleTape, certCheck] at h
  | cons e l ih =>
    change j ∈ certStep (fun _ _ => true) (out e, req e) (ruleTape out req l) at h
    unfold certStep at h
    split at h
    · rename_i hr
      rcases List.mem_cons.mp h with he | h
      · subst j
        exact .step e (hok _ (by simp)) (fun k hk =>
          ih (fun a ha => hok a (by simp [ha])) (hr.2 k hk))
      · exact ih (fun a ha => hok a (by simp [ha])) h
    · exact ih (fun a ha => hok a (by simp [ha])) h

private theorem ruleTape_cover {out req} {ok : ℕ → Prop} (js : List ℕ)
    (h : ∀ j ∈ js, ∃ l, (∀ e ∈ l, ok e) ∧ j ∈ ruleTape out req l) :
    ∃ l, (∀ e ∈ l, ok e) ∧ ∀ j ∈ js, j ∈ ruleTape out req l := by
  induction js with
  | nil => exact ⟨[], by simp⟩
  | cons j js ih =>
    obtain ⟨a, h₁, h₂⟩ := h j (by simp)
    obtain ⟨b, h₃, h₄⟩ := ih (fun k hk => h k (by simp [hk]))
    refine ⟨a ++ b, fun e he => (List.mem_append.mp he).elim (h₁ e) (h₃ e), fun k hk => ?_⟩
    unfold ruleTape at *
    rw [List.map_append]
    rcases List.mem_cons.mp hk with rfl | hk
    · exact certCheck_append_left _ _ _ h₂
    · exact certCheck_append_right _ _ _ (h₄ k hk)

private theorem ruleTape_complete {out req ok} {j : ℕ} (h : RuleDerives out req ok j) :
    ∃ l, (∀ e ∈ l, ok e) ∧ j ∈ ruleTape out req l := by
  induction h with
  | step e he _ ih =>
    obtain ⟨l, hl, hs⟩ := ruleTape_cover (req e) ih
    refine ⟨e :: l, fun a ha => (List.mem_cons.mp ha).elim (fun h => h.symm ▸ he) (hl a), ?_⟩
    change out e ∈ certStep (fun _ _ => true) (out e, req e) (ruleTape out req l)
    unfold certStep
    rw [if_pos (show true = true ∧ ∀ k ∈ req e, k ∈ ruleTape out req l from ⟨rfl, hs⟩)]
    exact List.mem_cons_self

private theorem ce_ruleDerives {A : Set ℕ} {out : ℕ → ℕ} {req : ℕ → List ℕ} {ok : ℕ → Prop}
    (hout : Primrec out) (hreq : Primrec req) (hok : SetComputablyEnumerableRelativeTo {e | ok e} A) :
    SetComputablyEnumerableRelativeTo {j | RuleDerives out req ok j} A := by
  let P : Set ℕ := {n | n.unpair.1 ∈ ruleTape out req (numList n.unpair.2)}
  let Q : Set ℕ := {n | ∀ e ∈ numList n.unpair.2, ok e}
  have hP : SetComputablyEnumerableRelativeTo P A :=
    ce_primrecPred (prInList.comp prLeft
      ((priRuleTape out req hout hreq).comp (primrec_numList.comp prRight)))
  have hQ : SetComputablyEnumerableRelativeTo Q A :=
    ce_list_forall hok (primrec_numList.comp prRight)
  refine (show {j | RuleDerives out req ok j} = {j | ∃ w, Nat.pair j w ∈ P ∩ Q} from ?_) ▸
    ce_project (ce_inter hP hQ)
  ext j
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, P, Q, Nat.unpair_pair]
  constructor
  · intro h
    obtain ⟨l, hl, hj⟩ := ruleTape_complete h
    exact ⟨Encodable.encode l, by simpa only [numList_encode] using ⟨hj, hl⟩⟩
  · rintro ⟨w, hw, h⟩
    exact ruleTape_sound _ h hw

private def andWord (n a b : ℕ) : ℕ := negWord n (impCode a (negWord n b))

private def exWord (n a : ℕ) : ℕ := negWord n (allWord (negWord (n + 1) a))

private def guardWord (n t : ℕ) : ℕ := leWord (n + 1) (termVarCode 2 n) t

private theorem formulaWord_inf {α : Type} [Encodable α] {n : ℕ}
    (φ ψ : arith.BoundedFormula α n) : formulaWord (φ ⊓ ψ) = andWord n (formulaWord φ) (formulaWord ψ) := by
  change formulaWord (φ.imp ψ.not).not = _
  rw [formulaWord_not, formulaWord_imp, formulaWord_not, andWord]

private theorem formulaWord_ex {α : Type} [Encodable α] {n : ℕ}
    (φ : arith.BoundedFormula α (n + 1)) : formulaWord φ.ex = exWord n (formulaWord φ) := by
  change formulaWord φ.not.all.not = _
  rw [formulaWord_not, formulaWord_all, formulaWord_not, exWord]

private theorem termCode_castSucc {α : Type} [Encodable α] {n : ℕ}
    (t : arith.Term (α ⊕ Fin n)) :
    termCode (t.relabel (Sum.map id Fin.castSucc)) = termCode t := by
  unfold termCode
  rw [← encode_map_encode (t.relabel _).listEncode, ← encode_map_encode t.listEncode]
  apply congrArg (Encodable.encode : List ℕ → ℕ)
  apply term_numerals_relabel
  intro x
  cases x <;> rfl

private theorem formulaWord_guard {α : Type} [Encodable α] {n : ℕ}
    (t : arith.Term (α ⊕ Fin n)) : formulaWord (boundGuard t) = guardWord n (termCode t) := by
  rw [boundGuard, formulaWord_le, termCode_castSucc, guardWord, termCode_bound]
  rfl

private theorem primrec_andWord {α : Type} [Primcodable α] {n a b : α → ℕ}
    (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun r => andWord (n r) (a r) (b r)) :=
  primrec_negWord hn (primrec_impCode.comp ha (primrec_negWord hn hb))

private theorem primrec_exWord {α : Type} [Primcodable α] {n a : α → ℕ}
    (hn : Primrec n) (ha : Primrec a) : Primrec (fun r => exWord (n r) (a r)) :=
  primrec_negWord hn (primrec_allWord.comp (primrec_negWord (Primrec.succ.comp hn) ha))

private theorem primrec_guardWord {α : Type} [Primcodable α] {n t : α → ℕ}
    (hn : Primrec n) (ht : Primrec t) : Primrec (fun r => guardWord (n r) (t r)) :=
  primrec_leWord (Primrec.succ.comp hn) ((primrec_termVarCode 2).comp hn) ht

private theorem formulaWord_inj {α : Type} [Encodable α] {n : ℕ}
    {φ ψ : arith.BoundedFormula α n} (h : formulaWord φ = formulaWord ψ) : φ = ψ := by
  unfold formulaWord at h
  have hs : (⟨n, φ⟩ : Σ n, arith.BoundedFormula α n) = ⟨n, ψ⟩ :=
    BoundedFormula.listEncode_sigma_injective (Encodable.encode_injective h)
  exact (Sigma.mk.inj_iff.mp hs).2.eq

private theorem realize_guardNat {α : Type} {n : ℕ} (t : arith.Term (α ⊕ Fin n))
    (u : α → ℕ) (w : Fin n → ℕ) (x : ℕ) :
    (boundGuard t).Realize u (Fin.snoc w x) ↔ x ≤ t.realize (Sum.elim u w) := by
  change (Fin.snoc (α := fun _ => ℕ) w x (Fin.last n) ≤
    (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim u (Fin.snoc w x))) ↔ _
  rw [Fin.snoc_last, Term.realize_relabel]
  have he : Sum.elim u (Fin.snoc w x) ∘ Sum.map id Fin.castSucc = Sum.elim u w := by
    funext i
    cases i <;> simp [Function.comp_def]
  rw [he]

private theorem realize_boundedAllNat {α : Type} {n : ℕ} (t : arith.Term (α ⊕ Fin n))
    (φ : arith.BoundedFormula α (n + 1)) (u : α → ℕ) (w : Fin n → ℕ) :
    ((boundGuard t).imp φ).all.Realize u w ↔
      ∀ x ≤ t.realize (Sum.elim u w), φ.Realize u (Fin.snoc w x) := by
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_guardNat]

private theorem realize_boundedExNat {α : Type} {n : ℕ} (t : arith.Term (α ⊕ Fin n))
    (φ : arith.BoundedFormula α (n + 1)) (u : α → ℕ) (w : Fin n → ℕ) :
    (boundGuard t ⊓ φ).ex.Realize u w ↔
      ∃ x ≤ t.realize (Sum.elim u w), φ.Realize u (Fin.snoc w x) := by
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_guardNat]

private def evalNatTerm (n x e t : ℕ) : ℕ :=
  termEval Nat.succ Nat.add Nat.mul [x] (fixEnv n e) t

private theorem primrec_evalNatTerm {α : Type} [Primcodable α] {n x e t : α → ℕ}
    (hn : Primrec n) (hx : Primrec x) (he : Primrec e) (ht : Primrec t) :
    Primrec (fun a => evalNatTerm (n a) (x a) (e a) (t a)) :=
  prTermEval Primrec.succ Primrec.nat_add Primrec.nat_mul (prCons hx (Primrec.const []))
    (prFixEnv.comp hn he) ht

private theorem evalNatTerm_code {n : ℕ} (t : arith.Term (Fin 1 ⊕ Fin n))
    (x : ℕ) (w : Fin n → ℕ) :
    evalNatTerm n x (envCode w) (termCode t) = t.realize (Sum.elim (fun _ => x) w) := by
  rw [evalNatTerm, fixEnv_code]
  have h := eval_termCode t inferInstance Nat.succ Nat.add Nat.mul
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => x) w
  simpa only [List.ofFn_succ, List.ofFn_zero] using h

private noncomputable def goalRows (q j : ℕ) : List Clause :=
  ([frmIdx q (envCode (Fin.elim0 : Fin 0 → ℕ))], []) :: diagramRows (numList j)

private theorem primrec_goalRows : Primrec₂ goalRows :=
  prCons ((prCons (prFrmIdx.comp Primrec.fst (Primrec.const _)) (Primrec.const [])).pair
    (Primrec.const [])) (primrec_diagramRows.comp (primrec_numList.comp Primrec.snd))

private noncomputable def rowEntries (q j : ℕ) : List ℕ := (goalRows q j).flatMap (fun c => c.1 ++ c.2)

private theorem primrec_rowEntries : Primrec₂ rowEntries :=
  Primrec.list_flatMap primrec_goalRows
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private noncomputable def rowBound (q j : ℕ) : ℕ := Encodable.encode (rowEntries q j) + 1

private theorem primrec_rowBound : Primrec₂ rowBound :=
  Primrec.succ.comp (Primrec.encode.comp primrec_rowEntries)

private theorem mem_lt_encoded {l : List ℕ} {i : ℕ} (h : i ∈ l) :
    i < Encodable.encode l + 1 := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
  have hh := entry_le_listCode l k
  rw [hk] at hh
  exact Nat.lt_succ_of_le hh

private def rowOK (q j : ℕ) (p : ℕ → Bool) : Prop :=
  ∀ c ∈ goalRows q j, ClauseHolds (fun i => p i = true) c

private theorem rowOK_local (q j : ℕ) (p r : ℕ → Bool)
    (he : ∀ i < rowBound q j, p i = r i) : rowOK q j p ↔ rowOK q j r := by
  have hm {c} (hc : c ∈ goalRows q j) {i} (hi : i ∈ c.1 ++ c.2) : p i = r i :=
    he i (mem_lt_encoded (List.mem_flatMap.mpr ⟨c, hc, hi⟩))
  unfold rowOK ClauseHolds
  constructor <;> intro h c hc ha
  · obtain ⟨k, hk, hn⟩ := h c hc (fun i hi => (congrArg (· = true) (hm hc (List.mem_append_left _ hi))).mpr (ha i hi))
    exact ⟨k, hk, (congrArg (· = true) (hm hc (List.mem_append_right _ hk))).mp hn⟩
  · obtain ⟨k, hk, hn⟩ := h c hc (fun i hi => (congrArg (· = true) (hm hc (List.mem_append_left _ hi))).mp (ha i hi))
    exact ⟨k, hk, (congrArg (· = true) (hm hc (List.mem_append_right _ hk))).mpr hn⟩

private theorem primrec_ClauseHolds : PrimrecRel (fun (c : Clause) (a : ℕ) =>
    ClauseHolds (fun i => a.testBit i = true) c) := by
  have hb : PrimrecRel (fun (i a : ℕ) => a.testBit i = true) :=
    Primrec.eq.comp (primrec_testBit.comp Primrec.snd Primrec.fst) (Primrec.const true)
  have hp : PrimrecPred (fun a : Clause × ℕ => ∀ i ∈ a.1.1, a.2.testBit i = true) :=
    hb.forall_mem_list.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hq : PrimrecPred (fun a : Clause × ℕ => ∃ i ∈ a.1.2, a.2.testBit i = true) :=
    hb.exists_mem_list.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact (hp.not.or hq).of_eq (fun a => by
    classical
    unfold ClauseHolds
    tauto)

private theorem primrec_rowOK : PrimrecRel (fun (qj : ℕ × ℕ) (a : ℕ) => rowOK qj.1 qj.2 a.testBit) :=
  primrec_ClauseHolds.forall_mem_list.comp (primrec_goalRows.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)) Primrec.snd

private def validCodes : Set ℕ := {q | ¬∃ p, ∀ j, rowOK q j p}

private theorem ce_validCodes (A : Set ℕ) : SetComputablyEnumerableRelativeTo validCodes A :=
  ce_diagram_unsat rowOK rowBound rowOK_local primrec_rowOK primrec_rowBound A

private theorem validCodes_iff (φ : arith.Sentence) :
    sentenceCode φ ∈ validCodes ↔ (∅ : arith.Theory) ⊨ᵇ φ := by
  classical
  change (¬∃ p, ∀ j, rowOK (sentenceCode φ) j p) ↔ _
  refine not_iff_not.mp ?_
  rw [countermodel_iff_henkin]
  simp only [not_not]
  have hf (p : ℕ → Bool) :
      (∀ j, rowOK (sentenceCode φ) j p) ↔
        HenkinDiagram (fun i => p i = true) ∧ ¬henkinTrue (fun i => p i = true) φ Fin.elim0 := by
    simp only [rowOK, goalRows, List.forall_mem_cons, forall_and]
    have hrows : (∀ j, ∀ c ∈ diagramRows (numList j), ClauseHolds (fun i => p i = true) c) ↔ _ :=
      (show (∀ j, ∀ c ∈ diagramRows (numList j), ClauseHolds (fun i => p i = true) c) ↔
        ∀ r : List ℕ, ∀ c ∈ diagramRows r, ClauseHolds (fun i => p i = true) c from
        ⟨fun h r => by simpa only [numList_encode] using h (Encodable.encode r), fun h j => h _⟩).trans
        (diagramRows_iff _)
    change ((∀ _ : ℕ, ClauseHolds (fun i => p i = true)
      ([frmIdx (sentenceCode φ) (envCode (Fin.elim0 : Fin 0 → ℕ))], [])) ∧ _) ↔ _
    rw [hrows]
    simp [ClauseHolds, henkinTrue_idx, sentenceCode_formulaWord, and_comm]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩
    exact ⟨fun i => p i = true, (hf p).mp hp⟩
  · rintro ⟨p, hp⟩
    let r (i : ℕ) : Bool := decide (p i)
    have hr : (fun i => r i = true) = p := by
      funext i
      exact propext (by simp [r])
    refine ⟨r, (hf r).mpr ?_⟩
    rwa [hr]

private theorem primrec_impPred {α : Type} [Primcodable α] {P Q : α → Prop}
    (hP : PrimrecPred P) (hQ : PrimrecPred Q) : PrimrecPred (fun a => P a → Q a) :=
  (hP.not.or hQ).of_eq (fun a => by
    classical
    tauto)

private theorem primrec_iffPred {α : Type} [Primcodable α] {P Q : α → Prop}
    (hP : PrimrecPred P) (hQ : PrimrecPred Q) : PrimrecPred (fun a => P a ↔ Q a) :=
  ((primrec_impPred hP hQ).and (primrec_impPred hQ hP)).of_eq (fun a => by tauto)

private def classKey (k n s q : ℕ) : ℕ := Nat.pair k (Nat.pair n (Nat.pair s q))

private theorem primrec_classKey {α : Type} [Primcodable α] {k n s q : α → ℕ}
    (hk : Primrec k) (hn : Primrec n) (hs : Primrec s) (hq : Primrec q) :
    Primrec (fun a => classKey (k a) (n a) (s a) (q a)) :=
  Primrec₂.natPair.comp hk (Primrec₂.natPair.comp hn (Primrec₂.natPair.comp hs hq))

-- Tags 0 through 8 encode falsum, equality, order, implication, bounded universal,
-- bounded existential, promotion, universal, and existential formation.
private def classForm (tag n a b : ℕ) : ℕ :=
  atD [falsumWord n, equalWord n a b, leWord n a b, impCode a b,
    allWord (impCode (guardWord n a) b), exWord n (andWord (n + 1) (guardWord n a) b),
    a, allWord a, exWord n a] tag

private def classOut (r : List ℕ) : ℕ :=
  classKey (atD r 1) (atD r 2) (atD r 3) (classForm (atD r 0) (atD r 2) (atD r 4) (atD r 5))

private def listAtD {α : Type} (l : List (List α)) (i : ℕ) : List α := l[i]?.getD []

private theorem prListAtD {α : Type} [Primcodable α] : Primrec₂ (@listAtD α) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const [])

private def classReqCore (tag k n s a b : ℕ) : List ℕ :=
  listAtD [ [], [], [],
    [classKey k n (1 - s) a, classKey k n s b],
    [classKey k (n + 1) s b], [classKey k (n + 1) s b],
    [classKey (k - 1) n (1 - s) a],
    [classKey k (n + 1) s a], [classKey k (n + 1) s a] ] tag

private def classReq (r : List ℕ) : List ℕ :=
  classReqCore (atD r 0) (atD r 1) (atD r 2) (atD r 3) (atD r 4) (atD r 5)

private def classOKCore (tag k n s a b : ℕ) (d : List ℕ) : Prop :=
  (s ≤ 1) ∧ (tag < 9) ∧
    ((tag = 1 ∨ tag = 2) → synTerm 1 n a ∈ d ∧ synTerm 1 n b ∈ d) ∧
    ((tag = 4 ∨ tag = 5) → synTerm 1 n a ∈ d) ∧
    ((tag = 6 ∨ tag = 7 ∨ tag = 8) → 0 < k) ∧
    (tag = 7 → s = 0) ∧ (tag = 8 → s = 1)

private def classOK (r : List ℕ) : Prop :=
  classOKCore (atD r 0) (atD r 1) (atD r 2) (atD r 3) (atD r 4) (atD r 5) (certNodes (atD r 6))

private theorem primrec_classForm {α : Type} [Primcodable α] {tag n a b : α → ℕ}
    (hh : Primrec tag) (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun r => classForm (tag r) (n r) (a r) (b r)) := by
  unfold classForm
  apply prAtD.comp _ hh
  have hg := primrec_guardWord hn ha
  exact prCons (primrec_falsumWord.comp hn)
    (prCons (primrec_equalWord hn ha hb)
      (prCons (primrec_leWord hn ha hb)
        (prCons (primrec_impCode.comp ha hb)
          (prCons (primrec_allWord.comp (primrec_impCode.comp hg hb))
            (prCons (primrec_exWord hn (primrec_andWord (Primrec.succ.comp hn) hg hb))
              (prCons ha (prCons (primrec_allWord.comp ha)
                (prCons (primrec_exWord hn ha) (Primrec.const [])))))))))

private theorem primrec_classOut : Primrec classOut := by
  have h (i : ℕ) : Primrec (fun r => atD r i) := prAtD.comp Primrec.id (Primrec.const i)
  exact primrec_classKey (h 1) (h 2) (h 3) (primrec_classForm (h 0) (h 2) (h 4) (h 5))

private theorem primrec_classReq : Primrec classReq := by
  have h (i : ℕ) : Primrec (fun r => atD r i) := prAtD.comp Primrec.id (Primrec.const i)
  unfold classReq classReqCore
  try dsimp only
  apply prListAtD.comp _ (h 0)
  repeat first
    | apply prCons
    | apply primrec_classKey
    | exact h _
    | exact Primrec.const []
    | exact Primrec.nat_sub.comp (Primrec.const 1) (h 3)
    | exact Primrec.nat_sub.comp (h 1) (Primrec.const 1)
    | exact Primrec.succ.comp (h 2)

private theorem primrec_classOK : PrimrecPred classOK := by
  have h (i : ℕ) : Primrec (fun r => atD r i) := prAtD.comp Primrec.id (Primrec.const i)
  have ht (i : ℕ) : PrimrecPred (fun r => atD r 0 = i) := Primrec.eq.comp (h 0) (Primrec.const i)
  have hm (i : ℕ) : PrimrecPred (fun r => synTerm 1 (atD r 2) (atD r i) ∈ certNodes (atD r 6)) :=
    prInList.comp (primrec_synTerm (Primrec.const 1) (h 2) (h i)) (primrec_certNodes.comp (h 6))
  unfold classOK classOKCore
  try dsimp only
  refine (Primrec.nat_le.comp (h 3) (Primrec.const 1)).and
    ((Primrec.nat_lt.comp (h 0) (Primrec.const 9)).and ?_)
  refine (primrec_impPred ((ht 1).or (ht 2)) ((hm 4).and (hm 5))).and ?_
  refine (primrec_impPred ((ht 4).or (ht 5)) (hm 4)).and ?_
  refine (primrec_impPred ((ht 6).or ((ht 7).or (ht 8)))
    (Primrec.nat_lt.comp (Primrec.const 0) (h 1))).and ?_
  exact (primrec_impPred (ht 7) (Primrec.eq.comp (h 3) (Primrec.const 0))).and
    (primrec_impPred (ht 8) (Primrec.eq.comp (h 3) (Primrec.const 1)))

private def classCodes : Set ℕ := {j | RuleDerives
  (classOut ∘ numList) (classReq ∘ numList) (classOK ∘ numList) j}

private theorem ce_classCodes (A : Set ℕ) : SetComputablyEnumerableRelativeTo classCodes A :=
  ce_ruleDerives (primrec_classOut.comp primrec_numList) (primrec_classReq.comp primrec_numList)
    (ce_primrecPred (primrec_classOK.comp primrec_numList))

private def ClassAt (k n s a : ℕ) : Prop :=
  ∃ φ : arith.BoundedFormula (Fin 1) n, formulaWord φ = a ∧ ArithmeticalClass (s == 1) k φ

private def ClassImage (j : ℕ) : Prop :=
  ClassAt j.unpair.1 j.unpair.2.unpair.1 j.unpair.2.unpair.2.unpair.1 j.unpair.2.unpair.2.unpair.2

private theorem classImage_key (k n s a : ℕ) :
    ClassImage (classKey k n s a) ↔ ClassAt k n s a := by
  simp only [ClassImage, classKey, Nat.unpair_pair]

private theorem opposite_natSign {s : ℕ} (h : s ≤ 1) : (1 - s == 1) = !(s == 1) := by
  interval_cases s <;> rfl

private theorem term_from_row {n a d : ℕ} (h : synTerm 1 n a ∈ certNodes d) :
    ∃ t : arith.Term (Fin 1 ⊕ Fin n), termCode t = a :=
  (grammarHasCode_term 1 n a).mp (grammarDerives_sound (certNodes_sound h))

set_option maxHeartbeats 1000000 in
private theorem class_step_sound (tag k n s a b d : ℕ)
    (hok : classOKCore tag k n s a b (certNodes d))
    (ih : ∀ j ∈ classReqCore tag k n s a b, ClassImage j) :
    ClassAt k n s (classForm tag n a b) := by
  obtain ⟨hs, htag, hatom, hbound, hpos, hall, hex⟩ := hok
  interval_cases tag
  · exact ⟨⊥, formulaWord_falsum _ _, .quantifierFree .falsum⟩
  · obtain ⟨ht, hz⟩ := hatom (Or.inl rfl)
    obtain ⟨t, rfl⟩ := term_from_row ht
    obtain ⟨z, rfl⟩ := term_from_row hz
    exact ⟨t.bdEqual z, formulaWord_equal _ _, .quantifierFree (.of_isAtomic (.equal _ _))⟩
  · obtain ⟨ht, hz⟩ := hatom (Or.inr rfl)
    obtain ⟨t, rfl⟩ := term_from_row ht
    obtain ⟨z, rfl⟩ := term_from_row hz
    exact ⟨leFormula t z, formulaWord_le _ _, .quantifierFree (.of_isAtomic (.rel _ _))⟩
  · obtain ⟨φ, rfl, hφ⟩ := (classImage_key _ _ _ _).mp
      (ih (classKey k n (1 - s) a) (by simp [classReqCore, listAtD]))
    obtain ⟨ψ, rfl, hψ⟩ := (classImage_key _ _ _ _).mp
      (ih (classKey k n s b) (by simp [classReqCore, listAtD]))
    exact ⟨φ.imp ψ, formulaWord_imp _ _, .imp (opposite_natSign hs ▸ hφ) hψ⟩
  · obtain ⟨t, rfl⟩ := term_from_row (hbound (Or.inl rfl))
    obtain ⟨φ, rfl, hφ⟩ := (classImage_key _ _ _ _).mp
      (ih (classKey k (n + 1) s b) (by simp [classReqCore, listAtD]))
    refine ⟨((boundGuard t).imp φ).all, ?_, .boundedAll t hφ⟩
    rw [formulaWord_all, formulaWord_imp, formulaWord_guard]
    rfl
  · obtain ⟨t, rfl⟩ := term_from_row (hbound (Or.inr rfl))
    obtain ⟨φ, rfl, hφ⟩ := (classImage_key _ _ _ _).mp
      (ih (classKey k (n + 1) s b) (by simp [classReqCore, listAtD]))
    refine ⟨(boundGuard t ⊓ φ).ex, ?_, .boundedEx t hφ⟩
    rw [formulaWord_ex, formulaWord_inf, formulaWord_guard]
    rfl
  · obtain ⟨φ, rfl, hφ⟩ := (classImage_key _ _ _ _).mp
      (ih (classKey (k - 1) n (1 - s) a) (by simp [classReqCore, listAtD]))
    have hk : k - 1 + 1 = k := by have := hpos (Or.inl rfl); omega
    exact ⟨φ, rfl, hk ▸ .promote (opposite_natSign hs ▸ hφ)⟩
  · obtain ⟨φ, rfl, hφ⟩ := (classImage_key _ _ _ _).mp
      (ih (classKey k (n + 1) s a) (by simp [classReqCore, listAtD]))
    have hk : k - 1 + 1 = k := by have := hpos (Or.inr (Or.inl rfl)); omega
    rw [← hk] at hφ ⊢
    have hs' := hall rfl
    subst s
    exact ⟨φ.all, formulaWord_all _, .all hφ⟩
  · obtain ⟨φ, rfl, hφ⟩ := (classImage_key _ _ _ _).mp
      (ih (classKey k (n + 1) s a) (by simp [classReqCore, listAtD]))
    have hk : k - 1 + 1 = k := by have := hpos (Or.inr (Or.inr rfl)); omega
    rw [← hk] at hφ ⊢
    have hs' := hex rfl
    subst s
    exact ⟨φ.ex, formulaWord_ex _, .ex hφ⟩

private theorem classCodes_sound {j : ℕ} (h : j ∈ classCodes) : ClassImage j := by
  change RuleDerives _ _ _ _ at h
  induction h with
  | step e he _ ih =>
    exact (classImage_key _ _ _ _).mpr (class_step_sound _ _ _ _ _ _ _ he ih)

private theorem class_step (tag k n s a b d : ℕ)
    (hok : classOKCore tag k n s a b (certNodes d))
    (ih : ∀ j ∈ classReqCore tag k n s a b, j ∈ classCodes) :
    classKey k n s (classForm tag n a b) ∈ classCodes := by
  change RuleDerives _ _ _ _
  rw [show classKey k n s (classForm tag n a b) =
      (classOut ∘ numList) (Encodable.encode [tag,k,n,s,a,b,d]) by
    simp only [Function.comp_def, numList_encode, classOut, atD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] ]
  refine .step (Encodable.encode [tag,k,n,s,a,b,d]) ?_ ?_
  · simpa only [Function.comp_def, numList_encode, classOK, atD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] using hok
  · simp only [Function.comp_def, numList_encode, classReq, atD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    change ∀ j ∈ classReqCore tag k n s a b, j ∈ classCodes
    exact ih

private theorem class_step_imp {n k s : ℕ} (a b : ℕ) (hs : s ≤ 1)
    (ha : classKey k n (1 - s) a ∈ classCodes) (hb : classKey k n s b ∈ classCodes) :
    classKey k n s (impCode a b) ∈ classCodes :=
  class_step 3 k n s a b 0 (by simpa [classOKCore])
    (by simpa [classReqCore, listAtD] using And.intro ha hb)

private theorem class_qf {n : ℕ} {φ : arith.BoundedFormula (Fin 1) n} (h : φ.IsQF)
    (k s : ℕ) (hs : s ≤ 1) : classKey k n s (formulaWord φ) ∈ classCodes := by
  induction h generalizing s with
  | falsum =>
    rw [show formulaWord (.falsum : arith.BoundedFormula (Fin 1) n) = falsumWord n from
      formulaWord_falsum _ _]
    exact class_step 0 k n s 0 0 0 (by simpa [classOKCore]) (by simp [classReqCore, listAtD])
  | of_isAtomic h =>
    cases h with
    | equal t z =>
      obtain ⟨d, hd⟩ := certNodes_cover [synTerm 1 _ (termCode t), synTerm 1 _ (termCode z)]
        (by simpa using And.intro (grammarDerives_term t) (grammarDerives_term z))
      change classKey k _ s (formulaWord (t.bdEqual z)) ∈ classCodes
      rw [formulaWord_equal]
      exact class_step 1 k _ s _ _ d
        (by
          refine ⟨hs, by decide, fun _ => ⟨hd _ (by simp), hd _ (by simp)⟩, ?_⟩
          simp)
        (by simp [classReqCore, listAtD])
    | rel R ts =>
      cases R with
      | le =>
        have ht : ts = ![ts 0, ts 1] := by funext i; fin_cases i <;> rfl
        rw [ht]
        change classKey k _ s (formulaWord (leFormula (ts 0) (ts 1))) ∈ classCodes
        obtain ⟨d, hd⟩ := certNodes_cover [synTerm 1 _ (termCode (ts 0)), synTerm 1 _ (termCode (ts 1))]
          (by simpa using And.intro (grammarDerives_term (ts 0)) (grammarDerives_term (ts 1)))
        rw [formulaWord_le]
        exact class_step 2 k _ s _ _ d
          (by
          refine ⟨hs, by decide, fun _ => ⟨hd _ (by simp), hd _ (by simp)⟩, ?_⟩
          simp)
          (by simp [classReqCore, listAtD])
  | imp hφ hψ ihφ ihψ =>
    rw [formulaWord_imp]
    exact class_step_imp _ _ hs (ihφ _ (by omega)) (ihψ _ hs)

private theorem toNat_opposite (s : Bool) : (!s).toNat = 1 - s.toNat := by cases s <;> rfl
private theorem toNat_le_one (s : Bool) : s.toNat ≤ 1 := by cases s <;> decide

set_option maxHeartbeats 1000000 in
private theorem classCodes_complete {k n : ℕ} {s : Bool} {φ : arith.BoundedFormula (Fin 1) n}
    (h : ArithmeticalClass s k φ) : classKey k n s.toNat (formulaWord φ) ∈ classCodes := by
  induction h with
  | quantifierFree h => exact class_qf h _ _ (toNat_le_one _)
  | imp _ _ ihφ ihψ =>
    rw [formulaWord_imp]
    exact class_step_imp _ _ (toNat_le_one _) (toNat_opposite _ ▸ ihφ) ihψ
  | @boundedAll s k n φ t h ih =>
    obtain ⟨d, hd⟩ := certNodes_cover [synTerm 1 n (termCode t)] (by simpa using grammarDerives_term t)
    rw [formulaWord_all, formulaWord_imp, formulaWord_guard]
    exact class_step 4 k n s.toNat (termCode t) (formulaWord φ) d
      (by simpa [classOKCore, toNat_le_one] using hd _ List.mem_cons_self) (by simpa [classReqCore, listAtD] using ih)
  | @boundedEx s k n φ t h ih =>
    obtain ⟨d, hd⟩ := certNodes_cover [synTerm 1 n (termCode t)] (by simpa using grammarDerives_term t)
    rw [formulaWord_ex, formulaWord_inf, formulaWord_guard]
    exact class_step 5 k n s.toNat (termCode t) (formulaWord φ) d
      (by simpa [classOKCore, toNat_le_one] using hd _ List.mem_cons_self) (by simpa [classReqCore, listAtD] using ih)
  | @promote s k n φ h ih =>
    exact class_step 6 (k + 1) n s.toNat (formulaWord φ) 0 0
      (by simp [classOKCore, toNat_le_one]) (by simpa [classReqCore, listAtD, ← toNat_opposite] using ih)
  | @all k n φ h ih =>
    rw [formulaWord_all]
    exact class_step 7 (k + 1) n 0 (formulaWord φ) 0 0
      (by simp [classOKCore]) (by simpa [classReqCore, listAtD] using ih)
  | @ex k n φ h ih =>
    rw [formulaWord_ex]
    exact class_step 8 (k + 1) n 1 (formulaWord φ) 0 0
      (by simp [classOKCore]) (by simpa [classReqCore, listAtD] using ih)

private def truthKey (n s q x e : ℕ) : ℕ := Nat.pair (classKey 0 n s q) (Nat.pair x e)

private theorem primrec_truthKey {α : Type} [Primcodable α] {n s q x e : α → ℕ}
    (hn : Primrec n) (hs : Primrec s) (hq : Primrec q) (hx : Primrec x) (he : Primrec e) :
    Primrec (fun a => truthKey (n a) (s a) (q a) (x a) (e a)) :=
  Primrec₂.natPair.comp (primrec_classKey (Primrec.const 0) hn hs hq) (Primrec₂.natPair.comp hx he)

private def snocEnv (n e z : ℕ) : ℕ := Encodable.encode (fixEnv n e ++ [z])

private theorem primrec_snocEnv {α : Type} [Primcodable α] {n e z : α → ℕ}
    (hn : Primrec n) (he : Primrec e) (hz : Primrec z) :
    Primrec (fun r => snocEnv (n r) (e r) (z r)) :=
  Primrec.encode.comp (Primrec.list_append.comp (prFixEnv.comp hn he)
    (prCons hz (Primrec.const [])))

private theorem snocEnv_code {n : ℕ} (w : Fin n → ℕ) (z : ℕ) :
    snocEnv n (envCode w) z = envCode (Fin.snoc w z) := by
  rw [snocEnv, fixEnv_code, envCode_snoc]

private def truthOut (r : List ℕ) : ℕ :=
  truthKey (atD r 2) (atD r 3)
    (classForm (atD r 0) (atD r 2) (atD r 4) (atD r 5)) (atD r 7) (atD r 8)

-- A truth row uses the same formation tag as a class row. The extra fields store
-- the free input, the bound assignment, a quantified witness, and the implication branch.
private def truthReqCore (tag n s a b x e z c : ℕ) : List ℕ :=
  let left := truthKey n (1 - s) a x e
  let right := truthKey n s b x e
  let bounded := fun y => truthKey (n + 1) s b x (snocEnv n e y)
  let many := (List.range (evalNatTerm n x e a + 1)).map bounded
  let one := [bounded z]
  let unbounded := [truthKey (n + 1) s a x (snocEnv n e z)]
  listAtD [ [], [], [],
    (if s = 0 then [left,right] else if c = 0 then [left] else [right]),
    (if s = 1 then many else one), (if s = 0 then many else one),
    [], unbounded, unbounded] tag

private def truthReq (r : List ℕ) : List ℕ :=
  truthReqCore (atD r 0) (atD r 2) (atD r 3) (atD r 4) (atD r 5)
    (atD r 7) (atD r 8) (atD r 9) (atD r 10)

private def truthLocalCore (tag n s a b x e z : ℕ) : Prop :=
  let va := evalNatTerm n x e a
  let vb := evalNatTerm n x e b
  (e = Encodable.encode (fixEnv n e)) ∧
    (tag = 0 → s = 0) ∧
    (tag = 1 → (s = 1 ↔ va = vb)) ∧
    (tag = 2 → (s = 1 ↔ va ≤ vb)) ∧
    ((tag = 4 ∧ s = 0) ∨ (tag = 5 ∧ s = 1) → z ≤ va)

private def truthLocal (r : List ℕ) : Prop :=
  truthLocalCore (atD r 0) (atD r 2) (atD r 3) (atD r 4) (atD r 5)
    (atD r 7) (atD r 8) (atD r 9)

private def promotionQuery (k : ℕ) (r : List ℕ) : ℕ :=
  truthKey (atD r 2) (if k = 1 then atD r 3 else 1 - atD r 3) (atD r 4) (atD r 7) (atD r 8)

private def truthOK (k : ℕ) (P : Set ℕ) (r : List ℕ) : Prop :=
  atD r 1 = k ∧ classOK r ∧ truthLocal r ∧
    (∀ j ∈ classReq r, j ∈ classCodes) ∧
    (atD r 0 = 6 → promotionQuery k r ∈ P)

private def truthLayer (k : ℕ) (P : Set ℕ) : Set ℕ :=
  {j | RuleDerives (truthOut ∘ numList) (truthReq ∘ numList) (truthOK k P ∘ numList) j}

-- At level one the two bounded classes coincide. Later promotions use the complement
-- of the preceding layer at the opposite sign.
private def hierarchyTruth : ℕ → Set ℕ
  | 0 => truthLayer 0 ∅
  | 1 => truthLayer 1 (hierarchyTruth 0)
  | k + 2 => truthLayer (k + 2) (hierarchyTruth (k + 1))ᶜ

private theorem primrec_truthOut : Primrec truthOut := by
  have h (i : ℕ) : Primrec (fun r => atD r i) := prAtD.comp Primrec.id (Primrec.const i)
  exact primrec_truthKey (h 2) (h 3) (primrec_classForm (h 0) (h 2) (h 4) (h 5)) (h 7) (h 8)

set_option maxHeartbeats 1000000 in
private theorem primrec_truthReq : Primrec truthReq := by
  have h (i : ℕ) : Primrec (fun r => atD r i) := prAtD.comp Primrec.id (Primrec.const i)
  have hs (i : ℕ) : PrimrecPred (fun r => atD r 3 = i) := Primrec.eq.comp (h 3) (Primrec.const i)
  have hbounded : Primrec₂ (fun (r : List ℕ) y => truthKey (atD r 2 + 1) (atD r 3) (atD r 5)
      (atD r 7) (snocEnv (atD r 2) (atD r 8) y)) :=
    (primrec_truthKey (Primrec.succ.comp ((h 2).comp Primrec.fst)) ((h 3).comp Primrec.fst)
      ((h 5).comp Primrec.fst) ((h 7).comp Primrec.fst)
      (primrec_snocEnv ((h 2).comp Primrec.fst) ((h 8).comp Primrec.fst) Primrec.snd)).to₂
  have hmany := Primrec.list_map (Primrec.list_range.comp
    (Primrec.succ.comp (primrec_evalNatTerm (h 2) (h 7) (h 8) (h 4)))) hbounded
  have hone := prCons (hbounded.comp Primrec.id (h 9)) (Primrec.const [])
  unfold truthReq truthReqCore
  try dsimp only
  apply prListAtD.comp _ (h 0)
  repeat first
    | exact hmany
    | exact hone
    | apply Primrec.ite (hs 0)
    | apply Primrec.ite (hs 1)
    | apply Primrec.ite (Primrec.eq.comp (h 10) (Primrec.const 0))
    | apply prCons
    | apply primrec_truthKey
    | apply primrec_snocEnv
    | exact h _
    | exact Primrec.const []
    | exact Primrec.nat_sub.comp (Primrec.const 1) (h 3)
    | exact Primrec.succ.comp (h 2)

private theorem primrec_truthLocal : PrimrecPred truthLocal := by
  have h (i : ℕ) : Primrec (fun r => atD r i) := prAtD.comp Primrec.id (Primrec.const i)
  have ht (i : ℕ) : PrimrecPred (fun r => atD r 0 = i) := Primrec.eq.comp (h 0) (Primrec.const i)
  have hs (i : ℕ) : PrimrecPred (fun r => atD r 3 = i) := Primrec.eq.comp (h 3) (Primrec.const i)
  have hv (i : ℕ) := primrec_evalNatTerm (h 2) (h 7) (h 8) (h i)
  unfold truthLocal truthLocalCore
  try dsimp only
  refine (Primrec.eq.comp (h 8) (Primrec.encode.comp (prFixEnv.comp (h 2) (h 8)))).and ?_
  refine (primrec_impPred (ht 0) (hs 0)).and ?_
  refine (primrec_impPred (ht 1) (primrec_iffPred (hs 1) (Primrec.eq.comp (hv 4) (hv 5)))).and ?_
  refine (primrec_impPred (ht 2) (primrec_iffPred (hs 1) (Primrec.nat_le.comp (hv 4) (hv 5)))).and ?_
  exact primrec_impPred (((ht 4).and (hs 0)).or ((ht 5).and (hs 1))) (Primrec.nat_le.comp (h 9) (hv 4))

private theorem primrec_promotionQuery (k : ℕ) : Primrec (promotionQuery k) := by
  have h (i : ℕ) : Primrec (fun r => atD r i) := prAtD.comp Primrec.id (Primrec.const i)
  exact primrec_truthKey (h 2) (Primrec.ite (Primrec.eq.comp (Primrec.const k) (Primrec.const 1)) (h 3)
    (Primrec.nat_sub.comp (Primrec.const 1) (h 3))) (h 4) (h 7) (h 8)

private theorem ce_truthLayer {P A : Set ℕ} (k : ℕ) (hP : SetComputablyEnumerableRelativeTo P A) :
    SetComputablyEnumerableRelativeTo (truthLayer k P) A := by
  have h (i : ℕ) : Primrec (fun e : ℕ => atD (numList e) i) := prAtD.comp primrec_numList (Primrec.const i)
  have h₁ : PrimrecPred (fun e => atD (numList e) 1 = k ∧ classOK (numList e) ∧
      truthLocal (numList e)) :=
    (Primrec.eq.comp (h 1) (Primrec.const k)).and
      ((primrec_classOK.comp primrec_numList).and (primrec_truthLocal.comp primrec_numList))
  have h₂ := ce_list_forall (ce_classCodes A) (primrec_classReq.comp primrec_numList)
  have h₃ := ce_union (ce_primrecPred ((Primrec.eq.comp (h 0) (Primrec.const 6)).not))
    (ce_preimage hP ((primrec_promotionQuery k).comp primrec_numList))
  refine ce_ruleDerives (primrec_truthOut.comp primrec_numList) (primrec_truthReq.comp primrec_numList) ?_
  have hEq : {e | (truthOK k P ∘ numList) e} =
      ({e | atD (numList e) 1 = k ∧ classOK (numList e) ∧ truthLocal (numList e)} ∩
        {e | ∀ j ∈ classReq (numList e), j ∈ classCodes}) ∩
        ({e | atD (numList e) 0 ≠ 6} ∪ {e | promotionQuery k (numList e) ∈ P}) := by
    classical
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union, truthOK, Function.comp_def]
    tauto
  rw [hEq]
  exact ce_inter (ce_inter (ce_primrecPred h₁) h₂) h₃

private theorem ce_hierarchyTruth (k : ℕ) :
    SetComputablyEnumerableRelativeTo (hierarchyTruth k) (zeroJump (k - 1)) := by
  induction k with
  | zero =>
    apply ce_truthLayer 0
    have hf : PrimrecPred (fun _ : ℕ => (0 : ℕ) = 1) :=
      Primrec.eq.comp (Primrec.const 0) (Primrec.const 1)
    exact ce_primrecPred (hf.of_eq (fun _ => by
      change (0 : ℕ) = 1 ↔ False
      simp))
  | succ k ih =>
    cases k with
    | zero => exact ce_truthLayer 1 ih
    | succ k =>
      exact ce_truthLayer (k + 2) (ce_of_reducible (reducible_compl (ce_reducible_jump ih)))

private theorem class_zero_flip_aux {n k : ℕ} {s : Bool} {φ : arith.BoundedFormula (Fin 1) n}
    (h : ArithmeticalClass s k φ) (hk : k = 0) : ArithmeticalClass (!s) k φ := by
  induction h with
  | quantifierFree h => exact .quantifierFree h
  | imp _ _ ihφ ihψ => exact .imp (ihφ hk) (ihψ hk)
  | boundedAll t _ ih => exact .boundedAll t (ih hk)
  | boundedEx t _ ih => exact .boundedEx t (ih hk)
  | promote => omega
  | all => omega
  | ex => omega

private def HasSignedTruth {n : ℕ} (s : ℕ) (φ : arith.BoundedFormula (Fin 1) n)
    (x : ℕ) (w : Fin n → ℕ) : Prop :=
  s = 1 ↔ φ.Realize (fun _ => x) w

private def TruthAt (n s q x e : ℕ) : Prop :=
  ∃ (φ : arith.BoundedFormula (Fin 1) n) (w : Fin n → ℕ),
    formulaWord φ = q ∧ envCode w = e ∧ HasSignedTruth s φ x w

private def TruthImage (j : ℕ) : Prop :=
  TruthAt j.unpair.1.unpair.2.unpair.1 j.unpair.1.unpair.2.unpair.2.unpair.1
    j.unpair.1.unpair.2.unpair.2.unpair.2 j.unpair.2.unpair.1 j.unpair.2.unpair.2

private theorem truthImage_key (n s q x e : ℕ) :
    TruthImage (truthKey n s q x e) ↔ TruthAt n s q x e := by
  simp only [TruthImage, truthKey, classKey, Nat.unpair_pair]

private theorem envCode_inj {n : ℕ} {w v : Fin n → ℕ} (h : envCode w = envCode v) : w = v := by
  funext i
  rw [← envCode_get w i, ← envCode_get v i, h]

private theorem truthAt_code {n s x : ℕ} {φ : arith.BoundedFormula (Fin 1) n} {w : Fin n → ℕ} :
    TruthAt n s (formulaWord φ) x (envCode w) ↔ HasSignedTruth s φ x w := by
  constructor
  · rintro ⟨ψ, v, he, he', hv⟩
    exact formulaWord_inj he ▸ envCode_inj he' ▸ hv
  · exact fun h => ⟨φ, w, rfl, rfl, h⟩

private theorem truthImage_code {n s x : ℕ} {φ : arith.BoundedFormula (Fin 1) n} {w : Fin n → ℕ} :
    TruthImage (truthKey n s (formulaWord φ) x (envCode w)) ↔ HasSignedTruth s φ x w :=
  (truthImage_key _ _ _ _ _).trans truthAt_code

private theorem envCode_of_canonical {n e : ℕ} (h : e = Encodable.encode (fixEnv n e)) :
    ∃ w : Fin n → ℕ, envCode w = e := by
  refine ⟨fun i => atD (numList e) i, ?_⟩
  rw [envCode, ← fixEnv_eq, ← h]

private theorem sign_zero {n x : ℕ} {φ : arith.BoundedFormula (Fin 1) n} {w : Fin n → ℕ} :
    HasSignedTruth 0 φ x w ↔ ¬φ.Realize (fun _ => x) w := by
  simp [HasSignedTruth]

private theorem sign_one {n x : ℕ} {φ : arith.BoundedFormula (Fin 1) n} {w : Fin n → ℕ} :
    HasSignedTruth 1 φ x w ↔ φ.Realize (fun _ => x) w := by
  simp [HasSignedTruth]

private theorem negate_signedTruth {n s x : ℕ} {φ : arith.BoundedFormula (Fin 1) n}
    {w : Fin n → ℕ} (hs : s ≤ 1) :
    ¬ HasSignedTruth (1 - s) φ x w ↔ HasSignedTruth s φ x w := by
  classical
  interval_cases s <;> simp [sign_zero, sign_one]

private theorem truth_step (k : ℕ) (P : Set ℕ) (tag n s a b d x e z c : ℕ)
    (hok : truthOK k P [tag,k,n,s,a,b,d,x,e,z,c])
    (hreq : ∀ j ∈ truthReqCore tag n s a b x e z c, j ∈ truthLayer k P) :
    truthKey n s (classForm tag n a b) x e ∈ truthLayer k P := by
  change RuleDerives _ _ _ _
  rw [show truthKey n s (classForm tag n a b) x e =
      (truthOut ∘ numList) (Encodable.encode [tag,k,n,s,a,b,d,x,e,z,c]) by
    simp only [Function.comp_def, numList_encode, truthOut, atD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] ]
  refine .step (Encodable.encode [tag,k,n,s,a,b,d,x,e,z,c]) ?_ ?_
  · simpa only [Function.comp_def, numList_encode] using hok
  · simp only [Function.comp_def, numList_encode, truthReq, atD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    change ∀ j ∈ truthReqCore tag n s a b x e z c, j ∈ truthLayer k P
    exact hreq

private theorem truth_row_ok (k : ℕ) (P : Set ℕ) (tag n s a b d x z c : ℕ) (w : Fin n → ℕ)
    (hclass : classOKCore tag k n s a b (certNodes d))
    (hclasses : ∀ j ∈ classReqCore tag k n s a b, j ∈ classCodes)
    (hlocal : truthLocalCore tag n s a b x (envCode w) z)
    (hp : tag = 6 → truthKey n (if k = 1 then s else 1 - s) a x (envCode w) ∈ P) :
    truthOK k P [tag,k,n,s,a,b,d,x,envCode w,z,c] := by
  simpa only [truthOK, classOK, classReq, truthLocal, promotionQuery, atD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, true_and] using
    And.intro hclass (And.intro hlocal (And.intro hclasses hp))

private theorem canonical_envCode {n : ℕ} (w : Fin n → ℕ) :
    envCode w = Encodable.encode (fixEnv n (envCode w)) := by
  rw [fixEnv_code, envCode]

private theorem exists_uniform_truth_of_hierarchy
    (htruth : ∀ (σ : arith.Formula (Fin 1)) (x : ℕ),
      ArithmeticalClass true 4 σ →
        (truthKey 0 1 (formulaWord σ) x (envCode (Fin.elim0 : Fin 0 → ℕ)) ∈ hierarchyTruth 4 ↔
          σ.Realize (fun _ => x))) :
    ∃ S : Set ℕ, SetComputablyEnumerableRelativeTo S (zeroJump 3) ∧
      ∀ (σ : arith.Formula (Fin 1)) (x : ℕ), ArithmeticalClass true 4 σ →
        (Nat.pair (unaryCode σ) x ∈ S ↔ σ.Realize (fun _ => x)) := by
  let g (p : ℕ) := truthKey 0 1 p.unpair.1 p.unpair.2 (envCode (Fin.elim0 : Fin 0 → ℕ))
  have hg : Primrec g :=
    primrec_truthKey (Primrec.const 0) (Primrec.const 1) prLeft prRight (Primrec.const _)
  refine ⟨{p | g p ∈ hierarchyTruth 4}, ce_preimage (ce_hierarchyTruth 4) hg, ?_⟩
  intro σ x hs
  simpa only [Set.mem_setOf_eq, g, Nat.unpair_pair, unaryCode_formulaWord] using htruth σ x hs

private def PromotionSemantics (k : ℕ) (P : Set ℕ) : Prop :=
  ∀ {n s : ℕ} (φ : arith.BoundedFormula (Fin 1) n) (x : ℕ) (w : Fin n → ℕ),
    0 < k → s ≤ 1 → ArithmeticalClass (1 - s == 1) (k - 1) φ →
      (truthKey n (if k = 1 then s else 1 - s) (formulaWord φ) x (envCode w) ∈ P ↔
        HasSignedTruth s φ x w)

set_option maxHeartbeats 1800000 in
private theorem truth_step_sound (k : ℕ) (P : Set ℕ) (hp : PromotionSemantics k P)
    (tag n s a b d x e z c : ℕ)
    (hclass : classOKCore tag k n s a b (certNodes d))
    (hclasses : ∀ j ∈ classReqCore tag k n s a b, j ∈ classCodes)
    (hlocal : truthLocalCore tag n s a b x e z)
    (hpromotion : tag = 6 → truthKey n (if k = 1 then s else 1 - s) a x e ∈ P)
    (ih : ∀ j ∈ truthReqCore tag n s a b x e z c, TruthImage j) :
    TruthAt n s (classForm tag n a b) x e := by
  classical
  obtain ⟨hs, htag, hatom, hbound, hpos, hall, hex⟩ := hclass
  obtain ⟨hcan, hbot, heq, hle, hz⟩ := hlocal
  obtain ⟨w, rfl⟩ := envCode_of_canonical hcan
  have cls (j) (hj : j ∈ classReqCore tag k n s a b) : ClassImage j :=
    classCodes_sound (hclasses j hj)
  interval_cases tag
  · have hs' := hbot rfl
    subst s
    refine ⟨⊥, w, formulaWord_falsum _ _, rfl, sign_zero.mpr ?_⟩
    simp
  · obtain ⟨ht, hv⟩ := hatom (Or.inl rfl)
    obtain ⟨t, rfl⟩ := term_from_row ht
    obtain ⟨v, rfl⟩ := term_from_row hv
    refine ⟨t.bdEqual v, w, formulaWord_equal _ _, rfl, ?_⟩
    simpa only [HasSignedTruth, BoundedFormula.realize_bdEqual, evalNatTerm_code] using heq rfl
  · obtain ⟨ht, hv⟩ := hatom (Or.inr rfl)
    obtain ⟨t, rfl⟩ := term_from_row ht
    obtain ⟨v, rfl⟩ := term_from_row hv
    refine ⟨leFormula t v, w, formulaWord_le _ _, rfl, ?_⟩
    change s = 1 ↔ t.realize (Sum.elim (fun _ => x) w) ≤ v.realize (Sum.elim (fun _ => x) w)
    simpa only [evalNatTerm_code] using hle rfl
  · obtain ⟨φ, rfl, hφ⟩ := (classImage_key _ _ _ _).mp
      (cls (classKey k n (1 - s) a) (by simp [classReqCore, listAtD]))
    obtain ⟨ψ, rfl, hψ⟩ := (classImage_key _ _ _ _).mp
      (cls (classKey k n s b) (by simp [classReqCore, listAtD]))
    refine ⟨φ.imp ψ, w, formulaWord_imp _ _, rfl, ?_⟩
    interval_cases s
    · have h₁ := truthImage_code.mp (ih (truthKey n 1 (formulaWord φ) x (envCode w))
        (by simp [truthReqCore, listAtD]))
      have h₂ := truthImage_code.mp (ih (truthKey n 0 (formulaWord ψ) x (envCode w))
        (by simp [truthReqCore, listAtD]))
      exact sign_zero.mpr (fun h => sign_zero.mp h₂ (h (sign_one.mp h₁)))
    · apply sign_one.mpr
      change φ.Realize _ _ → ψ.Realize _ _
      by_cases h : c = 0
      · have h₁ := truthImage_code.mp (ih (truthKey n 0 (formulaWord φ) x (envCode w))
          (by simp [truthReqCore, listAtD, h]))
        exact fun hf => False.elim (sign_zero.mp h₁ hf)
      · have h₂ := truthImage_code.mp (ih (truthKey n 1 (formulaWord ψ) x (envCode w))
          (by simp [truthReqCore, listAtD, h]))
        exact fun _ => sign_one.mp h₂
  · obtain ⟨t, rfl⟩ := term_from_row (hbound (Or.inl rfl))
    obtain ⟨φ, rfl, hφ⟩ := (classImage_key _ _ _ _).mp
      (cls (classKey k (n + 1) s b) (by simp [classReqCore, listAtD]))
    refine ⟨((boundGuard t).imp φ).all, w, by rw [formulaWord_all, formulaWord_imp, formulaWord_guard]; rfl,
      rfl, ?_⟩
    interval_cases s
    · apply sign_zero.mpr
      rw [realize_boundedAllNat]
      intro h
      have hw : z ≤ t.realize (Sum.elim (fun _ => x) w) := by
        simpa only [evalNatTerm_code] using hz (Or.inl ⟨rfl, rfl⟩)
      have hi := truthImage_code.mp (ih (truthKey (n + 1) 0 (formulaWord φ) x (envCode (Fin.snoc w z)))
        (by simp [truthReqCore, listAtD, snocEnv_code]))
      exact sign_zero.mp hi (h z hw)
    · apply sign_one.mpr
      rw [realize_boundedAllNat]
      intro y hy
      suffices hm : truthKey (n + 1) 1 (formulaWord φ) x (envCode (Fin.snoc w y)) ∈
          truthReqCore 4 n 1 (termCode t) (formulaWord φ) x (envCode w) z c by
        exact sign_one.mp (truthImage_code.mp (ih _ hm))
      simp only [truthReqCore, listAtD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, if_pos rfl, evalNatTerm_code]
      exact List.mem_map.mpr ⟨y, List.mem_range.mpr (Nat.lt_succ_of_le hy), by rw [snocEnv_code]⟩
  · obtain ⟨t, rfl⟩ := term_from_row (hbound (Or.inr rfl))
    obtain ⟨φ, rfl, hφ⟩ := (classImage_key _ _ _ _).mp
      (cls (classKey k (n + 1) s b) (by simp [classReqCore, listAtD]))
    refine ⟨(boundGuard t ⊓ φ).ex, w, by rw [formulaWord_ex, formulaWord_inf, formulaWord_guard]; rfl,
      rfl, ?_⟩
    interval_cases s
    · apply sign_zero.mpr
      rw [realize_boundedExNat]
      rintro ⟨y, hy, hp⟩
      have hm : truthKey (n + 1) 0 (formulaWord φ) x (envCode (Fin.snoc w y)) ∈
          truthReqCore 5 n 0 (termCode t) (formulaWord φ) x (envCode w) z c := by
        simp only [truthReqCore, listAtD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, if_pos rfl, evalNatTerm_code]
        exact List.mem_map.mpr ⟨y, List.mem_range.mpr (Nat.lt_succ_of_le hy), by rw [snocEnv_code]⟩
      exact sign_zero.mp (truthImage_code.mp (ih _ hm)) hp
    · apply sign_one.mpr
      rw [realize_boundedExNat]
      have hw : z ≤ t.realize (Sum.elim (fun _ => x) w) := by
        simpa only [evalNatTerm_code] using hz (Or.inr ⟨rfl, rfl⟩)
      have hi := truthImage_code.mp (ih (truthKey (n + 1) 1 (formulaWord φ) x (envCode (Fin.snoc w z)))
        (by simp [truthReqCore, listAtD, snocEnv_code]))
      exact ⟨z, hw, sign_one.mp hi⟩
  · obtain ⟨φ, rfl, hφ⟩ := (classImage_key _ _ _ _).mp
      (cls (classKey (k - 1) n (1 - s) a) (by simp [classReqCore, listAtD]))
    exact ⟨φ, w, rfl, rfl, (hp φ x w (hpos (Or.inl rfl)) hs hφ).mp (hpromotion rfl)⟩
  · have hs' := hall rfl
    subst s
    obtain ⟨φ, rfl, hφ⟩ := (classImage_key _ _ _ _).mp
      (cls (classKey k (n + 1) 0 a) (by simp [classReqCore, listAtD]))
    have hi := truthImage_code.mp (ih (truthKey (n + 1) 0 (formulaWord φ) x (envCode (Fin.snoc w z)))
      (by simp [truthReqCore, listAtD, snocEnv_code]))
    exact ⟨φ.all, w, formulaWord_all _, rfl, sign_zero.mpr (fun h => sign_zero.mp hi (h z))⟩
  · have hs' := hex rfl
    subst s
    obtain ⟨φ, rfl, hφ⟩ := (classImage_key _ _ _ _).mp
      (cls (classKey k (n + 1) 1 a) (by simp [classReqCore, listAtD]))
    have hi := truthImage_code.mp (ih (truthKey (n + 1) 1 (formulaWord φ) x (envCode (Fin.snoc w z)))
      (by simp [truthReqCore, listAtD, snocEnv_code]))
    exact ⟨φ.ex, w, formulaWord_ex _, rfl, sign_one.mpr (BoundedFormula.realize_ex.mpr ⟨z, sign_one.mp hi⟩)⟩

private theorem truthLayer_sound {k : ℕ} {P : Set ℕ} (hp : PromotionSemantics k P)
    {j : ℕ} (h : j ∈ truthLayer k P) : TruthImage j := by
  change RuleDerives _ _ _ _ at h
  induction h with
  | step e he _ ih =>
    obtain ⟨hk, hc, hl, hcs, hpr⟩ := he
    apply (truthImage_key _ _ _ _ _).mpr
    have hc' : classOKCore (atD (numList e) 0) k (atD (numList e) 2)
        (atD (numList e) 3) (atD (numList e) 4) (atD (numList e) 5) (certNodes (atD (numList e) 6)) := by
      simpa only [classOK, hk] using hc
    exact truth_step_sound k P hp _ _ _ _ _ _ _ _ _ _ hc' (by simpa only [classReq, hk] using hcs) hl hpr ih

private theorem truth_step_of (k : ℕ) (P : Set ℕ) (tag n s a b d x z c : ℕ)
    (w : Fin n → ℕ)
    (hclass : classOKCore tag k n s a b (certNodes d))
    (hclasses : ∀ j ∈ classReqCore tag k n s a b, j ∈ classCodes)
    (hlocal : truthLocalCore tag n s a b x (envCode w) z)
    (hp : tag = 6 → truthKey n (if k = 1 then s else 1 - s) a x (envCode w) ∈ P)
    (hreq : ∀ j ∈ truthReqCore tag n s a b x (envCode w) z c, j ∈ truthLayer k P) :
    truthKey n s (classForm tag n a b) x (envCode w) ∈ truthLayer k P :=
  truth_step k P tag n s a b d x (envCode w) z c
    (truth_row_ok k P tag n s a b d x z c w hclass hclasses hlocal hp) hreq

private theorem truth_step_imp_complete {k n s x : ℕ} {P : Set ℕ}
    {φ ψ : arith.BoundedFormula (Fin 1) n} {w : Fin n → ℕ}
    (hs : s ≤ 1)
    (hφ : classKey k n (1 - s) (formulaWord φ) ∈ classCodes)
    (hψ : classKey k n s (formulaWord ψ) ∈ classCodes)
    (ihφ : HasSignedTruth (1 - s) φ x w →
      truthKey n (1 - s) (formulaWord φ) x (envCode w) ∈ truthLayer k P)
    (ihψ : HasSignedTruth s ψ x w →
      truthKey n s (formulaWord ψ) x (envCode w) ∈ truthLayer k P)
    (h : HasSignedTruth s (φ.imp ψ) x w) :
    truthKey n s (formulaWord (φ.imp ψ)) x (envCode w) ∈ truthLayer k P := by
  classical
  rw [formulaWord_imp]
  have aux (c : ℕ) (hr : ∀ j ∈ truthReqCore 3 n s (formulaWord φ) (formulaWord ψ) x
      (envCode w) 0 c, j ∈ truthLayer k P) :
      truthKey n s (impCode (formulaWord φ) (formulaWord ψ)) x (envCode w) ∈ truthLayer k P :=
    truth_step_of k P 3 n s (formulaWord φ) (formulaWord ψ) 0 x 0 c w
      (by simpa [classOKCore] using hs)
      (by simpa [classReqCore, listAtD] using And.intro hφ hψ)
      (by exact ⟨canonical_envCode w, by simp⟩) (by simp) hr
  interval_cases s
  · have hv : ¬(φ.Realize (fun _ => x) w → ψ.Realize (fun _ => x) w) := sign_zero.mp h
    push Not at hv
    exact aux 0 (by simpa [truthReqCore, listAtD] using
      (And.intro (ihφ (sign_one.mpr hv.1)) (ihψ (sign_zero.mpr hv.2))))
  · have hv : φ.Realize (fun _ => x) w → ψ.Realize (fun _ => x) w := sign_one.mp h
    by_cases hf : φ.Realize (fun _ => x) w
    · exact aux 1 (by simpa [truthReqCore, listAtD] using ihψ (sign_one.mpr (hv hf)))
    · exact aux 0 (by simpa [truthReqCore, listAtD] using ihφ (sign_zero.mpr hf))

set_option maxHeartbeats 1500000 in
private theorem truthLayer_complete_qf {n : ℕ} {φ : arith.BoundedFormula (Fin 1) n} (h : φ.IsQF)
    (k : ℕ) (P : Set ℕ) (s : ℕ) (hs : s ≤ 1) (x : ℕ) (w : Fin n → ℕ)
    (ht : HasSignedTruth s φ x w) :
    truthKey n s (formulaWord φ) x (envCode w) ∈ truthLayer k P := by
  induction h generalizing s with
  | falsum =>
    rw [show formulaWord (.falsum : arith.BoundedFormula (Fin 1) n) = falsumWord n from
      formulaWord_falsum _ _]
    have hz : s = 0 := by
      have hne : s ≠ 1 := fun h => ht.mp h
      omega
    exact truth_step_of k P 0 n s 0 0 0 x 0 0 w
      (by simpa [classOKCore] using hs) (by simp [classReqCore, listAtD])
      (by exact ⟨canonical_envCode w, by simp [hz]⟩) (by simp) (by simp [truthReqCore, listAtD])
  | of_isAtomic h =>
    cases h with
    | equal t v =>
      obtain ⟨d, hd⟩ := certNodes_cover [synTerm 1 _ (termCode t), synTerm 1 _ (termCode v)]
        (by simpa using And.intro (grammarDerives_term t) (grammarDerives_term v))
      change truthKey _ s (formulaWord (t.bdEqual v)) x (envCode w) ∈ truthLayer k P
      rw [formulaWord_equal]
      refine truth_step_of k P 1 _ s _ _ d x 0 0 w
        ⟨hs, by decide, fun _ => ⟨hd _ (by simp), hd _ (by simp)⟩, by simp⟩
        (by simp [classReqCore, listAtD]) ?_ (by simp) (by simp [truthReqCore, listAtD])
      refine ⟨canonical_envCode w, ?_⟩
      change (s = 1 ↔ t.realize (Sum.elim (fun _ => x) w) =
        v.realize (Sum.elim (fun _ => x) w)) at ht
      simpa [evalNatTerm_code] using ht
    | rel R ts =>
      cases R with
      | le =>
        have he : ts = ![ts 0, ts 1] := by funext i; fin_cases i <;> rfl
        rw [he] at ht ⊢
        change truthKey _ s (formulaWord (leFormula (ts 0) (ts 1))) x (envCode w) ∈ truthLayer k P
        obtain ⟨d, hd⟩ := certNodes_cover
          [synTerm 1 _ (termCode (ts 0)), synTerm 1 _ (termCode (ts 1))]
          (by simpa using And.intro (grammarDerives_term (ts 0)) (grammarDerives_term (ts 1)))
        rw [formulaWord_le]
        refine truth_step_of k P 2 _ s _ _ d x 0 0 w
          ⟨hs, by decide, fun _ => ⟨hd _ (by simp), hd _ (by simp)⟩, by simp⟩
          (by simp [classReqCore, listAtD]) ?_ (by simp) (by simp [truthReqCore, listAtD])
        refine ⟨canonical_envCode w, ?_⟩
        change (s = 1 ↔ (ts 0).realize (Sum.elim (fun _ => x) w) ≤
          (ts 1).realize (Sum.elim (fun _ => x) w)) at ht
        simpa [evalNatTerm_code] using ht
  | imp hφ hψ ihφ ihψ =>
    exact truth_step_imp_complete hs (class_qf hφ k _ (by omega)) (class_qf hψ k _ hs)
      (ihφ _ (by omega)) (ihψ _ hs) ht

set_option maxHeartbeats 3000000 in
private theorem truthLayer_complete_aux (k : ℕ) (P : Set ℕ) (hp : PromotionSemantics k P)
    {l n : ℕ} {s : Bool} {φ : arith.BoundedFormula (Fin 1) n} (hc : ArithmeticalClass s l φ) :
    l = k → ∀ (x : ℕ) (w : Fin n → ℕ), HasSignedTruth s.toNat φ x w →
      truthKey n s.toNat (formulaWord φ) x (envCode w) ∈ truthLayer k P := by
  classical
  induction hc with
  | quantifierFree h =>
    exact fun _ x w ht => truthLayer_complete_qf h k P _ (toNat_le_one _) x w ht
  | @imp s l n φ ψ hφ hψ ihφ ihψ =>
    intro hl x w ht
    subst l
    have ha := ihφ rfl x w
    rw [toNat_opposite] at ha
    exact truth_step_imp_complete (toNat_le_one s)
      (toNat_opposite s ▸ classCodes_complete hφ) (classCodes_complete hψ)
      ha (ihψ rfl x w) ht
  | @boundedAll s l n φ t hc ih =>
    intro hl x w ht
    subst l
    obtain ⟨d, hd⟩ := certNodes_cover [synTerm 1 n (termCode t)] (by simpa using grammarDerives_term t)
    have hclass : classOKCore 4 k n s.toNat (termCode t) (formulaWord φ) (certNodes d) :=
      by simpa [classOKCore, toNat_le_one] using hd _ List.mem_cons_self
    have hclasses : ∀ j ∈ classReqCore 4 k n s.toNat (termCode t) (formulaWord φ), j ∈ classCodes :=
      by simpa [classReqCore, listAtD] using classCodes_complete hc
    rw [formulaWord_all, formulaWord_imp, formulaWord_guard]
    cases s with
    | false =>
      have hall := sign_zero.mp ht
      rw [realize_boundedAllNat] at hall
      push Not at hall
      obtain ⟨z, hz, hf⟩ := hall
      exact truth_step_of k P 4 n 0 (termCode t) (formulaWord φ) d x z 0 w hclass hclasses
        (by
          refine ⟨canonical_envCode w, ?_⟩
          simpa [evalNatTerm_code] using hz) (by simp)
        (by simpa [truthReqCore, listAtD, snocEnv_code] using ih rfl x (Fin.snoc w z) (sign_zero.mpr hf))
    | true =>
      have hall := sign_one.mp ht
      rw [realize_boundedAllNat] at hall
      refine truth_step_of k P 4 n 1 (termCode t) (formulaWord φ) d x 0 0 w hclass hclasses
        (by exact ⟨canonical_envCode w, by simp⟩) (by simp) ?_
      intro j hj
      simp only [truthReqCore, listAtD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, if_pos rfl, evalNatTerm_code] at hj
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hj
      rw [snocEnv_code]
      exact ih rfl x (Fin.snoc w z) (sign_one.mpr (hall z (Nat.le_of_lt_succ (List.mem_range.mp hz))))
  | @boundedEx s l n φ t hc ih =>
    intro hl x w ht
    subst l
    obtain ⟨d, hd⟩ := certNodes_cover [synTerm 1 n (termCode t)] (by simpa using grammarDerives_term t)
    have hclass : classOKCore 5 k n s.toNat (termCode t) (formulaWord φ) (certNodes d) :=
      by simpa [classOKCore, toNat_le_one] using hd _ List.mem_cons_self
    have hclasses : ∀ j ∈ classReqCore 5 k n s.toNat (termCode t) (formulaWord φ), j ∈ classCodes :=
      by simpa [classReqCore, listAtD] using classCodes_complete hc
    rw [formulaWord_ex, formulaWord_inf, formulaWord_guard]
    cases s with
    | false =>
      have hex := sign_zero.mp ht
      rw [realize_boundedExNat] at hex
      refine truth_step_of k P 5 n 0 (termCode t) (formulaWord φ) d x 0 0 w hclass hclasses
        (by exact ⟨canonical_envCode w, by simp⟩) (by simp) ?_
      intro j hj
      simp only [truthReqCore, listAtD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, if_pos rfl, evalNatTerm_code] at hj
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hj
      rw [snocEnv_code]
      exact ih rfl x (Fin.snoc w z)
        (sign_zero.mpr (fun hf => hex ⟨z, Nat.le_of_lt_succ (List.mem_range.mp hz), hf⟩))
    | true =>
      have hex := sign_one.mp ht
      rw [realize_boundedExNat] at hex
      obtain ⟨z, hz, hf⟩ := hex
      exact truth_step_of k P 5 n 1 (termCode t) (formulaWord φ) d x z 0 w hclass hclasses
        (by
          refine ⟨canonical_envCode w, ?_⟩
          simpa [evalNatTerm_code] using hz) (by simp)
        (by simpa [truthReqCore, listAtD, snocEnv_code] using ih rfl x (Fin.snoc w z) (sign_one.mpr hf))
  | @promote s l n φ hc _ =>
    intro hl x w ht
    subst k
    have hc' : ArithmeticalClass (1 - s.toNat == 1) ((l + 1) - 1) φ := by
      cases s <;> exact hc
    exact truth_step_of (l + 1) P 6 n s.toNat (formulaWord φ) 0 0 x 0 0 w
      (by simp [classOKCore, toNat_le_one])
      (by simpa [classReqCore, listAtD, ← toNat_opposite] using classCodes_complete hc)
      (by exact ⟨canonical_envCode w, by simp⟩)
      (fun _ => (hp φ x w (Nat.succ_pos _) (toNat_le_one _) hc').mpr ht)
      (by simp [truthReqCore, listAtD])
  | @all l n φ hc ih =>
    intro hl x w ht
    subst k
    have hall : ¬∀ z, φ.Realize (fun _ => x) (Fin.snoc w z) := sign_zero.mp ht
    push Not at hall
    obtain ⟨z, hz⟩ := hall
    rw [formulaWord_all]
    exact truth_step_of (l + 1) P 7 n 0 (formulaWord φ) 0 0 x z 0 w
      (by simp [classOKCore])
      (by simpa [classReqCore, listAtD] using classCodes_complete hc)
      (by exact ⟨canonical_envCode w, by simp⟩) (by simp)
      (by simpa [truthReqCore, listAtD, snocEnv_code] using ih rfl x (Fin.snoc w z) (sign_zero.mpr hz))
  | @ex l n φ hc ih =>
    intro hl x w ht
    subst k
    have hex : ∃ z, φ.Realize (fun _ => x) (Fin.snoc w z) := BoundedFormula.realize_ex.mp (sign_one.mp ht)
    obtain ⟨z, hz⟩ := hex
    rw [formulaWord_ex]
    exact truth_step_of (l + 1) P 8 n 1 (formulaWord φ) 0 0 x z 0 w
      (by simp [classOKCore])
      (by simpa [classReqCore, listAtD] using classCodes_complete hc)
      (by exact ⟨canonical_envCode w, by simp⟩) (by simp)
      (by simpa [truthReqCore, listAtD, snocEnv_code] using ih rfl x (Fin.snoc w z) (sign_one.mpr hz))

private def TruthSemantics (k : ℕ) (A : Set ℕ) : Prop :=
  ∀ {n s : ℕ} (φ : arith.BoundedFormula (Fin 1) n) (x : ℕ) (w : Fin n → ℕ),
    s ≤ 1 → ArithmeticalClass (s == 1) k φ →
      (truthKey n s (formulaWord φ) x (envCode w) ∈ A ↔ HasSignedTruth s φ x w)

private theorem truthLayer_semantics (k : ℕ) (P : Set ℕ)
    (hp : PromotionSemantics k P) : TruthSemantics k (truthLayer k P) := by
  intro n s φ x w hs hc
  refine ⟨fun h => truthImage_code.mp (truthLayer_sound hp h), ?_⟩
  intro ht
  interval_cases s
  · exact truthLayer_complete_aux k P hp (s := false) hc rfl x w ht
  · exact truthLayer_complete_aux k P hp (s := true) hc rfl x w ht

private theorem hierarchyTruth_semantics (k : ℕ) : TruthSemantics k (hierarchyTruth k) := by
  induction k with
  | zero =>
    exact truthLayer_semantics 0 ∅ (fun _ _ _ h => False.elim (Nat.not_lt_zero _ h))
  | succ k ih =>
    cases k with
    | zero =>
      refine truthLayer_semantics 1 (hierarchyTruth 0) ?_
      intro n s φ x w _ hs hc
      simp only [if_pos rfl]
      apply ih φ x w hs
      have h' := class_zero_flip_aux hc rfl
      interval_cases s <;> exact h'
    | succ k =>
      refine truthLayer_semantics (k + 2) (hierarchyTruth (k + 1))ᶜ ?_
      intro n s φ x w _ hs hc
      simp only [if_neg (show k + 2 ≠ 1 by omega), Set.mem_compl_iff]
      rw [ih φ x w (Nat.sub_le 1 s) (by simpa using hc)]
      exact negate_signedTruth hs

private theorem uniform_sigma_four_truth :
    ∃ S : Set ℕ, SetComputablyEnumerableRelativeTo S (zeroJump 3) ∧
      ∀ (σ : arith.Formula (Fin 1)) (n : ℕ), ArithmeticalClass true 4 σ →
        (Nat.pair (unaryCode σ) n ∈ S ↔ σ.Realize (fun _ => n)) := by
  apply exists_uniform_truth_of_hierarchy
  intro σ x hσ
  exact (hierarchyTruth_semantics 4 (s := 1) σ x Fin.elim0 (by decide) hσ).trans sign_one

end

private theorem uniform_independence :
    ∃ C : Set ℕ, SetTuringReducible C (zeroJump 4) ∧
      ∀ (σ : arith.Formula (Fin 1)) (T : arith.Theory) (y : ℕ),
        ArithmeticalClass true 4 σ → DefinesAxioms σ T →
        (Nat.pair (unaryCode σ) y ∈ C ↔
          ∃ φ : arith.Sentence, sentenceCode φ = y ∧ Independent T φ) := by
  obtain ⟨S, hS, htruth⟩ := uniform_sigma_four_truth
  exact uniform_independence_of_truth S validCodes hS (ce_validCodes (zeroJump 3))
    htruth validCodes_iff

private theorem omega_incomplete (σ : arith.Formula (Fin 1)) (T : arith.Theory)
    (hd : DefinesAxioms σ T)
    (hq : ∀ ax ∈ robinson, T ⊨ᵇ ax) (ho : OmegaConsistent T) :
    ∃ φ : arith.Sentence, Independent T φ := by
  classical
  by_contra hn
  have hc (φ : arith.Sentence) : T ⊨ᵇ φ ∨ T ⊨ᵇ φ.not := by
    by_contra h
    push_neg at h
    exact hn ⟨φ, h⟩
  have hV : ArithmeticSet validCodes :=
    ap_ce (arithmetic_zeroJump 0) (ce_validCodes (zeroJump 0))
  have hp : Primrec (fun n : ℕ => instCode n.unpair.1 n.unpair.2) :=
    primrec_instCode.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  have ht : ArithmeticPredicate (fun v : Fin 2 → ℕ => codedEntails σ validCodes (instCode (v 0) (v 1))) := by
    refine ap_iff (ap_pair_let (.var 0) (.var 1)
      (ap_primrec_let hp (.var none) (arithmetic_codedEntails σ hV (.var none)))) ?_
    intro v
    simp only [Language.Term.realize_var, Option.elim_none, Nat.unpair_pair, Set.mem_setOf_eq]
  obtain ⟨θ, hθ⟩ := ht
  apply not_definable_unary_truth openCode
  refine ⟨θ, fun φ n => ?_⟩
  refine (hθ ![openCode φ, n]).trans ?_
  change codedEntails σ validCodes (instCode (openCode φ) n) ↔ _
  rw [instCode_sentence, codedEntails_iff hd validCodes_iff, entails_standard_of_complete hq hc ho,
    realize_instanceSentence]


end OMA.Mo239464
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239464.main) := by
  intro h
  obtain ⟨C, hC, hI⟩ := OMA.Mo239464.uniform_independence
  let f := OMA.Mo239464.chooseLeast C
  have hf : FindsIndependent f := by
    intro σ T hσ hd hq ho
    obtain ⟨φ, hφ⟩ := OMA.Mo239464.omega_incomplete σ T hd hq ho
    have hex : ∃ y, Nat.pair (unaryCode σ) y ∈ C :=
      ⟨sentenceCode φ, (hI σ T _ hσ hd).mpr ⟨φ, rfl, hφ⟩⟩
    classical
    have hmin : (Nat.find hex) ∈ f (unaryCode σ) := by
      exact OMA.Mo239464.mem_chooseLeast.mpr
        ⟨Nat.find_spec hex, fun _ hz => Nat.find_min hex hz⟩
    obtain ⟨ψ, e, hψ⟩ := (hI σ T _ hσ hd).mp (Nat.find_spec hex)
    exact ⟨ψ, hψ, e ▸ hmin⟩
  have hle : SetTuringReducible (graph f) (zeroJump 4) := OMA.Mo239464.graph_chooseLeast hC
  exact OMA.Mo239464.jump_strict (zeroJump 4)
    (TuringReducible.trans (h f hf (OMA.Mo239464.ce_of_reducible hle)) hle)
