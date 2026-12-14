import OMAReductions.R_opg_three_4_flows_conjecture_R2

/-!
# Parallel-edge and triangle contractions for three 4-flows

Credit: @ordinarybob. Any imbalance has a two-label representation in the 27 allowed vectors.
A bundle of parallel edges can therefore be contracted while preserving the three-flow certificate.
A triangle absorbs all balanced triples of imbalances, by an exact 125-case proof. The analogous universal assertion fails for a four-cycle.
The two remaining cases are Jaeger's classical four-edge-connected case and triangle-free simple graphs on
at least seven vertices with a vertex of degree at most three. Every adjacent pair has degree sum at least seven.
-/

namespace SolverBFlow
open OMA.S_opg_three_4_flows_conjecture
private abbrev K := ZMod 2 × ZMod 2
private abbrev Q := Fin 3 → K
private def allowed (x : Q) : Prop := ∃ j : Fin 3, ∀ i, x i = 0 ↔ j = i
private instance (x : Q) : Decidable (allowed x) := inferInstanceAs (Decidable (∃ j : Fin 3, ∀ i, x i = 0 ↔ j = i))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem two_codes : ∀ x : Q, ∃ a : Q, allowed a ∧ allowed (x-a) := by decide +kernel

theorem fill_bundle {G α : Type*} [AddCommGroup G] [DecidableEq α] (good : G → Prop)
    (pair : ∀ x : G, ∃ a : G, good a ∧ good (x-a)) (s : Finset α)
    {e f : α} (he : e ∈ s) (hf : f ∈ s) (hne : e ≠ f) (b : G) :
    ∃ g : α → G, (∀ x ∈ s, good (g x)) ∧ ∑ x ∈ s, g x = b := by
  obtain ⟨c,hc,_⟩ := pair 0
  let R := (s.erase e).erase f
  let t := ∑ _x ∈ R, c
  obtain ⟨a,ha,hd⟩ := pair (b-t)
  let g (x : α) := if x=e then a else if x=f then b-t-a else c
  refine ⟨g,fun x _ => ?_,?_⟩
  · dsimp [g]; split <;> rename_i H
    · exact ha
    · split <;> assumption
  · have hfe : f ∈ s.erase e := Finset.mem_erase.mpr ⟨hne.symm,hf⟩
    have rest : ∑ x ∈ R, g x = t := by
      apply Finset.sum_congr rfl
      intro x hx
      have h := Finset.mem_erase.mp hx
      have h' := Finset.mem_erase.mp h.2
      simp [g,h.1,h'.1]
    have h₁ := Finset.sum_erase_add s g he
    have h₂ := Finset.sum_erase_add (s.erase e) g hfe
    have ge : g e=a := by simp [g]
    have gf : g f=b-t-a := by simp [g,hne.symm]
    change (∑ x ∈ R, g x) + g f = _ at h₂
    rw [rest,gf] at h₂
    rw [ge,←h₂] at h₁
    rw [←h₁]; abel

theorem two_klein : ∀ x : K, ∃ a : K, a≠0 ∧ x-a≠0 := by decide +kernel
end SolverBFlow


namespace SolverBFlow
variable {V E G : Type*} [DecidableEq V] [Fintype E] [AddCommGroup G]
private def hit (v : V) (p : V × V) (x : G) := if v=p.1 ∨ v=p.2 then x else 0
private def net (d : E → V × V) (g : E → G) (v : V) := ∑ e, hit v (d e) (g e)
private def bundle (u w : V) (p : V × V) : Prop := (p.1=u ∧ p.2=w) ∨ (p.1=w ∧ p.2=u)
private instance (u w : V) (p : V × V) : Decidable (bundle u w p) := inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))
private def proj (u w : V) (v : V) := if v=w then u else v
private def mergeEnds (u w : V) (d : E → V × V) (e : E) := (proj u w (d e).1,proj u w (d e).2)
theorem hit_add (v : V) (p : V × V) (x y : G) : hit v p (x+y) = hit v p x + hit v p y := by
  simp only [hit]; split <;> simp_all
theorem net_add (d : E → V × V) (g h : E → G) (v : V) :
    net d (fun e => g e + h e) v = net d g v + net d h v := by simp [net,hit_add,Finset.sum_add_distrib]

theorem merged_net (d : E → V × V) {u w : V} (ne : u≠w) (diag : ∀ e, (d e).1 ≠ (d e).2)
    (g : E → G) (empty : ∀ e, bundle u w (d e) → g e=0) :
    net (mergeEnds u w d) g u = net d g u + net d g w := by
  rw [net,net,net,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rcases h : d e with ⟨a,b⟩
  have ab : a≠b := by simpa [h] using diag e
  have emp : (a=u ∧ b=w) ∨ (a=w ∧ b=u) → g e=0 := by simpa [h,bundle] using empty e
  simp only [mergeEnds,h,proj,hit]
  split_ifs <;> simp_all <;> grind

theorem outer_net (d : E → V × V) {u w v : V} (vu : v≠u) (vw : v≠w) (g : E → G) :
    net (mergeEnds u w d) g v = net d g v := by
  apply Finset.sum_congr rfl
  intro e _
  simp only [mergeEnds,hit,proj]
  split_ifs <;> simp_all <;> grind

theorem inner_net (d : E → V × V) (u w v : V) (h : E → G) :
    net d (fun e => if bundle u w (d e) then h e else 0) v =
      if v=u ∨ v=w then ∑ e ∈ Finset.univ.filter (fun e => bundle u w (d e)), h e else 0 := by
  rw [net,Finset.sum_filter]
  by_cases H : v=u ∨ v=w
  · rw [if_pos H]
    apply Finset.sum_congr rfl
    intro e _
    by_cases P : bundle u w (d e)
    · rcases P with P|P <;> simp [hit,bundle,P.1,P.2,H,or_comm]
    · simp [P,hit]
  · rw [if_neg H]
    apply Finset.sum_eq_zero
    intro e _
    by_cases P : bundle u w (d e)
    · rcases P with P|P <;> simp [hit,bundle,P.1,P.2,H,or_comm]
    · simp [hit,P]

theorem extend_parallel [DecidableEq E] (d : E → V × V) {u w : V} (ne : u≠w)
    (diag : ∀ e, (d e).1≠(d e).2) {e f : E} (ef : e≠f)
    (he : bundle u w (d e)) (hf : bundle u w (d f))
    (good : G → Prop) (pair : ∀ x : G, ∃ a : G, good a ∧ good (x-a))
    (twice : ∀ x : G, x+x=0)
    (g : E → G) (zero : ∀ j, bundle u w (d j) → g j=0)
    (outside : ∀ j, ¬bundle u w (d j) → good (g j))
    (bal : ∀ v, net (mergeEnds u w d) g v=0) :
    ∃ h : E → G, (∀ j, good (h j)) ∧ (∀ v, net d h v=0) ∧
      ∀ j, ¬bundle u w (d j) → h j=g j := by
  classical
  let B := Finset.univ.filter (fun j => bundle u w (d j))
  have mem (j) : j ∈ B ↔ bundle u w (d j) := by simp [B]
  obtain ⟨h,hgood,hs⟩ := fill_bundle good pair B ((mem _).mpr he) ((mem _).mpr hf) ef (-net d g u)
  let rep (j : E) := if bundle u w (d j) then h j else 0
  refine ⟨fun j => g j+rep j,fun j => ?_,fun v => ?_,fun j hj => by simp [rep,hj]⟩
  · by_cases P : bundle u w (d j)
    · simpa [rep,P,zero j P] using hgood j ((mem j).mpr P)
    · simpa [rep,P] using outside j P
  · rw [net_add,show net d rep v = _ from inner_net d u w v h]
    change net d g v + (if v=u ∨ v=w then ∑ j ∈ B, h j else 0)=0
    rw [hs]
    rcases eq_or_ne v u with rfl|hu
    · simp
    rcases eq_or_ne v w with heq|hw
    · subst v
      simp only [eq_self,or_true,if_true]
      have H := bal u
      rw [merged_net d ne diag g zero] at H
      have L := twice (net d g u)
      have eq : net d g w = net d g u := add_left_cancel (H.trans L.symm)
      simp [eq]
    · simpa [hu,hw,outer_net d hu hw] using bal v
end SolverBFlow


namespace SolverBFlowGraph
open OMA.S_opg_three_4_flows_conjecture
variable {V E : Type} [DecidableEq V]
private def drop (u w : V) (uw : u≠w) (a : V) : {x : V // x≠w} :=
  if h : a=w then ⟨u,uw⟩ else ⟨a,h⟩
private def samePair (u w : V) (p : V × V) : Prop := (p.1=u ∧ p.2=w) ∨ (p.1=w ∧ p.2=u)
private instance (u w : V) (p : V × V) : Decidable (samePair u w p) := inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))
private abbrev Rest (d : E → V × V) (u w : V) := {e : E // ¬samePair u w (d e)}
private def cap (d : E → V × V) (u w : V) (uw : u≠w) (e : Rest d u w) :=
    (drop u w uw (d e).1,drop u w uw (d e).2)
private def sym {X Y : Type} (d : Y → X × X) (e : Y) := s((d e).1,(d e).2)
@[simp] theorem drop_existing (u w : V) (uw : u≠w) (x : {v : V // v≠w}) :
    drop u w uw x.val=x := by simp [drop,x.property]
theorem drop_eq {u w a b : V} (uw : u≠w) (ab : a≠b) :
    drop u w uw a=drop u w uw b ↔ samePair u w (a,b) := by
  simp only [drop,samePair]; split_ifs <;> simp_all <;> grind
theorem cap_loop (d : E → V × V) {u w : V} (uw : u≠w) (h : ∀ e, (d e).1≠(d e).2) :
    ∀ j : Rest d u w, (cap d u w uw j).1≠(cap d u w uw j).2 := by
  intro j eq
  exact j.property ((drop_eq uw (h j.val)).mp eq)

theorem cap_bridge (d : E → V × V) {u w : V} (uw : u≠w) (h : Bridgeless (sym d)) :
    Bridgeless (sym (cap d u w uw)) := by
  intro j x y hj
  let p := drop u w uw
  have path (a b : V) (hp : sym d j.val = s(a,b)) :
      Relation.ReflTransGen (fun x' y' => ∃ k : Rest d u w, k≠j ∧ sym (cap d u w uw) k=s(x',y')) (p a) (p b) := by
    have H := h j.val a b hp
    clear hp
    induction H with
    | refl => exact .refl
    | @tail a' b' _ edge ih =>
      obtain ⟨k,kj,hk⟩ := edge
      by_cases inner : samePair u w (d k)
      · have eq : p a'=p b' := by
          rcases Sym2.eq_iff.mp hk with ⟨za,zb⟩|⟨za,zb⟩ <;> rcases inner with ⟨va,vb⟩|⟨va,vb⟩ <;> apply Subtype.ext <;>
            simp only [p,drop] <;> split_ifs <;> grind
        rw [←eq]
        exact ih
      · exact ih.tail ⟨⟨k,inner⟩,fun e => kj (congrArg Subtype.val e),congrArg (Sym2.map p) hk⟩
  rcases Sym2.eq_iff.mp hj with eq|eq
  · obtain ⟨rfl,rfl⟩ := eq; exact path _ _ rfl
  · obtain ⟨rfl,rfl⟩ := eq; exact path _ _ (Sym2.eq_swap ..)

private def cut5 {V E : Type} [Fintype V] [Fintype E] (d : E → V × V) : Prop :=
    ∀ s : V → Bool, 2 ≤ Fintype.card {v // s v = true} → 2 ≤ Fintype.card {v // s v=false} →
      5 ≤ (Finset.univ.filter (fun e : E => s (d e).1 ≠ s (d e).2)).card
theorem cap_cut [Fintype V] [Fintype E] (d : E → V × V) {u w : V} (uw : u≠w) (H : cut5 d) :
    cut5 (cap d u w uw) := by
  classical
  intro s ht hf
  let S : V → Bool := s ∘ drop u w uw
  have counts (b : Bool) : Fintype.card {v // s v=b} ≤ Fintype.card {v // S v=b} := by
    apply Fintype.card_le_of_injective (fun x => ⟨x.val.val,by simpa [S] using x.property⟩)
    intro x y eq
    exact Subtype.ext (Subtype.ext (congrArg (fun z : {v // S v=b} => z.val) eq))
  have bound := H S (ht.trans (counts true)) (hf.trans (counts false))
  apply bound.trans
  rw [←Fintype.card_subtype,←Fintype.card_subtype]
  apply Fintype.card_le_of_injective (fun e => ⟨⟨e.val,by
    intro inner
    rcases inner with I|I <;> apply e.property <;> simp [S,drop,I.1,I.2,uw]⟩,e.property⟩)
  intro a b eq
  exact Subtype.ext (congrArg (fun z => z.val.val) eq)
end SolverBFlowGraph


namespace SolverBFlow
open SolverBFlowGraph OMA.S_opg_three_4_flows_conjecture
-- The coordinate correspondence follows the parent reduction by @deepqntm (see its quad_eq_partition lemma).
theorem quad_eq_partition {V E : Type} [DecidableEq V] [Fintype E] (ends : E → Sym2 V) :
    (∃ f : E → Q, (∀ e, allowed (f e)) ∧
      ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), f e = 0) ↔
    (∃ A : E → Fin 3, ∀ i, HasNZ4Flow ends {e | A e ≠ i}) := by
  classical
  constructor
  · rintro ⟨f, hf, hsum⟩
    choose A hA using fun e => (show ∃ j, ∀ i, f e i = 0 ↔ j=i from hf e)
    refine ⟨A, fun i => ⟨fun e => f e i, ?_, ?_⟩⟩
    · exact fun e he hz => he ((hA e i).mp hz)
    · intro v
      have h : (∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), f e i) = 0 := by
        simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun (hsum v) i
      convert h using 1
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : A e = i
      · simp [he, (hA e i).mpr he]
      · simp [he]
  · rintro ⟨A, hA⟩
    choose f hn hf using hA
    let g (e : E) : Q := fun i => if e ∈ {e | A e ≠ i} then f i e else 0
    refine ⟨g, ?_, ?_⟩
    · intro e
      refine ⟨A e, fun i => ?_⟩
      by_cases he : A e = i
      · simp [g, he]
      · simp [g, he, hn i e he]
    · intro v
      funext i
      simp only [Finset.sum_apply, Pi.zero_apply]
      convert hf i v using 1
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : A e = i <;> simp [g, he]
private def Three {V E : Type} [DecidableEq V] [Fintype E] (d : E → V × V) :=
  ∃ A : E → Fin 3, ∀ i, HasNZ4Flow (sym d) {e | A e ≠ i}
theorem net_eq_sum {V E : Type} {G : Type*} [DecidableEq V] [Fintype E] [AddCommGroup G]
    (d : E → V × V) (g : E → G) (v : V) :
    net d g v = ∑ e ∈ Finset.univ.filter (fun e => v ∈ sym d e), g e := by
  rw [Finset.sum_filter]; simp [hit,net,sym,Sym2.mem_iff]
theorem three_iff {V E : Type} [DecidableEq V] [Fintype E] (d : E → V × V) :
    Three d ↔ ∃ g : E → Q, (∀ e,allowed (g e)) ∧ ∀ v,net d g v=0 := by
  simpa only [Three,net_eq_sum] using (quad_eq_partition (sym d)).symm

@[simp] theorem drop_val {V : Type} [DecidableEq V] (u w : V) (uw : u≠w) (x : V) :
    (drop u w uw x).val = proj u w x := by by_cases H : x=w <;> simp [drop,proj,H]
theorem cap_pull {V E : Type} [Fintype E] [DecidableEq V] (d : E → V × V) {u w : V} (uw : u≠w)
    (F : Rest d u w → Q) (bal : ∀ v,net (cap d u w uw) F v=0) :
    let g (e : E) := if h : ¬samePair u w (d e) then F ⟨e,h⟩ else 0
    ∀ v, net (mergeEnds u w d) g v=0 := by
  intro g v
  let term (e : E) := hit v (mergeEnds u w d e) (g e)
  have eq := Fintype.sum_subtype_add_sum_subtype (fun e => ¬samePair u w (d e)) term
  have Z : (∑ j : {e : E // ¬¬samePair u w (d e)}, term j.val)=0 := by
    apply Finset.sum_eq_zero; intro j _
    simp [term,g,j.property,hit]
  rw [Z,add_zero] at eq
  change ∑ e,term e=0
  rw [←eq]
  by_cases vw : v=w
  · subst v
    apply Finset.sum_eq_zero
    intro j _
    have P (x : V) : w≠proj u w x := by
      by_cases hx : x=w
      · simpa [proj,hx] using uw.symm
      · simpa [proj,hx] using (Ne.symm hx)
    simp [term,mergeEnds,hit,P]
  · have H := bal ⟨v,vw⟩
    rw [←H]
    apply Finset.sum_congr rfl
    intro j _
    simp [term,g,j.property,net,mergeEnds,cap,hit,Subtype.ext_iff]
theorem collapse_three {V E : Type} [DecidableEq V] [Fintype E] (d : E → V × V)
    {u w : V} (uw : u≠w) (diag : ∀ e, (d e).1≠(d e).2) {e f : E} (ef : e≠f)
    (he : samePair u w (d e)) (hf : samePair u w (d f)) (H : Three (cap d u w uw)) : Three d := by
  classical
  obtain ⟨F,Fg,Fb⟩ := (three_iff _).mp H
  let g (j : E) := if h : ¬samePair u w (d j) then F ⟨j,h⟩ else 0
  have Z (j : E) (hj : bundle u w (d j)) : g j=0 := by
    have P : samePair u w (d j) := hj
    simp [g,P]
  have G (j : E) (hj : ¬bundle u w (d j)) : allowed (g j) := by
    have P : ¬samePair u w (d j) := hj
    simpa [g,P] using Fg ⟨j,P⟩
  have twice : ∀ x : Q, x+x=0 := by decide +kernel
  obtain ⟨h,hg,hb,_⟩ := extend_parallel d uw diag ef he hf allowed two_codes twice g Z G (cap_pull d uw F Fb)
  exact (three_iff d).mpr ⟨h,hg,hb⟩
end SolverBFlow


namespace SolverBFlowGraph
variable {V E : Type} [DecidableEq V] [Fintype E]
private def degree (d : E → V × V) (v : V) := (Finset.univ.filter (fun e => v=(d e).1 ∨ v=(d e).2)).card
private def crossing (d : E → V × V) (s : V → Bool) := (Finset.univ.filter (fun e => s (d e).1 ≠ s (d e).2)).card
private def FourCut (d : E → V × V) := ∀ s : V → Bool, (∃ a,s a=true) → (∃ b,s b=false) → 4≤crossing d s
theorem singleton_cut (d : E → V × V) (diag : ∀ e,(d e).1≠(d e).2) (s : V → Bool) (b : Bool)
    (u : V) (only : ∀ x, s x=b ↔ x=u) : crossing d s=degree d u := by
  unfold crossing degree
  congr 1
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have A := only (d e).1
  have B := only (d e).2
  have N := diag e
  cases b <;> cases h₁ : s (d e).1 <;> cases h₂ : s (d e).2 <;> simp_all <;> grind
theorem singleton_character [Fintype V] (s : V → Bool) (b : Bool) (ne : ∃ v,s v=b)
    (h : Fintype.card {v // s v=b} ≤ 1) : ∃ u : V, ∀ x, s x=b ↔ x=u := by
  obtain ⟨u,hu⟩ := ne
  haveI := Fintype.card_le_one_iff_subsingleton.mp h
  refine ⟨u,fun x => ⟨fun hx => ?_,fun eq => eq ▸ hu⟩⟩
  exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : {v // s v=b}) ⟨u,hu⟩)
theorem min_four [Fintype V] (d : E → V × V) (diag : ∀ e,(d e).1≠(d e).2)
    (cut : cut5 d) (high : ∀ u,4≤degree d u) : FourCut d := by
  intro s ht hf
  by_cases T : 2≤Fintype.card {v // s v=true}
  · by_cases F : 2≤Fintype.card {v // s v=false}
    · exact le_trans (by decide : 4≤5) (cut s T F)
    · obtain ⟨u,Hu⟩ := singleton_character s false hf (by omega)
      rw [singleton_cut d diag s false u Hu]; exact high u
  · obtain ⟨u,Hu⟩ := singleton_character s true ht (by omega)
    rw [singleton_cut d diag s true u Hu]; exact high u

theorem degree_cut_identity (d : E → V × V) (diag : ∀ e,(d e).1≠(d e).2)
    {u w : V} (uw : u≠w) :
    crossing d (fun v => decide (v=u ∨ v=w)) + 2*(Finset.univ.filter (fun e => samePair u w (d e))).card =
      degree d u + degree d w := by
  simp only [crossing,degree,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have N := diag e
  simp only [samePair]
  split_ifs <;> simp_all <;> grind

theorem adjacent_degree [Fintype V] (d : E → V × V) (diag : ∀ e,(d e).1≠(d e).2)
    (cut : cut5 d) (card : 4≤Fintype.card V) (e : E) : 7≤degree d (d e).1 + degree d (d e).2 := by
  classical
  let u := (d e).1
  let w := (d e).2
  have uw : u≠w := diag e
  let s (v : V) := decide (v=u ∨ v=w)
  have T : Fintype.card {v // s v=true}=2 := by
    rw [Fintype.card_subtype]
    have eq : Finset.univ.filter (fun v => s v=true) = {u,w} := by ext v; simp [s]
    rw [eq]; simp [uw]
  have F : 2≤Fintype.card {v // s v=false} := by
    have C := Fintype.card_subtype_compl (fun v => s v=true)
    simp only [Bool.not_eq_true] at C
    omega
  have C : 5≤crossing d s := cut s (by omega) F
  have pos : 0 < (Finset.univ.filter (fun j => samePair u w (d j))).card :=
    Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨rfl,rfl⟩⟩⟩
  have I := degree_cut_identity d diag uw
  change crossing d s + 2*_ = degree d u + degree d w at I
  change 7≤degree d u + degree d w
  omega
end SolverBFlowGraph


namespace SolverBFlowGraph
open OMA.S_opg_three_4_flows_conjecture
variable {V E : Type} [DecidableEq V] [Fintype E]
theorem no_single_incident (d : E → V × V) (diag : ∀ e, (d e).1≠(d e).2) (bridge : Bridgeless (sym d))
    (v : V) : (Finset.univ.filter (fun e => v=(d e).1 ∨ v=(d e).2)).card ≠ 1 := by
  classical
  intro one
  obtain ⟨j,J⟩ := Finset.card_eq_one.mp one
  have atV (e : E) : v=(d e).1 ∨ v=(d e).2 ↔ e=j := by
    have H := Finset.ext_iff.mp J e
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using H
  have connected (w : V) (hw : sym d j = s(v,w)) : w=v := by
    have H := bridge j v w hw
    clear hw
    induction H with
    | refl => rfl
    | @tail a b _ edge ih =>
      obtain ⟨e,ej,eq⟩ := edge
      rcases Sym2.eq_iff.mp eq with ⟨h,_⟩|⟨_,h⟩
      · exact (ej ((atV e).mp (Or.inl (ih.symm.trans h.symm)))).elim
      · exact (ej ((atV e).mp (Or.inr (ih.symm.trans h.symm)))).elim
  rcases (atV j).mpr rfl with h|h
  · subst v; exact diag j (connected _ rfl).symm
  · subst v; exact diag j (connected _ (Sym2.eq_swap ..))

theorem small_degree [Fintype V] (d : E → V × V) (diag : ∀ e, (d e).1≠(d e).2)
    (simple : Function.Injective (sym d)) (small : Fintype.card V≤3) (v : V) :
    (Finset.univ.filter (fun e => v=(d e).1 ∨ v=(d e).2)).card ≤ 2 := by
  classical
  let I := {e : E // v=(d e).1 ∨ v=(d e).2}
  let other (e : I) := if v=(d e.val).1 then (d e.val).2 else (d e.val).1
  have O (e : I) : other e ≠ v := by
    have he := e.property
    have hd := diag e.val
    dsimp [other]; split <;> grind
  have rep (e : I) : sym d e.val = s(v,other e) := by
    by_cases h : v=(d e.val).1
    · simp [sym,other,h]
    · have H := e.property.resolve_left h
      change s((d e.val).1,(d e.val).2) = s(v,if v=(d e.val).1 then (d e.val).2 else (d e.val).1)
      rw [if_neg h]
      exact Sym2.eq_swap.trans (congrArg (fun z => s(z,(d e.val).1)) H.symm)
  let f (e : I) : {w : V // w≠v} := ⟨other e,O e⟩
  have inj : Function.Injective f := by
    intro a b ab
    have E : other a = other b := congrArg Subtype.val ab
    exact Subtype.ext (simple ((rep a).trans ((congrArg (fun x => s(v,x)) E).trans (rep b).symm)))
  have K := Fintype.card_le_of_injective f inj
  have L : Fintype.card {w : V // w≠v} < Fintype.card V := Fintype.card_subtype_lt (x:=v) (by simp)
  rw [←Fintype.card_subtype]
  change Fintype.card I≤2
  omega

theorem small_full [Fintype V] (d : E → V × V) (diag : ∀ e,(d e).1≠(d e).2)
    (bridge : Bridgeless (sym d)) (simple : Function.Injective (sym d)) (small : Fintype.card V≤3) :
    HasNZ4Flow (sym d) Set.univ := by
  classical
  let a : ZMod 2 × ZMod 2 := (1,0)
  refine ⟨fun _ => a,fun _ _ => (by decide : ((1,0):ZMod 2 × ZMod 2) ≠ 0),fun v => ?_⟩
  have H := small_degree d diag simple small v
  have X := no_single_incident d diag bridge v
  let A := Finset.univ.filter (fun e => v=(d e).1 ∨ v=(d e).2)
  have C : A.card=0 ∨ A.card=2 := by dsimp [A]; omega
  simp only [Set.mem_univ,if_true]
  simp only [Set.mem_univ,if_true,Finset.sum_const,sym,Sym2.mem_iff]
  change A.card • a=0
  rcases C with c|c <;> rw [c] <;> decide
end SolverBFlowGraph


namespace SolverBFlow
private def kind (x y : K) : Fin 5 := if x=0 then (if y=0 then 0 else 1) else if y=0 then 2 else if x=y then 3 else 4
private def tags : Fin 5 → Fin 3 → ℕ := ![![0,0,0],![0,0,1],![0,1,0],![0,1,1],![0,1,2]]
private def pattern (k : Fin 5) (s : Fin 4) (j : Fin 3) : Prop :=
    if h : s.val < 3 then tags k ⟨s.val,h⟩ = tags k j else False
private instance (k : Fin 5) (s : Fin 4) (j : Fin 3) : Decidable (pattern k s j) := by unfold pattern; split <;> infer_instance
private def selectors (k : Fin 3 → Fin 5) (i : Fin 3) : Fin 4 :=
  let a : Array ℕ := #[15,51,51,51,51,15,11,60,60,35,15,60,7,60,19,15,60,60,7,7,15,11,7,19,60,15,14,51,51,44,15,11,50,50,35,15,14,7,6,6,15,14,18,7,7,15,11,7,6,6,15,51,13,51,28,15,11,13,9,9,15,49,7,49,19,15,33,13,7,7,15,11,7,9,9,15,51,51,13,13,15,11,24,13,13,15,36,7,13,13,15,49,49,7,7,15,11,7,13,13,15,14,13,28,51,15,11,13,9,9,15,14,7,6,6,15,14,13,7,7,15,11,7,6,6]
  Fin.ofNat 4 (a[(k 0).val*25+(k 1).val*5+(k 2).val]! / 4^i.val)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem cover_table : ∀ (k : Fin 3 → Fin 5) (j : Fin 3),
    ∃ i : Fin 3, ∀ l : Fin 3, pattern (k l) (selectors k l) j ↔ i=l := by decide +kernel
theorem spare_exists : ∀ x y : K, ∃ c : K,c≠0 ∧ c≠x ∧ c≠y := by decide +kernel
private noncomputable def spare (x y : K) := Classical.choose (spare_exists x y)
private def row (x y : K) : Fin 3 → K := ![0,x,y]
private noncomputable def pick (x y : K) (s : Fin 4) : K :=
    if h : s.val < 3 then row x y ⟨s.val,h⟩ else spare x y
theorem tags_correct : ∀ x y : K, ∀ i j : Fin 3,
    (row x y i = row x y j ↔ tags (kind x y) i = tags (kind x y) j) := by decide +kernel
theorem pick_correct (x y : K) (s : Fin 4) (j : Fin 3) :
    pick x y s = row x y j ↔ pattern (kind x y) s j := by
  unfold pick pattern
  split <;> rename_i h
  · exact tags_correct x y _ j
  · have H := Classical.choose_spec (spare_exists x y)
    change spare x y≠0 ∧ spare x y≠x ∧ spare x y≠y at H
    fin_cases j <;> simp [row,H.1,H.2.1,H.2.2]

theorem duplicate_K : ∀ x : K,x+x=0 := by decide +kernel
theorem duplicate_Q : ∀ x : Q,x+x=0 := by decide +kernel
theorem klein_zero : ∀ a b : K,a+b=0 ↔ a=b := by decide +kernel
theorem triangle_codes (x y : Q) : ∃ z : Q, allowed z ∧ allowed (z+x) ∧ allowed (z+y) := by
  let k (i : Fin 3) := kind (x i) (y i)
  let z (i : Fin 3) := pick (x i) (y i) (selectors k i)
  have cover (j : Fin 3) : ∃ i : Fin 3, ∀ l : Fin 3, z l = row (x l) (y l) j ↔ i=l := by
    obtain ⟨i,H⟩ := cover_table k j
    exact ⟨i,fun l => (pick_correct _ _ _ _).trans (H l)⟩
  refine ⟨z,?_,?_,?_⟩
  · simpa only [allowed,row,Matrix.cons_val_zero] using cover 0
  · obtain ⟨i,H⟩ := cover 1
    exact ⟨i,fun l => (klein_zero _ _).trans (H l)⟩
  · obtain ⟨i,H⟩ := cover 2
    exact ⟨i,fun l => (klein_zero _ _).trans (H l)⟩
private def inFirst (v : K) : Q := ![v,0,0]
theorem square_obstruction : ¬∃ z : Q, ∀ v : K, allowed (z + inFirst v) := by decide +kernel
theorem triangle_balance (x y z : Q) (total : x+y+z=0) :
    ∃ a b c : Q, allowed a ∧ allowed b ∧ allowed c ∧ x+a+c=0 ∧ y+a+b=0 ∧ z+b+c=0 := by
  obtain ⟨a,ha,hc,hb⟩ := triangle_codes x y
  refine ⟨a,a+y,a+x,ha,hb,hc,?_,?_,?_⟩
  · calc x+a+(a+x) = (x+x)+(a+a) := by abel
         _ = 0 := by simp [duplicate_Q]
  · calc y+a+(a+y) = (y+y)+(a+a) := by abel
         _ = 0 := by simp [duplicate_Q]
  · calc z+(a+y)+(a+x) = (x+y+z)+(a+a) := by abel
         _ = 0 := by simp [total,duplicate_Q]
end SolverBFlow


namespace SolverBFlow
variable {V E : Type} [DecidableEq V] [Fintype E]
theorem twiceQ : ∀ x : Q,x+x=0 := by decide +kernel
private def spike [DecidableEq E] (j : E) (a : Q) (e : E) : Q := if e=j then a else 0
theorem net_spike [DecidableEq E] (d : E → V × V) (v : V) (j : E) (a : Q) :
    net d (spike j a) v=hit v (d j) a := by
  unfold net
  rw [Finset.sum_eq_single j]
  · simp [spike]
  · intro b _ h; simp [spike,h,hit]
  · simp
theorem hit_pair (v u w : V) (p : V × V) (h : bundle u w p) (a : Q) :
    hit v p a=if v=u ∨ v=w then a else 0 := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [hit,h₁,h₂,or_comm]
theorem sum_net_zero [Fintype V] (d : E → V × V) (diag : ∀ e,(d e).1≠(d e).2) (f : E → Q) :
    ∑ v,net d f v=0 := by
  unfold net
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  have eq (v : V) : hit v (d e) (f e) = (if v=(d e).1 then f e else 0)+(if v=(d e).2 then f e else 0) := by
    unfold hit
    split_ifs <;> simp_all [diag] <;> grind [diag e]
  simp_rw [eq]
  simp [Finset.sum_add_distrib,twiceQ]
theorem sum_three [Fintype V] (r : V → Q) {u w z : V} (uw : u≠w) (uz : u≠z) (wz : w≠z)
    (Z : ∀ v,v≠u → v≠w → v≠z → r v=0) : ∑ v,r v = r u+r w+r z := by
  calc
    _ = ∑ v, ((if v=u then r u else 0)+(if v=w then r w else 0)+(if v=z then r z else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> simp_all
    _ = _ := by simp [Finset.sum_add_distrib]

theorem triangle_local [Fintype V] [DecidableEq E] (d : E → V × V) (diag : ∀ e,(d e).1≠(d e).2)
    {u w z : V} (uw : u≠w) (uz : u≠z) (wz : w≠z) {i j k : E} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hi : bundle u w (d i)) (hj : bundle w z (d j)) (hk : bundle u z (d k))
    (g : E → Q) (gi : g i=0) (gj : g j=0) (gk : g k=0)
    (go : ∀ e,e≠i → e≠j → e≠k → allowed (g e))
    (far : ∀ v,v≠u → v≠w → v≠z → net d g v=0)
    (T : ∀ x y z : Q, x+y+z=0 → ∃ a b c : Q,allowed a ∧ allowed b ∧ allowed c ∧ x+a+c=0 ∧ y+a+b=0 ∧ z+b+c=0) :
    ∃ h : E → Q,(∀ e,allowed (h e)) ∧ (∀ v,net d h v=0) ∧ ∀ e,e≠i → e≠j → e≠k → h e=g e := by
  have S := sum_net_zero d diag g
  rw [sum_three (net d g) uw uz wz far] at S
  obtain ⟨a,b,c,ha,hb,hc,A,B,C⟩ := T _ _ _ S
  let h (e : E) := ((g e+spike i a e)+spike j b e)+spike k c e
  refine ⟨h,fun e => ?_,fun v => ?_,fun e h₁ h₂ h₃ => by simp [h,spike,h₁,h₂,h₃]⟩
  · by_cases h₁ : e=i
    · subst e; simpa [h,spike,ij,ik,gi] using ha
    by_cases h₂ : e=j
    · subst e; simpa [h,spike,Ne.symm ij,jk,gj] using hb
    by_cases h₃ : e=k
    · subst e; simpa [h,spike,Ne.symm ik,Ne.symm jk,gk] using hc
    simpa [h,spike,h₁,h₂,h₃] using go e h₁ h₂ h₃
  · dsimp only [h]
    rw [net_add,net_add,net_add,net_spike,net_spike,net_spike,hit_pair _ _ _ _ hi,hit_pair _ _ _ _ hj,hit_pair _ _ _ _ hk]
    by_cases U : v=u
    · subst v; simpa [uw,uz] using A
    by_cases W : v=w
    · subst v; simpa [Ne.symm uw,wz] using B
    by_cases Z : v=z
    · subst v; simpa [Ne.symm uz,Ne.symm wz] using C
    simp [U,W,Z,far v U W Z]
end SolverBFlow


namespace SolverBFlow
open SolverBFlowGraph OMA.S_opg_three_4_flows_conjecture
theorem pair_sym {V E : Type} (d : E → V × V) (u w : V) (e : E) (he : samePair u w (d e)) :
    sym d e = s(u,w) := by
  rcases he with ⟨a,b⟩|⟨a,b⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨a,b⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨a,b⟩)
private def Triangle {V E : Type} (d : E → V × V) := ∃ u w z : V, ∃ i j k : E,
    u≠w ∧ u≠z ∧ w≠z ∧ i≠j ∧ i≠k ∧ j≠k ∧ samePair u w (d i) ∧ samePair w z (d j) ∧ samePair u z (d k)
theorem triangle_contract {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (d : E → V × V)
    (simple : Function.Injective (sym d)) (diag : ∀ e,(d e).1≠(d e).2)
    {u w z : V} (uw : u≠w) (uz : u≠z) (wz : w≠z) {i j k : E}
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hi : samePair u w (d i)) (hj : samePair w z (d j)) (hk : samePair u z (d k))
    (H : Three (cap d u w uw)) : Three d := by
  classical
  obtain ⟨F,Fg,Fb⟩ := (three_iff _).mp H
  let base (e : E) := if h : ¬samePair u w (d e) then F ⟨e,h⟩ else 0
  let g (e : E) := if e=j ∨ e=k then 0 else base e
  have gi : g i=0 := by simp [g,base,ij,ik,hi]
  have gj : g j=0 := by simp [g]
  have gk : g k=0 := by simp [g]
  have good (e : E) (I : e≠i) (J : e≠j) (K : e≠k) : allowed (g e) := by
    have P : ¬samePair u w (d e) := fun Pe => I (simple ((pair_sym d u w e Pe).trans (pair_sym d u w i hi).symm))
    simpa [g,base,J,K,P] using Fg ⟨e,P⟩
  have far (v : V) (U : v≠u) (W : v≠w) (Z : v≠z) : net d g v=0 := by
    have HB := cap_pull d uw F Fb v
    change net (mergeEnds u w d) base v=0 at HB
    rw [outer_net d U W] at HB
    rw [←HB]
    apply Finset.sum_congr rfl
    intro e _
    by_cases J : e=j
    · subst e
      rw [hit_pair _ _ _ _ hj,hit_pair _ _ _ _ hj]
      simp [W,Z]
    by_cases K : e=k
    · subst e
      rw [hit_pair _ _ _ _ hk,hit_pair _ _ _ _ hk]
      simp [U,Z]
    simp [g,J,K]
  obtain ⟨h,hg,hb,_⟩ := triangle_local d diag uw uz wz ij ik jk hi hj hk g gi gj gk good far triangle_balance
  exact (three_iff d).mpr ⟨h,hg,hb⟩
end SolverBFlow


namespace SolverBFlow
open SolverBFlowGraph OMA.S_opg_three_4_flows_conjecture
variable {V E : Type} [DecidableEq V] [Fintype E]
private abbrev Inc (d : E → V × V) (v : V) := {e : E // v=(d e).1 ∨ v=(d e).2}
private def otherEnd (d : E → V × V) (v : V) (e : Inc d v) := if v=(d e.val).1 then (d e.val).2 else (d e.val).1
theorem other_pair (d : E → V × V) (v : V) (e : Inc d v) : samePair v (otherEnd d v e) (d e.val) := by
  by_cases H : v=(d e.val).1
  · exact Or.inl ⟨H.symm,by simp [otherEnd,H]⟩
  · exact Or.inr ⟨by simp [otherEnd,H],(e.property.resolve_left H).symm⟩
theorem other_ne (d : E → V × V) (v : V) (e : Inc d v) (diag : ∀ e,(d e).1≠(d e).2) : v≠otherEnd d v e := by
  rcases other_pair d v e with ⟨a,b⟩|⟨a,b⟩ <;> grind [diag e.val]
theorem other_inj (d : E → V × V) (v : V) (simple : Function.Injective (sym d)) : Function.Injective (otherEnd d v) := by
  intro x y eq
  have A := pair_sym d _ _ _ (other_pair d v x)
  have B := pair_sym d _ _ _ (other_pair d v y)
  exact Subtype.ext (simple (A.trans ((congrArg (fun z => s(v,z)) eq).trans B.symm)))
theorem edges_separate (d : E → V × V) {i j : E} {a b c z : V} (A : samePair a b (d i)) (B : samePair c z (d j))
    (D : s(a,b)≠s(c,z)) : i≠j := by
  intro eq; subst j; exact D ((pair_sym d _ _ i A).symm.trans (pair_sym d _ _ i B))
theorem no_shared_neighbor (d : E → V × V) (diag : ∀ e,(d e).1≠(d e).2) (free : ¬Triangle d)
    {u w : V} {i : E} (uw : u≠w) (I : samePair u w (d i)) (a : Inc d u) (b : Inc d w) :
    otherEnd d u a ≠ otherEnd d w b := by
  intro eq
  let z := otherEnd d u a
  have uz : u≠z := other_ne d u a diag
  have wz : w≠z := by simpa only [z,eq] using other_ne d w b diag
  have A : samePair u z (d a.val) := other_pair d u a
  have B : samePair w z (d b.val) := by simpa only [z,eq] using other_pair d w b
  have ib : i≠b.val := edges_separate d I B (by simp only [ne_eq,Sym2.eq_iff]; grind)
  have ia : i≠a.val := edges_separate d I A (by simp only [ne_eq,Sym2.eq_iff]; grind)
  have ba : b.val≠a.val := edges_separate d B A (by simp only [ne_eq,Sym2.eq_iff]; grind)
  exact free ⟨u,w,z,i,b.val,a.val,uw,uz,wz,ib,ia,ba,I,B,A⟩

theorem degree_sum_le_vertices [Fintype V] (d : E → V × V) (simple : Function.Injective (sym d))
    (diag : ∀ e,(d e).1≠(d e).2) (free : ¬Triangle d) (i : E) :
    degree d (d i).1 + degree d (d i).2 ≤ Fintype.card V := by
  let u := (d i).1
  let w := (d i).2
  have I : samePair u w (d i) := Or.inl ⟨rfl,rfl⟩
  let map : Inc d u ⊕ Inc d w → V := Sum.elim (otherEnd d u) (otherEnd d w)
  have inj : Function.Injective map := by
    intro x y eq
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (other_inj d u simple eq)
      | inr b => exact (no_shared_neighbor d diag free (diag i) I a b eq).elim
    | inr a =>
      cases y with
      | inl b => exact (no_shared_neighbor d diag free (diag i) I b a eq.symm).elim
      | inr b => exact congrArg Sum.inr (other_inj d w simple eq)
  simpa only [Fintype.card_sum,Inc,Fintype.card_subtype,degree,u,w] using Fintype.card_le_of_injective map inj
theorem at_least_seven [Fintype V] (d : E → V × V) (simple : Function.Injective (sym d))
    (diag : ∀ e,(d e).1≠(d e).2) (free : ¬Triangle d) (cut : cut5 d) (bridge : Bridgeless (sym d))
    (no : ¬HasNZ4Flow (sym d) Set.univ) : 7≤Fintype.card V := by
  have card4 : 4≤Fintype.card V := by by_contra! h; exact no (small_full d diag bridge simple (by omega))
  by_cases ne : Nonempty E
  · obtain ⟨e⟩ := ne
    exact (adjacent_degree d diag cut card4 e).trans (degree_sum_le_vertices d simple diag free e)
  · haveI := not_nonempty_iff.mp ne
    exact (no ⟨fun _ => 0,fun e => isEmptyElim e,fun _ => by simp⟩).elim
end SolverBFlow


namespace SolverBFlowFinal
open SolverBFlowGraph SolverBFlow OMA.S_opg_three_4_flows_conjecture

/-- Jaeger's classical four-flow theorem, here needed only for simple graphs. -/
private def Dense : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (d : E → V × V),
    (∀ e,(d e).1≠(d e).2) → Function.Injective (sym d) → FourCut d → HasNZ4Flow (sym d) Set.univ

/-- The genuinely open case after contraction. A low-degree vertex is present, and adjacent degrees sum to at least seven. -/
private def Sparse : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (d : E → V × V),
    7≤Fintype.card V → ¬Triangle d → (∀ e,(d e).1≠(d e).2) → Function.Injective (sym d) →
    Bridgeless (sym d) → cut5 d → ¬HasNZ4Flow (sym d) Set.univ → (∃ v,degree d v≤3) →
    (∀ e,7≤degree d (d e).1+degree d (d e).2) → Three d

theorem of_full {V E : Type} [DecidableEq V] [Fintype E] (d : E → V × V) (H : HasNZ4Flow (sym d) Set.univ) : Three d := by
  refine ⟨fun _ => 0,fun i => ?_⟩
  by_cases hi : i=0
  · subst i
    exact ⟨fun _ => 0,by simp,by simp⟩
  · have heq : {e : E | (0:Fin 3)≠i}=Set.univ := by ext; simp [Ne.symm hi]
    simpa only [heq] using H

theorem induct_graph (dense : Dense) (sparse : Sparse) (n : ℕ) :
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (d : E → V × V),
      Fintype.card V=n → (∀ e,(d e).1≠(d e).2) → Bridgeless (sym d) → cut5 d → Three d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E _ _ _ d card loop bridge cut
    classical
    by_cases full : HasNZ4Flow (sym d) Set.univ
    · exact of_full d full
    by_cases simple : Function.Injective (sym d)
    · by_cases small : Fintype.card V≤3
      · exact (full (small_full d loop bridge simple small)).elim
      by_cases tri : Triangle d
      · obtain ⟨u,w,z,i,j,k,uw,uz,wz,ij,ik,jk,I,J,K⟩ := tri
        have lt : Fintype.card {x : V // x≠w}<n := by
          rw [←card]
          exact Fintype.card_subtype_lt (x:=w) (by simp)
        have C := ih _ lt {x : V // x≠w} (Rest d u w) (cap d u w uw) rfl (cap_loop d uw loop) (cap_bridge d uw bridge) (cap_cut d uw cut)
        exact triangle_contract d simple loop uw uz wz ij ik jk I J K C
      by_cases high : ∀ u,4≤degree d u
      · exact (full (dense V E d loop simple (min_four d loop cut high))).elim
      push_neg at high
      obtain ⟨v,hv⟩ := high
      have card4 : 4≤Fintype.card V := by omega
      exact sparse V E d (at_least_seven d simple loop tri cut bridge full) tri loop simple bridge cut full ⟨v,by omega⟩ (adjacent_degree d loop cut card4)
    · unfold Function.Injective at simple
      push_neg at simple
      obtain ⟨e,f,eq,ne⟩ := simple
      let u := (d e).1
      let w := (d e).2
      have uw : u≠w := loop e
      have be : samePair u w (d e) := Or.inl ⟨rfl,rfl⟩
      have bf : samePair u w (d f) := by
        rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
        · exact Or.inl ⟨a.symm,b.symm⟩
        · exact Or.inr ⟨b.symm,a.symm⟩
      have lt : Fintype.card {x : V // x≠w}<n := by
        rw [←card]
        exact Fintype.card_subtype_lt (x:=w) (by simp)
      have C := ih _ lt {x : V // x≠w} (Rest d u w) (cap d u w uw) rfl (cap_loop d uw loop) (cap_bridge d uw bridge) (cap_cut d uw cut)
      exact collapse_three d uw loop ne be bf C
end SolverBFlowFinal


namespace OMA.R_opg_three_4_flows_conjecture_R2_H1_R1
open OMA.S_opg_three_4_flows_conjecture

/-- The classical four-edge-connected case, restricted to loopless simple graphs. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (d : E → V × V),
    (∀ e, (d e).1 ≠ (d e).2) → Function.Injective (fun e => s((d e).1,(d e).2)) →
    (∀ s : V → Bool, (∃ u,s u=true) → (∃ w,s w=false) →
      4 ≤ (Finset.univ.filter (fun e => s (d e).1 ≠ s (d e).2)).card) →
    HasNZ4Flow (fun e => s((d e).1,(d e).2)) Set.univ

/-- The remaining graphs are simple and triangle-free, with at least seven vertices and a low-degree vertex. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (d : E → V × V),
    7 ≤ Fintype.card V →
    (¬∃ u w z : V, ∃ i j k : E, u≠w ∧ u≠z ∧ w≠z ∧ i≠j ∧ i≠k ∧ j≠k ∧
      ((d i).1=u ∧ (d i).2=w ∨ (d i).1=w ∧ (d i).2=u) ∧
      ((d j).1=w ∧ (d j).2=z ∨ (d j).1=z ∧ (d j).2=w) ∧
      ((d k).1=u ∧ (d k).2=z ∨ (d k).1=z ∧ (d k).2=u)) →
    (∀ e,(d e).1≠(d e).2) → Function.Injective (fun e => s((d e).1,(d e).2)) →
    Bridgeless (fun e => s((d e).1,(d e).2)) →
    (∀ s : V → Bool, 2 ≤ Fintype.card {v // s v=true} → 2 ≤ Fintype.card {v // s v=false} →
      5 ≤ (Finset.univ.filter (fun e => s (d e).1 ≠ s (d e).2)).card) →
    ¬HasNZ4Flow (fun e => s((d e).1,(d e).2)) Set.univ →
    let deg (v : V) := (Finset.univ.filter (fun e => v=(d e).1 ∨ v=(d e).2)).card
    (∃ v,deg v≤3) → (∀ e,7≤deg (d e).1 + deg (d e).2) →
    ∃ A : E → Fin 3, ∀ i, HasNZ4Flow (fun e => s((d e).1,(d e).2)) {e | A e ≠ i}

theorem main : H1 → H2 → OMA.R_opg_three_4_flows_conjecture_R2.H1 := by
  intro dense sparse V E _ _ _ d loop bridge _ cut
  exact SolverBFlowFinal.induct_graph dense sparse _ V E d rfl loop bridge cut
end OMA.R_opg_three_4_flows_conjecture_R2_H1_R1
