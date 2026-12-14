/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @Toolbloxindex (upstream commit f8acf8e8eaaec5abdd8ffbeac94fd4a8f7a7d4ca).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/lefttosolve2/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/mo-126392.lean
Changes: added attribution and adapted the presentation definitions and polarity to the upstream statement.
-/

import OMAStatements.S_mo_126392

namespace OrbitConstruction
def q0 (G : Type*) [Group G] (A : Type) [Encodable A] : Prop :=
  ∃ R : Set (List (A × Bool)),
    REPred (fun n : ℕ => n ∈ Set.image Encodable.encode R) ∧
      Nonempty (PresentedGroup (Set.image FreeGroup.mk R) ≃* G)

abbrev q1 (G : Type*) [Group G] :=
  MulAut G ⧸ Subgroup.normalClosure (Set.range (fun g : G => MulAut.conj g))

open Encodable Nat.Partrec
abbrev q2 (A : Type) := List (A × Bool)
lemma q3 {B : Type} (x : FreeGroup B) : ∃ w, FreeGroup.mk w = x := Quot.inductionOn x fun w => ⟨w,rfl⟩
section
variable {A B : Type} [Primcodable A] [Primcodable B]
lemma q4 {p : A → Prop} (h : REPred p) : ∃ v : ℕ → A → Prop, PrimrecRel v ∧ (∀ x, p x ↔ ∃ k, v k x) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 h
  refine ⟨fun k x => (c.evaln k (encode x)).isSome, ?_, ?_⟩
  · exact Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp ((Primrec.fst.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.snd)))) (Primrec.const true)
  · intro x
    have e : (c.eval (encode x)).Dom ↔ p x := by simp [hc, Part.dom_iff_mem]
    rw [← e, Part.dom_iff_mem]; simp_rw [Code.evaln_complete]; rw [exists_comm]; simp [Option.isSome_iff_exists, Option.mem_def]
lemma q5 {v : ℕ → A → Prop} (hv : PrimrecRel v) : REPred (fun x => ∃ k, v k x) := by
  classical
  have f : Partrec (fun x : A => Nat.rfind fun k => Part.some (decide (v k x))) := Partrec.rfind hv.swap.decide.to_comp.partrec
  exact f.dom_re.of_eq fun x => (Nat.rfind_dom (p := fun k => Part.some (decide (v k x)))).trans (by simp)
lemma q6 {p : A × B → Prop} [Inhabited B] (hp : REPred p) : REPred (fun x => ∃ y, p (x,y)) := by
  obtain ⟨v, hv, he⟩ := q4 hp
  let b (k : ℕ) : B := (decode k).getD default
  have hb : Primrec b := Primrec.option_getD_default.comp Primrec.decode
  have hs : PrimrecRel (fun (k : ℕ) (x : A) => v k.unpair.1 (x, b k.unpair.2)) := (hv.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) (Primrec.snd.pair (hb.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))))).primrecRel
  apply (q5 hs).of_eq
  intro x
  constructor
  · rintro ⟨k,hk⟩; exact ⟨_, (he _).2 ⟨_,hk⟩⟩
  · rintro ⟨y,hy⟩; obtain ⟨k,hk⟩ := (he _).1 hy; exact ⟨Nat.pair k (encode y), by simpa [b] using hk⟩
lemma q7 {p q : A → Prop} (hp : REPred p) (hq : REPred q) : REPred (fun x => p x ∧ q x) := by
  have h := hp.bind (hq.comp Computable.fst).to₂
  exact h.dom_re.of_eq fun x => by simp [Part.dom_iff_mem]
lemma q8 {p : B → Prop} {f : A → B} (hp : REPred p) (hf : Primrec f) : REPred (fun x => p (f x)) := hp.comp hf.to_comp
lemma q9 {p q : A → Prop} (hp : REPred p) (hq : REPred q) : REPred (fun x => p x ∨ q x) := by
  obtain ⟨g,hg,he⟩ := Partrec.merge' hp hq
  exact hg.dom_re.of_eq fun a => by simpa [Part.dom_iff_mem] using (he a).2
lemma q10 [Inhabited A] {S : Set A} {f : A → B} (hS : REPred (· ∈ S)) (hf : Primrec f) : REPred (· ∈ f '' S) := by
  have h := q7 (q8 hS (Primrec.snd (α := B))) (Primrec.eq.comp (hf.comp Primrec.snd) Primrec.fst).computablePred.to_re
  exact q6 h
lemma q11 {ι : Type*} [Fintype ι] {p : ι → A → Prop} (hp : ∀ i, REPred (p i)) : REPred (fun x => ∀ i, p i x) := by
  classical
  have go (S : Finset ι) : REPred (fun x => ∀ i ∈ S, p i x) := by
    induction S using Finset.induction_on with
    | empty => apply (ComputablePred.to_re (p := fun (_ : A) => True) ⟨fun _ => isTrue trivial, Computable.const true⟩).of_eq; simp
    | insert i s hi ih => apply (q7 (hp i) ih).of_eq; simp
  simpa using go Finset.univ
lemma q12 : Primrec (FreeGroup.invRev : q2 A → q2 A) := by
  unfold FreeGroup.invRev
  first | exact Primrec.list_map Primrec.list_reverse ((Primrec.fst.comp Primrec.snd).pair (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂ | exact Primrec.list_reverse.comp (Primrec.list_map Primrec.id ((Primrec.fst.comp Primrec.snd).pair (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂)
lemma q13 [DecidableEq A] : Primrec (FreeGroup.reduce : q2 A → q2 A) := by
  let add (p : (A × Bool) × q2 A) : q2 A := List.casesOn p.2 [p.1] fun b t => if p.1.1 = b.1 ∧ p.1.2 = !b.2 then t else p.1 :: b :: t
  have hadd : Primrec add := by
    unfold add
    refine Primrec.list_casesOn (h := fun (p bt : (A × Bool) × q2 A) => if p.1.1 = bt.1.1 ∧ p.1.2 = !bt.1.2 then bt.2 else p.1 :: bt.1 :: bt.2) Primrec.snd (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) ?_
    unfold Primrec₂
    apply Primrec.ite
    · exact (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).and (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.not.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
    · exact Primrec.snd.comp Primrec.snd
    · exact Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  have fold := @Primrec.list_foldr (q2 A) (A × Bool) (q2 A) _ _ _ id (fun _ => []) (fun _ => add) Primrec.id (Primrec.const []) (hadd.comp Primrec.snd).to₂
  apply fold.of_eq
  intro w; induction w with
  | nil => rfl
  | cons x w ih => simpa [add, FreeGroup.reduce.cons] using congrArg (fun v => add (x, v)) ih
end
abbrev q14 (A : Type) := q2 A × q2 A × Bool × ℕ
def q15 {A : Type} (t : q14 A) : q2 A := t.1 ++ (if t.2.2.1 then t.2.1 else FreeGroup.invRev t.2.1) ++ FreeGroup.invRev t.1
def q16 {A : Type} (l : List (q14 A)) := l.flatMap q15
def q17 {A : Type} (v : ℕ → q2 A → Prop) (t : q14 A) := v t.2.2.2 t.2.1
lemma q18 {A : Type} (l m : List (q14 A)) : FreeGroup.mk (q16 (l++m)) = FreeGroup.mk (q16 l) * FreeGroup.mk (q16 m) := by simp [q16, FreeGroup.mul_mk]
lemma q19 {A : Type} (R : Set (q2 A)) (v : ℕ → q2 A → Prop) (hv : ∀ r, r ∈ R ↔ ∃ k, v k r) (g : FreeGroup A) :
    g ∈ Subgroup.normalClosure (FreeGroup.mk '' R) ↔ ∃ l : List (q14 A), (∀ t ∈ l, q17 v t) ∧ FreeGroup.mk (q16 l) = g := by
  constructor
  · let E (x : FreeGroup A) := ∃ l : List (q14 A), (∀ t ∈ l, q17 v t) ∧ FreeGroup.mk (q16 l) = x
    have mul {x y} (hx : E x) (hy : E y) : E (x*y) := by
      obtain ⟨l,hl,rfl⟩ := hx; obtain ⟨m,hm,rfl⟩ := hy
      exact ⟨l++m, fun t ht => (List.mem_append.mp ht).elim (hl t) (hm t), q18 _ _⟩
    have one : E 1 := ⟨[], by simp, rfl⟩
    intro h
    refine (Subgroup.closure_induction (p := fun x _ => E x ∧ E x⁻¹) ?_ (by simpa using And.intro one one) ?_ ?_ h).1
    · intro x hx
      obtain ⟨_,⟨r,hr,rfl⟩,hh⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨k,hk⟩ := (hv r).mp hr
      obtain ⟨u,rfl⟩ := isConj_iff.mp hh
      obtain ⟨w,rfl⟩ := q3 u
      constructor
      · exact ⟨[(w,r,true,k)], by simpa [q17] using hk, by simp [q16, q15, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_assoc]⟩
      · exact ⟨[(w,r,false,k)], by simpa [q17] using hk, by simp [q16, q15, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_assoc]⟩
    · rintro x y _ _ ⟨hx,ix⟩ ⟨hy,iy⟩; exact ⟨mul hx hy, by simpa using mul iy ix⟩
    · rintro x _ ⟨hx,ix⟩; exact ⟨ix, by simpa using hx⟩
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact Subgroup.one_mem _
    | cons t l ih =>
      rw [show q16 (t::l) = q15 t ++ q16 l from rfl, ← FreeGroup.mul_mk]
      apply Subgroup.mul_mem _ _ (ih (fun u hu => hl u (by simp [hu])))
      let N := Subgroup.normalClosure (FreeGroup.mk '' R)
      have hr : FreeGroup.mk t.2.1 ∈ N := Subgroup.subset_normalClosure ⟨t.2.1, (hv _).2 ⟨_, hl t (by simp)⟩, rfl⟩
      unfold q15
      simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
      split
      · exact (inferInstance : N.Normal).conj_mem _ hr _
      · exact (inferInstance : N.Normal).conj_mem _ (N.inv_mem hr) _
lemma q20 {A : Type} [Primcodable A] : Primrec (q16 (A := A)) := by
  have hp : Primrec (q15 (A := A)) := by
    apply Primrec.list_append.comp _ (q12.comp Primrec.fst)
    apply Primrec.list_append.comp Primrec.fst
    apply Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const true)) (Primrec.fst.comp Primrec.snd) (q12.comp (Primrec.fst.comp Primrec.snd))
  exact Primrec.list_flatMap Primrec.id (hp.comp Primrec.snd).to₂
lemma q21 {A : Type} [Primcodable A] (R : Set (q2 A)) (hR : REPred (· ∈ R)) : REPred (fun w => PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) := by
  classical
  obtain ⟨v,hv,hm⟩ := q4 hR
  let test (p : q2 A × List (q14 A)) := (∀ t ∈ p.2, q17 v t) ∧ FreeGroup.reduce (q16 p.2) = FreeGroup.reduce p.1
  have pr : PrimrecPred test := by
    refine PrimrecPred.and ?_ (Primrec.eq.comp (q13.comp (q20.comp Primrec.snd)) (q13.comp Primrec.fst))
    have hr : PrimrecRel (fun (t : q14 A) (_ : Unit) => q17 v t) := hv.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    exact hr.forall_mem_list.comp Primrec.snd (Primrec.const ())
  apply (q6 pr.computablePred.to_re).of_eq
  intro w
  rw [PresentedGroup.mk_eq_one_iff, q19 R v hm]
  simp only [test, ← FreeGroup.toWord_mk, FreeGroup.toWord_inj]
lemma q22 {A : Type} [Primcodable A] (R : Set (q2 A)) (h : REPred (· ∈ Encodable.encode '' R)) : REPred (· ∈ R) := (q8 h Primrec.encode).of_eq (by simp)
lemma q23 {A : Type} [Primcodable A] {H : Type*} [Group H] (h : q0 H A) : ∃ π : FreeGroup A →* H, Function.Surjective π ∧ REPred (fun w => π (FreeGroup.mk w) = 1) := by
  obtain ⟨R,hr,⟨e⟩⟩ := h
  let π := e.toMonoidHom.comp (PresentedGroup.mk (FreeGroup.mk '' R))
  exact ⟨π,e.surjective.comp (QuotientGroup.mk'_surjective _), (q21 _ (q22 R hr)).of_eq (by simp [π])⟩

def q24 {H : Type*} [Group H] (t x : H) (n : ℕ) := t^n*x*(t^n)⁻¹
@[simp] lemma map_shift {H J : Type*} [Group H] [Group J] (p : H →* J) (t x : H) (n : ℕ) : p (q24 t x n) = q24 (p t) (p x) n := by simp [q24]
def q25 {H : Type*} [Group H] (f : Fin 5 → H) (u : H) (j : Fin 5) := if j=3 then f j * u else f j
def q26 {H : Type*} [Group H] (f : Fin 5 → H) (n : ℕ) := ∃ c : H, ∀ j, MulAut.conj c (f j) = q25 f (q24 (f 0) (f 1) n) j
def q27 {A : Type} (w : q2 A) (n : ℕ) := (List.replicate n w).flatten
def q28 {A : Type} (t x : q2 A) (n : ℕ) := q27 t n ++ x ++ FreeGroup.invRev (q27 t n)
lemma q29 {A : Type} (t x : q2 A) (n : ℕ) : FreeGroup.mk (q28 t x n) = q24 (FreeGroup.mk t) (FreeGroup.mk x) n := by simp [q28,q24,q27,FreeGroup.pow_mk,FreeGroup.mul_mk,FreeGroup.inv_mk]
lemma q30 {A : Type} [Primcodable A] (w : q2 A) : Primrec (q27 w) := by
  have hr := @Primrec.list_map ℕ ℕ (q2 A) _ _ _ List.range (fun _ _ => w) Primrec.list_range (Primrec₂.const w)
  exact (Primrec.list_flatten.comp hr).of_eq (fun n => by simp [q27])
lemma q31 {A : Type} [Primcodable A] (t x : q2 A) : Primrec (q28 t x) := Primrec.list_append.comp (Primrec.list_append.comp (q30 t) (Primrec.const x)) (q12.comp (q30 t))
lemma q32 {A : Type} [Primcodable A] {H : Type*} [Group H] (f : Fin 5 → H) (h : q0 H A) : REPred (q26 f) := by
  obtain ⟨π,hπ,hr⟩ := q23 h
  have surj : Function.Surjective (fun w => π (FreeGroup.mk w)) := hπ.comp q3
  choose u hu using fun j => surj (f j)
  let v (j : Fin 5) (n : ℕ) := if j=3 then u j ++ q28 (u 0) (u 1) n else u j
  have hv (j) : Primrec (v j) := by
    by_cases e : j=3
    · simpa [v,e] using (Primrec.list_append.comp (Primrec.const (u j)) (q31 (u 0) (u 1)))
    · simpa [v,e] using (Primrec.const (α := ℕ) (u j))
  have he (j n) : π (FreeGroup.mk (v j n)) = q25 f (q24 (f 0) (f 1) n) j := by
    by_cases e : j=3 <;> simp only [v,q25,e,if_true,if_false,← FreeGroup.mul_mk, q29, map_shift, hu, map_mul]
  have htest (j : Fin 5) : REPred fun t : ℕ × q2 A => π (FreeGroup.mk t.2) * f j = q25 f (q24 (f 0) (f 1) t.1) j * π (FreeGroup.mk t.2) := by
    let w (t : ℕ × q2 A) := (t.2 ++ u j) ++ FreeGroup.invRev (v j t.1 ++ t.2)
    have hw : Primrec w := Primrec.list_append.comp (Primrec.list_append.comp Primrec.snd (Primrec.const _)) (q12.comp (Primrec.list_append.comp ((hv j).comp Primrec.fst) Primrec.snd))
    apply (q8 hr hw).of_eq
    intro t
    simp only [w, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv, hu, he, mul_inv_eq_one]
  apply (q6 (q11 htest)).of_eq
  intro n
  constructor
  · rintro ⟨w,hw⟩; refine ⟨π (FreeGroup.mk w), fun j => ?_⟩
    simpa [MulAut.conj_apply, mul_assoc] using congrArg (fun a => a * (π (FreeGroup.mk w))⁻¹) (hw j)
  · rintro ⟨c,hc⟩; obtain ⟨w,rfl⟩ := surj c
    refine ⟨w, fun j => ?_⟩
    simpa [MulAut.conj_apply, mul_assoc] using congrArg (fun a => a * π (FreeGroup.mk w)) (hc j)

def q33 : Set ℕ := {n | ((Denumerable.ofNat Code n).eval 0).Dom}
lemma q34 : REPred (· ∈ q33) := by exact q8 (f := Denumerable.ofNat Code) (ComputablePred.halting_problem_re 0) (Primrec.ofNat _)
lemma q35 : ¬ REPred (· ∉ q33) := by intro h; exact ComputablePred.halting_problem_not_re 0 ((q8 h Primrec.encode).of_eq (by simp [q33]))
def q36 (i : Fin 5) : q2 (Fin 5) := [(i,true)]
def q37 {A : Type} (x y : q2 A) : q2 A := x ++ y ++ FreeGroup.invRev x ++ FreeGroup.invRev y
def q38 (s : Set ℕ) : Set (q2 (Fin 5)) := {w | (∃ n m : ℕ, n ≠ m ∧ w = q37 (q28 (q36 0) (q36 1) n) (q28 (q36 0) (q36 2) m)) ∨ (∃ n ∈ s, w = q37 (q36 3) (q28 (q36 0) (q36 2) n))}
lemma q39 : REPred (· ∈ q38 q33) := by
  have pc : Primrec₂ (q37 (A := Fin 5)) := Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp Primrec.fst Primrec.snd) (q12.comp Primrec.fst)) (q12.comp Primrec.snd)
  have h1 := @q10 (ℕ × ℕ) (q2 (Fin 5)) _ _ _ {p | p.1 ≠ p.2} _ ((Primrec.eq.comp Primrec.fst Primrec.snd).not.computablePred.to_re) (pc.comp ((q31 (q36 0) (q36 1)).comp Primrec.fst) ((q31 (q36 0) (q36 2)).comp Primrec.snd))
  have h2 := q10 q34 (pc.comp (Primrec.const (q36 3)) (q31 (q36 0) (q36 2)))
  apply (q9 h1 h2).of_eq
  intro w
  constructor
  · rintro (⟨⟨i,j⟩,h,rfl⟩|⟨i,h,rfl⟩)
    · exact Or.inl ⟨i,j,h,rfl⟩
    · exact Or.inr ⟨i,h,rfl⟩
  · rintro (⟨i,j,h,rfl⟩|⟨i,h,rfl⟩)
    · exact Or.inl ⟨(i,j),h,rfl⟩
    · exact Or.inr ⟨i,h,rfl⟩
abbrev q40 (s : Set ℕ) := PresentedGroup (FreeGroup.mk '' q38 s)
def q41 {s : Set ℕ} (i : Fin 5) : q40 s := PresentedGroup.of i
def q42 {H : Type*} [Group H] (s : Set ℕ) (f : Fin 5 → H) := (∀ n m : ℕ, n ≠ m → Commute (q24 (f 0) (f 1) n) (q24 (f 0) (f 2) m)) ∧ (∀ n ∈ s, Commute (f 3) (q24 (f 0) (f 2) n))
lemma q43 {A : Type} (x y : q2 A) : FreeGroup.mk (q37 x y) = FreeGroup.mk x * FreeGroup.mk y * (FreeGroup.mk x)⁻¹ * (FreeGroup.mk y)⁻¹ := by simp [q37, FreeGroup.inv_mk, FreeGroup.mul_mk]
lemma q44 {H : Type*} [Group H] (x y : H) : x * y * x⁻¹ * y⁻¹ = 1 ↔ Commute x y := by
  change _ ↔ x*y=y*x
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
lemma q45 {H : Type*} [Group H] (s : Set ℕ) (f : Fin 5 → H) : (∀ r ∈ FreeGroup.mk '' q38 s, FreeGroup.lift f r = 1) ↔ q42 s f := by
  have hgen (i : Fin 5) : FreeGroup.lift f (FreeGroup.mk (q36 i)) = f i := FreeGroup.lift_apply_of
  constructor
  · intro h
    constructor
    · intro n m ne
      have := h _ ⟨_, Or.inl ⟨n,m,ne,rfl⟩,rfl⟩
      simpa only [q43, q29, map_mul, map_inv, map_shift, hgen, q44] using this
    · intro n hn
      have := h _ ⟨_, Or.inr ⟨n,hn,rfl⟩,rfl⟩
      simpa only [q43, q29, map_mul, map_inv, map_shift, hgen, q44] using this
  · rintro h _ ⟨_, (⟨n,m,hn,rfl⟩ | ⟨n,hn,rfl⟩), rfl⟩ <;> simp only [q43, q29, map_mul, map_inv, map_shift, hgen, q44]
    · apply h.1 _ _ hn
    · apply h.2 _ hn
lemma q46 (s : Set ℕ) : q42 s (@q41 s) := by
  apply (q45 _ _).mp
  intro r hr
  have he : FreeGroup.lift (@q41 s) = PresentedGroup.mk _ := FreeGroup.ext_hom _ _ fun i => FreeGroup.lift_apply_of
  rw [he]; exact PresentedGroup.one_of_mem hr
def q47 {s : Set ℕ} {H : Type*} [Group H] {f : Fin 5 → H} (hf : q42 s f) : q40 s →* H := PresentedGroup.toGroup ((q45 s f).mpr hf)
@[simp] lemma lift_X {s : Set ℕ} {H : Type*} [Group H] {f : Fin 5 → H} (hf : q42 s f) (i : Fin 5) : q47 hf (q41 i) = f i := PresentedGroup.toGroup.of _
abbrev q48 := Equiv.Perm ℤ
def q49 : q48 where
  toFun q62 := q62 + 3
  invFun q62 := q62 - 3
  left_inv q62 := by dsimp; omega
  right_inv q62 := by dsimp; omega
lemma q50 (n : ℕ) (q62 : ℤ) : (q49 ^ n) q62 = q62 + 3 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; change _ + (3:ℤ) = _; push_cast; ring
def q51 : Fin 5 → q48 := ![q49, Equiv.swap 0 1, Equiv.swap 1 2, 1, 1]
lemma q52 (n : ℕ) : q24 (q51 0) (q51 1) n = Equiv.swap (3*(n:ℤ)) (3*n+1) := by
  change q49 ^ n * Equiv.swap (0:ℤ) 1 * (q49^n)⁻¹ = _
  rw [← Equiv.swap_apply_apply, q50, q50]; congr 1 <;> ring
lemma q53 (n : ℕ) : q24 (q51 0) (q51 2) n = Equiv.swap (3*(n:ℤ)+1) (3*n+2) := by
  change q49 ^ n * Equiv.swap (1:ℤ) 2 * (q49^n)⁻¹ = _
  rw [← Equiv.swap_apply_apply, q50, q50]; congr 1 <;> ring
lemma q54 (s : Set ℕ) : q42 s q51 := by
  constructor
  · intro n m ne
    rw [q52, q53]; apply Equiv.Perm.Disjoint.commute; intro q62
    by_cases h1 : q62 = 3 * (n:ℤ) <;> by_cases h2 : q62 = 3*n+1
    all_goals first | left; exact Equiv.swap_apply_of_ne_of_ne h1 h2 | right; apply Equiv.swap_apply_of_ne_of_ne <;> omega
  · intro n _; exact Commute.one_left _
lemma q55 (n : ℕ) : ¬ Commute (q24 (q51 0) (q51 1) n) (q24 (q51 0) (q51 2) n) := by
  rw [q52, q53]; intro h
  let x : ℤ := 3*n
  have eq := DFunLike.congr_fun h.eq x
  have hfix : Equiv.swap (x+1) (x+2) x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  change Equiv.swap x (x+1) (Equiv.swap (x+1) (x+2) x) = Equiv.swap (x+1) (x+2) (Equiv.swap x (x+1) x) at eq
  rw [hfix, Equiv.swap_apply_left, Equiv.swap_apply_left] at eq; omega
lemma q56 (s : Set ℕ) (n : ℕ) : ¬Commute (q24 (@q41 s 0) (q41 1) n) (q24 (q41 0) (q41 2) n) := by
  intro h; exact q55 n (by simpa only [map_shift, lift_X] using h.map (q47 (q54 s)))
lemma q57 {H : Type*} [Group H] {s : Set ℕ} {f : Fin 5 → H} (hf : q42 s f) (u : H) (hu : ∀ m ∈ s, Commute u (q24 (f 0) (f 2) m)) : q42 s (q25 f u) := by
  constructor
  · exact hf.1
  · intro m hm; simpa [q25] using (hf.2 m hm).mul_left (hu m hm)
lemma q58 (s : Set ℕ) {n : ℕ} (hn : n ∉ s) : ∃ a : MulAut (q40 s), ∀ j, a (q41 j) = q25 (@q41 s) (q24 (q41 0) (q41 1) n) j := by
  let f := @q41 s
  have hf := q46 s
  let q62 := q24 (f 0) (f 1) n
  have hz (m) (hm : m ∈ s) : Commute q62 (q24 (f 0) (f 2) m) := hf.1 n m (fun eq => hn (eq ▸ hm))
  let a := q47 (q57 hf q62 hz)
  let b := q47 (q57 hf q62⁻¹ (fun m hm => (hz m hm).inv_left))
  have ha (j) : a (f j) = q25 f q62 j := lift_X _ _
  have hb (j) : b (f j) = q25 f q62⁻¹ j := lift_X _ _
  have haz : a q62 = q62 := by simp only [q62,map_shift,ha]; rfl
  have hbz : b q62 = q62 := by simp only [q62,map_shift,hb]; rfl
  refine ⟨MonoidHom.toMulEquiv a b (PresentedGroup.ext ?_) (PresentedGroup.ext ?_), ha⟩
  · intro j; change b (a (f j)) = f j
    by_cases e : j = 3 <;> simp [ha, hb, q25, e, hbz, mul_assoc]
  · intro j; change a (b (f j)) = f j
    by_cases e : j = 3 <;> simp [ha, hb, q25, e, haz, mul_assoc]
lemma q59 {Q : Type*} [Group Q] (s : Set ℕ) (p : q40 s →* Q) (hp : Function.Injective p) (hreal : ∀ a : MulAut (q40 s), ∃ c : Q, ∀ h : q40 s, c * p h = p (a h) * c) (n : ℕ) : q26 (p ∘ @q41 s) n ↔ n ∉ s := by
  let f := @q41 s
  constructor
  · rintro ⟨c,hc⟩ hn
    let a := (MulAut.conj c).toMonoidHom.comp p
    have ea (i : Fin 5) : a (f i) = q25 (p ∘ f) (q24 (p (f 0)) (p (f 1)) n) i := hc i
    let t := q24 (f 0) (f 1) n
    let b := q24 (f 0) (f 2) n
    have hb : a b = p b := by simp [b,ea,q25]
    have e3 : a (f 3) = p (f 3) * p t := by simp [ea, q25, t]
    have hf : q42 s f := q46 s
    have h : Commute (a (f 3)) (a b) := (hf.2 n hn).map a
    rw [hb,e3] at h
    have hh := ((hf.2 n hn).map p).inv_left.mul_left h
    have he : p (t*b) = p (b*t) := by simpa [b,mul_assoc] using hh.eq
    exact q56 s n (hp he)
  · intro hn
    obtain ⟨a, ha⟩ := q58 s hn
    obtain ⟨c,hc⟩ := hreal a
    refine ⟨c, fun j => ?_⟩
    have h := congrArg (fun x => x * c⁻¹) (hc (q41 j))
    rw [ha] at h
    by_cases e : j = 3 <;> simpa [Function.comp_def, MulAut.conj_apply, q25, e, mul_assoc] using h

section
variable {H : Type*} [Group H]
abbrev q60 (H : Type*) [Group H] := Monoid.Coprod H (FreeGroup Unit)
def q61 : H →* q60 H := Monoid.Coprod.inl
def q62 : q60 H := Monoid.Coprod.inr (FreeGroup.of ())
lemma q63 {J : Type*} [Group J] {f g : q60 H →* J} (h : ∀ x, f (q61 x) = g (q61 x)) (hz : f q62 = g q62) : f = g := by
  apply Monoid.Coprod.hom_ext
  · exact MonoidHom.ext h
  · apply FreeGroup.ext_hom; rintro ⟨⟩; exact hz

def q64 (h : H) : q60 H →* q60 H := Monoid.Coprod.lift q61 (FreeGroup.lift fun _ => q62 * q61 h)
@[simp] lemma slide_inc (h x : H) : q64 h (q61 x) = q61 x := by simp [q64, q61]
@[simp] lemma slide_z (h : H) : q64 h q62 = q62 * q61 h := by simp [q64, q62]
lemma q65 (g h : H) : (q64 g).comp (q64 h) = q64 (g*h) := by apply q63 <;> simp [mul_assoc]
lemma q66 : q64 (1 : H) = MonoidHom.id _ := by apply q63 <;> simp
def q67 (h : H) : MulAut (q60 H) := MonoidHom.toMulEquiv (q64 h) (q64 h⁻¹) (by rw [q65, inv_mul_cancel, q66]) (by rw [q65, mul_inv_cancel, q66])
def q68 : q60 H →* H := Monoid.Coprod.lift (MonoidHom.id _) 1
lemma q69 (h : H) (k : q60 H) (e : q67 h = MulAut.conj k) : h = 1 := by
  have he := congrArg (fun a : MulAut (q60 H) => q68 (a q62)) e
  change q68 (q64 h q62) = q68 (k * q62 * k⁻¹) at he
  rw [slide_z] at he; simpa [q68, q62, q61] using he
def q70 : H →* MulAut (q60 H) where
  toFun := q67
  map_one' := by ext x; exact DFunLike.congr_fun q66 x
  map_mul' g h := by ext x; exact (DFunLike.congr_fun (q65 g h) x).symm
abbrev q71 (q40 : Type*) [Group q40] := Subgroup.normalClosure (Set.range (fun g : q40 => MulAut.conj g))
lemma q72 (q40 : Type*) [Group q40] : q71 q40 = (MulAut.conj : q40 →* MulAut q40).range := by
  let J := (MulAut.conj : q40 →* MulAut q40).range
  have h : J.Normal := by
    constructor; rintro _ ⟨y,rfl⟩ a; refine ⟨a y, ?_⟩; ext x; simp [MulAut.conj_apply, MulAut.mul_apply]
  exact Subgroup.normalClosure_eq_self J
def q73 : H →* q1 (q60 H) := (QuotientGroup.mk' _).comp q70
lemma q74 : Function.Injective (q73 : H → q1 (q60 H)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  change (QuotientGroup.mk' (q71 (q60 H))) (q67 x) = 1 at hx
  have hmem := (QuotientGroup.eq_one_iff _).mp hx
  rw [q72] at hmem
  obtain ⟨k, hk⟩ := hmem
  exact q69 x k hk.symm
def q75 (a : MulAut H) := a.coprodCongr (MulEquiv.refl (FreeGroup Unit))
@[simp] lemma extend_inc (a : MulAut H) (h : H) : q75 a (q61 h) = q61 (a h) := by simp [q75, q61]
@[simp] lemma extend_z (a : MulAut H) : q75 a q62 = (q62 : q60 H) := by simp [q75, q62]
lemma q76 (a : MulAut H) (h : H) : q75 a * q70 h = q70 (a h) * q75 a := by
  have he : (q75 a).toMonoidHom.comp (q64 h) = (q64 (a h)).comp (q75 a).toMonoidHom := by apply q63 <;> simp
  ext x; exact DFunLike.congr_fun he x
lemma q77 (a : MulAut H) : ∃ c : q1 (q60 H), ∀ h : H, c * q73 h = q73 (a h) * c := by
  refine ⟨QuotientGroup.mk' _ (q75 a), fun h => ?_⟩
  exact congrArg (QuotientGroup.mk' (q71 (q60 H))) (q76 a h)
end

def q78 {n : ℕ} (w : q2 (Fin n)) := w.map (Prod.map Fin.succ id)
lemma q79 (n : ℕ) : Primrec (@q78 n) := Primrec.list_map Primrec.id (((Primrec.dom_finite (Prod.map Fin.succ id : Fin n × Bool → Fin (n+1) × Bool))).comp Primrec.snd).to₂
lemma q80 {n : ℕ} (w : q2 (Fin n)) : FreeGroup.mk (q78 w) = FreeGroup.map Fin.succ (FreeGroup.mk w) := by simp [q78, FreeGroup.map.mk, Prod.map_def]
lemma q81 {n : ℕ} (R : Set (q2 (Fin n))) : Nonempty (PresentedGroup (FreeGroup.mk '' (q78 '' R)) ≃* q60 (PresentedGroup (FreeGroup.mk '' R))) := by
  let S := FreeGroup.mk '' R
  let T := FreeGroup.mk '' (q78 '' R)
  let H := PresentedGroup S
  let G := PresentedGroup T
  let f : Fin (n+1) → q60 H := Fin.cases q62 (fun i => q61 (PresentedGroup.of i))
  have good : ∀ r ∈ T, FreeGroup.lift f r = 1 := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩,rfl⟩
    have he : (FreeGroup.lift f).comp (FreeGroup.map Fin.succ) = q61.comp (PresentedGroup.mk S) := by
      apply FreeGroup.ext_hom; intro i; simp [f, PresentedGroup.of]
    rw [q80]
    have h := DFunLike.congr_fun he (FreeGroup.mk w)
    simpa [PresentedGroup.one_of_mem (rels := S) (Set.mem_image_of_mem _ hw)] using h
  let a : G →* q60 H := PresentedGroup.toGroup good
  have ha (j) : a (PresentedGroup.of j) = f j := PresentedGroup.toGroup.of _
  have rel' : ∀ r ∈ S, FreeGroup.lift (fun i : Fin n => (PresentedGroup.of i.succ : G)) r = 1 := by
    rintro _ ⟨w,hw,rfl⟩
    have he : FreeGroup.lift (fun i : Fin n => (PresentedGroup.of i.succ : G)) = (PresentedGroup.mk T).comp (FreeGroup.map Fin.succ) := by
      apply FreeGroup.ext_hom; intro; simp [PresentedGroup.of]
    rw [he, MonoidHom.comp_apply, ← q80]; exact PresentedGroup.one_of_mem ⟨_, ⟨w,hw,rfl⟩,rfl⟩
  let d : H →* G := PresentedGroup.toGroup rel'
  let b : q60 H →* G := Monoid.Coprod.lift d (FreeGroup.lift fun _ => PresentedGroup.of 0)
  have hd (i) : d (PresentedGroup.of i) = PresentedGroup.of i.succ := PresentedGroup.toGroup.of _
  have hb (x : H) : b (q61 x) = d x := by simp [b,q61]
  have hz : b q62 = PresentedGroup.of 0 := by simp [b,q62]
  refine ⟨MonoidHom.toMulEquiv a b ?_ ?_⟩
  · apply PresentedGroup.ext; intro j
    induction j using Fin.cases with
    | zero => exact (congrArg b (ha 0)).trans hz
    | succ i => exact (congrArg b (ha i.succ)).trans ((hb _).trans (hd _))
  · apply q63
    · have he : a.comp d = q61 := by apply PresentedGroup.ext; intro i; rw [MonoidHom.comp_apply, hd, ha]; rfl
      exact fun x => (congrArg a (hb x)).trans (DFunLike.congr_fun he x)
    · exact (congrArg a hz).trans (ha 0)
lemma q82 {H J : Type*} [Group H] [Group J] (e : H ≃* J) : Nonempty (q1 H ≃* q1 J) := by
  refine ⟨QuotientGroup.congr (q71 H) (q71 J) (MulAut.congr e) ?_⟩
  rw [q72, q72]
  have step (h : H) : (MulAut.congr e) (MulAut.conj h) = MulAut.conj (e h) := by ext x; simp [MulAut.congr_apply, MulAut.conj_apply]
  ext a
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩; exact ⟨e h,(step h).symm⟩
  · rintro ⟨h,rfl⟩; obtain ⟨y,rfl⟩ := e.surjective h; exact ⟨MulAut.conj y,⟨y,rfl⟩,step y⟩
lemma q83 {H J : Type*} [Group H] [Group J] {A : Type} [Encodable A] (e : H ≃* J) : q0 H A → q0 J A := by
  rintro ⟨R,hr,⟨p⟩⟩; exact ⟨R,hr,⟨p.trans e⟩⟩
end OrbitConstruction
open OrbitConstruction

private theorem q84 {A : Type} (w : List (A × Bool)) :
    OMA.S_mo_126392.wordValue w = FreeGroup.mk w := by
  induction w with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨a, b⟩ := head
    change (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) *
      OMA.S_mo_126392.wordValue tail = _
    rw [ih]
    cases b <;> rfl

private theorem q85 {A G : Type} [Primcodable A] [Group G] :
    OrbitConstruction.q0 G A ↔
      OMA.S_mo_126392.HasRecursivePresentation A G := by
  have hw : (@OMA.S_mo_126392.wordValue A) = FreeGroup.mk := funext q84
  constructor
  · rintro ⟨R, hR, hP⟩
    refine ⟨fun w => w ∈ R, q22 R hR, ?_⟩
    change Nonempty (PresentedGroup (OMA.S_mo_126392.wordValue '' R) ≃* G)
    rwa [hw]
  · rintro ⟨relators, hR, hP⟩
    refine ⟨{w | relators w}, q10 hR Primrec.encode, ?_⟩
    rwa [hw] at hP

theorem OMA.solution : type_of% @OMA.S_mo_126392.main := by
  have pres : OrbitConstruction.q0 (q60 (q40 q33)) (Fin 6) :=
    ⟨q78 '' q38 q33, q10 (q10 q39 (q79 5)) Primrec.encode, q81 (q38 q33)⟩
  refine ⟨q60 (q40 q33), inferInstance, ⟨6, q85.mp pres⟩, ?_⟩
  intro h
  let p : q40 q33 →* q1 (q60 (q40 q33)) := q73
  have hr : REPred (q26 (p ∘ @q41 q33)) := by
    rcases h with ⟨m, hm⟩ | hm
    · exact q32 _ (q85.mpr hm)
    · exact q32 _ (q85.mpr hm)
  exact q35 (hr.of_eq (q59 q33 p q74 q77))
