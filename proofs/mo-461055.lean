import OMAStatements.S_mo_461055
import Mathlib.Computability.Halting

open OMA.S_mo_461055
open Nat.Partrec.Code Encodable Denumerable

namespace OMA.P_mo_461055

def num (c : Nat.Partrec.Code) : ℕ := encode c

lemma app_num (c : Nat.Partrec.Code) (n : ℕ) :
    kleeneApp (num c) n = eval c n := by
  simp [kleeneApp, num, ← ofNatCode_eq, ofNat_encode]

lemma const_mem (a n : ℕ) : a ∈ kleeneApp (num (Nat.Partrec.Code.const a)) n := by
  simp [app_num, Part.mem_some_iff]

lemma not_real (A : ℕ → Prop) (e : ℕ) :
    rNot A e ↔ ¬ IsRealizable A := by
  simp [rNot, rImp, rFalse, IsRealizable]

lemma nn_real (A : ℕ → Prop) (e : ℕ) :
    rNot (rNot A) e ↔ IsRealizable A := by
  classical
  simp [not_real, IsRealizable]

lemma step_iff (x : ℕ) : (kleeneApp x 0).Dom ↔ ∃ y, haltsIn x y := by
  simp only [kleeneApp, Part.dom_iff_mem, evaln_complete, haltsIn, Option.isSome_iff_exists]
  tauto

lemma all_bound (y : ℕ) : ∃ z, ∀ t ≤ y, ∀ w ∈ kleeneApp t 0, w < z := by
  classical
  have one (t : ℕ) : ∃ z, ∀ w ∈ kleeneApp t 0, w < z := by
    by_cases h : (kleeneApp t 0).Dom
    · obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp h
      exact ⟨v+1, fun w hw => by rw [Part.mem_unique hw hv]; omega⟩
    · exact ⟨0, fun w hw => (h (Part.dom_iff_mem.mpr ⟨w, hw⟩)).elim⟩
  induction y with
  | zero =>
    obtain ⟨z,hz⟩ := one 0
    refine ⟨z, fun t ht => ?_⟩
    have : t = 0 := by omega
    subst t
    exact hz
  | succ y ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := one (y+1)
    refine ⟨max a b, fun t ht w hw => ?_⟩
    by_cases h : t ≤ y
    · exact lt_of_lt_of_le (ha t h w hw) (le_max_left _ _)
    · have : t = y+1 := by omega
      subst t
      exact lt_of_lt_of_le (hb w hw) (le_max_right _ _)

lemma S_real (x : ℕ) : IsRealizable (yankovS x) ↔ (kleeneApp x 0).Dom := by
  rw [step_iff]
  constructor
  · rintro ⟨e,he⟩
    exact ⟨_, he.1⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz⟩ := all_bound y
    let a := num (Nat.Partrec.Code.const 0)
    let b := num (Nat.Partrec.Code.const a)
    let c := num (Nat.Partrec.Code.const b)
    refine ⟨Nat.pair y (Nat.pair 0 (Nat.pair z c)), ?_⟩
    simp only [yankovS, rExists, rAnd, rAtom, Nat.unpair_pair]
    refine ⟨hy, fun t => ⟨b, const_mem _ _, fun n hn => ⟨a, const_mem _ _, fun v => ⟨0, const_mem _ _, ?_⟩⟩⟩⟩
    exact fun w hw => hz t hn w (evaln_sound hw)

lemma bound (x k : ℕ) (hk : rImp (rNot (rNot (yankovS x))) (yankovS x) k)
    (hx : (kleeneApp x 0).Dom) : haltsIn x k := by
  obtain ⟨m,hm,hs⟩ := hk 0 ((nn_real _ _).mpr ((S_real x).mpr hx))
  let y := (Nat.unpair m).1
  let p := (Nat.unpair m).2
  let q := (Nat.unpair p).2
  let z := (Nat.unpair q).1
  have hz : z ≤ m := (Nat.unpair_left_le q).trans ((Nat.unpair_right_le p).trans (Nat.unpair_right_le m))
  have hsplit : haltsIn x y ∧ rForall (fun t => rImp (rAtom (t ≤ y)) (rForall fun v => rAtom (valBound t v z))) (Nat.unpair q).2 := hs
  by_cases h : k ≤ y
  · obtain ⟨a,_,ha⟩ := hsplit.2 k
    obtain ⟨b,_,hb⟩ := ha 0 h
    obtain ⟨v,hv⟩ := evaln_complete.mp hm
    obtain ⟨c,_,hc⟩ := hb v
    exact False.elim ((not_lt_of_ge hz) (hc m hv))
  · obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hsplit.1
    exact Option.isSome_iff_exists.mpr ⟨w, evaln_mono (by omega) hw⟩

def test (x k : ℕ) : ℕ :=
  cond (evaln k (ofNatCode x) 0).isSome (Nat.pair 1 0) (Nat.pair 0 0)

lemma test_comp : Computable₂ test := by
  apply Computable.cond
  · exact Primrec.option_isSome.to_comp.comp (primrec_evaln.to_comp.comp
      ((Computable.snd.pair ((Computable.ofNat _).comp Computable.fst)).pair (Computable.const 0)))
  · exact Computable.const _
  · exact Computable.const _

lemma test_real (x k : ℕ) (hk : rImp (rNot (rNot (yankovS x))) (yankovS x) k) :
    rOr (rNot (yankovS x)) (rNot (rNot (yankovS x))) (test x k) := by
  by_cases h : haltsIn x k
  · have hd : (kleeneApp x 0).Dom := (step_iff x).mpr ⟨k,h⟩
    change (evaln k (ofNatCode x) 0).isSome = true at h
    simp [test, h, rOr, nn_real, S_real, hd]
  · have hd : ¬ (kleeneApp x 0).Dom := fun hx => h (bound x k hk hx)
    change ¬ ((evaln k (ofNatCode x) 0).isSome = true) at h
    have hf : (evaln k (ofNatCode x) 0).isSome = false := Bool.eq_false_iff.mpr h
    simp [test, hf, rOr, not_real, S_real, hd]

lemma antecedent : IsRealizable (rForall fun x =>
    rImp (rImp (rNot (rNot (yankovS x))) (yankovS x))
        (rOr (rNot (yankovS x)) (rNot (rNot (yankovS x))))) := by
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec₂.unpaired'.mpr test_comp.partrec₂)
  have hcomp : Computable (fun x => num (curry c x)) :=
    Computable.encode.comp (primrec₂_curry.to_comp.comp (Computable.const c) Computable.id)
  obtain ⟨d,hd⟩ := exists_code.mp (Partrec.nat_iff.mp hcomp.partrec)
  refine ⟨num d, fun x => ⟨num (curry c x), ?_, fun k hk => ⟨test x k, ?_, test_real x k hk⟩⟩⟩
  · simp [app_num, hd, Part.mem_some_iff]
  · simp [app_num, hc, Nat.unpaired, Part.mem_some_iff]

lemma app_comp : Partrec₂ kleeneApp :=
  eval_part.comp₂ ((Computable.ofNat _).comp Computable.fst) Computable.snd

lemma no_consequent : ¬ IsRealizable (rForall fun x =>
    rOr (rNot (yankovS x)) (rNot (rNot (yankovS x)))) := by
  classical
  rintro ⟨e,he⟩
  apply ComputablePred.halting_problem 0
  have hp : Partrec (fun c : Nat.Partrec.Code => kleeneApp e (num c)) :=
    eval_part.comp (Computable.const (ofNatCode e)) Computable.encode
  have htag : Computable (fun n : ℕ => cond (n.unpair.1 == 0) false true) := by
    refine Computable.cond ?_ (Computable.const _) (Computable.const _)
    exact Primrec.beq.to_comp.comp (Computable.fst.comp Computable.unpair) (Computable.const 0)
  refine ⟨fun c => Classical.propDecidable _, (hp.map (htag.comp Computable.snd).to₂).of_eq_tot ?_⟩
  intro c
  obtain ⟨m,hm,hr⟩ := he (num c)
  apply (Part.mem_map_iff _).mpr
  refine ⟨m,hm,?_⟩
  rcases hr with ⟨h,hr⟩ | ⟨h,hr⟩
  · have hn := (not_real _ _).mp hr
    have hd : ¬ (eval c 0).Dom := by simpa [S_real, app_num] using hn
    simp [h, hd]
  · have hn := (nn_real _ _).mp hr
    have hd : (eval c 0).Dom := by simpa [S_real, app_num] using hn
    simp [h, hd]

lemma no_scott : ¬ IsRealizable (rForall fun x => scottFormula (yankovS x)) := by
  rintro ⟨e,he⟩
  obtain ⟨a,ha⟩ := antecedent
  apply no_consequent
  have hec : Partrec (kleeneApp e) :=
    eval_part.comp (Computable.const (ofNatCode e)) Computable.id
  have hac : Partrec (kleeneApp a) :=
    eval_part.comp (Computable.const (ofNatCode a)) Computable.id
  have hp : Partrec (fun x => (kleeneApp e x).bind fun m =>
      (kleeneApp a x).bind fun n => kleeneApp m n) :=
    hec.bind ((hac.comp Computable.fst).bind
      (app_comp.comp₂ (Computable.snd.comp Computable.fst).to₂ Computable.snd.to₂)).to₂
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hp)
  refine ⟨num c, fun x => ?_⟩
  obtain ⟨m,hm,hr⟩ := he x
  obtain ⟨n,hn,hs⟩ := ha x
  obtain ⟨p,hp,ht⟩ := hr n hs
  exact ⟨p, by rw [app_num,hc]; exact Part.mem_bind hm (Part.mem_bind hn hp), ht⟩

end OMA.P_mo_461055

open OMA.P_mo_461055

theorem OMA.solution : type_of% @OMA.S_mo_461055.main := by
  refine ⟨bound, antecedent, no_consequent, no_scott, ?_⟩
  rintro ⟨e,he⟩
  exact no_scott ⟨num (Nat.Partrec.Code.const e), fun x => ⟨e, const_mem _ _, he _⟩⟩
