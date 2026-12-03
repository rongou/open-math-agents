import OMAStatements.S_mo_333992
import Mathlib
open OMA.S_mo_333992
private noncomputable def wit {n} (p : F (n+1)) (a : Fin n → ZFSet.{0}) := Classical.epsilon (fun x => Sat (fun _ => True) p (Fin.cons x a))
private lemma sm (x : ZFSet.{0}) : Small.{0} x.toSet := by
  induction x using Quotient.inductionOn with
  | _ p =>
    cases p with
    | mk α A =>
      apply small_of_surjective (f := fun i : α => (⟨ZFSet.mk (A i), ZFSet.mk_mem_iff.mpr ⟨i,PSet.Equiv.refl _⟩⟩ : ↥(ZFSet.mk (PSet.mk α A)).toSet))
      rintro ⟨y,hy⟩
      induction y using Quotient.inductionOn with
      | _ q =>
        obtain ⟨i,hi⟩ := ZFSet.mk_mem_iff.mp hy
        exact ⟨i,Subtype.ext (by first | exact Quotient.sound hi | exact (Quotient.sound hi).symm)⟩
private abbrev Idx (o : Ordinal.{0}) := Σ n : ℕ, F (n+1) × (Fin n → ↥(ZFSet.vonNeumann o).toSet)
private instance (o : Ordinal.{0}) : Small.{0} (Idx o) := by
  letI := sm (ZFSet.vonNeumann o)
  unfold Idx
  infer_instance
private noncomputable def val {o} (i : Idx o) := (wit i.2.1 (fun j => (i.2.2 j).val)).rank
private noncomputable def step (o : Ordinal.{0}) := max o (⨆ i : Shrink.{0} (Idx o), val ((equivShrink _).symm i)) + 1
private noncomputable def seq : ℕ → Ordinal.{0} | 0 => 0 | n+1 => step (seq n)
private lemma grow (n : ℕ) : seq n < seq (n+1) := lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)
private noncomputable abbrev limO := ⨆ n, seq n
private lemma below (n : ℕ) : seq n < limO := (grow n).trans_le (le_ciSup (Ordinal.bddAbove_range _) _)
private lemma stage {n} (a : Fin n → ZFSet.{0}) (ha : ∀ i, (a i).rank < limO) : ∃ m, ∀ i, (a i).rank < seq m := by
  classical
  have h : ∀ i, ∃ m, (a i).rank < seq m := fun i => by
    by_contra! bad
    exact (ha i).not_ge (ciSup_le bad)
  choose m hm using h
  exact ⟨Finset.univ.sup m, fun i => (hm i).trans_le ((strictMono_nat_of_lt_succ grow).monotone (Finset.le_sup (Finset.mem_univ i)))⟩
private lemma closedW {n} (p : F (n+1)) (a : Fin n → ZFSet.{0}) (ha : ∀ i, (a i).rank < limO) : (wit p a).rank < limO := by
  obtain ⟨m, hm⟩ := stage a ha
  let i : Idx (seq m) := ⟨n,p,fun j => ⟨a j, ZFSet.mem_vonNeumann.mpr (hm j)⟩⟩
  have h := le_ciSup (Ordinal.bddAbove_range (fun j : Shrink.{0} (Idx (seq m)) => val ((equivShrink _).symm j))) ((equivShrink _) i)
  simp only [Equiv.symm_apply_apply] at h
  apply lt_trans _ (below (m+1))
  exact lt_of_le_of_lt (h.trans (le_max_right _ _)) (Order.lt_succ _)
private lemma absF {n} (p : F n) (a : Fin n → ZFSet.{0}) (ha : ∀ i, (a i).rank < limO) : Sat (fun y => y ∈ ZFSet.vonNeumann limO) p a ↔ Sat (fun _ => True) p a := by
  induction p with
  | eq | mem | bot => rfl
  | imp p q hp hq => exact imp_congr (hp a ha) (hq a ha)
  | ex p ih =>
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,trivial,(ih _ (Fin.forall_fin_succ.mpr ⟨ZFSet.mem_vonNeumann.mp hx,ha⟩)).mp h⟩
    · rintro ⟨x,_,hx⟩
      have hw := closedW p a ha
      exact ⟨wit p a,ZFSet.mem_vonNeumann.mpr hw,(ih _ (Fin.forall_fin_succ.mpr ⟨hw,ha⟩)).mpr (Classical.epsilon_spec (p := fun y => Sat (fun _ => True) p (Fin.cons y a)) ⟨x,hx⟩)⟩
theorem OMA.solution : type_of% @OMA.S_mo_333992.main := by
  refine ⟨limO, ?_, ?_⟩
  · intro n p a ha h
    apply (absF (F.ex p) a (fun i => ZFSet.mem_vonNeumann.mp (ha i))).mpr
    obtain ⟨x,hx⟩ := h
    exact ⟨x,trivial,hx⟩
  · rintro ⟨k,hk,he⟩
    have h := Ordinal.cof_iSup_le below
    change limO.cof ≤ _ at h
    rw [← he,hk.isRegular.cof_ord,Cardinal.mk_nat] at h
    exact hk.aleph0_lt.not_ge h
