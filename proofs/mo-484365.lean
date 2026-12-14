import OMAStatements.S_mo_484365

open OMA.S_mo_484365

namespace OMA.P_mo_484365

universe u

variable {R : CommRing1.{u}}

lemma mul_zero' (r : R.α) : R.mul r R.zero = R.zero :=
  (Ideal.zeroIdeal R).smul_mem r (Ideal.zeroIdeal R).zero_mem

lemma zero_mul' (r : R.α) : R.mul R.zero r = R.zero := by
  rw [R.mul_comm, mul_zero']

lemma ext' {I J : Ideal R} (h : ∀ x, I.carrier x ↔ J.carrier x) : I = J := by
  cases I with
  | mk A ha hb hc =>
    cases J with
    | mk B hd he hf =>
      have e : A = B := funext (fun x => propext (h x))
      cases e
      rfl

def principal (x : R.α) : Ideal R where
  carrier z := ∃ r, R.mul r x = z
  zero_mem := ⟨R.zero, zero_mul' x⟩
  add_mem := by
    rintro a b ⟨r, rfl⟩ ⟨s, rfl⟩
    refine ⟨R.add r s, ?_⟩
    rw [R.mul_comm (R.add r s), R.left_distrib, R.mul_comm x r, R.mul_comm x s]
  smul_mem := by
    rintro r z ⟨s, rfl⟩
    exact ⟨R.mul r s, R.mul_assoc r s x⟩

lemma mem_principal (x : R.α) : (principal x).carrier x :=
  ⟨R.one, R.one_mul x⟩

lemma principal_le {I : Ideal R} {x : R.α} (h : I.carrier x) :
    (principal x).le I := by
  rintro z ⟨r, rfl⟩
  exact I.smul_mem r h

lemma principal_minimal {m : Ideal R} (hm : m.IsMaximal) {x : R.α}
    (hx : Ideal.IsSocleMem m x) (hn : x ≠ R.zero) :
    (principal x).IsMinimalNonZero := by
  classical
  refine ⟨⟨x, mem_principal x, hn⟩, ?_⟩
  intro K hK
  by_cases h : K.IsNonZero
  · right
    let A : Ideal R :=
      { carrier := fun r => K.carrier (R.mul r x)
        zero_mem := by rw [zero_mul']; exact K.zero_mem
        add_mem := by
          intro a b ha hb
          rw [R.mul_comm (R.add a b), R.left_distrib, R.mul_comm x a, R.mul_comm x b]
          exact K.add_mem ha hb
        smul_mem := by
          intro r a ha
          rw [R.mul_assoc]
          exact K.smul_mem r ha }
    have hmA : m.le A := by
      intro r hr
      change K.carrier (R.mul r x)
      rw [hx r hr]
      exact K.zero_mem
    have hone : A.carrier R.one := by
      by_contra hnot
      have eq := hm.2 A hmA hnot
      obtain ⟨z, hz, hzn⟩ := h
      obtain ⟨r, hr⟩ := hK z hz
      have hrA : A.carrier r := by
        change K.carrier (R.mul r x)
        rwa [hr]
      have hrm : m.carrier r := eq ▸ hrA
      exact hzn (hr.symm.trans (hx r hrm))
    have hmem : K.carrier x := by
      change K.carrier (R.mul R.one x) at hone
      rwa [R.one_mul] at hone
    exact ext' (fun z => ⟨hK z, principal_le hmem z⟩)
  · left
    apply ext'
    intro z
    change K.carrier z ↔ z = R.zero
    constructor
    · intro hz
      by_contra hnz
      exact h ⟨z, hz, hnz⟩
    · rintro rfl
      exact K.zero_mem

lemma find_socle (m I : Ideal R) (k : Nat) (x : R.α) (hx : I.carrier x)
    (hn : x ≠ R.zero) (ha : ∀ a, (m.pow k).carrier a → R.mul a x = R.zero) :
    ∃ z, I.carrier z ∧ Ideal.IsSocleMem m z ∧ z ≠ R.zero := by
  classical
  induction k generalizing x with
  | zero =>
    have h := ha R.one trivial
    rw [R.one_mul] at h
    exact False.elim (hn h)
  | succ k ih =>
    by_cases hs : Ideal.IsSocleMem m x
    · exact ⟨x, hx, hs, hn⟩
    · unfold Ideal.IsSocleMem at hs
      obtain ⟨y, hy⟩ := Classical.not_forall.mp hs
      have hym : m.carrier y := by
        by_contra hh
        exact hy (fun h => False.elim (hh h))
      have hyn : R.mul y x ≠ R.zero := fun h => hy (fun _ => h)
      apply ih (R.mul y x) (I.smul_mem y hx) hyn
      intro a ha'
      have h := ha (R.mul y a) (Ideal.ProdMem.gen hym ha')
      rw [← R.mul_assoc, R.mul_comm a y]
      exact h

end OMA.P_mo_484365

open OMA.P_mo_484365

theorem OMA.solution : type_of% @OMA.S_mo_484365.main := by
  classical
  intro R m n _ hm hnil
  let E := m.pow n
  have sub : ∀ x, E.carrier x → Ideal.IsSocleMem m x := by
    intro x hx y hy
    have h : (m.pow (n + 1)).carrier (R.mul y x) := Ideal.ProdMem.gen hy hx
    rw [hnil] at h
    exact h
  have find : ∀ I : Ideal R, I.IsNonZero →
      ∃ z, I.carrier z ∧ Ideal.IsSocleMem m z ∧ z ≠ R.zero := by
    rintro I ⟨x, hx, hn⟩
    apply find_socle m I (n + 1) x hx hn
    intro a ha
    rw [hnil] at ha
    change a = R.zero at ha
    rw [ha, zero_mul']
  have eq_of_min : (∀ J : Ideal R, J.IsMinimalNonZero → J.le E) →
      ∀ x, Ideal.IsSocleMem m x ↔ E.carrier x := by
    intro h x
    refine ⟨?_, sub x⟩
    intro hs
    by_cases hz : x = R.zero
    · rw [hz]; exact E.zero_mem
    · exact h (principal x) (principal_minimal hm.1 hs hz) x (mem_principal x)
  have ess_to_min : E.IsEssential → ∀ J : Ideal R, J.IsMinimalNonZero → J.le E := by
    intro he J hj
    obtain ⟨z, hz, hez, hn⟩ := he J hj.1
    rcases hj.2 (principal z) (principal_le hz) with h | h
    · have hh := mem_principal z
      rw [h] at hh
      exact False.elim (hn hh)
    · rw [← h]
      exact principal_le hez
  have eq_to_ess : (∀ x, Ideal.IsSocleMem m x ↔ E.carrier x) → E.IsEssential := by
    intro h I hi
    obtain ⟨z, hz, hs, hn⟩ := find I hi
    exact ⟨z, hz, (h z).mp hs, hn⟩
  exact ⟨⟨eq_to_ess, fun h => eq_of_min (ess_to_min h)⟩,
    ⟨fun h => ess_to_min (eq_to_ess h), eq_of_min⟩⟩
