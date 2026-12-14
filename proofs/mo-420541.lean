import OMAStatements.S_mo_420541
import Mathlib

open OMA.S_mo_420541
open Finset
open scoped BigOperators Matrix

namespace OMA.P_mo_420541

lemma fs {R : Type} [CommRing R] (n : Nat) (f : Fin n → R) :
    finSum n f = ∑ j, f j := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

lemma mv {R : Type} [CommRing R] {n : Nat} (A : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) : matVec A v = A *ᵥ v := by
  funext i
  exact fs _ _

lemma mp {R : Type} [CommRing R] {n : Nat} (A : Matrix (Fin n) (Fin n) R)
    (m : Nat) : matPow A m = A ^ m := by
  induction m with
  | zero =>
    funext i j
    simp [matPow, matId, Matrix.one_apply]
  | succ m ih =>
    change matMul (matPow A m) A = A ^ (m + 1)
    rw [pow_succ]
    have he : matPow A m = (A ^ m : Matrix (Fin n) (Fin n) R) := ih
    rw [he]
    funext i j
    exact fs _ _

lemma p1 {R : Type} [CommRing R] (h1 : (1 : R) ≠ 0)
    (hz : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) :
    (∀ (n s : Nat) (N : Fin n → Fin n → R) (V : Fin (s + 1) → (Fin n → R) → Prop),
        IsPartialFlag V → InFlagFiber1 N V → InFlagFiber2 N V) ∧
    (∀ (n s : Nat) (N : Fin n → Fin n → R) (V : Fin (s + 1) → (Fin n → R) → Prop),
        IsPartialFlag V → InFlagFiber1 N V → ∀ v i, matVec (matPow N s) v i = 0) ∧
    (∀ (n m : Nat) (N : Fin n → Fin n → R),
        IsUpperTri N → (∀ i j, matPow N m i j = 0) → IsStrictlyUpperTri N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n s N V H F k v hv
    obtain ⟨a,b,c⟩ := H
    rcases k with ⟨k,hk⟩
    cases k with
    | zero =>
      apply (a _).2
      have hv0 := (a v).1 hv
      intro i
      simp [matVec, fs, hv0]
    | succ k => exact c ⟨k, by omega⟩ _ (F ⟨k, by omega⟩ v hv)
  · intro n s N V H F v i
    obtain ⟨a,b,c⟩ := H
    let A : Matrix (Fin n) (Fin n) R := N
    have hh : ∀ t (ht : t ≤ s), V ⟨s-t, by omega⟩ (matVec (matPow N t) v) := by
      intro t
      induction t with
      | zero =>
        intro ht
        simpa using b (matVec (matPow N 0) v)
      | succ t ih =>
        intro ht
        have e : s - t = s - (t+1) + 1 := by omega
        have hv := ih (by omega)
        have hv' : V ⟨s-(t+1)+1, by omega⟩ (matVec (matPow N t) v) := by
          convert hv using 2 <;> omega
        have hf := F ⟨s-(t+1), by omega⟩ _ hv'
        have he : matVec (matPow N (t+1)) v = matVec N (matVec (matPow N t) v) := by
          change matVec (matPow A (t+1)) v = matVec A (matVec (matPow A t) v)
          rw [mp, mp, mv, mv, mv, pow_succ', Matrix.mulVec_mulVec]
        rwa [he]
    exact (a _).1 (by simpa using hh s (le_refl s)) i
  · intro n m N hu hn i j hij
    have ht : ∀ t, IsUpperTri (matPow N t) ∧ ∀ k, matPow N t k k = N k k ^ t := by
      intro t
      induction t with
      | zero =>
        constructor
        · intro k l h
          simp [matPow, matId, show k ≠ l from by intro e; subst l; omega]
        · intro k
          simp [matPow, matId]
      | succ t ih =>
        obtain ⟨hup, hd⟩ := ih
        constructor
        · intro k l h
          rw [matPow, matMul, fs]
          apply Finset.sum_eq_zero
          intro x hx
          by_cases h' : x.val < k.val
          · simp [hup k x h']
          · simp [hu x l (by omega)]
        · intro k
          rw [matPow, matMul, fs, Finset.sum_eq_single k]
          · rw [hd, pow_succ]
          · intro x hx hne
            have hv : x.val ≠ k.val := fun h => hne (Fin.ext h)
            by_cases h' : x.val < k.val
            · simp [hup k x h']
            · simp [hu x k (by omega)]
          · simp
    by_cases h : j.val < i.val
    · exact hu _ _ h
    have he : j = i := Fin.ext (by omega)
    subst j
    have hp : N i i ^ m = 0 := (ht m).2 i ▸ hn i i
    by_contra hne
    have hh : ∀ t, N i i ^ t ≠ 0 := by
      intro t
      induction t with
      | zero => simpa using h1
      | succ t ih => exact fun h => (hz _ _ (by simpa [pow_succ] using h)).elim ih hne
    exact hh m hp

lemma jordan {R : Type} [CommRing R] {n : Nat} (v : Fin n → R) (i : Fin n) :
    matVec (jordanBlock R n) v i =
      if h : i.val + 1 < n then v ⟨i.val+1,h⟩ else 0 := by
  rw [matVec, fs]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.val+1,h⟩]
    · simp [jordanBlock]
    · intro j hj hne
      have hn : i.val + 1 ≠ j.val := fun e => hne (Fin.ext e.symm)
      simp [jordanBlock, hn]
    · simp
  · apply Finset.sum_eq_zero
    intro j hj
    simp [jordanBlock, show i.val + 1 ≠ j.val by omega]

lemma maxiff {R : Type} [CommRing R] {n : Nat} (N : Fin n → Fin n → R)
    (W : (Fin n → R) → Prop) :
    InFlagFiber1 N (maxParabolicFlag W) ↔
      ((∀ v, W v → ∀ i, matVec N v i = 0) ∧ (∀ w, W (matVec N w))) := by
  constructor
  · intro h
    exact ⟨h 0, fun w => h 1 w trivial⟩
  · rintro ⟨a,b⟩ k v hv
    fin_cases k
    · exact a v hv
    · exact b v

lemma jordansep {R : Type} [CommRing R] (h1 : (1 : R) ≠ 0) (n k : Nat) (hn : 3 ≤ n) :
    (∀ W : (Fin n → R) → Prop, ¬ InFlagFiber1 (jordanBlock R n) (maxParabolicFlag W)) ∧
        InFlagFiber2 (jordanBlock R n) (maxParabolicFlag (stdSubspace n k)) := by
  constructor
  · intro W h
    obtain ⟨a,b⟩ := (maxiff _ _).1 h
    let w : Fin n → R := fun _ => 1
    have hz := a _ (b w) ⟨0,by omega⟩
    rw [jordan, dif_pos (by simp; omega), jordan, dif_pos (by simp; omega)] at hz
    exact h1 hz
  · intro i v hv
    fin_cases i
    · change ∀ j, matVec (jordanBlock R n) v j = 0
      intro j
      rw [jordan]
      split_ifs
      · exact hv _
      · rfl
    · change ∀ j : Fin n, k ≤ j.val → matVec (jordanBlock R n) v j = 0
      intro j hj
      rw [jordan]
      split_ifs
      · exact hv _ (by simp; omega)
      · rfl
    · trivial

lemma j3 {R : Type} [CommRing R] (v : Fin 3 → R) :
    matVec (jordanBlock R 3) v = ![v 1,v 2,0] := by
  funext i
  fin_cases i <;> simp [jordan]

lemma e3 {R : Type} [CommRing R] (v : Fin 3 → R) :
    matVec (elemE01 R) v = ![v 1,0,0] := by
  funext i
  fin_cases i <;> simp [matVec, fs, Fin.sum_univ_three, elemE01]

lemma z3 {R : Type} [CommRing R] (v : Fin 3 → R) :
    matVec (zeroMat3 R) v = 0 := by
  funext i
  simp [matVec, fs, zeroMat3]

lemma eq3 {R : Type} (v : Fin 3 → R) : ![v 0,v 1,v 2] = v := by
  funext i
  fin_cases i <;> simp

lemma count {q : Nat} [CommRing (Fin q)] (P : (Fin 3 → Fin q) → Prop)
    {T : Type} [Fintype T] (f : T → (Fin 3 → Fin q))
    (hf : Function.Injective f) (hs : ∀ v, (∃ t, f t = v) ↔ IsNormLine3 v ∧ P v) :
    ExactLineCount P (Fintype.card T) := by
  classical
  let S := Finset.univ.map ⟨f,hf⟩
  refine ⟨S.toList, by simp [S], S.nodup_toList, ?_⟩
  intro v
  simpa [S] using hs v

def allFun {R : Type} [CommRing R] : (R × R) ⊕ R ⊕ Unit → (Fin 3 → R)
  | .inl (a,b) => ![1,a,b]
  | .inr (.inl b) => ![0,1,b]
  | .inr (.inr _) => ![0,0,1]

lemma injAll {R : Type} [CommRing R] (h1 : (1:R) ≠ 0) :
    Function.Injective (allFun (R := R)) := by
  intro a b h
  have h0 := congrFun h (0 : Fin 3)
  have h2 := congrFun h (1 : Fin 3)
  have h3 := congrFun h (2 : Fin 3)
  rcases a with ⟨x,y⟩| (x|⟨⟩) <;> rcases b with ⟨x',y'⟩| (x'|⟨⟩) <;>
    simp_all [allFun,h1, Ne.symm h1]

lemma normAll {R : Type} [CommRing R] (v : Fin 3 → R) :
    (∃ t, allFun t = v) ↔ IsNormLine3 v := by
  constructor
  · rintro ⟨t,rfl⟩
    rcases t with ⟨a,b⟩| (a|⟨⟩) <;> simp [IsNormLine3,allFun]
  · intro h
    rcases h with a | ⟨a,b⟩ | ⟨a,b,c⟩
    · change v 0 = 1 at a
      exact ⟨.inl (v 1,v 2), by simpa [allFun,a] using eq3 v⟩
    · change v 0 = 0 at a
      change v 1 = 1 at b
      exact ⟨.inr (.inl (v 2)), by simpa [allFun,a,b] using eq3 v⟩
    · change v 0 = 0 at a
      change v 1 = 0 at b
      change v 2 = 1 at c
      exact ⟨.inr (.inr ()), by simpa [allFun,a,b,c] using eq3 v⟩

end OMA.P_mo_420541

open OMA.P_mo_420541

namespace OMA.P_mo_420541

lemma nozero {R : Type} [CommRing R] (h : IsFieldRing R) (a b : R)
    (hab : a*b = 0) : a = 0 ∨ b = 0 := by
  rcases h.2 a with ha | ⟨x,hx⟩
  · exact Or.inl ha
  · right
    calc
      b = (a*x)*b := by rw [hx, one_mul]
      _ = x*(a*b) := by ring
      _ = 0 := by simp [hab]

lemma zero1 {R : Type} [CommRing R] (v : Fin 3 → R) : InLineFiber1 (zeroMat3 R) v := by
  constructor
  · simp [z3]
  · intro w
    exact ⟨0, by simp [z3]⟩

lemma zero2 {R : Type} [CommRing R] (v : Fin 3 → R) : InLineFiber2 (zeroMat3 R) v :=
  ⟨0, by simp [z3]⟩

lemma e1 {R : Type} [CommRing R] (h : IsFieldRing R) (v : Fin 3 → R) :
    IsNormLine3 v ∧ InLineFiber1 (elemE01 R) v ↔ v = ![1,0,0] := by
  constructor
  · rintro ⟨hn,hk,hi⟩
    obtain ⟨c,hc⟩ := hi ![0,1,0]
    have a := hc 0
    have b := hc 2
    simp [e3] at a b
    have hc0 : c ≠ 0 := by intro he; simp [he,h.1] at a
    have hv0 : v 0 ≠ 0 := by intro he; simp [he,h.1] at a
    have hv1 : v 1 = 0 := by simpa [e3] using hk 0
    have hv2 := (nozero h c (v 2) b.symm).resolve_left hc0
    have hv : v 0 = 1 := by
      rcases hn with ha | ⟨ha,_⟩ | ⟨ha,_⟩
      · exact ha
      · exact (hv0 ha).elim
      · exact (hv0 ha).elim
    rw [← eq3 v, hv,hv1,hv2]
  · intro hv
    subst v
    refine ⟨by simp [IsNormLine3], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [e3]
    · intro w
      refine ⟨w 1, ?_⟩
      intro i
      fin_cases i <;> simp [e3]

lemma e2 {R : Type} [CommRing R] (h : IsFieldRing R) (v : Fin 3 → R) :
    IsNormLine3 v ∧ InLineFiber2 (elemE01 R) v ↔
      v 1 = 0 ∧ (v 0 = 1 ∨ (v 0 = 0 ∧ v 2 = 1)) := by
  constructor
  · rintro ⟨hn,c,hc⟩
    have a := hc 0
    have b := hc 1
    simp [e3] at a b
    have hv1 : v 1 = 0 := by
      rcases nozero h c (v 1) b.symm with he | he
      · simpa [he] using a
      · exact he
    refine ⟨hv1,?_⟩
    rcases hn with ha | ⟨ha,hb⟩ | ⟨ha,hb,hc⟩
    · exact Or.inl ha
    · exact (h.1 (hb.symm.trans hv1)).elim
    · exact Or.inr ⟨ha,hc⟩
  · rintro ⟨a,b⟩
    refine ⟨?_,0,?_⟩
    · rcases b with b | ⟨b,c⟩
      · exact Or.inl b
      · exact Or.inr (Or.inr ⟨b,a,c⟩)
    · intro i
      fin_cases i <;> simp [e3,a]

lemma j1 {R : Type} [CommRing R] (h : IsFieldRing R) (v : Fin 3 → R) :
    ¬ InLineFiber1 (jordanBlock R 3) v := by
  rintro ⟨hk,hi⟩
  have hv : v 1 = 0 := by simpa [j3] using hk 0
  obtain ⟨c,hc⟩ := hi ![0,0,1]
  have a := hc 1
  simp [j3,hv,h.1] at a

lemma j2 {R : Type} [CommRing R] (h : IsFieldRing R) (v : Fin 3 → R) :
    IsNormLine3 v ∧ InLineFiber2 (jordanBlock R 3) v ↔ v = ![1,0,0] := by
  constructor
  · rintro ⟨hn,c,hc⟩
    have a := hc 0
    have b := hc 1
    have d := hc 2
    simp [j3] at a b d
    have hv2 : v 2 = 0 := by
      rcases nozero h c (v 2) d.symm with he | he
      · simpa [he] using b
      · exact he
    have hv1 : v 1 = 0 := by
      rcases nozero h c (v 1) (by rw [← b,hv2]) with he | he
      · simpa [he] using a
      · exact he
    have hv0 : v 0 = 1 := by
      rcases hn with ha | ⟨ha,hb⟩ | ⟨ha,hb,hc⟩
      · exact ha
      · exact (h.1 (hb.symm.trans hv1)).elim
      · exact (h.1 (hc.symm.trans hv2)).elim
    rw [← eq3 v,hv0,hv1,hv2]
  · intro hv
    subst v
    refine ⟨by simp [IsNormLine3], 0, ?_⟩
    intro i
    fin_cases i <;> simp [j3]

lemma oneCount {q : Nat} [CommRing (Fin q)] (P : (Fin 3 → Fin q) → Prop)
    (hp : ∀ v, IsNormLine3 v ∧ P v ↔ v = ![1,0,0]) : ExactLineCount P 1 := by
  refine ⟨[![1,0,0]], rfl, by simp, ?_⟩
  intro v
  simp [hp]

lemma twoCount {q : Nat} [CommRing (Fin q)] (h : IsFieldRing (Fin q)) :
    ExactLineCount (InLineFiber2 (elemE01 (Fin q))) (q+1) := by
  let f : Fin q ⊕ Unit → Fin 3 → Fin q := fun t =>
    match t with
    | .inl a => ![1,0,a]
    | .inr _ => ![0,0,1]
  have hf : Function.Injective f := by
    intro a b hab
    have h0 := congrFun hab (0 : Fin 3)
    have h2 := congrFun hab (2 : Fin 3)
    rcases a with x|⟨⟩ <;> rcases b with y|⟨⟩ <;>
      simp_all [f,h.1,Ne.symm h.1]
  have hh : ∀ v, (∃ t, f t = v) ↔ IsNormLine3 v ∧ InLineFiber2 (elemE01 (Fin q)) v := by
    intro v
    rw [e2 h]
    constructor
    · rintro ⟨t,rfl⟩
      rcases t with a|⟨⟩ <;> simp [f]
    · rintro ⟨a,b|⟨b,c⟩⟩
      · exact ⟨.inl (v 2), by simpa [f,a,b] using eq3 v⟩
      · exact ⟨.inr (), by simpa [f,a,b,c] using eq3 v⟩
  simpa using count _ f hf hh

lemma allCount {q : Nat} [CommRing (Fin q)] (h : IsFieldRing (Fin q))
    (P : (Fin 3 → Fin q) → Prop) (hp : ∀ v, P v) :
    ExactLineCount P (q*q+q+1) := by
  have hc := count P allFun (injAll h.1) (fun v => by simpa [hp v] using normAll v)
  simpa [Nat.add_assoc] using hc

lemma qb (q : Nat) : qBinom q 3 1 = q*q+q+1 ∧ qBinom q 2 1 = q+1 ∧ qBinom q 1 0 = 1 := by
  simp [qBinom,pow_succ]
  ring

end OMA.P_mo_420541

theorem OMA.solution : type_of% @OMA.S_mo_420541.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R inst h1 hz
    exact p1 h1 hz
  · intro R inst h1
    exact ⟨fun _ => maxiff, jordansep h1⟩
  · intro q inst h
    obtain ⟨a,b,c⟩ := qb q
    refine ⟨a,b,c,?_,?_,?_,?_,?_,?_⟩
    · rw [a]; exact allCount h _ zero1
    · rw [a]; exact allCount h _ zero2
    · rw [c]; exact oneCount _ (e1 h)
    · rw [b]; exact twoCount h
    · refine ⟨[],rfl,by simp,?_⟩
      intro v
      simp [j1 h]
    · exact oneCount _ (j2 h)
  · refine ⟨Fin.instCommRing 2, ?_, by rfl, by rfl, by rfl⟩
    constructor
    · decide
    · intro x
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr ⟨1,rfl⟩
