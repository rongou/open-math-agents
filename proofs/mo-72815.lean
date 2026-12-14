import OMAStatements.S_mo_72815
import Mathlib

-- Problem: mo-72815
-- Upstream: https://mathoverflow.net/questions/72815
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_72815
open OMA.S_mo_72815

variable {R : CommRingData} {t : R.Carrier} {N : Nat}

def prev (_hN : 0 < N) (j : Fin N) : Fin N :=
  if hj : j.val = 0 then ⟨N - 1, by omega⟩ else ⟨j.val - 1, by omega⟩

theorem next_val (hN : 0 < N) (i : Fin N) :
    (cycNext hN i).val = if i.val + 1 = N then 0 else i.val + 1 := by
  unfold cycNext
  split
  · rename_i h
    simp [h]
  · rename_i h
    apply Nat.mod_eq_of_lt
    omega

theorem next_prev (hN : 0 < N) (j : Fin N) : cycNext hN (prev hN j) = j := by
  apply Fin.ext
  rw [next_val]
  unfold prev
  split <;> rename_i h
  · change (if N - 1 + 1 = N then 0 else N - 1 + 1) = j.val
    split <;> omega
  · change (if j.val - 1 + 1 = N then 0 else j.val - 1 + 1) = j.val
    split <;> omega

theorem prev_next (hN : 0 < N) (i : Fin N) : prev hN (cycNext hN i) = i := by
  apply Fin.ext
  by_cases hi : i.val + 1 = N
  · have hh : (cycNext hN i).val = 0 := by rw [next_val, if_pos hi]
    simp [prev, hh]
    omega
  · have hh : (cycNext hN i).val = i.val + 1 := by rw [next_val, if_neg hi]
    simp [prev, hh]

theorem next_inj (hN : 0 < N) : Function.Injective (cycNext hN) :=
  fun _ _ h => by simpa only [prev_next] using congrArg (prev hN) h

theorem shift_val (hN : 0 < N) (k : Nat) (i : Fin N) :
    (cycShift hN k i).val = (i.val + k) % N := by
  induction k with
  | zero => simp [cycShift, Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    simp only [cycShift, cycNext, ih]
    rw [Nat.mod_add_mod]
    rfl

theorem shift_cycle (hN : 0 < N) (i : Fin N) : cycShift hN N i = i := by
  apply Fin.ext
  rw [shift_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

variable {hN : 0 < N}

theorem embed_self (E : Fin N → RMod R) (i : Fin N) (x : (E i).Carrier) :
    embed E i x i = x := by simp [embed]

theorem embed_other (E : Fin N → RMod R) (i j : Fin N) (x : (E i).Carrier) (h : i ≠ j) :
    embed E i x j = (E j).zero := by simp [embed, h]

theorem embed_zero (E : Fin N → RMod R) (i : Fin N) :
    embed E i (E i).zero = (directSum E).zero := by
  funext j
  by_cases h : i = j
  · subst j
    simp [embed, directSum]
  · simp [embed, h, directSum]

theorem embed_add (E : Fin N → RMod R) (i : Fin N) (x y : (E i).Carrier) :
    embed E i ((E i).add x y) = (directSum E).add (embed E i x) (embed E i y) := by
  funext j
  by_cases h : i = j
  · subst j
    simp [embed, directSum]
  · simp [embed, directSum, h, (E j).zero_add]

theorem embed_smul (E : Fin N → RMod R) (i : Fin N) (r : R.Carrier) (x : (E i).Carrier) :
    embed E i ((E i).smul r x) = (directSum E).smul r (embed E i x) := by
  funext j
  by_cases h : i = j
  · subst j
    simp [embed, directSum]
  · simp [embed, directSum, h, (E j).smul_zero]

theorem transport_zero (E : Fin N → RMod R) {i j : Fin N} (h : i = j) :
    h ▸ (E i).zero = (E j).zero := by subst j; rfl

theorem transport_add (E : Fin N → RMod R) {i j : Fin N} (h : i = j)
    (x y : (E i).Carrier) : h ▸ (E i).add x y = (E j).add (h ▸ x) (h ▸ y) := by
  subst j
  rfl

theorem transport_smul (E : Fin N → RMod R) {i j : Fin N} (h : i = j)
    (r : R.Carrier) (x : (E i).Carrier) :
    h ▸ (E i).smul r x = (E j).smul r (h ▸ x) := by
  subst j
  rfl

def makeU (E : Fin N → RMod R)
    (a : ∀ i, RModHom R (E i) (E (cycNext hN i))) :
    RModHom R (directSum E) (directSum E) where
  toFun s j := (next_prev hN j) ▸ (a (prev hN j)).toFun (s (prev hN j))
  map_zero := by
    funext j
    change (next_prev hN j) ▸ (a (prev hN j)).toFun ((E (prev hN j)).zero) = (E j).zero
    rw [(a _).map_zero]
    exact transport_zero E (next_prev hN j)
  map_add x y := by
    funext j
    change (next_prev hN j) ▸ (a (prev hN j)).toFun ((E _).add (x _) (y _)) =
      (E j).add ((next_prev hN j) ▸ (a (prev hN j)).toFun (x _))
        ((next_prev hN j) ▸ (a (prev hN j)).toFun (y _))
    rw [(a _).map_add]
    exact transport_add E (next_prev hN j) _ _
  map_smul r x := by
    funext j
    change (next_prev hN j) ▸ (a (prev hN j)).toFun ((E _).smul r (x _)) =
      (E j).smul r ((next_prev hN j) ▸ (a (prev hN j)).toFun (x _))
    rw [(a _).map_smul]
    exact transport_smul E (next_prev hN j) _ _

theorem makeU_next (E : Fin N → RMod R)
    (a : ∀ i, RModHom R (E i) (E (cycNext hN i))) (s : (directSum E).Carrier) (i : Fin N) :
    (makeU E a).toFun s (cycNext hN i) = (a i).toFun (s i) := by
  change (next_prev hN (cycNext hN i)) ▸
    (a (prev hN (cycNext hN i))).toFun (s (prev hN (cycNext hN i))) = (a i).toFun (s i)
  have aux (j : Fin N) (he : j = i) :
      (congrArg (cycNext hN) he) ▸ (a j).toFun (s j) = (a i).toFun (s i) := by
    subst j
    rfl
  exact aux _ (prev_next hN i)

theorem iter_eval (E : Fin N → RMod R)
    (a : ∀ i, RModHom R (E i) (E (cycNext hN i)))
    (u : (directSum E).Carrier → (directSum E).Carrier)
    (hu : ∀ s i, u s (cycNext hN i) = (a i).toFun (s i))
    (k : Nat) (i : Fin N) (s : (directSum E).Carrier) :
    iterFun u k s (cycShift hN k i) = parIter hN E a k i (s i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterFun, cycShift, parIter]
    rw [hu, ih]

def fromPar (P : ParObj R t hN) : OrbObj R t hN where
  piece := P.piece
  uOp := makeU P.piece P.trans
  uOp_deg1 := by
    intro i x j h
    have hn : cycNext hN (prev hN j) = j := next_prev hN j
    have hne : i ≠ prev hN j := by
      intro he
      exact h (by rw [he, hn])
    change (makeU P.piece P.trans).toFun (embed P.piece i x) j = _
    rw [← hn]
    rw [makeU_next]
    rw [embed_other _ _ _ _ hne, (P.trans _).map_zero]
  uOp_pow_N := by
    intro s
    funext i
    have h := iter_eval P.piece P.trans _ (makeU_next P.piece P.trans) N i s
    have hc := P.cycle_eq_t i (s i) (shift_cycle hN i)
    have aux (j : Fin N) (he : j = i) (v : (P.piece j).Carrier)
        (hv : iterFun (makeU P.piece P.trans).toFun N s j = v)
        (hv' : he ▸ v = (P.piece i).smul t (s i)) :
        iterFun (makeU P.piece P.trans).toFun N s i = (P.piece i).smul t (s i) := by
      subst j
      exact hv.trans hv'
    exact aux _ (shift_cycle hN i) _ h hc

def getA (A : OrbObj R t hN) (i : Fin N) :
    RModHom R (A.piece i) (A.piece (cycNext hN i)) where
  toFun x := A.uOp.toFun (embed A.piece i x) (cycNext hN i)
  map_zero := by rw [embed_zero, A.uOp.map_zero]; rfl
  map_add x y := by rw [embed_add, A.uOp.map_add]; rfl
  map_smul r x := by rw [embed_smul, A.uOp.map_smul]; rfl


def restrictSet (E : Fin N → RMod R) (s : (directSum E).Carrier)
    (T : Finset (Fin N)) : (directSum E).Carrier :=
  fun i => if i ∈ T then s i else (E i).zero

theorem restrict_empty (E : Fin N → RMod R) (s : (directSum E).Carrier) :
    restrictSet E s ∅ = (directSum E).zero := by
  funext j
  simp [restrictSet, directSum]

theorem restrict_insert (E : Fin N → RMod R) (s : (directSum E).Carrier)
    (T : Finset (Fin N)) (a : Fin N) (ha : a ∉ T) :
    restrictSet E s (insert a T) =
      (directSum E).add (embed E a (s a)) (restrictSet E s T) := by
  funext j
  change (if j ∈ insert a T then s j else (E j).zero) =
    (E j).add (embed E a (s a) j) (restrictSet E s T j)
  by_cases h : j = a
  · subst j
    simp [embed, restrictSet, ha, (E a).add_comm, (E a).zero_add]
  · rw [embed_other _ _ _ _ (Ne.symm h), (E j).zero_add]
    simp [restrictSet, h]

theorem getA_restrict (A : OrbObj R t hN) (s : (directSum A.piece).Carrier)
    (i : Fin N) (T : Finset (Fin N)) :
    A.uOp.toFun (restrictSet A.piece s T) (cycNext hN i) =
      if i ∈ T then (getA A i).toFun (s i) else (A.piece (cycNext hN i)).zero := by
  induction T using Finset.induction_on with
  | empty => rw [restrict_empty, A.uOp.map_zero]; simp [directSum]
  | @insert a T ha ih =>
    rw [restrict_insert _ _ _ _ ha, A.uOp.map_add]
    change (A.piece (cycNext hN i)).add
      (A.uOp.toFun (embed A.piece a (s a)) (cycNext hN i))
      (A.uOp.toFun (restrictSet A.piece s T) (cycNext hN i)) = _
    rw [ih]
    by_cases h : i = a
    · subst a
      simp [getA, ha, (A.piece (cycNext hN i)).add_comm, (A.piece (cycNext hN i)).zero_add]
    · rw [A.uOp_deg1 a (s a) (cycNext hN i) (fun he => h (next_inj hN he))]
      simp [h, (A.piece (cycNext hN i)).zero_add]

theorem getA_eval (A : OrbObj R t hN) (s : (directSum A.piece).Carrier) (i : Fin N) :
    A.uOp.toFun s (cycNext hN i) = (getA A i).toFun (s i) := by
  have h := getA_restrict A s i Finset.univ
  have he : restrictSet A.piece s Finset.univ = s := by
    funext j
    simp [restrictSet]
  simpa only [he, Finset.mem_univ, if_true] using h

def fromOrb (A : OrbObj R t hN) : ParObj R t hN where
  piece := A.piece
  trans := getA A
  cycle_eq_t := by
    intro i x h
    let s : (directSum A.piece).Carrier := embed A.piece i x
    have hi := iter_eval A.piece (getA A) A.uOp.toFun (getA_eval A) N i s
    have hs : s i = x := embed_self _ _ _
    rw [hs] at hi
    have hp := congrFun (A.uOp_pow_N s) i
    rw [hs] at hp
    have aux (j : Fin N) (he : j = i) (v : (A.piece j).Carrier)
        (hv : iterFun A.uOp.toFun N s j = v) :
        he ▸ v = (A.piece i).smul t x := by
      subst j
      exact hv.symm.trans hp
    exact aux _ h _ hi

theorem hom_ext {M L : RMod R} (f g : RModHom R M L)
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem par_obj_ext (P : ParObj R t hN)
    (a : ∀ i, RModHom R (P.piece i) (P.piece (cycNext hN i)))
    (c : ∀ (i : Fin N) (x : (P.piece i).Carrier) (h : cycShift hN N i = i),
      h ▸ parIter hN P.piece a N i x = (P.piece i).smul t x)
    (h : a = P.trans) :
    (⟨P.piece, a, c⟩ : ParObj R t hN) = P := by
  cases P
  cases h
  rfl

theorem orb_obj_ext (A : OrbObj R t hN)
    (u : RModHom R (directSum A.piece) (directSum A.piece))
    (d : ∀ (i : Fin N) (x : (A.piece i).Carrier) (j : Fin N),
      j ≠ cycNext hN i → u.toFun (embed A.piece i x) j = (A.piece j).zero)
    (p : ∀ s, iterFun u.toFun N s = fun i => (A.piece i).smul t (s i))
    (h : u = A.uOp) :
    (⟨A.piece, u, d, p⟩ : OrbObj R t hN) = A := by
  cases A
  cases h
  rfl

theorem fromOrb_fromPar (P : ParObj R t hN) : fromOrb (fromPar P) = P := by
  apply par_obj_ext
  funext i
  apply hom_ext
  funext x
  change (P.piece i).Carrier at x
  change (makeU P.piece P.trans).toFun (embed P.piece i x) (cycNext hN i) = _
  rw [makeU_next, embed_self]

theorem fromPar_fromOrb (A : OrbObj R t hN) : fromPar (fromOrb A) = A := by
  apply orb_obj_ext
  apply hom_ext
  funext s j
  change (directSum A.piece).Carrier at s
  rw [← next_prev hN j]
  change (makeU A.piece (getA A)).toFun s (cycNext hN (prev hN j)) = _
  rw [makeU_next, getA_eval]


def mapPar {P Q : ParObj R t hN} (f : ParHom P Q) : OrbHom (fromPar P) (fromPar Q) where
  comp := f.comp
  comm_u := by
    intro s j
    change (directSum P.piece).Carrier at s
    change (f.comp j).toFun ((makeU P.piece P.trans).toFun s j) =
      (makeU Q.piece Q.trans).toFun (fun i => (f.comp i).toFun (s i)) j
    rw [← next_prev hN j]
    let i := prev hN j
    let v : (directSum Q.piece).Carrier := fun i => (f.comp i).toFun (s i)
    exact (congrArg (f.comp (cycNext hN i)).toFun
      (makeU_next P.piece P.trans s i)).trans
      ((f.comm i (s i)).trans (makeU_next Q.piece Q.trans v i).symm)

def mapOrb {A B : OrbObj R t hN} (f : OrbHom A B) : ParHom (fromOrb A) (fromOrb B) where
  comp := f.comp
  comm := by
    intro i x
    change (A.piece i).Carrier at x
    have h := f.comm_u (embed A.piece i x) (cycNext hN i)
    let v : (directSum B.piece).Carrier := fun j => (f.comp j).toFun (embed A.piece i x j)
    have hh := h.trans (getA_eval B v i)
    change (f.comp (cycNext hN i)).toFun (A.uOp.toFun (embed A.piece i x) (cycNext hN i)) =
      (getA B i).toFun ((f.comp i).toFun (embed A.piece i x i)) at hh
    rw [embed_self] at hh
    exact hh

def liftOrb {P Q : ParObj R t hN} (f : OrbHom (fromPar P) (fromPar Q)) : ParHom P Q where
  comp := f.comp
  comm := by
    intro i x
    have h := f.comm_u (embed P.piece i x) (cycNext hN i)
    change (f.comp (cycNext hN i)).toFun
      ((makeU P.piece P.trans).toFun (embed P.piece i x) (cycNext hN i)) =
      (makeU Q.piece Q.trans).toFun
        (fun j => (f.comp j).toFun (embed P.piece i x j)) (cycNext hN i) at h
    let v : (directSum Q.piece).Carrier := fun j => (f.comp j).toFun (embed P.piece i x j)
    have hh := (congrArg (f.comp (cycNext hN i)).toFun
        (makeU_next P.piece P.trans (embed P.piece i x) i)).symm.trans
      (h.trans (makeU_next Q.piece Q.trans v i))
    change (f.comp (cycNext hN i)).toFun ((P.trans i).toFun (embed P.piece i x i)) =
      (Q.trans i).toFun ((f.comp i).toFun (embed P.piece i x i)) at hh
    rw [embed_self] at hh
    exact hh

theorem par_hom_ext {P Q : ParObj R t hN} (f g : ParHom P Q)
    (h : f.comp = g.comp) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem shift_inj (hN : 0 < N) (i : Fin N) :
    Function.Injective (fun m : Fin N => cycShift hN m.val i) := by
  intro a b h
  have hv := congrArg Fin.val h
  change (cycShift hN a.val i).val = (cycShift hN b.val i).val at hv
  rw [shift_val, shift_val] at hv
  have he : Nat.ModEq N (i.val + a.val) (i.val + b.val) := hv
  have he' := he.add_left_cancel' i.val
  apply Fin.ext
  change a.val % N = b.val % N at he'
  simpa only [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using he'

theorem shift_hits (hN : 0 < N) (i k : Fin N) :
    ∃ m : Fin N, cycShift hN m.val i = k :=
  Finite.surjective_of_injective (shift_inj hN i) k

def twistA (E : RMod R) (k : Fin N) (i : Fin N) :
    RModHom R ((fun _ : Fin N => E) i) ((fun _ : Fin N => E) (cycNext hN i)) where
  toFun x := if i = k then E.smul t x else x
  map_zero := by
    split <;> simp only [E.smul_zero]
  map_add x y := by
    by_cases h : i = k <;> simp [h, E.smul_add]
  map_smul r x := by
    by_cases h : i = k
    · simp only [h, if_true, ← E.mul_smul]
      rw [R.mul_comm t r]
    · simp [h]

theorem twist_iter (E : RMod R) (k i : Fin N) (l : Nat) (hl : l ≤ N) (x : E.Carrier) :
    parIter hN (fun _ => E) (twistA (hN := hN) (t := t) E k) l i x =
      if ∃ m < l, cycShift hN m i = k then E.smul t x else x := by
  classical
  induction l with
  | zero => simp [parIter]
  | succ l ih =>
    have hlt : l < N := by omega
    have hle : l ≤ N := by omega
    change (if cycShift hN l i = k then
      E.smul t (parIter hN (fun _ => E) (twistA E k) l i x)
      else parIter hN (fun _ => E) (twistA E k) l i x) = _
    rw [ih hle]
    by_cases hh : cycShift hN l i = k
    · have hno : ¬ ∃ m < l, cycShift hN m i = k := by
        rintro ⟨m, hm, he⟩
        have hfin : (⟨m, by omega⟩ : Fin N) = ⟨l, hlt⟩ :=
          shift_inj hN i (he.trans hh.symm)
        have hv := congrArg Fin.val hfin
        change m = l at hv
        omega
      have hex : ∃ m < l + 1, cycShift hN m i = k := ⟨l, by omega, hh⟩
      rw [if_pos hh, if_neg hno, if_pos hex]
    · have he : (∃ m < l + 1, cycShift hN m i = k) ↔
          (∃ m < l, cycShift hN m i = k) := by
        constructor
        · rintro ⟨m, hm, hmk⟩
          have hn : m ≠ l := by
            intro eq
            subst m
            exact hh hmk
          exact ⟨m, by omega, hmk⟩
        · rintro ⟨m, hm, hmk⟩
          exact ⟨m, by omega, hmk⟩
      simp only [hh, if_false, he]

theorem const_transport (E : RMod R) {a b : Fin N} (h : a = b) (x : E.Carrier) :
    (h ▸ x : ((fun _ : Fin N => E) b).Carrier) = x := by
  cases h
  rfl

def twist (E : RMod R) (k : Fin N) : ParObj R t hN where
  piece := fun _ => E
  trans := twistA E k
  cycle_eq_t := by
    intro i x h
    change E.Carrier at x
    have he : ∃ m < N, cycShift hN m i = k := by
      obtain ⟨m, hm⟩ := shift_hits hN i k
      exact ⟨m.val, m.isLt, hm⟩
    have hi := twist_iter (hN := hN) (t := t) E k i N (Nat.le_refl N) x
    rw [if_pos he] at hi
    exact (const_transport E h (parIter hN (fun _ => E) (twistA E k) N i x)).trans hi

theorem twist_action (E : RMod R) (s : Fin N → E.Carrier) (j : Fin N) :
    (fromPar (twist (hN := hN) (t := t) E ⟨N-1, by omega⟩)).uOp.toFun s j =
      if j.val = 0 then E.smul t (s ⟨N-1, by omega⟩)
      else s ⟨j.val-1, by omega⟩ := by
  have h := makeU_next (hN := hN) (fun _ => E) (twistA (hN := hN) (t := t) E ⟨N-1, by omega⟩)
    s (prev hN j)
  change (makeU (fun _ => E) (twistA (hN := hN) (t := t) E ⟨N-1, by omega⟩)).toFun s
    (cycNext hN (prev hN j)) = _ at h
  rw [next_prev] at h
  change (makeU (fun _ => E) (twistA (hN := hN) (t := t) E ⟨N-1, by omega⟩)).toFun s j = _
  rw [h]
  by_cases hj : j.val = 0
  · simp [twistA, prev, hj]
  · have hn : (⟨j.val - 1, by omega⟩ : Fin N) ≠ ⟨N-1, by omega⟩ := by
      intro eq
      have hv := congrArg Fin.val eq
      change j.val - 1 = N - 1 at hv
      omega
    simp [twistA, prev, hj, hn]

end OMA.Aux_mo_72815

theorem OMA.solution : type_of% @OMA.S_mo_72815.main := by
  classical
  open OMA.S_mo_72815 OMA.Aux_mo_72815 in
  intro R t N hN
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fromPar, fromOrb, @mapPar R t N hN, @mapOrb R t N hN,
      fromOrb_fromPar, fromPar_fromOrb, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro P
      rfl
    · intro P Q S g f
      rfl
    · intro A
      rfl
    · intro A B C g f
      rfl
    · intro P Q f g h
      apply par_hom_ext
      exact congrArg OrbHom.comp h
    · intro P Q f
      exact ⟨liftOrb f, by cases f; rfl⟩
  · intro E
    refine ⟨fromPar (twist E ⟨N-1, by omega⟩), rfl, ?_⟩
    intro s j
    exact twist_action E s j
  · intro E k
    refine ⟨twist E k, rfl, ?_⟩
    intro i x
    rfl
