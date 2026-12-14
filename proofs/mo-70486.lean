import OMAStatements.S_mo_70486

open OMA.S_mo_70486

namespace MO70486

lemma evalImp (O : Oracle) (a : ℕ → Bool) (f g : OForm) :
    evalF O a (imp f g) = (!(evalF O a f) || evalF O a g) := by
  simp [imp, evalF, evalOr]

lemma axSound (O : Oracle) (a : ℕ → Bool) (f : OForm)
    (h : IsAxiom f) : evalF O a f = true := by
  rcases h with (⟨f, g, rfl⟩ | ⟨f, g, h, rfl⟩ | ⟨f, g, rfl⟩ |
    ⟨f, fs, rfl⟩ | ⟨f, fs, rfl⟩ | ⟨f, fs, rfl⟩ | ⟨f, rfl⟩ |
    ⟨f, rfl⟩ | rfl | ⟨f, fs, rfl⟩ | ⟨f, fs, rfl⟩ | ⟨f, fs, rfl⟩ | rfl | rfl) <;>
    simp [evalImp, evalF, evalOr, evalAnd] <;> bv_decide

lemma nthMem {A : Type} (l : List A) (i : ℕ) (v : A)
    (h : nthOpt l i = some v) : v ∈ l := by
  induction l generalizing i with
  | nil => simp [nthOpt] at h
  | cons w l ih =>
    cases i with
    | zero => simp [nthOpt] at h; simp [h]
    | succ i => exact List.mem_cons_of_mem _ (ih _ h)

lemma stepsSound (O : Oracle) (a : ℕ → Bool) (p prev : List (OForm × Step))
    (h : stepsOK p prev) (hp : ∀ q ∈ prev, evalF O a q.1 = true) :
    ∀ q ∈ p, evalF O a q.1 = true := by
  induction p generalizing prev with
  | nil => simp
  | cons q p ih =>
    obtain ⟨f, s⟩ := q
    change stepOK prev f s ∧ stepsOK p ((f, s) :: prev) at h
    have hf : evalF O a f = true := by
      cases s with
      | ax => exact axSound O a f h.1
      | mp i j =>
        obtain ⟨g, s₁, s₂, hi, hj⟩ := h.1
        have hg := hp _ (nthMem _ _ _ hi)
        have himp := hp _ (nthMem _ _ _ hj)
        change evalF O a g = true at hg
        change evalF O a (imp g f) = true at himp
        simpa [evalImp, hg] using himp
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hf
    · apply ih _ h.2 _ q hq
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hf
      · exact hp _ hr

lemma lastWitness (f : OForm) (p : List (OForm × Step)) (h : lastIs f p) :
    ∃ s, (f, s) ∈ p ∧ sizeF f ≤ sizeP p := by
  induction p with
  | nil => exact False.elim h
  | cons q p ih =>
    obtain ⟨g, s⟩ := q
    cases p with
    | nil =>
      change g = f at h
      subst g
      exact ⟨s, by simp, by simp [sizeP]⟩
    | cons r p =>
      obtain ⟨s', hs, hb⟩ := ih h
      exact ⟨s', List.mem_cons_of_mem _ hs, by
        change sizeF f ≤ sizeF g + sizeP (r :: p)
        omega⟩

def index (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => if v = w then 0 else index v ws + 1

def fixed (a : ℕ → Bool) (x : List ℕ) (v : ℕ) : Bool :=
  if v ∈ x then a v else false

lemma indexInput (a : ℕ → Bool) (x : List ℕ) (v : ℕ) :
    inpOf a x (index v x) = fixed a x v := by
  induction x with
  | nil => simp [index, inpOf, fixed]
  | cons w ws ih =>
    by_cases h : v = w
    · subst w
      simp [index, inpOf, natAt, fixed]
    · simpa [index, h, inpOf, natAt, fixed, Nat.succ_lt_succ_iff] using ih

lemma natAtMem (x : List ℕ) (i : ℕ) (h : i < x.length) : natAt x i ∈ x := by
  induction x generalizing i with
  | nil => simp at h
  | cons w ws ih =>
    cases i with
    | zero => simp [natAt]
    | succ i => exact List.mem_cons_of_mem _ (ih _ (by simpa using h))

def refs : List OForm → List ℕ
  | [] => []
  | f :: fs => 0 :: (refs fs).map (fun i => sizeF f + i)

def code (x : List ℕ) : ℕ → OForm → List CGate
  | 0, _ => [.ff]
  | n + 1, .var v => [.input (index v x)]
  | n + 1, .tt => [.tt]
  | n + 1, .ff => [.ff]
  | n + 1, .neg f => .neg 0 :: code x n f
  | n + 1, .andL fs => .andG (refs fs) :: fs.flatMap (code x n)
  | n + 1, .orL fs => .orG (refs fs) :: fs.flatMap (code x n)
  | n + 1, .gate fs => .oracleG (refs fs) :: fs.flatMap (code x n)

lemma valueShift (O : Oracle) (b : ℕ → Bool) (cs tail : List CGate) (i : ℕ) :
    boolAt (evalCirc O b (cs ++ tail)) (cs.length + i) =
      boolAt (evalCirc O b tail) i := by
  induction cs with
  | nil => simpa
  | cons g cs ih =>
    rw [List.length_cons, Nat.succ_add]
    simpa [evalCirc, boolAt] using ih

lemma listCode (O : Oracle) (a b : ℕ → Bool) (c : OForm → List CGate)
    (fs : List OForm)
    (h : ∀ f ∈ fs, (c f).length = sizeF f ∧
      ∀ tail, boolAt (evalCirc O b (c f ++ tail)) 0 = evalF O a f) :
    (fs.flatMap c).length = sizesL fs ∧
      ∀ tail, (refs fs).map (boolAt (evalCirc O b (fs.flatMap c ++ tail))) =
        evalBits O a fs := by
  induction fs with
  | nil => simp [sizesL, refs, evalBits]
  | cons f fs ih =>
    obtain ⟨hlen, heval⟩ := h f (by simp)
    obtain ⟨hlen', heval'⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    constructor
    · simp [hlen, hlen', sizesL]
    · intro tail
      simp only [refs, List.flatMap_cons, List.append_assoc, List.map_cons,
        evalBits, heval, List.cons.injEq, true_and, List.map_map]
      rw [← heval' tail]
      apply List.map_congr_left
      intro i hi
      simpa [Function.comp_def, hlen] using valueShift O b (c f) (fs.flatMap c ++ tail) i

lemma bitsAnd (O : Oracle) (a : ℕ → Bool) (fs : List OForm) :
    andAll (evalBits O a fs) = evalAnd O a fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [evalBits, andAll, evalAnd, ih]

lemma bitsOr (O : Oracle) (a : ℕ → Bool) (fs : List OForm) :
    orAny (evalBits O a fs) = evalOr O a fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [evalBits, orAny, evalOr, ih]

lemma leDepths (f : OForm) (fs : List OForm) (h : f ∈ fs) :
    depthF f ≤ depthsL fs := by
  induction fs with
  | nil => simp at h
  | cons g gs ih =>
    simp only [depthsL, maxN]
    have hm : depthF f ≤ depthF g ∨ depthF f ≤ depthsL gs := by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (Nat.le_refl _)
      · exact Or.inr (ih h)
    split <;> omega

lemma depthPos (f : OForm) : 0 < depthF f := by
  cases f <;> simp [depthF] <;> omega

lemma codeCorrect (O : Oracle) (a : ℕ → Bool) (x : List ℕ) (n : ℕ) (f : OForm)
    (h : depthF f ≤ n) :
    (code x n f).length = sizeF f ∧
      ∀ tail, boolAt (evalCirc O (inpOf a x) (code x n f ++ tail)) 0 =
        evalF O (fixed a x) f := by
  induction n generalizing f with
  | zero => have := depthPos f; omega
  | succ n ih =>
    have hl (fs : List OForm) (hs : depthsL fs ≤ n) :=
      listCode O (fixed a x) (inpOf a x) (code x n) fs
        (fun g hg => ih g (le_trans (leDepths g fs hg) hs))
    cases f with
    | var v => simp [code, sizeF, evalCirc, boolAt, evalGate, evalF, indexInput]
    | tt => simp [code, sizeF, evalCirc, boolAt, evalGate, evalF]
    | ff => simp [code, sizeF, evalCirc, boolAt, evalGate, evalF]
    | neg f =>
      have hd : depthF f ≤ n := by simp [depthF] at h; omega
      obtain ⟨hs, he⟩ := ih f hd
      simp [code, sizeF, evalCirc, boolAt, evalGate, evalF, hs, he, Nat.add_comm]
    | andL fs =>
      have hd : depthsL fs ≤ n := by simp [depthF] at h; omega
      obtain ⟨hs, he⟩ := hl fs hd
      simp [code, sizeF, evalCirc, boolAt, evalGate, evalF, hs, he, bitsAnd, Nat.add_comm]
    | orL fs =>
      have hd : depthsL fs ≤ n := by simp [depthF] at h; omega
      obtain ⟨hs, he⟩ := hl fs hd
      simp [code, sizeF, evalCirc, boolAt, evalGate, evalF, hs, he, bitsOr, Nat.add_comm]
    | gate fs =>
      have hd : depthsL fs ≤ n := by simp [depthF] at h; omega
      obtain ⟨hs, he⟩ := hl fs hd
      simp [code, sizeF, evalCirc, boolAt, evalGate, evalF, hs, he, Nat.add_comm]

lemma outEq (O : Oracle) (b : ℕ → Bool) (cs : List CGate) :
    circOut O b cs = boolAt (evalCirc O b cs) 0 := by
  unfold circOut
  cases evalCirc O b cs <;> rfl

lemma fullFIP (O : Oracle) : fregeHasFIP O := by
  refine ⟨1, 1, ?_⟩
  intro f g x y z hn hf hg p hp he
  let cs := code x (depthF f) f
  obtain ⟨s, hmem, hsize⟩ := lastWitness _ _ hp.2
  refine ⟨cs, ?_, ?_⟩
  · have hs := (codeCorrect O (fun _ => false) x (depthF f) f (le_refl _)).1
    change cs.length = sizeF f at hs
    rw [hs]
    simp [sizeF, sizesL] at hsize
    simp
    omega
  · intro a
    have hout : circOut O (inpOf a x) cs = evalF O (fixed a x) f := by
      rw [outEq]
      simpa [cs] using (codeCorrect O a x (depthF f) f (le_refl _)).2 []
    have htaut := stepsSound O (fixed a x) p [] hp.1 (by simp) _ hmem
    change evalF O (fixed a x) (.orL [f, g]) = true at htaut
    have hx : ∀ i < x.length, fixed a x (natAt x i) = a (natAt x i) := by
      intro i hi
      simp [fixed, natAtMem x i hi]
    constructor
    · intro ht
      exact ⟨fixed a x, hx, hout.symm.trans ht⟩
    · intro ht
      have hfalse := hout.symm.trans ht
      exact ⟨fixed a x, hx, by simpa [evalF, evalOr, hfalse] using htaut⟩

end MO70486

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70486.main) := by
  rintro ⟨O, _, h⟩
  exact h (MO70486.fullFIP O)
