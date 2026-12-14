import OMAStatements.S_mo_314172
import Mathlib

open OMA.S_mo_314172

namespace OMA.P_mo_314172

lemma sum_eq (n : Nat) (f : Fin n → Int) : sumFinInt n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt, Fin.sum_univ_castSucc, ih]; rfl

lemma mul_eq {n : Nat} (A B : Matrix (Fin n) (Fin n) Int) : matMul A B = A * B := by
  ext i j
  simp [matMul, Matrix.mul_apply, sum_eq]

lemma id_eq (n : Nat) : matId n = (1 : Matrix (Fin n) (Fin n) Int) := by
  ext i j
  simp [matId, Matrix.one_apply]

lemma isoRank {M N : FinMat} (h : FinMatIso M N) : M.rank = N.rank := h.choose

lemma isoTrace {M N : FinMat} (hh : FinMatIso M N) :
    matTrace M.rank M.mat = matTrace N.rank N.mat := by
  rcases M with ⟨m,A⟩
  rcases N with ⟨n,B⟩
  obtain ⟨h,P,Q,hPQ,hQP,hm⟩ := hh
  change m = n at h
  subst n
  change matMul P Q = matId m at hPQ
  change matMul Q P = matId m at hQP
  change matMul P A = matMul B P at hm
  let p : Matrix (Fin m) (Fin m) Int := P
  let q : Matrix (Fin m) (Fin m) Int := Q
  let a : Matrix (Fin m) (Fin m) Int := A
  let b : Matrix (Fin m) (Fin m) Int := B
  have hpq : p * q = 1 := (mul_eq p q).symm.trans (hPQ.trans (id_eq m))
  have hqp : q * p = 1 := (mul_eq q p).symm.trans (hQP.trans (id_eq m))
  have hab : p * a = b * p := (mul_eq p a).symm.trans (hm.trans (mul_eq b p))
  simp only [matTrace, sum_eq]
  change Matrix.trace a = Matrix.trace b
  calc
    _ = Matrix.trace (q * (p * a)) := by rw [← Matrix.mul_assoc, hqp, one_mul]
    _ = Matrix.trace (q * (b * p)) := by rw [hab]
    _ = _ := by rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, hpq, one_mul]

lemma blockTrace {n m : Nat} (A : Fin n → Fin n → Int) (U : Fin n → Fin m → Int)
    (B : Fin m → Fin m → Int) :
    matTrace (n+m) (matBlockTri A U B) = matTrace n A + matTrace m B := by
  simp only [matTrace, sum_eq, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [matBlockTri, i.isLt]
  · apply Finset.sum_congr rfl
    intro i _
    have h : ¬(Fin.natAdd n i).val < n := by simp
    simp [matBlockTri, h]

lemma invariantsIso (X Y : AutoCW) (h : AutoCWIso X Y) (k : Nat) :
    eulerCharAux k X = eulerCharAux k Y ∧ lefschetzAux k X = lefschetzAux k Y := by
  induction X generalizing Y k with
  | nil => cases Y <;> simp_all [AutoCWIso]
  | cons M X ih =>
    cases Y with
    | nil => exact False.elim h
    | cons N Y =>
      obtain ⟨hi,ht⟩ := h
      obtain ⟨hr,hs⟩ := ih Y ht (k+1)
      simp [eulerCharAux, lefschetzAux, isoRank hi, isoTrace hi, hr, hs]

lemma invariantsAdd (X Y : AutoCW) (k : Nat) :
    eulerCharAux k (autoCWAdd X Y) = eulerCharAux k X + eulerCharAux k Y ∧
    lefschetzAux k (autoCWAdd X Y) = lefschetzAux k X + lefschetzAux k Y := by
  induction X generalizing Y k with
  | nil => simp [autoCWAdd, eulerCharAux, lefschetzAux]
  | cons M X ih =>
    cases Y with
    | nil => simp [autoCWAdd, eulerCharAux, lefschetzAux]
    | cons N Y =>
      obtain ⟨hr,hs⟩ := ih Y (k+1)
      simp [autoCWAdd, eulerCharAux, lefschetzAux, finMatAdd, matBlockDiag, blockTrace, hr, hs] <;> constructor <;> ring

lemma invariantsCof (X Y Z : AutoCW) (h : AutoCWCofiber X Y Z) (k : Nat) :
    eulerCharAux k Y = eulerCharAux k X + eulerCharAux k Z ∧
    lefschetzAux k Y = lefschetzAux k X + lefschetzAux k Z := by
  induction X generalizing Y Z k with
  | nil => cases Y <;> cases Z <;> simp_all [AutoCWCofiber, eulerCharAux, lefschetzAux]
  | cons M X ih =>
    cases Y with
    | nil => exact False.elim h
    | cons E Y =>
      cases Z with
      | nil => exact False.elim h
      | cons N Z =>
        obtain ⟨⟨U,hi⟩,ht⟩ := h
        obtain ⟨hr,hs⟩ := ih Y Z ht (k+1)
        have hi' := isoTrace hi
        have hr' := isoRank hi
        change E.rank = M.rank + N.rank at hr'
        constructor <;> simp only [eulerCharAux, lefschetzAux, hr, hs, hi', hr', Int.ofNat_eq_natCast, Int.natCast_add, blockTrace] <;> ring

def signedSum (f : AutoCW → Int) (xs : List (Bool × AutoCW)) : Int :=
  (xs.map (fun x => if x.1 then f x.2 else -f x.2)).sum

lemma signedAppend (f : AutoCW → Int) (x y : List (Bool × AutoCW)) :
    signedSum f (x ++ y) = signedSum f x + signedSum f y := by
  simp [signedSum]

lemma respects (f : AutoCW → Int)
    (hi : ∀ X Y, AutoCWIso X Y → f X = f Y)
    (ha : ∀ X Y, f (autoCWAdd X Y) = f X + f Y)
    (hc : ∀ X Y Z, AutoCWCofiber X Y Z → f Y = f X + f Z)
    {x y} (h : K0Rel x y) : signedSum f x = signedSum f y := by
  induction h with
  | cancel_tf X => simp [signedSum]
  | cancel_ft X => simp [signedSum]
  | comm a b => simp [signedAppend, add_comm]
  | congr_left c a b h ih => simp [signedAppend, ih]
  | congr_right a b c h ih => simp [signedAppend, ih]
  | iso X Y h => simp [signedSum, hi X Y h]
  | coprod X Y => simp [signedSum, ha]
  | cofiber A B C h => simp [signedSum, hc A B C h]

def qmap (f : AutoCW → Int)
    (hi : ∀ X Y, AutoCWIso X Y → f X = f Y)
    (ha : ∀ X Y, f (autoCWAdd X Y) = f X + f Y)
    (hc : ∀ X Y Z, AutoCWCofiber X Y Z → f Y = f X + f Z) : K0AutoCW → Int :=
  Quot.lift (signedSum f) (fun _ _ h => respects f hi ha hc h)

def ev : K0AutoCW → Int :=
  qmap eulerChar (fun X Y h => (invariantsIso X Y h 0).1)
    (fun X Y => (invariantsAdd X Y 0).1) (fun X Y Z h => (invariantsCof X Y Z h 0).1)

def lefs : K0AutoCW → Int :=
  qmap lefschetzNum (fun X Y h => (invariantsIso X Y h 0).2)
    (fun X Y => (invariantsAdd X Y 0).2) (fun X Y Z h => (invariantsCof X Y Z h 0).2)

def plusK (x y : K0AutoCW) : K0AutoCW :=
  Quot.liftOn₂ x y (fun a b => Quot.mk K0Rel (a ++ b))
    (fun a b c h => Quot.sound (K0Rel.congr_left a b c h))
    (fun a b c h => Quot.sound (K0Rel.congr_right a b c h))

lemma evAdd (a b : K0AutoCW) : ev (plusK a b) = ev a + ev b := by
  unfold K0AutoCW at a b
  induction a, b using Quot.induction_on₂
  exact signedAppend _ _ _

lemma lefsAdd (a b : K0AutoCW) : lefs (plusK a b) = lefs a + lefs b := by
  unfold K0AutoCW at a b
  induction a, b using Quot.induction_on₂
  exact signedAppend _ _ _

lemma idAuto (n : Nat) : IsAutoCW [⟨n, matId n⟩] := by
  intro M h
  simp at h
  subst M
  let M : Matrix (Fin n) (Fin n) Int := matId n
  have hm : M = 1 := id_eq n
  have hmul : M * M = M := by rw [hm, one_mul]
  have hh := (mul_eq M M).trans hmul
  exact ⟨matId n, hh, hh⟩

lemma swapSquare : matMul swapMat2 swapMat2 = matId 2 := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide

def terms (z : Int) (X : AutoCW) : List (Bool × AutoCW) :=
  match z with
  | .ofNat n => List.replicate n (true,X)
  | .negSucc n => List.replicate (n+1) (false,X)

lemma signedTerms (f : AutoCW → Int) (z : Int) (X : AutoCW) :
    signedSum f (terms z X) = z * f X := by
  cases z <;> simp [signedSum, terms, nsmul_eq_mul, Int.negSucc_eq] <;> ring

lemma addMap (φ : K0AutoCW → Int) (h : ∀ a b, φ (plusK a b) = φ a + φ b)
    (xs : List (Bool × AutoCW)) :
    φ (Quot.mk K0Rel xs) = signedSum (fun X => φ (k0Class X)) xs := by
  have hz : φ (Quot.mk K0Rel []) = 0 := by
    have := h (Quot.mk K0Rel []) (Quot.mk K0Rel [])
    change φ (Quot.mk K0Rel []) = φ (Quot.mk K0Rel []) + φ (Quot.mk K0Rel []) at this
    omega
  have hn (X : AutoCW) : φ (Quot.mk K0Rel [(false,X)]) = -φ (k0Class X) := by
    have hh := h (k0Class X) (Quot.mk K0Rel [(false,X)])
    change φ (Quot.mk K0Rel [(true,X),(false,X)]) = _ at hh
    rw [Quot.sound (K0Rel.cancel_tf X), hz] at hh
    omega
  induction xs with
  | nil => exact hz
  | cons x xs ih =>
    have hh := h (Quot.mk K0Rel [x]) (Quot.mk K0Rel xs)
    change φ (Quot.mk K0Rel (x::xs)) = _ at hh
    rw [hh, ih]
    rcases x with ⟨b,X⟩
    cases b <;> simp [signedSum, hn, k0Class]

lemma noInject : ¬ ∃ φ : K0AutoCW → Int,
    (∀ a b, φ (plusK a b) = φ a + φ b) ∧ (∀ a b, φ a = φ b → a = b) := by
  rintro ⟨φ,ha,hi⟩
  let a := φ (k0Class cwPt)
  let b := φ (k0Class cwTwoSwap)
  have heq : Quot.mk K0Rel (terms b cwPt) = Quot.mk K0Rel (terms a cwTwoSwap) := by
    apply hi
    rw [addMap φ ha, addMap φ ha, signedTerms, signedTerms]
    exact mul_comm b a
  have hL := congrArg lefs heq
  have hE := congrArg ev heq
  change signedSum lefschetzNum (terms b cwPt) = signedSum lefschetzNum (terms a cwTwoSwap) at hL
  change signedSum eulerChar (terms b cwPt) = signedSum eulerChar (terms a cwTwoSwap) at hE
  rw [signedTerms, signedTerms] at hL hE
  have h1 : lefschetzNum cwPt = 1 := by decide
  have h2 : lefschetzNum cwTwoSwap = 0 := by decide
  have h3 : eulerChar cwPt = 1 := by decide
  have h4 : eulerChar cwTwoSwap = 2 := by decide
  rw [h1,h2] at hL
  rw [h3,h4] at hE
  have az : a = 0 := by omega
  have hz := addMap φ ha []
  change φ (Quot.mk K0Rel []) = 0 at hz
  have hp : k0Class cwPt = Quot.mk K0Rel [] := hi _ _ (az.trans hz.symm)
  have hh := congrArg ev hp
  change signedSum eulerChar [(true,cwPt)] = 0 at hh
  simp [signedSum, h3] at hh

lemma posetBij (n : Nat) (le : Fin n → Fin n → Bool)
    (hd : ∀ i, le i i = true) (hu : ∀ i j, le i j = true → i.val ≤ j.val) :
    Function.Injective (posetIncidenceEval n le) ∧ Function.Surjective (posetIncidenceEval n le) := by
  induction n with
  | zero =>
    constructor
    · intro a b _
      funext i
      exact Fin.elim0 i
    · intro v
      exact ⟨v, funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    let l (i j : Fin n) := le i.castSucc j.castSucc
    have ⟨hinj,hsur⟩ := ih l (fun i => hd i.castSucc) (fun i j h => hu _ _ h)
    have hn (j : Fin n) : le (Fin.last n) j.castSucc = false := by
      cases h : le (Fin.last n) j.castSucc
      · rfl
      · have := hu _ _ h
        simp at this
        omega
    have hrest (c : Fin (n+1) → Int) (j : Fin n) :
        posetIncidenceEval (n+1) le c j.castSucc = posetIncidenceEval n l (fun i => c i.castSucc) j := by
      simp [posetIncidenceEval, sum_eq, Fin.sum_univ_castSucc, l, hn]
    have hlast (c : Fin (n+1) → Int) :
        posetIncidenceEval (n+1) le c (Fin.last n) =
          (∑ i : Fin n, if le i.castSucc (Fin.last n) then c i.castSucc else 0) + c (Fin.last n) := by
      simp [posetIncidenceEval, sum_eq, Fin.sum_univ_castSucc, hd]
    constructor
    · intro a b h
      have hr : (fun i : Fin n => a i.castSucc) = (fun i : Fin n => b i.castSucc) := by
        apply hinj
        funext j
        rw [← hrest, ← hrest, h]
      have he := congrFun h (Fin.last n)
      rw [hlast, hlast] at he
      have hh (i : Fin n) := congrFun hr i
      simp_rw [hh] at he
      funext j
      refine Fin.lastCases ?_ (fun i => hh i) j
      omega
    · intro v
      obtain ⟨c,hc⟩ := hsur (fun i => v i.castSucc)
      let z := v (Fin.last n) - ∑ i : Fin n, if le i.castSucc (Fin.last n) then c i else 0
      refine ⟨Fin.snoc c z, ?_⟩
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [hlast]
        simp [z]
      · rw [hrest]
        simpa using congrFun hc i

end OMA.P_mo_314172

open OMA.P_mo_314172

theorem OMA.solution : type_of% @OMA.S_mo_314172.main := by
  refine ⟨⟨idAuto 1, idAuto 2, ?_, swapSquare⟩, ?_, ?_⟩
  · intro M h
    simp [cwTwoSwap] at h
    subst M
    exact ⟨swapMat2, swapSquare, swapSquare⟩
  · have hne : k0Class cwTwoId ≠ k0Class cwTwoSwap := by
      intro h
      have hh := congrArg lefs h
      change (2 : Int) = 0 at hh
      omega
    refine ⟨ev, lefs, plusK, fun x y => rfl, ?_, ?_, evAdd, lefsAdd, ?_, hne, ?_, noInject⟩
    · intro X
      simp [ev, qmap, k0Class, signedSum]
    · intro X
      simp [lefs, qmap, k0Class, signedSum]
    · rfl
    · exact fun h => hne (h _ _ rfl)
  · exact posetBij
