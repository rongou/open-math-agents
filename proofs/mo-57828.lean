import OMAStatements.S_mo_57828
import Mathlib

-- Problem: mo-57828
-- Upstream: https://mathoverflow.net/questions/57828
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_57828
open OMA.S_mo_57828

theorem bits_bound {k : Nat} (v : Fin k → Bool) : encodeBits v < 2^k := by
  induction k with
  | zero => simp [encodeBits]
  | succ k ih =>
    have h := ih (fun i : Fin k => v ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩)
    have hb : (v 0).toNat ≤ 1 := by cases v 0 <;> decide
    simp only [encodeBits, pow_succ]
    change (v 0).toNat + 2 * encodeBits (fun i : Fin k => v ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩) < 2^k * 2
    omega

theorem bits_left {k : Nat} (v : Fin k → Bool) :
    decodeBits (encodeBits v) = v := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    let tail : Fin k → Bool := fun i => v ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩
    have he : encodeBits v = (v 0).toNat + 2 * encodeBits tail := rfl
    have hb : (v 0).toNat ≤ 1 := by cases v 0 <;> decide
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [he]
      change decide (((v 0).toNat + 2 * encodeBits tail) % 2 = 1) = v 0
      have hm : ((v 0).toNat + 2 * encodeBits tail) % 2 = (v 0).toNat := by omega
      rw [hm]
      cases v 0 <;> decide
    · rw [he]
      have hd : ((v 0).toNat + 2 * encodeBits tail) / 2 = encodeBits tail := by omega
      change decodeBits (k := k) (((v 0).toNat + 2 * encodeBits tail) / 2) j = tail j
      rw [hd, ih tail]

theorem bits_right {k m : Nat} (hm : m < 2^k) :
    encodeBits (decodeBits (k := k) m) = m := by
  induction k generalizing m with
  | zero => simp [encodeBits] at *; omega
  | succ k ih =>
    have hd : m / 2 < 2^k := by rw [pow_succ] at hm; omega
    have htail : (fun i : Fin k => decodeBits (k := k+1) m ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩) =
        decodeBits (k := k) (m / 2) := by
      funext i
      rfl
    simp only [encodeBits, htail, ih hd]
    change (decide (m % 2 = 1)).toNat + 2 * (m / 2) = m
    by_cases h : m % 2 = 1 <;> simp [h, Bool.toNat] <;> omega

theorem tt_left (n : Nat) (f : TruthTable n) :
    encodeTruthTable f < 2^(2^n) ∧ decodeTruthTable (encodeTruthTable f) = f := by
  refine ⟨bits_bound _, ?_⟩
  funext x
  unfold decodeTruthTable encodeTruthTable
  rw [bits_left]
  change f (decodeBits (encodeBits x)) = f x
  rw [bits_left]

theorem tt_right (n m : Nat) (hm : m < 2^(2^n)) :
    encodeTruthTable (decodeTruthTable (n := n) m) = m := by
  unfold encodeTruthTable decodeTruthTable
  have h : (fun idx : Fin (2^n) => decodeBits (k := 2^n) m
      ⟨encodeBits (decodeBits (k := n) idx.val), bits_bound _⟩) = decodeBits (k := 2^n) m := by
    funext idx
    congr 1
    apply Fin.ext
    exact bits_right idx.isLt
  rw [h, bits_right hm]


def gateSum {k : Nat} : Gate k → ((Fin 2 ⊕ Fin k) ⊕ (Fin k × Fin k)) ⊕ (Fin k × Fin k)
  | .const b => Sum.inl (Sum.inl (Sum.inl ⟨b.toNat, by cases b <;> decide⟩))
  | .not i => Sum.inl (Sum.inl (Sum.inr i))
  | .and i j => Sum.inl (Sum.inr (i,j))
  | .or i j => Sum.inr (i,j)

theorem gateSum_inj (k : Nat) : Function.Injective (@gateSum k) := by
  intro a b h
  cases a <;> cases b <;> simp [gateSum] at h ⊢
  · rename_i x y
    cases x <;> cases y <;> simp_all
  · exact h
  · exact h
  · exact h

def gateEquiv (k : Nat) :
    (((Fin 2 ⊕ Fin k) ⊕ (Fin k × Fin k)) ⊕ (Fin k × Fin k)) ≃ Fin (gateBound k) :=
  ((Equiv.sumCongr
      ((Equiv.sumCongr finSumFinEquiv finProdFinEquiv).trans finSumFinEquiv)
      finProdFinEquiv).trans finSumFinEquiv)

def gateCode {k : Nat} (g : Gate k) : Fin (gateBound k) :=
  gateEquiv k (gateSum g)

theorem gateCode_inj (k : Nat) : Function.Injective (@gateCode k) :=
  (gateEquiv k).injective.comp (gateSum_inj k)

def gatesCode (n : Nat) : (s : Nat) → ((t : Fin s) → Gate (n+t.val)) → Fin (prodGateBounds n s)
  | 0, _ => ⟨0, by simp [prodGateBounds]⟩
  | s+1, gs => finProdFinEquiv
      (gatesCode n s (fun t => gs t.castSucc), gateCode (gs (Fin.last s)))

theorem gatesCode_inj (n s : Nat) : Function.Injective (gatesCode n s) := by
  induction s with
  | zero =>
    intro a b _
    funext t
    exact Fin.elim0 t
  | succ s ih =>
    intro a b h
    have hp := finProdFinEquiv.injective h
    have h1 := ih (congrArg Prod.fst hp)
    have h2 := gateCode_inj (n+s) (congrArg Prod.snd hp)
    funext t
    refine Fin.lastCases ?_ (fun i => ?_) t
    · exact h2
    · exact congrFun h1 i

def circuitCode (n s : Nat) (c : Circuit n s) : Fin (circuitBound n s) :=
  finProdFinEquiv (c.out, gatesCode n s c.gates)

theorem circuitCode_inj (n s : Nat) : Function.Injective (circuitCode n s) := by
  intro a b h
  have hp := finProdFinEquiv.injective h
  have ho := congrArg Prod.fst hp
  have hg := gatesCode_inj n s (congrArg Prod.snd hp)
  cases a; cases b
  congr

theorem counting (n s : Nat) (h : circuitBound n s < 2^(2^n)) :
    ∃ f : TruthTable n, ¬ HasCircuitSizeLE f s := by
  classical
  by_contra hn
  push Not at hn
  let c : TruthTable n → Circuit n s := fun f => Classical.choose (hn f)
  have hc : ∀ f, Computes (c f) f := fun f => Classical.choose_spec (hn f)
  have hi : Function.Injective c := by
    intro a b hab
    funext x
    exact (hc a x).symm.trans ((congrArg (fun cc => evalCircuit cc x) hab).trans (hc b x))
  have hcard := Fintype.card_le_of_injective (fun f => circuitCode n s (c f))
    ((circuitCode_inj n s).comp hi)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  omega


theorem max_correct (oracle : Nat → Bool) (fuel lo hi : Nat)
    (_hanti : ∀ a b, a ≤ b → oracle b = true → oracle a = true)
    (hle : lo ≤ hi) (hgap : hi < lo + 2^fuel)
    (hlo : oracle lo = true) (hhi : oracle (hi+1) = false) :
    let m := binSearchMaxStep oracle fuel lo hi
    lo ≤ m ∧ m ≤ hi ∧ oracle m = true ∧ oracle (m+1) = false := by
  induction fuel generalizing lo hi with
  | zero =>
    have he : hi = lo := by simp at hgap; omega
    subst hi
    simpa [binSearchMaxStep] using And.intro hlo hhi
  | succ fuel ih =>
    by_cases h : hi ≤ lo
    · have he : hi = lo := by omega
      subst hi
      simpa [binSearchMaxStep] using And.intro hlo hhi
    · simp only [binSearchMaxStep, if_neg h]
      let mid := (lo+hi+1)/2
      change let m := if oracle mid then binSearchMaxStep oracle fuel mid hi
                    else binSearchMaxStep oracle fuel lo (mid-1)
             lo ≤ m ∧ m ≤ hi ∧ oracle m = true ∧ oracle (m+1) = false
      rw [pow_succ] at hgap
      have hm1 : lo < mid := by dsimp [mid]; omega
      have hm2 : mid ≤ hi := by dsimp [mid]; omega
      cases ho : oracle mid
      · simp only [Bool.false_eq_true, if_false]
        have hz : mid - 1 + 1 = mid := by omega
        have hg : mid - 1 < lo + 2^fuel := by dsimp [mid]; omega
        obtain ⟨a,b,c,d⟩ := ih lo (mid-1) (by omega) hg hlo (by rw [hz]; exact ho)
        exact ⟨a, by omega, c, d⟩
      · simp only [if_true]
        have hg : hi < mid + 2^fuel := by dsimp [mid]; omega
        obtain ⟨a,b,c,d⟩ := ih mid hi hm2 hg ho hhi
        exact ⟨by omega, b, c, d⟩

theorem min_correct (oracle : Nat → Bool) (fuel lo hi : Nat)
    (hmono : ∀ a b, a ≤ b → oracle a = true → oracle b = true)
    (hle : lo ≤ hi) (hgap : hi < lo + 2^fuel)
    (hhi : oracle hi = true) (hlo : ∀ x, x < lo → oracle x = false) :
    let m := binSearchMinStep oracle fuel lo hi
    lo ≤ m ∧ m ≤ hi ∧ oracle m = true ∧ (∀ x, x < m → oracle x = false) := by
  induction fuel generalizing lo hi with
  | zero =>
    have he : hi = lo := by simp at hgap; omega
    subst hi
    simpa [binSearchMinStep] using And.intro hhi hlo
  | succ fuel ih =>
    by_cases h : hi ≤ lo
    · have he : hi = lo := by omega
      subst hi
      simpa [binSearchMinStep] using And.intro hhi hlo
    · simp only [binSearchMinStep, if_neg h]
      let mid := (lo+hi)/2
      change let m := if oracle mid then binSearchMinStep oracle fuel lo mid
                    else binSearchMinStep oracle fuel (mid+1) hi
             lo ≤ m ∧ m ≤ hi ∧ oracle m = true ∧ (∀ x, x < m → oracle x = false)
      rw [pow_succ] at hgap
      have hm1 : lo ≤ mid := by dsimp [mid]; omega
      have hm2 : mid < hi := by dsimp [mid]; omega
      cases ho : oracle mid
      · simp only [Bool.false_eq_true, if_false]
        have hg : hi < mid+1 + 2^fuel := by dsimp [mid]; omega
        have hl : ∀ x, x < mid+1 → oracle x = false := by
          intro x hx
          cases hx' : oracle x
          · rfl
          · have := hmono x mid (by omega) hx'
            simp_all
        obtain ⟨a,b,c,d⟩ := ih (mid+1) hi (by omega) hg hhi hl
        exact ⟨by omega, b, c, d⟩
      · simp only [if_true]
        have hg : mid < lo + 2^fuel := by dsimp [mid]; omega
        obtain ⟨a,b,c,d⟩ := ih lo mid hm1 hg ho hlo
        exact ⟨a, by omega, c, d⟩


theorem synthesis (n U fuelU : Nat) (comp : TruthTable n → Nat)
    (oracleHard : Nat → Bool) (oracleLex : Nat → Nat → Bool)
    (hU : ∀ g : TruthTable n, comp g ≤ U)
    (hfuel : U < 2^fuelU)
    (hHard : ∀ s : Nat, oracleHard s = true ↔ ∃ g : TruthTable n, s ≤ comp g)
    (hLex : ∀ s bound : Nat, oracleLex s bound = true ↔
      ∃ g : TruthTable n, encodeTruthTable g ≤ bound ∧ s ≤ comp g) :
    let sMax := binSearchMaxStep oracleHard fuelU 0 U
    let idxStar := binSearchMinStep (oracleLex sMax) (2 ^ n) 0 (2 ^ (2 ^ n) - 1)
    let fStar : TruthTable n := decodeTruthTable idxStar
    comp fStar = sMax ∧
    (∀ g : TruthTable n, comp g ≤ sMax) ∧
    (∀ g : TruthTable n, comp g = sMax → encodeTruthTable fStar ≤ encodeTruthTable g) ∧
    (∀ s : Nat, (∀ g : TruthTable n, comp g ≤ s ↔ HasCircuitSizeLE g s) →
      circuitBound n s < 2 ^ (2 ^ n) → ¬ HasCircuitSizeLE fStar s) := by
  let sMax := binSearchMaxStep oracleHard fuelU 0 U
  let idxStar := binSearchMinStep (oracleLex sMax) (2 ^ n) 0 (2 ^ (2 ^ n) - 1)
  let fStar : TruthTable n := decodeTruthTable idxStar
  change comp fStar = sMax ∧ _ ∧ _ ∧ _
  have ha : ∀ a b, a ≤ b → oracleHard b = true → oracleHard a = true := by
    intro a b hab hb
    obtain ⟨g,hg⟩ := (hHard b).mp hb
    exact (hHard a).mpr ⟨g, hab.trans hg⟩
  have hz : oracleHard 0 = true := (hHard 0).mpr ⟨fun _ => false, Nat.zero_le _⟩
  have hu : oracleHard (U+1) = false := by
    cases h : oracleHard (U+1)
    · rfl
    · obtain ⟨g,hg⟩ := (hHard _).mp h
      have := hU g
      omega
  have hs := max_correct oracleHard fuelU 0 U ha (Nat.zero_le _) (by simpa using hfuel) hz hu
  change 0 ≤ sMax ∧ sMax ≤ U ∧ oracleHard sMax = true ∧ oracleHard (sMax+1) = false at hs
  obtain ⟨_,_,hyes,hno⟩ := hs
  obtain ⟨gmax,hgmax⟩ := (hHard sMax).mp hyes
  have hmax : ∀ g : TruthTable n, comp g ≤ sMax := by
    intro g
    by_contra hn
    have hh := (hHard (sMax+1)).mpr ⟨g, by omega⟩
    simp_all
  have hm : ∀ a b, a ≤ b → oracleLex sMax a = true → oracleLex sMax b = true := by
    intro a b hab hh
    obtain ⟨g,hg,hcomp⟩ := (hLex sMax a).mp hh
    exact (hLex sMax b).mpr ⟨g,hg.trans hab,hcomp⟩
  have hp : 0 < 2^(2^n) := by positivity
  have hend : oracleLex sMax (2^(2^n)-1) = true :=
    (hLex _ _).mpr ⟨gmax, by have := (tt_left n gmax).1; omega, hgmax⟩
  have hi := min_correct (oracleLex sMax) (2^n) 0 (2^(2^n)-1) hm
    (Nat.zero_le _) (by omega) hend (by omega)
  change 0 ≤ idxStar ∧ idxStar ≤ 2^(2^n)-1 ∧ oracleLex sMax idxStar = true ∧
    (∀ x, x < idxStar → oracleLex sMax x = false) at hi
  obtain ⟨_,hib,hiy,hin⟩ := hi
  have henc : encodeTruthTable fStar = idxStar := tt_right n idxStar (by omega)
  obtain ⟨g,hg,hgc⟩ := (hLex _ _).mp hiy
  have hmin : ∀ g : TruthTable n, sMax ≤ comp g → idxStar ≤ encodeTruthTable g := by
    intro g hc
    by_contra hn
    have hh := (hLex sMax (encodeTruthTable g)).mpr ⟨g, le_rfl, hc⟩
    have hh' := hin (encodeTruthTable g) (by omega)
    simp_all
  have hge : encodeTruthTable g = idxStar := le_antisymm hg (hmin g hgc)
  have hfg : fStar = g := by
    change decodeTruthTable idxStar = g
    rw [← hge, (tt_left n g).2]
  have hfc : comp fStar = sMax := by rw [hfg]; exact le_antisymm (hmax g) hgc
  refine ⟨hfc, hmax, ?_, ?_⟩
  · intro g hg
    rw [henc]
    exact hmin g (by omega)
  · intro s hcomp hbound hsize
    obtain ⟨g,hg⟩ := counting n s hbound
    have hc := (hcomp fStar).mpr hsize
    exact hg ((hcomp g).mp (by have := hmax g; omega))

theorem xor_no : ¬ HasCircuitSizeLE xor2 0 := by
  intro ⟨⟨gs,out⟩,h⟩
  have hout : out = 0 ∨ out = 1 := by
    fin_cases out <;> simp
  rcases hout with h0 | h1
  · subst out
    have hh := h (fun i => decide (i = 1))
    change false = true at hh
    contradiction
  · subst out
    have hh := h (fun i => decide (i = 0))
    change false = true at hh
    contradiction

theorem xor_yes : Computes xor2Circuit xor2 := by
  unfold Computes
  decide

end OMA.Aux_mo_57828

open OMA.Aux_mo_57828 in
theorem OMA.solution : type_of% @OMA.S_mo_57828.main := by
  exact ⟨tt_left, tt_right, counting, max_correct, min_correct, synthesis, xor_no, xor_yes⟩
