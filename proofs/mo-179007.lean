import OMAStatements.S_mo_179007

namespace OMA.P_mo_179007
open OMA.S_mo_179007

/-! ### 0. Minimal classical least-element helper -/

private noncomputable def findLeast (P : Nat → Prop) (n : Nat) :
    { m : Nat // (m < n ∧ P m ∧ ∀ k < m, ¬ P k) ∨ (m = n ∧ ∀ k < n, ¬ P k) } :=
  Nat.rec
    ⟨0, Or.inr ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩⟩
    (fun m r =>
      if hlt : r.val < m then
        ⟨r.val, Or.inl (by
          rcases r.property with hm | ⟨heq, _⟩
          · exact ⟨Nat.lt_succ_of_lt hm.1, hm.2.1, hm.2.2⟩
          · omega)⟩
      else
        @dite _ (P m) (Classical.propDecidable _)
          (fun h => ⟨m, Or.inl ⟨Nat.lt_succ_self m, h, fun k hk => by
            rcases r.property with hm | ⟨_, hnone⟩
            · omega
            · exact hnone k hk⟩⟩)
          (fun h => ⟨m + 1, Or.inr ⟨rfl, fun k hk => by
            cases Nat.lt_succ_iff_lt_or_eq.mp hk with
            | inl hlt' =>
              rcases r.property with hm | ⟨_, hnone⟩
              · omega
              · exact hnone k hlt'
            | inr heq => subst heq; exact h⟩⟩))
    n

/-! ### 1. Base-(k+1) encoding of bounded nonempty words -/

private def encode (k : Nat) : List (Fin k) → Nat
  | [] => 0
  | d :: rest => (d.val + 1) + (k + 1) * encode k rest

private def decodeAux (k : Nat) : Nat → Nat → Option (List (Fin k))
  | 0, x => if x = 0 then some [] else none
  | fuel + 1, x =>
    if x = 0 then some []
    else
      let r := x % (k + 1)
      if h : 1 ≤ r ∧ r ≤ k then
        match decodeAux k fuel (x / (k + 1)) with
        | some rest => some (⟨r - 1, by omega⟩ :: rest)
        | none => none
      else none

private def decode (k L x : Nat) : Option (List (Fin k)) :=
  if x = 0 then none else decodeAux k L x

private theorem encode_lt (k : Nat) : ∀ (L : Nat) (w : List (Fin k)),
    w.length ≤ L → encode k w < (k + 1) ^ L
  | 0, [], _ => by simp [encode]
  | L + 1, [], _ => Nat.pow_pos (Nat.succ_pos k)
  | L + 1, d :: rest, h => by
    have ih := encode_lt k L rest (by simp at h; omega)
    have hd : d.val + 1 ≤ k := d.isLt
    simp only [encode, Nat.pow_succ]
    have h1 : (k + 1) * encode k rest + (k + 1) ≤ (k + 1) ^ L * (k + 1) := by
      calc (k + 1) * encode k rest + (k + 1)
          = (encode k rest + 1) * (k + 1) := by rw [Nat.mul_comm (k + 1) (encode k rest), Nat.add_mul, Nat.one_mul]
        _ ≤ (k + 1) ^ L * (k + 1) := Nat.mul_le_mul_right _ ih
    omega

private theorem encode_ne_zero (k : Nat) {w : List (Fin k)} (hw : w ≠ []) : encode k w ≠ 0 := by
  cases w with | nil => exact absurd rfl hw | cons _ _ => simp [encode]

private theorem decodeAux_encode (k : Nat) : ∀ (L : Nat) (w : List (Fin k)),
    w.length ≤ L → decodeAux k L (encode k w) = some w
  | 0, [], _ => rfl
  | L + 1, [], _ => rfl
  | L + 1, d :: rest, h => by
    have hd : d.val < k := d.isLt
    have hne : encode k (d :: rest) ≠ 0 := by simp [encode]
    have hmod : encode k (d :: rest) % (k + 1) = d.val + 1 := by
      simp only [encode]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv : encode k (d :: rest) / (k + 1) = encode k rest := by
      simp only [encode]; rw [Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have ih := decodeAux_encode k L rest (by simp at h; omega)
    simp only [decodeAux, if_neg hne, hmod, hdiv, ih, dif_pos (show 1 ≤ d.val + 1 ∧ d.val + 1 ≤ k by omega)]
    congr 2

private theorem decode_encode (k L : Nat) {w : List (Fin k)} (hne : w ≠ []) (hle : w.length ≤ L) :
    decode k L (encode k w) = some w := by
  simp only [decode, if_neg (encode_ne_zero k hne), decodeAux_encode k L w hle]

private theorem decodeAux_props (k : Nat) : ∀ (L x : Nat) (w : List (Fin k)),
    decodeAux k L x = some w → w.length ≤ L ∧ encode k w = x
  | 0, x, w, h => by
    simp only [decodeAux] at h; split at h
    · injection h with hw; subst hw; exact ⟨by simp, by simp [encode, *]⟩
    · cases h
  | L + 1, x, w, h => by
    simp only [decodeAux] at h; split at h
    · injection h with hw; subst hw; exact ⟨by simp, by simp [encode, *]⟩
    · split at h
      · rename_i hne hcond
        split at h
        · rename_i rest hrec
          injection h with hw; subst hw
          have ih := decodeAux_props k L (x / (k + 1)) rest hrec
          refine ⟨by simp; omega, ?_⟩
          simp only [encode, ih.2]
          have hdm := Nat.mod_add_div x (k + 1)
          omega
        · cases h
      · cases h

private theorem decode_props {k L x : Nat} {w : List (Fin k)} (h : decode k L x = some w) :
    w ≠ [] ∧ w.length ≤ L ∧ encode k w = x := by
  simp only [decode] at h; split at h
  · cases h
  · rename_i hne
    have hp := decodeAux_props k L x w h
    refine ⟨?_, hp.1, hp.2⟩
    intro hw; subst hw; exact hne hp.2.symm

/-! ### 2. Word evaluation, powers, and nilpotent semigroups -/

private def evalWord (S : FinSemigroup) {k : Nat} (a : Fin k → Fin S.n) :
    (w : List (Fin k)) → w ≠ [] → Fin S.n
  | [i], _ => a i
  | i :: j :: rest, _ => S.mul (a i) (evalWord S a (j :: rest) (List.cons_ne_nil _ _))

private theorem evalWord_append (S : FinSemigroup) {k : Nat} (a : Fin k → Fin S.n)
    (u v : List (Fin k)) (hu : u ≠ []) (hv : v ≠ []) :
    evalWord S a (u ++ v) (by intro h; exact hu (List.append_eq_nil_iff.mp h).1) =
      S.mul (evalWord S a u hu) (evalWord S a v hv) := by
  induction u with
  | nil => exact absurd rfl hu
  | cons i rest ih =>
    cases rest with
    | nil => cases v with | nil => exact absurd rfl hv | cons _ _ => rfl
    | cons j r1 =>
      have hne : j :: r1 ≠ [] := List.cons_ne_nil _ _
      show S.mul (a i) (evalWord S a ((j :: r1) ++ v) _) =
        S.mul (S.mul (a i) (evalWord S a (j :: r1) hne)) (evalWord S a v hv)
      rw [ih hne, S.mul_assoc]

private def powList {α : Type} (w : List α) : Nat → List α
  | 0 => w
  | m + 1 => powList w m ++ w

private theorem powList_length {α : Type} (w : List α) : ∀ m, (powList w m).length = (m + 1) * w.length
  | 0 => by simp [powList]
  | m + 1 => by simp only [powList, List.length_append, powList_length w m]; exact (Nat.succ_mul (m + 1) w.length).symm

private theorem powList_ne_nil {α : Type} {w : List α} (hw : w ≠ []) : ∀ m, powList w m ≠ []
  | 0 => hw
  | m + 1 => by intro h; exact hw (List.append_eq_nil_iff.mp h).2

private theorem evalWord_powList (S : FinSemigroup) {k : Nat} (a : Fin k → Fin S.n)
    (w : List (Fin k)) (hw : w ≠ []) : ∀ m,
    evalWord S a (powList w m) (powList_ne_nil hw m) = powPos S (evalWord S a w hw) m
  | 0 => rfl
  | m + 1 => by
    simp only [powList, powPos]
    rw [evalWord_append S a (powList w m) w (powList_ne_nil hw m) hw, evalWord_powList S a w hw m]

private def IsNilpotent (S : FinSemigroup) (L : Nat) (z : Fin S.n) : Prop :=
  (∀ x, S.mul z x = z ∧ S.mul x z = z) ∧
  (∀ {k} (a : Fin k → Fin S.n) (w : List (Fin k)) (hw : w ≠ []),
    L < w.length → evalWord S a w hw = z)

private theorem isNilpotent_mono {S : FinSemigroup} {L1 L2 : Nat} {z : Fin S.n}
    (h : IsNilpotent S L1 z) (hle : L1 ≤ L2) : IsNilpotent S L2 z :=
  ⟨h.1, fun a w hw hlt => h.2 a w hw (by omega)⟩

private def freeNilp (k L : Nat) : FinSemigroup where
  n := (k + 1) ^ L
  nonempty := Nat.pow_pos (Nat.succ_pos k)
  mul x y :=
    match decode k L x.val, decode k L y.val with
    | some u, some v =>
      if h : u.length + v.length ≤ L then
        ⟨encode k (u ++ v), encode_lt k L (u ++ v) (by simp; exact h)⟩
      else ⟨0, Nat.pow_pos (Nat.succ_pos k)⟩
    | _, _ => ⟨0, Nat.pow_pos (Nat.succ_pos k)⟩
  mul_assoc a b c := by
    cases ha : decode k L a.val with
    | none => simp [decode]
    | some u =>
      cases hb : decode k L b.val with
      | none => simp [decode]
      | some v =>
        cases hc : decode k L c.val with
        | none => by_cases h1 : u.length + v.length ≤ L <;> simp [h1, decode]
        | some w =>
          have hu := (decode_props ha).1; have hv := (decode_props hb).1; have hw := (decode_props hc).1
          have huv : u ++ v ≠ [] := by intro h; exact hu (List.append_eq_nil_iff.mp h).1
          have hvw : v ++ w ≠ [] := by intro h; exact hv (List.append_eq_nil_iff.mp h).1
          by_cases h1 : u.length + v.length ≤ L <;> by_cases h2 : v.length + w.length ≤ L
          · simp only [dif_pos h1, dif_pos h2,
              decode_encode k L huv (by simp; exact h1),
              decode_encode k L hvw (by simp; exact h2), List.length_append]
            by_cases h3 : u.length + v.length + w.length ≤ L
            · have h3' : u.length + (v.length + w.length) ≤ L := by omega
              simp only [dif_pos h3, dif_pos h3', List.append_assoc]
            · have h3' : ¬ (u.length + (v.length + w.length) ≤ L) := by omega
              simp only [dif_neg h3, dif_neg h3']
          · have h3 : ¬ ((u ++ v).length + w.length ≤ L) := by simp; omega
            have hdec := decode_encode k L huv (by simp; exact h1)
            simp only [dif_pos h1, dif_neg h2, hdec, dif_neg h3]
            simp [decode]
          · have h3 : ¬ (u.length + (v ++ w).length ≤ L) := by simp; omega
            have hdec := decode_encode k L hvw (by simp; exact h2)
            simp only [dif_neg h1, dif_pos h2, hdec, dif_neg h3]
            simp [decode]
          · simp only [dif_neg h1, dif_neg h2, decode, ite_true]

private def freeNilpZero (k L : Nat) : Fin (freeNilp k L).n := ⟨0, Nat.pow_pos (Nat.succ_pos k)⟩

private theorem freeNilp_mul (k L : Nat) (x y : Fin (freeNilp k L).n) :
    (freeNilp k L).mul x y =
      match decode k L x.val, decode k L y.val with
      | some u, some v =>
        if h : u.length + v.length ≤ L then
          ⟨encode k (u ++ v), encode_lt k L (u ++ v) (by simp; exact h)⟩
        else freeNilpZero k L
      | _, _ => freeNilpZero k L := rfl

private def freeNilpGen (k L : Nat) (hL : 1 ≤ L) (i : Fin k) : Fin (freeNilp k L).n :=
  ⟨encode k [i], encode_lt k L [i] (by simp; exact hL)⟩

private def freeNilpHom {k L : Nat} {S : FinSemigroup} {z : Fin S.n}
    (hN : IsNilpotent S L z) (a : Fin k → Fin S.n) : SemigroupHom (freeNilp k L) S where
  toFun x :=
    match h : decode k L x.val with
    | some w => evalWord S a w (decode_props h).1
    | none => z
  map_mul x y := by
    split
    · rename_i w hw
      split
      · rename_i u hx
        split
        · rename_i v hy
          have hu := (decode_props hx).1; have hv := (decode_props hy).1
          have huv : u ++ v ≠ [] := by intro h; exact hu (List.append_eq_nil_iff.mp h).1
          simp only [freeNilp, hx, hy] at hw
          by_cases hlen : u.length + v.length ≤ L
          · simp only [dif_pos hlen, decode_encode k L huv (by simp; exact hlen)] at hw
            cases hw
            exact evalWord_append S a u v hu hv
          · simp only [dif_neg hlen, decode, ite_true] at hw
            cases hw
        · rename_i hy
          have h0 : ((freeNilp k L).mul x y).val = 0 := by simp [freeNilp, hx, hy]
          rw [h0] at hw; simp [decode] at hw
      · rename_i hx
        have h0 : ((freeNilp k L).mul x y).val = 0 := by simp [freeNilp, hx]
        rw [h0] at hw; simp [decode] at hw
    · rename_i hw
      split
      · rename_i u hx
        split
        · rename_i v hy
          have hu := (decode_props hx).1; have hv := (decode_props hy).1
          have huv : u ++ v ≠ [] := by intro h; exact hu (List.append_eq_nil_iff.mp h).1
          simp only [freeNilp, hx, hy] at hw
          by_cases hlen : u.length + v.length ≤ L
          · simp only [dif_pos hlen, decode_encode k L huv (by simp; exact hlen)] at hw
            cases hw
          · rw [← evalWord_append S a u v hu hv]
            exact (hN.2 a (u ++ v) huv (by simp; omega)).symm
        · exact (hN.1 _).2.symm
      · split
        · exact (hN.1 _).1.symm
        · exact (hN.1 z).1.symm

private theorem freeNilp_nilpotent (k L : Nat) (hL : 1 ≤ L) :
    IsNilpotent (freeNilp k L) L (freeNilpZero k L) := by
  refine ⟨fun x => ⟨by apply Fin.ext; simp [freeNilp, freeNilpZero, decode],
    by apply Fin.ext; dsimp only [freeNilp, freeNilpZero]; cases hdx : decode k L x.val <;> simp [decode]⟩, ?_⟩
  intro m a w hw hlen
  have haux : ∀ (u : List (Fin m)) (hu : u ≠ []),
      (∃ v, decode k L (evalWord (freeNilp k L) a u hu).val = some v ∧ u.length ≤ v.length) ∨
      (decode k L (evalWord (freeNilp k L) a u hu).val = none ∧
        (2 ≤ u.length → evalWord (freeNilp k L) a u hu = freeNilpZero k L)) := by
    intro u hu
    induction u with
    | nil => exact absurd rfl hu
    | cons i rest ih =>
      cases rest with
      | nil =>
        cases hdec : decode k L (a i).val with
        | none => exact Or.inr ⟨hdec, fun h => by simp at h⟩
        | some v =>
          have hv := (decode_props hdec).1
          exact Or.inl ⟨v, hdec, by cases v with | nil => exact absurd rfl hv | cons _ _ => simp⟩
      | cons j r1 =>
        have hne : j :: r1 ≠ [] := List.cons_ne_nil _ _
        have hstep := ih hne
        cases hi : decode k L (a i).val with
        | none =>
          have hmul : evalWord (freeNilp k L) a (i :: j :: r1) hu = freeNilpZero k L := by
            change (freeNilp k L).mul (a i) (evalWord (freeNilp k L) a (j :: r1) hne) = freeNilpZero k L
            rw [freeNilp_mul, hi]
          exact Or.inr ⟨by rw [hmul]; simp [freeNilpZero, decode], fun _ => hmul⟩
        | some v1 =>
          cases hstep with
          | inr hnone =>
            have hmul : evalWord (freeNilp k L) a (i :: j :: r1) hu = freeNilpZero k L := by
              change (freeNilp k L).mul (a i) (evalWord (freeNilp k L) a (j :: r1) hne) = freeNilpZero k L
              rw [freeNilp_mul, hi, hnone.1]
            exact Or.inr ⟨by rw [hmul]; simp [freeNilpZero, decode], fun _ => hmul⟩
          | inl hsome =>
            let ⟨v2, hv2, hlen2⟩ := hsome
            have hv1ne := (decode_props hi).1
            have hv12 : v1 ++ v2 ≠ [] := by intro h; exact hv1ne (List.append_eq_nil_iff.mp h).1
            by_cases hsum : v1.length + v2.length ≤ L
            · left
              refine ⟨v1 ++ v2, ?_, ?_⟩
              · have hmul : evalWord (freeNilp k L) a (i :: j :: r1) hu =
                    ⟨encode k (v1 ++ v2), encode_lt k L (v1 ++ v2) (by simp; exact hsum)⟩ := by
                  change (freeNilp k L).mul (a i) (evalWord (freeNilp k L) a (j :: r1) hne) = _
                  rw [freeNilp_mul, hi, hv2]; simp only [dif_pos hsum]
                rw [hmul]
                exact decode_encode k L hv12 (by simp; exact hsum)
              · have hv1pos : 1 ≤ v1.length := by cases v1 with | nil => exact absurd rfl hv1ne | cons _ _ => simp
                simp at hlen2 ⊢; omega
            · right
              have hmul : evalWord (freeNilp k L) a (i :: j :: r1) hu = freeNilpZero k L := by
                change (freeNilp k L).mul (a i) (evalWord (freeNilp k L) a (j :: r1) hne) = freeNilpZero k L
                rw [freeNilp_mul, hi, hv2]; simp only [dif_neg hsum]
              exact ⟨by rw [hmul]; simp [freeNilpZero, decode], fun _ => hmul⟩
  cases haux w hw with
  | inl hsome => let ⟨v, hv, hle⟩ := hsome; have hvle := (decode_props hv).2.1; omega
  | inr hnone => exact hnone.2 (by omega)

/-! ### 3. Classification of implicit operations on finite nilpotent semigroups -/

private theorem evalWord_freeNilp_gen (k L : Nat) (hL : 1 ≤ L) (u : List (Fin k)) (hu : u ≠ []) :
    evalWord (freeNilp k L) (freeNilpGen k L hL) u hu =
      if h : u.length ≤ L then ⟨encode k u, encode_lt k L u h⟩ else freeNilpZero k L := by
  induction u with
  | nil => exact absurd rfl hu
  | cons i rest ih =>
    cases rest with
    | nil => simp [evalWord, freeNilpGen, hL]
    | cons j r1 =>
      have hne : j :: r1 ≠ [] := List.cons_ne_nil _ _
      change (freeNilp k L).mul (freeNilpGen k L hL i)
        (evalWord (freeNilp k L) (freeNilpGen k L hL) (j :: r1) hne) = _
      rw [ih hne, freeNilp_mul]
      have hi : decode k L (freeNilpGen k L hL i).val = some [i] :=
        decode_encode k L (List.cons_ne_nil i []) (by simp; exact hL)
      rw [hi]
      by_cases hr : (j :: r1).length ≤ L
      · rw [dif_pos hr]
        have hdec2 : decode k L (encode k (j :: r1)) = some (j :: r1) := decode_encode k L hne hr
        rw [hdec2]; dsimp only
        by_cases hall : (i :: j :: r1).length ≤ L
        · have hsum : [i].length + (j :: r1).length ≤ L := by simp at hall ⊢; omega
          rw [dif_pos hsum, dif_pos hall]; rfl
        · have hsum : ¬ ([i].length + (j :: r1).length ≤ L) := by simp at hall ⊢; omega
          rw [dif_neg hsum, dif_neg hall]
      · have hall : ¬ (i :: j :: r1).length ≤ L := by simp at hr ⊢; omega
        rw [dif_neg hr, dif_neg hall]
        have hd0 : decode k L (freeNilpZero k L).val = none := by simp [freeNilpZero, decode]
        rw [hd0]

private theorem classifyOp {k : Nat} (π : ImplicitOp k) :
    (∀ (S : FinSemigroup) (L : Nat) (z : Fin S.n), 1 ≤ L → IsNilpotent S L z →
      ∀ a : Fin k → Fin S.n, π.eval S a = z) ∨
    (∃ (w : List (Fin k)) (hw : w ≠ []),
      ∀ (S : FinSemigroup) (L : Nat) (z : Fin S.n), 1 ≤ L → IsNilpotent S L z →
        ∀ a : Fin k → Fin S.n, π.eval S a = evalWord S a w hw) := by
  by_cases hEx : ∃ (L0 : Nat) (hL0 : 1 ≤ L0) (w : List (Fin k)),
      decode k L0 (π.eval (freeNilp k L0) (freeNilpGen k L0 hL0)).val = some w
  · right
    let ⟨L0, hL0, w, hwDec⟩ := hEx
    have hwProps := decode_props hwDec
    refine ⟨w, hwProps.1, fun S L z hL hN a => ?_⟩
    let L' := max L L0
    have hL' : 1 ≤ L' := Nat.le_trans hL (Nat.le_max_left L L0)
    have hN' : IsNilpotent S L' z := isNilpotent_mono hN (Nat.le_max_left L L0)
    let proj : SemigroupHom (freeNilp k L') (freeNilp k L0) :=
      freeNilpHom (isNilpotent_mono (freeNilp_nilpotent k L0 hL0) (Nat.le_max_right L L0))
        (freeNilpGen k L0 hL0)
    have hEqGen : (fun i => proj.toFun (freeNilpGen k L' hL' i)) = freeNilpGen k L0 hL0 := by
      funext i
      have hdec : decode k L' (freeNilpGen k L' hL' i).val = some [i] :=
        decode_encode k L' (List.cons_ne_nil i []) (by simp; exact hL')
      dsimp only [proj, freeNilpHom]; split
      · rename_i w' hw'; rw [hdec] at hw'; cases hw'; rfl
      · rename_i hw'; rw [hdec] at hw'; cases hw'
    have hNatP := π.natural proj (freeNilpGen k L' hL')
    rw [hEqGen] at hNatP
    have hDecL' : decode k L' (π.eval (freeNilp k L') (freeNilpGen k L' hL')).val = some w := by
      cases hcur : decode k L' (π.eval (freeNilp k L') (freeNilpGen k L' hL')).val with
      | none =>
        have hzero : proj.toFun (π.eval (freeNilp k L') (freeNilpGen k L' hL')) = freeNilpZero k L0 := by
          dsimp only [proj, freeNilpHom]; split
          · rename_i w' hw'; rw [hcur] at hw'; cases hw'
          · rfl
        rw [hzero] at hNatP; rw [← hNatP] at hwDec; simp [freeNilpZero, decode] at hwDec
      | some u =>
        have hu := (decode_props hcur).1
        have hpv : proj.toFun (π.eval (freeNilp k L') (freeNilpGen k L' hL')) =
            evalWord (freeNilp k L0) (freeNilpGen k L0 hL0) u hu := by
          dsimp only [proj, freeNilpHom]; split
          · rename_i w' hw'; rw [hcur] at hw'; cases hw'; rfl
          · rename_i hw'; rw [hcur] at hw'; cases hw'
        rw [hpv, evalWord_freeNilp_gen k L0 hL0 u hu] at hNatP
        rw [← hNatP] at hwDec
        by_cases hule : u.length ≤ L0
        · simp only [dif_pos hule, decode_encode k L0 hu hule] at hwDec
          injection hwDec with huw; rw [huw]
        · simp only [dif_neg hule, freeNilpZero, decode, ite_true] at hwDec; cases hwDec
    let φ : SemigroupHom (freeNilp k L') S := freeNilpHom hN' a
    have hφGen : (fun i => φ.toFun (freeNilpGen k L' hL' i)) = a := by
      funext i
      have hdec : decode k L' (freeNilpGen k L' hL' i).val = some [i] :=
        decode_encode k L' (List.cons_ne_nil i []) (by simp; exact hL')
      dsimp only [φ, freeNilpHom]; split
      · rename_i w' hw'; rw [hdec] at hw'; cases hw'; rfl
      · rename_i hw'; rw [hdec] at hw'; cases hw'
    have hNatS := π.natural φ (freeNilpGen k L' hL')
    rw [hφGen] at hNatS; rw [← hNatS]
    dsimp only [φ, freeNilpHom]; split
    · rename_i w' hw'; rw [hDecL'] at hw'; cases hw'; rfl
    · rename_i hw'; rw [hDecL'] at hw'; cases hw'
  · left
    intro S L z hL hN a
    have hNone : decode k L (π.eval (freeNilp k L) (freeNilpGen k L hL)).val = none := by
      cases hdec : decode k L (π.eval (freeNilp k L) (freeNilpGen k L hL)).val with
      | none => rfl
      | some w => exact absurd ⟨L, hL, w, hdec⟩ hEx
    let φ : SemigroupHom (freeNilp k L) S := freeNilpHom hN a
    have hφGen : (fun i => φ.toFun (freeNilpGen k L hL i)) = a := by
      funext i
      have hdec : decode k L (freeNilpGen k L hL i).val = some [i] :=
        decode_encode k L (List.cons_ne_nil i []) (by simp; exact hL)
      dsimp only [φ, freeNilpHom]; split
      · rename_i w' hw'; rw [hdec] at hw'; cases hw'; rfl
      · rename_i hw'; rw [hdec] at hw'; cases hw'
    have hNatS := π.natural φ (freeNilpGen k L hL)
    rw [hφGen] at hNatS; rw [← hNatS]
    dsimp only [φ, freeNilpHom]; split
    · rename_i w' hw'; rw [hNone] at hw'; cases hw'
    · rfl

/-! ### 4. Commutative truncated nilpotent semigroup -/

private def commNilp (d : Nat) : FinSemigroup where
  n := d + 1
  nonempty := Nat.succ_pos d
  mul x y :=
    if x.val = 0 ∨ y.val = 0 then ⟨0, Nat.succ_pos d⟩
    else if h : x.val + y.val ≤ d then ⟨x.val + y.val, by omega⟩
    else ⟨0, Nat.succ_pos d⟩
  mul_assoc a b c := by
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> by_cases hc : c.val = 0 <;>
      simp only [ha, hb, hc, true_or, or_true, false_or, ite_true, ite_false]
    by_cases hab : a.val + b.val ≤ d <;> by_cases hbc : b.val + c.val ≤ d
    · simp only [dif_pos hab, dif_pos hbc]
      have hab0 : a.val + b.val ≠ 0 := by omega
      have hbc0 : b.val + c.val ≠ 0 := by omega
      simp only [hab0, hbc0, or_false, ite_false]
      by_cases habc : a.val + b.val + c.val ≤ d
      · have habc' : a.val + (b.val + c.val) ≤ d := by omega
        simp only [dif_pos habc, dif_pos habc']; apply Fin.ext; dsimp only; omega
      · have habc' : ¬ (a.val + (b.val + c.val) ≤ d) := by omega
        simp only [dif_neg habc, dif_neg habc']
    · have hab0 : a.val + b.val ≠ 0 := by omega
      have hnot : ¬ (a.val + b.val + c.val ≤ d) := by omega
      simp only [dif_pos hab, dif_neg hbc, hab0, or_self, ite_false, dif_neg hnot, ite_true]
    · have hbc0 : b.val + c.val ≠ 0 := by omega
      have hnot : ¬ (a.val + (b.val + c.val) ≤ d) := by omega
      simp only [dif_neg hab, dif_pos hbc, hbc0, ite_false, dif_neg hnot, true_or, ite_true]
    · simp only [dif_neg hab, dif_neg hbc, true_or, ite_true]

private theorem commNilp_mul (d : Nat) (x y : Fin (commNilp d).n) :
    (commNilp d).mul x y =
      if x.val = 0 ∨ y.val = 0 then ⟨0, Nat.succ_pos d⟩
      else if h : x.val + y.val ≤ d then ⟨x.val + y.val, Nat.lt_succ_of_le h⟩
      else ⟨0, Nat.succ_pos d⟩ := rfl

private theorem commNilp_inIsbell (d : Nat) : InIsbellPseudovariety (commNilp d) := by
  intro p _ x y
  have hcomm : ∀ a b : Fin (commNilp d).n, (commNilp d).mul a b = (commNilp d).mul b a := by
    intro a b
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
      simp only [commNilp, ha, hb, true_or, or_true, false_or, ite_true, ite_false]
    by_cases hab : a.val + b.val ≤ d
    · have hba : b.val + a.val ≤ d := by omega
      simp only [dif_pos hab, dif_pos hba]; apply Fin.ext; dsimp only; omega
    · have hba : ¬ (b.val + a.val ≤ d) := by omega
      simp only [dif_neg hab, dif_neg hba]
  dsimp only; rw [hcomm (pow (commNilp d) x p) (pow (commNilp d) y p)]

private theorem commNilp_nilp (d : Nat) : IsNilpotent (commNilp d) d ⟨0, Nat.succ_pos d⟩ := by
  refine ⟨fun x => ⟨by simp [commNilp], by simp [commNilp]⟩, ?_⟩
  intro k a w hw hlen
  have haux : ∀ (u : List (Fin k)) (hu : u ≠ []),
      (evalWord (commNilp d) a u hu).val = 0 ∨ u.length ≤ (evalWord (commNilp d) a u hu).val := by
    intro u hu
    induction u with
    | nil => exact absurd rfl hu
    | cons i rest ih =>
      cases rest with
      | nil =>
        by_cases h0 : (a i).val = 0
        · exact Or.inl h0
        · exact Or.inr (by simp [evalWord]; omega)
      | cons j r1 =>
        have hne : j :: r1 ≠ [] := List.cons_ne_nil _ _
        have hstep := ih hne
        show ((commNilp d).mul (a i) (evalWord (commNilp d) a (j :: r1) hne)).val = 0 ∨ _
        by_cases ha : (a i).val = 0
        · left; rw [commNilp_mul, if_pos (Or.inl ha)]
        · cases hstep with
          | inl h0 => left; rw [commNilp_mul, if_pos (Or.inr h0)]
          | inr hle =>
            have hb : (evalWord (commNilp d) a (j :: r1) hne).val ≠ 0 := by simp at hle; omega
            have hnot : ¬ ((a i).val = 0 ∨ (evalWord (commNilp d) a (j :: r1) hne).val = 0) :=
              fun h => h.elim ha hb
            by_cases hsum : (a i).val + (evalWord (commNilp d) a (j :: r1) hne).val ≤ d
            · right; simp only [evalWord, commNilp_mul, if_neg hnot, dif_pos hsum]
              simp only [List.length_cons] at hle ⊢; omega
            · left; rw [commNilp_mul, if_neg hnot, dif_neg hsum]
  cases haux w hw with
  | inl h0 => exact Fin.ext h0
  | inr hle => have hlt : (evalWord (commNilp d) a w hw).val < d + 1 := (evalWord (commNilp d) a w hw).isLt; omega

private theorem commNilp_eval_ones (d : Nat) (hd : 1 ≤ d) {k : Nat} (w : List (Fin k))
    (hw : w ≠ []) (hlen : w.length ≤ d) :
    (evalWord (commNilp d) (fun _ => ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)⟩) w hw).val = w.length := by
  induction w with
  | nil => exact absurd rfl hw
  | cons i rest ih =>
    cases rest with
    | nil => rfl
    | cons j r1 =>
      have hne : j :: r1 ≠ [] := List.cons_ne_nil _ _
      have hsub := ih hne (by simp at hlen ⊢; omega)
      show ((commNilp d).mul ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)⟩ (evalWord (commNilp d) (fun _ => ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)⟩) (j :: r1) hne)).val = _
      have hb : (evalWord (commNilp d) (fun _ => ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)⟩) (j :: r1) hne).val ≠ 0 := by rw [hsub]; simp
      have hsum : 1 + (evalWord (commNilp d) (fun _ => ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)⟩) (j :: r1) hne).val ≤ d := by
        rw [hsub]; simp at hlen ⊢; omega
      have hnot : ¬ ((1 : Nat) = 0 ∨ (evalWord (commNilp d) (fun _ => ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)⟩) (j :: r1) hne).val = 0) :=
        fun h => h.elim (by decide) hb
      rw [commNilp_mul]; dsimp only at *; rw [if_neg hnot, dif_pos hsum]; dsimp only; rw [hsub]; simp only [List.length_cons]; omega

/-! ### 5. Truncated Isbell quotient of freeNilp -/

private inductive IsbellRel (k L : Nat) :
    Fin (freeNilp k L).n → Fin (freeNilp k L).n → Prop where
  | refl (x) : IsbellRel k L x x
  | symm {x y} : IsbellRel k L x y → IsbellRel k L y x
  | trans {x y z} : IsbellRel k L x y → IsbellRel k L y z → IsbellRel k L x z
  | mulL {z x y} : IsbellRel k L x y → IsbellRel k L ((freeNilp k L).mul z x) ((freeNilp k L).mul z y)
  | mulR {x y z} : IsbellRel k L x y → IsbellRel k L ((freeNilp k L).mul x z) ((freeNilp k L).mul y z)
  | isbell (q : Nat) (hq : IsPrime q) (x y : Fin (freeNilp k L).n) :
      IsbellRel k L
        ((freeNilp k L).mul ((freeNilp k L).mul (pow (freeNilp k L) x q) (pow (freeNilp k L) y q))
                            ((freeNilp k L).mul (pow (freeNilp k L) x q) (pow (freeNilp k L) y q)))
        ((freeNilp k L).mul ((freeNilp k L).mul (pow (freeNilp k L) y q) (pow (freeNilp k L) x q))
                            ((freeNilp k L).mul (pow (freeNilp k L) y q) (pow (freeNilp k L) x q)))

private theorem freeNilp_powPos (k L : Nat) {x : Fin (freeNilp k L).n} : ∀ m,
    match decode k L x.val with
    | some u =>
      powPos (freeNilp k L) x m =
        if h : (m + 1) * u.length ≤ L then
          ⟨encode k (powList u m), encode_lt k L (powList u m) (by rw [powList_length]; exact h)⟩
        else freeNilpZero k L
    | none => m ≥ 1 → powPos (freeNilp k L) x m = freeNilpZero k L
  | 0 => by
    cases hx : decode k L x.val with
    | none => intro h; omega
    | some u =>
      have hp := decode_props hx
      have h1 : (0 + 1) * u.length ≤ L := by omega
      simp only [powPos, powList, dif_pos h1]; exact Fin.ext hp.2.2.symm
  | m + 1 => by
    have ih := freeNilp_powPos k L (x := x) m
    cases hx : decode k L x.val with
    | none =>
      intro _; simp only [powPos, freeNilp, freeNilpZero]
      cases decode k L (powPos (freeNilp k L) x m).val <;> simp [hx]
    | some u =>
      simp only [hx] at ih; simp only [powPos, ih]
      have hu := (decode_props hx).1
      by_cases hm : (m + 1) * u.length ≤ L
      · rw [dif_pos hm, freeNilp_mul, hx,
            decode_encode k L (powList_ne_nil hu m) (by rw [powList_length]; exact hm)]
        dsimp only
        by_cases hm1 : (powList u m).length + u.length ≤ L
        · have hm1' : (m + 1 + 1) * u.length ≤ L := by
            rw [powList_length] at hm1; rw [Nat.succ_mul]; exact hm1
          rw [dif_pos hm1, dif_pos hm1']; rfl
        · have hm1' : ¬ ((m + 1 + 1) * u.length ≤ L) := by
            rw [powList_length] at hm1; rw [Nat.succ_mul]; exact hm1
          rw [dif_neg hm1, dif_neg hm1']
      · have hm1' : ¬ ((m + 1 + 1) * u.length ≤ L) := by rw [Nat.succ_mul]; omega
        apply Fin.ext; simp only [dif_neg hm, dif_neg hm1', freeNilp, freeNilpZero, decode, ite_true]

private theorem freeNilp_isbellWord (k L q : Nat) (hq : 2 ≤ q) (x y : Fin (freeNilp k L).n) :
    let xy := (freeNilp k L).mul (pow (freeNilp k L) x q) (pow (freeNilp k L) y q)
    (freeNilp k L).mul xy xy =
      match decode k L x.val, decode k L y.val with
      | some u, some v =>
        let w := (powList u (q - 1) ++ powList v (q - 1)) ++ (powList u (q - 1) ++ powList v (q - 1))
        if h : w.length ≤ L then ⟨encode k w, encode_lt k L w h⟩ else freeNilpZero k L
      | _, _ => freeNilpZero k L := by
  have hq1 : 1 ≤ q - 1 := by omega
  have hpx := freeNilp_powPos k L (x := x) (q - 1)
  have hpy := freeNilp_powPos k L (x := y) (q - 1)
  cases hx : decode k L x.val with
  | none =>
    simp only [hx] at hpx
    apply Fin.ext
    dsimp only [pow]; rw [hpx hq1]
    dsimp only [freeNilp, freeNilpZero]
    have hd0 : decode k L 0 = none := by simp [decode]
    rw [hd0]; dsimp only; rw [hd0]
  | some u =>
    cases hy : decode k L y.val with
    | none =>
      simp only [hy] at hpy
      apply Fin.ext
      dsimp only [pow]; rw [hpy hq1]
      dsimp only [freeNilp, freeNilpZero]
      have hd0 : decode k L 0 = none := by simp [decode]
      rw [hd0]
      cases decode k L (powPos (freeNilp k L) x (q - 1)).val <;> simp [hd0]
    | some v =>
      simp only [hx] at hpx; simp only [hy] at hpy
      have hu := (decode_props hx).1; have hv := (decode_props hy).1
      have hneU := powList_ne_nil hu (q - 1); have hneV := powList_ne_nil hv (q - 1)
      have hneUV : powList u (q - 1) ++ powList v (q - 1) ≠ [] := by
        intro h; exact hneU (List.append_eq_nil_iff.mp h).1
      simp only [pow, hpx, hpy]
      by_cases hqu : (q - 1 + 1) * u.length ≤ L
      · by_cases hqv : (q - 1 + 1) * v.length ≤ L
        · rw [dif_pos hqu, dif_pos hqv, freeNilp_mul, freeNilp_mul,
              decode_encode k L hneU (by rw [powList_length]; exact hqu),
              decode_encode k L hneV (by rw [powList_length]; exact hqv)]
          dsimp only
          by_cases huv : (powList u (q - 1)).length + (powList v (q - 1)).length ≤ L
          · rw [dif_pos huv, decode_encode k L hneUV (by simp; exact huv)]
            dsimp only
            by_cases h2 : (powList u (q - 1) ++ powList v (q - 1)).length +
                (powList u (q - 1) ++ powList v (q - 1)).length ≤ L
            · have h2' : ((powList u (q - 1) ++ powList v (q - 1)) ++
                  (powList u (q - 1) ++ powList v (q - 1))).length ≤ L := by rw [List.length_append]; exact h2
              rw [dif_pos h2, dif_pos h2']
            · have h2' : ¬ ((powList u (q - 1) ++ powList v (q - 1)) ++
                  (powList u (q - 1) ++ powList v (q - 1))).length ≤ L := by rw [List.length_append]; exact h2
              rw [dif_neg h2, dif_neg h2']
          · have h2' : ¬ ((powList u (q - 1) ++ powList v (q - 1)) ++
                (powList u (q - 1) ++ powList v (q - 1))).length ≤ L := by simp; omega
            have hd0 : decode k L (freeNilpZero k L).val = none := by simp [freeNilpZero, decode]
            rw [dif_neg huv, dif_neg h2', hd0]
        · have h2' : ¬ ((powList u (q - 1) ++ powList v (q - 1)) ++
              (powList u (q - 1) ++ powList v (q - 1))).length ≤ L := by
            simp only [List.length_append, powList_length]; omega
          apply Fin.ext
          have hd0 : decode k L 0 = none := by simp [decode]
          rw [dif_pos hqu, dif_neg hqv, dif_neg h2']
          dsimp only [freeNilp, freeNilpZero]
          rw [decode_encode k L hneU (by rw [powList_length]; exact hqu), hd0]; dsimp only; rw [hd0]
      · have h2' : ¬ ((powList u (q - 1) ++ powList v (q - 1)) ++
            (powList u (q - 1) ++ powList v (q - 1))).length ≤ L := by
          simp only [List.length_append, powList_length]; omega
        apply Fin.ext
        have hd0 : decode k L 0 = none := by simp [decode]
        rw [dif_neg hqu, dif_neg h2']
        dsimp only [freeNilp, freeNilpZero]
        rw [hd0]; dsimp only; rw [hd0]

private theorem isbellRel_len (k L : Nat) {x y : Fin (freeNilp k L).n} (h : IsbellRel k L x y) :
    (decode k L x.val).map List.length = (decode k L y.val).map List.length := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @mulL z x y _ ih =>
    cases hz : decode k L z.val with
    | none => simp [freeNilp, hz]
    | some wz =>
      cases hx : decode k L x.val <;> cases hy : decode k L y.val <;> simp [hx, hy] at ih
      · simp [freeNilp, hz, hx, hy]
      · rename_i wx wy
        have h1 : wz ++ wx ≠ [] := by intro h; exact (decode_props hz).1 (List.append_eq_nil_iff.mp h).1
        have h2 : wz ++ wy ≠ [] := by intro h; exact (decode_props hz).1 (List.append_eq_nil_iff.mp h).1
        by_cases hle : wz.length + wx.length ≤ L
        · have hle' : wz.length + wy.length ≤ L := by omega
          simp only [freeNilp_mul, hz, hx, hy, dif_pos hle',
            decode_encode k L h1 (by simp; exact hle), decode_encode k L h2 (by simp; exact hle'),
            Option.map_some, List.length_append, ih]
        · have hle' : ¬ (wz.length + wy.length ≤ L) := by omega
          simp only [freeNilp, hz, hx, hy, dif_neg hle, dif_neg hle']
  | @mulR x y z _ ih =>
    cases hz : decode k L z.val with
    | none => simp [freeNilp, hz]
    | some wz =>
      cases hx : decode k L x.val <;> cases hy : decode k L y.val <;> simp [hx, hy] at ih
      · simp [freeNilp, hz, hx, hy]
      · rename_i wx wy
        have h1 : wx ++ wz ≠ [] := by intro h; exact (decode_props hx).1 (List.append_eq_nil_iff.mp h).1
        have h2 : wy ++ wz ≠ [] := by intro h; exact (decode_props hy).1 (List.append_eq_nil_iff.mp h).1
        by_cases hle : wx.length + wz.length ≤ L
        · have hle' : wy.length + wz.length ≤ L := by omega
          simp only [freeNilp_mul, hz, hx, hy, dif_pos hle',
            decode_encode k L h1 (by simp; exact hle), decode_encode k L h2 (by simp; exact hle'),
            Option.map_some, List.length_append, ih]
        · have hle' : ¬ (wy.length + wz.length ≤ L) := by omega
          simp only [freeNilp, hz, hx, hy, dif_neg hle, dif_neg hle']
  | isbell q hq x y =>
    rw [freeNilp_isbellWord k L q hq.1 x y, freeNilp_isbellWord k L q hq.1 y x]
    cases hx : decode k L x.val with
    | none => cases decode k L y.val <;> rfl
    | some u =>
      cases hy : decode k L y.val with
      | none => rfl
      | some v =>
        have hne1 : (powList u (q - 1) ++ powList v (q - 1)) ++ (powList u (q - 1) ++ powList v (q - 1)) ≠ [] := by
          intro h; exact powList_ne_nil (decode_props hx).1 (q - 1)
            (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
        have hne2 : (powList v (q - 1) ++ powList u (q - 1)) ++ (powList v (q - 1) ++ powList u (q - 1)) ≠ [] := by
          intro h; exact powList_ne_nil (decode_props hy).1 (q - 1)
            (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
        have heqLen : ((powList u (q - 1) ++ powList v (q - 1)) ++ (powList u (q - 1) ++ powList v (q - 1))).length =
            ((powList v (q - 1) ++ powList u (q - 1)) ++ (powList v (q - 1) ++ powList u (q - 1))).length := by
          simp only [List.length_append]; omega
        by_cases hle : ((powList u (q - 1) ++ powList v (q - 1)) ++ (powList u (q - 1) ++ powList v (q - 1))).length ≤ L
        · have hle' : ((powList v (q - 1) ++ powList u (q - 1)) ++ (powList v (q - 1) ++ powList u (q - 1))).length ≤ L := by omega
          simp only [dif_pos hle', decode_encode k L hne1 hle, decode_encode k L hne2 hle',
            Option.map_some, heqLen]
        · have hle' : ¬ ((powList v (q - 1) ++ powList u (q - 1)) ++ (powList v (q - 1) ++ powList u (q - 1))).length ≤ L := by omega
          simp only [dif_neg hle, dif_neg hle']

private noncomputable def isbellRep (k L : Nat) (x : Fin (freeNilp k L).n) : Fin (freeNilp k L).n :=
  let P := fun m : Nat => ∃ hm : m < (freeNilp k L).n, IsbellRel k L x ⟨m, hm⟩
  let r := findLeast P (freeNilp k L).n
  ⟨r.val, by
    rcases r.property with hm | ⟨_, hnone⟩
    · exact hm.1
    · exact absurd ⟨x.isLt, .refl x⟩ (hnone x.val x.isLt)⟩

private theorem isbellRep_spec (k L : Nat) (x : Fin (freeNilp k L).n) :
    IsbellRel k L x (isbellRep k L x) ∧
    ∀ y : Fin (freeNilp k L).n, IsbellRel k L x y → (isbellRep k L x).val ≤ y.val := by
  let P := fun m : Nat => ∃ hm : m < (freeNilp k L).n, IsbellRel k L x ⟨m, hm⟩
  unfold isbellRep
  dsimp only
  rcases (findLeast P (freeNilp k L).n).property with h1 | ⟨_, hnone⟩
  · refine ⟨h1.2.1.2, fun y hy => ?_⟩
    by_contra hlt
    exact h1.2.2 y.val (Nat.lt_of_not_le hlt) ⟨y.isLt, hy⟩
  · exact absurd ⟨x.isLt, .refl x⟩ (hnone x.val x.isLt)

private theorem isbellRep_eq_of_rel (k L : Nat) {x y : Fin (freeNilp k L).n} (h : IsbellRel k L x y) :
    isbellRep k L x = isbellRep k L y := by
  have hx := isbellRep_spec k L x
  have hy := isbellRep_spec k L y
  have h1 := hx.2 (isbellRep k L y) (.trans h hy.1)
  have h2 := hy.2 (isbellRep k L x) (.trans (.symm h) hx.1)
  exact Fin.ext (by omega)

private noncomputable def isbellQuot (k L : Nat) : FinSemigroup where
  n := (freeNilp k L).n
  nonempty := (freeNilp k L).nonempty
  mul x y := isbellRep k L ((freeNilp k L).mul x y)
  mul_assoc a b c := by
    apply isbellRep_eq_of_rel
    have h1 : IsbellRel k L ((freeNilp k L).mul (isbellRep k L ((freeNilp k L).mul a b)) c)
        ((freeNilp k L).mul ((freeNilp k L).mul a b) c) := .mulR (.symm (isbellRep_spec k L _).1)
    have h2 : IsbellRel k L ((freeNilp k L).mul a (isbellRep k L ((freeNilp k L).mul b c)))
        ((freeNilp k L).mul a ((freeNilp k L).mul b c)) := .mulL (.symm (isbellRep_spec k L _).1)
    rw [(freeNilp k L).mul_assoc] at h1
    exact .trans h1 (.symm h2)

private theorem isbellQuot_powPos_rel (k L : Nat) (x : Fin (freeNilp k L).n) : ∀ m,
    IsbellRel k L (powPos (isbellQuot k L) x m) (powPos (freeNilp k L) x m)
  | 0 => .refl x
  | m + 1 => .trans (.symm (isbellRep_spec k L _).1) (.mulR (isbellQuot_powPos_rel k L x m))

private theorem isbellQuot_inIsbell (k L : Nat) : InIsbellPseudovariety (isbellQuot k L) := by
  intro p hp x y
  apply isbellRep_eq_of_rel
  have hx := isbellQuot_powPos_rel k L x (p - 1)
  have hy := isbellQuot_powPos_rel k L y (p - 1)
  have hxy : IsbellRel k L ((isbellQuot k L).mul (pow (isbellQuot k L) x p) (pow (isbellQuot k L) y p))
      ((freeNilp k L).mul (pow (freeNilp k L) x p) (pow (freeNilp k L) y p)) :=
    .trans (.symm (isbellRep_spec k L _).1) (.trans (.mulR hx) (.mulL hy))
  have hyx : IsbellRel k L ((isbellQuot k L).mul (pow (isbellQuot k L) y p) (pow (isbellQuot k L) x p))
      ((freeNilp k L).mul (pow (freeNilp k L) y p) (pow (freeNilp k L) x p)) :=
    .trans (.symm (isbellRep_spec k L _).1) (.trans (.mulR hy) (.mulL hx))
  exact .trans (.trans (.mulR hxy) (.mulL hxy))
    (.trans (.isbell p hp x y) (.symm (.trans (.mulR hyx) (.mulL hyx))))

private theorem isbellQuot_evalWord_rel (k L : Nat) {m : Nat} (a : Fin m → Fin (freeNilp k L).n)
    (u : List (Fin m)) (hu : u ≠ []) :
    IsbellRel k L (evalWord (isbellQuot k L) a u hu) (evalWord (freeNilp k L) a u hu) := by
  induction u with
  | nil => exact absurd rfl hu
  | cons i rest ih =>
    cases rest with
    | nil => exact .refl (a i)
    | cons j r1 => exact .trans (.symm (isbellRep_spec k L _).1) (.mulL (ih (List.cons_ne_nil _ _)))

private theorem isbellQuot_nilp (k L : Nat) (hL : 1 ≤ L) :
    IsNilpotent (isbellQuot k L) L (isbellRep k L (freeNilpZero k L)) := by
  have hN := freeNilp_nilpotent k L hL
  refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
  · apply isbellRep_eq_of_rel
    have h1 := IsbellRel.mulR (z := x) (.symm (isbellRep_spec k L (freeNilpZero k L)).1)
    rw [(hN.1 x).1] at h1; exact h1
  · apply isbellRep_eq_of_rel
    have h1 := IsbellRel.mulL (z := x) (.symm (isbellRep_spec k L (freeNilpZero k L)).1)
    rw [(hN.1 x).2] at h1; exact h1
  · intro m a w hw hlen
    have hr := isbellQuot_evalWord_rel k L a w hw
    rw [hN.2 a w hw hlen] at hr
    have h2 : evalWord (isbellQuot k L) a w hw = isbellRep k L (evalWord (isbellQuot k L) a w hw) := by
      cases w with
      | nil => exact absurd rfl hw
      | cons i rest =>
        cases rest with
        | nil => simp at hlen; omega
        | cons j r1 => exact isbellRep_eq_of_rel k L (isbellRep_spec k L ((freeNilp k L).mul (a i) (evalWord (isbellQuot k L) a (j :: r1) (List.cons_ne_nil _ _)))).1
    rw [h2]; exact isbellRep_eq_of_rel k L hr

private def evalNilp (k L : Nat) (S : FinSemigroup) (z : Fin S.n) (a : Fin k → Fin S.n)
    (x : Fin (freeNilp k L).n) : Fin S.n :=
  match h : decode k L x.val with
  | some w => evalWord S a w (decode_props h).1
  | none => z

private theorem evalNilp_some {k L : Nat} {S : FinSemigroup} {z : Fin S.n} {a : Fin k → Fin S.n}
    {x : Fin (freeNilp k L).n} {w : List (Fin k)} (h : decode k L x.val = some w) :
    evalNilp k L S z a x = evalWord S a w (decode_props h).1 := by
  unfold evalNilp; split
  · rename_i w' h'; rw [h] at h'; cases h'; rfl
  · rename_i h'; rw [h] at h'; cases h'

private theorem evalNilp_none {k L : Nat} {S : FinSemigroup} {z : Fin S.n} {a : Fin k → Fin S.n}
    {x : Fin (freeNilp k L).n} (h : decode k L x.val = none) :
    evalNilp k L S z a x = z := by
  unfold evalNilp; split
  · rename_i w' h'; rw [h] at h'; cases h'
  · rfl

private theorem isbellRel_sound {k L p : Nat} {S : FinSemigroup} {z : Fin S.n}
    (hp : L < 4 * p)
    (hOther : ∀ q : Nat, IsPrime q → q ≠ p → SatisfiesIsbellAt S q)
    (a : Fin k → Fin S.n) {x y : Fin (freeNilp k L).n} (h : IsbellRel k L x y) :
    evalNilp k L S z a x = evalNilp k L S z a y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @mulL u x y hxy ih =>
    have hlen := isbellRel_len k L hxy
    have hd0 : decode k L (freeNilpZero k L).val = none := by simp [freeNilpZero, decode]
    cases hu : decode k L u.val with
    | none =>
      rw [evalNilp_none (by rw [freeNilp_mul, hu]; exact hd0),
          evalNilp_none (by rw [freeNilp_mul, hu]; exact hd0)]
    | some wu =>
      cases hx : decode k L x.val <;> cases hy : decode k L y.val <;> simp [hx, hy] at hlen
      · rw [evalNilp_none (by rw [freeNilp_mul, hu, hx]; exact hd0),
            evalNilp_none (by rw [freeNilp_mul, hu, hy]; exact hd0)]
      · rename_i wx wy
        have hwu := (decode_props hu).1; have hwx := (decode_props hx).1; have hwy := (decode_props hy).1
        have h1 : wu ++ wx ≠ [] := by intro h; exact hwu (List.append_eq_nil_iff.mp h).1
        have h2 : wu ++ wy ≠ [] := by intro h; exact hwu (List.append_eq_nil_iff.mp h).1
        by_cases hle : wu.length + wx.length ≤ L
        · have hle' : wu.length + wy.length ≤ L := by omega
          have hd1 : decode k L ((freeNilp k L).mul u x).val = some (wu ++ wx) := by
            rw [freeNilp_mul, hu, hx]; dsimp only; rw [dif_pos hle]; exact decode_encode k L h1 (by simp; exact hle)
          have hd2 : decode k L ((freeNilp k L).mul u y).val = some (wu ++ wy) := by
            rw [freeNilp_mul, hu, hy]; dsimp only; rw [dif_pos hle']; exact decode_encode k L h2 (by simp; exact hle')
          rw [evalNilp_some hd1, evalNilp_some hd2,
              evalWord_append S a wu wx hwu hwx, evalWord_append S a wu wy hwu hwy]
          rw [evalNilp_some hx, evalNilp_some hy] at ih; rw [ih]
        · have hle' : ¬ (wu.length + wy.length ≤ L) := by omega
          rw [evalNilp_none (by rw [freeNilp_mul, hu, hx]; dsimp only; rw [dif_neg hle]; exact hd0),
              evalNilp_none (by rw [freeNilp_mul, hu, hy]; dsimp only; rw [dif_neg hle']; exact hd0)]
  | @mulR x y u hxy ih =>
    have hlen := isbellRel_len k L hxy
    have hd0 : decode k L (freeNilpZero k L).val = none := by simp [freeNilpZero, decode]
    cases hu : decode k L u.val with
    | none =>
      have h1 : decode k L ((freeNilp k L).mul x u).val = none := by
        rw [freeNilp_mul, hu]; cases decode k L x.val <;> exact hd0
      have h2 : decode k L ((freeNilp k L).mul y u).val = none := by
        rw [freeNilp_mul, hu]; cases decode k L y.val <;> exact hd0
      rw [evalNilp_none h1, evalNilp_none h2]
    | some wu =>
      cases hx : decode k L x.val <;> cases hy : decode k L y.val <;> simp [hx, hy] at hlen
      · rw [evalNilp_none (by rw [freeNilp_mul, hu, hx]; exact hd0),
            evalNilp_none (by rw [freeNilp_mul, hu, hy]; exact hd0)]
      · rename_i wx wy
        have hwu := (decode_props hu).1; have hwx := (decode_props hx).1; have hwy := (decode_props hy).1
        have h1 : wx ++ wu ≠ [] := by intro h; exact hwx (List.append_eq_nil_iff.mp h).1
        have h2 : wy ++ wu ≠ [] := by intro h; exact hwy (List.append_eq_nil_iff.mp h).1
        by_cases hle : wx.length + wu.length ≤ L
        · have hle' : wy.length + wu.length ≤ L := by omega
          have hd1 : decode k L ((freeNilp k L).mul x u).val = some (wx ++ wu) := by
            rw [freeNilp_mul, hu, hx]; dsimp only; rw [dif_pos hle]; exact decode_encode k L h1 (by simp; exact hle)
          have hd2 : decode k L ((freeNilp k L).mul y u).val = some (wy ++ wu) := by
            rw [freeNilp_mul, hu, hy]; dsimp only; rw [dif_pos hle']; exact decode_encode k L h2 (by simp; exact hle')
          rw [evalNilp_some hd1, evalNilp_some hd2,
              evalWord_append S a wx wu hwx hwu, evalWord_append S a wy wu hwy hwu]
          rw [evalNilp_some hx, evalNilp_some hy] at ih; rw [ih]
        · have hle' : ¬ (wy.length + wu.length ≤ L) := by omega
          rw [evalNilp_none (by rw [freeNilp_mul, hu, hx]; dsimp only; rw [dif_neg hle]; exact hd0),
              evalNilp_none (by rw [freeNilp_mul, hu, hy]; dsimp only; rw [dif_neg hle']; exact hd0)]
  | isbell q hq x y =>
    rw [freeNilp_isbellWord k L q hq.1 x y, freeNilp_isbellWord k L q hq.1 y x]
    cases hx : decode k L x.val with
    | none => cases decode k L y.val <;> rfl
    | some u =>
      cases hy : decode k L y.val with
      | none => rfl
      | some v =>
        have hu := (decode_props hx).1; have hv := (decode_props hy).1
        have hneU := powList_ne_nil hu (q - 1); have hneV := powList_ne_nil hv (q - 1)
        have hneUV : powList u (q - 1) ++ powList v (q - 1) ≠ [] := by
          intro h; exact hneU (List.append_eq_nil_iff.mp h).1
        have hneVU : powList v (q - 1) ++ powList u (q - 1) ≠ [] := by
          intro h; exact hneV (List.append_eq_nil_iff.mp h).1
        have hne1 : (powList u (q - 1) ++ powList v (q - 1)) ++ (powList u (q - 1) ++ powList v (q - 1)) ≠ [] := by
          intro h; exact hneUV (List.append_eq_nil_iff.mp h).1
        have hne2 : (powList v (q - 1) ++ powList u (q - 1)) ++ (powList v (q - 1) ++ powList u (q - 1)) ≠ [] := by
          intro h; exact hneVU (List.append_eq_nil_iff.mp h).1
        have heqLen : ((powList u (q - 1) ++ powList v (q - 1)) ++ (powList u (q - 1) ++ powList v (q - 1))).length =
            ((powList v (q - 1) ++ powList u (q - 1)) ++ (powList v (q - 1) ++ powList u (q - 1))).length := by
          simp only [List.length_append]; omega
        by_cases hle : ((powList u (q - 1) ++ powList v (q - 1)) ++ (powList u (q - 1) ++ powList v (q - 1))).length ≤ L
        · have hle' : ((powList v (q - 1) ++ powList u (q - 1)) ++ (powList v (q - 1) ++ powList u (q - 1))).length ≤ L := by omega
          have huPos : 1 ≤ u.length := by cases u with | nil => exact absurd rfl hu | cons _ _ => simp
          have hvPos : 1 ≤ v.length := by cases v with | nil => exact absurd rfl hv | cons _ _ => simp
          have hqeq : q - 1 + 1 = q := by have := hq.1; omega
          have hqp : q ≠ p := by
            simp only [List.length_append, powList_length, hqeq] at hle
            have h1 : q ≤ q * u.length := Nat.le_mul_of_pos_right q (by omega)
            have h2 : q ≤ q * v.length := Nat.le_mul_of_pos_right q (by omega)
            omega
          dsimp only
          rw [dif_pos hle, dif_pos hle',
            evalNilp_some (decode_encode k L hne1 hle),
            evalNilp_some (decode_encode k L hne2 hle')]
          rw [evalWord_append S a _ _ hneUV hneUV, evalWord_append S a _ _ hneU hneV,
              evalWord_append S a _ _ hneVU hneVU, evalWord_append S a _ _ hneV hneU,
              evalWord_powList S a u hu (q - 1), evalWord_powList S a v hv (q - 1)]
          exact hOther q hq hqp (evalWord S a u hu) (evalWord S a v hv)
        · have hle' : ¬ ((powList v (q - 1) ++ powList u (q - 1)) ++ (powList v (q - 1) ++ powList u (q - 1))).length ≤ L := by omega
          simp only [dif_neg hle, dif_neg hle']

/-! ### 6. Finite Rees quotient S_p of (a^p b^p)^2 -/

private def isbellChar (p t : Nat) : Fin 2 :=
  if (t / p) % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩

private def IsFactor (p : Nat) (w : List (Fin 2)) : Prop :=
  w ≠ [] ∧ ∃ i : Nat, i + w.length ≤ 4 * p ∧
    ∀ (j : Nat) (hj : j < w.length), w[j] = isbellChar p (i + j)

private theorem isFactor_append_left {p : Nat} {u v : List (Fin 2)} (hu : u ≠ [])
    (h : IsFactor p (u ++ v)) : IsFactor p u := by
  let ⟨_, i, hle, hch⟩ := h
  refine ⟨hu, i, by simp at hle; omega, fun j hj => ?_⟩
  have heq := hch j (by simp; omega)
  rwa [List.getElem_append_left hj] at heq

private theorem isFactor_append_right {p : Nat} {u v : List (Fin 2)} (hv : v ≠ [])
    (h : IsFactor p (u ++ v)) : IsFactor p v := by
  let ⟨_, i, hle, hch⟩ := h
  refine ⟨hv, i + u.length, by simp at hle; omega, fun j hj => ?_⟩
  have heq := hch (u.length + j) (by simp; omega)
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at heq
  simpa only [Nat.add_sub_cancel_left, Nat.add_assoc] using heq

private noncomputable def reesIsbell (p : Nat) : FinSemigroup where
  n := 3 ^ (4 * p)
  nonempty := Nat.pow_pos (by decide)
  mul x y :=
    match decode 2 (4 * p) x.val, decode 2 (4 * p) y.val with
    | some u, some v =>
      @dite _ (IsFactor p (u ++ v)) (Classical.propDecidable _)
        (fun h => ⟨encode 2 (u ++ v), encode_lt 2 (4 * p) (u ++ v) (by let ⟨_, _, hle, _⟩ := h; omega)⟩)
        (fun _ => ⟨0, Nat.pow_pos (by decide)⟩)
    | _, _ => ⟨0, Nat.pow_pos (by decide)⟩
  mul_assoc a b c := by
    cases ha : decode 2 (4 * p) a.val with
    | none => simp [decode]
    | some u =>
      cases hb : decode 2 (4 * p) b.val with
      | none => simp [decode]
      | some v =>
        cases hc : decode 2 (4 * p) c.val with
        | none => by_cases h1 : IsFactor p (u ++ v) <;> simp [h1, decode]
        | some w =>
          have hu := (decode_props ha).1; have hv := (decode_props hb).1; have hw := (decode_props hc).1
          have huv : u ++ v ≠ [] := by intro h; exact hu (List.append_eq_nil_iff.mp h).1
          have hvw : v ++ w ≠ [] := by intro h; exact hv (List.append_eq_nil_iff.mp h).1
          by_cases h1 : IsFactor p (u ++ v) <;> by_cases h2 : IsFactor p (v ++ w)
          · have h1le : (u ++ v).length ≤ 4 * p := by let ⟨_, _, hle, _⟩ := h1; omega
            have h2le : (v ++ w).length ≤ 4 * p := by let ⟨_, _, hle, _⟩ := h2; omega
            simp only [dif_pos h1, dif_pos h2,
              decode_encode 2 (4 * p) huv h1le, decode_encode 2 (4 * p) hvw h2le]
            by_cases h3 : IsFactor p ((u ++ v) ++ w)
            · have h3' : IsFactor p (u ++ (v ++ w)) := by rwa [← List.append_assoc]
              simp only [dif_pos h3, dif_pos h3', List.append_assoc]
            · have h3' : ¬ IsFactor p (u ++ (v ++ w)) := by rwa [← List.append_assoc]
              simp only [dif_neg h3, dif_neg h3']
          · have h1le : (u ++ v).length ≤ 4 * p := by let ⟨_, _, hle, _⟩ := h1; omega
            have h3 : ¬ IsFactor p ((u ++ v) ++ w) := by
              intro h; rw [List.append_assoc] at h; exact h2 (isFactor_append_right hvw h)
            have hdec := decode_encode 2 (4 * p) huv h1le
            simp only [dif_pos h1, dif_neg h2, hdec, dif_neg h3]; simp [decode]
          · have h2le : (v ++ w).length ≤ 4 * p := by let ⟨_, _, hle, _⟩ := h2; omega
            have h3 : ¬ IsFactor p (u ++ (v ++ w)) := by
              intro h; rw [← List.append_assoc] at h; exact h1 (isFactor_append_left huv h)
            have hdec := decode_encode 2 (4 * p) hvw h2le
            simp only [dif_neg h1, dif_pos h2, hdec, dif_neg h3]; simp [decode]
          · simp only [dif_neg h1, dif_neg h2, decode, ite_true]

private theorem reesIsbell_mul (p : Nat) (x y : Fin (reesIsbell p).n) :
    (reesIsbell p).mul x y =
      match decode 2 (4 * p) x.val, decode 2 (4 * p) y.val with
      | some u, some v =>
        @dite _ (IsFactor p (u ++ v)) (Classical.propDecidable _)
          (fun h => ⟨encode 2 (u ++ v), encode_lt 2 (4 * p) (u ++ v) (by let ⟨_, _, hle, _⟩ := h; omega)⟩)
          (fun _ => ⟨0, Nat.pow_pos (by decide)⟩)
      | _, _ => ⟨0, Nat.pow_pos (by decide)⟩ := rfl

private theorem reesIsbell_nilp (p : Nat) (hp : 1 ≤ p) :
    IsNilpotent (reesIsbell p) (4 * p) ⟨0, Nat.pow_pos (by decide)⟩ := by
  have hd0 : decode 2 (4 * p) 0 = none := by simp [decode]
  refine ⟨fun x => ⟨by rw [reesIsbell_mul]; dsimp only; rw [hd0],
    by rw [reesIsbell_mul]; dsimp only; rw [hd0]; cases decode 2 (4 * p) x.val <;> rfl⟩, ?_⟩
  intro m a w hw hlen
  have haux : ∀ (u : List (Fin m)) (hu : u ≠ []),
      (∃ v, decode 2 (4 * p) (evalWord (reesIsbell p) a u hu).val = some v ∧ u.length ≤ v.length) ∨
      (decode 2 (4 * p) (evalWord (reesIsbell p) a u hu).val = none ∧
        (2 ≤ u.length → evalWord (reesIsbell p) a u hu = ⟨0, Nat.pow_pos (by decide)⟩)) := by
    intro u hu
    induction u with
    | nil => exact absurd rfl hu
    | cons i rest ih =>
      cases rest with
      | nil =>
        cases hdec : decode 2 (4 * p) (a i).val with
        | none => exact Or.inr ⟨hdec, fun h => by simp at h⟩
        | some v =>
          have hv := (decode_props hdec).1
          exact Or.inl ⟨v, hdec, by cases v with | nil => exact absurd rfl hv | cons _ _ => simp⟩
      | cons j r1 =>
        have hne : j :: r1 ≠ [] := List.cons_ne_nil _ _
        have hstep := ih hne
        cases hi : decode 2 (4 * p) (a i).val with
        | none =>
          have hmul : evalWord (reesIsbell p) a (i :: j :: r1) hu = ⟨0, Nat.pow_pos (by decide)⟩ := by
            change (reesIsbell p).mul (a i) (evalWord (reesIsbell p) a (j :: r1) hne) = _
            rw [reesIsbell_mul, hi]
          exact Or.inr ⟨by rw [hmul]; exact hd0, fun _ => hmul⟩
        | some v1 =>
          cases hstep with
          | inr hnone =>
            have hmul : evalWord (reesIsbell p) a (i :: j :: r1) hu = ⟨0, Nat.pow_pos (by decide)⟩ := by
              change (reesIsbell p).mul (a i) (evalWord (reesIsbell p) a (j :: r1) hne) = _
              rw [reesIsbell_mul, hi, hnone.1]
            exact Or.inr ⟨by rw [hmul]; exact hd0, fun _ => hmul⟩
          | inl hsome =>
            let ⟨v2, hv2, hlen2⟩ := hsome
            have hv1ne := (decode_props hi).1
            have hv12 : v1 ++ v2 ≠ [] := by intro h; exact hv1ne (List.append_eq_nil_iff.mp h).1
            by_cases hfac : IsFactor p (v1 ++ v2)
            · left
              have hfle : (v1 ++ v2).length ≤ 4 * p := by let ⟨_, _, hle, _⟩ := hfac; omega
              refine ⟨v1 ++ v2, ?_, ?_⟩
              · have hmul : evalWord (reesIsbell p) a (i :: j :: r1) hu =
                    ⟨encode 2 (v1 ++ v2), encode_lt 2 (4 * p) (v1 ++ v2) hfle⟩ := by
                  change (reesIsbell p).mul (a i) (evalWord (reesIsbell p) a (j :: r1) hne) = _
                  rw [reesIsbell_mul, hi, hv2]; dsimp only; rw [dif_pos hfac]
                rw [hmul]
                exact decode_encode 2 (4 * p) hv12 hfle
              · have hv1pos : 1 ≤ v1.length := by cases v1 with | nil => exact absurd rfl hv1ne | cons _ _ => simp
                simp at hlen2 ⊢; omega
            · right
              have hmul : evalWord (reesIsbell p) a (i :: j :: r1) hu = ⟨0, Nat.pow_pos (by decide)⟩ := by
                change (reesIsbell p).mul (a i) (evalWord (reesIsbell p) a (j :: r1) hne) = _
                rw [reesIsbell_mul, hi, hv2]; dsimp only; rw [dif_neg hfac]
              exact ⟨by rw [hmul]; exact hd0, fun _ => hmul⟩
  cases haux w hw with
  | inl hsome => let ⟨v, hv, hle⟩ := hsome; have hvle := (decode_props hv).2.1; omega
  | inr hnone => exact hnone.2 (by omega)

private theorem reesIsbell_powPos (p : Nat) {x : Fin (reesIsbell p).n} : ∀ m,
    match decode 2 (4 * p) x.val with
    | some u =>
      powPos (reesIsbell p) x m =
        @dite _ (IsFactor p (powList u m)) (Classical.propDecidable _)
          (fun h => ⟨encode 2 (powList u m), encode_lt 2 (4 * p) (powList u m) (by let ⟨_, _, hle, _⟩ := h; omega)⟩)
          (fun _ => if m = 0 then x else ⟨0, Nat.pow_pos (by decide)⟩)
    | none => m ≥ 1 → powPos (reesIsbell p) x m = ⟨0, Nat.pow_pos (by decide)⟩
  | 0 => by
    cases hx : decode 2 (4 * p) x.val with
    | none => intro h; omega
    | some u =>
      have hp := decode_props hx
      dsimp only [powPos]
      by_cases hf : IsFactor p (powList u 0)
      · rw [@dif_pos _ (Classical.propDecidable _) hf]; exact Fin.ext hp.2.2.symm
      · rw [@dif_neg _ (Classical.propDecidable _) hf]; simp
  | m + 1 => by
    have ih := reesIsbell_powPos p (x := x) m
    cases hx : decode 2 (4 * p) x.val with
    | none =>
      intro _; simp only [powPos, reesIsbell]
      cases decode 2 (4 * p) (powPos (reesIsbell p) x m).val <;> simp [hx]
    | some u =>
      simp only [hx] at ih; simp only [powPos, ih]
      have hu := (decode_props hx).1
      by_cases hm : IsFactor p (powList u m)
      · have hmle : (powList u m).length ≤ 4 * p := by let ⟨_, _, hle, _⟩ := hm; omega
        rw [dif_pos hm, reesIsbell_mul, hx, decode_encode 2 (4 * p) (powList_ne_nil hu m) hmle]
        dsimp only
        by_cases hm1 : IsFactor p (powList u m ++ u)
        · have hm1' : IsFactor p (powList u (m + 1)) := hm1
          rw [@dif_pos _ (Classical.propDecidable _) hm1, @dif_pos _ (Classical.propDecidable _) hm1']; rfl
        · have hm1' : ¬ IsFactor p (powList u (m + 1)) := hm1
          rw [@dif_neg _ (Classical.propDecidable _) hm1, @dif_neg _ (Classical.propDecidable _) hm1']; simp
      · have hnot : ¬ IsFactor p (powList u (m + 1)) := by
          intro h; exact hm (isFactor_append_left (powList_ne_nil hu m) h)
        rw [dif_neg hm, dif_neg hnot]; simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
        by_cases hm0 : m = 0
        · subst hm0; rw [if_pos rfl, reesIsbell_mul, hx]; dsimp only
          have hnot' : ¬ IsFactor p (u ++ u) := hnot
          simp only [dif_neg hnot']
        · rw [if_neg hm0, reesIsbell_mul]; dsimp only
          have hd0 : decode 2 (4 * p) 0 = none := by simp [decode]
          simp only [hd0]

private theorem reesIsbell_isbellWord (p q : Nat) (hq : 2 ≤ q) (x y : Fin (reesIsbell p).n) :
    let xy := (reesIsbell p).mul (pow (reesIsbell p) x q) (pow (reesIsbell p) y q)
    (reesIsbell p).mul xy xy =
      match decode 2 (4 * p) x.val, decode 2 (4 * p) y.val with
      | some u, some v =>
        let w := (powList u (q - 1) ++ powList v (q - 1)) ++ (powList u (q - 1) ++ powList v (q - 1))
        @dite _ (IsFactor p w) (Classical.propDecidable _)
          (fun h => ⟨encode 2 w, encode_lt 2 (4 * p) w (by let ⟨_, _, hle, _⟩ := h; omega)⟩)
          (fun _ => ⟨0, Nat.pow_pos (by decide)⟩)
      | _, _ => ⟨0, Nat.pow_pos (by decide)⟩ := by
  have hq1 : 1 ≤ q - 1 := by omega
  have hq0 : q - 1 ≠ 0 := by omega
  have hpx := reesIsbell_powPos p (x := x) (q - 1)
  have hpy := reesIsbell_powPos p (x := y) (q - 1)
  cases hx : decode 2 (4 * p) x.val with
  | none =>
    have hd0 : decode 2 (4 * p) 0 = none := by simp [decode]
    simp only [hx] at hpx; dsimp only [pow]; rw [hpx hq1, reesIsbell_mul, reesIsbell_mul]; dsimp only; rw [hd0]; dsimp only; rw [hd0]
  | some u =>
    cases hy : decode 2 (4 * p) y.val with
    | none =>
      have hd0 : decode 2 (4 * p) 0 = none := by simp [decode]
      simp only [hy] at hpy; dsimp only [pow]; rw [hpy hq1, reesIsbell_mul, reesIsbell_mul]; dsimp only; rw [hd0]
      cases decode 2 (4 * p) (powPos (reesIsbell p) x (q - 1)).val <;> (dsimp only; rw [hd0])
    | some v =>
      simp only [hx] at hpx; simp only [hy] at hpy
      have hu := (decode_props hx).1; have hv := (decode_props hy).1
      have hneU := powList_ne_nil hu (q - 1); have hneV := powList_ne_nil hv (q - 1)
      have hneUV : powList u (q - 1) ++ powList v (q - 1) ≠ [] := by
        intro h; exact hneU (List.append_eq_nil_iff.mp h).1
      simp only [pow, hpx, hpy, if_neg hq0]
      by_cases hqu : IsFactor p (powList u (q - 1))
      · by_cases hqv : IsFactor p (powList v (q - 1))
        · have hule : (powList u (q - 1)).length ≤ 4 * p := by let ⟨_, _, hle, _⟩ := hqu; omega
          have hvle : (powList v (q - 1)).length ≤ 4 * p := by let ⟨_, _, hle, _⟩ := hqv; omega
          rw [dif_pos hqu, dif_pos hqv, reesIsbell_mul, reesIsbell_mul,
              decode_encode 2 (4 * p) hneU hule, decode_encode 2 (4 * p) hneV hvle]
          dsimp only
          by_cases huv : IsFactor p (powList u (q - 1) ++ powList v (q - 1))
          · have huvle : (powList u (q - 1) ++ powList v (q - 1)).length ≤ 4 * p := by
              let ⟨_, _, hle, _⟩ := huv; omega
            rw [dif_pos huv, decode_encode 2 (4 * p) hneUV huvle]
          · have hnot : ¬ IsFactor p ((powList u (q - 1) ++ powList v (q - 1)) ++
                (powList u (q - 1) ++ powList v (q - 1))) := by
              intro h; exact huv (isFactor_append_left hneUV h)
            have hd0 : decode 2 (4 * p) 0 = none := by simp [decode]
            rw [dif_neg huv, dif_neg hnot]; dsimp only; rw [hd0]
        · have hnot : ¬ IsFactor p ((powList u (q - 1) ++ powList v (q - 1)) ++
              (powList u (q - 1) ++ powList v (q - 1))) := by
            intro h; exact hqv (isFactor_append_right hneV (isFactor_append_left hneUV h))
          have hule : (powList u (q - 1)).length ≤ 4 * p := by let ⟨_, _, hle, _⟩ := hqu; omega
          have hd0 : decode 2 (4 * p) 0 = none := by simp [decode]
          rw [dif_pos hqu, dif_neg hqv, dif_neg hnot, reesIsbell_mul, reesIsbell_mul]
          dsimp only; rw [decode_encode 2 (4 * p) hneU hule, hd0]; dsimp only; rw [hd0]
      · have hnot : ¬ IsFactor p ((powList u (q - 1) ++ powList v (q - 1)) ++
            (powList u (q - 1) ++ powList v (q - 1))) := by
          intro h; exact hqu (isFactor_append_left hneU (isFactor_append_left hneUV h))
        have hd0 : decode 2 (4 * p) 0 = none := by simp [decode]
        rw [dif_neg hqu, dif_neg hnot, reesIsbell_mul, reesIsbell_mul]
        dsimp only; rw [hd0]; dsimp only; rw [hd0]

private theorem isbellChar_step (p t : Nat) (hp : 1 ≤ p) (ht : t + 1 < 4 * p)
    (hne : isbellChar p t ≠ isbellChar p (t + 1)) :
    (t + 1 = p ∧ isbellChar p t = ⟨0, by decide⟩ ∧ isbellChar p (t + 1) = ⟨1, by decide⟩) ∨
    (t + 1 = 2 * p ∧ isbellChar p t = ⟨1, by decide⟩ ∧ isbellChar p (t + 1) = ⟨0, by decide⟩) ∨
    (t + 1 = 3 * p ∧ isbellChar p t = ⟨0, by decide⟩ ∧ isbellChar p (t + 1) = ⟨1, by decide⟩) := by
  have hp0 : 0 < p := by omega
  have hdiv_lt : t / p < 4 := (Nat.div_lt_iff_lt_mul hp0).mpr (by omega)
  have hdiv1_lt : (t + 1) / p < 4 := (Nat.div_lt_iff_lt_mul hp0).mpr (by omega)
  have hdiv : t / p = 0 ∨ t / p = 1 ∨ t / p = 2 ∨ t / p = 3 := by
    revert hdiv_lt; generalize t / p = q; intro hqlt; omega
  have hq : t / p ≠ (t + 1) / p := by intro h; apply hne; simp only [isbellChar, h]
  have hle : t / p ≤ (t + 1) / p := Nat.div_le_div_right (by omega)
  have hlt1 : (t + 1) / p ≤ t / p + 1 := by
    have h1 := Nat.div_add_mod t p
    have h2 := Nat.mod_lt t hp0
    have h3 : t + 1 < p * (t / p + 2) := by rw [Nat.mul_add]; omega
    have h4 : (t + 1) / p < t / p + 2 := (Nat.div_lt_iff_lt_mul hp0).mpr (by rw [Nat.mul_comm]; exact h3)
    omega
  have hcase : ∀ d : Nat, t / p = d → (t + 1) / p = d + 1 → t + 1 = (d + 1) * p := by
    intro d hd1 hd2
    have h1 := Nat.div_add_mod t p; have h2 := Nat.mod_lt t hp0
    have h3 := Nat.div_add_mod (t + 1) p; rw [hd1] at h1; rw [hd2] at h3
    have hmul : p * (d + 1) = p * d + p := Nat.mul_succ p d
    have hcomm : (d + 1) * p = p * (d + 1) := Nat.mul_comm _ _
    omega
  cases hdiv with
  | inl h0 =>
    have hnext : (t + 1) / p = 1 := by omega
    exact Or.inl ⟨by have := hcase 0 h0 hnext; omega, by simp [isbellChar, h0], by simp [isbellChar, hnext]⟩
  | inr hrest =>
    cases hrest with
    | inl h1 =>
      have hnext : (t + 1) / p = 2 := by omega
      exact Or.inr (Or.inl ⟨by have := hcase 1 h1 hnext; omega, by simp [isbellChar, h1], by simp [isbellChar, hnext]⟩)
    | inr hrest2 =>
      cases hrest2 with
      | inl h2 =>
        have hnext : (t + 1) / p = 3 := by omega
        exact Or.inr (Or.inr ⟨by have := hcase 2 h2 hnext; omega, by simp [isbellChar, h2], by simp [isbellChar, hnext]⟩)
      | inr h3 => omega

private theorem replicate_append {α : Type} (c : α) : ∀ a b : Nat,
    List.replicate a c ++ List.replicate b c = List.replicate (a + b) c
  | 0, b => by simp
  | a + 1, b => by simp [List.replicate_succ, replicate_append c a b, Nat.succ_add]

private theorem powList_replicate {α : Type} (c : α) (r : Nat) : ∀ m,
    powList (List.replicate r c) m = List.replicate ((m + 1) * r) c
  | 0 => by simp [powList]
  | m + 1 => by
    simp only [powList, powList_replicate c r m, replicate_append]
    congr 1; exact (Nat.succ_mul (m + 1) r).symm

private theorem mul_add_lt_mul {c m L j : Nat} (hc : c ≤ m) (hj : j < L) :
    c * L + j < (m + 1) * L := by
  have h1 : (c + 1) * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (by omega)
  have h2 : (c + 1) * L = c * L + L := by rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem powList_getElem_copy {α : Type} (u : List α) : ∀ (m c j : Nat) (hc : c ≤ m) (hj : j < u.length),
    (powList u m)[c * u.length + j]'(by rw [powList_length]; exact mul_add_lt_mul hc hj) = u[j]
  | 0, c, j, hc, hj => by
    have hc0 : c = 0 := by omega
    subst hc0; simp [powList]
  | m + 1, c, j, hc, hj => by
    simp only [powList]
    by_cases hcm : c ≤ m
    · have hlt : c * u.length + j < (powList u m).length := by rw [powList_length]; exact mul_add_lt_mul hcm hj
      rw [List.getElem_append_left hlt]
      exact powList_getElem_copy u m c j hcm hj
    · have hce : c = m + 1 := by omega
      subst hce
      have hge : (powList u m).length ≤ (m + 1) * u.length + j := by rw [powList_length]; omega
      rw [List.getElem_append_right hge]
      have hsub : (m + 1) * u.length + j - (powList u m).length = j := by rw [powList_length]; omega
      simp only [hsub]

private theorem isFactor_isbell_forces_eq {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hqp : q ≠ p)
    {u v : List (Fin 2)} (hu : u ≠ []) (hv : v ≠ [])
    (hfac : IsFactor p ((powList u (q - 1) ++ powList v (q - 1)) ++
      (powList u (q - 1) ++ powList v (q - 1)))) :
    powList u (q - 1) ++ powList v (q - 1) = powList v (q - 1) ++ powList u (q - 1) := by
  let U := powList u (q - 1); let V := powList v (q - 1); let W := (U ++ V) ++ (U ++ V)
  let ⟨_, i, hWle, hWch⟩ := hfac
  change i + W.length ≤ 4 * p at hWle
  change ∀ (j : Nat) (hj : j < W.length), W[j]'hj = isbellChar p (i + j) at hWch
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hq2 : 2 ≤ q := hq.1
  have hqeq : q - 1 + 1 = q := by omega
  have hUlen : U.length = q * u.length := by simp [U, powList_length, hqeq]
  have hVlen : V.length = q * v.length := by simp [V, powList_length, hqeq]
  have huPos : 1 ≤ u.length := by cases u with | nil => exact absurd rfl hu | cons _ _ => simp
  have hvPos : 1 ≤ v.length := by cases v with | nil => exact absurd rfl hv | cons _ _ => simp
  have h2uU : 2 * u.length ≤ U.length := by rw [hUlen]; exact Nat.mul_le_mul_right u.length hq2
  have h2vV : 2 * v.length ≤ V.length := by rw [hVlen]; exact Nat.mul_le_mul_right v.length hq2
  have hMono : ∀ (x : List (Fin 2)) (hx : x ≠ []) (o1 o2 o3 o4 : Nat),
      o1 < o2 → o2 < o3 → o3 < o4 →
      (∀ off, (off = o1 ∨ off = o2 ∨ off = o3 ∨ off = o4) →
        off + x.length ≤ W.length ∧ ∀ (j : Nat) (hj : j < x.length) (hW : off + j < W.length), W[off + j]'hW = x[j]) →
      ∃ c : Fin 2, x = List.replicate x.length c := by
    intro x hx o1 o2 o3 o4 h12 h23 h34 hocc
    have hx0 : 0 < x.length := by cases x with | nil => exact absurd rfl hx | cons _ _ => simp
    refine ⟨x[0], List.ext_getElem (by simp) fun j hj _ => ?_⟩
    simp only [List.getElem_replicate]
    by_contra hne
    have htr : ∃ t : Nat, ∃ ht : t + 1 < x.length, x[t] ≠ x[t + 1] := by
      by_contra hall
      have hsame : ∀ t (ht : t < x.length), x[t] = x[0] := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t iht =>
          have heq : x[t] = x[t + 1] := by by_contra hc; exact hall ⟨t, ht, hc⟩
          exact heq.symm.trans (iht (by omega))
      exact hne (hsame j hj)
    let ⟨t, ht, hxt⟩ := htr
    have hstepAt : ∀ off, (off = o1 ∨ off = o2 ∨ off = o3 ∨ off = o4) →
        i + (off + t) + 1 = p ∨ i + (off + t) + 1 = 2 * p ∨ i + (off + t) + 1 = 3 * p := by
      intro off hoff
      have ⟨hole, hoc⟩ := hocc off hoff
      have h1 := hWch (off + t) (by omega)
      have h2 := hWch (off + t + 1) (by omega)
      have hdiff : isbellChar p (i + (off + t)) ≠ isbellChar p (i + (off + t) + 1) := by
        have h2a : isbellChar p (i + (off + t) + 1) = W[off + t + 1]'(by omega) := by
          rw [Nat.add_assoc]; exact h2.symm
        rw [← h1, h2a, hoc t (by omega) (by omega)]
        have h2' : W[off + t + 1]'(by omega) = x[t + 1] := by
          simpa [Nat.add_assoc] using hoc (t + 1) ht (by omega)
        rw [h2']; exact hxt
      cases isbellChar_step p (i + (off + t)) hp1 (by omega) hdiff with
      | inl ha => exact Or.inl ha.1
      | inr hbc => cases hbc with | inl hb => exact Or.inr (Or.inl hb.1) | inr hc => exact Or.inr (Or.inr hc.1)
    have s1 := hstepAt o1 (Or.inl rfl)
    have s2 := hstepAt o2 (Or.inr (Or.inl rfl))
    have s3 := hstepAt o3 (Or.inr (Or.inr (Or.inl rfl)))
    have s4 := hstepAt o4 (Or.inr (Or.inr (Or.inr rfl)))
    omega
  have hUocc : ∀ (c : Nat) (hc : c ≤ q - 1) (j : Nat) (hj : j < u.length),
      U[c * u.length + j]'(by rw [hUlen, ← hqeq]; exact mul_add_lt_mul hc hj) = u[j] :=
    fun c hc j hj => powList_getElem_copy u (q - 1) c j hc hj
  have hVocc : ∀ (c : Nat) (hc : c ≤ q - 1) (j : Nat) (hj : j < v.length),
      V[c * v.length + j]'(by rw [hVlen, ← hqeq]; exact mul_add_lt_mul hc hj) = v[j] :=
    fun c hc j hj => powList_getElem_copy v (q - 1) c j hc hj
  have hWlen : W.length = 2 * (U.length + V.length) := by simp [W]; omega
  have ⟨cu, hcu⟩ := hMono u hu 0 u.length (U.length + V.length) (U.length + V.length + u.length)
    (by omega) (by omega) (by omega) (by
      intro off hoff
      cases hoff with
      | inl h => subst h; refine ⟨by omega, fun j hj hW => ?_⟩
                 simp only [W, Nat.zero_add]
                 rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
                 simpa using hUocc 0 (by omega) j hj
      | inr h => cases h with
        | inl h => subst h; refine ⟨by omega, fun j hj hW => ?_⟩
                   simp only [W]
                   rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
                   simpa using hUocc 1 (by omega) j hj
        | inr h => cases h with
          | inl h => subst h; refine ⟨by omega, fun j hj hW => ?_⟩
                     simp only [W]
                     rw [List.getElem_append_right (by simp)]
                     have heqIdx : U.length + V.length + j - (U ++ V).length = j := by simp
                     simp only [heqIdx]
                     rw [List.getElem_append_left (by omega)]
                     simpa using hUocc 0 (by omega) j hj
          | inr h => subst h; refine ⟨by omega, fun j hj hW => ?_⟩
                     simp only [W]
                     rw [List.getElem_append_right (by simp; omega)]
                     have heqIdx : U.length + V.length + u.length + j - (U ++ V).length = u.length + j := by simp; omega
                     simp only [heqIdx]
                     rw [List.getElem_append_left (by omega)]
                     simpa using hUocc 1 (by omega) j hj)
  have ⟨cv, hcv⟩ := hMono v hv U.length (U.length + v.length) (U.length + V.length + U.length)
    (U.length + V.length + U.length + v.length)
    (by omega) (by omega) (by omega) (by
      intro off hoff
      cases hoff with
      | inl h => subst h; refine ⟨by omega, fun j hj hW => ?_⟩
                 simp only [W]
                 rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
                 have heqIdx : U.length + j - U.length = j := by omega
                 simp only [heqIdx]
                 simpa using hVocc 0 (by omega) j hj
      | inr h => cases h with
        | inl h => subst h; refine ⟨by omega, fun j hj hW => ?_⟩
                   simp only [W]
                   rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
                   have heqIdx : U.length + v.length + j - U.length = v.length + j := by omega
                   simp only [heqIdx]
                   simpa using hVocc 1 (by omega) j hj
        | inr h => cases h with
          | inl h => subst h; refine ⟨by omega, fun j hj hW => ?_⟩
                     simp only [W]
                     rw [List.getElem_append_right (by simp; omega)]
                     have heqIdx1 : U.length + V.length + U.length + j - (U ++ V).length = U.length + j := by simp; omega
                     simp only [heqIdx1]
                     rw [List.getElem_append_right (by omega)]
                     have heqIdx2 : U.length + j - U.length = j := by omega
                     simp only [heqIdx2]
                     simpa using hVocc 0 (by omega) j hj
          | inr h => subst h; refine ⟨by omega, fun j hj hW => ?_⟩
                     simp only [W]
                     rw [List.getElem_append_right (by simp; omega)]
                     have heqIdx1 : U.length + V.length + U.length + v.length + j - (U ++ V).length =
                       U.length + v.length + j := by simp; omega
                     simp only [heqIdx1]
                     rw [List.getElem_append_right (by omega)]
                     have heqIdx2 : U.length + v.length + j - U.length = v.length + j := by omega
                     simp only [heqIdx2]
                     simpa using hVocc 1 (by omega) j hj)
  have hUrep : U = List.replicate U.length cu := by
    calc U = powList (List.replicate u.length cu) (q - 1) := congrArg (fun l => powList l (q - 1)) hcu
      _ = List.replicate ((q - 1 + 1) * u.length) cu := powList_replicate cu u.length (q - 1)
      _ = List.replicate U.length cu := by rw [hUlen, hqeq]
  have hVrep : V = List.replicate V.length cv := by
    calc V = powList (List.replicate v.length cv) (q - 1) := congrArg (fun l => powList l (q - 1)) hcv
      _ = List.replicate ((q - 1 + 1) * v.length) cv := powList_replicate cv v.length (q - 1)
      _ = List.replicate V.length cv := by rw [hVlen, hqeq]
  by_cases hc : cu = cv
  · change U ++ V = V ++ U
    rw [hUrep, hVrep, hc, replicate_append, replicate_append, Nat.add_comm]
  · exfalso
    have hUpos : 1 ≤ U.length := by omega
    have hVpos : 1 ≤ V.length := by omega
    have hget1 : W[U.length - 1]'(by omega) = cu := by
      simp only [W]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
      have : U[U.length - 1]'(by omega) = (List.replicate U.length cu)[U.length - 1]'(by simp; omega) := by congr 1
      rw [this, List.getElem_replicate]
    have hget2 : W[U.length]'(by omega) = cv := by
      simp only [W]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      have : V[U.length - U.length]'(by omega) = (List.replicate V.length cv)[U.length - U.length]'(by simp; omega) := by congr 1
      rw [this, List.getElem_replicate]
    have hget3 : W[U.length + V.length - 1]'(by omega) = cv := by
      simp only [W]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      have : V[U.length + V.length - 1 - U.length]'(by omega) =
          (List.replicate V.length cv)[U.length + V.length - 1 - U.length]'(by simp; omega) := by congr 1
      rw [this, List.getElem_replicate]
    have hget4 : W[U.length + V.length]'(by omega) = cu := by
      simp only [W]
      rw [List.getElem_append_right (by simp)]
      have hidx : U.length + V.length - (U ++ V).length = 0 := by simp
      simp only [hidx]
      rw [List.getElem_append_left (by omega)]
      have : U[0]'(by omega) = (List.replicate U.length cu)[0]'(by simp; omega) := by congr 1
      rw [this, List.getElem_replicate]
    have hget5 : W[2 * U.length + V.length - 1]'(by omega) = cu := by
      simp only [W]
      rw [List.getElem_append_right (by simp; omega)]
      have hidx : 2 * U.length + V.length - 1 - (U ++ V).length = U.length - 1 := by simp; omega
      simp only [hidx]
      rw [List.getElem_append_left (by omega)]
      have : U[U.length - 1]'(by omega) = (List.replicate U.length cu)[U.length - 1]'(by simp; omega) := by congr 1
      rw [this, List.getElem_replicate]
    have hget6 : W[2 * U.length + V.length]'(by omega) = cv := by
      simp only [W]
      rw [List.getElem_append_right (by simp; omega)]
      have hidx : 2 * U.length + V.length - (U ++ V).length = U.length := by simp; omega
      simp only [hidx]
      rw [List.getElem_append_right (by omega)]
      have : V[U.length - U.length]'(by omega) = (List.replicate V.length cv)[U.length - U.length]'(by simp; omega) := by congr 1
      rw [this, List.getElem_replicate]
    have ht1 : isbellChar p (i + (U.length - 1)) ≠ isbellChar p (i + (U.length - 1) + 1) := by
      rw [← hWch (U.length - 1) (by omega), show i + (U.length - 1) + 1 = i + U.length by omega,
          ← hWch U.length (by omega), hget1, hget2]; exact hc
    have ht2 : isbellChar p (i + (U.length + V.length - 1)) ≠ isbellChar p (i + (U.length + V.length - 1) + 1) := by
      rw [← hWch (U.length + V.length - 1) (by omega),
          show i + (U.length + V.length - 1) + 1 = i + (U.length + V.length) by omega,
          ← hWch (U.length + V.length) (by omega), hget3, hget4]; exact Ne.symm hc
    have ht3 : isbellChar p (i + (2 * U.length + V.length - 1)) ≠
        isbellChar p (i + (2 * U.length + V.length - 1) + 1) := by
      rw [← hWch (2 * U.length + V.length - 1) (by omega),
          show i + (2 * U.length + V.length - 1) + 1 = i + (2 * U.length + V.length) by omega,
          ← hWch (2 * U.length + V.length) (by omega), hget5, hget6]; exact hc
    have s1 := isbellChar_step p (i + (U.length - 1)) hp1 (by omega) ht1
    have s2 := isbellChar_step p (i + (U.length + V.length - 1)) hp1 (by omega) ht2
    have s3 := isbellChar_step p (i + (2 * U.length + V.length - 1)) hp1 (by omega) ht3
    have hcuEq : cu = isbellChar p (i + (U.length - 1)) := by rw [← hget1, hWch (U.length - 1) (by omega)]
    have hcuEq3 : cu = isbellChar p (i + (2 * U.length + V.length - 1)) := by
      rw [← hget5, hWch (2 * U.length + V.length - 1) (by omega)]
    have hcvEq2 : cv = isbellChar p (i + (U.length + V.length - 1)) := by
      rw [← hget3, hWch (U.length + V.length - 1) (by omega)]
    cases s1 with
    | inl h1 =>
      have hVeq : V.length = p := by
        cases s2 with
        | inl h2 => omega
        | inr h2 => cases h2 with
          | inl h2 => omega
          | inr h2 => rw [h1.2.1] at hcuEq; rw [h2.2.1] at hcvEq2; exact absurd (hcuEq.trans hcvEq2.symm) hc
      have hdiv : q ∣ p := ⟨v.length, by rw [← hVeq, hVlen]⟩
      cases hp.2 q hdiv with
      | inl h1' => omega
      | inr h2' => exact hqp h2'
    | inr h1 => cases h1 with
      | inl h1 =>
        cases s3 with
        | inl h3 => omega
        | inr h3 => cases h3 with
          | inl h3 => omega
          | inr h3 =>
            rw [h1.2.1] at hcuEq; rw [h3.2.1] at hcuEq3
            have : (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ := hcuEq.symm.trans hcuEq3
            cases this
      | inr h1 =>
        cases s2 with
        | inl h2 => omega
        | inr h2 => cases h2 with | inl h2 => omega | inr h2 => omega

private theorem reesIsbell_not_p {p : Nat} (hp : IsPrime p) : ¬ SatisfiesIsbellAt (reesIsbell p) p := by
  intro hSat
  have hp2 : 2 ≤ p := hp.1
  let a : Fin (reesIsbell p).n := ⟨encode 2 [⟨0, by decide⟩], encode_lt 2 (4 * p) _ (by simp; omega)⟩
  let b : Fin (reesIsbell p).n := ⟨encode 2 [⟨1, by decide⟩], encode_lt 2 (4 * p) _ (by simp; omega)⟩
  have hEq := hSat a b
  dsimp only at hEq
  rw [reesIsbell_isbellWord p p hp2 a b, reesIsbell_isbellWord p p hp2 b a] at hEq
  have ha : decode 2 (4 * p) a.val = some [⟨0, by decide⟩] :=
    decode_encode 2 (4 * p) (List.cons_ne_nil _ _) (by simp; omega)
  have hb : decode 2 (4 * p) b.val = some [⟨1, by decide⟩] :=
    decode_encode 2 (4 * p) (List.cons_ne_nil _ _) (by simp; omega)
  simp only [ha, hb] at hEq
  let wa : List (Fin 2) := (powList [⟨0, by decide⟩] (p - 1) ++ powList [⟨1, by decide⟩] (p - 1)) ++
    (powList [⟨0, by decide⟩] (p - 1) ++ powList [⟨1, by decide⟩] (p - 1))
  let wb : List (Fin 2) := (powList [⟨1, by decide⟩] (p - 1) ++ powList [⟨0, by decide⟩] (p - 1)) ++
    (powList [⟨1, by decide⟩] (p - 1) ++ powList [⟨0, by decide⟩] (p - 1))
  have hpeq : p - 1 + 1 = p := by omega
  have hA : powList ([⟨0, by decide⟩] : List (Fin 2)) (p - 1) = List.replicate p ⟨0, by decide⟩ := by
    have := powList_replicate (⟨0, by decide⟩ : Fin 2) 1 (p - 1); simpa [hpeq] using this
  have hB : powList ([⟨1, by decide⟩] : List (Fin 2)) (p - 1) = List.replicate p ⟨1, by decide⟩ := by
    have := powList_replicate (⟨1, by decide⟩ : Fin 2) 1 (p - 1); simpa [hpeq] using this
  let c0 : Fin 2 := ⟨0, by decide⟩
  let c1 : Fin 2 := ⟨1, by decide⟩
  have hwa : wa = (List.replicate p c0 ++ List.replicate p c1) ++
      (List.replicate p c0 ++ List.replicate p c1) := by
    simp only [wa, c0, c1]; rw [hA, hB]
  have hwb : wb = (List.replicate p c1 ++ List.replicate p c0) ++
      (List.replicate p c1 ++ List.replicate p c0) := by
    simp only [wb, c0, c1]; rw [hA, hB]
  have hdivEq : ∀ (j q : Nat), q * p ≤ j → j < (q + 1) * p → j / p = q := by
    intro j q hlo hhi
    have hp0 : 0 < p := by omega
    have hle : q ≤ j / p := (Nat.le_div_iff_mul_le hp0).mpr hlo
    have hlt : j / p < q + 1 := (Nat.div_lt_iff_lt_mul hp0).mpr hhi
    omega
  have hFacA : IsFactor p wa := by
    refine ⟨by intro h; rw [hwa] at h; simp at h; omega, 0, by rw [hwa]; simp; omega, fun j hj => ?_⟩
    have hj' : j < ((List.replicate p c0 ++ List.replicate p c1) ++
        (List.replicate p c0 ++ List.replicate p c1)).length := by rwa [← hwa]
    have hget : wa[j]'hj = ((List.replicate p c0 ++ List.replicate p c1) ++
        (List.replicate p c0 ++ List.replicate p c1))[j]'hj' := by congr 1
    rw [hget, Nat.zero_add]
    simp only [List.length_append, List.length_replicate] at hj'
    by_cases h1 : j < p
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_replicate]
      simp [isbellChar, c0, Nat.div_eq_of_lt h1]
    · by_cases h2 : j < 2 * p
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
            List.getElem_replicate]
        have hd : j / p = 1 := hdivEq j 1 (by omega) (by omega)
        simp [isbellChar, c1, hd]
      · by_cases h3 : j < 3 * p
        · rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_replicate]
          have hd : j / p = 2 := hdivEq j 2 (by omega) (by omega)
          simp [isbellChar, c0, hd]
        · rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_replicate]
          have hd : j / p = 3 := hdivEq j 3 (by omega) (by omega)
          simp [isbellChar, c1, hd]
  have hNotB : ¬ IsFactor p wb := by
    intro ⟨_, i, hle, hch⟩
    have hlen : wb.length = 4 * p := by rw [hwb]; simp; omega
    have hi0 : i = 0 := by omega
    subst hi0
    have h0 := hch 0 (by omega)
    have hwb0 : wb[0]'(by omega) = c1 := by
      have h0' : 0 < ((List.replicate p c1 ++ List.replicate p c0) ++
          (List.replicate p c1 ++ List.replicate p c0)).length := by simp; omega
      have hg : wb[0]'(by omega) = ((List.replicate p c1 ++ List.replicate p c0) ++
          (List.replicate p c1 ++ List.replicate p c0))[0]'h0' := by congr 1
      rw [hg, List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_replicate]
    rw [hwb0] at h0; simp [isbellChar, c1, Nat.zero_div] at h0
  rw [@dif_pos _ (Classical.propDecidable _) hFacA, @dif_neg _ (Classical.propDecidable _) hNotB] at hEq
  exact encode_ne_zero 2 hFacA.1 (congrArg Fin.val hEq)

private theorem reesIsbell_other_q {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hqp : q ≠ p) :
    SatisfiesIsbellAt (reesIsbell p) q := by
  intro x y
  dsimp only
  rw [reesIsbell_isbellWord p q hq.1 x y, reesIsbell_isbellWord p q hq.1 y x]
  cases hx : decode 2 (4 * p) x.val with
  | none => cases decode 2 (4 * p) y.val <;> rfl
  | some u =>
    cases hy : decode 2 (4 * p) y.val with
    | none => rfl
    | some v =>
      have hu := (decode_props hx).1; have hv := (decode_props hy).1
      by_cases h1 : IsFactor p ((powList u (q - 1) ++ powList v (q - 1)) ++
          (powList u (q - 1) ++ powList v (q - 1)))
      · have heq := isFactor_isbell_forces_eq hp hq hqp hu hv h1
        dsimp only
        have hcongr : ∀ w1 w2 : List (Fin 2), w1 = w2 →
            (@dite (Fin (reesIsbell p).n) (IsFactor p w1) (Classical.propDecidable _)
              (fun h => ⟨encode 2 w1, encode_lt 2 (4 * p) w1 (by let ⟨_, _, hle, _⟩ := h; omega)⟩)
              (fun _ => ⟨0, Nat.pow_pos (by decide)⟩)) =
            (@dite (Fin (reesIsbell p).n) (IsFactor p w2) (Classical.propDecidable _)
              (fun h => ⟨encode 2 w2, encode_lt 2 (4 * p) w2 (by let ⟨_, _, hle, _⟩ := h; omega)⟩)
              (fun _ => ⟨0, Nat.pow_pos (by decide)⟩)) := by rintro _ _ rfl; rfl
        exact hcongr _ _ (by rw [heq])
      · by_cases h2 : IsFactor p ((powList v (q - 1) ++ powList u (q - 1)) ++
            (powList v (q - 1) ++ powList u (q - 1)))
        · have heq := (isFactor_isbell_forces_eq hp hq hqp hv hu h2).symm
          dsimp only
          have hcongr : ∀ w1 w2 : List (Fin 2), w1 = w2 →
              (@dite (Fin (reesIsbell p).n) (IsFactor p w1) (Classical.propDecidable _)
                (fun h => ⟨encode 2 w1, encode_lt 2 (4 * p) w1 (by let ⟨_, _, hle, _⟩ := h; omega)⟩)
                (fun _ => ⟨0, Nat.pow_pos (by decide)⟩)) =
              (@dite (Fin (reesIsbell p).n) (IsFactor p w2) (Classical.propDecidable _)
                (fun h => ⟨encode 2 w2, encode_lt 2 (4 * p) w2 (by let ⟨_, _, hle, _⟩ := h; omega)⟩)
                (fun _ => ⟨0, Nat.pow_pos (by decide)⟩)) := by rintro _ _ rfl; rfl
          exact hcongr _ _ (by rw [heq])
        · simp only [dif_neg h1, dif_neg h2]

/-! ### 7. Euclid's infinite primes and final assembly -/

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

private theorem dvd_fact : ∀ {k n : Nat}, 1 ≤ k → k ≤ n → k ∣ fact n
  | _, 0, hk, hle => by omega
  | k, n + 1, hk, hle => by
    by_cases h : k = n + 1
    · subst h; exact ⟨fact n, rfl⟩
    · have ⟨m, hm⟩ := dvd_fact hk (by omega : k ≤ n)
      exact ⟨(n + 1) * m, by simp only [fact, hm]; rw [Nat.mul_left_comm]⟩

private theorem exists_prime_gt (N : Nat) : ∃ p : Nat, N < p ∧ IsPrime p := by
  let M := fact N + 1
  have hM : 2 ≤ M := by have := fact_pos N; omega
  let P := fun d : Nat => 2 ≤ d ∧ d ∣ M
  have hPM : P M := ⟨hM, Nat.dvd_refl M⟩
  cases hfind : findLeast P (M + 1) with
  | mk p hp =>
    cases hp with
    | inr hnone => exact absurd hPM (hnone.2 M (Nat.lt_succ_self M))
    | inl hpSpec =>
      have hpPrime : IsPrime p := by
        refine ⟨hpSpec.2.1.1, fun d hd => ?_⟩
        by_cases hd1 : d = 1
        · exact Or.inl hd1
        · have hd2 : 2 ≤ d := by
            cases d with
            | zero => have ⟨m, hm⟩ := hd; simp at hm; omega
            | succ _ => omega
          have hdle : d ≤ p := Nat.le_of_dvd (by omega) hd
          by_contra hne
          have hlt : d < p := by omega
          exact hpSpec.2.2 d hlt ⟨hd2, Nat.dvd_trans hd hpSpec.2.1.2⟩
      have hgt : N < p := by
        by_contra hle
        have h1 : p ∣ fact N := dvd_fact (by omega) (by omega)
        have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hpSpec.2.1.2
        have h3 : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one h2
        omega
      exact ⟨p, hgt, hpPrime⟩

private theorem pseudo_bound (e : Pseudoidentity)
    (hValid : ∀ S : FinSemigroup, InIsbellPseudovariety S → SatisfiesPseudo S e) :
    ∃ B : Nat, ∀ p : Nat, B < p → IsPrime p → SatisfiesPseudo (reesIsbell p) e := by
  have hp1 : ∀ p : Nat, IsPrime p → 1 ≤ p := fun p hp => by have := hp.1; omega
  cases classifyOp e.lhs with
  | inl hL0 =>
    cases classifyOp e.rhs with
    | inl hR0 =>
      refine ⟨0, fun p _ hp a => ?_⟩
      have hN := reesIsbell_nilp p (hp1 p hp)
      rw [hL0 (reesIsbell p) (4 * p) _ (by have := hp.1; omega) hN a,
          hR0 (reesIsbell p) (4 * p) _ (by have := hp.1; omega) hN a]
    | inr hR =>
      exfalso
      let ⟨w, hw, hRw⟩ := hR
      let d := max 1 w.length
      have hd : 1 ≤ d := Nat.le_max_left 1 w.length
      have hEq := hValid (commNilp d) (commNilp_inIsbell d) (fun _ => ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)⟩)
      rw [hL0 (commNilp d) d _ hd (commNilp_nilp d),
          hRw (commNilp d) d _ hd (commNilp_nilp d)] at hEq
      have hv := congrArg Fin.val hEq
      rw [commNilp_eval_ones d hd w hw (Nat.le_max_right 1 w.length)] at hv
      cases w with | nil => exact absurd rfl hw | cons _ _ => simp at hv
  | inr hL =>
    cases classifyOp e.rhs with
    | inl hR0 =>
      exfalso
      let ⟨w, hw, hLw⟩ := hL
      let d := max 1 w.length
      have hd : 1 ≤ d := Nat.le_max_left 1 w.length
      have hEq := hValid (commNilp d) (commNilp_inIsbell d) (fun _ => ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)⟩)
      rw [hLw (commNilp d) d _ hd (commNilp_nilp d),
          hR0 (commNilp d) d _ hd (commNilp_nilp d)] at hEq
      have hv := congrArg Fin.val hEq
      rw [commNilp_eval_ones d hd w hw (Nat.le_max_right 1 w.length)] at hv
      cases w with | nil => exact absurd rfl hw | cons _ _ => simp at hv
    | inr hR =>
      let ⟨u, hu, hLu⟩ := hL
      let ⟨v, hv, hRv⟩ := hR
      let L := max 1 (max u.length v.length)
      have hL1 : 1 ≤ L := Nat.le_max_left _ _
      have huL : u.length ≤ L := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hvL : v.length ≤ L := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      let genQ : Fin e.arity → Fin (isbellQuot e.arity L).n := freeNilpGen e.arity L hL1
      have hEqQ : e.lhs.eval (isbellQuot e.arity L) genQ =
          e.rhs.eval (isbellQuot e.arity L) genQ :=
        hValid (isbellQuot e.arity L) (isbellQuot_inIsbell e.arity L) genQ
      rw [hLu (isbellQuot e.arity L) L _ hL1 (isbellQuot_nilp e.arity L hL1) genQ,
          hRv (isbellQuot e.arity L) L _ hL1 (isbellQuot_nilp e.arity L hL1) genQ] at hEqQ
      have hRelU := isbellQuot_evalWord_rel e.arity L (freeNilpGen e.arity L hL1) u hu
      have hRelV := isbellQuot_evalWord_rel e.arity L (freeNilpGen e.arity L hL1) v hv
      rw [evalWord_freeNilp_gen e.arity L hL1 u hu, dif_pos huL] at hRelU
      rw [evalWord_freeNilp_gen e.arity L hL1 v hv, dif_pos hvL] at hRelV
      have hRelUV : IsbellRel e.arity L ⟨encode e.arity u, encode_lt e.arity L u huL⟩
          ⟨encode e.arity v, encode_lt e.arity L v hvL⟩ := by
        rw [hEqQ] at hRelU; exact .trans (.symm hRelU) hRelV
      refine ⟨L, fun p hLp hp a => ?_⟩
      have hN := reesIsbell_nilp p (hp1 p hp)
      rw [hLu (reesIsbell p) (4 * p) _ (by have := hp.1; omega) hN a,
          hRv (reesIsbell p) (4 * p) _ (by have := hp.1; omega) hN a]
      have hSnd := isbellRel_sound (S := reesIsbell p) (z := ⟨0, Nat.pow_pos (by decide)⟩)
        (by omega) (fun q hq hqp => reesIsbell_other_q hp hq hqp) a hRelUV
      rw [evalNilp_some (decode_encode e.arity L hu huL),
          evalNilp_some (decode_encode e.arity L hv hvL)] at hSnd
      exact hSnd

private theorem list_bound (E : List Pseudoidentity)
    (hValid : ∀ e ∈ E, ∀ S : FinSemigroup, InIsbellPseudovariety S → SatisfiesPseudo S e) :
    ∃ B : Nat, ∀ p : Nat, B < p → IsPrime p → ∀ e ∈ E, SatisfiesPseudo (reesIsbell p) e := by
  induction E with
  | nil => exact ⟨0, fun _ _ _ _ h => nomatch h⟩
  | cons e rest ih =>
    have ⟨B1, hB1⟩ := pseudo_bound e (hValid e (List.Mem.head _))
    have ⟨B2, hB2⟩ := ih (fun e' he' => hValid e' (List.Mem.tail _ he'))
    refine ⟨max B1 B2, fun p hp hpr e' he' => ?_⟩
    cases he' with
    | head => exact hB1 p (by omega) hpr
    | tail _ hmem => exact hB2 p (by omega) hpr e' hmem

private theorem not_finitely_based : ¬ IsFinitelyBased InIsbellPseudovariety := by
  intro ⟨E, hE⟩
  have ⟨B, hB⟩ := list_bound E (fun e he S hS => (hE S).mp hS e he)
  have ⟨p, hpB, hpPrime⟩ := exists_prime_gt B
  have hIn : InIsbellPseudovariety (reesIsbell p) := (hE (reesIsbell p)).mpr (hB p hpB hpPrime)
  exact reesIsbell_not_p hpPrime (hIn p hpPrime)

end OMA.P_mo_179007

theorem OMA.solution : type_of% @OMA.S_mo_179007.main := by
  open OMA.S_mo_179007 OMA.P_mo_179007 in
  exact ⟨not_finitely_based, fun p hp =>
    ⟨reesIsbell p, reesIsbell_not_p hp, fun q hq hqp => reesIsbell_other_q hp hq hqp⟩⟩
