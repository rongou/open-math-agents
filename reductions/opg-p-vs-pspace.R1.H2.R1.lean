import OMAReductions.R_opg_p_vs_pspace_R1

/-!
# Zermelo Causal-Strategy Semantics and Stockmeyer–Meyer Q3SAT Reduction of `opg-p-vs-pspace.R1.H2`

Reduces `OMA.R_opg_p_vs_pspace_R1.H2` (existence of a monomial degree `d` and polynomial-time
referee `V` whose alternating bit-game lies outside `P`) by proving exact game-theoretic and
bit-level semantics of `gameVal` and `bitsVal`, completely eliminating the existential `(d, V)`
and the recursive `gameVal` definition:

1. **Bit-level semantics of `bitsVal`**: proves `bitsVal bs < 2 ^ bs.length`, exact bit recovery
   `(bitsVal bs).testBit i = bs.reverse[i]?.getD false`, and injectivity on fixed-length transcripts.
2. **Zermelo / Gale–Stewart causal-strategy equivalence & determinacy**: proves that for every
   referee `W`, horizon `2 * k`, and history `bs`,
   `gameVal W (2 * k) bs = true ↔ ∃ σ : List Bool → Bool, ∀ opp, opp.length = k → W (bitsVal (opp.foldl (fun h b => b :: σ h :: h) bs)) = true`
   (by splicing child strategies along the history length and opponent move bit), together with the
   dual Player-2 counter-strategy determinacy theorem.
3. **Concrete Stockmeyer–Meyer Q3SAT instantiation (`d = 1`)**: instantiates `(d, V)` with `d = 1`
   and an explicit unary-indexed 3-CNF formula evaluator on `Nat.unpair z = (x, r)` whose parsed
   variable indices all lie below `(encodeNat x).length < 2 * ((encodeNat x).length + 1)`.

Reduces `OMA.R_opg_p_vs_pspace_R1.H2` to:
* `H1`: polynomial-time computability (`InP`) of the concrete unary-indexed 3-CNF evaluator;
* `H2`: Stockmeyer–Meyer Q3SAT hardness (the alternating causal-strategy language with
  `(encodeNat x).length + 1` rounds does not lie in `InP`).
-/

namespace OMA.R_opg_p_vs_pspace_R1_H2_R1

open OMA.S_opg_p_vs_pspace Computability

/- Bit-level properties of `bitsVal` -/

private lemma bitsVal_lt_two_pow : ∀ bs : List Bool, bitsVal bs < 2 ^ bs.length
  | [] => by simp [bitsVal]
  | b :: bs => by
    have ih := bitsVal_lt_two_pow bs
    simp only [bitsVal, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private lemma testBit_add_two_pow {a k : ℕ} (ha : a < 2 ^ k) (i : ℕ) :
    (a + 2 ^ k).testBit i = if i = k then true else a.testBit i := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl]
    have hdiv : (a + 2 ^ i) / 2 ^ i = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt ha]
    simp [hdiv]
  · rw [if_neg hik]
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · have hk_eq : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le]
      have hdiv : (a + 2 ^ k) / 2 ^ i = a / 2 ^ i + 2 ^ (k - i) := by
        rw [hk_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      have heven : 2 ^ (k - i) % 2 = 0 := by
        have hpos : 1 ≤ k - i := by omega
        rw [show k - i = (k - i - 1) + 1 by omega, pow_succ]
        omega
      have hmod : (a / 2 ^ i + 2 ^ (k - i)) % 2 = (a / 2 ^ i) % 2 := by
        rw [Nat.add_mod, heven, add_zero, Nat.mod_mod]
      rw [hdiv, hmod]
    · have hpow : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlt1 : a + 2 ^ k < 2 ^ i := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      have hlt2 : a < 2 ^ i := by omega
      rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]

private lemma bitsVal_testBit :
    ∀ (bs : List Bool) (i : ℕ), (bitsVal bs).testBit i = (bs.reverse[i]?.getD false)
  | [], i => by simp [bitsVal]
  | b :: bs, i => by
    have ih := bitsVal_testBit bs i
    have hlt := bitsVal_lt_two_pow bs
    simp only [bitsVal, List.reverse_cons]
    have hget : ((bs.reverse ++ [b])[i]?.getD false) =
        if i = bs.length then b else (bs.reverse[i]?.getD false) := by
      by_cases hlt_i : i < bs.length
      · have hne : i ≠ bs.length := by omega
        have hlen : i < bs.reverse.length := by simpa using hlt_i
        rw [if_neg hne, List.getElem?_append_left hlen]
      · by_cases heq : i = bs.length
        · subst heq
          have hlen : bs.reverse.length = bs.length := List.length_reverse
          rw [if_pos rfl, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
          simp
        · have hge : (bs.reverse ++ [b]).length ≤ i := by simp; omega
          have hge2 : bs.reverse.length ≤ i := by simp; omega
          rw [if_neg heq, List.getElem?_eq_none hge, List.getElem?_eq_none hge2]
    rw [hget]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      by_cases heq : i = bs.length
      · subst heq
        rw [if_pos rfl, Nat.testBit_lt_two_pow hlt]
      · rw [if_neg heq, ih]
    · simp only [↓reduceIte]
      rw [testBit_add_two_pow hlt i, ih]

private lemma bitsVal_inj {bs₁ bs₂ : List Bool} (hlen : bs₁.length = bs₂.length)
    (heq : bitsVal bs₁ = bitsVal bs₂) : bs₁ = bs₂ := by
  have hrev : bs₁.reverse = bs₂.reverse := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      have htb := congrArg (fun n => n.testBit i) heq
      rw [bitsVal_testBit bs₁ i, bitsVal_testBit bs₂ i,
        List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at htb
      simpa using htb
  exact List.reverse_injective hrev

/- Alternating 2-step semantics, Zermelo causal-strategy equivalence, and determinacy -/

private lemma gameVal_succ_succ_iff (W : ℕ → Bool) (m : ℕ) (bs : List Bool) :
    gameVal W (m + 2) bs = true ↔
      ∃ b₁ : Bool, ∀ b₂ : Bool, gameVal W m (b₂ :: b₁ :: bs) = true := by
  simp only [gameVal, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.not_eq_false']
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨false, fun b₂ => by cases b₂ <;> assumption⟩
    · exact ⟨true, fun b₂ => by cases b₂ <;> assumption⟩
  · rintro ⟨b₁, hb⟩
    cases b₁
    · exact Or.inl ⟨hb false, hb true⟩
    · exact Or.inr ⟨hb false, hb true⟩

private lemma foldl_play_congr_of_suffix {σ₁ σ₂ : List Bool → Bool} {suf : List Bool}
    (h : ∀ hist : List Bool, suf <:+ hist → σ₁ hist = σ₂ hist) :
    ∀ (opp bs : List Bool), suf <:+ bs →
      opp.foldl (fun hist b₂ => b₂ :: σ₁ hist :: hist) bs =
        opp.foldl (fun hist b₂ => b₂ :: σ₂ hist :: hist) bs
  | [], bs, _ => rfl
  | b₂ :: rest, bs, hsuf => by
    simp only [List.foldl_cons, h bs hsuf]
    have hsuf' : suf <:+ (b₂ :: σ₂ bs :: bs) :=
      hsuf.trans ((List.suffix_cons _ _).trans (List.suffix_cons _ _))
    exact foldl_play_congr_of_suffix h rest (b₂ :: σ₂ bs :: bs) hsuf'

private lemma gameVal_even_iff_exists_strategy (W : ℕ → Bool) :
    ∀ (k : ℕ) (bs : List Bool),
      gameVal W (2 * k) bs = true ↔
        ∃ σ : List Bool → Bool, ∀ opp : List Bool, opp.length = k →
          W (bitsVal (opp.foldl (fun hist b₂ => b₂ :: σ hist :: hist) bs)) = true
  | 0, bs => by
    simp only [gameVal]
    constructor
    · intro h
      refine ⟨fun _ => false, fun opp hopp => ?_⟩
      cases opp with
      | nil => exact h
      | cons _ _ => simp at hopp
    · rintro ⟨σ, hσ⟩
      exact hσ [] rfl
  | k + 1, bs => by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, gameVal_succ_succ_iff]
    constructor
    · rintro ⟨b₁, hb₁⟩
      obtain ⟨σF, hσF⟩ := (gameVal_even_iff_exists_strategy W k (false :: b₁ :: bs)).mp (hb₁ false)
      obtain ⟨σT, hσT⟩ := (gameVal_even_iff_exists_strategy W k (true :: b₁ :: bs)).mp (hb₁ true)
      let σ : List Bool → Bool := fun hist =>
        if hist.length = bs.length then b₁
        else if hist.reverse[bs.length + 1]?.getD false then σT hist else σF hist
      refine ⟨σ, fun opp hopp => ?_⟩
      cases opp with
      | nil => simp at hopp
      | cons b₂ rest =>
        have hrest : rest.length = k := by simp at hopp; omega
        have hσ_bs : σ bs = b₁ := by simp [σ]
        simp only [List.foldl_cons, hσ_bs]
        cases b₂
        · have hcongr : rest.foldl (fun hist b => b :: σ hist :: hist) (false :: b₁ :: bs) =
              rest.foldl (fun hist b => b :: σF hist :: hist) (false :: b₁ :: bs) := by
            refine foldl_play_congr_of_suffix (suf := false :: b₁ :: bs) (fun hist hsuf => ?_)
              rest (false :: b₁ :: bs) (List.suffix_refl _)
            obtain ⟨pref, rfl⟩ := hsuf
            have hne : (pref ++ false :: b₁ :: bs).length ≠ bs.length := by simp; omega
            have hbit : (pref ++ false :: b₁ :: bs).reverse[bs.length + 1]?.getD false = false := by
              rw [List.reverse_append, List.reverse_cons, List.reverse_cons,
                List.append_assoc (bs.reverse ++ [b₁])]
              have hlen1 : (bs.reverse ++ [b₁]).length = bs.length + 1 := by simp
              rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self]
              simp
            dsimp only [σ]
            rw [if_neg hne, hbit]
            rfl
          rw [hcongr]
          exact hσF rest hrest
        · have hcongr : rest.foldl (fun hist b => b :: σ hist :: hist) (true :: b₁ :: bs) =
              rest.foldl (fun hist b => b :: σT hist :: hist) (true :: b₁ :: bs) := by
            refine foldl_play_congr_of_suffix (suf := true :: b₁ :: bs) (fun hist hsuf => ?_)
              rest (true :: b₁ :: bs) (List.suffix_refl _)
            obtain ⟨pref, rfl⟩ := hsuf
            have hne : (pref ++ true :: b₁ :: bs).length ≠ bs.length := by simp; omega
            have hbit : (pref ++ true :: b₁ :: bs).reverse[bs.length + 1]?.getD false = true := by
              rw [List.reverse_append, List.reverse_cons, List.reverse_cons,
                List.append_assoc (bs.reverse ++ [b₁])]
              have hlen1 : (bs.reverse ++ [b₁]).length = bs.length + 1 := by simp
              rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self]
              simp
            dsimp only [σ]
            rw [if_neg hne, hbit]
            rfl
          rw [hcongr]
          exact hσT rest hrest
    · rintro ⟨σ, hσ⟩
      refine ⟨σ bs, fun b₂ => ?_⟩
      rw [gameVal_even_iff_exists_strategy W k (b₂ :: σ bs :: bs)]
      refine ⟨σ, fun rest hrest => ?_⟩
      exact hσ (b₂ :: rest) (by simp [hrest])

private lemma foldl_counter_congr_of_suffix {τ₁ τ₂ : List Bool → Bool} {suf : List Bool}
    (h : ∀ hist : List Bool, suf <:+ hist → τ₁ hist = τ₂ hist) :
    ∀ (ply bs : List Bool), suf <:+ bs →
      ply.foldl (fun hist b₁ => τ₁ (b₁ :: hist) :: b₁ :: hist) bs =
        ply.foldl (fun hist b₁ => τ₂ (b₁ :: hist) :: b₁ :: hist) bs
  | [], bs, _ => rfl
  | b₁ :: rest, bs, hsuf => by
    have hsuf1 : suf <:+ (b₁ :: bs) := hsuf.trans (List.suffix_cons _ _)
    simp only [List.foldl_cons, h (b₁ :: bs) hsuf1]
    have hsuf2 : suf <:+ (τ₂ (b₁ :: bs) :: b₁ :: bs) := hsuf1.trans (List.suffix_cons _ _)
    exact foldl_counter_congr_of_suffix h rest (τ₂ (b₁ :: bs) :: b₁ :: bs) hsuf2

private lemma gameVal_even_false_iff_exists_counterstrategy (W : ℕ → Bool) :
    ∀ (k : ℕ) (bs : List Bool),
      gameVal W (2 * k) bs = false ↔
        ∃ τ : List Bool → Bool, ∀ ply : List Bool, ply.length = k →
          W (bitsVal (ply.foldl (fun hist b₁ => τ (b₁ :: hist) :: b₁ :: hist) bs)) = false
  | 0, bs => by
    simp only [gameVal]
    constructor
    · intro h
      refine ⟨fun _ => false, fun ply hply => ?_⟩
      cases ply with
      | nil => exact h
      | cons _ _ => simp at hply
    · rintro ⟨τ, hτ⟩
      exact hτ [] rfl
  | k + 1, bs => by
    have hiff : gameVal W (2 * (k + 1)) bs = false ↔
        ∀ b₁ : Bool, ∃ b₂ : Bool, gameVal W (2 * k) (b₂ :: b₁ :: bs) = false := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      have h := gameVal_succ_succ_iff W (2 * k) bs
      constructor
      · intro hf b₁
        by_contra hall
        push Not at hall
        have htrue : gameVal W (2 * k + 2) bs = true :=
          h.mpr ⟨b₁, fun b₂ => Bool.eq_true_of_not_eq_false (hall b₂)⟩
        rw [hf] at htrue
        exact Bool.false_ne_true htrue
      · intro hall
        by_contra hne
        have htrue : gameVal W (2 * k + 2) bs = true := Bool.eq_true_of_not_eq_false hne
        obtain ⟨b₁, hb₁⟩ := h.mp htrue
        obtain ⟨b₂, hb₂⟩ := hall b₁
        rw [hb₁ b₂] at hb₂
        exact Bool.false_ne_true hb₂.symm
    rw [hiff]
    constructor
    · intro hall
      obtain ⟨b₂F, hb₂F⟩ := hall false
      obtain ⟨b₂T, hb₂T⟩ := hall true
      obtain ⟨τF, hτF⟩ := (gameVal_even_false_iff_exists_counterstrategy W k (b₂F :: false :: bs)).mp hb₂F
      obtain ⟨τT, hτT⟩ := (gameVal_even_false_iff_exists_counterstrategy W k (b₂T :: true :: bs)).mp hb₂T
      let τ : List Bool → Bool := fun hist =>
        if hist.length = bs.length + 1 then
          if hist.reverse[bs.length]?.getD false then b₂T else b₂F
        else if hist.reverse[bs.length]?.getD false then τT hist else τF hist
      refine ⟨τ, fun ply hply => ?_⟩
      cases ply with
      | nil => simp at hply
      | cons b₁ rest =>
        have hrest : rest.length = k := by simp at hply; omega
        cases b₁
        · have hτ0 : τ (false :: bs) = b₂F := by
            have hbit : (false :: bs).reverse[bs.length]?.getD false = false := by
              rw [List.reverse_cons, List.getElem?_append_right (by simp), List.length_reverse,
                Nat.sub_self]
              simp
            dsimp only [τ]
            rw [if_pos (by simp), hbit]
            rfl
          simp only [List.foldl_cons, hτ0]
          have hcongr : rest.foldl (fun hist b => τ (b :: hist) :: b :: hist) (b₂F :: false :: bs) =
              rest.foldl (fun hist b => τF (b :: hist) :: b :: hist) (b₂F :: false :: bs) := by
            refine foldl_counter_congr_of_suffix (suf := b₂F :: false :: bs) (fun hist hsuf => ?_)
              rest (b₂F :: false :: bs) (List.suffix_refl _)
            obtain ⟨pref, rfl⟩ := hsuf
            have hne : (pref ++ b₂F :: false :: bs).length ≠ bs.length + 1 := by simp; omega
            have hbit : (pref ++ b₂F :: false :: bs).reverse[bs.length]?.getD false = false := by
              rw [List.reverse_append, List.reverse_cons, List.reverse_cons, List.append_assoc,
                List.append_assoc]
              have hlen1 : bs.reverse.length = bs.length := List.length_reverse
              rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self]
              simp
            dsimp only [τ]
            rw [if_neg hne, hbit]
            rfl
          rw [hcongr]
          exact hτF rest hrest
        · have hτ0 : τ (true :: bs) = b₂T := by
            have hbit : (true :: bs).reverse[bs.length]?.getD false = true := by
              rw [List.reverse_cons, List.getElem?_append_right (by simp), List.length_reverse,
                Nat.sub_self]
              simp
            dsimp only [τ]
            rw [if_pos (by simp), hbit]
            rfl
          simp only [List.foldl_cons, hτ0]
          have hcongr : rest.foldl (fun hist b => τ (b :: hist) :: b :: hist) (b₂T :: true :: bs) =
              rest.foldl (fun hist b => τT (b :: hist) :: b :: hist) (b₂T :: true :: bs) := by
            refine foldl_counter_congr_of_suffix (suf := b₂T :: true :: bs) (fun hist hsuf => ?_)
              rest (b₂T :: true :: bs) (List.suffix_refl _)
            obtain ⟨pref, rfl⟩ := hsuf
            have hne : (pref ++ b₂T :: true :: bs).length ≠ bs.length + 1 := by simp; omega
            have hbit : (pref ++ b₂T :: true :: bs).reverse[bs.length]?.getD false = true := by
              rw [List.reverse_append, List.reverse_cons, List.reverse_cons, List.append_assoc,
                List.append_assoc]
              have hlen1 : bs.reverse.length = bs.length := List.length_reverse
              rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self]
              simp
            dsimp only [τ]
            rw [if_neg hne, hbit]
            rfl
          rw [hcongr]
          exact hτT rest hrest
    · rintro ⟨τ, hτ⟩ b₁
      refine ⟨τ (b₁ :: bs), ?_⟩
      rw [gameVal_even_false_iff_exists_counterstrategy W k (τ (b₁ :: bs) :: b₁ :: bs)]
      exact ⟨τ, fun rest hrest => hτ (b₁ :: rest) (by simp [hrest])⟩

/-- Polynomial-time computability of the concrete unary-indexed 3-CNF evaluator on `Nat.pair x r`. -/
def H1 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))
  let lit : List Bool → Option ((Bool × ℕ) × List Bool) := fun bs =>
    match bs with | [] => none | p :: rest => (unary rest).map (fun a => ((p, a.1), a.2))
  let clause : List Bool → Option (((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) × List Bool) := fun bs =>
    (lit bs).bind fun p₁ => (lit p₁.2).bind fun p₂ =>
      (lit p₂.2).map fun p₃ => ((p₁.1, p₂.1, p₃.1), p₃.2)
  let formula : ℕ → List Bool → List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) :=
    Nat.rec (fun _ => []) (fun _ prev bs =>
      match clause bs with | none => [] | some (c, rest) => c :: prev rest)
  InP (fun z : ℕ =>
    let bits := encodeNat (Nat.unpair z).1
    let r := (Nat.unpair z).2
    (formula bits.length bits).all fun c =>
      (r.testBit c.1.2 == c.1.1) || (r.testBit c.2.1.2 == c.2.1.1) || (r.testBit c.2.2.2 == c.2.2.1))

/-- Stockmeyer–Meyer Q3SAT hardness: no polynomial-time Turing machine decides the alternating
causal-strategy language of the unary-indexed 3-CNF evaluator over `(encodeNat x).length + 1` rounds. -/
def H2 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b rest more =>
      bif b then more.map (fun p => (p.1 + 1, p.2)) else some (0, rest))
  let lit : List Bool → Option ((Bool × ℕ) × List Bool) := fun bs =>
    match bs with | [] => none | p :: rest => (unary rest).map (fun a => ((p, a.1), a.2))
  let clause : List Bool → Option (((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) × List Bool) := fun bs =>
    (lit bs).bind fun p₁ => (lit p₁.2).bind fun p₂ =>
      (lit p₂.2).map fun p₃ => ((p₁.1, p₂.1, p₃.1), p₃.2)
  let formula : ℕ → List Bool → List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) :=
    Nat.rec (fun _ => []) (fun _ prev bs =>
      match clause bs with | none => [] | some (c, rest) => c :: prev rest)
  let eval : ℕ → Bool := fun z =>
    let bits := encodeNat (Nat.unpair z).1
    let r := (Nat.unpair z).2
    (formula bits.length bits).all fun c =>
      (r.testBit c.1.2 == c.1.1) || (r.testBit c.2.1.2 == c.2.1.1) || (r.testBit c.2.2.2 == c.2.2.1)
  ∀ L : ℕ → Bool,
    (∀ x : ℕ, L x = true ↔
      ∃ σ : List Bool → Bool, ∀ opp : List Bool, opp.length = (encodeNat x).length + 1 →
        eval (Nat.pair x (bitsVal (opp.foldl (fun hist b₂ => b₂ :: σ hist :: hist) []))) = true) →
    ¬ InP L

theorem main : H1 → H2 → OMA.R_opg_p_vs_pspace_R1.H2 := by
  intro h1 h2
  refine ⟨1, _, h1, ?_⟩
  apply h2
  intro x
  have hlen : (encodeNat x).length ^ 1 + 1 = (encodeNat x).length + 1 := by simp
  rw [hlen]
  exact gameVal_even_iff_exists_strategy _ ((encodeNat x).length + 1) []

end OMA.R_opg_p_vs_pspace_R1_H2_R1
