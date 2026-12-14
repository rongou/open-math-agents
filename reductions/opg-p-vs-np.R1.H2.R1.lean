import OMAReductions.R_opg_p_vs_np_R1

-- Reduction opg-p-vs-np.R1.H2.R1 of step opg-p-vs-np.R1.H2
-- Credit: @Eloitor

/-!
# From worst-case inversion to exact-length verification

For a length-preserving map f, ask whether some preimage of y starts
with p followed by true. The query contains (y,p). Its certificate
contains one tag bit and (v,p), where f v = y. Thus a yes certificate
has exactly one more bit than the query, even with the doubled encoding
of the first field.

A decider yields an inverter by appending its answer to the current
prefix, starting at the empty string. Different queries may be witnessed
by different preimages. Only the existence of some completion is invariant.
-/

namespace OMA.R_opg_p_vs_np_R1_H2_R1

open OMA.S_opg_p_vs_np

/-- Worst-case hardness of finding any preimage on the image of f.
No injectivity, distributional hardness or randomness is required. -/
def H1 : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    (∀ v, (f v).length = v.length) ∧
    ∀ g : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id g) →
      ∃ v, f (g (f v)) ≠ f v

/-- Compile a concrete verifier for any polynomial-time f. Parse the certificate
after its tag. At a marker, false ends the first field and true requests
one data bit. Only a data bit is copied to the decoded first field. -/
def H2 : Prop :=
  let parse : List Bool → Bool → Option (List Bool × List Bool) :=
    List.rec (fun _ => none) (fun b t rest data =>
      if data then (rest false).map (fun r => (b :: r.1, r.2))
      else if b then rest true else some ([], t))
  ∀ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id f) →
    IsPolyTimeVerifier (fun qw =>
      decide (qw.2.head? = some false) &&
      (parse qw.2.tail false).any (fun r =>
        decide (qw.1 = encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1)))

/-- TM2 closure under generating one bit per input bit, using a fixed
polynomial-time decision procedure on the input and the prefix so far. -/
def H3 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTimeDecision D →
    Nonempty (Turing.TM2ComputableInPolyTime id id
      (fun y : List Bool =>
        (fun p : List Bool => p ++ [D (encodeBitPair (y, p))])^[y.length] []))

lemma pair_length (y p : List Bool) :
    (encodeBitPair (y, p)).length = 2 * y.length + 1 + p.length := by
  have aux : (encodeBitsWithEnd y).length = 2 * y.length + 1 := by
    induction y with
    | nil => rfl
    | cons b y ih =>
      simp only [encodeBitsWithEnd, List.length_cons, ih]
      omega
  simp [encodeBitPair, aux]

lemma pair_injective : Function.Injective encodeBitPair := by
  rintro ⟨y, p⟩ ⟨z, r⟩ h
  change encodeBitsWithEnd y ++ p = encodeBitsWithEnd z ++ r at h
  induction y generalizing z with
  | nil => cases z <;> simp_all [encodeBitsWithEnd]
  | cons b y ih =>
    cases z with
    | nil => simp [encodeBitsWithEnd] at h
    | cons c z =>
      simp only [encodeBitsWithEnd, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ih z htail)
      rfl

/-- The parser is exact even on malformed strings. The suffix after the first
terminator is returned verbatim, so it need not itself have a terminator. -/
lemma parse_iff (read : List Bool → Option (List Bool × List Bool))
    (empty : read [] = none) (short : read [true] = none)
    (stop : ∀ t, read (false :: t) = some ([], t))
    (more : ∀ b t, read (true :: b :: t) =
      (read t).map (fun r => (b :: r.1, r.2))) (s v p : List Bool) :
    read s = some (v, p) ↔ s = encodeBitPair (v, p) := by
  constructor
  · induction s using List.twoStepInduction generalizing v p with
    | nil => simp [empty]
    | singleton a =>
      cases a with
      | false =>
        rw [stop]
        intro h
        cases h
        rfl
      | true => simp [short]
    | cons_cons a b t ih =>
      cases a with
      | false =>
        rw [stop]
        intro h
        cases h
        rfl
      | true =>
        rw [more]
        cases h : read t with
        | none => simp
        | some r =>
          obtain ⟨u, z⟩ := r
          intro he
          cases he
          have ht := ih u z h
          rw [ht]
          rfl
  · rintro rfl
    induction v with
    | nil => exact stop p
    | cons b v ih =>
      change read (true :: b :: encodeBitPair (v, p)) = _
      rw [more, ih]
      rfl

lemma verifier_spec (compile : H2) (f : List Bool → List Bool)
    (hf : Nonempty (Turing.TM2ComputableInPolyTime id id f)) :
    ∃ R : List Bool × List Bool → Bool, IsPolyTimeVerifier R ∧
      ∀ q w : List Bool, R (q, w) = true ↔
        ∃ v p : List Bool, q = encodeBitPair (f v, p) ∧
          w = false :: encodeBitPair (v, p) ∧ (p ++ [true]) <+: v := by
  let parse : List Bool → Bool → Option (List Bool × List Bool) :=
    List.rec (fun _ => none) (fun b t rest data =>
      if data then (rest false).map (fun r => (b :: r.1, r.2))
      else if b then rest true else some ([], t))
  let read := fun s => parse s false
  have decode := parse_iff read rfl rfl (fun _ => rfl) (fun _ _ => rfl)
  let R := fun qw : List Bool × List Bool =>
    decide (qw.2.head? = some false) &&
    (read qw.2.tail).any (fun r =>
      decide (qw.1 = encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1))
  refine ⟨R, compile f hf, ?_⟩
  intro q w
  constructor
  · intro h
    simp only [R, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨tag, ok⟩ := h
    cases w with
    | nil => contradiction
    | cons a t =>
      have ha : a = false := Option.some.inj tag
      subst a
      simp only [List.tail_cons] at ok
      cases hr : read t with
      | none => simp [hr] at ok
      | some r =>
        obtain ⟨v, p⟩ := r
        simp [hr] at ok
        exact ⟨v, p, ok.1, congrArg (List.cons false) ((decode t v p).mp hr), ok.2⟩
  · rintro ⟨v, p, rfl, rfl, hp⟩
    have hr := (decode (encodeBitPair (v, p)) v p).mpr rfl
    simp [R, hr, hp]

lemma extend_one (f : List Bool → List Bool) (y p : List Bool)
    (h : ∃ v, f v = y ∧ p <+: v) (hs : p.length < y.length)
    (hf : ∀ v, (f v).length = v.length) :
    ∃ b : Bool, ∃ v, f v = y ∧ (p ++ [b]) <+: v := by
  obtain ⟨v, hv, tail, rfl⟩ := h
  cases tail with
  | nil =>
    rw [← hv, hf, List.append_nil] at hs
    exact (Nat.lt_irrefl _ hs).elim
  | cons b t =>
    exact ⟨b, _, hv, t, by simp⟩

lemma search_length (next : List Bool → Bool) (n : ℕ) :
    ((fun p => p ++ [next p])^[n] []).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- Search works for any rule that correctly detects a true extension.
The rule is unconstrained on strings that are not pair encodings. -/
lemma search_correct (f : List Bool → List Bool) (hf : ∀ v, (f v).length = v.length)
    (D : List Bool → Bool)
    (hD : ∀ y p, D (encodeBitPair (y, p)) = true ↔
      ∃ v, f v = y ∧ (p ++ [true]) <+: v)
    (y : List Bool) (hy : ∃ v, f v = y) :
    f ((fun p : List Bool => p ++ [D (encodeBitPair (y, p))])^[y.length] []) = y := by
  let next := fun p => D (encodeBitPair (y, p))
  let path := fun n : ℕ => (fun p : List Bool => p ++ [next p])^[n] []
  have len : ∀ n, (path n).length = n := search_length next
  have inv : ∀ n, n ≤ y.length → ∃ v, f v = y ∧ path n <+: v := by
    intro n hn
    induction n with
    | zero =>
      obtain ⟨v, hv⟩ := hy
      exact ⟨v, hv, v, rfl⟩
    | succ n ih =>
      have step : path (n + 1) = path n ++ [next (path n)] :=
        Function.iterate_succ_apply' _ _ _
      rw [step]
      by_cases yes : next (path n) = true
      · rw [yes]
        exact (hD y _).mp yes
      · obtain ⟨b, hb⟩ := extend_one f y (path n) (ih (by omega)) (by rw [len]; omega) hf
        cases b with
        | true => exact (yes ((hD y _).mpr hb)).elim
        | false =>
          rw [Bool.eq_false_iff.mpr yes]
          exact hb
  obtain ⟨v, hv, t, ht⟩ := inv y.length le_rfl
  have hlen := hf v
  rw [hv, ← ht, List.length_append, len] at hlen
  have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega)
  rw [ht0, List.append_nil] at ht
  change f (path y.length) = y
  exact ht ▸ hv

theorem main : H1 → H2 → H3 → OMA.R_opg_p_vs_np_R1.H2 := by
  classical
  rintro ⟨f, hpoly, hf, hard⟩ verify generate
  obtain ⟨R, hR, spec⟩ := verifier_spec verify f hpoly
  let D := fun q : List Bool => decide (∃ w, R (q, w) = true)
  have length_ok : ∀ q w, R (q, w) = true → w.length = q.length ^ 1 + 1 := by
    intro q w h
    obtain ⟨v, p, rfl, rfl, _⟩ := (spec q w).mp h
    simp [pair_length, hf]
  refine ⟨1, R, D, hR, length_ok, ?_, ?_⟩
  · intro q
    simp only [D, decide_eq_true_eq]
    exact ⟨fun ⟨w, hw⟩ => ⟨w, length_ok q w hw, hw⟩, fun ⟨w, _, hw⟩ => ⟨w, hw⟩⟩
  · intro hdec
    have correct : ∀ y p, D (encodeBitPair (y, p)) = true ↔
        ∃ v, f v = y ∧ (p ++ [true]) <+: v := by
      intro y p
      simp only [D, decide_eq_true_eq]
      constructor
      · rintro ⟨w, hw⟩
        obtain ⟨v, r, he, _, hp⟩ := (spec _ _).mp hw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pair_injective he)
        exact ⟨v, rfl, hp⟩
      · rintro ⟨v, rfl, hp⟩
        exact ⟨_, (spec _ _).mpr ⟨v, p, rfl, rfl, hp⟩⟩
    obtain ⟨v, bad⟩ := hard _ (generate D hdec)
    exact bad (search_correct f hf D correct (f v) ⟨v, rfl⟩)

end OMA.R_opg_p_vs_np_R1_H2_R1
