import OMAReductions.R_opg_mso_alternation_hierarchy_over_pictures_R1

-- Credit: @Eloitor

/-!
# From finite local games to strict MSO alternation on squares

A move paints a fixed number of bits on every pixel. After all moves,
a single finite table is checked everywhere on the square. Its input
records which label occurs at the centre and in each of four directions.
An absent neighbour contributes no entry in its direction.

* H1 is the first-order case of local certification by a tiling system,
  with the original marks treated as part of the input alphabet.
  See Giammarresi, Restivo, Seibert and Thomas (1996), Monadic Second-Order
  Logic over Rectangular Pictures and Recognizability by Tiling Systems.
* H2 asks for finite tests that defeat uniform-width games at arbitrarily
  large odd depths. The separating table may depend on the competing width.
  This is the outstanding lower-bound problem.

The proof works by contradiction. If two adjacent levels coincide over
all palettes, put the first block into the palette, complement the tail,
apply induction and restore the block. Thus all higher levels collapse.
Compile the local table to a two-variable first-order matrix and apply
that collapse. H1 supplies a local certificate, which fits into the last
existential round after padding. Finiteness of the possible input tables
then gives one width bound valid for all of them and all square sizes.
No change to the side length is used.
-/

namespace OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1

open OMA.S_opg_mso_alternation_hierarchy_over_pictures
open FirstOrder FirstOrder.Language

/-! A Boolean test on a finite family of definable predicates is definable. -/

lemma finite_test {c m l : ℕ} {ι : Type} [Finite ι]
    (a : ι → (pixelLanguage c m).BoundedFormula Empty l) (test : (ι → Prop) → Prop) :
    ∃ b : (pixelLanguage c m).BoundedFormula Empty l,
      ∀ n (P : Picture n c) (M : Fin m → Set (Pixel n)) (v : Empty → Pixel n) (x : Fin l → Pixel n),
        letI := pixelStructure P M
        b.Realize v x ↔ test (fun i => (a i).Realize v x) := by
  classical
  refine ⟨BoundedFormula.iSup fun t : {t : ι → Prop // test t} =>
    BoundedFormula.iInf fun i => if t.val i then a i else (a i).not, ?_⟩
  intro n P M v x
  let _ := pixelStructure P M
  rw [BoundedFormula.realize_iSup]
  constructor
  · rintro ⟨⟨t, ht⟩, h⟩
    rw [BoundedFormula.realize_iInf] at h
    have e : (fun i => (a i).Realize v x) = t := by
      funext i
      specialize h i
      by_cases hi : t i
      · rw [if_pos hi] at h
        exact propext (iff_of_true h hi)
      · rw [if_neg hi, BoundedFormula.realize_not] at h
        exact propext (iff_of_false h hi)
    rwa [e]
  · intro h
    refine ⟨⟨_, h⟩, BoundedFormula.realize_iInf.mpr ?_⟩
    intro i
    dsimp only
    split
    · assumption
    · rw [BoundedFormula.realize_not]
      assumption

lemma label_test {c m l : ℕ} (i : Fin l) (test : Fin c × (Fin m → Prop) → Prop) :
    ∃ b : (pixelLanguage c m).BoundedFormula Empty l,
      ∀ n (P : Picture n c) (M : Fin m → Set (Pixel n)) (v : Empty → Pixel n) (x : Fin l → Pixel n),
        letI := pixelStructure P M
        b.Realize v x ↔ test (P (x i), fun j => x i ∈ M j) := by
  let a : Fin c ⊕ Fin m → (pixelLanguage c m).BoundedFormula Empty l :=
    Sum.elim (fun u => .rel (PixelRelation.color u) (fun _ => .var (.inr i)))
      (fun j => .rel (PixelRelation.mark j) (fun _ => .var (.inr i)))
  obtain ⟨b, hb⟩ := finite_test a (fun f => ∃ u, f (.inl u) ∧ test (u, fun j => f (.inr j)))
  refine ⟨b, ?_⟩
  intro n P M v x
  let _ := pixelStructure P M
  rw [hb n P M v x]
  change (∃ u, P (x i) = u ∧ test (u, fun j => x i ∈ M j)) ↔ _
  simp

lemma dual_prefix {α : Type} (b : Bool) (ws : List ℕ)
    (f : (Fin ws.sum → Set α) → Prop) :
    realizePrefix (!b) ws (fun x => ¬ f x) ↔ ¬ realizePrefix b ws f := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih =>
    cases b <;> simp only [realizePrefix, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, not_exists, not_forall]
    · exact exists_congr fun s => ih true (fun r => f (Fin.append s r))
    · exact forall_congr' fun s => ih false (fun r => f (Fin.append s r))

lemma prefix_congr {α : Type} {b : Bool} {ws : List ℕ} {f g : (Fin ws.sum → Set α) → Prop}
    (h : ∀ s, f s ↔ g s) : realizePrefix b ws f ↔ realizePrefix b ws g := by
  rw [show f = g from funext fun s => propext (h s)]

/-! Change both the palette and the marking by any pointwise map on labels.
The geometry and the first-order variable assignments are unchanged. -/

lemma variable_only {c m l : ℕ} (t : (pixelLanguage c m).Term (Empty ⊕ Fin l)) :
    ∃ i : Fin l, t = .var (.inr i) := by
  cases t with
  | var u =>
    cases u with
    | inl e => exact Empty.elim e
    | inr i => exact ⟨i, rfl⟩
  | func f _ => exact Empty.elim f

set_option maxHeartbeats 800000 in
lemma translate {c m d r l : ℕ}
    (f : Fin c × (Fin m → Prop) → Fin d × (Fin r → Prop))
    (φ : (pixelLanguage d r).BoundedFormula Empty l) :
    ∃ ψ : (pixelLanguage c m).BoundedFormula Empty l,
      ∀ n (P : Picture n c) (M : Fin m → Set (Pixel n))
        (Q : Picture n d) (N : Fin r → Set (Pixel n)),
        (∀ p, f (P p, fun i => p ∈ M i) = (Q p, fun i => p ∈ N i)) →
        ∀ (v : Empty → Pixel n) (x : Fin l → Pixel n),
        (letI := pixelStructure P M; ψ.Realize v x) ↔
        (letI := pixelStructure Q N; φ.Realize v x) := by
  induction φ with
  | falsum => exact ⟨.falsum, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | equal s t =>
    obtain ⟨i, rfl⟩ := variable_only s
    obtain ⟨j, rfl⟩ := variable_only t
    exact ⟨.equal (.var (.inr i)) (.var (.inr j)), fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | rel R ts =>
    choose g hg using fun i => variable_only (ts i)
    rw [funext hg]
    cases R with
    | horizontal =>
      exact ⟨.rel PixelRelation.horizontal (fun i => .var (.inr (g i))),
        fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
    | vertical =>
      exact ⟨.rel PixelRelation.vertical (fun i => .var (.inr (g i))),
        fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
    | color u =>
      obtain ⟨ψ, hψ⟩ := label_test (g 0) (fun z => (f z).1 = u)
      refine ⟨ψ, ?_⟩
      intro n P M Q N h v x
      exact (hψ n P M v x).trans (by rw [h]; rfl)
    | mark j =>
      obtain ⟨ψ, hψ⟩ := label_test (g 0) (fun z => (f z).2 j)
      refine ⟨ψ, ?_⟩
      intro n P M Q N h v x
      exact (hψ n P M v x).trans (by rw [h]; rfl)
  | imp _ _ ha hb =>
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact ⟨.imp a b, fun n P M Q N h v x =>
      imp_congr (ha n P M Q N h v x) (hb n P M Q N h v x)⟩
  | all _ ih =>
    obtain ⟨ψ, hψ⟩ := ih
    exact ⟨.all ψ, fun n P M Q N h v x =>
      forall_congr' (fun y => hψ n P M Q N h v (Fin.snoc x y))⟩

/-! Removing the leading existential block puts its bits in the palette.
Negating the matrix then gives an existential-first sentence for the losing plays. -/

set_option maxHeartbeats 800000 in
lemma strip_block {c d w : ℕ} (e : Fin c × (Fin w → Prop) ≃ Fin d)
    (ws : List ℕ) (φ : (pixelLanguage c (w :: ws).sum).Sentence) :
    ∃ t : SigmaSentence d ws.length,
      ∀ n (P : Picture n c),
        (⟨w :: ws, rfl, φ⟩ : SigmaSentence c (ws.length + 1)).Holds P ↔
          ∃ A : Fin w → Set (Pixel n), ¬ t.Holds (fun p => e (P p, fun i => p ∈ A i)) := by
  let f : Fin d × (Fin ws.sum → Prop) → Fin c × (Fin (w :: ws).sum → Prop) :=
    fun z => ((e.symm z.1).1, Fin.append (e.symm z.1).2 z.2)
  obtain ⟨ψ, hψ⟩ := translate f φ
  refine ⟨⟨ws, rfl, ψ.not⟩, ?_⟩
  intro n P
  change (∃ A : Fin w → Set (Pixel n), realizePrefix false ws fun M =>
    letI := pixelStructure (marks := (w :: ws).sum) P (Fin.append A M)
    φ.Realize (Pixel n)) ↔ _
  apply exists_congr
  intro A
  let Q : Picture n d := fun p => e (P p, fun i => p ∈ A i)
  change _ ↔ ¬ realizePrefix true ws (fun M =>
    letI := pixelStructure Q M
    Sentence.Realize (Pixel n) ψ.not)
  rw [← dual_prefix]
  apply prefix_congr
  intro M
  have he : ∀ p, f (Q p, fun i => p ∈ M i) =
      (P p, fun i => p ∈ Fin.append A M i) := by
    intro p
    simp only [f, Q, Equiv.symm_apply_apply]
    apply Prod.ext
    · rfl
    change Fin.append (fun i => p ∈ A i) (fun i => p ∈ M i) =
      fun i : Fin (w + ws.sum) => p ∈ Fin.append A M i
    funext i
    cases i using Fin.addCases
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  exact (hψ n Q M P (Fin.append A M) he default default).symm.trans not_not.symm

set_option maxHeartbeats 800000 in
lemma restore_block {c d w j : ℕ} (e : Fin c × (Fin w → Prop) ≃ Fin d)
    (t : SigmaSentence d j) :
    ∃ s : SigmaSentence c (j + 1), ∀ n (P : Picture n c),
      s.Holds P ↔ ∃ A : Fin w → Set (Pixel n), ¬ t.Holds (fun p => e (P p, fun i => p ∈ A i)) := by
  obtain ⟨ws, rfl, φ⟩ := t
  let f : Fin c × (Fin (w :: ws).sum → Prop) → Fin d × (Fin ws.sum → Prop) :=
    fun z => (e (z.1, fun i => z.2 (Fin.castAdd ws.sum i)), fun i => z.2 (Fin.natAdd w i))
  obtain ⟨ψ, hψ⟩ := translate f φ
  refine ⟨⟨w :: ws, rfl, ψ.not⟩, ?_⟩
  intro n P
  change (∃ A : Fin w → Set (Pixel n), realizePrefix false ws fun M =>
    letI := pixelStructure (marks := (w :: ws).sum) P (Fin.append A M)
    Sentence.Realize (Pixel n) ψ.not) ↔ _
  apply exists_congr
  intro A
  let Q : Picture n d := fun p => e (P p, fun i => p ∈ A i)
  change _ ↔ ¬ realizePrefix true ws (fun M =>
    letI := pixelStructure Q M
    φ.Realize (Pixel n))
  rw [← dual_prefix]
  apply prefix_congr
  intro M
  have he : ∀ p, f (P p, fun i => p ∈ Fin.append A M i) =
      (Q p, fun i => p ∈ M i) := by
    intro p
    apply Prod.ext
    · change e (P p, fun i => p ∈ Fin.append A M (Fin.castAdd ws.sum i)) = Q p
      simp only [Fin.append_left, Q]
    · change (fun i => p ∈ Fin.append A M (Fin.natAdd w i)) = fun i => p ∈ M i
      funext i
      rw [Fin.append_right]
  exact not_congr (hψ n P (Fin.append A M) Q M he default default)

/-- Over all finite nonempty palettes a single equality of adjacent levels
propagates upwards, even when the widths vary arbitrarily with the sentence. -/
lemma propagate {k : ℕ}
    (collapse : ∀ c : ℕ, 0 < c → ∀ u : SigmaSentence c (k + 1),
      ∃ s : SigmaSentence c k, ∀ n : ℕ, 0 < n → ∀ P : Picture n c, u.Holds P ↔ s.Holds P)
    (j : ℕ) (hj : k ≤ j) :
    ∀ c : ℕ, 0 < c → ∀ u : SigmaSentence c j,
      ∃ s : SigmaSentence c k, ∀ n : ℕ, 0 < n → ∀ P : Picture n c, u.Holds P ↔ s.Holds P := by
  induction j, hj using Nat.le_induction with
  | base => exact fun _ _ u => ⟨u, fun _ _ _ => Iff.rfl⟩
  | succ j _ ih =>
    rintro c hc ⟨ws, hl, φ⟩
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      have hlen : ws.length = j := Nat.succ.inj hl
      subst j
      let _ : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
      let d := Fintype.card (Fin c × (Fin w → Prop))
      let e : Fin c × (Fin w → Prop) ≃ Fin d := Fintype.equivFin _
      obtain ⟨t, ht⟩ := strip_block e ws φ
      obtain ⟨v, hv⟩ := ih d Fintype.card_pos t
      obtain ⟨u, hu⟩ := restore_block e v
      obtain ⟨s, hs⟩ := collapse c hc u
      refine ⟨s, fun n hn P => (ht n P).trans (Iff.trans ?_ (hs n hn P))⟩
      rw [hu]
      exact exists_congr fun A => not_congr (hv n hn (fun p => e (P p, fun i => p ∈ A i)))

/- Compile a local table into a first-order matrix with two pixel variables. -/
set_option maxHeartbeats 1000000 in
lemma local_matrix (c m : ℕ) :
    let Adj (n : ℕ) (p q : Pixel n) : Option (Bool × Bool) → Prop := fun dir =>
      match dir with
      | none => p = q
      | some (false, false) => p.1 = q.1 ∧ p.2.val + 1 = q.2.val
      | some (false, true) => q.1 = p.1 ∧ q.2.val + 1 = p.2.val
      | some (true, false) => p.2 = q.2 ∧ p.1.val + 1 = q.1.val
      | some (true, true) => q.2 = p.2 ∧ q.1.val + 1 = p.1.val
    let Rule (c m : ℕ) :=
      ((Option (Bool × Bool) × Fin c × (Fin m → Prop)) → Prop) → Prop
    let check (c m n : ℕ) (P : Picture n c) (M : Fin m → Set (Pixel n)) (R : Rule c m) :=
      ∀ p : Pixel n, R (fun dt => ∃ q : Pixel n, Adj n p q dt.1 ∧
        (P q, fun i => q ∈ M i) = dt.2)
    ∀ R : Rule c m, ∃ φ : (pixelLanguage c m).Sentence,
      ∀ n (P : Picture n c) (M : Fin m → Set (Pixel n)),
        (letI := pixelStructure P M; φ.Realize (Pixel n)) ↔ check c m n P M R := by
  intro Adj Rule check R
  let x : (pixelLanguage c m).Term (Empty ⊕ Fin 2) := .var (.inr (Fin.castSucc (Fin.last 0)))
  let y : (pixelLanguage c m).Term (Empty ⊕ Fin 2) := .var (.inr (Fin.last 1))
  let edge : Option (Bool × Bool) → (pixelLanguage c m).BoundedFormula Empty 2
    | none => .equal x y
    | some (false, false) => .rel PixelRelation.horizontal ![x, y]
    | some (false, true) => .rel PixelRelation.horizontal ![y, x]
    | some (true, false) => .rel PixelRelation.vertical ![x, y]
    | some (true, true) => .rel PixelRelation.vertical ![y, x]
  have hedge : ∀ n (P : Picture n c) (M : Fin m → Set (Pixel n)) (v : Empty → Pixel n)
      (z : Fin 2 → Pixel n) dir, (letI := pixelStructure P M; (edge dir).Realize v z) ↔
        Adj n (z (Fin.castSucc (Fin.last 0))) (z (Fin.last 1)) dir := by
    rintro n P M v z (_ | ⟨(_ | _), (_ | _)⟩) <;> rfl
  choose b hb using fun t : Fin c × (Fin m → Prop) =>
    label_test (c := c) (m := m) (Fin.last 1) (fun u => u = t)
  let a : Option (Bool × Bool) × Fin c × (Fin m → Prop) →
      (pixelLanguage c m).BoundedFormula Empty 1 :=
    fun dt => (edge dt.1 ⊓ b dt.2).ex
  obtain ⟨body, hbody⟩ := finite_test a R
  refine ⟨body.all, ?_⟩
  intro n P M
  let _ := pixelStructure P M
  change body.all.Realize default default ↔ _
  rw [BoundedFormula.realize_all]
  apply forall_congr'
  intro p
  rw [hbody n P M]
  apply iff_of_eq
  apply congrArg R
  funext dt
  apply propext
  rw [show a dt = (edge dt.1 ⊓ b dt.2).ex from rfl, BoundedFormula.realize_ex]
  apply exists_congr
  intro q
  rw [BoundedFormula.realize_inf, hedge n P M, hb dt.2 n P M,
    Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]

/- Restricting the first move of an alternating game along a surjective
map of choices works for either player. -/
lemma move_iff {α : Type} {w W : ℕ} (b : Bool) (ws vs : List ℕ)
    (f : (Fin (w :: ws).sum → Set α) → Prop)
    (g : (Fin (W :: vs).sum → Set α) → Prop)
    (take : (Fin W → Set α) → Fin w → Set α) (onto : Function.Surjective take)
    (h : ∀ X, realizePrefix (!b) ws (fun M => f (Fin.append (take X) M)) ↔
      realizePrefix (!b) vs (fun M => g (Fin.append X M))) :
    realizePrefix b (w :: ws) f ↔ realizePrefix b (W :: vs) g := by
  cases b
  · exact (onto.forall (p := fun Y =>
      realizePrefix true ws (fun M => f (Fin.append Y M)))).trans (forall_congr' h)
  · exact (onto.exists (p := fun Y =>
      realizePrefix false ws (fun M => f (Fin.append Y M)))).trans (exists_congr h)

lemma take_onto {α : Type} {w W : ℕ} (hw : w ≤ W) :
    Function.Surjective (fun X : Fin W → Set α => X ∘ Fin.castLE hw) :=
  (show Function.Injective (Fin.castLE hw) from
    fun _ _ h => Fin.ext (congrArg (fun t : Fin W => t.val) h)).surjective_comp_right

/- Pad to any larger number of rounds for which the final move is existential.
Every original block is read from the start of its round. Intervening dummy
rounds are ignored and the final move supplies the local certificate. -/
set_option maxHeartbeats 1500000 in
lemma uniform_moves (W a : ℕ) (ha : a ≤ W) (l : ℕ) (b : Bool) (ws : List ℕ)
    (hlen : ws.length < l) (hpar : l % 2 = b.toNat) (hw : ws.sum ≤ W) :
    ∃ (s : Fin a → Fin (List.replicate l W).sum)
      (i : Fin ws.sum → Fin (List.replicate l W).sum),
    ∀ (α : Type) (f : (Fin a → Set α) → (Fin ws.sum → Set α) → Prop),
      realizePrefix b ws (fun M => ∃ A, f A M) ↔
        realizePrefix b (List.replicate l W) (fun X => f (X ∘ s) (X ∘ i)) := by
  induction l generalizing b ws with
  | zero => omega
  | succ l ih =>
    rw [List.replicate_succ]
    cases l with
    | zero =>
      cases b with
      | false => contradiction
      | true =>
        cases ws with
        | cons => simp at hlen
        | nil =>
          refine ⟨fun j => Fin.castAdd (List.replicate 0 W).sum (Fin.castLE ha j),
            Fin.elim0, ?_⟩
          intro α f
          refine ((take_onto (α := α) ha).exists (p := fun A => f A Fin.elim0)).trans ?_
          change (∃ X : Fin W → Set α, f (X ∘ Fin.castLE ha) Fin.elim0) ↔
            ∃ X : Fin W → Set α, f (Fin.append X (Fin.elim0 : Fin 0 → Set α) ∘
              (fun j => Fin.castAdd 0 (Fin.castLE ha j))) (Fin.append X Fin.elim0 ∘ Fin.elim0)
          apply exists_congr
          intro X
          have e : (Fin.append X (Fin.elim0 : Fin 0 → Set α) ∘
              (fun j => Fin.castAdd 0 (Fin.castLE ha j))) = X ∘ Fin.castLE ha := by
            funext j
            exact Fin.append_left _ _ _
          rw [e]
          exact iff_of_eq (congrArg (f (X ∘ Fin.castLE ha)) (funext fun z => Fin.elim0 z))
    | succ r =>
      have hp : (r + 1) % 2 = (!b).toNat := by
        cases b <;> simp at hpar ⊢ <;> omega
      let tail := List.replicate (r + 1) W
      cases ws with
      | nil =>
        obtain ⟨s, i, hs⟩ := ih (!b) [] (by simp) hp hw
        refine ⟨Fin.natAdd W ∘ s, Fin.natAdd W ∘ i, ?_⟩
        intro α f
        have h : ∀ X : Fin W → Set α, (∃ A, f A Fin.elim0) ↔
            realizePrefix (!b) tail (fun Y =>
              f (Fin.append X Y ∘ (Fin.natAdd W ∘ s)) (Fin.append X Y ∘ (Fin.natAdd W ∘ i))) := by
          intro X
          refine (hs α f).trans (prefix_congr ?_)
          intro Y
          have e : Fin.append X Y ∘ Fin.natAdd W = Y := by funext j; exact Fin.append_right X Y j
          rw [← Function.comp_assoc, ← Function.comp_assoc (Fin.append X Y) (Fin.natAdd W) i, e]
        cases b
        · exact ⟨fun ha X => (h X).mp ha, fun hall => (h (fun _ => ∅)).mpr (hall _)⟩
        · exact ⟨fun ha => ⟨fun _ => ∅, (h _).mp ha⟩, fun ⟨X, hX⟩ => (h X).mpr hX⟩
      | cons w ws =>
        rw [List.length_cons] at hlen
        rw [List.sum_cons] at hw
        have hw' : w ≤ W := by omega
        obtain ⟨s, i, hs⟩ := ih (!b) ws (by omega) hp (by omega)
        let j : Fin (w + ws.sum) → Fin (W + tail.sum) :=
          Fin.append (Fin.castAdd tail.sum ∘ Fin.castLE hw') (Fin.natAdd W ∘ i)
        refine ⟨Fin.natAdd W ∘ s, j, ?_⟩
        intro α f
        refine move_iff b ws tail _ _ _ (take_onto hw') ?_
        intro X
        refine (hs α (fun A M => f A (Fin.append (X ∘ Fin.castLE hw') M))).trans (prefix_congr ?_)
        intro Y
        have e : Fin.append X Y ∘ (Fin.natAdd W ∘ s) = Y ∘ s := by
          funext z
          exact Fin.append_right X Y (s z)
        have e' : Fin.append X Y ∘ j = Fin.append (X ∘ Fin.castLE hw') (Y ∘ i) := by
          funext z
          cases z using Fin.addCases <;> simp only [Function.comp_apply, j, Fin.append_left,
            Fin.append_right]
          exact Fin.append_left _ _ _
        exact iff_of_eq (congrArg₂ f e.symm e'.symm)

/-- A table on the smaller labels can ignore all the added bits.
The entries visible at any pixel are mapped by direct image. -/
lemma restrict_table {c a m t : ℕ} (s : Fin a → Fin t) (i : Fin m → Fin t)
    (S : ((Option (Bool × Bool) × Fin c × (Fin (a + m) → Prop)) → Prop) → Prop) :
    ∃ T : ((Option (Bool × Bool) × Fin c × (Fin t → Prop)) → Prop) → Prop,
      ∀ n (P : Picture n c) (X : Fin t → Set (Pixel n))
        (Adj : Pixel n → Pixel n → Option (Bool × Bool) → Prop) (p : Pixel n),
        S (fun dt => ∃ q, Adj p q dt.1 ∧
          (P q, fun j => q ∈ Fin.append (X ∘ s) (X ∘ i) j) = dt.2) ↔
        T (fun dt => ∃ q, Adj p q dt.1 ∧ (P q, fun j => q ∈ X j) = dt.2) := by
  let proj : Fin c × (Fin t → Prop) → Fin c × (Fin (a + m) → Prop) :=
    fun z => (z.1, Fin.append (z.2 ∘ s) (z.2 ∘ i))
  refine ⟨fun obs => S (fun dt => ∃ z, obs (dt.1, z) ∧ proj z = dt.2), ?_⟩
  intro n P X Adj p
  apply iff_of_eq
  apply congrArg S
  funext dt
  apply propext
  have he : ∀ q : Pixel n, proj (P q, fun j => q ∈ X j) =
      (P q, fun j => q ∈ Fin.append (X ∘ s) (X ∘ i) j) := by
    intro q
    apply Prod.ext
    · rfl
    funext j
    cases j using Fin.addCases <;> simp [proj]
  constructor
  · rintro ⟨q, hq, eq⟩
    exact ⟨_, ⟨q, hq, rfl⟩, (he q).trans eq⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, hz⟩
    exact ⟨q, hq, (he q).symm.trans hz⟩

/-- Local certification of first-order truth. Once the input and existing marks
are given, guess finitely many more bits per pixel and check a single table at
each pixel. The table sees the centre and the four directed neighbours.
Missing neighbours give no entries, so the boundary is visible. -/
def H1 : Prop :=
  let Adj (n : ℕ) (p q : Pixel n) : Option (Bool × Bool) → Prop := fun dir =>
    match dir with
    | none => p = q
    | some (false, false) => p.1 = q.1 ∧ p.2.val + 1 = q.2.val
    | some (false, true) => q.1 = p.1 ∧ q.2.val + 1 = p.2.val
    | some (true, false) => p.2 = q.2 ∧ p.1.val + 1 = q.1.val
    | some (true, true) => q.2 = p.2 ∧ q.1.val + 1 = p.1.val
  let Rule (c m : ℕ) :=
    ((Option (Bool × Bool) × Fin c × (Fin m → Prop)) → Prop) → Prop
  let check (c m n : ℕ) (P : Picture n c) (M : Fin m → Set (Pixel n)) (R : Rule c m) :=
    ∀ p : Pixel n, R (fun dt => ∃ q : Pixel n, Adj n p q dt.1 ∧
      (P q, fun i => q ∈ M i) = dt.2)
  ∀ c m : ℕ, 0 < c → ∀ φ : (pixelLanguage c m).Sentence,
    ∃ a : ℕ, ∃ R : Rule c (a + m), ∀ n : ℕ, 0 < n → ∀ (P : Picture n c)
      (M : Fin m → Set (Pixel n)),
      (letI := pixelStructure P M; φ.Realize (Pixel n)) ↔
        ∃ A : Fin a → Set (Pixel n), check c (a + m) n P (Fin.append A M) R

/-- Finite obstructions to a bound on local games. The palette and the list
of widths ws are fixed before the competing width W is chosen. Only the
table R and the finite test size N may vary with W. Each test involves
finitely many tables, pictures and possible moves. -/
def H2 : Prop :=
  let Adj (n : ℕ) (p q : Pixel n) : Option (Bool × Bool) → Prop := fun dir =>
    match dir with
    | none => p = q
    | some (false, false) => p.1 = q.1 ∧ p.2.val + 1 = q.2.val
    | some (false, true) => q.1 = p.1 ∧ q.2.val + 1 = p.2.val
    | some (true, false) => p.2 = q.2 ∧ p.1.val + 1 = q.1.val
    | some (true, true) => q.2 = p.2 ∧ q.1.val + 1 = p.1.val
  let Rule (c m : ℕ) :=
    ((Option (Bool × Bool) × Fin c × (Fin m → Prop)) → Prop) → Prop
  let check (c m n : ℕ) (P : Picture n c) (M : Fin m → Set (Pixel n)) (R : Rule c m) :=
    ∀ p : Pixel n, R (fun dt => ∃ q : Pixel n, Adj n p q dt.1 ∧
      (P q, fun i => q ∈ M i) = dt.2)
  ∀ k : ℕ, 2 ≤ k → ∃ l : ℕ, k < l ∧ l % 2 = 1 ∧ ∃ c : ℕ, 0 < c ∧
    ∃ ws : List ℕ, k ≤ ws.length ∧
    ∀ B : ℕ, ∃ W : ℕ, B ≤ W ∧ ∃ R : Rule c ws.sum, ∃ N : ℕ,
    ∀ S : Rule c (List.replicate l W).sum,
      ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ ∃ P : Picture n c,
        ¬ (realizePrefix true ws (fun M => check c ws.sum n P M R) ↔
          realizePrefix true (List.replicate l W) (fun M =>
            check c (List.replicate l W).sum n P M S))

/-- If level k absorbs its successor, any fixed family of local games
with given palette and widths admits a common bound on the width
needed for simulation in l rounds. -/
lemma common_width {k l c : ℕ} (cert : H1)
    (collapse : ∀ d : ℕ, 0 < d → ∀ u : SigmaSentence d (k + 1),
      ∃ s : SigmaSentence d k, ∀ n : ℕ, 0 < n → ∀ P : Picture n d, u.Holds P ↔ s.Holds P)
    (hl : k < l) (odd : l % 2 = 1) (hc : 0 < c) (ws : List ℕ) (hlen : k ≤ ws.length) :
    let Adj (n : ℕ) (p q : Pixel n) : Option (Bool × Bool) → Prop := fun dir =>
      match dir with
      | none => p = q
      | some (false, false) => p.1 = q.1 ∧ p.2.val + 1 = q.2.val
      | some (false, true) => q.1 = p.1 ∧ q.2.val + 1 = p.2.val
      | some (true, false) => p.2 = q.2 ∧ p.1.val + 1 = q.1.val
      | some (true, true) => q.2 = p.2 ∧ q.1.val + 1 = p.1.val
    let Rule (c m : ℕ) :=
      ((Option (Bool × Bool) × Fin c × (Fin m → Prop)) → Prop) → Prop
    let check (c m n : ℕ) (P : Picture n c) (M : Fin m → Set (Pixel n)) (R : Rule c m) :=
      ∀ p : Pixel n, R (fun dt => ∃ q : Pixel n, Adj n p q dt.1 ∧
        (P q, fun i => q ∈ M i) = dt.2)
    ∃ B : ℕ, ∀ W : ℕ, B ≤ W → ∀ R : Rule c ws.sum,
      ∃ T : Rule c (List.replicate l W).sum, ∀ n : ℕ, 0 < n → ∀ P : Picture n c,
        realizePrefix true ws (fun M => check c ws.sum n P M R) ↔
          realizePrefix true (List.replicate l W) (fun M =>
            check c (List.replicate l W).sum n P M T) := by
  intro Adj Rule check
  have one : ∀ R : Rule c ws.sum, ∃ B : ℕ, ∀ W : ℕ, B ≤ W →
      ∃ T : Rule c (List.replicate l W).sum, ∀ n : ℕ, 0 < n → ∀ P : Picture n c,
        realizePrefix true ws (fun M => check c ws.sum n P M R) ↔
          realizePrefix true (List.replicate l W) (fun M =>
            check c (List.replicate l W).sum n P M T) := by
    intro R
    obtain ⟨φ, hφ⟩ := local_matrix c ws.sum R
    let upper : SigmaSentence c ws.length := ⟨ws, rfl, φ⟩
    obtain ⟨⟨vs, hv, ψ⟩, equiv⟩ := propagate collapse ws.length hlen c hc upper
    obtain ⟨a, S, hS⟩ := cert c vs.sum hc ψ
    refine ⟨a + vs.sum, ?_⟩
    intro W hW
    obtain ⟨s, i, play⟩ := uniform_moves W a (by omega) l true vs (by omega) odd (by omega)
    obtain ⟨T, table⟩ := restrict_table s i S
    refine ⟨T, ?_⟩
    intro n hn P
    refine Iff.trans ?_ ((equiv n hn P).trans ?_)
    · exact prefix_congr fun M => (hφ n P M).symm
    · refine (prefix_congr (b := true) (ws := vs) (fun M => hS n hn P M)).trans ?_
      refine (play (Pixel n) (fun A M => check c (a + vs.sum) n P (Fin.append A M) S)).trans ?_
      exact prefix_congr fun X => forall_congr' (table n P X (Adj n))
  choose bound hb using one
  obtain ⟨B, hB⟩ := (Set.finite_range bound).bddAbove
  exact ⟨B, fun W hW R => hb R W (le_trans (hB (Set.mem_range_self R)) hW)⟩

theorem main : H1 → H2 → OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1.H2 := by
  intro cert games k hk
  by_contra fail
  push Not at fail
  obtain ⟨l, hl, odd, c, hc, ws, hlen, hard⟩ := games k hk
  obtain ⟨B, simulate⟩ := common_width cert fail hl odd hc ws hlen
  obtain ⟨W, hW, R, N, bad⟩ := hard B
  obtain ⟨T, hT⟩ := simulate W hW R
  obtain ⟨n, hn, _, P, ne⟩ := bad T
  exact ne (hT n hn P)

end OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1
