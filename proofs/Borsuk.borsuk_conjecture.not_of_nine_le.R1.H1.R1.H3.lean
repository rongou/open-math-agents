import OMAReductions.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_R1

/-!
The incidence lemmas and the finite obstruction certificate are adapted from OpenAI,
github.com/openai/math at adc7f1241b42e322a6451854ab7e4b4c146bf78a,
lean/OAI/Geometry/Borsuk/TenLabels and FiniteCases, used under Apache-2.0.

A triple or quadruple is indexed by its ten-bit set mask and one tag bit. Each
starting clause follows from an incidence rule. For each later clause, assume all
its literals false and propagate the listed earlier clauses to a contradiction.
The final clause is empty. Each propagation check is independently kernel reduced.
-/

namespace OAI

open Set MeasureTheory
namespace BorsukNine.FiniteObstruction

abbrev Labels := Fin 10
abbrev Family := Finset Labels → Prop

open scoped Classical

structure TenSystem (T Q : Family) : Prop where
  tetra_card : ∀ S, Q S → S.card = 4
  down : ∀ S U, Q S → U ⊆ S → U.card = 3 → T U
  pure : ∀ U, T U → ∃ S, Q S ∧ U ⊆ S
  no_boundary : ∀ S U, Q S → U ⊆ S → U.card = 3 →
    ∃ S', Q S' ∧ U ⊆ S' ∧ S' ≠ S
  complementary : ∀ S U, Q S → U ⊆ Sᶜ → U.card = 3 →
    (T U ↔ ¬ T (Sᶜ \ U))
  pair_count : ∀ S P, Q S → P ⊆ Sᶜ → P.card = 2 →
    ((Sᶜ \ P).filter (fun w => T (insert w P))).card = 2

variable {T Q : Family}

lemma filter_card_eq_two_three_pos {s r : Finset Labels} {p : Labels → Prop}
    [DecidablePred p] (hs : s.card = 4) (hr : r.card = 3) (hrs : r ⊆ s)
    (hp : (s.filter p).card = 2) : ∃ x ∈ r, p x := by
  by_contra hn
  have hsub : s.filter p ⊆ s \ r := by
    intro x hx
    obtain ⟨hxs, hpx⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hxs, ?_⟩
    intro hxr
    exact hn ⟨x, hxr, hpx⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hrs, hs, hr, hp] at hc
  norm_num at hc

lemma filter_card_eq_two_three_neg {s r : Finset Labels} {p : Labels → Prop}
    [DecidablePred p] (hr : r.card = 3) (hrs : r ⊆ s)
    (hp : (s.filter p).card = 2) : ∃ x ∈ r, ¬ p x := by
  by_contra hn
  have hsub : r ⊆ s.filter p := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨hrs hx, ?_⟩
    by_contra hnp
    exact hn ⟨x, hx, hnp⟩
  have hc := Finset.card_le_card hsub
  rw [hr, hp] at hc
  norm_num at hc

lemma three_pos (h : TenSystem T Q) (S P R : Finset Labels)
    (hS : Q S) (hP : P ⊆ Sᶜ) (hcP : P.card = 2)
    (hR : R ⊆ Sᶜ \ P) (hcR : R.card = 3) :
    ∃ w ∈ R, T (insert w P) := by
  classical
  apply filter_card_eq_two_three_pos (s := Sᶜ \ P) (r := R) ?_ hcR hR
    (h.pair_count S P hS hP hcP)
  rw [Finset.card_sdiff_of_subset hP, Finset.card_compl, h.tetra_card S hS, hcP]
  decide

lemma three_neg (h : TenSystem T Q) (S P R : Finset Labels)
    (hS : Q S) (hP : P ⊆ Sᶜ) (hcP : P.card = 2)
    (hR : R ⊆ Sᶜ \ P) (hcR : R.card = 3) :
    ∃ w ∈ R, ¬ T (insert w P) := by
  classical
  exact filter_card_eq_two_three_neg hcR hR (h.pair_count S P hS hP hcP)

lemma tetra_extension {S U : Finset Labels} (hU : U ⊆ S)
    (hcS : S.card = 4) (hcU : U.card = 3) :
    ∃ v, v ∉ U ∧ S = insert v U := by
  have hcard : (S \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hU, hcS, hcU]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  have hm : v ∈ S \ U := by rw [hv]; simp
  refine ⟨v, (Finset.mem_sdiff.mp hm).2, ?_⟩
  have he := Finset.sdiff_union_of_subset hU
  rw [hv] at he
  simpa using he.symm

@[simp] lemma map_compl (e : Equiv.Perm Labels) (S : Finset Labels) :
    Sᶜ.map e.toEmbedding = (S.map e.toEmbedding)ᶜ := by
  ext x
  simp

@[simp] lemma map_symm_map (e : Equiv.Perm Labels) (S : Finset Labels) :
    (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
  ext x
  simp

@[simp] lemma symm_map_map (e : Equiv.Perm Labels) (S : Finset Labels) :
    (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
  ext x
  simp

lemma TenSystem.relabel (h : TenSystem T Q) (e : Equiv.Perm Labels) :
    TenSystem (fun U => T (U.map e.toEmbedding))
      (fun S => Q (S.map e.toEmbedding)) := by
  constructor
  · intro S hS
    simpa using h.tetra_card _ hS
  · intro S U hS hUS hcU
    exact h.down _ _ hS (Finset.map_subset_map.mpr hUS) (by simpa using hcU)
  · intro U hU
    obtain ⟨S, hS, hUS⟩ := h.pure _ hU
    refine ⟨S.map e.symm.toEmbedding, ?_, ?_⟩
    · simpa using hS
    · have hh := (Finset.map_subset_map (f := e.symm.toEmbedding)).mpr hUS
      simpa using hh
  · intro S U hS hUS hcU
    obtain ⟨S', hS', hUS', hne⟩ := h.no_boundary _ _ hS
      (Finset.map_subset_map.mpr hUS) (by simpa using hcU)
    refine ⟨S'.map e.symm.toEmbedding, ?_, ?_, ?_⟩
    · simpa using hS'
    · have hh := (Finset.map_subset_map (f := e.symm.toEmbedding)).mpr hUS'
      simpa using hh
    · intro he
      have hh := congrArg (Finset.map e.toEmbedding) he
      exact hne (by simpa using hh)
  · intro S U hS hUS hcU
    have hh := h.complementary _ _ hS
      (show U.map e.toEmbedding ⊆ (S.map e.toEmbedding)ᶜ by
        rw [← map_compl]
        exact Finset.map_subset_map.mpr hUS)
      (by simpa using hcU)
    simpa [Finset.map_sdiff] using hh
  · intro S P hS hPS hcP
    have hh := h.pair_count _ _ hS
      (show P.map e.toEmbedding ⊆ (S.map e.toEmbedding)ᶜ by
        rw [← map_compl]
        exact Finset.map_subset_map.mpr hPS)
      (by simpa using hcP)
    rw [← map_compl, ← Finset.map_sdiff, Finset.filter_map, Finset.card_map] at hh
    simpa only [Function.comp_apply, Finset.map_insert] using hh

end BorsukNine.FiniteObstruction

end OAI

open OAI.BorsukNine.FiniteObstruction
namespace BorsukCert

abbrev Face := Finset Labels
def face (m : ℕ) : Face := Finset.univ.filter (fun i => m.testBit i.val)
def fixed : Face := {0,1,2,3}
def family (T Q : Family) (t : Bool) := if t then Q else T
noncomputable def faceValue (T Q : Family) (t : Bool) (s : Face) : Bool :=
  @decide (family T Q t s) (Classical.propDecidable _)
noncomputable def coloring (T Q : Family) (n : ℕ) : Bool :=
  faceValue T Q (decide (n%2=1)) (face (n/2))

def Hits (a : ℕ → Bool) (u : ℕ) : Prop := a (u / 2) = decide (u % 2 = 1)
def Valid (a : ℕ → Bool) (ls : List ℕ) : Prop := ∃ u ∈ ls, Hits a u
def litC (tag : Bool) (m : ℕ) (sign : Bool) : ℕ := 2 * (2 * m + tag.toNat) + sign.toNat
def taut : List ℕ := [0, 1]

theorem taut_ok (a : ℕ → Bool) : Valid a taut := by
  cases h : a 0 with
  | true => exact ⟨1, by simp [taut], by simp [Hits, h]⟩
  | false => exact ⟨0, by simp [taut], by simp [Hits, h]⟩

theorem flip_hits {a : ℕ → Bool} {u : ℕ} : Hits a (u ^^^ 1) ↔ ¬ Hits a u := by
  have hxor : u ^^^ 1 = if u % 2 = 0 then u + 1 else u - 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero]
      have h10 : (1 : ℕ).testBit 0 = true := by decide
      rw [h10]
      split_ifs with h
      · have h1 : (u + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, h, h1]
      · have h1 : (u - 1) % 2 = 0 := by omega
        have h2 : u % 2 = 1 := by omega
        simp [Nat.testBit_zero, h1, h2]
    | succ k =>
      rw [Nat.testBit_xor]
      have h1 : (1 : ℕ).testBit (k + 1) = false := by simp [Nat.testBit_succ]
      rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      split_ifs with h
      · rw [show (u + 1) / 2 = u / 2 by omega]
      · rw [show (u - 1) / 2 = u / 2 by omega]
  rw [Hits, Hits, hxor]
  split_ifs with h
  · rw [show (u + 1) / 2 = u / 2 by omega, show (u + 1) % 2 = 1 by omega, h]
    cases a (u / 2) <;> decide
  · rw [show (u - 1) / 2 = u / 2 by omega, show (u - 1) % 2 = 0 by omega, show u % 2 = 1 by omega]
    cases a (u / 2) <;> decide

theorem hit_litC {T Q : Family} {tag sign : Bool} {m : ℕ} :
    Hits (coloring T Q) (litC tag m sign) ↔
      (if sign then family T Q tag (face m) else ¬family T Q tag (face m)) := by
  classical
  have h1 : litC tag m sign / 2 = 2 * m + tag.toNat := by
    cases tag <;> cases sign <;> simp [litC, Bool.toNat] <;> omega
  have h2 : (litC tag m sign % 2 = 1) ↔ sign = true := by
    cases tag <;> cases sign <;> simp [litC, Bool.toNat]
  have h3 : (2 * m + tag.toNat) / 2 = m := by
    cases tag; · simp [Bool.toNat]
    · simp [Bool.toNat]; omega
  have h4 : ((2 * m + tag.toNat) % 2 = 1) ↔ tag = true := by
    cases tag <;> simp [Bool.toNat]
  rw [Hits, coloring, h1, h3]
  cases tag <;> cases sign <;> simp_all [faceValue, family]

def pop10 (m : ℕ) : ℕ :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) +
  ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1) + ((m >>> 8) &&& 1) + ((m >>> 9) &&& 1)

theorem bit_and_one (m k : ℕ) : ((m >>> k) &&& 1) = if m.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  have : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  split_ifs <;> omega

theorem face_card (m : ℕ) : (face m).card = pop10 m := by
  rw [face, Finset.card_filter]
  have h0 : (m &&& 1) = if m.testBit 0 then 1 else 0 := by simpa using bit_and_one m 0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd, pop10, bit_and_one, h0]
  omega

theorem testBit_1023 (i : Labels) : (1023 : ℕ).testBit i.val = true := by
  fin_cases i <;> decide

theorem face_compl (s : ℕ) : face (1023 ^^^ s) = (face s)ᶜ := by
  ext i; simp [face, Nat.testBit_xor, testBit_1023]

theorem face_subset {u s : ℕ} (h : u &&& s = u) : face u ⊆ face s := by
  intro i hi
  simp only [face, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have := congrArg (fun x => x.testBit i.val) h
  rw [Nat.testBit_and, hi, Bool.true_and] at this; exact this

theorem face_sdiff {u a : ℕ} (h : u &&& a = u) : face (a ^^^ u) = face a \ face u := by
  ext i
  simp only [face, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Nat.testBit_xor]
  have := congrArg (fun x => x.testBit i.val) h
  rw [Nat.testBit_and] at this
  cases ha : a.testBit i.val <;> cases hu : u.testBit i.val <;> simp_all

theorem face_or_bit (u : ℕ) (i : Labels) : face (u ||| (1 <<< i.val)) = insert i (face u) := by
  ext j
  simp only [face, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, Fin.ext_iff]
  tauto

theorem face_xor_bit {s : ℕ} {i : Labels} (hi : s.testBit i.val = true) :
    face (s ^^^ (1 <<< i.val)) = face s \ {i} := by
  ext j
  simp only [face, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    Finset.mem_singleton, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
    Fin.ext_iff]
  by_cases he : i.val = j.val
  · rw [← he]; simp [hi]
  · simp [he, Ne.symm he]

def tailLitsGo (tag sign : Bool) (u w : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | i + 1, acc =>
    match w.testBit i with
    | true => tailLitsGo tag sign u w i (litC tag (u ||| (1 <<< i)) sign :: acc)
    | false => tailLitsGo tag sign u w i acc

def tailLits (tag sign : Bool) (u w : ℕ) : List ℕ := tailLitsGo tag sign u w 10 []

theorem mem_tailLitsGo {tag sign : Bool} {u w : ℕ} (k : ℕ) (acc : List ℕ) (x : ℕ) :
    (x ∈ acc ∨ ∃ i < k, w.testBit i = true ∧ x = litC tag (u ||| (1 <<< i)) sign) →
    x ∈ tailLitsGo tag sign u w k acc := by
  induction k generalizing acc with
  | zero =>
    rintro (h | ⟨i, hi, _⟩)
    · exact h
    · omega
  | succ k ih =>
    rintro (h | ⟨i, hi, hw, rfl⟩)
    · unfold tailLitsGo
      cases w.testBit k
      · exact ih _ (Or.inl h)
      · exact ih _ (Or.inl (List.mem_cons_of_mem _ h))
    · unfold tailLitsGo
      by_cases hk : i = k
      · subst hk; rw [hw]; exact ih _ (Or.inl List.mem_cons_self)
      · cases w.testBit k
        · exact ih _ (Or.inr ⟨i, by omega, hw, rfl⟩)
        · exact ih _ (Or.inr ⟨i, by omega, hw, rfl⟩)

theorem tail_ok {T Q : Family} {tag sign : Bool} {u w : ℕ} {i : Labels}
    (hw : w.testBit i.val = true)
    (hh : if sign then family T Q tag (insert i (face u)) else ¬family T Q tag (insert i (face u))) :
    Valid (coloring T Q) (tailLits tag sign u w) := by
  refine ⟨litC tag (u ||| (1 <<< i.val)) sign,
    mem_tailLitsGo 10 [] _ (Or.inr ⟨i.val, i.2, hw, rfl⟩), ?_⟩
  rw [hit_litC, face_or_bit]; exact hh

def ruleComp (sign : Bool) (x : ℕ) : List ℕ :=
  let s := x &&& 1023; let u := x >>> 10; let sc := 1023 ^^^ s
  match ((u &&& sc) == u) && (pop10 u == 3) with
  | true => [litC true s false, litC false u sign, litC false (sc ^^^ u) sign]
  | false => taut

def ruleThree (sign : Bool) (x : ℕ) : List ℕ :=
  let s := x &&& 1023; let u := (x >>> 10) &&& 1023; let j := x >>> 20
  let sc := 1023 ^^^ s; let d := sc ^^^ u
  match ((u &&& sc) == u) && (pop10 u == 2) && Nat.blt j 10 && d.testBit j && (pop10 s == 4) with
  | true => litC true s false :: tailLits false sign u (d ^^^ (1 <<< j))
  | false => taut

theorem ruleComp_sound {T Q : Family} (h : TenSystem T Q) (sign : Bool) (x : ℕ) :
    Valid (coloring T Q) (ruleComp sign x) := by
  classical
  unfold ruleComp; dsimp only
  set s := x &&& 1023; set u := x >>> 10
  cases hc : (((u &&& (1023 ^^^ s)) == u) && (pop10 u == 3))
  · exact taut_ok _
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hus, hu3⟩ := hc
    by_cases hs : Q (face s)
    · have hsc : face (1023 ^^^ s) = (face s)ᶜ := face_compl s
      have hsub : face u ⊆ (face s)ᶜ := hsc ▸ face_subset hus
      have hd : face ((1023 ^^^ s) ^^^ u) = (face s)ᶜ \ face u := by rw [← hsc]; exact face_sdiff hus
      have he := h.complementary _ _ hs hsub (by rw [face_card, hu3])
      cases sign
      · by_cases hu : T (face u)
        · exact ⟨litC false ((1023 ^^^ s) ^^^ u) false, by simp,
            by rw [hit_litC, hd]; simpa [family] using he.mp hu⟩
        · exact ⟨litC false u false, by simp, by simpa [hit_litC, family] using hu⟩
      · by_cases hu : T (face u)
        · exact ⟨litC false u true, by simp, by simpa [hit_litC, family] using hu⟩
        · exact ⟨litC false ((1023 ^^^ s) ^^^ u) true, by simp,
            by rw [hit_litC, hd]; simpa [family] using (not_iff_not.mpr he).mp hu⟩
    · exact ⟨litC true s false, by simp, by simpa [hit_litC, family] using hs⟩

theorem ruleThree_sound {T Q : Family} (h : TenSystem T Q) (sign : Bool) (x : ℕ) :
    Valid (coloring T Q) (ruleThree sign x) := by
  classical
  unfold ruleThree; dsimp only
  set s := x &&& 1023; set u := (x >>> 10) &&& 1023
  cases hc : ((((u &&& (1023 ^^^ s)) == u) && (pop10 u == 2)) && Nat.blt (x >>> 20) 10 &&
      ((1023 ^^^ s) ^^^ u).testBit (x >>> 20) && (pop10 s == 4))
  · exact taut_ok _
  · simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨hus, hu2⟩, hj⟩, hdj⟩, hs4⟩ := hc
    set j : Labels := ⟨x >>> 20, hj⟩
    by_cases hs : Q (face s)
    · have hsc : face (1023 ^^^ s) = (face s)ᶜ := face_compl s
      have hsub : face u ⊆ (face s)ᶜ := hsc ▸ face_subset hus
      have hcU : (face u).card = 2 := by rw [face_card, hu2]
      have hd : face ((1023 ^^^ s) ^^^ u) = (face s)ᶜ \ face u := by rw [← hsc]; exact face_sdiff hus
      have hr : face (((1023 ^^^ s) ^^^ u) ^^^ (1 <<< j.val)) = ((face s)ᶜ \ face u) \ {j} := by
        rw [← hd]; exact face_xor_bit hdj
      have hjmem : j ∈ (face s)ᶜ \ face u := by
        rw [← hd]; simp only [face, Finset.mem_filter, Finset.mem_univ, true_and]; exact hdj
      have hcD : ((face s)ᶜ \ face u).card = 4 := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_compl, h.tetra_card _ hs, hcU]; decide
      have hcR : (((face s)ᶜ \ face u) \ {j}).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hjmem), hcD, Finset.card_singleton]
      cases sign
      · obtain ⟨w, hw, ht⟩ := three_neg h _ _ _ hs hsub hcU Finset.sdiff_subset hcR
        rw [← hr] at hw
        have hwb : (((1023 ^^^ s) ^^^ u) ^^^ (1 <<< j.val)).testBit w.val = true := by
          simpa only [face, Finset.mem_filter, Finset.mem_univ, true_and] using hw
        obtain ⟨l, hl, hlt⟩ := tail_ok (T := T) (Q := Q) (tag := false) (sign := false) hwb ht
        exact ⟨l, List.mem_cons_of_mem _ hl, hlt⟩
      · obtain ⟨w, hw, ht⟩ := three_pos h _ _ _ hs hsub hcU Finset.sdiff_subset hcR
        rw [← hr] at hw
        have hwb : (((1023 ^^^ s) ^^^ u) ^^^ (1 <<< j.val)).testBit w.val = true := by
          simpa only [face, Finset.mem_filter, Finset.mem_univ, true_and] using hw
        obtain ⟨l, hl, hlt⟩ := tail_ok (T := T) (Q := Q) (tag := false) (sign := true) hwb ht
        exact ⟨l, List.mem_cons_of_mem _ hl, hlt⟩
    · exact ⟨_, List.mem_cons_self, by simpa [hit_litC, family] using hs⟩

def fastRule (k x : ℕ) : List ℕ :=
  match k with
  | 0 =>
    let s := x &&& 1023; let i := x >>> 10
    match Nat.blt i 10 && s.testBit i && (pop10 s == 4) with
    | true => [litC true s false, litC false (s ^^^ (1 <<< i)) true]
    | false => taut
  | 1 =>
    let s := x &&& 1023; let i := x >>> 10
    match Nat.blt i 10 && s.testBit i && (pop10 s == 4) with
    | true => litC true s false :: tailLits true true (s ^^^ (1 <<< i)) (1023 ^^^ s)
    | false => taut
  | 2 =>
    match pop10 x == 3 with
    | true => litC false x false :: tailLits true true x (1023 ^^^ x)
    | false => taut
  | 3 => ruleComp true x
  | 4 => ruleComp false x
  | 5 => ruleThree true x
  | _ => ruleThree false x

theorem fastRule_sound {T Q : Family} (h : TenSystem T Q) :
    ∀ k x, Valid (coloring T Q) (fastRule k x)
  | 0, x => by
    classical
    simp only [fastRule]; set s := x &&& 1023
    cases hc : (Nat.blt (x >>> 10) 10 && s.testBit (x >>> 10) && (pop10 s == 4))
    · exact taut_ok _
    · simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
      obtain ⟨⟨hi, hsi⟩, hs4⟩ := hc; set i : Labels := ⟨x >>> 10, hi⟩
      by_cases hs : Q (face s)
      · have hu : face (s ^^^ (1 <<< i.val)) = face s \ {i} := face_xor_bit hsi
        have him : i ∈ face s := by simp [face, i, hsi]
        have hcu : (face (s ^^^ (1 <<< i.val))).card = 3 := by
          rw [hu, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr him),
            face_card, hs4, Finset.card_singleton]
        have ht := h.down _ _ hs (hu ▸ Finset.sdiff_subset) hcu
        exact ⟨litC false (s ^^^ (1 <<< i.val)) true, by simp [i], by simpa [hit_litC, family] using ht⟩
      · exact ⟨litC true s false, by simp, by simpa [hit_litC, family] using hs⟩
  | 1, x => by
    classical
    simp only [fastRule]; set s := x &&& 1023
    cases hc : (Nat.blt (x >>> 10) 10 && s.testBit (x >>> 10) && (pop10 s == 4))
    · exact taut_ok _
    · simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
      obtain ⟨⟨hi, hsi⟩, hs4⟩ := hc; set i : Labels := ⟨x >>> 10, hi⟩
      by_cases hs : Q (face s)
      · have hu : face (s ^^^ (1 <<< i.val)) = face s \ {i} := face_xor_bit hsi
        have him : i ∈ face s := by simp [face, i, hsi]
        have hcu : (face (s ^^^ (1 <<< i.val))).card = 3 := by
          rw [hu, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr him),
            face_card, hs4, Finset.card_singleton]
        obtain ⟨S', hS', huS', hne⟩ := h.no_boundary _ _ hs (hu ▸ Finset.sdiff_subset) hcu
        obtain ⟨v, hv, rfl⟩ := tetra_extension huS' (h.tetra_card _ hS') hcu
        have hvs : v ∉ face s := by
          intro hvs; apply hne
          have hvi : v = i := by
            by_contra hvi; exact hv (hu ▸ Finset.mem_sdiff.mpr ⟨hvs, by simp [hvi]⟩)
          subst hvi; rw [hu]; ext y; simp [him]
        have hw : (1023 ^^^ s).testBit v.val = true := by
          have : v ∈ (face s)ᶜ := by simpa using hvs
          rw [← face_compl] at this; simpa [face] using this
        obtain ⟨l, hl, hlt⟩ := tail_ok (T := T) (Q := Q) (tag := true) (sign := true) hw hS'
        exact ⟨l, List.mem_cons_of_mem _ hl, hlt⟩
      · exact ⟨_, List.mem_cons_self, by simpa [hit_litC, family] using hs⟩
  | 2, x => by
    classical
    simp only [fastRule]
    cases hc : (pop10 x == 3)
    · exact taut_ok _
    · simp only [beq_iff_eq] at hc
      by_cases hu : T (face x)
      · have hcu : (face x).card = 3 := by rw [face_card, hc]
        obtain ⟨S, hS, huS⟩ := h.pure _ hu
        obtain ⟨v, hv, rfl⟩ := tetra_extension huS (h.tetra_card _ hS) hcu
        have hw : (1023 ^^^ x).testBit v.val = true := by
          have : v ∈ (face x)ᶜ := by simpa using hv
          rw [← face_compl] at this; simpa [face] using this
        obtain ⟨l, hl, hlt⟩ := tail_ok (T := T) (Q := Q) (tag := true) (sign := true) hw hS
        exact ⟨l, List.mem_cons_of_mem _ hl, hlt⟩
      · exact ⟨_, List.mem_cons_self, by simpa [hit_litC, family] using hu⟩
  | 3, x => ruleComp_sound h true x
  | 4, x => ruleComp_sound h false x
  | 5, x => ruleThree_sound h true x
  | _ + 6, x => ruleThree_sound h false x

inductive Store where
  | emp
  | lf (c : List ℕ)
  | nd (c0 c1 c2 c3 : Store)

def Store.get : ℕ → Store → ℕ → List ℕ
  | _, .emp, _ => taut
  | _, .lf c, _ => c
  | 0, .nd .., _ => taut
  | d + 1, .nd c0 c1 c2 c3, i =>
    let j := i >>> 2
    match i.testBit 0, i.testBit 1 with
    | false, false => c0.get d j
    | true, false => c1.get d j
    | false, true => c2.get d j
    | true, true => c3.get d j

def Store.set : ℕ → Store → ℕ → List ℕ → Store
  | 0, _, _, c => .lf c
  | d + 1, t, i, c =>
    let j := i >>> 2
    let (c0, c1, c2, c3) := match t with
      | .nd c0 c1 c2 c3 => (c0, c1, c2, c3)
      | _ => (.emp, .emp, .emp, .emp)
    match i.testBit 0, i.testBit 1 with
    | false, false => .nd (c0.set d j c) c1 c2 c3
    | true, false => .nd c0 (c1.set d j c) c2 c3
    | false, true => .nd c0 c1 (c2.set d j c) c3
    | true, true => .nd c0 c1 c2 (c3.set d j c)

def Store.AllValid (a : ℕ → Bool) : Store → Prop
  | .emp => True
  | .lf c => Valid a c
  | .nd c0 c1 c2 c3 => c0.AllValid a ∧ c1.AllValid a ∧ c2.AllValid a ∧ c3.AllValid a

theorem Store.get_valid {a : ℕ → Bool} : ∀ d (t : Store) i, t.AllValid a → Valid a (t.get d i)
  | 0, .emp, _, _ => taut_ok a
  | _ + 1, .emp, _, _ => taut_ok a
  | 0, .lf _, _, h => h
  | _ + 1, .lf _, _, h => h
  | 0, .nd .., _, _ => taut_ok a
  | d + 1, .nd c0 c1 c2 c3, i, ⟨h0, h1, h2, h3⟩ => by
    unfold Store.get; dsimp only
    cases i.testBit 0 <;> cases i.testBit 1
    · exact get_valid d c0 _ h0
    · exact get_valid d c2 _ h2
    · exact get_valid d c1 _ h1
    · exact get_valid d c3 _ h3

theorem Store.set_valid {a : ℕ → Bool} :
    ∀ d (t : Store) i c, t.AllValid a → Valid a c → (t.set d i c).AllValid a
  | 0, _, _, _, _, hc => hc
  | d + 1, t, i, c, ht, hc => by
    unfold Store.set; dsimp only
    have h4 : ∀ (x0 x1 x2 x3 : Store),
        x0.AllValid a → x1.AllValid a → x2.AllValid a → x3.AllValid a →
        (match i.testBit 0, i.testBit 1 with
        | false, false => Store.nd (x0.set d (i >>> 2) c) x1 x2 x3
        | true, false => .nd x0 (x1.set d (i >>> 2) c) x2 x3
        | false, true => .nd x0 x1 (x2.set d (i >>> 2) c) x3
        | true, true => .nd x0 x1 x2 (x3.set d (i >>> 2) c)).AllValid a := by
      intro x0 x1 x2 x3 h0 h1 h2 h3
      cases i.testBit 0 <;> cases i.testBit 1
      · exact ⟨set_valid d x0 _ c h0 hc, h1, h2, h3⟩
      · exact ⟨h0, h1, set_valid d x2 _ c h2 hc, h3⟩
      · exact ⟨h0, set_valid d x1 _ c h1 hc, h2, h3⟩
      · exact ⟨h0, h1, h2, set_valid d x3 _ c h3 hc⟩
    cases t with
    | nd c0 c1 c2 c3 => exact h4 c0 c1 c2 c3 ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
    | emp => exact h4 .emp .emp .emp .emp trivial trivial trivial trivial
    | lf _ => exact h4 .emp .emp .emp .emp trivial trivial trivial trivial

def loadWord (k bits mask : ℕ) : ℕ → ℕ → Store × ℕ → Store × ℕ
  | 0, _, st => st
  | f + 1, n, (t, idx) =>
    match n == 0 with
    | true => (t, idx)
    | false => loadWord k bits mask f (n >>> bits) (t.set 6 idx (fastRule k (n &&& mask)), idx + 1)

def loadSeeds (k bits : ℕ) (ns : List ℕ) (st : Store × ℕ) : Store × ℕ :=
  let mask := (1 <<< bits) - 1
  ns.foldl (fun s n => loadWord k bits mask 24 n s) st

structure StValid (a : ℕ → Bool) (st : Store × ℕ) : Prop where
  ok : st.1.AllValid a

theorem loadWord_valid {T Q : Family} (h : TenSystem T Q) (k bits mask : ℕ) :
    ∀ f n st, StValid (coloring T Q) st → StValid (coloring T Q) (loadWord k bits mask f n st)
  | 0, _, _, hs => hs
  | f + 1, n, (t, idx), hs => by
    unfold loadWord
    cases n == 0
    · exact loadWord_valid h k bits mask f _ _ ⟨Store.set_valid 6 t idx _ hs.ok (fastRule_sound h k _)⟩
    · exact hs

theorem loadSeeds_valid {T Q : Family} (h : TenSystem T Q) (k bits : ℕ) (ns : List ℕ) :
    ∀ st, StValid (coloring T Q) st → StValid (coloring T Q) (loadSeeds k bits ns st) := by
  unfold loadSeeds
  induction ns with
  | nil => intro st hs; exact hs
  | cons n ns ih =>
    intro st hs; exact ih _ (loadWord_valid h k bits _ 24 n st hs)

def loadAll : List (ℕ × ℕ × List ℕ) → Store × ℕ → Store × ℕ
  | [], st => st
  | (k, bits, ns) :: rest, st => loadAll rest (loadSeeds k bits ns st)

theorem loadAll_valid {T Q : Family} (h : TenSystem T Q) :
    ∀ ss st, StValid (coloring T Q) st → StValid (coloring T Q) (loadAll ss st)
  | [], _, hs => hs
  | (k, bits, ns) :: rest, st, hs =>
    loadAll_valid h rest _ (loadSeeds_valid h k bits ns st hs)

def decodeClause : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, c =>
    match c == 0 with
    | true => []
    | false => ((c &&& 4095) - 1) :: decodeClause f (c >>> 12)

def loadRupList (cs : List ℕ) (st : Store × ℕ) : Store × ℕ :=
  cs.foldl (fun (t, i) c => (t.set 5 i (decodeClause 25 c), i + 1)) st

def loadRups : List (List ℕ) → Store × ℕ → Store × ℕ
  | [], st => st
  | cs :: rest, st => loadRups rest (loadRupList cs st)

def scanClause (bad : ℕ) : List ℕ → ℕ → ℕ
  | [], found => found
  | u :: us, found =>
    match bad.testBit u with
    | true => scanClause bad us found
    | false =>
      match found == 0 with
      | true => scanClause bad us (u + 1)
      | false => 4096

theorem scanClause_ne_zero (bad : ℕ) : ∀ l f, f ≠ 0 → scanClause bad l f ≠ 0
  | [], _, hf0 => hf0
  | x :: xs, f, hf0 => by
    unfold scanClause
    cases bad.testBit x
    · dsimp only; cases f == 0
      · dsimp only; decide
      · exact scanClause_ne_zero bad xs (x + 1) (by omega)
    · exact scanClause_ne_zero bad xs f hf0

theorem scanClause_mono (bad : ℕ) : ∀ l f, f ≠ 0 → scanClause bad l f = f ∨ scanClause bad l f = 4096
  | [], _, _ => Or.inl rfl
  | x :: xs, f, hf0 => by
    unfold scanClause
    cases bad.testBit x
    · cases h2 : (f == 0)
      · exact Or.inr rfl
      · simp [hf0] at h2
    · exact scanClause_mono bad xs f hf0

theorem scanClause_hit_4096 {a : ℕ → Bool} {bad : ℕ}
    (hf : ∀ v, bad.testBit v = true → ¬ Hits a v) :
    ∀ l f, f ≠ 0 → Valid a l → scanClause bad l f = 4096
  | [], _, _, ⟨_, hm, _⟩ => absurd hm List.not_mem_nil
  | x :: xs, f, hf0, ⟨y, hy, hyh⟩ => by
    unfold scanClause
    cases hbx : bad.testBit x
    · have : (f == 0) = false := by simp [hf0]
      rw [this]
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hyh (hf y hbx)
      · exact scanClause_hit_4096 hf xs f hf0 ⟨y, hy, hyh⟩

theorem scanClause_zero_false {a : ℕ → Bool} {bad : ℕ}
    (hf : ∀ v, bad.testBit v = true → ¬ Hits a v) :
    ∀ c, Valid a c → scanClause bad c 0 ≠ 0
  | [], ⟨_, hm, _⟩ => absurd hm List.not_mem_nil
  | v :: vs, ⟨w, hw, hhit⟩ => by
    unfold scanClause
    cases hbv : bad.testBit v
    · exact scanClause_ne_zero bad vs (v + 1) (by omega)
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd hhit (hf w hbv)
      · exact scanClause_zero_false hf vs ⟨w, hw, hhit⟩

theorem scanClause_unit {a : ℕ → Bool} {bad : ℕ}
    (hf : ∀ v, bad.testBit v = true → ¬ Hits a v) :
    ∀ c u, Valid a c → scanClause bad c 0 = u + 1 → u + 1 < 4096 → Hits a u
  | [], _, ⟨_, hm, _⟩, _, _ => absurd hm List.not_mem_nil
  | v :: vs, u, ⟨w, hw, hhit⟩, he, hlt => by
    unfold scanClause at he
    cases hbv : bad.testBit v
    · rw [hbv] at he; simp only [beq_self_eq_true] at he
      rcases scanClause_mono bad vs (v + 1) (by omega) with hm | hm
      · have hvu : v = u := by omega
        subst hvu
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hhit
        · have := scanClause_hit_4096 hf vs (v + 1) (by omega) ⟨w, hw, hhit⟩; omega
      · omega
    · rw [hbv] at he; dsimp only at he
      rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd hhit (hf w hbv)
      · exact scanClause_unit hf vs u ⟨w, hw, hhit⟩ he hlt

def getClause (st rt : Store) (ridx idx : ℕ) : List ℕ :=
  match Nat.blt idx 3350 with
  | true => st.get 6 idx
  | false =>
    let k := idx - 3350
    match Nat.blt k ridx with
    | true => rt.get 5 k
    | false => taut

theorem getClause_valid {a : ℕ → Bool} {st rt : Store} {ridx : ℕ}
    (hst : st.AllValid a) (hrt : ∀ k < ridx, Valid a (rt.get 5 k)) (idx : ℕ) :
    Valid a (getClause st rt ridx idx) := by
  unfold getClause
  cases Nat.blt idx 3350
  · dsimp only
    cases hk : Nat.blt (idx - 3350) ridx
    · exact taut_ok a
    · exact hrt _ (Nat.blt_eq.mp hk)
  · exact st.get_valid 6 idx hst

def propWord (st rt : Store) (ridx : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, bad => some bad
  | f + 1, w, bad =>
    match w == 0 with
    | true => some bad
    | false =>
      let r := scanClause bad (getClause st rt ridx ((w &&& 4095) - 1)) 0
      match r == 0 with
      | true => none
      | false =>
        match Nat.blt r 4096 with
        | true => propWord st rt ridx f (w >>> 12) (bad ||| (1 <<< ((r - 1) ^^^ 1)))
        | false => some 0

theorem bad_or_bit {a : ℕ → Bool} {bad u : ℕ}
    (hf : ∀ v, bad.testBit v = true → ¬ Hits a v) (hu : ¬ Hits a u) :
    ∀ v, (bad ||| (1 <<< u)).testBit v = true → ¬ Hits a v := by
  intro v hv
  rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hv
  rcases hv with hb | rfl
  · exact hf v hb
  · exact hu

theorem propWord_sound {a : ℕ → Bool} {st rt : Store} {ridx : ℕ}
    (hst : st.AllValid a) (hrt : ∀ k < ridx, Valid a (rt.get 5 k)) :
    ∀ f w bad, (∀ v, bad.testBit v = true → ¬ Hits a v) →
      match propWord st rt ridx f w bad with
      | none => False
      | some bad' => bad' = 0 ∨ ∀ v, bad'.testBit v = true → ¬ Hits a v
  | 0, _, _, hf => Or.inr hf
  | f + 1, w, bad, hf => by
    unfold propWord; dsimp only
    cases w == 0
    · dsimp only
      set r := scanClause bad (getClause st rt ridx ((w &&& 4095) - 1)) 0
      cases hr0 : (r == 0)
      · dsimp only
        cases hrlt : Nat.blt r 4096
        · exact Or.inl rfl
        · have hrpos : r ≠ 0 := by simp_all
          have hlt : r < 4096 := Nat.blt_eq.mp hrlt
          have hhit : Hits a (r - 1) :=
            scanClause_unit hf _ (r - 1) (getClause_valid hst hrt ((w &&& 4095) - 1)) (by omega) (by omega)
          have hnf : ¬ Hits a ((r - 1) ^^^ 1) := fun hc => (flip_hits.mp hc) hhit
          exact propWord_sound hst hrt f (w >>> 12) _ (bad_or_bit hf hnf)
      · have h0 : r = 0 := beq_iff_eq.mp hr0
        exact scanClause_zero_false hf _ (getClause_valid hst hrt ((w &&& 4095) - 1)) h0
    · exact Or.inr hf

def markClause (bad : ℕ) : List ℕ → ℕ
  | [] => bad
  | u :: us => markClause (bad ||| (1 <<< u)) us

theorem markClause_sound {a : ℕ → Bool} :
    ∀ c bad, (∀ v, bad.testBit v = true → ¬ Hits a v) → ¬ Valid a c →
      ∀ v, (markClause bad c).testBit v = true → ¬ Hits a v
  | [], _bad, hf, _ => hf
  | u :: us, _bad, hf, hnv =>
    markClause_sound us _ (bad_or_bit hf (fun hu => hnv ⟨u, List.mem_cons_self, hu⟩))
      (fun ⟨w, hw, hwh⟩ => hnv ⟨w, List.mem_cons_of_mem _ hw, hwh⟩)

def consumeHints (st rt : Store) (ridx bad : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | h :: rest =>
    match propWord st rt ridx 16 (h >>> 1) bad with
    | none => match h.testBit 0 with | false => some rest | true => none
    | some bad' => match h.testBit 0 with | true => consumeHints st rt ridx bad' rest | false => none

theorem consumeHints_sound {a : ℕ → Bool} {st rt : Store} {ridx : ℕ}
    (hst : st.AllValid a) (hrt : ∀ k < ridx, Valid a (rt.get 5 k)) :
    ∀ hs bad rest, (∀ v, bad.testBit v = true → ¬ Hits a v) →
      consumeHints st rt ridx bad hs = some rest → False
  | [], _bad, _, _, h => by simp [consumeHints] at h
  | h :: hs, bad, rest, hf, he => by
    unfold consumeHints at he
    have hp := propWord_sound hst hrt 16 (h >>> 1) bad hf
    cases hpw : propWord st rt ridx 16 (h >>> 1) bad with
    | none => rw [hpw] at hp; exact hp
    | some bad' =>
      rw [hpw] at hp he; dsimp only at he
      cases hb : h.testBit 0
      · rw [hb] at he; cases he
      · rw [hb] at he; dsimp only at he
        rcases hp with rfl | hf'
        · exact consumeHints_sound hst hrt hs 0 rest (fun _ hv => by simp at hv) he
        · exact consumeHints_sound hst hrt hs bad' rest hf' he

inductive Res where
  | err
  | done
  | cont (ridx units : ℕ)
  deriving DecidableEq

def runBlock (st rt : Store) (ridx units : ℕ) : ℕ → List ℕ → Res
  | _, [] => .cont ridx units
  | 0, _ :: _ => .err
  | f + 1, tag :: rest =>
    match tag with
    | 0 =>
      match consumeHints st rt ridx units rest with
      | none => .err
      | some _ => .done
    | 1 =>
      let cl := rt.get 5 ridx
      let bad := markClause units cl
      match consumeHints st rt ridx bad rest with
      | none => .err
      | some rest' => runBlock st rt (ridx + 1) units f rest'
    | u + 2 =>
      let bad := units ||| (1 <<< u)
      match consumeHints st rt ridx bad rest with
      | none => .err
      | some rest' => runBlock st rt ridx (units ||| (1 <<< (u ^^^ 1))) f rest'

def Res.Ok (a : ℕ → Bool) (rt : Store) : Res → Prop
  | .err => True
  | .done => False
  | .cont ridx units => (∀ k < ridx, Valid a (rt.get 5 k)) ∧ ∀ v, units.testBit v = true → ¬ Hits a v

theorem runBlock_sound {a : ℕ → Bool} {st rt : Store} (hst : st.AllValid a) :
    ∀ f data ridx units, (∀ k < ridx, Valid a (rt.get 5 k)) →
      (∀ v, units.testBit v = true → ¬ Hits a v) →
      (runBlock st rt ridx units f data).Ok a rt
  | _, [], _, _, hrt, hu => by simp only [runBlock, Res.Ok]; exact ⟨hrt, hu⟩
  | 0, _ :: _, _, _, _, _ => by simp only [runBlock, Res.Ok]
  | f + 1, tag :: rest, ridx, units, hrt, hu => by
    unfold runBlock
    cases tag with
    | zero =>
      dsimp only
      cases hch : consumeHints st rt ridx units rest with
      | none => trivial
      | some rest' => exact consumeHints_sound hst hrt rest units rest' hu hch
    | succ t1 =>
      cases t1 with
      | zero =>
        dsimp only
        cases hch : consumeHints st rt ridx (markClause units (rt.get 5 ridx)) rest with
        | none => trivial
        | some rest' =>
          have hcl : Valid a (rt.get 5 ridx) := by
            by_contra hnv
            exact consumeHints_sound hst hrt rest _ rest' (markClause_sound _ units hu hnv) hch
          have hrt' : ∀ k < ridx + 1, Valid a (rt.get 5 k) := by
            intro k hk
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
            · exact hrt k hlt
            · exact hcl
          exact runBlock_sound hst f rest' (ridx + 1) units hrt' hu
      | succ u =>
        dsimp only
        cases hch : consumeHints st rt ridx (units ||| (1 <<< u)) rest with
        | none => trivial
        | some rest' =>
          have hhu : Hits a u := by
            by_contra hnu
            exact consumeHints_sound hst hrt rest _ rest' (bad_or_bit hu hnu) hch
          have hnf : ¬ Hits a (u ^^^ 1) := fun hc => (flip_hits.mp hc) hhu
          exact runBlock_sound hst f rest' ridx _ hrt (bad_or_bit hu hnf)

def runChunk (st rt : Store) (ridx units : ℕ) : List (List ℕ) → Res
  | [] => .cont ridx units
  | b :: bs =>
    match runBlock st rt ridx units 50 b with
    | .err => .err
    | .done => .done
    | .cont ridx' units' => runChunk st rt ridx' units' bs

theorem runChunk_sound {a : ℕ → Bool} {st : Store × ℕ} {rt : Store} (hst : StValid a st) :
    ∀ bs ridx units, (∀ k < ridx, Valid a (rt.get 5 k)) →
      (∀ v, units.testBit v = true → ¬ Hits a v) →
      (runChunk st.1 rt ridx units bs).Ok a rt
  | [], _, _, hrt, hu => ⟨hrt, hu⟩
  | b :: bs, ridx, units, hrt, hu => by
    unfold runChunk
    have hok := runBlock_sound hst.ok 50 b ridx units hrt hu
    cases hr : runBlock st.1 rt ridx units 50 b with
    | err => trivial
    | done => rw [hr] at hok; exact hok
    | cont ridx' units' =>
      rw [hr] at hok
      exact runChunk_sound hst bs ridx' units' hok.1 hok.2

theorem chain3 {a : ℕ → Bool} {st : Store × ℕ} {rt : Store} (hst : StValid a st)
    (b0 b1 b2 : List (List ℕ)) (r1 r2 u0 u1 u2 : ℕ)
    (hu0 : ∀ v, u0.testBit v = true → ¬ Hits a v)
    (h0 : runChunk st.1 rt 0 u0 b0 = .cont r1 u1)
    (h1 : runChunk st.1 rt r1 u1 b1 = .cont r2 u2)
    (h2 : runChunk st.1 rt r2 u2 b2 = .done) : False := by
  have hok0 := runChunk_sound hst (rt := rt) b0 0 u0 (fun _ hk => False.elim (Nat.not_lt_zero _ hk)) hu0
  rw [h0] at hok0
  have hok1 := runChunk_sound hst (rt := rt) b1 r1 u1 hok0.1 hok0.2
  rw [h1] at hok1
  have hok2 := runChunk_sound hst (rt := rt) b2 r2 u2 hok1.1 hok1.2
  rw [h2] at hok2
  exact hok2

noncomputable def s0_0 : List ℕ := [
  0x414cc4b211e623848dca3618d03330ac827724d853306c817203cc0f,0x50d4c1d105c40f382ca079c0d523444cd0b528d093322c887850d463,0x4254c8d991614573154654154c4d989612540d4c2d98561157255855,0x7325469112e129726441b4854e0d181e70576155254454d0d86154a5,
  0x30e44337a25219283460b9c25d896525529446668986258c952a6149,0x34a61617a44e1928555319a458d13264895124dcd151c613172c5871,0x8e05ac14a44e8956863415984a4555850d133263217a867216585131,0x729986630b80279859c9661594363078017003df816d057214c44f09,
  0x34381079a198c6529909632380879919cc651990563138047989a126,0x84a9caa61a882e9869c9a616881e006de86691921638382079c19946,0x283820b9c2994a54aa68a632888e992a14a732946a416884e012e62a,0x3268093994a1527349472316a13272c987230ea30a7a29a4a58a921a,
  0x34a812386898e232aa16241c8c6a8c49e926948e1a54ca69263494b2,0x392824355891529b0a1c253890d28c89ea26988e2a289a7227689962,0x617001d6d097224c48f0a2c19ac25a892923a299c25688d8a7b09252,0x54b050e9a318cc427048e0235ccc51b105c113804d98b212c9871c9c,
  0x6950e1c08566946352154735213461d00358c3162c487060e083670c,0x3a302858d10e4c091515453923249c9196434b012573910740195e94,0x54e269863614b89961cd851e085c84e1cb861e1f846d117246b11294,0x8ca062a9ca1da865a113804a58e873a107811aa3187a61a58186a718,
  0x1c2a3885aa12981a299c87b21258192a748772115805266c843600c9,0x25505520544cd823504d20344d3814c813132e08b402c5f885ca1318,0x23904e20384f180c44e982a506920a44d9826501913960a540944d58,0x3ca0b241c883213aa0aa41a88da816881a139a0d6825905620584ce8,
  0x3e20b841e083813d207423b206c20b04dc827101c1
]
noncomputable def s1_0 : List ℕ := [
  0x425448731366256194c1d103de83484cc8b990d053312d853203cc0f,0x4166129986481d8c15e8538346079c15d856515525445450763154a5,0x215445384c5cb17a25a494864a0d54a5119243668986258c92236649,0x24945239a858e142c5ce19c45d9165455319a46191634615151c4c59,
  0x36249857b06741454454343448c5130e32148c6721768596144c4d29,0x4858e0e081e686991a1465199056011cc2e615800f6d056a14a459c1,0x58a921a082d52a223808b732804b84a802b986985a207a3067a19626,0x48e6a286890b222980a3998a162018d4b2994a13272ca30a7a29a4a,
  0xa0e782670a34259892529d081439b094e24349232088dda244c8926,0x7a31a4c487152c993044e61b103c727185c50f13120c0e3826b09292,0x9d111549b123247a906269c9196444d266485927149a518d47350c5c,0x7a61a58287061a6562198636009999621587361478217045a10e9314,
  0x9b221c853a10d88ca123808a672876a196844e092c14a812999a1ce8,0x8e21ac85aa12982a319c856a23487b2166849602499d21dc855a1158,0x8c4d3824d053204c4cb812c8c7821d047201c5f886d217284c6070a,0xc44e982a506920a44e5829506520944954154815133608d413480d1,
  0x2c907220c846a236a09a416881a139a026135a0964158816133a0b14,0x3e20b841e08f482d107420d04ac41b082c13720f28
]
noncomputable def s2_0 : List ℕ := [
  0x30521284614449114431825092244906605414850941580c43,0x28862848520ca0a2284a0a81a819062184609816c058190541,0x312244906485114250548310c1302c07302a09829094288922,0x2c070c228862248520c88a1282a0688611826058c128491144,
  0x380d02c070320a81a09816038310a4250540d08c130
]
noncomputable def s3_0 : List ℕ := [
  0xc400fa400f6400f9400f5400f3400f8c00f4c00f2c00f1c00f,0x26107920874a087860874a04726047a202726027320174a017,0x8504b4504b2504b0d04b6102b3101b322074a2072620716207,0x130930b093230533120b2920b1920b4520b1520b4908b4904b,
  0x728313183831430b143070c313123830a3830634306383113,0x9088d4888d1488d4884d2484d0c84da082d5082da081d8881d,0x30a0d48a0d18a0d44a0d24a0d14a0d8890d2890d8490d1490d,0x4286528a1522a150aa15829154889518895828958285550a0d,
  0x1183922b0512a8582985829450a945828c542a258292582865,0x21919119190991948899818991189909899218594183921839,0x5929818a9418a941869218690586941a1921a1911a1909a19,0x5949818c9098c9058c941a2911a2905a29819292192911929,
  0x11b0911a8909a8905a890998941a4921a4909a4905a4909949,0x818d1418d190931829312293181931c0871a087128b0918b09,0x12a910aa9111a918299148a5121a5188951488d1828d10a8d1,0x149a1829a141a612496182961069612196111b1148a9142a91,
  0x48ac105ac124b2122b2112b2121b2111b2105b2114aa111aa1,0xc44ec042e1442e9041e5041e4841e1841e24b4109b4105b41,0xc60e8850e1850e0c50e9048e5048e0c48e4844e2844e2444e,0x22616825162251622456224366060e3060e4860e2460e1460e,
  0xa58622646064c6506262462642626144a6424a6064a622466,0x1151a8149a1149a0949a2143a1870624706227061268606686,0x1152a414aa114aa054aa4861a4161a2161a1161a0961a2151a,0x554a844ca814ca054ca3062a4462a4162a2162a1162a0562a,
  0x568a1158a0958a0558a2864a4464a2164a0964a0564a8154a,0x1470a0c70a2170a1170a0970a0570a1868a4168a1168a0968a,0x484d23053282532a04728247242472214722870a1870a2470a,0x54e230712486921269241692116920969209592a055228552,
  0x145a2825a24266241662845622456282562444e2064e2814e2,0x5742486c2066c2845c20c5c2065c230722247221472205722,0x10d1c08d1c10c9c08c9c20c5c80c3c20c3c0a7422174209742,0x80d2c20d2c10d2c04d2c10cac04cac20c6c10e1c08e1c80d1c
]
noncomputable def s3_1 : List ℕ := [
  0x10e8c04e8c08d4c04d4c844cc0c4cc80ccc08ccc40e2c04e2c,0x80cd408cd430534124b460474424742470c0c70c20f0c10f0c,0x1269410e9448654285540a55408d54484d4824d4424d40a4d4,0x4f24426a4145a4825a42466440e642456480d64444e448694,
  0xa047841478214780a78410f8424744486c40c5c42472414724,0x4865821658a055821558484d8094d830638a0538114b8c0478,0x10f1850698486984169840e9810e9808e98905981159860658,0x845682456881568c04e8844e8054e804ce8307182871811718,
  0x4f28446a8416a8905a8145a8815a8055a880da804da8a0568,0x885c8845c8055c804dc8307282472814728217281172820f28,0xc7480574808f48486c8446c80c6c8416c8056c840ec808ec8,0x18788147880c7880978810f8808f8804f882874824748
]
noncomputable def s4_0 : List ℕ := [
  0xc400fa400f6400f9400f5400f3400f8c00f4c00f2c00f1c00f,0x4a0478602746027260279201752017320178a0174a0171a017,0x161074a0871a0878608746087160870e087c2047a20478a047,0x62207322074a2072a20726207162070e207321078a10786107,
  0x1508b0d08bc104b8904b4904b0d04b4502b9101b3101b8901b,0x3120b2920b1920b4520b1520b0d20b1910b0d10bc108b9108b,0x910a3150a34506349213192131311383093a1053130335120b,0xd143850c30d0c315223a112315123831232312313123c10a3,
  0x8881d4881d1881d253030d303432831518349243252430d243,0x8884d8484d2484d0c84dc082d5082d4482d1482da081d3081d,0xc90dc088d9088d5088d1888d8488d1488d0c88dc084da084d,0x60a0d50a0d48a0d18a0d24a0d0ca0d3090d8890d2890d1490d,
  0x12a150aa15829151291582895428950a895c08558285512835,0x44a2542a2512a2506a25309258492582925148a58286518a15,0x48a4524a450ca4506a458894582945c08c5488c5828c5068c5,0x48a1909a1921919488991189948859218590cb0512b0514a85,
  0x2192911929c08a9508a9058a9a086944869218690586930a19,0x5a49a094921949488c9818c9058c960a2924a291492981929,0x5b0948a8914a8909a8988989119890598948a4924a4921a49,0x98d1038d103a31a093103931038b10387118b0924b0911b09,
  0xa9910399148a5122a510995103951c08d1888d1488d1818d1,0x3961038e122b1112b110ab1103b1148a9112a9103a9182991,0x69a1119a1039a144a6103a61a096124961069618196105961,0x30b2114b2122b2106b2121b2111b2103b2142aa103aa1149a1,
  0x3041e4841e1841e14b8105b8103b8103b4142ac105ac1829c1,0x8844e4844e8444e2444e0c44ea042e8442e1442e6041e9041e,0x1850e2450e1450e0c50ec048e4848e4448e1448e0c48ea044e,0x12496824566060e5060e3060e4860e1860e2460e1460e9050e,
  0x426263052614526c04a6504a6a046630616486162261682496,0xa686185864864624646226460a6460c546824c63062624626,0x8149a2845a8145a2145a24706227060a706486861468642686,0x2446a4146a2146a0546a4861a2161a1161a0961a0951a5049a
]
noncomputable def s4_1 : List ℕ := [
  0x1162a2452a2152a1152a0552ac04aa504aa144aa054aaa046a,0x4464a2164a0964a0564ac04ca884ca484ca814ca054ca2162a,0x1170a0970a0570a4868a1868a4168a1168a0968a0568a2864a,0x504b2034b2c047221472034723070a2870a1870a0c70a2170a,
  0x8155203552484d2824d2814d2414d2094d2034d20363281532,0xa692416921169209692036921859203592486524165228552,0x55a2036622456282562065628156203562034e24869242692,0x572203722506a2426a2066a2116a2036a2145a2065a2115a2,
  0x3742486c2426c2036c2307222472214722127222172211722,0x9049c4845c2845c20c5c08c5c20c3c1178203782247420a742,0x80d2c04d2c2446c20c6c04c6c6061c4861c20e1c10e1c20d1c,0x2464c2454c0c54c08d4cc04cc884cc484cc08ccc04ccc2452c,
  0x80cd402cd402e34c04748247402c741870c4868c1468c4864c,0x1269402e94486542265402e548855428554824d4424d40a4d4,0x2f24825a480da402e642456480d6404d6402d6402ce448694,0x247440674402f4404ec402ec43072424724147241272410f24,
  0x1e383053880d3820d3810d3801d38604782147801c7812784,0x965801e582855821558484d8814d8094d880cd801cd811638,0x1f18506984869818698416981169810e9801e984865841658,0x8156880d6801d68c04e801ce83071821718117180971820f18,
  0x1f2801ea8145a8815a8055a880da801da801e688456824568,0x815c801dc830728247281472821728117280572810f2804f28,0x20f4801f48486c80c6c8416c8056c840ec804ec801ec8885c8,0x18788117880578810f8804f8801f88287480c748
]
noncomputable def s5_0 : List ℕ := [
  0x51400f71400f81400f91400f60c00f70c00f80c00f90c00f,0x54400f64400f74400f94400f52400f62400f82400f92400f,0x82800f92800f41800f71800f58400f68400f78400f88400f,0x83000f93000f68800f88800f44800f64800f74800f94800f,
  0x79000f89000f45000f55000f75000f95000f43000f53000f,0x4a000f5a000f8a000f46000f56000f66000f49000f59000f,0x8300276220279300177480179180174c000f5c000f7c000f,0x64808b56004b82402b448207812207530107748047542047,
  0x23011325009324809364809324209358205388205352410b,0x4a01233901232241232141239141234221239111232500a3,0x6a001d70881d2283032502832482433281432480c330c0c3,0x82420d81420d52410d91410d55008d4a004d82402d81402d,
  0x90a09596005594805558205588205593003546020d52420d,0x8302153482159301159281151c00955c00956c0095948095,0x1141259141253209259109254c00a56c00a5550215330215,0x1482453482454482454c00c55c00c54820c5814225810a25,
  0x428305314305510b05150285448285814285914185460245,0x9111298018a92302197482191182192182191c0059128305,0x5019892482491281492480c910c0c9224129924129481129,0x2029313019311900b16820b188207111830920c309448289,
  0x8820d190a0d15808d18808d1390131682131782131912131,0x310a9119019158219122825170a2515821512480d15820d1,0x8820e1521311609311148291248291512291812291210a91,0x421161705161905161480961780961904961202961301961,
  0x6809a12029a18052613a0161224161782161706161381161,0x710b21301b213901a12841a16821a14121a19121a14809a1,0x114321214321422321412321421321711321605321620b21,0x81041e202b411482c15061c1130321230321124321224321,
  0x44808e94808e41808e54408e81408e82402e5c001e74801e,0x52420e82420e71420e81420e52410e51410e71410e70c10e,0x500a64500a68140a664821605009634809644820e74820e,0x5821463440c630c0c69420c6830226824226814226390126
]
noncomputable def s5_1 : List ℕ := [
  0x602706514286814286390186514186742246520646820646,0x80161a24809a24805a91043a530306524306514306402706,0x22406a82046a04821a24821a51121a81121a50161a70161a,0x8412a28412a22412a21412a71412a71112a8810aa9104aa,
  0xc0ca5050ca8050ca9044ca64422a74422a09012a23012a,0x40170a04828a24828a41828a81828a64428a58118a82824a,0x1430a20c30a60c30a70c30a52130a51130a70930a60870a,0x2301323301327811323211329211323111322500b201830a,
  0x2281522480d23480d25820d25810d28810d22a0132030132,0x21831231831224829234829221829251129281129270a252,0x2241623241627061629061624811627811624211623014e2,0x2107220502a22502a28052a23811a24111a23015a2805262,
  0x30322230322224322324322012322412322605322003322,0x482c22482c200c2c230c2c23046c28046c29045c23015c2,0x40878260878240a34270a342506342706342505342704742,0x14821c510a1c800e1c900d1c14809c14805c74805c505382,
  0x18412c12412c11412c900d2c12406c82406c15021c04821c,0x13022c43022c11422c800e2c09012c19012c79012c13012c,0x70854c90854c0480cc4480cc1440cc5048cc8048cc9044cc,0x82207478047443030c11430c04828c18818c80864c52414c,
  0x808d45808d48808d41024d47105348804b4160074360074,0x5221540480d41480d43480d45820d48820d480a0d490a0d4,0x14829434829411829451229458059434825402825470a254,0x1442a46821a44809a40029a44105a4124164782164780964,
  0x130324124324324324012324412324712324002b24110724,0x301389211387809388104b82208781482c43482c4030324,0x480d81480d82480d80808d85808d85804d88804d81014d8,0x8106985105982482581016581281589211580c00d82c00d8,
  0x200f18148298248298218298540a98001a98240698510698,0x7811684809689045681c00e8118318218318510b18001b18,0x1141a82141a84809a81015a8184168024168224168481168,0x124328224328411328711328001b28101728200f280141a8
]
noncomputable def s5_2 : List ℕ := [
  0x540ac8001ac82406c80881c81881c800c1c810c1c89089c8,0x4093481482c82482c800c2c810c2c820c2c85052c8440ac8,0x20c388111388409388504b88104788204788604788200f88,0x8106b09105b08206709205709404f001838811838810c388,
  0x7047608046e09045e06087907087508086d09085d0710730,0x5047c06047a0
]
noncomputable def s6_0 : List ℕ := [
  0x62400f82400f51400f71400f81400f91400f80c00f90c00f,0x58400f78400f88400f54400f64400f74400f94400f52400f,0x88800f44800f64800f74800f94800f41800f71800f81800f,0x55000f95000f43000f53000f83000f93000f48800f78800f,
  0x8a000f46000f56000f96000f49000f59000f79000f89000f,0x82201791201770a0174c000f5c000f6c000f7c000f5a000f,0x7060473c00278a0027824027782027812027706027582017,0x78210751210770a10770610794808768408764408770a047,
  0x42820780c20752220770a20770620743010752410790c107,0x91808b90908b49002b68402b74801b91101b430207648207,0x80920b80520b91410b90910b90510b44808b64808b81808b,0x2c005374805378105339003364420b74420b60920b70920b,
  0x2181133181132c0093250093648093818093682093681093,0x2221236811233810a37c0063206063709213330113328113,0x230123930123284123224123324123314123914123682123,0x28414390c1432061432480c33480c34810c3230223290123,
  0x34828380c28320628334128320618324824380c243206243,0x7c002d8a002d82402d81402d7c001d74801d514303705303,0x51410d62090d90490d44808d68408d48088d94088d82084d,0x44820d74820d740a0d420a0d804a0d5a010d59010d52410d,
  0x8028957c0055780855702855160035890035150035812035,0x9181155029156c009534809591809568209510a095680895,0x608a15808a15590115530115688115788115128115118115,0x7c0065884065350215530215148215748215818215112215,
  0x4121256809257049257029256840a51060a58108a58028a5,0x824225814225124125324125314125914125122125622125,0x58414552414570c1455c00c51480c55840c54808c5130225,0x50498550298514824532424552424510a2455a0145488145,
  0x31428551428580c285802a8568418551418590c185510985,0x2c00396a003952430531430551430570c305148285448285,0x6480998180992c0059288059748059948059781059780859,0x1281191181199111196089192c0099190099290099248099
]
noncomputable def s6_1 : List ℕ := [
  0x184069160219648219811219220a196a0119130119230119,0x2841296241291141292141299141297019292840a98110a9,0x9480c92840c94810c94808c98142292a0129190129230129,0x28418990c18951118990918990898980c24952414990c149,
  0x60c30970c309609309709309214289514289814289808a89,0x70287180287180187122830921830921430951430920c309,0x6028b18028b18018b1381071781071821071703071780871,0x6809319209316029317029316019317019316820b18030b1,
  0x5018d18018d1660231802a31682131181131921131311131,0x7019519019519480d15030d18030d13808d15028d18028d1,0x381151781151780951220951208951502951702951501951,0x590191918191682191503191502991602991501991748251,
  0x602b11702b11648291311291210a91502a91802a91801a91,0x4810e14808e14028e18028e18018e1718311311311502b11,0x403161703161903161704961402961702961902961401961,0x924161482161206161706161181161421161105161305161,
  0x6809a14029a16029a14019a16019a1460261824261802a61,0x6841a19141a12821a16821a13111a11051a14031a16031a1,0x220b21310b21402b21702b21401b21601b21701b21802aa1,0x5029c14019c15019c1122321222321622321711321403321,
  0x206341705341402b41401b414482c14811c19051c14809c1,0x78042e78801e74801e92801e105381402b8152434170c341,0x94808e58048e94048e8a002e68402e88402e62402e82402e,0x58410e52410e91050e4c008e59008e89008e48808e44808e,
  0x52420e82420e81420e74060e81060e50460e80460e5a010e,0x301165301160881160c005674805678045683003664820e,0x8044a63a0066384066882066006066880466048216748216,0xa01263a01260301260841260241269241266805268140a6,
  0x61465805463480c64480c64804c6350226824226820626,0x3406865141860061863482463242460062463a0146384146,0x524306314306514306520706348286448286314286006286,0x4805a74805a2c003a89003a25003a75003a030306318306
]
noncomputable def s6_2 : List ℕ := [
  0x55009a04809a24809a64809a94809a68049a2c005a28805a,0x82406a78046a88046a50161a70161a80161a59011a0c009a,0x90452a8140aa9404aa8044aa8014aa2a006a28406a22406a,0x62412a92412a01412a21412a71412a91412a68052a78052a,
  0x74062a80462a70162a0a012a2a012a29012a23012a22412a,0x58054a2c00ca0480ca2480ca4480ca9480ca5804ca24422a,0x928a51418a90c18a58058a54424a2a014a22414a52414a,0x930a60930a70930a40170a50170a60170a21428a01128a,
  0x90247221430a51430a00c30a20c30a70c30a42130a52130a,0x6c00b28820b26014b28014b28a0072282072703072880472,0x282132782132681132903132680532602532702532901532,0x9024d29014d2830232821232811232602632801632082132,
  0x5821527031525805527015529015529480d25030d28030d2,0x5017126482928032922106926026925026528016525a0152,0x8014e2530312321312521312311312511312320712708712,0x7821624031627031629015624c00e28840e20820e28804e2,
  0x6805a29025a26015a2824262402662801662924162282162,0x4027227027224017228142a28032a26811a29031a23805a2,0x4482c23406c25841c20821c25805c2403322703322304722,0x16003c514382005382403382524342305342501742701742,
  0x8811c0c009c14809c64809c68049c0c005c08805c74805c,0x12406c82406c08086c13021c14821c020a1c11061c03011c,0x11412c71412c91412c91092c41052c0840ac1a006c18406c,0x19012c03012c13012c08412c12412c62412c92412c01412c,
  0x9048cc15022c12422c01422c81422c010a2c11062c0a012c,0x92054c90454c0c00cc1c00cc1480cc4480cc0840cc8048cc,0x82064c10464c1a014c12414c52414c90894c90494c18054c,0x90c18c90898c14824c14424c12424c10c24c808a4c804a4c,
  0x51430c00c30c010b0c11070c14828c808a8c11068c08418c,0x70287480287488047490247402830c11830c12430c01430c,0x6026346029347029346025347025346028b48028b48024b4,0x8028d45024d48024d49024d4500cd4800cd4830234802a34
]
noncomputable def s6_3 : List ℕ := [
  0x702954708554900d549480d40808d43808d43088d45028d4,0x828254702a54502654700e54928154020954008954502954,0x648294310a94602694500e94800e94502994602994502594,0x4025647025644028e48028e4530314502b14308714600f14,
  0x4025a49025a4802a64402664924164380964402964480564,0x402b24702b24304724402724600f248142a4802aa46029a4,0x308b44402b44400f44500f4490c1c44029c45029c4430324,0x901878901478514384106384402b8452434470c344006344,
  0x700d388018b86804b88014b89014b8081078280878801878,0x801638800e386a0138280938601938701938901938901538,0x9084d88014d89014d8830238601a38701a38801a38601638,0x901958901558700d589480d85018d88018d81404d81084d8,
  0x748258701a585016588016585a0158081158501958701958,0x140698240698500e98908998501998680598501598901598,0x111318701b18120718501718500f18808a98501a98801a98,0x701568901568700d68900d688840e88018e8530318121318,
  0x924168181168121168280968401968701968180568401568,0x2805a86015a8900da8824268821268401a68401668784168,0x809a80049a82049a89049a84019a86019a89019a81805a8,0x600f28700f288142a88052a8401aa84016a88016a89141a8,
  0x601b28701b28120728220728104728204728401728701728,0x9089c84019c85019c89019c8430328624328105328401b28,0x401ac8501ac8801ac84016c8400ec8500ec85841c81811c8,0x401748501748500f484482c880c2c80052c8808ac8504ac8,
  0x504788401788500f88600f88524348521348704b48401b48,0x514388011388511388109388505388204b88401b88501b88,0x800e70902570901570900d709024f09014f0900cf0418388,0x8026b08016b0800eb09025b09015b0900db0802670801670,
  0x8016d0800ed09025d09015d0900dd0702730701730700f30,0x900de0602790601790600f90702750701750700f508026d0,0x702760701760700f608026e08016e0800ee09025e09015e0,0x5027c05017c0500fc06027a06017a0600fa0
]
noncomputable def rc0 : List ℕ := [
  0x17415c1d4151158954554,0x1d415115c1582852891742a1,0x4de23d23,0xe23192d24c34c64ca4382,0xc92cc1cc0dc0d08cc0ec,0xe011c21890d08901510560dcc8c341072d018acc27,0xc52c81c80d80d08c80e8,0xe2319210e0d0890151d2420e474874c64c82,
  0x4de2320e0c6ca4,0x4de2320e0c6,0xc605a1c21190c90d114504d18509a10e116ca45a40952c113c43b,0xd00780c605aa21e011c20c914520d18515159410e1165a42c127417483b,0x780c60c904d14a13808e333,0xc620d08e245533,0xc611920d1b413808eca4c9415133417413b,0xd00c6e2304d1742c1,
  0xd00c6e2304d174,0xd02c80c6e2304d,0xe231190d111619114920dc54d02c282b4c82,0xc6e2305514918ac64d24c28c81c2cca4,0xe80c6e2304e20d2c1,0xe80c6e2304e20d,0xe230c90d119105508d18a152c34ca4d01c2c0b2d24,0xc6e232c2,
  0xc909a13811614508d07c18517423c1b4c63,0xc6e23,0x2c82c12d42cc,0x51031091013012019010d,0x120261292130310510910c63,0xc6d02c2bca41c2,0xc6d02c2bca4,0x2c1e020d2c2b,
  0x1d41c11cc1c8,0x1c11d4c33,0xe24c340e1d24c2cc28420820b01220ca3,0xe020d21c82c1,0xe02c341cb1e3238220ca4c64c2cc82,0xe02c341cb1e3d01ca4c64c2c,0xe020d21c8ca4c64,0xe020d21c8ca4,
  0xe020d21c8,0xd01d24d14d08,0x34834134c354,0xa2ca21b24a34e24a28aa4,0xd8060158055858458258,0xd0256485728954c077702,0x56485728954c077701541,0x29028938c2ac68ca8c29c,
  0xd0252285754c077,0x8572ab,0x52285729c290,0x52285728fa8b,0x5222cb541096701,0x52285729c096,0x52285729c,0x54856454154c,
  0x522857d02,0x505528548708518d08588,0x522857,0x23c32c2ac26ca2c22962c,0xec4ac0bc0a98ac2ac1ac,0xa64a4ca41a48,0x52c5a4534521724528d24,0xa82a47533,
  0xa88a94aa4a81,0x8d4891a94898c948b4994,0xc94ca4c88c81,0x11915c51c12013c31c91c,0x708610e08605648688628,0x610708605648688e08,0x99498c981988,0xe0119c99498c98183b190588198581,
  0x38838c381394,0x89c83c85ca1cc1c81991c,0xa2cc2c8298ac86c83c92c,0x8aba2b981e01,0x8aba2b981,0x8aba2b,0x8ab54864882f6415424c1,0x8ab54864882f641542,
  0x8ab54835471464882f641,0xc48c64c41c4c,0xa982f6421154c2,0x8ab54864882f642541,0x83c829c2c86c92c8ab,0x83ca2b186c47,0xc41186c48192,0xa2182538238c1861901acc63,
  0xa09a2180d825c411861a8190c481ac,0x83c829a2b82fc41,0x82f5881c81851901a8192,0x5484d44c855480dc4218f,0xa2b82f5484c8c483814584c2,0x4d44c84c14cc,0xc2c82983c86c92c8ac,0x829c2c83c86c92c,
  0x92ba2b4c2,0x92ba2b096,0x82992ba2b,0x2c8688298394a229881a88984980d88b4a0a89c2a81b41901d459419c2905881c88d4c94542,0x92b2c84c84d468882f4c1,0x92b82f541832286,0x458445648c484c8450468,0x4c8648b01311458445381,
  0x92b2d42c84c864882fb01311541,0x92b2d42c84c84d468864882f,0x92b8ab2914c2,0x92b4c84d48ab4c1,0x82983cc2c86c,0x86b92b2984986184c2,0x82986b92b,0x83cc2c86b58868892c4c1498581,
  0x86b3943884c1582682,0x588688498c884854904a8,0x83cc2c86b92c6818ac312151,0xa413121524a7,0x83cc2c86b58868892c498a41681c888ac485,0x83cc2c86b58839438868892c4c1498,0x82986b497,0x86b3946947143887086884c212a14a30a,
  0x6946886816a4,0xa18918815838858820898,0x86ba189186a38158388ab056,0xa189186a381586b8388ab,0x83cc2c86b69468892c4c2a1814a309681,0x86b309115a64216609289,0xc2c86b394714388708309115342a64216d242c1ca4815289,0x4c2682ca4917,
  0x94194c948954,0x86b39438894c68228a,0x83cc2c86b39469471438870868892c4c212a14a,0xc2c86b7147084e4b01149682c81a64216198518289309,0x39471438870834230a,0x498518438618415c18458,0x829c2c86b4c2149682,0x83c829c2c12a,
  0x829c2c86b4c22d42c8654648298618149,0x83cc2c86b69468892c4c212914a681,0x83c829c2c,0xc2b3943883543481d41c814a,0xc2b149c81215,0x83c829682c81,0x815c18838820898858918,0xc2b394388438898a42215249838261420c18820498618115,
  0xc2b394388542438096898a42215249309363838c18820498618,0x83c829682,0xc2b149942ca4c8c498161c182584cc4e43184384204904b44a849c4580554ac215,0x83c829341581,0x83c829341216,0x83c829341,0x83c829,0x868838830c28a288258a8,
  0x9481451581503481c8168,0xb08b01b24b0c,0xa63b23b0b0d1486,0x4c8a2ca8ca630a049ce0c942342b23b0b4580d1,0xb01a2ca8ca63b23b0b,0xa63b23b0c0d2,0xa63b230d1a090c5,0xa63b23b0ca2ca09,
  0xa63b230d1a0a0c6,0xa63b230d1a0a05a,0xa63b230d1a0a,0xa63b23b0c,0xa63b23,0xa21b0be02a2b,0xa63b0ba33,0xa63b0b,
  0xa63b01a27
]
noncomputable def rc1 : List ℕ := [
  0xa63b01a33,0xa63b01,0xa63a2b,0xa63a2883b485,0xa63a2883b,0xa6382a486c82,0xa6382a486ca4,0xa6382a486,
  0xb0282a3224e4306,0xa6382ac81ca3,0xa6348549868849032205a,0xa6382ac8181f,0x4200a0820120220060,0x1302308300704300b0,0x1382388380780b8438,0x7c23c13c83c43c0bc,
  0x1c81e41d41cb,0x1cc1e41c81d3,0x4e44c84cc4d3,0x34c354364347,0x34835436434b,0x36434834c353,0x35434834c363,0x56455454854b,
  0x96494c954947,0x94895494b964,0x94896494c953,0xa54a64a41a48a4c,0xa64a4ca54a47,0xa64a48a54a4b,0xa48a63a54a4c,0x5815a458c594588,
  0x5a458c594587,0x5945885a458b,0x5a458c588593,0x59458858c5a3,0x99498898c9a3,0x6816886a469468c,0x6a468c694687,0x6886946a468b,
  0x6a468868c693,0x68869468c6a3,0xa88a94aa4a8b,0xca4c8cc94c87,0xca4c88c8cc93,0xca3c8cc88c94,0xb0bb24b08b14,0xd14d08d0cd23,
  0xe14e24e08e01e0c,0xe24e08e14e0b,0xe0ce08e24e13,0xe021c2,0xe011c1,0xd022c2,0xd012c1,0xb024c2,
  0xb014c1,0x7028c2,0x7018c1,0xc82342,0xc81341,0xa82542,0x682942,0x681941,
  0x982642,0x981641,0x582a42,0x581a41,0x382c42,0x381c41,0x4c21c22c2,0x8c22c21c2,
  0x4c21c28c2,0x4c28c22c2,0x3425421c2,0x3429421c2,0x3419411c1,0x9421c2542,0x9415411c1,0x341541941,
  0x3426422c2,0x342a422c2,0xa413412c1,0xa426422c2,0xa416412c1,0x342a42642,0xa41341641,0x4c2642542,
  0x4c1541641,0x4c2542c42,0x4c2c42642,0xc42642542,0x541c41641,0xa419418c1,0x942c428c2,0xa428c2c42,
  0x942a42c42,0x3819811c1,0x5821c2982,0x1c1581981,0x582982382,0x5824c2682,0x6814c1581,0x5824c2c82,
  0xc814c1581,0x4c2682c82,0x4c1c81681,0x582682c82,0xc81681581,0x8c2a82982,0x9818c1a81,0xc818c1981,
  0xc82a828c2,0xc81a81981,0x341381701,0xb02342382,0xb01341381,0xb02342702,0xb01341701,0xb02382702,
  0xb01701381,0x582702542,0x702542d02,0x701d01541,0x582d02702,0xb02942982,0x942982d02,0x941981d01,
  0xb02942d02,0xb02982d02,0xb01981d01,0x681641701,0x682e02642,0x642e02702,0x701e01641,0x681e01701,
  0xa42a82b02,0xa41b01a81,0xe02a42b02,0xa41b01e01,0xb02e02a82,0xd01c41e01,0xc82e02d02,0xe011c7,
  0x8191c7219,0xd012c7,0x1198192c7,0x8311312c7,0xb014c7,0x8191194c7,0x8192194c7,0x7018c7,
  0xc81347,0x819099347,0x819419347,0x8310b1347,0x831431347,0xa81547,0x819547099,0x819547219,
  0x981647,0x119819647,0x831131647,0x581a47,0x119a47099,0x1290a9a47,0x129429a47,0x381c47,
  0x819059387
]
noncomputable def rc2 : List ℕ := [
  0xa41587,0x587819219,0x587229069,0x231587071,0x587831071,0x587831231,0x641987,0x941687,
  0x819059687,0x819119687,0x831071687,0x831131687,0x341c87,0x59119c87,0x59219c87,0x219119c87,
  0x229129c87,0x231131c87,0x819059707,0x819099707,0x2c1d07,0x1c1e07,0xe011cb,0x8314311cb,
  0x4cb825225,0x34b0a5425,0x83134b0b1,0x83134b431,0x8310b154b,0x94b225425,0x581a4b,0xa4b4250a5,
  0x83107158b,0x23183158b,0x64198b,0x12568b065,0x341c8b,0xc8b125065,0xc8b125225,0xc8b231131,
  0x4c1b0b,0x2c1d0b,0x55095d0b,0x1c1e0b,0x131e0b0b1,0xe011d3,0x8294291d3,0x8251252d3,
  0x8251254d3,0x8252254d3,0x7018d3,0xc81353,0x80d08d353,0x80d40d353,0xa5425353,0x8250a5353,
  0x825425353,0x8293530a9,0x829429353,0x8290a9553,0x681953,0x8d40d953,0x4290a9953,0x825125653,
  0x581a53,0x10da5308d,0x10da5340d,0x4250a5a53,0xc41393,0xa41593,0x825065593,0x825225593,
  0x641993,0x693125065,0x693825125,0x341c93,0xc93125225,0xc93069129,0xc93229129,0x4c1b13,
  0x2c1d13,0xe011e3,0x4191e3219,0x8191e3219,0x8151152e3,0x1198192e3,0xb014e3,0x1198194e3,
  0x8194e3219,0x7018e3,0x10d20d8e3,0x4191198e3,0x4192198e3,0xc81363,0x363095415,0x95815363,
  0x819363099,0x819363419,0x219099563,0x819099563,0x819219563,0x681963,0x963419099,0x815115663,
  0x119819663,0x581a63,0x381c63,0x10d20dc63,0x119c63099,0xc413a3,0x8190593a3,0xa415a3,
  0x80d04d5a3,0x558155a3,0x2158155a3,0x8190595a3,0x2198195a3,0x6419a3,0x4192199a3,0x9416a3,
  0x8190596a3,0x1198196a3,0x541aa3,0x119419aa3,0x341ca3,0xca310d04d,0xca3115055,0xca3115215,
  0x119059ca3,0xca3059219,0x119ca3219,0x8c1723,0x59099723,0x819059723,0x819099723,0x4c1b23,
  0xb23419099,0x2c1d23,0x4d20dd23,0x55215d23,0x99219d23,0x1c1e23,0x119e23099,0xb08348328059305318310819,
  0x58848534249868849032281a,0xa6382ac81322305,0xa6382ac81322,0xa6382ac81,0xa41485c886814904988a8c410e8873,0xa6382a321701868,0xa6382a321701,0xa6382a702867,
  0xa6382a702219099,0xa6382a702219,0xa6382a321,0xa6382a702,0xa6382a21a,0x588485c88341490498219819,0xa6382a,0xc88342322306,
  0x5884c8c88485490498688,0x829687,0x6882195884c81e4564c88485342364490,0x829219c88485,0x83b219486941,0x4863413484a2,0x4e45a44a8ca44a14ac4b4,0x83b2191464b3,
  0x829219486
]
noncomputable def rc3 : List ℕ := [
  0x8292194ab,0x8292194a8ca41c2,0x1c81e41c11d4,0x8292198204a8ca4,0x83b21934216205a11a23c820ca3,0x11a4a7,0x829219ca4,0x829219,
  0x8194a8ca36482c82502586a481fc87,0x83b4a8ca36a480d119,0x8294a8ca381f,0x829ca382011a,0x8294a8ca3,0x83bca4119342246,0x83b348249948b08c93,0x8294a8119342262c87,
  0x829ca4119342c88,0x8294a8119342,0x83b4a8ca44e46a43414a1245,0x83b4a8ca44e46a4341245,0x341348364354,0x8294a8119364,0x829820119c8258113c51cc1c19c89c91c,0x819c8248616896424658136391b226,
  0x8294a8820119,0x82982012019c341246225c1b,0x82934124689b,0x83b4a8ca434124685b,0x8294a8820341246,0x8294a8820341,0x83b4a8ca43425a44e3,0x8194a8ca43425a44e44a14ac,
  0x82915cc814852454ab,0x8294a8820245,0x5815885a458c,0x829354258a5427490658b593251066,0x8294a8820,0x58159458c5a4,0x83b81f246,0x8294a8342,
  0x8294a8,0x2464a7,0x2463424854c86886642e4581,0x4984a84856885884c8490,0x2463424a1485119819,0xa483424a148511991c582,0x2463424a1485119,0x24634248513c581,
  0x2463424a1485,0x2463424a1ca4,0x348c814a1486b24305145150158491c8b,0x5944984a191010e918b24964491928c93126988d08b14954489,0x2463424a1491,0x2463424a1,0x246342c94,0x246342,
  0x246a4258b587816a1cc218a16102904924300b006a,0x246a422614a2,0x2465814a15a4,0x2464a1489831485,0xc34874a348388318b4,0x246a42261,0xc8234b48505a58731c861845838889c091384380b8072,0x246a42,
  0x246838485,0x246486,0x831485a4158212a4905882494a89a4d24353,0x83734ca53354c82,0x837485a53,0xa54a41a48,0x837485a47c8113212a,0x837485354582c81,
  0x49c4ac58c4cc48968cc8c,0x837485354582,0x485a4224a4984a86884c8132,0x837485581489,0x8374853544c2,0x837485354,0x8374855814c1,0x837485581,
  0x837485,0x837582341,0x486a41489a54,0x837582,0xc88c81c8cca4,0xc8858134212a48924a,0xa42342130249ca3,0xc8858134212a249,
  0x48658134212a,0xa4234207823813824a,0x486581342,0x486341489364,0x81982089cc1c91ca1c,0x486581489,0x831c348b4934874,0x486581,
  0x486341,0x4864c1642a47,0x4864c1642,0x4864c1a48,0x4864c1,0x486a47641,0x3283643a432133472432c,0x486a47,
  0x342b23702641c05aa4a41,0x34232133432832c724,0x3427233a39a4e021ac1b40bca8156417416805a,0x3420603287233a3858641,0x7233a3642d241b4934610059,0x3423213343287233a3,0xc81b231c1885642,0x34232133432832c,
  0x34232b,0xc81327c88,0x25c31c22014616223ca1b,0xc81321327,0x342333,0x342c88ca3c8b,0x342c88ca3,0x342c88,
  0x342322c8b,0x342ca4322,0x342321,0x342229,0x4c84a8490588688,0x36434c354,0x354311149364,0x152588311149,
  0x152588311,0x15258834c,0x6885884c8149363,0x152588,0x152149364,0x152149,0xc10c1cd0cc09e0c,0x363d0c347,
  0x14a363587c09,0x14a363587,0x14a363c0a,0x14a363353,0x14a363,0x14ad0b81a,0x14ad0b,0x14a81988a,
  0x14a819,0x6a44a14ac4a84b44e4,0x6a45a34ab,0x5a34e3,0x4a16a45a3,0x6a44b3,0x4a16a44ac,0x4a16a4,
  0x2582c8648250a48268,0x942b02912687,0x942b02912,0x942b02,0x942911d01250268258,0x581d01e24c34257,0x681911267,0x942911d01,
  0xe08e01e24e0c,0xd02aa4a2824f,0xa48268d02648832250c22,0xd24c34c21e24,0x942911,0x681832146,0x942d02
]
noncomputable def rup0 : List ℕ := [
  31,0x2,47,0x4,55,0x3a,59,0xec,3844,0x1231a2da2ba28,
  3716,0x122fa27a25a22,3460,0x122da21a1fa1c,2948,0x122ba1ba19a16,1924,0x1229a15a13a10,3652,0x1227a0fa0da0a,
  3396,0x1225a09a07a04,2884,0x1223a03a019fe,1860,0x12219fd9fb9f8,3268,0x121f9f79f59f2,2756,0x121d9f19ef9ec,
  1732,0x121b9eb9e99e6,2500,0x12199e59e39e0,1476,0x12179df9dd9da,964,0x12159d99d79d4,1,0x45c5ba,
  1,0x1a2f851848,1,0xcfa3180109779ba01e9799bc0f4ddd210042dd9212dd4dd3,0x76886ba30d3e07631d2df2d88769e328a96c97296b9ac311,0x54a,1,0x4e304ef12dd2,1,0x402598,
  1,0x1a3642308f62cc9abc4f10b020e2094c48984c4e,1,0x37456a,1,0x61c3002fc2fab04b70a303180f2ddd210040dd92128aadd3,0xc3a1d615c4e3a38b067e06f6e3e5b1266994445a3487687b,0x1a3a3a4f69410b52a9703ec44c42,1,0xafe97c61728ba3d1ad0d90d7a3297601a0139bb9bcdd4319,
  0xc4281c4e2ddc8aa5b0446a30b71210872879204dd9212dd3,0x60af810a188c,1,0x1212dd287928ba3d1ada3297601a012dd43190d70d99bb9bd,0xb7aa439cd20478320c97ccd4ddcdd8ce0446872b71210a31,0x3c244f5b95ad7e37d495294ba3e,1,0xbf0a5c9eacdad4afaf5acb9eb9cb987880f40fe01caff463,0x5863cefe2fd65d65de49056636649eaf29249409107de87e,1,
  0xc54c9352f5b8798baaba4ba078e2061600f00f2c48bc0a17,0x41c85e4005b0ccb669a36521770ff6622884620,1,0x32c68e698a4099468661d7c37c089c898ce0,1,0x17d110a,1,0x17e111044fa4877c60a5375641ec,1,0x97f9c59c720add4ddb8899719baa4320cdd2cd4319a4097d,
  0x1a42984dd720e0f09819c20fcd2029f20992ba4ba4603f9c1,0x1a443c2782878,1,0x1a3321320add4ddb20cdd201b9bb971a4003f9c097f9c497d,0x986cbf28b28904a8a8de0dde617a4c318dd720e0f00f39c3,0x1a385b04e27e088287c87a61c2fc2da988,1,0x1a339badd4ddb20ca1c2a6dd720edd29819c210097f9c497d,0x176d589342cc22521ee1e1a4e17989a01720b2099c19c7a41,0x7b3582c068f0d438aa8ee24b61d6bc5507ec61d755749745,
  0x5f08b48fa6164125ae6104277130bf0b30b0,1,0x4e2cd78017b979ce3e61c3000fc97f9c59cea3a318d7edcd,0x5ff5048405b3042c4644a,1,0x60a53975355e8ae8ac4e297f9c497c,1,0x19d29819cea3b2079c297c318d7e974dcd8631fedd720edd3,0x98ba526ce889467462afe984a42ddb20c9da97f9c4009201,0x35235832c6e736935d43b42cdb094a947a546ff04ca51286,
  1,0xd7e0fd9c52011fedd720edd39d2974980a3b2079c297c319,0x88c30088a988986cbf28b28904a8a8de0dde617a5789cdcd,0x61176676c5b2718b0044c4e2894,1,0x6118a176676c71a718b004e22db288318,1,0x19c297c3180288ab0e70f71d1a580a1a500a409edd720edd3,0xd449da0092031fe0fd9c59d29819cf9ca974bfb200a3b207,0x18c58d51fc97096fa5a5b244a88688ac0528904a6162ad20d,
  0x31c3e647d2db2e167f660,1,0x3c244f5b95ad7e57d6ce29249202da0fc,1,0x1200974dd6ddaa439c59c3a5120f20c97cdd231809e0a00a5,0x985a5d1d10f70e68aacc0a3b9ce0fc9800f1a591ff207203,0x8418646276b0c46820c384e3a5e5b244c782872888afedcb,0x5fef48
]
noncomputable def rup1 : List ℕ := [
  1,0x5f04ee,1,0x322552,1,0x1a6530891e26a262,1,0x1a603108189ae2a017018224e25a4eda626160a581615c16b,0x4dacf9a6733532f48081ea1c9db6b56b3046816614,1,
  0x1a69a60310c3c9ae2a017024e25a4eda626160a581615c16b,0xd8026a262e7e64903cfd877a4db6bac3f2352329837ff483,0x11b05863cba6560132d6075d9309332,1,0x16b82a01d6994d88e40d58e4298461820ef0502d233234615,0x55632eebceb89985e2daa27d1f51e137f38d7cc811a6a,1,0x4ea5ee,1,0x1a6f6c549420c202,
  1,0x9a431a2632a29984de28027c,1,0x1a6d232dca984319a7019426f3f53fc24c4e616fa6e210615,0x55a33cec4eb2d468225ec4dda729b8a54618e412bf2b3482,1,0x33aed6eb0d468225ec4e148661c3181773f53fc24c16e615,0x55a,1,0x8225ec4e1488627285a763181953f53fc614a4e16e9b024d,
  0x55a338ed4ec2d46,1,0x1049a78312319a7019426f40624c4e616fa6e210614617a75,0x5803c0f4af84c4c8f8dce4daa2eb03044c3ec40,1,0x31431820fa7016e1761942549b0617a7424c4e7a6e614211,0x12952a160d2ab3396132b933d3b6d84d7c2da2a226a263a7b,0x13c74869a099e0ee0073513b098e98c61c31a8f2e0ae0d285,0x5aa43443cd7ec8ec9683483680280904103c4dc5599b53cf,0x11745ac,
  1,0x27da7c9b0617a7426e24c4e619417616fa6e31861420e211,0x62631a8f2df0def28528d2a32ad2bb384daeda43002a4281,0x190b4734699a59917f77ef3a53909a20fa00f34937e992991,0xe4a5ea4d45e84cc806800557916,1,0x610546,1,0x5005f6,1,
  0x4d25ea,1,0x32e556,1,0x5f98454d86786ace26,1,0x5f98474da67a6af26e,1,0x4125a0,1,
  0x1a8ce6efcda8a1ae13ea34a83a8828a6b172173c074048,1,0x100f65b658c080480740b821c,1,0x135335ec4e182170c942f41d0417a8c6b172173c074049a91,0x32ce9467d3ac993a8ea66e26e24c62,1,0xc99641626c9ce6f09b098c9428e0480740b9a9189c02c017,0x7e48090c50c376576368564f69b66359f5905440e80d7a81,0x594f9a5903e63ef580,
  1,0x406c6cc56e6afc4e16e1926e98898c7c4c4e836,1,0x536ca0676cc204c51050c4e40fa95a9172173c074049a93,0xe8a32d39f3a0a56ec06ac61ba9604a28a6b183c02c016e6f,0x5054d9a88,1,0x16fba98e6ec4e40fa9583c02c017a9228b72173c074049a91,0x5f8502,1,
  0x5065f8,1,0x7aab5098cbbd5e0fccfca7a628a0740b821d4ce100119a9b,0x574390f74f4cd0cc66a0b06c216acea8ac645041ba17ba9c,1,0x3ae57a,1,0x1a80c4fa9f57b4ce118101a9ba9173d72021c07404828828f,0xbbd8a2aa4c9d098c941ae86e86c41176576330c54824823d,0x1aa0f96f60,
  1,0x3ee594,1,0x3e6590,1,0x5fc514,1,0x4ba5e4,1,0x17d310d7cecea8a00b40bc0dc2d0,
  1,0x532608,1,0x46e5c6,1,0x53660a,1,0x5863cc,1,0x3b657e,
  1,0x18af8d206c0656c173970787b84d82180b6e63b8092089ab7,0x1270deae2c61a6045fba6e5f45265084e44f99458fc,1,0x604528
]
noncomputable def rup2 : List ℕ := [
  1,0x60252446440a2e02df00d0e4ba3256992cfac48990,1,0x51c600,1,0x3d458c,1,0x3f4596,1,0x167c7e080d27e982621272618c307e2990,
  1,0x7e6c33236615ac4df6c307e2990,1,0x19b1a807e4808e3124498680ac14623ac789f57c156142,1,0x5703874313030226262d92e924865b39861e27e1aa,1,0x5fe51b92371cb3065cdf9aca65a7e4142,1,0x5c8475104fda65d68324b245acc2280589f4c14,
  1,0x51a5fe,1,0x1ad0b3171992065cdfa658,1,0x38742f2ff0246262d92e724665939662227e1abad27e2143,0x570,1,0x13966587e2623ace3f9ac94e78558978418314d427e1aa143,0x462518213ad12e171191b5cd78065a7e4dfc61fad4,
  1,0x78a3c276e992b9498303703414613ab355035000e4156,1,0x1ad107b1b4994,1,0x59e40d6c77335db1b22a226a,1,0x5da49d8b593b78d07c1d8191ad1adc994d88c7e,1,0x13dade6229f4b27adbad8a08acac346569941cc298038097,
  0x56f2f741f3814f549f4c300ac02bfc26c19214a,1,0x57238eb44658224,1,0xdf85f3a9c4f25058c18ec022014,1,0x57038b30543503265c6189f2,1,0x5f24f6,1,
  0x6262d9ae009603980f48f8758434ad81f5194d63fc157ac3,0xd4e7a56d44f30536d7ae82340569f8c31ae7ae480e9f2a81,0x5c2467ae288607e,1,0x1aebad6,1,0x61a6265f5ad16e58d171191a7fa80a6198234bb502156151,0x126c,1,0x12448087f9aee,
  1,0x63ae8c27aef86738f84229815629149f4ab81d85753e151,0x394b369946ec66adfcc2ec25af0d52d5082c4f282b6e36e1,0x5be7fe8807a0574,1,0x1aae39447038e46633067e62e61e29c,1,0x16e018905f057054234063ae89f8c269861501c0290038097,0x26105820b060c533733c0a98d4cac8b476db6d705a4f36df,0x1af5893825497526a0cbbb87380c0221f0084bc917d17b8cb,
  0x7fe5743932e6b50,1,0x2365029fba9d02f19483098c9f6,1,0x388570,1,0x1afb435304b2e,1,0x16cfaf9a62c2ae0c657afc7fc9f698c09739c2901c0,1,
  0x1ad171d922b32df865bafe65c7fa619af6150,1,0x1ad0df971d922c167fb4fe1421507e8c28,1,0xcbc7e2e3c25124498c4f21727e5ae8c269875878a8142151,0x612dda,1,0x1b027fbb054fe1423fbb01af34e953f81d4ab49f814151aed,0x1ad171591c7ea7ff698df8df67fcc16,1,
  0xe10e0e624bf737739c7fa61818a2641c029188f55a150139,0x332348e8e68d2992b0dae2a4281ab298abf498f3af3e1281,0xffe55c558,1,0x7d07f6e392589927d2c26987b093ef3bb3b3553884150139,0x1965aae,1,0x6549f83f67e4c3098c7d062061c2fae3925925abf6992987,0x57639d31744c7d6,1,
  0x12510090067d0e146202f22f018a264986cae2e62ea6247d3,0x13295fd68b64797574d8c36d364ac5698b5eb31d7ab450c11,0xeae640628ee4ed8ebaea869dabe05004c5de5a206e068627,0x10afa8655e426,1,0x57639c,1,0x3f69f16a3003004bf4,1,0xefcad2
]
noncomputable def rup3 : List ℕ := [
  1,0xe70a11b11b15b12bf8,1,0x9f87d7b167e29902fae2abf525c98fb0e7d2625b0c138987,0x1abb73753387c8061563f6,1,0xec73bd3baa9013818a264,1,0x13b860c7d462653dabe51cee8ece69e1b61b418a26414c6c3,0x6203385e38dd64999b2a73597c524f3f945eebe7ce61b3d7,
  0x6071c7091a8655eea2e48642eb805c054,1,0x60652c,1,0x55e350,1,0xa927e1b2012796093a04813818a,1,0x194fb22,1,
  0x1b243f736a9f01c819d1ce93c531b1e80aaa6bf498e138,1,0x1196d68d6a493787438d82d56,1,0x5ec84372180948babf9bee1a7ce60c53c1cbb28d82,1,0x5de4a74557b1676edc2380d22b26182f2620,1,0x50e5fa,1,
  0x11405dd8b99674457967d4627abe51c19a19818a2f26207d1,0x1b2ef36,1,0x7ccbf6d6e98b2772727d0e0ee12621b27b1c17c2b26186c3,0x1433783abf902e1a7ce60c53c1cbb2bb28d83b3094c616311,0x5d6844490,1,0xa3618a2f298aa9a138a507cd272310617276d827d0a60621,0x1782a3b9039bf7f3470ea0e1ae367ce61a60c53c1ca1c7b29,0x334edeeaae4e5ec5d632c4904de5e980948b432,
  1,0x60ce1a53dabe1b61b4,1,0x33e55c,1,0x98b277272e0ee1262186b89550b571b1a2b26193f013818b,0xeecc693647d41c3abfb3019bb35b36aa2a88616622bf6d6f,0x1b38eb6,1,0x1b3214818b883895570619b19b1bb0b53d50b86b516139b07,
  0x125e7c87c63e564562a9400f093600995f95cd9fb1ebf5b3a,1,0x10901a4aaf95f95cd9e53027a059b1ebf5b3a18b88353c139,0xd17000ffc7d255a33863868acc8abac8cd9c9400f693600d,0x1a8261c38045f6ef25eb28,1,0x1b241423f62049f0c931cf1ca93c53080bb1eaa6bf498e139,0x13fa,1,0x13b34e985749f815b3db19b1bb0b53d50b88386b516139b07,
  0x94cbf7ab2e0ee13b41b3f3ef55b88e,1,0xde881261c816e96e9aeea614501a824eba6e1781761741d7,0x63dabe04804605c05a5d262698f6a78fb6ab8ef41d777287,0x1b2107fb38ecaee2ed0ee0,1,0x59b2f15ca6157056f8be6c4ac3e2a0c5681298a,1,0x123a982817b4681298bb454918114c583350d86c15db42621,0xc303fede48149ef6babf2988c247e5a7ee36e32,
  1,0x34e55e,1,0x1b4b07fb393e9abe344df2810048046c3d6a8,1,0x13abb4ae2717e985b3834081405c05bb4c25c2849bc25661e,1,0x1a8323923ce1461db48621b454918114c583350d86c15db43,0x1b4ea8d3f69c940825c256a684fc1b2184816992a96c3b360,1,
  0x3466886373fe05a5a241e5de4a8deb6a972b92ec3ea8a2a1,0x55a,1,0xc3a1b22854082564fda83b454918114c583350d86c15db43,0x6182b22b0dfee05258a7c9921d62a098fb5098ada4c9ea8d,0x1b52c22c0cc2c7ce81139b5ed4537af3209c2a649893da995,0x118d2e43fed5e81a7e5a7f17f6bf236983b38344816064,1,0x81749015c7f9242c3ac30e1098abf481523e625b55b43b51,0x3fe9ee7e5a7ee35236982,
  1,0xa8cc9e98aa8bb454918114c583350d86c15c2a1b4298fb51,0x131b2b55e936323f242e106242e7b5540825c2564fc185a83,0x3473fe5a241e046deb6d36a8c3fb56c0ea7a814622a9d3df,0x55a336688,1,0x61db5898fb51b454918114c54a183350d86c2a01d615db43,0x2e46182afa6eb6a983401478b5098d25f25d38cde8812ded,0xde461681881c26e24cb66b636af6bb6b76ac4e619416fa7f,0x56e38a3bc3b0b2f2fd4294353053915833dd33ef08e82e0c,
  1,0x36e568,1,0x37e56c,1,0x54260e,1,0x3b1aa157557f1a0868968b393e42d6ae61d2dc0a2029a,1,0x3c667610c0f2cb2d78dc9b629160307a87ac08cdc0cb0d6f,
  0x1afb5074ee83a91843d75f61091c966584,1,0x1b8b0929d5f029ad1e3152822d698ee0e98ae10d6e986287,0x5ca4769138998a4cecbcd9990b90b71f695fb653e539a1d2
]
noncomputable def rup4 : List ℕ := [
  1,0x190da71a7f1f51f695e210dbc3146152822f461f28030c2d7,0x5b733a4536156a48a095c91291487e0a8b977f0a5d997999,0x5ac71c43a,1,0x32d36d354a326811a51ef1ed9a8dc7282dc136734e2d630c,1,0x96876f9a199ed7696477bb6a3146152822f528030c2d7b69,0x5ac43aa2a1fe3c359d6115ba91c9660fc,1,
  0xdc547f46ea5d91599f1f29640a2dbd2806152822d69ea30d,0x4e7a6e8b05663688f46d8702,1,0x11a51ed1eedc7b6edc0e8ce9328128230c2d698ae10dbcd6f,0x9686e47029ea9166ea6fadc269098ee0e69232d36ca3d355,0x3563646c69d947b46b42ad791f11ea,1,0x11ed9a8dc769d6b6b97b6edbd2806152822d69ea30c916dc1,0x11a11fb9a399d9a6dc9b703f27ca7f2bfed72dc296216d1ef,0x3e631d68165d2cf2e20080fc64d1e8,
  1,0x16a103bb6db72916dc1b68d6edbc,1,0x1b742f5280b093113c4dbc30c29428625e26829ad6eb382d7,0x57754d569038168157457b661d2,1,0x16c88288256c4cb1a6fa7e20748fb5b80e168156614,1,0x194cd7196f67a8a68a4240d6ed8ccaf4577b21d22d6d4a30b,0x10bc5de,
  1,0x1b782f8319281282d4b7b3456cae30a1d229ad6ed8c2d7b77,0x10ba5df954d7997f6787147100dba85b7a,1,0x1172d78b64714710d6e98653fb61b7db76,1,0xf98d70d3a8a68a4d6e98653fb61b7db76,1,0x1b81b7f70224453e0de61e2f8319b6128128229a2d7b77b7d,0x1a9d8f94d61cc168157a84,
  1,0x206129ae9b5b3c34ad81e16815625e26829ab382d6619b83,0x57639a91b56954b3138c705c4f2ba8,1,0x1fc4d3a609455b55b6e147915c2d79b76619b83b84792d6f,0x535ab397788cca88a4,1,0x17a8da498a91a7940c1b860ceba8792128d6ed8c2d6619b83,0x1a8306b1385df9598c7672,1,
  0xaac25f19d19ed731a81201239140fd91291a024d711aad6f,0x123f242fad0d4fc2e1461cd8cc802d66181606a4771b828c3,0x516958906b2aa8446077cb84b8a1ec1466162aa2cc3c2a6d,0x42c4c07f5b4b2c28648320838a740d3d17d907970d70a187,0x545a80,1,0x125c618d7cd547da994e1c804988e1e98bb8bb82d731a8d6f,0x119ed701206cb9140fc6d7912d58ab891b2d568d4191ab0dd,0x3c2a343f01da1b0bee9d2538246233ab3b841601620c6771,0x488beacc48f690649877eb8a354,
  1,0x6e1983b8cd54d7d0dce1ee1d25c98bb8a91ad6e619b82163,0x49890a,1,0x1ae84f105c8b6618,1,0x1626206df25c618d79b8ed7c9bee1cd549a6e1e98bb82269,0xd6d1d4498db578bb902512c49c431a99a9ba28027c9ac29a,1,0x1b107586eeb382d7b82,
  1,0xd6e309b8eb0ee1ce1e6b698a2ef31c62125c619b822682d7,0x57956d509b95b9132b3d8250ae0e572c49c4126,1,0x31a,1,0x31c,1,0x32c,1,
  0x3c2,1,0x4e6,1,0x4e8,1,0x4f4,1,0x4fa,1,
  0x4fc,1,0x4fe,1,0x500,1,0x504,1,0x508,1,
  0x50a,1,0x50c,1,0x5fc,1,0x510,1,0x512,1,
  0x516,1,0x602,1,0x51e
]
noncomputable def rup5 : List ℕ := [
  1,0x520,1,0x522,1,0x524,1,0x528,1,0x606,
  1,0x52a,1,0x52c,1,0x52e,1,0x530,1,0x532,
  1,0x534,1,0x538,1,0x53a,1,0x540,1,0x54a,
  1,0x612,1,0x54c,1,0x54e,1,0x614,1,0x982,
  1,0x616,1,0x984,1,0x618,1,0x986,1,0x61a,
  1,0x988,1,0x61c,1,0x98a,1,0x61e,1,0x620,
  1,0x98e,1,0x622,1,0x990,1,0x624,1,0x992,
  1,0x626,1,0x994,1,0xdde,1,0xde0,1,0xde2,
  1,0xde4,1,0xde6,1,0xde8,1,0x1238,1,0xdea
]
noncomputable def rup6 : List ℕ := [
  1,0x123a,1,0x123c,1,0xdee,1,0xdf0,1,0x123e,
  1,0xdf2,1,0x1240,1,0xdf4,1,0x1242,1,0xdf6,
  1,0x1244,1,0xdf8,1,0xdfa,1,0xdfc,1,0x124a,
  1,0x124c,1,0xe00,1,0xe02,1,0xe04,1,0x1252,
  1,0xe06,1,0x1254,1,0xe08,1,0xe0e,1,0x1258,
  1,0xe10,1,0x125a,1,0xe12,1,0x125c,1,0xe14,
  1,0x125e,1,0xe16,1,0x1260,1,0x1262,1,0xe18,
  1,0x1264,1,0x1266,1,0xe1c,1,0x1268,1,0xe1e,
  1,0x126a,1,0xe20,1,0x126c,1,0xe22,1,0xe26
]
noncomputable def rup7 : List ℕ := [
  1,0x1270,1,0xe28,1,0xe2a,1,0xe2c,1,0x1274,
  1,0xe2e,1,0xe30,1,0x1278,1,0x127a,1,0xe32,
  1,0xe34,1,0x127c,1,0x127e,1,0xe38,1,0x1280,
  1,0xe3a,1,0x1282,1,0xe3c,1,0x1288,1,0xe42,
  1,0xb04,1,0x148c,1,0xb06,1,0x149c,1,0x14a2,
  1,0xb08,1,0x14a6,1,0x14a8,1,0xb0c,1,0xb0e,
  1,0x14be,1,0x14c0,1,0x14c8,1,0x14ca,1,0xb1a,
  1,0x14d0,1,0x14d2,1,0xb22,1,0x14e4,1,0x14ea,
  1,0xb28,1,0x14f2,1,0x14f4,1,0x14f6,1,0xb2e
]
noncomputable def rup8 : List ℕ := [
  1,0x1508,1,0xb38,1,0x1512,1,0x1514,1,0x151c,
  1,0x151e,1,0x1520,1,0xb44,1,0xb48,1,0x1538,
  1,0x153a,1,0x1542,1,0x1544,1,0xb54,1,0x1554,
  1,0x1556,1,0x1558,1,0x155c,1,0x1562,1,0x156c,
  1,0x156e,1,0xb68,1,0xb6a,1,0xc48,1,0x16c4,
  1,0x16d6,1,0x16f0,1,0x16f2,1,0x16f4,1,0x16fe,
  1,0x1706,1,0xc70,1,0x1708,1,0x172c,1,0x172e,
  1,0xc8a,1,0x173e,1,0xc9e,1,0x174e,1,0x1750,
  1,0x1756,1,0xcae,1,0xcb4,1,0x1762,1,0xcba
]
noncomputable def rup9 : List ℕ := [
  1,0x176a,1,0xcfa,1,0x1810,1,0x1812,1,0x1818,
  1,0x181a,1,0xd00,1,0xd02,1,0x1826,1,0x1828,
  1,0x182a,1,0x182c,1,0x182e,1,0x1830,1,0x1832,
  1,0x1840,1,0xd10,1,0x184a,1,0x184e,1,0x1852,
  1,0xd16,1,0x1858,1,0x185a,1,0x185c,1,0xd1c,
  1,0xd1e,1,0x186e,1,0x1870,1,0xd26,1,0x187e,
  1,0x1880,1,0xd2c,1,0x188a,1,0x188e,1,0x1890,
  1,0xd38,1,0xd3c,1,0xd44,1,0x18b0,1,0x18b2,
  1,0x18ba,1,0x18be,1,0xd4a,1,0x18c6,1,0x18c8
]
noncomputable def rup10 : List ℕ := [
  1,0xd54,1,0x18ce,1,0x18d6,1,0x18d8,1,0xd58,
  1,0x18dc,1,0x18de,1,0x18e6,1,0x18e8,1,0x18f0,
  1,0x18f2,1,0x18f4,1,0xd66,1,0x18fe,1,0x1904,
  1,0x1908,1,0xd6e,1,0xd7c,1,0x1918,1,0x191e,
  1,0xd88,1,0x1926,1,0xd8c,1,0x192c,1,0x1930,
  1,0x1932,1,0x1936,1,0x1938,1,0xd96,1,0x1946,
  1,0xd98,1,0x1956,1,0x1958,1,0xda2,1,0x1968,
  1,0xda4,1,0x196e,1,0x1972,1,0x1974,1,0x197e,
  1,0x1980,1,0x1982,1,0xdb6,1,0x198a,1,0x198c
]
noncomputable def rup11 : List ℕ := [
  1,0x198e,1,0xdbc,1,0x19a0,1,0xdca,1,0x19ac,
  1,0x19ae,1,0x19b2,1,0xdd2,1,0x19c4,1,0x579cf7cd0,
  1,0x3a3b107206f4,1,0x1b96283b95df331dbfc2682efc55befb826b7bf9b8fcd22d7,0x25849978a3089ac29a163cb06ded79da69bfc67d849a7c6b,0x1df132aed262899b293b989b2292,1,0x1bd7ab30ab16ddf5bf9b92,1,0x1c67c55bf825e269cd22d69adbefb8229a1626a5da4d79b8f,
  0x9b2113b9899ddf7b9731c9a7d849bfda66dfbfc2ee6b7c6b,0xa9e1f4f1d4b67267230de208f8b56b5683a2499b10d6cad5,0x33623f3b53f2,1,0x357b10a3eacf4412cbce70dacd0ccc21e2081e5cd2,1,0x1c3dbf5bfe6f9c2cd793cd31bbf625fc57da42fbdf9b8e2d7,0x9cfbefb83d85c65c77beb3253d3c0fc24312319dfa6c7c8f,0x1b989b49222624989ac29a15e16216a30129b2b5d9dc00717,0x4dce88eee744ee6e87aa33373ecdd0ae929128ee44e460ef,
  0x111bb5c371a705545803283c034c,1,0x1c8fc65bf5db015e165bffc57da5c01c2dbebc25bf7df82d7,0xac691d59965579343eef4ef26e26e0abe0bbdfc2e3c0fc3d,0x1149075aa7b9a3e87dc5db628e5a6472d29ecd75dbfd76d77,0x1bbc73d2c6644,1,0x9a29bbefb8215e6f9c2c717c25bf7df82d6d79b8fc73da5,0x20570036da9caebd96af6b1c6e06dc,1,
  0x6f9c2dbf7df82d6d79b8fda7c6fdc7c73da5e00aebbefb83,0x4c70e1a9ddebd96d7ab1c29bb76162164166301d9d7edc57,0x4af7ba49817a,1,0x717c25da7c6fb826d9c5dbf3c01c2dbf7df82d6d79b8fe01,0xd7670e91d1a3e02ae5cd21622fb31b3cc25fbffd9dc57da5,0x1b100d8368cd202e0664991a790f911d8a,1,0x1befb82160bd4d79b8e2fb31b3cdbf625e2d7bffc57df9da5,0x3a0f1bb11ac03da6f211de05625c6fdfebb69cfcd2,
  1,0x131b3cc25fbffc57da42cbc01c2c6bfc25bf62d662be07df9,0x1c5de05c6fbf2302269cd29adbefb8229ad79b8e2fb29b2b5,0x1393300769ce23a0e549c72c0127b11b986d86f2113ccf331,0x3b0702386,1,0x1bf5e09bfe6f9c2cd793cd31bbf625fc57da42fbdf9b8e2d7,0x1129adbefb8229a16329b2b5d9c62be07d85dfa6c7c8fc3d,0x1b90d862511ae9c4499b986e0,1,
  0x1b103a0ad7cac,1,0x12b529bc57bf62fbdf8d79b8e25fda5cd22d69adbefb8229b,0x1c61c3dc77c65bf5e0862be07bebc002cbbff3cdc25c2d31b,0x1aaf15c944755afb2a438db98720127e0cabde0a2bce6c6aa,2660,0x1ae9d03d3409c08b4b9b88207b5be0fbefb8229a,1,0x1bdbab30ab16dbf6,1,
  0x1b1039a,1,0xf7754b541ce0128207b5a,1,0xecc5d2480ad562e39822be12d6cab5bf6,1,0x19e032019e16ab5bf6d6cd60ba7e15cd5cadd79d9a129b5b,0x1bb1b2e18ca8e396e72a12ad4a16e76e745d247f773d4c,1,0xb25deba366b7a0fc0791dc1bffd83dba1280c1bf9dca795,
  0x1a8306b138,1,0x1a8306b139bf8,1,0x5de4a8,1,0x1a6efb9ba3a9dd01d0a2001e6207cbfca1d79d9a128,1,0x1e1fe21e1c0aaba0a75bfc2c7e1bdca7940c1d83dba129b5b,0x1a2e45a0f5dc3d2fd49d450144a0158140,
  1,0x1a2fd2fd4f37bd48158140f8cba7b5a252b580f5cefe19e22,1,0x1cbfd83d9bdba1280cacf6f8ac36f8cb59e18ba7b5be23e25,0x8c5d49a85e1fd0bbae4d79d179f477a9ddc6fb7c17c14207,0x1b2f13f06ef3583e,1,0x1a6fba0,1,0x1ca1d83d79dba129cf0f8af8cb58ba7b5a759cefe19e23e25,
  0xa05120cfdd2f11fba2227e28a2da7f474badcfdbe9e26207,0x1536200a86aa8ab2a22a1a0966b94bca70adc827d0019416f,0x3be76473a3a7e1e32a34e,1,0xfc8fe43d7bfe026fd0ff079197adb09529500f60f810e111,0x3d2,1,0x1bb7bb9d11d586f008e07a,1,0xbadbe92bde27e2bca1d78129b5a759cee75be2fcf1e19e23,
  0x1121e28,1,0x1e2fe241f6b5ef8cf8bcf1ceeb59e18ba7e23dbbd82129b5b,0xd9a4aa037e21e2cdb1e30,1,0x3845d448b8bd6377799060e60cbdcab1227dd8c300036071,0x4ab0190ead91d81c0656ef8e75a63e
]
noncomputable def rup12 : List ℕ := [
  1,0x4ab0eb018d8fc071dc792db3d80129dca,1,0x14ed4a52f42073862a4281d8c300795dcada094fe32129b5b,0x10270ffddddaedb4adedc99779795b55b71d4951e37e34037,0x1e105e2,1,0x19795b55b71d495010612811227c94fe33d8c300795dcbb5b,0x1b98e4ce53b605e30b502603d0ffddddaeb64adedc9976,1,
  0x1dd2ab8db3d7dda3e3be38795d8ddca300280129b5a113e33,0x1b9862c63a5d5bec9abc0363d77c0eefbafbc792,1,0x1bd7ab316b0a85d563d77c793da3d7c1282ba794ab9bf6,1,0x1b5e3aa37932745d5114994152ed4df576d30246232128207,0x115e578,1,0x1e1f6717a6f90f8fcede33d802b4d92129c04ba3e3fe3db5b,0x37749341350f4dd57345b37d3d4ca61da1b1bd7e40764735,
  0x57909c3a9b5e,1,0x1da1b12f3bd8246233ab2207ca5cc21282b4ab9bf7e3fb5b,0x56e385382,1,0x1e42b57e45e3c,1,0x5df6737a9c04d92ba2128,1,0x1bb7bb907914dc05e48ba2ba6,
  1,0x1ba9a82,1,0x159d09d47babe4c207e1c0b3e4bdc5d80129e3cba7e47b5b,0x1e1e4a6200,1,0x3c9ab479cbb43d7b5a11a11de32,1,0x4850d2ff8d64d49c4cfdefe07b4,1,
  0x1e1c77c7920b3e4a90a6ccba7bf9e47dc5d80129b5be33e3d,0x1e1e4a77ad674797beebd1e53e501040fe124123d93d95e4e,1,0xbe2be01d4124128206113e33bf80c5e1c0b2ba7c06793b5b,0x8db069d09127131838d0b137d45d47babe4c997be7d947bf,0x129fc7dc41b99abdb2f4e2667d0c9c01acd126b2,1,0x1cf9ddfcbcbc47ae1a8104128207bf80c4ba60b3c06793b5b,0x8a21dc8ec6bc15bd07835839137d45d47babe4c091d93d99,0x4bdaabbde3b2670,
  1,0x4a5e1f66b7a0791bfddc3db95d40f8128793e1c0b2ba6,1,0xfec7bde56be03d7e5be59b5be1411de33e3c10610c111e55,0x1bcbbd2791d19d655bcfee,1,0xffb0d4fbfc055bf5c0d92ba3e5c6d0ba7bf8129b5be3de55,0x1aa88fd4fd069e1f137babe1de4c0ce48cba96737a82ac2cf,0x2438cdbba1ce,1,
  0x4a42f30ef01f5c2d53d7e2b2128794,1,0xd9b1ccda1dc08924a3e1e,1,0x1a2f013773d2fd4f37bd48c0ec121a0158141c04ba3b5a,1,0x1c05bc0c88d92ba2d24128207e15e3c10be55bf6795e5fb5b,0x3a3e1330e2422234b13bfbba1ce18faa873be63e65e60,1,0x1bbfbc4,
  1,0x11225bd144d23731089086117e33d12207b5a,1,0x1d53c06fbafbc7920b00afe66795bf62b9e5fe55b5be33e3d,0x6da6de2f270bb2c2b30eb019cfbbecba5cdfc0377dc59c51,0x12c9e6a22f34708bbc21a3e6857c3b4e847345de4a66c80bf,0x561418,1,0x1bc1e68,1,
  0x11b9db5db3e6f08d1529c9c06792036070,1,0x1e65e6210be60641e46795bf7e3cd93e71e6c129b5a,1,0x1e4a27a2769cde73e71e6de3db5a,2090,0xab9d7dda3446ad3bf6d61e2ead60c007be7411de32129b5b,0x3d67b07c05d5e70baabceba563d77cba20f9c23c2bc04,2096,0x15e,
  2108,0x160,2156,0x162,2220,0x164,2348,0x166,2604,0x168,
  3116,0x16a,1,0x6f5bf7c2bc05bada82ad3d05d3fe2e2740c008e07a0b00b3,0x1ac0fd2ff25d5d7dda2bcf5d363d77d616,1,0xb885d5b9efb4fa3c2b63d77d58d5a3c060b1e762bbbf66b7,0x57639e0cae78,1,0x3a2576,
  1,0x1e7a19f861bbbaa9c042e5e79d7dda3ce5caa0b5e766b6,1,0x3ce123072c7570ec7dbba187ab5aa89a8b87c055c95fbbf7,0x495b5dde3d9fdefdaab00f0eef669c0ffd89dc8adb071861,0x1a84fdc4d05d8
]
noncomputable def rup13 : List ℕ := [
  1,0x4abe1e2f22b30eb019c59c51c07e7e93012de7c0b5e77bf6,1,0x1b9efb4fa358d5a3c07bf6,1,0x1bd7ab223085d70ec7daa9c05e82950109e800b5bf6,1,0xca21a6a26aed1688e6d2f16bbd8231ab20b02bbbf60c7e85,0x5d517719a1f813657dd214e3578aabd6d5855350a685c,1,
  0x1cbbc9837dc9fb61b5e8694194e3578cac1a6,1,0x46d0f2fcfb61155125b2fbb3bdc57d4e3578,1,0xaaa968953dd290be8494fdd6950020da91dc054dad1dbe87,0x1534d32d36d3116bbdbe88aec0b20b48d7bf66b60c40c6a25,0x1c05bb7e6fbbbbc68ce1a3e8a8ca8eb584,1,0x1aa883cca7bda231e8c1140f1dd7dd31dc951e860c7e840b5,0x1b9e780fb4fa2,
  1,0x1c05e83aa8108c7cb5685d0a9bd60c7ab20b5bf627de8e,1,0x1bc3c04f51bb7bbbd6fd6c8cc8e6d2f16be90279e8e0b48d7,0x1e6e,1,0x1300ac2d3c0508ab4066fd13bf9e92c6e0bec500d084c651,0x10310949e6e5c326bbcbd772575a9b6c85523b9af60748f53,0x438416436867010,1,
  0xc8708bd15d1284dbc21a3e6fe1c2780b28d677dbf9e93c05,0x214451a830e310e68212e1fa1e0c60b40f54b3caee84ec83,0x151b52dcd6b3fe9401002f8eaa0aa29133d3bd3c8bb135bab,0x4b24c99959299b79486fc266155080f5ef5c,1,0x1a8383ac600c484dbc21a3e6e0b28d7e92,1,0x1a82c6183a0b3e92,1,0x4565b8,
  1,0x1d1284c1bc1a2197bc6a68b3d1c0931e99e960b28d7e93c05,0x1e9d7b77fc1b2179a828c3e9a1fc1e5d14
]
noncomputable def rup14 : List ℕ := [
  1,0x1c442535775d726c1db9cf5a66e1de,1,0x1db89302788c3baa219e6fe4d08c25de9fc040b28d7bf9e93,0x68512b128a689327466cc11a0f4c6183ac5cd8fbc71c1dbb,0x73665e8b08c6f6752552bcd8b43ea0d06a40a62d09065063,0x48090845c37949b8b74e18f793c220134,1,0x1bf1c4fc07bf93cb34d36218622331821bbbbaa80b5e93ea3,0xa581def25546b4cf6a7503a1b10d1be77cebcd2a47c5618f,
  0x1b9c,1,0x4610d4fc28c20afbf9c07bbbaa80b42cdc2c2abc25ea3e92,583,0x13cbbba18e187c57c25c2daa9cd3c07ea3cebbf9e93e760b5,0x634f1e69a6a0f70f735503a1ea5b10d1ac7dea731822221b,0x1db9985e9c72972ae9a0,1,0x5e64c2f73ce9de1d9db11c4fc573cbcebd382b8cf2,1,
  0x98c8967021b30f7462236dc242204073d5d7a6697d522d5,0x5c5d33d6672e8cf3cba82a6c41bbf62fe2fc,1,0x17d944e69752930f93f692d1bd522d424222221a072c60205,0x1aabd57d551468ccd18aef86069dbf9eabea94659b994b987,0xaf71e3193d96d622c31e6abfd859931dedb84bfdd8306897,0x36a4ad47ddc6,1,0x1bbbaa8,1,
  0x1bb9ead7597236c36fc0735d75fe0dc0980bdd8d77a69dbf9,0x5d5da1d7b63b420c76c72838f434fcf4073e14e14ac88205,0xf3e59e5a640842a85086c,1,0x1bb97597236c36fd5d75fe09964d6900bc0720ddeafc05ead,0x1eb05b57c777b77269ca45bf8c882046a4b877d978ecf2697,0x4088708525bdd51d30bb0c794fac7a83c73c740b2bccbccd,0xf3c5a659e42a,1,0x4185a2,
  1,0xc7deb35e56656d9741bb80dc0bdeafc04072098c88205ead,0x1eb47422fc,1,0x39fe7a76266c,1,0x142338a2ae2eef026b7bf736f370b14a6dc07cc6a00204a69,0x56fcc5ca7eb8,1,0x1a1dcabb80cef31bf8285ba61e7cb7a8269debbeb6c60205,
  0x13a9789d4b5c55ce998b7269fc53bee2b2073eadc06bb2099,0x19349351c5e1e5c0583825869452bae,1,0xf31ba60aba83cebbf869c19febabb3eb6072098c60205ead,0x144a695bfc2ef2a8bcb5a14057f9c4dd71ebc04fd90256bdd,0xf5dcdc5ce589b118ad8875e360e,1,0x1ceaa142b820407bd40bd2a2513ad0a099d38219ebfc06a69,0x5a842e72776973a39ef65cddb113c8695bfc2efc4dd22,1,
  0x20566e219dca2b807b13ad0bd398368bdd408bfd42099ebf,0x2dd7af789c6dc68b7269f108f066bbc53bee2b3ec0072c61,0x4b25b0448cc67ec96003f1bbdb4d93e1e8743063028802e3,0x3adbaa76666e,1,0x1c4fc56697c042e5ec207aa15d41d382b8219ebe072098205,0x593ea83eac1abe99b994b693650b86,1,0x14f9eafb9e6a069b14af9efad5af593c25c2ca6dbf9ec5c05,0x146,
  1,0x83eb2dbb9eae,1,0x1ab2d359868d021bec869dbf7ec6697c040c7ec4,2104,0xd92278185e68bb2beca69c07eca8c20c5ec4c88204098073,0x1a82077ba7d5fd608d422e03c90212aa25bc6d8fdb7db51c3,0xa6fcfbbeca6bcdfc02aad4e3578aef2efc58e9ce9e69dbf7,0x59a4043c43e27741ba79a7c219479e7cc57c694,1,
  0x1bd9ab2,1,0x1ea053b9ce98e90181c03c2bbedc23c0614814d34735bbf7,0x11603f058e3e12c92d67c27cc7d8800231dd1dcfbdbecccab,0x1aa4,1,0x1b9a9d49e4e5ee591d91d6dad986db3bf6,1,0xcab162d30231ecdab3ed1bf7c03c2bbedc23c0614414814d,0x1aa51603f058e3e07d88007c27ccca0ca52c92d763f0a2,
  1,0x1cc62b5c51c59bf7c03dbdd636097e9c2bbedde5d73c23c07,0xf3af186a86d45e65ccedaf0b1431991f9171ece17fed20c7,0x56e,1,0x1b9ce98e90,1,0x27dab2ab0a94d35ed5befc59c51c23c2bbf62ba2b60c7c07,0x34bed13ebed61f2a4935b3474033a6caa1b01a610fbdadb3,0x846926861578a1eae3d1ddcc7ee9e09de65064e07c01fb4b,
  0x1b604b8428954,1,0x82eb15ba7e4c8c2,1,0x1ac03d8,1,0x1d93d94d92d5a9c8d5e90318a25deda0c48c2781c07bf9ed9,0x187908308484b734c887040fe6e81236215f5bc3e69183181,0x7ba3ddedc3d06334cc56235ba82682ae2ab75c75f864a82f,0x1c4cfc6,
  1,0x1e9c458,1,0xd92279e4de686850d11071881a3edfbf9ed8781c060c48c3,0x18797b9800ceecd9d07d08c5c184178f26f28731ba60abbc7,0x1c4c454885ee1a64324a1e9fe64a6304506706671bd1bf941,0x8a6,1,0x2aa2ccf9f0d4facfc3c4f5af593c25c2dbf88c3c046a5ee3,0xddeaeb8a461b9e,
  1,0x6b5c37c0ab9bc7fbfdc43c01c67bf1d2dcffc89c55bf7ee5,0x17956575df5960dc0bc2e62e9c04b827710ddee3bf5c6bc21,0x848669abbee04677e68d31160d57be782b90b8f5a6785b9f,0x40c,1,0x1aa9ee7c9fc882ca0c3c046a5ee22b5c55bf7cafc6bbf1ee5,0x56e372a729fd4212f940f14a8d024283f0770781cfeae,1,0x1bf7ccfc67c5bc03bf5c6bbf1ee42a9c29c05ee22bdc31ee9,
  0xa034212f943714a8d024283f0770781cfeafaa80c26a42b5,0x56e38aa7e,1,0x1bf5c0b0ddbfc771c6bc67c55bf02e62e9c05ee2b83bf7ee5,0x16055b00dc0bdeea2c02be6bfc5bc83c45c31595c29c03ee9,0x1a81ee04798068e97eb0f80d6fa8b8cfa6b8f5a9b9f7dd697,0x42dbde862672,1,0xc60d6b77b9f59b5b20ddc05beefaab83bf7ee5c4beedee3,0x1c022e9bfe2f9bfa319be7c960bdaadc935ee0f0f9de10b75,
  0x1622afd5d158b0fc3042da6befe7c5bc7dc49c87c39c29dbd,0x4e04b1a808fe6fa47858a8c96032b7806,1,0x4b85e2,1,0xbc0c62e82bab83bf7ee4fabc962f7bfbc93befeedc05ee3,0x1c5fc8bc346b5c01eefe10ade772b741320f1b9f59b5b20dd,0x1ab04724668b2fa15f77bea93d375dd793d5bdacb7958fc85,0x1ef11e568f7ca,1159,
  0x16516309dc8d021b077eafaa9ef3c4beecb83bf7ee5c05ee3,0x5923ed692
]
noncomputable def rup15 : List ℕ := [
  1,0x4d75aa319c78711c3b595c97c06b83bf7de0dc8b7230dbf3,0xfb2cf5115b9e,1,0x1ca8dc9de030c294be44b5dac2e2272271ef02bbbf66b6bb7,0x1ce17e9609de5c59c41c23c05ef5dbc9cbdc692dc35c33c71,0x1e7af4e6f5edc3dabded6c2584c8707322,1,0x12049b633b9e6e495a0f02bab83bf7db1c3eb93c3ddaddd9,0x959d9e4835b0,
  1,0x1bf628c273befc702e2307dc06a5c07c3e6a3bffc3ddaddd9,0x13742ac3182c3c45c5bc83595791653c29c8dc31dbdc022bb,0x11b6accdbbddad8bef941b774a5b77f428956928801a87395,0x48e4ce3609e9643112712,1,0x1c70307db1c3fce02cbd75c89bffc3ddaddd86c1c43c002e3,0x4c690c49bab8c003ba7091b6af1ddad8aac4b6c27030c,1,0x1db1c07c3dc3f3a3dac2e22702bab8299dbf628c296307dd9,
  0x1379d756957dbde5392b9bc63c89c21c01efa6a26a4b93bff,0x4bf635b9e70292c0f1efc6745b445141d776a4ccd8929a87,0x92bd9e486b7c0fc,1,0x4d7b9e711dc75a4b9bc47c2fc00b83de0dc8b7230dbe9ded,0xcf5114776,1,0xdc9de030c2944b7efebc7dd830629628def62bbbf66b6bb7,0x7062efc7d7e9609c87dbdc03f01de5bec9d095bc13c11ca9,0x1e7af4e6f5ac03debded6c2593224c8,
  1,0x1bee2b27f022d02b029cf2d3568b688c1cc1815414cb83bf7,0x1016d94786b92b8e115b9fe2e78c778db2b72c1ec21ab27ef,0x4ab952,1,0x1bdbab3d6bd1e086080,1,0x3d27a87b7c1cbdabd8feafe8,1,0x197d97adb227dbd7f075f361bd1fd6abb0ade0cc086080bb7,
  0xf0cefa701ac1f08153568b58db005e02802675af7b5fabd3,0x35e6d2711c50,1,0x1bee2b289e1a1103101cf4cab7c97c6ce4ce01fa1f2b83bf7,0x10e8d94786b92b8e115b9fe2e78c778db2b72ce6ce9ecc89b,0x4ab950,1,0x6b7e2e94997a94d97cdb11d4db5e11f03f07bf7f05f0cdb3,0x397e12f594b598554e85acad0ac8590a4caa,1,
  0xdb094c9491d5e2f97d97adb4db26b7e11f03f07bf7f05f0d,0x397e12f534af54ed308e4d3716516f166d35bdbf0e,1,0xca6caad30d37164d35ecdab3f11e11f03f07bf66b7f05f0d,0x397e12f0074af1ef6a,1,0x10ab0a2858caa1a6286f94cd010a75bcec7581e0b60f93f13,0x4d0afa496055566b20c6b8db925d1f9c996af82ac0ca309f,0x1a2f11d13dbb5a84,1,
  0xf7cac316116c8e2d34231bd7f14b5acd1cecf94f92759f13,0x1bfdb2fbb3b1e496b1ed158db92595af6b156,1,0x1f03f0bbf7f05f0c,1,0x10a75bcec75800ada6134b5aff4fd5988f95f16f93f13f19,0x94af8675ef7ccfed0eb5d567561cf22b60ca0e7f14daab61,0x1ba073290471e8f25a45ae4404217176e976973adaf0cf097,0x59a405bae,835,
  0x94e75b988b5ab60dabdd5cedf17f14f94f92759f19f122bb,0x10c108f1d374b76f986dacf88760f7ff1afd4ff41361e275d,0x5d448a90e8fa5a45ae4404216eb71a,3202,0x1bf8,3236,0x1dca,3220,0x1d68,3212,
  0x1d1a,3208,0x1cea,1,0x1e12398,1,0x1ba7e4c,1,0xc58b10cd0ac38db92579d066c60c5e1b272e0ce0abf1fe4d,0x5c446915115a04e1025d8496,
  1,0x14b2efead9e2fe13b1131f3c6d60284257f20214750,1,0x15e74ccf2872a72e0ced6028425da83f1e17c179f22214751,0x46914fbd004e1e659c9381a4d5cb1970ea06d5b6ed71ebb7,0x5c4,1,0x1e1204e19ed5d4ccf2872a72ed61a83f1e214750725f24,1,0xa18e7d311321e133c628425c256,
  1,0x1b1006a274c5b6f6f2c72fe4df28c60179f26725f24214751,0x396,1,0xf62c5f6f779c724c601b272e0ce0abf21f1fe4c214751f2b,0x5c446bbd1ba4bc2a9082a85427a276,1,0x1e5cb7cb9a82b4274c184f57530d6025df2ccf621474bf2b,0x1e9c1e8202,339,
  0x17857fb7f55300ce0aa25da83f1e179f2e74a0d00bff2a215,0x1e9c74d7b4,1,0x4425ae,1,0x1f3176ef280aad6134425762025c,1,0x687344257620683530a38f56d602e5a83f3376874a25c179,0xeb8e5be206697a8f1b9df30d5cd06a40,1,
  0x1bc0d8f87712bf35a83f33769734f56f5474a17825cd60,1,0xd09a838e1d8f8e318519118f186f28900178d61314257f37,0x415bd5b117296d08e008e8b894206a0c8d28d9aa0ec0abbf,0x1bcc,1,0x1f308f007b768d0621931534425762025df3604e97ad5df39,0x1b9eb7efb0fa5c1ab70b800e1ce10cb76f0cdd28315be3b10,1,0x1768433d25760a2770ff3272a72fa83f3abd4d6025c17817d,
  0x1eafbb9c2621bd16,1,0x630a770c8aa10c6cb6cb81dc03fd2686d768219f1ff3c179,0x1b9c432a633e6a25760f2672a12c17c68672fbaaa406bfd25,0x6b4335d16
]
noncomputable def rup16 : List ℕ := [
  1,0x14c7cb5cb2b13f3ecb7769d2430e1dc21872fbabf1ff3c179,0x4cbbc9a808d8d419019aacf1d3c1ac74e70c76b12f13a8ba,1,0x1d0fc57bcbbce752b148dcd0b13ab12da00abbabf1ff3c179,0x1f3043f12c1aff40125cb4035d3c8bbd23619341c5272e,1,0x7528dcb14d0a72811f13ada1cb4b120aa72fbabf1ff3c179,0x6c5aa46c1bfb63968765f69eb93c19c1fc57c53bfdbcbbcf,0x943aae757b383428e13e3398b16a62d09f42,
  1,0x4a65de,331,0xa25760d04f2872a12df45f4072f66fbaa219f1ff3c17c179,0x1f471791c85a81e607a430b18d06,2612,0xcf6,1192,0x1448,3112,
  0x1484,2216,0x1458,1,0xf6db1f943bfc8df01d01b66d667db0d92,1,0xf55b113173c8a3aa5fbfc2efc95c91c4dd7e2b22ebdb0d93,0x1b9ca38a4aa52f56,1,0x17430edbfcf6f15892f0f17a2cdf7a4cddf47f4bf48d93db1,
  0x1bca,1,0x1c6dc69799bfc2c979bc051588910f50f17a288f7a8cdecdd,0xf75e9c5d9b1eef90fb119da9d86cce,1,0x1f464a5f4df4e,1,0x1d7f0204a0c1366df51f4ff4c,1186,0x183bbaa2186d06fde4ddc5dc2d92d6093e0aad9b963dc1f53,
  0x1bbfbc04a865222f7a4ad0af46888c01a36f618566f12b129,0x1b5c6e1d82362,1700,0x27a,1,0x56e380,1,0x1f5473b424b4af78f74b4fca3c81cc1c7a6a4e69c4dbefbfc,1,0xec8a913cb15ad2bbd1f1db11b1ff56e7a2e5c05c4dbefbfd,
  0xc8f092b0a,1,0x385f549d69e7427f58e686a5cc1ca360bc4dc7bc81befbfd,0x6ca1246d610544346d43d461416af9cb472bcc873af44f47,0x1ac07b87a256035256435c,1,0x12dc672665e9d7bdc27c07789c4fbfd803c0dbedbf1c69f5b,0xf2e72f4f0f38738b24383f54e80e51c09cc69d7ca32cd2eb,0x32031fb9b30a1be9a13072d072cf2a,1,
  0x5ec4dc6a7de9388eaca78060044,1,0x1bcbbd1548c906d0078,1,0x2a00df5df5f802319c0dc9bbedc4fbf1c09c69f5bf61bfd,0x5ec4ddde6e652fa,1,0x1be5be0,1,0x1f644d9d2ab6edbee6666266000dc9c,
  1,0x1f54f16eb4,1,0x5ec4dc,1,0x17bbdc7805c7dc75bea311f63f61c6dcc7789c4fbf1f5bbfd,0x1bcdb1e8568df9d1f6bf69f67e9dcc1476,1,0x1bcdb1e8568de,1,
  0x1dc7c9f805c75c9dbea3102c5c6d789c4fbf1f5bbfc23bf6d,0x1b5e37af2eea6e62f33f6ba844d79d1f6fee14777ba,2371,0x1c27c9bc85bedf7023df6d789c07c09c4fc69bf1f5bbfc2c5,0x5e047a4d64af61f96df6fe9d40b8034757bc3183162edc0d,0x1b5eef0f14e60f2cea45d1a84,1666,0x1bfe,1672,0x1ce0,
  1176,0x13c8,1168,0x1316,1080,0x1360,184,0x134a,1219,0x1c52,
  1417,0x1b10,2852,0x1de0,595,0x74a,1225,0x39e,199,0xa6
]
noncomputable def rup17 : List ℕ := [
  1095,0xb6,2356,0x17de,2099,0x5e64c47079b994ab3af2074cf22,562,0x1cdc,114,0x1cda,
  586,0xb40,568,0x1f4,120,0x1de,312,0x682,0,0x1b9c
]

noncomputable def allSeeds : List (ℕ × ℕ × List ℕ) :=
  [(0, 14, s0_0), (1, 14, s1_0), (2, 10, s2_0), (3, 20, s3_0), (3, 20, s3_1), (4, 20, s4_0), (4, 20, s4_1), (5, 24, s5_0), (5, 24, s5_1), (5, 24, s5_2), (6, 24, s6_0), (6, 24, s6_1), (6, 24, s6_2), (6, 24, s6_3)]

noncomputable def allRups : List (List ℕ) :=
  [rc0, rc1, rc2, rc3]

noncomputable def seedSt : Store × ℕ := loadAll allSeeds (.emp, 0)
noncomputable def rupSt : Store := (loadRups allRups (.emp, 0)).1

private abbrev u0 : ℕ := 1 <<< litC true 15 false
private abbrev u1 : ℕ := 0x8000000000000000000000000000000080000000000000008000000000000000000000000000000000000000000000008000000000000000800000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000008000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000800000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004110100010000000
private abbrev u2 : ℕ := 0x8000000000000000000000000000000080000000000000008000000000000000000000000000000000000000000000008000000000000000800000000000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000000000000080000000000000008000000000000000000000000000000080000000000000000000000080000000000000800000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000800000000000000080000000000080082000000000000000000000000000000000000000008000000000000000800000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004110100010000000

set_option maxRecDepth 2048 in
private def chk0 : PLift (runChunk seedSt.1 rupSt 0 u0 [rup0, rup1, rup2, rup3] = .cont 157 u1) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 2048 in
private def chk1 : PLift (runChunk seedSt.1 rupSt 157 u1 [rup4, rup5, rup6, rup7, rup8, rup9, rup10, rup11, rup12, rup13] = .cont 569 u2) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 2048 in
private def chk2 : PLift (runChunk seedSt.1 rupSt 569 u2 [rup14, rup15, rup16, rup17] = .done) :=
  ⟨by decide +kernel⟩

end BorsukCert

namespace OAI.BorsukNine.FiniteObstruction
open BorsukCert
theorem no_fixed_ten_system {T Q : Family} (h : TenSystem T Q) (h0 : Q fixed) : False := by
  have hst : StValid (coloring T Q) seedSt := loadAll_valid h allSeeds (.emp, 0) ⟨trivial⟩
  have h15 : face 15 = fixed := by decide
  have hu0 : ∀ v, u0.testBit v = true → ¬ Hits (coloring T Q) v := by
    intro v hv
    rw [u0, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hv
    subst hv; rw [hit_litC, h15]; simpa [family] using h0
  exact chain3 hst _ _ _ _ _ _ _ _ hu0 chk0.down chk1.down chk2.down

theorem no_ten_system {T Q : Family} (h : TenSystem T Q) (hQ : ∃ S, Q S) : False := by
  obtain ⟨S,hS⟩ := hQ
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq fixed S (by rw [h.tetra_card S hS]; decide)
  exact no_fixed_ten_system (h.relabel e) (by simpa only [he] using hS)
end OAI.BorsukNine.FiniteObstruction

theorem OMA.solution : OMA.R_Borsuk_borsuk_conjecture_not_of_nine_le_R1_H1_R1.H3 := by
  rintro T Q ⟨hc,hd,hp,hb,hm,hn⟩
  exact OAI.BorsukNine.FiniteObstruction.no_ten_system ⟨hc,hd,hp,hb,hm,hn⟩
