import OMAStatements.S_mo_463555
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_463555

lemma iso_of_pw {α : Type} (s : Set α) (a b : α → ℕ) (f g : ℕ → ℕ) (hf : Primrec f)
    (hg : Primrec g) (h : ∀ x ∈ s, f (a x) = b x ∧ g (b x) = a x) : IsoOn s a b := by
  refine ⟨f, g, hf, hg, h, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, ((h x hx).1).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [(h x hx).1, (h y hy).1] at hxy
    rw [← (h x hx).2, ← (h y hy).2, hxy]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨a x, ⟨x, hx, rfl⟩, (h x hx).1⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [(h x hx).1, (h x hx).2]
  · rintro _ ⟨x, hx, rfl⟩
    rw [(h x hx).2, (h x hx).1]

/-- decode with default. -/
def decD (α : Type) [Primcodable α] [Inhabited α] (n : ℕ) : α :=
  (Encodable.decode n : Option α).getD default

lemma decD_primrec (α : Type) [Primcodable α] [Inhabited α] : Primrec (decD α) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

@[simp] lemma decD_encode (α : Type) [Primcodable α] [Inhabited α] (x : α) :
    decD α (Encodable.encode x) = x := by
  simp [decD, Encodable.encodek]

lemma iso_of_local {α : Type} [Primcodable α] [Inhabited α] (letter : α → ℕ)
    (code : List α → ℕ) (hL : LocalOps letter code) (fl gl : ℕ → ℕ) (hfl : Primrec fl)
    (hgl : Primrec gl) (hl : ∀ x, fl (letter x) = Encodable.encode x ∧
      gl (Encodable.encode x) = letter x) :
    IsoOn Set.univ code Encodable.encode := by
  obtain ⟨put, size, read, hput, hsize, hread, eput, esize, eread⟩ := hL
  refine iso_of_pw _ _ _
    (fun n => Encodable.encode ((List.range (size n)).map (fun i => decD α (fl (read n i)))))
    (fun n => (decD (List α) n).foldr (fun x acc => put (gl (Encodable.encode x)) acc) (code []))
    ?_ ?_ ?_
  · refine Primrec.encode.comp (Primrec.list_map (Primrec.list_range.comp hsize) ?_)
    exact (decD_primrec α).comp (hfl.comp hread)
  · refine Primrec.list_foldr (h := fun _ p => put (gl (Encodable.encode p.1)) p.2) (decD_primrec (List α)) (Primrec.const (code [])) ?_
    exact hput.comp (hgl.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  · rintro xs -
    constructor
    · congr 1
      apply List.ext_getElem
      · simp [esize]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        have hi : i < xs.length := h2
        rw [eread xs i hi, (hl _).1, decD_encode]
    · simp only [decD_encode]
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.foldr_cons, ih, (hl x).2, eput]

lemma local_of_iso {α : Type} [Primcodable α] [Inhabited α] (letter : α → ℕ)
    (code : List α → ℕ) (hI : IsoOn Set.univ code Encodable.encode) (fl gl : ℕ → ℕ)
    (hfl : Primrec fl)
    (hgl : Primrec gl) (hl : ∀ x, fl (letter x) = Encodable.encode x ∧
      gl (Encodable.encode x) = letter x) :
    LocalOps letter code := by
  obtain ⟨f, g, hf, hg, hfg, -, -⟩ := hI
  refine ⟨fun p n => g (Encodable.encode (decD α (fl p) :: decD (List α) (f n))),
    fun n => (decD (List α) (f n)).length,
    fun n i => gl (Encodable.encode ((decD (List α) (f n)).getD i default)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hg.comp (Primrec.encode.comp (Primrec.list_cons.comp ?_ ?_))
    · exact (decD_primrec α).comp (hfl.comp Primrec.fst)
    · exact (decD_primrec (List α)).comp (hf.comp Primrec.snd)
  · exact Primrec.list_length.comp ((decD_primrec (List α)).comp hf)
  · refine hgl.comp (Primrec.encode.comp ((Primrec.list_getD default).comp ?_ Primrec.snd))
    exact (decD_primrec (List α)).comp (hf.comp Primrec.fst)
  · intro x xs
    simp only [(hfg _ (Set.mem_univ _)).1, (hl x).1, decD_encode]
    exact (hfg _ (Set.mem_univ _)).2
  · intro xs
    simp only [(hfg _ (Set.mem_univ _)).1, decD_encode]
  · intro xs i hi
    simp only [(hfg _ (Set.mem_univ _)).1, decD_encode, List.getD_eq_getElem _ _ hi]
    exact (hl _).2

lemma word_pw : ∀ x : ℕ, id (id x) = Encodable.encode x ∧ id (Encodable.encode x) = id x :=
  fun x => by simp

lemma reasonable_iff (a : Numbering) : Reasonable a ↔
    IsoOn Set.univ a.word standard.word ∧ IsoOn Set.univ a.seq standard.seq := by
  constructor
  · rintro ⟨h1, h2⟩
    have I1 : IsoOn Set.univ a.word Encodable.encode :=
      iso_of_local id a.word h1 id id Primrec.id Primrec.id word_pw
    refine ⟨I1, ?_⟩
    obtain ⟨fw, gw, hfw, hgw, hw, -, -⟩ := I1
    exact iso_of_local a.word a.seq h2 fw gw hfw hgw fun x => hw x (Set.mem_univ _)
  · rintro ⟨I1, I2⟩
    have I1' : IsoOn Set.univ a.word Encodable.encode := I1
    refine ⟨local_of_iso id a.word I1' id id Primrec.id Primrec.id word_pw, ?_⟩
    obtain ⟨fw, gw, hfw, hgw, hw, -, -⟩ := I1
    exact local_of_iso a.word a.seq I2 fw gw hfw hgw fun x => hw x (Set.mem_univ _)

lemma iso_univ_id {β : Type} [Primcodable β] :
    IsoOn (Set.univ : Set β) Encodable.encode Encodable.encode :=
  iso_of_pw _ _ _ id id Primrec.id Primrec.id fun _ _ => ⟨rfl, rfl⟩

lemma std_reasonable : Reasonable standard :=
  (reasonable_iff standard).2 ⟨iso_univ_id, iso_univ_id⟩

lemma inj_of_iso {β : Type} [Encodable β] (c : β → ℕ)
    (h : IsoOn Set.univ c Encodable.encode) : Function.Injective c := by
  obtain ⟨f, g, -, -, hfg, -, -⟩ := h
  intro x y hxy
  have := congrArg f hxy
  rw [(hfg x (Set.mem_univ _)).1, (hfg y (Set.mem_univ _)).1] at this
  exact Encodable.encode_injective this

lemma iso_compose {β : Type} [Encodable β] (s : Set β) (c e : β → ℕ)
    (h1 : IsoOn Set.univ c Encodable.encode) (h2 : IsoOn Set.univ e Encodable.encode) :
    IsoOn s c e := by
  obtain ⟨f1, g1, hf1, hg1, e1, -, -⟩ := h1
  obtain ⟨f2, g2, hf2, hg2, e2, -, -⟩ := h2
  refine iso_of_pw s c e (g2 ∘ f1) (g1 ∘ f2) (hg2.comp hf1) (hg1.comp hf2) ?_
  intro x _
  simp only [Function.comp_apply, (e1 x (Set.mem_univ _)).1, (e2 x (Set.mem_univ _)).1,
    (e1 x (Set.mem_univ _)).2, (e2 x (Set.mem_univ _)).2]
  exact ⟨trivial, trivial⟩

theorem sol463555 :
    Reasonable standard ∧
    (∀ a, Reasonable a ↔
      IsoOn Set.univ a.word standard.word ∧ IsoOn Set.univ a.seq standard.seq) ∧
    (∀ a b, Reasonable a → Reasonable b →
      Function.Injective a.word ∧ Function.Injective a.seq ∧
      ∀ L : Set Word, IsoOn L a.word b.word ∧
        IsoOn {xs | ∀ x ∈ xs, x ∈ L} a.seq b.seq) := by
  refine ⟨std_reasonable, reasonable_iff, ?_⟩
  intro a b ha hb
  obtain ⟨A1, A2⟩ := (reasonable_iff a).1 ha
  obtain ⟨B1, B2⟩ := (reasonable_iff b).1 hb
  exact ⟨inj_of_iso _ A1, inj_of_iso _ A2, fun L =>
    ⟨iso_compose _ _ _ A1 B1, iso_compose _ _ _ A2 B2⟩⟩

end OMA.S_mo_463555

theorem OMA.solution : type_of% @OMA.S_mo_463555.main := OMA.S_mo_463555.sol463555
