import OMAStatements.S_mo_426012
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_426012.PreAbCat

variable {k : Type} [Field k] {C : PreAbCat k}

instance instZeroHomX (C : PreAbCat k) (X Y : C.Obj) : Zero (C.Hom X Y) := ⟨C.zero_hom X Y⟩
instance instAddHomX (C : PreAbCat k) (X Y : C.Obj) : Add (C.Hom X Y) := ⟨C.add⟩
instance instNegHomX (C : PreAbCat k) (X Y : C.Obj) : Neg (C.Hom X Y) := ⟨C.neg⟩

instance instAddCommGroupHomX (C : PreAbCat k) (X Y : C.Obj) : AddCommGroup (C.Hom X Y) where
  sub f g := f + -g
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := C.add_assoc
  zero_add f := by
    show C.add (C.zero_hom X Y) f = f
    rw [C.add_comm]; exact C.add_zero f
  add_zero := C.add_zero
  add_comm := C.add_comm
  neg_add_cancel f := by
    show C.add (C.neg f) f = C.zero_hom X Y
    rw [C.add_comm]; exact C.add_neg_cancel f
  sub_eq_add_neg _ _ := rfl

theorem zh (X Y : C.Obj) : C.zero_hom X Y = 0 := rfl

theorem ra {X Y Z : C.Obj} {f : C.Hom Y Z} {g : C.Hom X Y} {h : C.Hom X Z}
    (e : C.comp f g = h) {W : C.Obj} (x : C.Hom W X) :
    C.comp f (C.comp g x) = C.comp h x := by rw [← C.comp_assoc, e]

@[simp] theorem cid {X Y : C.Obj} (f : C.Hom X Y) : C.comp f (C.id X) = f := C.comp_id f
@[simp] theorem idc {X Y : C.Obj} (f : C.Hom X Y) : C.comp (C.id Y) f = f := C.id_comp f
@[simp] theorem cassoc {W X Y Z : C.Obj} (h : C.Hom Y Z) (g : C.Hom X Y) (f : C.Hom W X) :
    C.comp (C.comp h g) f = C.comp h (C.comp g f) := C.comp_assoc h g f
@[simp] theorem comp_add' {X Y Z : C.Obj} (h : C.Hom Y Z) (f g : C.Hom X Y) :
    C.comp h (f + g) = C.comp h f + C.comp h g := C.comp_add h f g
@[simp] theorem add_comp' {X Y Z : C.Obj} (h₁ h₂ : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (h₁ + h₂) f = C.comp h₁ f + C.comp h₂ f := C.add_comp h₁ h₂ f
@[simp] theorem comp_zero' {X Y Z : C.Obj} (h : C.Hom Y Z) : C.comp h (0 : C.Hom X Y) = 0 :=
  C.comp_zero h
@[simp] theorem zero_comp' {X Y Z : C.Obj} (f : C.Hom X Y) : C.comp (0 : C.Hom Y Z) f = 0 :=
  C.zero_comp f
@[simp] theorem comp_neg' {X Y Z : C.Obj} (h : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp h (-f) = -C.comp h f := by
  rw [eq_neg_iff_add_eq_zero, ← comp_add', neg_add_cancel, comp_zero']
@[simp] theorem neg_comp' {X Y Z : C.Obj} (h : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (-h) f = -C.comp h f := by
  rw [eq_neg_iff_add_eq_zero, ← add_comp', neg_add_cancel, zero_comp']
@[simp] theorem comp_sub' {X Y Z : C.Obj} (h : C.Hom Y Z) (f g : C.Hom X Y) :
    C.comp h (f - g) = C.comp h f - C.comp h g := by
  rw [sub_eq_add_neg, comp_add', comp_neg', ← sub_eq_add_neg]
@[simp] theorem sub_comp' {X Y Z : C.Obj} (h₁ h₂ : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (h₁ - h₂) f = C.comp h₁ f - C.comp h₂ f := by
  rw [sub_eq_add_neg, add_comp', neg_comp', ← sub_eq_add_neg]
@[simp] theorem fst_inl' (X Y : C.Obj) : C.comp (C.fst X Y) (C.inl X Y) = C.id X := C.fst_inl X Y
@[simp] theorem snd_inr' (X Y : C.Obj) : C.comp (C.snd X Y) (C.inr X Y) = C.id Y := C.snd_inr X Y
@[simp] theorem fst_inr' (X Y : C.Obj) : C.comp (C.fst X Y) (C.inr X Y) = 0 := C.fst_inr X Y
@[simp] theorem snd_inl' (X Y : C.Obj) : C.comp (C.snd X Y) (C.inl X Y) = 0 := C.snd_inl X Y
@[simp] theorem fst_inl'' (X Y : C.Obj) {W : C.Obj} (x : C.Hom W X) :
    C.comp (C.fst X Y) (C.comp (C.inl X Y) x) = x := by simp [ra (C.fst_inl X Y)]
@[simp] theorem snd_inr'' (X Y : C.Obj) {W : C.Obj} (x : C.Hom W Y) :
    C.comp (C.snd X Y) (C.comp (C.inr X Y) x) = x := by simp [ra (C.snd_inr X Y)]
@[simp] theorem fst_inr'' (X Y : C.Obj) {W : C.Obj} (x : C.Hom W Y) :
    C.comp (C.fst X Y) (C.comp (C.inr X Y) x) = 0 := by simp [ra (fst_inr' X Y)]
@[simp] theorem snd_inl'' (X Y : C.Obj) {W : C.Obj} (x : C.Hom W X) :
    C.comp (C.snd X Y) (C.comp (C.inl X Y) x) = 0 := by simp [ra (snd_inl' X Y)]

theorem biprod_total (X Y : C.Obj) :
    C.comp (C.inl X Y) (C.fst X Y) + C.comp (C.inr X Y) (C.snd X Y) = C.id (C.biprod X Y) :=
  C.inl_fst_add_inr_snd X Y

theorem mono_of_cancel {X Y : C.Obj} {f : C.Hom X Y}
    (h : ∀ {W : C.Obj} (g : C.Hom W X), C.comp f g = 0 → g = 0) : C.IsMono f := by
  intro W g g' e
  have := h (g - g') (by rw [comp_sub', e, sub_self])
  exact sub_eq_zero.mp this

theorem epi_of_cancel {X Y : C.Obj} {f : C.Hom X Y}
    (h : ∀ {W : C.Obj} (g : C.Hom Y W), C.comp g f = 0 → g = 0) : C.IsEpi f := by
  intro W g g' e
  have := h (g - g') (by rw [sub_comp', e, sub_self])
  exact sub_eq_zero.mp this

theorem IsMono.cancel {X Y : C.Obj} {f : C.Hom X Y} (hf : C.IsMono f) {W : C.Obj}
    (g : C.Hom W X) (e : C.comp f g = 0) : g = 0 :=
  hf g 0 (by rw [e, comp_zero'])

theorem IsEpi.cancel {X Y : C.Obj} {f : C.Hom X Y} (hf : C.IsEpi f) {W : C.Obj}
    (g : C.Hom Y W) (e : C.comp g f = 0) : g = 0 :=
  hf g 0 (by rw [e, zero_comp'])

theorem IsZero.eq_zero_from {X : C.Obj} (h : C.IsZero X) {Y : C.Obj} (f : C.Hom X Y) :
    f = 0 := by
  rw [← cid f]; unfold IsZero at h; rw [h, zh, comp_zero']

theorem IsZero.eq_zero_to {X : C.Obj} (h : C.IsZero X) {Y : C.Obj} (f : C.Hom Y X) :
    f = 0 := by
  rw [← idc f]; unfold IsZero at h; rw [h, zh, zero_comp']

theorem isZero_zero_obj : C.IsZero C.zero_obj := C.zero_obj_to _

theorem isZero_of_mono_zero {X Y : C.Obj} {f : C.Hom X Y} (hf : C.IsMono f) (h0 : f = 0) :
    C.IsZero X := by
  unfold IsZero
  exact hf.cancel _ (by rw [cid, h0])

theorem IsKernel.mono {X Y Z : C.Obj} {i : C.Hom X Y} {f : C.Hom Y Z} (h : C.IsKernel i f) :
    C.IsMono i := by
  intro W g g' e
  obtain ⟨u, -, hu⟩ := h.2 (C.comp i g) (by rw [← cassoc, h.1, C.zero_comp])
  exact (hu g rfl).trans (hu g' e.symm).symm

theorem IsCokernel.epi {X Y Z : C.Obj} {f : C.Hom X Y} {p : C.Hom Y Z}
    (h : C.IsCokernel f p) : C.IsEpi p := by
  intro W g g' e
  obtain ⟨u, -, hu⟩ := h.2 (C.comp g p) (by rw [cassoc, h.1, C.comp_zero])
  exact (hu g rfl).trans (hu g' e.symm).symm

theorem IsIso.mono {X Y : C.Obj} {f : C.Hom X Y} (h : C.IsIso f) : C.IsMono f := by
  obtain ⟨g, hgf, -⟩ := h
  intro W a b e
  have := congrArg (C.comp g) e
  rwa [← cassoc, ← cassoc, hgf, idc, idc] at this

theorem IsIso.epi {X Y : C.Obj} {f : C.Hom X Y} (h : C.IsIso f) : C.IsEpi f := by
  obtain ⟨g, -, hfg⟩ := h
  intro W a b e
  have := congrArg (fun t => C.comp t g) e
  simp only [cassoc, hfg, cid] at this
  exact this

theorem isSES_of_iso {S E : C.Obj} (a : C.Hom S E) (ha : C.IsIso a) :
    C.IsSES a (C.zero_hom E C.zero_obj) := by
  obtain ⟨a', h1, h2⟩ := ha
  refine ⟨IsIso.mono ⟨a', h1, h2⟩, ?_, ?_, ?_⟩
  · intro Z g h _
    rw [C.zero_obj_from g, C.zero_obj_from h]
  · refine ⟨C.zero_comp a, ?_⟩
    intro W h _
    refine ⟨C.comp a' h, by rw [← cassoc, h2, idc], ?_⟩
    intro u' hu'
    rw [← hu', ← cassoc, h1, idc]
  · refine ⟨C.zero_comp a, ?_⟩
    intro W h hh
    refine ⟨C.zero_hom _ W, ?_, fun u' _ => C.zero_obj_from u'⟩
    rw [C.zero_comp, ← cid h, ← h2, ← cassoc, hh, C.zero_comp]

theorem jh_single {S E : C.Obj} (hS : C.IsSimple S) (a : C.Hom S E) (ha : C.IsIso a) :
    C.JHFiltration E [S] :=
  .cons a (C.zero_hom E C.zero_obj) hS (isSES_of_iso a ha) (.nil isZero_zero_obj)

theorem mkKernel {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} (hf : C.IsMono f)
    (h0 : C.comp g f = 0)
    (lift : ∀ {W : C.Obj} (h : C.Hom W Y), C.comp g h = 0 → ∃ u, C.comp f u = h) :
    C.IsKernel f g :=
  ⟨h0, fun h hh => by
    obtain ⟨u, hu⟩ := lift h hh
    exact ⟨u, hu, fun u' hu' => hf _ _ (hu'.trans hu.symm)⟩⟩

theorem mkCokernel {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z} (hg : C.IsEpi g)
    (h0 : C.comp g f = 0)
    (desc : ∀ {W : C.Obj} (h : C.Hom Y W), C.comp h f = 0 → ∃ u, C.comp u g = h) :
    C.IsCokernel f g :=
  ⟨h0, fun h hh => by
    obtain ⟨u, hu⟩ := desc h hh
    exact ⟨u, hu, fun u' hu' => hg _ _ (hu'.trans hu.symm)⟩⟩

theorem jh_append (S : C.Obj) (hS : C.IsSimple S) {Q : C.Obj} {L : List C.Obj}
    (hQ : C.JHFiltration Q L) :
    ∀ {E : C.Obj} (s : C.Hom Q E) (p : C.Hom E Q) (a : C.Hom S E) (b : C.Hom E S),
      C.comp p s = C.id Q → C.comp b a = C.id S → C.comp p a = 0 → C.comp b s = 0 →
      C.comp s p + C.comp a b = C.id E → C.JHFiltration E (L ++ [S]) := by
  induction hQ with
  | nil hZ =>
    intro E s p a b _ h2 _ _ h5
    have hs : s = 0 := hZ.eq_zero_from s
    rw [hs, zero_comp', zero_add] at h5
    exact jh_single hS a ⟨b, h2, h5⟩
  | @cons Q0 S' Q' rest j q hS' hjq _ ih =>
    intro E s p a b h1 h2 h3 h4 h5
    obtain ⟨jm, qe, jk, qc⟩ := hjq
    have hqj : C.comp q j = 0 := jk.1
    have ih' := ih (C.inl Q' S) (C.fst Q' S) (C.inr Q' S) (C.snd Q' S) (C.fst_inl _ _)
      (C.snd_inr _ _) (C.fst_inr _ _) (C.snd_inl _ _) (C.inl_fst_add_inr_snd _ _)
    have h5' : ∀ {W : C.Obj} (x : C.Hom W E), C.comp s (C.comp p x) = x - C.comp a (C.comp b x) := by
      intro W x
      rw [eq_sub_iff_add_eq, ← cassoc, ← cassoc, ← add_comp', h5, idc]
    set π : C.Hom E (C.biprod Q' S) := C.comp (C.inl Q' S) (C.comp q p) + C.comp (C.inr Q' S) b
      with hπ
    have hmono : C.IsMono (C.comp s j) := by
      apply mono_of_cancel
      intro W g hg
      apply jm.cancel
      have := congrArg (C.comp p) hg
      simpa [ra h1] using this
    have hepi : C.IsEpi π := by
      apply epi_of_cancel
      intro W g hg
      have e1 : C.comp g (C.inl Q' S) = 0 := by
        apply qe.cancel
        have := congrArg (fun t => C.comp t s) hg
        simpa [hπ, ra h1, ra h4, h1, h4] using this
      have e2 : C.comp g (C.inr Q' S) = 0 := by
        have := congrArg (fun t => C.comp t a) hg
        simpa [hπ, ra h2, ra h3, h2, h3] using this
      rw [← cid g, ← biprod_total, comp_add', ← cassoc, ← cassoc, e1, e2]
      simp
    have hz : C.comp π (C.comp s j) = 0 := by
      simp [hπ, ra h1, ra h4, hqj]
    refine .cons (C.comp s j) π hS' ⟨hmono, hepi, ?_, ?_⟩ ih'
    · refine mkKernel hmono hz ?_
      intro W h hh
      have e1 : C.comp q (C.comp p h) = 0 := by
        have := congrArg (C.comp (C.fst Q' S)) hh
        simpa [hπ] using this
      have e2 : C.comp b h = 0 := by
        have := congrArg (C.comp (C.snd Q' S)) hh
        simpa [hπ] using this
      obtain ⟨u, hu, -⟩ := jk.2 (C.comp p h) e1
      refine ⟨u, ?_⟩
      rw [cassoc, hu, h5', e2, comp_zero', sub_zero]
    · refine mkCokernel hepi hz ?_
      intro W h hh
      obtain ⟨v, hv, -⟩ := qc.2 (C.comp h s) (by rw [zh]; simpa using hh)
      refine ⟨C.comp v (C.fst Q' S) + C.comp (C.comp h a) (C.snd Q' S), ?_⟩
      have hv' : ∀ {V : C.Obj} (x : C.Hom V Q0), C.comp v (C.comp q x) = C.comp h (C.comp s x) := by
        intro V x; rw [← cassoc, hv, cassoc]
      simp only [hπ, comp_add', add_comp', cassoc, fst_inl'', fst_inr'', snd_inl'', snd_inr'',
        comp_zero', _root_.add_zero, _root_.zero_add, hv']
      rw [← comp_add', h5, cid]

end OMA.S_mo_426012.PreAbCat

namespace OMA.S_mo_426012.AbCat

open PreAbCat

variable {k : Type} [Field k] (C : AbCat k)

theorem simple_source_mono {S X : C.Obj} (hS : C.toPreAbCat.IsSimple S) (f : C.Hom S X)
    (hf : f ≠ 0) : C.toPreAbCat.IsMono f := by
  obtain ⟨K, i, hi⟩ := C.has_ker f
  rcases hS.2 i hi.mono with hK | ⟨j, _, hj2⟩
  · apply mono_of_cancel
    intro W g hg
    obtain ⟨u, hu, -⟩ := hi.2 g hg
    rw [← hu, hK.eq_zero_to u, comp_zero']
  · exfalso; apply hf
    have h0 : C.comp f i = 0 := hi.1
    rw [← cid f, ← hj2, ← cassoc, h0, zero_comp']

theorem simple_target_epi {S X : C.Obj} (hS : C.toPreAbCat.IsSimple S) (g : C.Hom X S)
    (hg : g ≠ 0) : C.toPreAbCat.IsEpi g := by
  obtain ⟨Q, c, hc⟩ := C.has_coker g
  have hce : C.toPreAbCat.IsEpi c := hc.epi
  obtain ⟨K, i, hSES⟩ := C.epi_is_coker c hce
  rcases hS.2 i hSES.1 with hK | ⟨j, _, hj2⟩
  · have hcm : C.toPreAbCat.IsMono c := by
      apply mono_of_cancel
      intro W a ha
      obtain ⟨u, hu, -⟩ := hSES.2.2.1.2 a ha
      rw [← hu, hK.eq_zero_to u, comp_zero']
    obtain ⟨c', h1, _⟩ := C.epi_mono_iso c hcm hce
    exfalso; apply hg
    have h0 : C.comp c g = 0 := hc.1
    rw [← idc g, ← h1, cassoc, h0, comp_zero']
  · have hc0 : c = 0 := by
      have h0 : C.comp c i = 0 := hSES.2.2.1.1
      rw [← cid c, ← hj2, ← cassoc, h0, zero_comp']
    apply epi_of_cancel
    intro W h hh
    obtain ⟨u, hu, -⟩ := hc.2 h hh
    rw [← hu, hc0, comp_zero']

theorem simple_iso {S T : C.Obj} (hS : C.toPreAbCat.IsSimple S) (hT : C.toPreAbCat.IsSimple T)
    (f : C.Hom S T) (hf : f ≠ 0) : C.toPreAbCat.IsIso f :=
  C.epi_mono_iso f (simple_source_mono C hS f hf) (simple_target_epi C hT f hf)

theorem jh_single_inv {S E : C.Obj} (h : C.toPreAbCat.JHFiltration E [S]) :
    ∃ a : C.Hom S E, C.toPreAbCat.IsIso a := by
  cases h with
  | cons i p hS hses hQ =>
    cases hQ with
    | nil hZ =>
      refine ⟨i, C.epi_mono_iso i hses.1 ?_⟩
      apply epi_of_cancel
      intro W h hh
      obtain ⟨u, hu, -⟩ := hses.2.2.2.2 h hh
      rw [← hu, hZ.eq_zero_from u, zero_comp']

theorem top_fwd {S : C.Obj} (hS : C.toPreAbCat.IsSimple S) :
    ∀ (init : List C.Obj) {E : C.Obj}, C.toPreAbCat.JHFiltration E (init ++ [S]) →
      ∃ g : C.Hom E S, g ≠ 0 := by
  intro init
  induction init with
  | nil =>
    intro E h
    obtain ⟨a, a', h1, _⟩ := jh_single_inv C h
    refine ⟨a', fun h0 => hS.1 ?_⟩
    unfold PreAbCat.IsZero
    rw [← h1, h0, zero_comp']; rfl
  | cons x init ih =>
    intro E h
    cases h with
    | cons i p _ hses hQ =>
      obtain ⟨g, hg⟩ := ih hQ
      exact ⟨C.comp g p, fun h0 => hg (IsEpi.cancel hses.2.1 g h0)⟩

theorem top_rev {S : C.Obj} (hS : C.toPreAbCat.IsSimple S) {E : C.Obj} {L : List C.Obj}
    (hE : C.toPreAbCat.JHFiltration E L) :
    ∀ g : C.Hom E S, g ≠ 0 → ∃ init, C.toPreAbCat.JHFiltration E (init ++ [S]) := by
  induction hE with
  | nil hZ => intro g hg; exact absurd (hZ.eq_zero_from g) hg
  | @cons E S' Q rest i p hS' hses hQ ih =>
    intro g hg
    by_cases hgi : C.comp g i = 0
    · obtain ⟨g', hg', -⟩ := hses.2.2.2.2 g hgi
      have hg'0 : g' ≠ 0 := by
        rintro rfl; exact hg (by rw [← hg', zero_comp'])
      obtain ⟨init, hinit⟩ := ih g' hg'0
      exact ⟨S' :: init, .cons i p hS' hses hinit⟩
    · obtain ⟨t, ht1, ht2⟩ := simple_iso C hS' hS _ hgi
      have hpi : C.comp p i = 0 := hses.2.2.1.1
      obtain ⟨s, hs, -⟩ := hses.2.2.2.2 (C.id E - C.comp (C.comp i t) g) (by
        rw [zh]; simp only [sub_comp', idc, cassoc, ht1, cid, sub_self])
      have hs' : ∀ {W : C.Obj} (x : C.Hom W E), C.comp s (C.comp p x) = x - C.comp i (C.comp t (C.comp g x)) := by
        intro W x; rw [← cassoc, hs]; simp
      have hpi' : ∀ {W : C.Obj} (x : C.Hom W S'), C.comp p (C.comp i x) = 0 := by
        intro W x; rw [← cassoc, hpi, zero_comp']
      have h1 : C.comp p s = C.id Q := by
        apply hses.2.1
        rw [cassoc, hs]; simp [hpi']
      have h4 : C.comp g s = 0 := by
        apply IsEpi.cancel hses.2.1
        rw [cassoc, hs]
        have ht2' : ∀ {W : C.Obj} (x : C.Hom W S), C.comp g (C.comp i (C.comp t x)) = x := by
          intro W x; rw [← cassoc, ← cassoc, ht2, idc]
        simp [ht2']
      refine ⟨rest, jh_append S hS hQ s p (C.comp i t) g h1 ?_ ?_ h4 ?_⟩
      · rw [← cassoc, ht2]
      · rw [← cassoc, hpi, zero_comp']
      · rw [hs, sub_add_cancel]

theorem part1 (hJH : ∀ X : C.Obj, ∃ fs, C.toPreAbCat.JHFiltration X fs) (E S : C.Obj)
    (hS : C.toPreAbCat.IsSimple S) :
    ((∃ rest, C.toPreAbCat.JHFiltration E (S :: rest)) ↔
          ∃ f : C.Hom S E, f ≠ C.zero_hom S E) ∧
        ((∃ init, C.toPreAbCat.JHFiltration E (init ++ [S])) ↔
          ∃ g : C.Hom E S, g ≠ C.zero_hom E S) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨rest, h⟩
    cases h with
    | cons i p _ hses _ =>
      exact ⟨i, fun h0 => hS.1 (isZero_of_mono_zero hses.1 h0)⟩
  · rintro ⟨f, hf⟩
    have hm : C.toPreAbCat.IsMono f := simple_source_mono C hS f hf
    obtain ⟨Q, p, hses⟩ := C.mono_is_ker f hm
    obtain ⟨fs, hfs⟩ := hJH Q
    exact ⟨fs, .cons f p hS hses hfs⟩
  · rintro ⟨init, h⟩
    exact top_fwd C hS init h
  · rintro ⟨g, hg⟩
    obtain ⟨fs, hfs⟩ := hJH E
    exact top_rev C hS hfs g hg

end OMA.S_mo_426012.AbCat

namespace OMA.S_mo_426012.PreAbCat

variable {k : Type} [Field k] {C : PreAbCat k}

theorem iso_biprod_of_split {A E Q : C.Obj} (i : C.Hom A E) (g : C.Hom E Q) (hses : C.IsSES i g)
    (σ : C.Hom Q E) (hσ : C.comp g σ = C.id Q) : C.Iso E (C.biprod A Q) := by
  have hgi : C.comp g i = 0 := hses.2.2.1.1
  have hσ' : ∀ {W : C.Obj} (x : C.Hom W Q), C.comp g (C.comp σ x) = x := by
    intro W x; rw [← cassoc, hσ, idc]
  have hgi' : ∀ {W : C.Obj} (x : C.Hom W A), C.comp g (C.comp i x) = 0 := by
    intro W x; rw [← cassoc, hgi, zero_comp']
  obtain ⟨r, hr, -⟩ := hses.2.2.1.2 (C.id E - C.comp σ g) (by rw [zh]; simp [hσ'])
  have hr' : ∀ {W : C.Obj} (x : C.Hom W E), C.comp i (C.comp r x) = x - C.comp σ (C.comp g x) := by
    intro W x; rw [← cassoc, hr]; simp
  have hri : C.comp r i = C.id A := by
    apply hses.1; rw [hr', cid, hgi]; simp
  have hrσ : C.comp r σ = 0 := by
    apply IsMono.cancel hses.1; rw [hr', hσ]; simp
  have hri' : ∀ {W : C.Obj} (x : C.Hom W A), C.comp r (C.comp i x) = x := by
    intro W x; rw [← cassoc, hri, idc]
  have hrσ' : ∀ {W : C.Obj} (x : C.Hom W Q), C.comp r (C.comp σ x) = 0 := by
    intro W x; rw [← cassoc, hrσ, zero_comp']
  refine ⟨C.comp (C.inl A Q) r + C.comp (C.inr A Q) g,
    C.comp i (C.fst A Q) + C.comp σ (C.snd A Q), ?_, ?_⟩
  · simp only [comp_add', add_comp', cassoc, fst_inl'', fst_inr'', snd_inl'', snd_inr'',
      comp_zero', _root_.add_zero, _root_.zero_add]
    rw [hr, sub_add_cancel]
  · simp only [comp_add', add_comp', cassoc, hri', hrσ', hσ', hgi', comp_zero',
      _root_.add_zero, _root_.zero_add]
    exact biprod_total A Q

theorem dsos_of_iso {S X : C.Obj} (hS : C.IsSimple S) (a : C.Hom S X) (ha : C.IsIso a) :
    C.IsDirectSumOfSimples X := by
  obtain ⟨a', h1, h2⟩ := ha
  refine .cons hS (.zero isZero_zero_obj) ⟨C.comp (C.inl S C.zero_obj) a',
    C.comp a (C.fst S C.zero_obj), ?_, ?_⟩
  · simp [h2]
  · have hsnd : C.snd S C.zero_obj = 0 := C.zero_obj_to _
    rw [← biprod_total, hsnd, comp_zero', _root_.add_zero, cassoc, ← cassoc a', h1, idc]

end OMA.S_mo_426012.PreAbCat

namespace OMA.S_mo_426012.AbCat

open PreAbCat

variable {k : Type} [Field k] (C : AbCat k)

theorem part2 (E S₁ S₂ : C.Obj) (hn : ¬ C.toPreAbCat.Iso S₁ S₂)
    (h12 : C.toPreAbCat.JHFiltration E [S₁, S₂]) (h21 : C.toPreAbCat.JHFiltration E [S₂, S₁]) :
    C.toPreAbCat.IsDirectSumOfSimples E := by
  cases h12 with
  | cons i₁ p₁ hS₁ hses₁ hQ₁ =>
  obtain ⟨a, a', ha1, ha2⟩ := jh_single_inv C hQ₁
  cases h21 with
  | cons i₂ p₂ hS₂ hses₂ _ =>
  by_cases hf : C.comp p₁ i₂ = 0
  · exfalso
    obtain ⟨u, hu, -⟩ := hses₁.2.2.1.2 i₂ hf
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hS₂.1 (isZero_of_mono_zero hses₂.1 (by rw [← hu, comp_zero']))
    obtain ⟨v, hv1, hv2⟩ := simple_iso C hS₂ hS₁ u hu0
    exact hn ⟨v, u, hv2, hv1⟩
  · have hf' : C.comp a' (C.comp p₁ i₂) ≠ 0 := fun h0 => hf (by
      rw [← idc (C.comp p₁ i₂), ← ha2, cassoc, h0, comp_zero'])
    obtain ⟨w, _, hw2⟩ := simple_iso C hS₂ hS₂ _ hf'
    have hσ : C.comp p₁ (C.comp i₂ (C.comp w a')) = C.id _ := by
      calc C.comp p₁ (C.comp i₂ (C.comp w a'))
          = C.comp (C.comp a a') (C.comp p₁ (C.comp i₂ (C.comp w a'))) := by rw [ha2, idc]
        _ = C.comp a (C.comp (C.comp (C.comp a' (C.comp p₁ i₂)) w) a') := by simp only [cassoc]
        _ = C.id _ := by rw [hw2, idc, ha2]
    exact .cons hS₁ (dsos_of_iso hS₂ a ⟨a', ha1, ha2⟩) (iso_biprod_of_split i₁ p₁ hses₁ _ hσ)

end OMA.S_mo_426012.AbCat

namespace OMA.S_mo_426012.Bridge

open PreAbCat

variable (k : Type) [Field k] (𝒞 : Type 1) [Category.{0} 𝒞] [Abelian 𝒞] [Linear k 𝒞]

noncomputable def pre : PreAbCat k where
  Obj := 𝒞
  Hom X Y := X ⟶ Y
  zero_obj := (HasZeroObject.zero (C := 𝒞)).choose
  id X := 𝟙 X
  comp g f := f ≫ g
  zero_hom _ _ := 0
  add f g := f + g
  neg f := -f
  smul c f := c • f
  comp_id f := Category.id_comp f
  id_comp f := Category.comp_id f
  comp_assoc h g f := (Category.assoc f g h).symm
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  comp_add h f g := Preadditive.add_comp _ _ _ f g h
  add_comp h₁ h₂ f := Preadditive.comp_add _ _ _ f h₁ h₂
  comp_zero h := zero_comp
  zero_comp f := comp_zero
  one_smul := one_smul k
  mul_smul := mul_smul
  smul_add := smul_add
  add_smul := add_smul
  comp_smul h a f := Linear.smul_comp _ _ _ a f h
  smul_comp a h f := Linear.comp_smul _ _ _ f a h
  zero_obj_to f := (HasZeroObject.zero (C := 𝒞)).choose_spec.eq_of_tgt _ _
  zero_obj_from f := (HasZeroObject.zero (C := 𝒞)).choose_spec.eq_of_src _ _
  biprod X Y := X ⊞ Y
  inl X Y := biprod.inl
  inr X Y := biprod.inr
  fst X Y := biprod.fst
  snd X Y := biprod.snd
  fst_inl X Y := biprod.inl_fst
  snd_inr X Y := biprod.inr_snd
  fst_inr X Y := biprod.inr_fst
  snd_inl X Y := biprod.inl_snd
  inl_fst_add_inr_snd X Y := biprod.total

variable {k 𝒞}

theorem pre_mono {X Y : 𝒞} (f : X ⟶ Y) [Mono f] : (pre k 𝒞).IsMono (X := X) (Y := Y) f :=
  fun g h e => (cancel_mono f).1 e

theorem pre_epi {X Y : 𝒞} (f : X ⟶ Y) [Epi f] : (pre k 𝒞).IsEpi (X := X) (Y := Y) f :=
  fun g h e => (cancel_epi f).1 e

theorem mono_of_pre {X Y : 𝒞} (f : X ⟶ Y) (h : (pre k 𝒞).IsMono (X := X) (Y := Y) f) :
    Mono f := ⟨fun g h' e => h g h' e⟩

theorem epi_of_pre {X Y : 𝒞} (f : X ⟶ Y) (h : (pre k 𝒞).IsEpi (X := X) (Y := Y) f) :
    Epi f := ⟨fun g h' e => h g h' e⟩

theorem pre_isIso {X Y : 𝒞} (f : X ⟶ Y) [IsIso f] : (pre k 𝒞).IsIso (X := X) (Y := Y) f :=
  ⟨inv f, IsIso.hom_inv_id f, IsIso.inv_hom_id f⟩

theorem isKernel_of_isLimit {X Y Z : 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0)
    (h : IsLimit (KernelFork.ofι f w)) : (pre k 𝒞).IsKernel (X := X) (Y := Y) (Z := Z) f g := by
  refine ⟨w, fun {W} t ht => ?_⟩
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' h t ht
  refine ⟨l, hl, fun u' hu' => ?_⟩
  exact Fork.IsLimit.hom_ext h (by show u' ≫ f = l ≫ f; exact hu'.trans hl.symm)

theorem isCokernel_of_isColimit {X Y Z : 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g = 0)
    (h : IsColimit (CokernelCofork.ofπ g w)) :
    (pre k 𝒞).IsCokernel (X := X) (Y := Y) (Z := Z) f g := by
  refine ⟨w, fun {W} t ht => ?_⟩
  obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' h t ht
  refine ⟨l, hl, fun u' hu' => ?_⟩
  exact Cofork.IsColimit.hom_ext h (by show g ≫ u' = g ≫ l; exact hu'.trans hl.symm)

theorem ab_has_ker {X Y : 𝒞} (f : X ⟶ Y) :
    ∃ (K : 𝒞) (i : K ⟶ X), (pre k 𝒞).IsKernel (X := K) (Y := X) (Z := Y) i f :=
  ⟨kernel f, kernel.ι f, isKernel_of_isLimit _ _ (kernel.condition f) (kernelIsKernel f)⟩

theorem ab_has_coker {X Y : 𝒞} (f : X ⟶ Y) :
    ∃ (Q : 𝒞) (p : Y ⟶ Q), (pre k 𝒞).IsCokernel (X := X) (Y := Y) (Z := Q) f p :=
  ⟨cokernel f, cokernel.π f, isCokernel_of_isColimit _ _ (cokernel.condition f) (cokernelIsCokernel f)⟩

theorem ab_mono_is_ker {X Y : 𝒞} (f : X ⟶ Y) (hf : (pre k 𝒞).IsMono (X := X) (Y := Y) f) :
    ∃ (Q : 𝒞) (p : Y ⟶ Q), (pre k 𝒞).IsSES (X := X) (Y := Y) (Z := Q) f p := by
  have : Mono f := mono_of_pre f hf
  exact ⟨cokernel f, cokernel.π f, hf, pre_epi _,
    isKernel_of_isLimit _ _ (cokernel.condition f)
      (Abelian.monoIsKernelOfCokernel (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f))
        (cokernelIsCokernel f)),
    isCokernel_of_isColimit _ _ (cokernel.condition f) (cokernelIsCokernel f)⟩

theorem ab_epi_is_coker {X Y : 𝒞} (f : X ⟶ Y) (hf : (pre k 𝒞).IsEpi (X := X) (Y := Y) f) :
    ∃ (K : 𝒞) (i : K ⟶ X), (pre k 𝒞).IsSES (X := K) (Y := X) (Z := Y) i f := by
  have : Epi f := epi_of_pre f hf
  exact ⟨kernel f, kernel.ι f, pre_mono _, hf,
    isKernel_of_isLimit _ _ (kernel.condition f) (kernelIsKernel f),
    isCokernel_of_isColimit _ _ (kernel.condition f)
      (Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι f) (kernel.condition f))
        (kernelIsKernel f))⟩

theorem ab_epi_mono_iso {X Y : 𝒞} (f : X ⟶ Y) (hm : (pre k 𝒞).IsMono (X := X) (Y := Y) f)
    (he : (pre k 𝒞).IsEpi (X := X) (Y := Y) f) : (pre k 𝒞).IsIso (X := X) (Y := Y) f := by
  have : Mono f := mono_of_pre f hm
  have : Epi f := epi_of_pre f he
  have := isIso_of_mono_of_epi f
  exact pre_isIso f

variable (k 𝒞) in
noncomputable def ab : AbCat k where
  toPreAbCat := pre k 𝒞
  has_ker f := ab_has_ker f
  has_coker f := ab_has_coker f
  mono_is_ker f hf := ab_mono_is_ker f hf
  epi_is_coker f hf := ab_epi_is_coker f hf
  epi_mono_iso f hm he := ab_epi_mono_iso f hm he

end OMA.S_mo_426012.Bridge

namespace OMA.S_mo_426012.Ex

open Bridge PreAbCat

variable (k : Type) [Field k]

def Alg : Subalgebra k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {M | M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0}
  mul_mem' {a b} ha hb := by
    obtain ⟨a1, a2, a3, a4⟩ := ha
    obtain ⟨b1, b2, b3, b4⟩ := hb
    simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, a4, b1, b2, b3, b4]
  one_mem' := by simp [Matrix.one_apply]
  add_mem' {a b} ha hb := by
    obtain ⟨a1, a2, a3, a4⟩ := ha
    obtain ⟨b1, b2, b3, b4⟩ := hb
    simp [a1, a2, a3, a4, b1, b2, b3, b4]
  zero_mem' := by simp
  algebraMap_mem' r := by simp [Matrix.algebraMap_matrix_apply]

variable {k}

theorem mem_alg (r : Alg k) : (r : Matrix (Fin 3) (Fin 3) k) 0 1 = 0 ∧
    (r : Matrix (Fin 3) (Fin 3) k) 0 2 = 0 ∧ (r : Matrix (Fin 3) (Fin 3) k) 2 0 = 0 ∧
    (r : Matrix (Fin 3) (Fin 3) k) 2 1 = 0 := r.2

def gen (a x b y c : k) : Alg k :=
  ⟨Matrix.of ![![a, 0, 0], ![x, b, y], ![0, 0, c]], by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩

theorem gen_val (a x b y c : k) : ((gen a x b y c : Alg k) : Matrix (Fin 3) (Fin 3) k) =
    Matrix.of ![![a, 0, 0], ![x, b, y], ![0, 0, c]] := rfl

variable (k) in
def chi (i : Fin 3) : Alg k →+* k where
  toFun r := (r : Matrix (Fin 3) (Fin 3) k) i i
  map_one' := by simp
  map_mul' r s := by
    obtain ⟨r1, r2, r3, r4⟩ := mem_alg r
    obtain ⟨s1, s2, s3, s4⟩ := mem_alg s
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_three, r1, r2, r3, r4, s1, s2, s3, s4]
  map_zero' := by simp
  map_add' r s := by simp

theorem chi_apply (i : Fin 3) (r : Alg k) : chi k i r = (r : Matrix (Fin 3) (Fin 3) k) i i := rfl

variable (k) in
noncomputable def rhoE : Alg k →+* Module.End k (Fin 3 → k) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) k ≃ₐ[k] _).toRingEquiv.toRingHom.comp
    (Alg k).val.toRingHom

variable (k) in
noncomputable def Emod : ModuleCat.{0} (Alg k) :=
  (ModuleCat.restrictScalars (rhoE k)).obj (ModuleCat.of (Module.End k (Fin 3 → k)) (Fin 3 → k))

variable (k) in
noncomputable def Smod (χ : Alg k →+* k) : ModuleCat.{0} (Alg k) :=
  (ModuleCat.restrictScalars χ).obj (ModuleCat.of k k)

variable (k) in
noncomputable def Qmod : ModuleCat.{0} (Alg k) :=
  (ModuleCat.restrictScalars ((chi k 0).prod (chi k 2))).obj (ModuleCat.of (k × k) (k × k))

def ev (v : Emod k) : Fin 3 → k := v
def mkE (w : Fin 3 → k) : Emod k := w
def evS {χ : Alg k →+* k} (c : Smod k χ) : k := c
def mkS (χ : Alg k →+* k) (c : k) : Smod k χ := c
def evQ (q : Qmod k) : k × k := q
def mkQ (w : k × k) : Qmod k := w

@[simp] theorem ev_mkE (w : Fin 3 → k) : ev (mkE w) = w := rfl
@[simp] theorem evS_mkS (χ : Alg k →+* k) (c : k) : evS (mkS χ c) = c := rfl
@[simp] theorem evQ_mkQ (w : k × k) : evQ (mkQ w) = w := rfl
theorem E_ext {v w : Emod k} (h : ev v = ev w) : v = w := h
theorem S_ext {χ : Alg k →+* k} {v w : Smod k χ} (h : evS v = evS w) : v = w := h
theorem Q_ext {v w : Qmod k} (h : evQ v = evQ w) : v = w := h
@[simp] theorem ev_add (v w : Emod k) : ev (v + w) = ev v + ev w := rfl
@[simp] theorem evS_add {χ : Alg k →+* k} (v w : Smod k χ) : evS (v + w) = evS v + evS w := rfl
@[simp] theorem evQ_add (v w : Qmod k) : evQ (v + w) = evQ v + evQ w := rfl
@[simp] theorem ev_zero : ev (0 : Emod k) = 0 := rfl
@[simp] theorem evS_zero {χ : Alg k →+* k} : evS (0 : Smod k χ) = 0 := rfl
@[simp] theorem evQ_zero : evQ (0 : Qmod k) = 0 := rfl

theorem ev_smul (r : Alg k) (v : Emod k) :
    ev (r • v) = Matrix.mulVec (r : Matrix (Fin 3) (Fin 3) k) (ev v) := by
  show (Matrix.toLinAlgEquiv' (r : Matrix (Fin 3) (Fin 3) k)) (ev v) = _
  simp

@[simp] theorem ev_smul0 (r : Alg k) (v : Emod k) : ev (r • v) 0 = chi k 0 r * ev v 0 := by
  obtain ⟨r1, r2, r3, r4⟩ := mem_alg r
  simp [ev_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, r1, r2, chi_apply]

@[simp] theorem ev_smul1 (r : Alg k) (v : Emod k) : ev (r • v) 1 =
    (r : Matrix (Fin 3) (Fin 3) k) 1 0 * ev v 0 + chi k 1 r * ev v 1 +
      (r : Matrix (Fin 3) (Fin 3) k) 1 2 * ev v 2 := by
  simp [ev_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, chi_apply]

@[simp] theorem ev_smul2 (r : Alg k) (v : Emod k) : ev (r • v) 2 = chi k 2 r * ev v 2 := by
  obtain ⟨r1, r2, r3, r4⟩ := mem_alg r
  simp [ev_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, r3, r4, chi_apply]

@[simp] theorem evS_smul {χ : Alg k →+* k} (r : Alg k) (c : Smod k χ) :
    evS (r • c) = χ r * evS c := rfl

@[simp] theorem evQ_smul (r : Alg k) (q : Qmod k) :
    evQ (r • q) = (chi k 0 r * (evQ q).1, chi k 2 r * (evQ q).2) := rfl

@[simp] theorem gen_00 (a x b y c : k) : ((gen a x b y c : Alg k) : Matrix (Fin 3) (Fin 3) k) 0 0 = a := rfl
@[simp] theorem gen_10 (a x b y c : k) : ((gen a x b y c : Alg k) : Matrix (Fin 3) (Fin 3) k) 1 0 = x := rfl
@[simp] theorem gen_11 (a x b y c : k) : ((gen a x b y c : Alg k) : Matrix (Fin 3) (Fin 3) k) 1 1 = b := rfl
@[simp] theorem gen_12 (a x b y c : k) : ((gen a x b y c : Alg k) : Matrix (Fin 3) (Fin 3) k) 1 2 = y := rfl
@[simp] theorem gen_22 (a x b y c : k) : ((gen a x b y c : Alg k) : Matrix (Fin 3) (Fin 3) k) 2 2 = c := rfl

end OMA.S_mo_426012.Ex

namespace OMA.S_mo_426012.PreAbCat

variable {k : Type} [Field k] {C : PreAbCat k}

theorem indecomp_of_idem {E : C.Obj} (hE : ¬ C.IsZero E)
    (hid : ∀ e : C.Hom E E, C.comp e e = e → e = 0 ∨ e = C.id E) : C.IsIndecomposable E := by
  refine ⟨hE, fun A B ⟨f, f', h1, h2⟩ => ?_⟩
  have h2' : ∀ {W : C.Obj} (x : C.Hom W (C.biprod A B)), C.comp f (C.comp f' x) = x := by
    intro W x; rw [← cassoc, h2, idc]
  have hconj : ∀ e : C.Hom (C.biprod A B) (C.biprod A B),
      C.comp f (C.comp (C.comp f' (C.comp e f)) f') = e := by
    intro e; simp only [cassoc, h2', h2, cid]
  set e := C.comp f' (C.comp (C.comp (C.inl A B) (C.fst A B)) f) with he
  have hee : C.comp e e = e := by
    simp only [he, cassoc, h2', fst_inl'']
  rcases hid e hee with h0 | h0
  · left
    have h3 : C.comp (C.inl A B) (C.fst A B) = 0 := by
      rw [← hconj (C.comp (C.inl A B) (C.fst A B)), ← he, h0]; simp
    show C.id A = 0
    calc C.id A = C.comp (C.fst A B) (C.inl A B) := (fst_inl' A B).symm
      _ = C.comp (C.fst A B) (C.comp (C.comp (C.inl A B) (C.fst A B)) (C.inl A B)) := by
        rw [cassoc (C.inl A B), fst_inl', cid, fst_inl']
      _ = 0 := by rw [h3]; simp
  · right
    have h3 : C.comp (C.inl A B) (C.fst A B) = C.id _ := by
      rw [← hconj (C.comp (C.inl A B) (C.fst A B)), ← he, h0, idc, h2]
    have h4 : C.comp (C.inr A B) (C.snd A B) = 0 := by
      have := biprod_total A B
      rw [h3] at this
      exact left_eq_add.mp this.symm
    show C.id B = 0
    calc C.id B = C.comp (C.snd A B) (C.inr A B) := (snd_inr' A B).symm
      _ = C.comp (C.snd A B) (C.comp (C.comp (C.inr A B) (C.snd A B)) (C.inr A B)) := by
        rw [cassoc (C.inr A B), snd_inr', cid, snd_inr']
      _ = 0 := by rw [h4]; simp

end OMA.S_mo_426012.PreAbCat

namespace OMA.S_mo_426012.AbCat

open PreAbCat

variable {k : Type} [Field k] (C : AbCat k)

theorem not_dsos {E S₂ : C.Obj} (hS₂ : C.toPreAbCat.IsSimple S₂)
    (hind : C.toPreAbCat.IsIndecomposable E) (f : C.Hom S₂ E) (hf : f ≠ 0)
    (hg : ∀ g : C.Hom E S₂, g = 0) : ¬ C.toPreAbCat.IsDirectSumOfSimples E := by
  intro h
  cases h with
  | zero hZ => exact hf (hZ.eq_zero_to f)
  | @cons _ S E' hS _ hiso =>
    rcases hind.2 S E' hiso with hSz | hE'z
    · exact hS.1 hSz
    · obtain ⟨φ, φ', h1, h2⟩ := hiso
      have hsnd : C.snd S E' = 0 := hE'z.eq_zero_to _
      have hinlfst : C.comp (C.inl S E') (C.fst S E') = C.id _ := by
        have := biprod_total S E'
        rwa [hsnd, comp_zero', _root_.add_zero] at this
      have hψ : C.comp (C.comp φ' (C.inl S E')) (C.comp (C.fst S E') φ) = C.id E := by
        rw [cassoc, ← cassoc (C.inl S E'), hinlfst, idc, h1]
      have hne : C.comp (C.comp (C.fst S E') φ) f ≠ 0 := by
        intro h0
        apply hf
        rw [← idc f, ← hψ, cassoc, h0, comp_zero']
      obtain ⟨t, ht1, _⟩ := simple_iso C hS₂ hS _ hne
      have := hg (C.comp t (C.comp (C.fst S E') φ))
      apply hS₂.1
      unfold PreAbCat.IsZero
      rw [← ht1, ← cassoc, this, zero_comp']; rfl

end OMA.S_mo_426012.AbCat

namespace OMA.S_mo_426012.Ex

open Bridge PreAbCat

variable {k : Type} [Field k]

variable (k) in
noncomputable abbrev CC : AbCat k := ab k (ModuleCat.{0} (Alg k))

theorem czero (X Y : ModuleCat.{0} (Alg k)) : (CC k).zero_hom X Y = (0 : X ⟶ Y) := rfl

theorem simple_S (χ : Alg k →+* k) (hχ : ∀ c, ∃ r, χ r = c) :
    (CC k).toPreAbCat.IsSimple (Smod k χ) := by
  refine ⟨fun h => ?_, fun {K} i hi => ?_⟩
  · have h' : 𝟙 (Smod k χ) = (0 : Smod k χ ⟶ Smod k χ) := h
    have := congrArg (fun φ : Smod k χ ⟶ Smod k χ => evS (φ (mkS χ 1))) h'
    simp at this
  · change ModuleCat.{0} (Alg k) at K
    change K ⟶ Smod k χ at i
    have hm : Mono i := mono_of_pre (k := k) (𝒞 := ModuleCat.{0} (Alg k)) i hi
    have hinj := (ModuleCat.mono_iff_injective i).1 hm
    by_cases hK : ∀ x : K, x = 0
    · left
      show 𝟙 K = 0
      ext x
      simp [hK x]
    · right
      push Not at hK
      obtain ⟨x, hx⟩ := hK
      have hd : evS (i x) ≠ 0 := by
        intro h0
        apply hx
        apply hinj
        rw [map_zero]
        exact S_ext (by rw [h0]; rfl)
      have hsurj : Function.Surjective i := by
        intro c
        obtain ⟨r, hr⟩ := hχ (evS c / evS (i x))
        refine ⟨r • x, ?_⟩
        rw [map_smul]
        apply S_ext
        rw [evS_smul, hr]
        field_simp
      have : IsIso i :=
        (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩
      exact pre_isIso (k := k) (𝒞 := ModuleCat.{0} (Alg k)) _

theorem not_iso_S (χ ψ : Alg k →+* k) (r : Alg k) (h1 : χ r = 1) (h0 : ψ r = 0) :
    ¬ (CC k).toPreAbCat.Iso (Smod k χ) (Smod k ψ) := by
  rintro ⟨f, g, hgf, -⟩
  change Smod k χ ⟶ Smod k ψ at f
  change Smod k ψ ⟶ Smod k χ at g
  have hgf' : f ≫ g = 𝟙 _ := hgf
  have e1 : f (mkS χ 1) = 0 := by
    have : (mkS χ 1 : Smod k χ) = r • mkS χ 1 := S_ext (by simp [h1])
    rw [this, map_smul]
    apply S_ext
    simp [h0]
  have := congrArg (fun φ : Smod k χ ⟶ Smod k χ => evS (φ (mkS χ 1))) hgf'
  simp [e1] at this

end OMA.S_mo_426012.Ex

namespace OMA.S_mo_426012.Ex

open Bridge PreAbCat

variable {k : Type} [Field k]

theorem iota1_smul (r : Alg k) (c : Smod k (chi k 1)) :
    mkE ![0, evS (r • c), 0] = r • mkE ![0, evS c, 0] := E_ext (by
  rw [ev_smul, evS_smul]
  obtain ⟨r1, r2, r3, r4⟩ := mem_alg r
  funext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, r1, r2, r3, r4, chi_apply])

theorem piQ_smul (r : Alg k) (c : Emod k) :
    mkQ (ev (r • c) 0, ev (r • c) 2) = r • mkQ (ev c 0, ev c 2) := Q_ext (by
  rw [ev_smul, evQ_smul]
  obtain ⟨r1, r2, r3, r4⟩ := mem_alg r
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, r1, r2, r3, r4, chi_apply])

theorem j0_smul (r : Alg k) (c : Smod k (chi k 0)) :
    mkQ (evS (r • c), 0) = r • mkQ (evS c, 0) := Q_ext (by rw [evS_smul, evQ_smul]; simp)

theorem j2_smul (r : Alg k) (c : Smod k (chi k 2)) :
    mkQ (0, evS (r • c)) = r • mkQ (0, evS c) := Q_ext (by rw [evS_smul, evQ_smul]; simp)

theorem q0_smul (r : Alg k) (c : Qmod k) :
    mkS (chi k 0) (evQ (r • c)).1 = r • mkS (chi k 0) (evQ c).1 :=
  S_ext (by rw [evS_smul, evQ_smul]; simp)

theorem q2_smul (r : Alg k) (c : Qmod k) :
    mkS (chi k 2) (evQ (r • c)).2 = r • mkS (chi k 2) (evQ c).2 :=
  S_ext (by rw [evS_smul, evQ_smul]; simp)

theorem pr0_smul (r : Alg k) (c : Emod k) :
    mkS (chi k 0) (ev (r • c) 0) = r • mkS (chi k 0) (ev c 0) := S_ext (by
  rw [evS_smul, ev_smul]
  obtain ⟨r1, r2, r3, r4⟩ := mem_alg r
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, r1, r2, r3, r4, chi_apply])

theorem pr2_smul (r : Alg k) (c : Emod k) :
    mkS (chi k 2) (ev (r • c) 2) = r • mkS (chi k 2) (ev c 2) := S_ext (by
  rw [evS_smul, ev_smul]
  obtain ⟨r1, r2, r3, r4⟩ := mem_alg r
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, r1, r2, r3, r4, chi_apply])


variable (k) in
noncomputable def iota1 : Smod k (chi k 1) ⟶ Emod k :=
  ModuleCat.ofHom (X := ↑(Smod k (chi k 1))) (Y := ↑(Emod k))
  { toFun := fun c => mkE ![0, evS c, 0]
    map_add' := fun a b => E_ext (by funext j; fin_cases j <;> simp)
    map_smul' := fun r c => iota1_smul r c }

variable (k) in
noncomputable def piQ : Emod k ⟶ Qmod k :=
  ModuleCat.ofHom (X := ↑(Emod k)) (Y := ↑(Qmod k))
  { toFun := fun v => mkQ (ev v 0, ev v 2)
    map_add' := fun a b => Q_ext (by simp)
    map_smul' := fun r c => piQ_smul r c }

variable (k) in
noncomputable def j0 : Smod k (chi k 0) ⟶ Qmod k :=
  ModuleCat.ofHom (X := ↑(Smod k (chi k 0))) (Y := ↑(Qmod k))
  { toFun := fun c => mkQ (evS c, 0)
    map_add' := fun a b => Q_ext (by simp)
    map_smul' := fun r c => j0_smul r c }

variable (k) in
noncomputable def j2 : Smod k (chi k 2) ⟶ Qmod k :=
  ModuleCat.ofHom (X := ↑(Smod k (chi k 2))) (Y := ↑(Qmod k))
  { toFun := fun c => mkQ (0, evS c)
    map_add' := fun a b => Q_ext (by simp)
    map_smul' := fun r c => j2_smul r c }

variable (k) in
noncomputable def q0 : Qmod k ⟶ Smod k (chi k 0) :=
  ModuleCat.ofHom (X := ↑(Qmod k)) (Y := ↑(Smod k (chi k 0)))
  { toFun := fun q => mkS _ (evQ q).1
    map_add' := fun a b => S_ext (by simp)
    map_smul' := fun r c => q0_smul r c }

variable (k) in
noncomputable def q2 : Qmod k ⟶ Smod k (chi k 2) :=
  ModuleCat.ofHom (X := ↑(Qmod k)) (Y := ↑(Smod k (chi k 2)))
  { toFun := fun q => mkS _ (evQ q).2
    map_add' := fun a b => S_ext (by simp)
    map_smul' := fun r c => q2_smul r c }

variable (k) in
noncomputable def pr0 : Emod k ⟶ Smod k (chi k 0) :=
  ModuleCat.ofHom (X := ↑(Emod k)) (Y := ↑(Smod k (chi k 0)))
  { toFun := fun v => mkS _ (ev v 0)
    map_add' := fun a b => S_ext (by simp)
    map_smul' := fun r c => pr0_smul r c }

variable (k) in
noncomputable def pr2 : Emod k ⟶ Smod k (chi k 2) :=
  ModuleCat.ofHom (X := ↑(Emod k)) (Y := ↑(Smod k (chi k 2)))
  { toFun := fun v => mkS _ (ev v 2)
    map_add' := fun a b => S_ext (by simp)
    map_smul' := fun r c => pr2_smul r c }

@[simp] theorem iota1_ap (c : Smod k (chi k 1)) : ev (iota1 k c) = ![0, evS c, 0] := rfl
@[simp] theorem piQ_ap (v : Emod k) : evQ (piQ k v) = (ev v 0, ev v 2) := rfl
@[simp] theorem j0_ap (c : Smod k (chi k 0)) : evQ (j0 k c) = (evS c, 0) := rfl
@[simp] theorem j2_ap (c : Smod k (chi k 2)) : evQ (j2 k c) = (0, evS c) := rfl
@[simp] theorem q0_ap (q : Qmod k) : evS (q0 k q) = (evQ q).1 := rfl
@[simp] theorem q2_ap (q : Qmod k) : evS (q2 k q) = (evQ q).2 := rfl
@[simp] theorem pr0_ap (v : Emod k) : evS (pr0 k v) = ev v 0 := rfl
@[simp] theorem pr2_ap (v : Emod k) : evS (pr2 k v) = ev v 2 := rfl

theorem ses_mod {X Y Z : ModuleCat.{0} (Alg k)} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : ∀ x, g (f x) = 0)
    (hex : ∀ y, g y = 0 → ∃ x, f x = y) :
    (CC k).toPreAbCat.IsSES (X := X) (Y := Y) (Z := Z) f g := by
  have w : f ≫ g = 0 := by ext x; simp [hfg]
  let S := ShortComplex.mk f g w
  have hS : S.Exact := (ShortComplex.moduleCat_exact_iff S).2 hex
  have : Mono S.f := (ModuleCat.mono_iff_injective f).2 hf
  have : Epi S.g := (ModuleCat.epi_iff_surjective g).2 hg
  exact ⟨pre_mono f, pre_epi g, isKernel_of_isLimit f g w hS.fIsKernel,
    isCokernel_of_isColimit f g w hS.gIsCokernel⟩

theorem ses1 : (CC k).toPreAbCat.IsSES (X := Smod k (chi k 1)) (Y := Emod k) (Z := Qmod k)
    (iota1 k) (piQ k) := by
  apply ses_mod
  · intro a b h
    apply S_ext
    have := congrArg (fun v => ev v 1) h
    simpa using this
  · intro q
    refine ⟨mkE ![(evQ q).1, 0, (evQ q).2], Q_ext ?_⟩
    simp
  · intro x; apply Q_ext; simp
  · intro y hy
    have h := congrArg evQ hy
    simp only [piQ_ap, evQ_zero, Prod.mk_eq_zero] at h
    refine ⟨mkS _ (ev y 1), E_ext ?_⟩
    funext j; fin_cases j <;> simp [h.1, h.2]

theorem ses2 : (CC k).toPreAbCat.IsSES (X := Smod k (chi k 0)) (Y := Qmod k)
    (Z := Smod k (chi k 2)) (j0 k) (q2 k) := by
  apply ses_mod
  · intro a b h
    apply S_ext
    have := congrArg (fun v => (evQ v).1) h
    simpa using this
  · intro c
    exact ⟨mkQ (0, evS c), S_ext (by simp)⟩
  · intro x; apply S_ext; simp
  · intro y hy
    have h := congrArg evS hy
    simp only [q2_ap, evS_zero] at h
    refine ⟨mkS _ (evQ y).1, Q_ext ?_⟩
    simp only [j0_ap, evS_mkS]; rw [← h]

theorem ses3 : (CC k).toPreAbCat.IsSES (X := Smod k (chi k 2)) (Y := Qmod k)
    (Z := Smod k (chi k 0)) (j2 k) (q0 k) := by
  apply ses_mod
  · intro a b h
    apply S_ext
    have := congrArg (fun v => (evQ v).2) h
    simpa using this
  · intro c
    exact ⟨mkQ (evS c, 0), S_ext (by simp)⟩
  · intro x; apply S_ext; simp
  · intro y hy
    have h := congrArg evS hy
    simp only [q0_ap, evS_zero] at h
    refine ⟨mkS _ (evQ y).2, Q_ext ?_⟩
    simp only [j2_ap, evS_mkS]; rw [← h]

theorem chi_surj (i : Fin 3) (c : k) : ∃ r, chi k i r = c :=
  ⟨gen c 0 c 0 c, by fin_cases i <;> rfl⟩

theorem simpleS (i : Fin 3) : (CC k).toPreAbCat.IsSimple (Smod k (chi k i)) :=
  simple_S _ (chi_surj i)

theorem hom_S0_E (f : Smod k (chi k 0) ⟶ Emod k) : f = 0 := by
  have h1 : (mkS (chi k 0) 1) = (gen 1 0 0 0 0 : Alg k) • mkS (chi k 0) 1 :=
    S_ext (by simp [chi_apply])
  have h2 : (gen 0 1 0 0 0 : Alg k) • mkS (chi k 0) 1 = 0 := S_ext (by simp [chi_apply])
  have e2 := congrArg (fun v => ev v 1) (congrArg f h2)
  have e1 := congrArg ev (congrArg f h1)
  simp only [map_smul, map_zero] at e1 e2
  simp [chi_apply] at e2
  have e11 := congrFun e1 1
  have e12 := congrFun e1 2
  simp [chi_apply] at e11 e12
  have hv : f (mkS (chi k 0) 1) = 0 := by
    apply E_ext; funext j; fin_cases j
    · simpa using e2
    · simpa using e11
    · simpa using e12
  ext c
  have hc : c = (gen (evS c) 0 (evS c) 0 (evS c) : Alg k) • mkS (chi k 0) 1 :=
    S_ext (by simp [chi_apply])
  rw [hc]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  erw [map_smul, hv, smul_zero]

theorem hom_S2_E (f : Smod k (chi k 2) ⟶ Emod k) : f = 0 := by
  have h1 : (mkS (chi k 2) 1) = (gen 0 0 0 0 1 : Alg k) • mkS (chi k 2) 1 :=
    S_ext (by simp [chi_apply])
  have h2 : (gen 0 0 0 1 0 : Alg k) • mkS (chi k 2) 1 = 0 := S_ext (by simp [chi_apply])
  have e2 := congrArg (fun v => ev v 1) (congrArg f h2)
  have e1 := congrArg ev (congrArg f h1)
  simp only [map_smul, map_zero] at e1 e2
  simp [chi_apply] at e2
  have e10 := congrFun e1 0
  have e11 := congrFun e1 1
  simp [chi_apply] at e10 e11
  have hv : f (mkS (chi k 2) 1) = 0 := by
    apply E_ext; funext j; fin_cases j
    · simpa using e10
    · simpa using e11
    · simpa using e2
  ext c
  have hc : c = (gen (evS c) 0 (evS c) 0 (evS c) : Alg k) • mkS (chi k 2) 1 :=
    S_ext (by simp [chi_apply])
  rw [hc]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  erw [map_smul, hv, smul_zero]

theorem hom_E_S1 (g : Emod k ⟶ Smod k (chi k 1)) : g = 0 := by
  ext v
  have hv : v = (gen 1 0 0 0 1 : Alg k) • v + (gen 0 1 0 0 0 : Alg k) • mkE ![ev v 1, 0, 0] := by
    apply E_ext; funext j; fin_cases j <;> simp [chi_apply]
  rw [hv]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  erw [map_add, map_smul, map_smul]
  apply S_ext
  simp [chi_apply]

end OMA.S_mo_426012.Ex

namespace OMA.S_mo_426012.Ex

open Bridge PreAbCat

variable {k : Type} [Field k]

theorem idem_E (g : Emod k ⟶ Emod k) (hg : g ≫ g = g) : g = 0 ∨ g = 𝟙 _ := by
  have a0 : mkE (k := k) ![1, 0, 0] = (gen 1 0 0 0 0 : Alg k) • mkE (k := k) ![1, 0, 0] :=
    E_ext (by funext j; fin_cases j <;> simp [chi_apply])
  have a2 : mkE (k := k) ![0, 0, 1] = (gen 0 0 0 0 1 : Alg k) • mkE (k := k) ![0, 0, 1] :=
    E_ext (by funext j; fin_cases j <;> simp [chi_apply])
  have a1 : (gen 0 1 0 0 0 : Alg k) • mkE (k := k) ![1, 0, 0] =
      (gen 0 0 0 1 0 : Alg k) • mkE (k := k) ![0, 0, 1] :=
    E_ext (by funext j; fin_cases j <;> simp [chi_apply])
  have hv : ∀ v : Emod k, v = (gen (ev v 0) (ev v 1) 0 0 0 : Alg k) • mkE (k := k) ![1, 0, 0] +
      (gen 0 0 0 0 (ev v 2) : Alg k) • mkE (k := k) ![0, 0, 1] := fun v =>
    E_ext (by funext j; fin_cases j <;> simp [chi_apply])
  have b0 := congrArg ev (congrArg g a0)
  have b2 := congrArg ev (congrArg g a2)
  have b1 := congrArg (fun v => ev v 1) (congrArg g a1)
  simp only [map_smul] at b0 b2 b1
  simp [chi_apply] at b1
  have b01 := congrFun b0 1
  have b02 := congrFun b0 2
  have b20 := congrFun b2 0
  have b21 := congrFun b2 1
  simp [chi_apply] at b01 b02 b20 b21
  have hgv : ∀ v : Emod k, ev (g v) = fun j => ev (g (mkE (k := k) ![1, 0, 0])) 0 * ev v j := by
    intro v
    conv_lhs => rw [hv v]
    simp only [map_add, map_smul]
    funext j; fin_cases j <;> simp [chi_apply, b01, b02, b20, b21, b1] <;> ring
  set α := ev (g (mkE (k := k) ![1, 0, 0])) 0 with hα
  have hαα : α * α = α := by
    have := congrArg (fun φ : Emod k ⟶ Emod k => ev (φ (mkE (k := k) ![1, 0, 0])) 0) hg
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    erw [hgv] at this
    simpa using this
  have h01 : α * (α - 1) = 0 := by rw [mul_sub, mul_one, hαα, sub_self]
  rcases mul_eq_zero.mp h01 with h | h
  · left
    ext v
    apply E_ext
    erw [hgv v]
    funext j
    simp [← hα, h]
  · right
    have h1 : α = 1 := sub_eq_zero.mp h
    ext v
    apply E_ext
    erw [hgv v]
    funext j
    simp [← hα, h1]

variable (k) in
theorem exA : ∃ (C : AbCat k) (S₁ S₂ S₃ E : C.Obj),
        C.toPreAbCat.IsSimple S₁ ∧
        C.toPreAbCat.IsSimple S₂ ∧
        C.toPreAbCat.IsSimple S₃ ∧
        ¬ C.toPreAbCat.Iso S₁ S₂ ∧
        ¬ C.toPreAbCat.Iso S₁ S₃ ∧
        ¬ C.toPreAbCat.Iso S₂ S₃ ∧
        C.toPreAbCat.IsIndecomposable E ∧
        ¬ C.toPreAbCat.IsDirectSumOfSimples E ∧
        C.toPreAbCat.JHFiltration E [S₂, S₁, S₃] ∧
        C.toPreAbCat.JHFiltration E [S₂, S₃, S₁] ∧
        (∃ f : C.Hom S₂ E, f ≠ C.zero_hom S₂ E) ∧
        (∀ f : C.Hom S₁ E, f = C.zero_hom S₁ E) ∧
        (∀ f : C.Hom S₃ E, f = C.zero_hom S₃ E) ∧
        (∃ g : C.Hom E S₁, g ≠ C.zero_hom E S₁) ∧
        (∃ g : C.Hom E S₃, g ≠ C.zero_hom E S₃) ∧
        (∀ g : C.Hom E S₂, g = C.zero_hom E S₂) := by
  have hEnz : ¬ (CC k).toPreAbCat.IsZero (Emod k) := by
    intro h
    have h' : 𝟙 (Emod k) = (0 : Emod k ⟶ Emod k) := h
    have := congrArg (fun φ : Emod k ⟶ Emod k => ev (φ (mkE (k := k) ![1, 0, 0])) 0) h'
    simp at this
  have hind : (CC k).toPreAbCat.IsIndecomposable (Emod k) :=
    indecomp_of_idem hEnz (fun e he => idem_E e he)
  have hι : (iota1 k : (CC k).Hom (Smod k (chi k 1)) (Emod k)) ≠ 0 := by
    intro h
    have h' : iota1 k = (0 : Smod k (chi k 1) ⟶ Emod k) := h
    have := congrArg (fun φ : Smod k (chi k 1) ⟶ Emod k => ev (φ (mkS _ 1)) 1) h'
    simp at this
  have hid : ∀ i : Fin 3, (CC k).toPreAbCat.IsIso ((CC k).id (Smod k (chi k i))) :=
    fun i => ⟨(CC k).id _, cid _, cid _⟩
  refine ⟨CC k, Smod k (chi k 0), Smod k (chi k 1), Smod k (chi k 2), Emod k,
    simpleS 0, simpleS 1, simpleS 2,
    not_iso_S _ _ (gen 1 0 0 0 0) rfl rfl, not_iso_S _ _ (gen 1 0 0 0 0) rfl rfl,
    not_iso_S _ _ (gen 0 0 1 0 0) rfl rfl, hind,
    AbCat.not_dsos (CC k) (simpleS 1) hind (iota1 k) hι (fun g => hom_E_S1 g),
    .cons (iota1 k) (piQ k) (simpleS 1) ses1
      (.cons (j0 k) (q2 k) (simpleS 0) ses2 (jh_single (simpleS 2) _ (hid 2))),
    .cons (iota1 k) (piQ k) (simpleS 1) ses1
      (.cons (j2 k) (q0 k) (simpleS 2) ses3 (jh_single (simpleS 0) _ (hid 0))),
    ⟨iota1 k, hι⟩, fun f => hom_S0_E f, fun f => hom_S2_E f, ⟨pr0 k, ?_⟩, ⟨pr2 k, ?_⟩,
    fun g => hom_E_S1 g⟩
  · intro h
    have h' : pr0 k = (0 : Emod k ⟶ Smod k (chi k 0)) := h
    have := congrArg (fun φ : Emod k ⟶ Smod k (chi k 0) => evS (φ (mkE (k := k) ![1, 0, 0]))) h'
    simp at this
  · intro h
    have h' : pr2 k = (0 : Emod k ⟶ Smod k (chi k 2)) := h
    have := congrArg (fun φ : Emod k ⟶ Smod k (chi k 2) => evS (φ (mkE (k := k) ![0, 0, 1]))) h'
    simp at this

end OMA.S_mo_426012.Ex

theorem OMA.solution : type_of% @OMA.S_mo_426012.main :=
  ⟨fun _ _ C hJH E S hS => OMA.S_mo_426012.AbCat.part1 C hJH E S hS,
    fun _ _ C E S₁ S₂ hn h12 h21 => OMA.S_mo_426012.AbCat.part2 C E S₁ S₂ hn h12 h21,
    fun k _ => OMA.S_mo_426012.Ex.exA k⟩
