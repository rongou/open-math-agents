import OMAStatements.S_mo_323298

namespace OMA.P_mo_323298

open OMA.S_mo_323298

universe u

section GroupoidHelpers

variable {C : SubmersionCategory.{u}}

private abbrev gmul (G : LieGroupoid C) {W : C.Obj} (f g : C.Hom W G.mor)
    (h : C.comp G.src f = C.comp G.tgt g) : C.Hom W G.mor :=
  C.comp G.mul ((C.pb G.src G.tgt G.tgt_subm).lift f g h)

private theorem gmul_congr (G : LieGroupoid C) {W : C.Obj}
    {f f' g g' : C.Hom W G.mor}
    (hf : f = f') (hg : g = g')
    (h : C.comp G.src f = C.comp G.tgt g)
    (h' : C.comp G.src f' = C.comp G.tgt g') :
    gmul G f g h = gmul G f' g' h' := by
  subst hf
  subst hg
  rfl

private theorem gmul_src (G : LieGroupoid C) {W : C.Obj} (f g : C.Hom W G.mor)
    (h : C.comp G.src f = C.comp G.tgt g) :
    C.comp G.src (gmul G f g h) = C.comp G.src g := by
  dsimp [gmul]
  rw [← C.comp_assoc, G.src_mul, C.comp_assoc, (C.pb G.src G.tgt G.tgt_subm).snd_lift]

private theorem gmul_tgt (G : LieGroupoid C) {W : C.Obj} (f g : C.Hom W G.mor)
    (h : C.comp G.src f = C.comp G.tgt g) :
    C.comp G.tgt (gmul G f g h) = C.comp G.tgt f := by
  dsimp [gmul]
  rw [← C.comp_assoc, G.tgt_mul, C.comp_assoc, (C.pb G.src G.tgt G.tgt_subm).fst_lift]

private theorem gmul_comp_compat (G : LieGroupoid C) {W V : C.Obj} {f g : C.Hom W G.mor}
    (k : C.Hom V W) (h : C.comp G.src f = C.comp G.tgt g) :
    C.comp G.src (C.comp f k) = C.comp G.tgt (C.comp g k) := by
  rw [← C.comp_assoc G.src f k, ← C.comp_assoc G.tgt g k, h]

private theorem gmul_comp (G : LieGroupoid C) {W V : C.Obj} (f g : C.Hom W G.mor)
    (k : C.Hom V W)
    (h : C.comp G.src f = C.comp G.tgt g)
    (hk : C.comp G.src (C.comp f k) = C.comp G.tgt (C.comp g k)) :
    C.comp (gmul G f g h) k = gmul G (C.comp f k) (C.comp g k) hk := by
  dsimp [gmul]
  rw [C.comp_assoc]
  apply congrArg (C.comp G.mul)
  apply (C.pb G.src G.tgt G.tgt_subm).lift_unique
  · rw [← C.comp_assoc, (C.pb G.src G.tgt G.tgt_subm).fst_lift]
  · rw [← C.comp_assoc, (C.pb G.src G.tgt G.tgt_subm).snd_lift]

private theorem gmul_left_unit (G : LieGroupoid C) {W : C.Obj} (f : C.Hom W G.mor)
    (h : C.comp G.src (C.comp G.unit (C.comp G.tgt f)) = C.comp G.tgt f) :
    gmul G (C.comp G.unit (C.comp G.tgt f)) f h = f :=
  G.mul_left_unit f h

private theorem gmul_right_unit (G : LieGroupoid C) {W : C.Obj} (f : C.Hom W G.mor)
    (h : C.comp G.src f = C.comp G.tgt (C.comp G.unit (C.comp G.src f))) :
    gmul G f (C.comp G.unit (C.comp G.src f)) h = f :=
  G.mul_right_unit f h

private theorem gmul_left_inv (G : LieGroupoid C) {W : C.Obj} (f : C.Hom W G.mor)
    (h : C.comp G.src (C.comp G.inv f) = C.comp G.tgt f) :
    gmul G (C.comp G.inv f) f h = C.comp G.unit (C.comp G.src f) :=
  G.mul_left_inv f h

private theorem gmul_right_inv (G : LieGroupoid C) {W : C.Obj} (f : C.Hom W G.mor)
    (h : C.comp G.src f = C.comp G.tgt (C.comp G.inv f)) :
    gmul G f (C.comp G.inv f) h = C.comp G.unit (C.comp G.tgt f) :=
  G.mul_right_inv f h

private theorem gmul_assoc (G : LieGroupoid C) {W : C.Obj} (f g k : C.Hom W G.mor)
    (hfg : C.comp G.src f = C.comp G.tgt g)
    (hgk : C.comp G.src g = C.comp G.tgt k)
    (h1 : C.comp G.src (gmul G f g hfg) = C.comp G.tgt k)
    (h2 : C.comp G.src f = C.comp G.tgt (gmul G g k hgk)) :
    gmul G (gmul G f g hfg) k h1 = gmul G f (gmul G g k hgk) h2 :=
  G.mul_assoc f g k hfg hgk h1 h2

private theorem gmul_map {G K : LieGroupoid C} (φ : LieGroupoidMorphism G K)
    {W : C.Obj} (f g : C.Hom W G.mor)
    (hG : C.comp G.src f = C.comp G.tgt g)
    (hK : C.comp K.src (C.comp φ.mapMor f) = C.comp K.tgt (C.comp φ.mapMor g)) :
    C.comp φ.mapMor (gmul G f g hG) = gmul K (C.comp φ.mapMor f) (C.comp φ.mapMor g) hK :=
  φ.map_mul f g hG hK

private theorem src_unit_comp (G : LieGroupoid C) {W : C.Obj} (x : C.Hom W G.obj) :
    C.comp G.src (C.comp G.unit x) = x := by
  rw [← C.comp_assoc, G.src_unit, C.id_comp]

private theorem tgt_unit_comp (G : LieGroupoid C) {W : C.Obj} (x : C.Hom W G.obj) :
    C.comp G.tgt (C.comp G.unit x) = x := by
  rw [← C.comp_assoc, G.tgt_unit, C.id_comp]

private theorem src_inv_comp (G : LieGroupoid C) {W : C.Obj} (x : C.Hom W G.mor) :
    C.comp G.src (C.comp G.inv x) = C.comp G.tgt x := by
  rw [← C.comp_assoc, G.src_inv]

private theorem tgt_inv_comp (G : LieGroupoid C) {W : C.Obj} (x : C.Hom W G.mor) :
    C.comp G.tgt (C.comp G.inv x) = C.comp G.src x := by
  rw [← C.comp_assoc, G.tgt_inv]

private theorem map_src_comp {G K : LieGroupoid C} (φ : LieGroupoidMorphism G K)
    {W : C.Obj} (x : C.Hom W G.mor) :
    C.comp K.src (C.comp φ.mapMor x) = C.comp φ.mapObj (C.comp G.src x) := by
  rw [← C.comp_assoc, φ.map_src, C.comp_assoc]

private theorem map_tgt_comp {G K : LieGroupoid C} (φ : LieGroupoidMorphism G K)
    {W : C.Obj} (x : C.Hom W G.mor) :
    C.comp K.tgt (C.comp φ.mapMor x) = C.comp φ.mapObj (C.comp G.tgt x) := by
  rw [← C.comp_assoc, φ.map_tgt, C.comp_assoc]

private theorem map_unit_comp {G K : LieGroupoid C} (φ : LieGroupoidMorphism G K)
    {W : C.Obj} (x : C.Hom W G.obj) :
    C.comp φ.mapMor (C.comp G.unit x) = C.comp K.unit (C.comp φ.mapObj x) := by
  rw [← C.comp_assoc, φ.map_unit, C.comp_assoc]

private theorem ginv_inv (G : LieGroupoid C) :
    C.comp G.inv G.inv = C.id G.mor := by
  have h1 : C.comp G.src (C.comp G.inv G.inv) = C.comp G.tgt G.inv := src_inv_comp G G.inv
  have h2 : C.comp G.src G.inv = C.comp G.tgt (C.id G.mor) := by
    rw [G.src_inv, C.comp_id]
  have h3 : C.comp G.src (gmul G (C.comp G.inv G.inv) G.inv h1) = C.comp G.tgt (C.id G.mor) := by
    rw [gmul_src, G.src_inv, C.comp_id]
  have h4 : C.comp G.src (C.comp G.inv G.inv) = C.comp G.tgt (gmul G G.inv (C.id G.mor) h2) := by
    rw [gmul_tgt, src_inv_comp]
  have hassoc := gmul_assoc G (C.comp G.inv G.inv) G.inv (C.id G.mor) h1 h2 h3 h4
  have hl : gmul G (C.comp G.inv G.inv) G.inv h1 = C.comp G.unit (C.comp G.src G.inv) :=
    gmul_left_inv G G.inv h1
  have hr : gmul G G.inv (C.id G.mor) h2 = C.comp G.unit (C.comp G.src (C.id G.mor)) := by
    have h2' : C.comp G.src (C.comp G.inv (C.id G.mor)) = C.comp G.tgt (C.id G.mor) := by
      rw [C.comp_id]; exact h2
    calc gmul G G.inv (C.id G.mor) h2
        = gmul G (C.comp G.inv (C.id G.mor)) (C.id G.mor) h2' :=
            gmul_congr G (C.comp_id G.inv).symm rfl h2 h2'
      _ = C.comp G.unit (C.comp G.src (C.id G.mor)) := gmul_left_inv G (C.id G.mor) h2'
  have hlhs : gmul G (gmul G (C.comp G.inv G.inv) G.inv h1) (C.id G.mor) h3 = C.id G.mor := by
    have hlu := src_unit_comp G (C.comp G.tgt (C.id G.mor))
    calc gmul G (gmul G (C.comp G.inv G.inv) G.inv h1) (C.id G.mor) h3
        = gmul G (C.comp G.unit (C.comp G.tgt (C.id G.mor))) (C.id G.mor) hlu :=
            gmul_congr G (by rw [hl, G.src_inv, C.comp_id]) rfl h3 hlu
      _ = C.id G.mor := gmul_left_unit G (C.id G.mor) hlu
  have hrhs : gmul G (C.comp G.inv G.inv) (gmul G G.inv (C.id G.mor) h2) h4 =
      C.comp G.inv G.inv := by
    have hru := (tgt_unit_comp G (C.comp G.src (C.comp G.inv G.inv))).symm
    have hsrc_ii : C.comp G.src (C.comp G.inv G.inv) = C.comp G.src (C.id G.mor) := by
      rw [src_inv_comp, G.tgt_inv, C.comp_id]
    calc gmul G (C.comp G.inv G.inv) (gmul G G.inv (C.id G.mor) h2) h4
        = gmul G (C.comp G.inv G.inv) (C.comp G.unit (C.comp G.src (C.comp G.inv G.inv))) hru :=
            gmul_congr G rfl (by rw [hr, hsrc_ii]) h4 hru
      _ = C.comp G.inv G.inv := gmul_right_unit G (C.comp G.inv G.inv) hru
  rw [← hrhs, ← hassoc, hlhs]

private theorem ginv_mul (G : LieGroupoid C) {W : C.Obj} (f g : C.Hom W G.mor)
    (h : C.comp G.src f = C.comp G.tgt g)
    (hinv : C.comp G.src (C.comp G.inv g) = C.comp G.tgt (C.comp G.inv f)) :
    C.comp G.inv (gmul G f g h) = gmul G (C.comp G.inv g) (C.comp G.inv f) hinv := by
  let fg := gmul G f g h
  let igif := gmul G (C.comp G.inv g) (C.comp G.inv f) hinv
  have ha : C.comp G.src (C.comp G.inv fg) = C.comp G.tgt fg := src_inv_comp G fg
  have hb : C.comp G.src fg = C.comp G.tgt igif := by
    rw [gmul_src, gmul_tgt, tgt_inv_comp]
  have h1 : C.comp G.src (gmul G (C.comp G.inv fg) fg ha) = C.comp G.tgt igif := by
    rw [gmul_src]; exact hb
  have h2 : C.comp G.src (C.comp G.inv fg) = C.comp G.tgt (gmul G fg igif hb) := by
    rw [gmul_tgt]; exact ha
  have hassoc := gmul_assoc G (C.comp G.inv fg) fg igif ha hb h1 h2
  have hfg_igif : gmul G fg igif hb = C.comp G.unit (C.comp G.tgt fg) := by
    have h_g_ig : C.comp G.src g = C.comp G.tgt (C.comp G.inv g) := (tgt_inv_comp G g).symm
    have h_fg_ig : C.comp G.src fg = C.comp G.tgt (C.comp G.inv g) := by
      rw [gmul_src]; exact h_g_ig
    have h_f_gig : C.comp G.src f = C.comp G.tgt (gmul G g (C.comp G.inv g) h_g_ig) := by
      rw [gmul_tgt]; exact h
    have h_fg_ig_if : C.comp G.src (gmul G fg (C.comp G.inv g) h_fg_ig) =
        C.comp G.tgt (C.comp G.inv f) := by
      rw [gmul_src, src_inv_comp, tgt_inv_comp]; exact h.symm
    have h_f_if : C.comp G.src f = C.comp G.tgt (C.comp G.inv f) := (tgt_inv_comp G f).symm
    have h_fg_ig_eq : gmul G fg (C.comp G.inv g) h_fg_ig = f := by
      rw [gmul_assoc G f g (C.comp G.inv g) h h_g_ig h_fg_ig h_f_gig]
      have hru := (tgt_unit_comp G (C.comp G.src f)).symm
      calc gmul G f (gmul G g (C.comp G.inv g) h_g_ig) h_f_gig
          = gmul G f (C.comp G.unit (C.comp G.src f)) hru :=
              gmul_congr G rfl (by rw [gmul_right_inv G g h_g_ig, h]) h_f_gig hru
        _ = f := gmul_right_unit G f hru
    calc gmul G fg igif hb
        = gmul G (gmul G fg (C.comp G.inv g) h_fg_ig) (C.comp G.inv f) h_fg_ig_if :=
            (gmul_assoc G fg (C.comp G.inv g) (C.comp G.inv f) h_fg_ig hinv h_fg_ig_if hb).symm
      _ = gmul G f (C.comp G.inv f) h_f_if :=
            gmul_congr G h_fg_ig_eq rfl h_fg_ig_if h_f_if
      _ = C.comp G.unit (C.comp G.tgt f) := gmul_right_inv G f h_f_if
      _ = C.comp G.unit (C.comp G.tgt fg) := by rw [gmul_tgt]
  have hlhs : gmul G (gmul G (C.comp G.inv fg) fg ha) igif h1 = igif := by
    have hlu := src_unit_comp G (C.comp G.tgt igif)
    calc gmul G (gmul G (C.comp G.inv fg) fg ha) igif h1
        = gmul G (C.comp G.unit (C.comp G.tgt igif)) igif hlu :=
            gmul_congr G (by rw [gmul_left_inv G fg ha, hb]) rfl h1 hlu
      _ = igif := gmul_left_unit G igif hlu
  have hrhs : gmul G (C.comp G.inv fg) (gmul G fg igif hb) h2 = C.comp G.inv fg := by
    have hru := (tgt_unit_comp G (C.comp G.src (C.comp G.inv fg))).symm
    calc gmul G (C.comp G.inv fg) (gmul G fg igif hb) h2
        = gmul G (C.comp G.inv fg) (C.comp G.unit (C.comp G.src (C.comp G.inv fg))) hru :=
            gmul_congr G rfl (by rw [hfg_igif, src_inv_comp]) h2 hru
      _ = C.comp G.inv fg := gmul_right_unit G (C.comp G.inv fg) hru
  rw [← hrhs, ← hassoc, hlhs]

private theorem ginv_unit (G : LieGroupoid C) :
    C.comp G.inv G.unit = G.unit := by
  have h1 : C.comp G.src (C.comp G.inv G.unit) = C.comp G.tgt G.unit := src_inv_comp G G.unit
  have hru := (tgt_unit_comp G (C.comp G.src (C.comp G.inv G.unit))).symm
  have hu : C.comp G.unit (C.comp G.src (C.comp G.inv G.unit)) = G.unit := by
    rw [src_inv_comp, G.tgt_unit, C.comp_id]
  calc C.comp G.inv G.unit
      = gmul G (C.comp G.inv G.unit) (C.comp G.unit (C.comp G.src (C.comp G.inv G.unit))) hru :=
          (gmul_right_unit G (C.comp G.inv G.unit) hru).symm
    _ = gmul G (C.comp G.inv G.unit) G.unit h1 := gmul_congr G rfl hu hru h1
    _ = C.comp G.unit (C.comp G.src G.unit) := gmul_left_inv G G.unit h1
    _ = G.unit := by rw [G.src_unit, C.comp_id]

private theorem map_inv {G K : LieGroupoid C} (φ : LieGroupoidMorphism G K) :
    C.comp φ.mapMor G.inv = C.comp K.inv φ.mapMor := by
  have ha : C.comp K.src (C.comp K.inv φ.mapMor) = C.comp K.tgt φ.mapMor := src_inv_comp K φ.mapMor
  have hbG : C.comp G.src (C.id G.mor) = C.comp G.tgt G.inv := by
    rw [C.comp_id, G.tgt_inv]
  have hb : C.comp K.src φ.mapMor = C.comp K.tgt (C.comp φ.mapMor G.inv) := by
    rw [φ.map_src, map_tgt_comp, G.tgt_inv]
  have h1 : C.comp K.src (gmul K (C.comp K.inv φ.mapMor) φ.mapMor ha) =
      C.comp K.tgt (C.comp φ.mapMor G.inv) := by
    rw [gmul_src]; exact hb
  have h2 : C.comp K.src (C.comp K.inv φ.mapMor) =
      C.comp K.tgt (gmul K φ.mapMor (C.comp φ.mapMor G.inv) hb) := by
    rw [gmul_tgt]; exact ha
  have hassoc := gmul_assoc K (C.comp K.inv φ.mapMor) φ.mapMor (C.comp φ.mapMor G.inv) ha hb h1 h2
  have hright : gmul K φ.mapMor (C.comp φ.mapMor G.inv) hb =
      C.comp K.unit (C.comp K.tgt φ.mapMor) := by
    have hK' : C.comp K.src (C.comp φ.mapMor (C.id G.mor)) =
        C.comp K.tgt (C.comp φ.mapMor G.inv) := by
      rw [C.comp_id]; exact hb
    have hG_ri : C.comp G.src (C.id G.mor) = C.comp G.tgt (C.comp G.inv (C.id G.mor)) := by
      rw [C.comp_id, C.comp_id, G.tgt_inv]
    calc gmul K φ.mapMor (C.comp φ.mapMor G.inv) hb
        = gmul K (C.comp φ.mapMor (C.id G.mor)) (C.comp φ.mapMor G.inv) hK' :=
            gmul_congr K (C.comp_id φ.mapMor).symm rfl hb hK'
      _ = C.comp φ.mapMor (gmul G (C.id G.mor) G.inv hbG) :=
            (gmul_map φ (C.id G.mor) G.inv hbG hK').symm
      _ = C.comp φ.mapMor (gmul G (C.id G.mor) (C.comp G.inv (C.id G.mor)) hG_ri) := by
            rw [gmul_congr G rfl (C.comp_id G.inv).symm hbG hG_ri]
      _ = C.comp φ.mapMor (C.comp G.unit (C.comp G.tgt (C.id G.mor))) := by
            rw [gmul_right_inv G (C.id G.mor) hG_ri]
      _ = C.comp K.unit (C.comp K.tgt φ.mapMor) := by
            rw [C.comp_id, map_unit_comp, ← φ.map_tgt]
  have hlhs : gmul K (gmul K (C.comp K.inv φ.mapMor) φ.mapMor ha) (C.comp φ.mapMor G.inv) h1 =
      C.comp φ.mapMor G.inv := by
    have hlu := src_unit_comp K (C.comp K.tgt (C.comp φ.mapMor G.inv))
    calc gmul K (gmul K (C.comp K.inv φ.mapMor) φ.mapMor ha) (C.comp φ.mapMor G.inv) h1
        = gmul K (C.comp K.unit (C.comp K.tgt (C.comp φ.mapMor G.inv))) (C.comp φ.mapMor G.inv) hlu :=
            gmul_congr K (by rw [gmul_left_inv K φ.mapMor ha, hb]) rfl h1 hlu
      _ = C.comp φ.mapMor G.inv := gmul_left_unit K (C.comp φ.mapMor G.inv) hlu
  have hrhs : gmul K (C.comp K.inv φ.mapMor) (gmul K φ.mapMor (C.comp φ.mapMor G.inv) hb) h2 =
      C.comp K.inv φ.mapMor := by
    have hru := (tgt_unit_comp K (C.comp K.src (C.comp K.inv φ.mapMor))).symm
    calc gmul K (C.comp K.inv φ.mapMor) (gmul K φ.mapMor (C.comp φ.mapMor G.inv) hb) h2
        = gmul K (C.comp K.inv φ.mapMor) (C.comp K.unit (C.comp K.src (C.comp K.inv φ.mapMor))) hru :=
            gmul_congr K rfl (by rw [hright, src_inv_comp]) h2 hru
      _ = C.comp K.inv φ.mapMor := gmul_right_unit K (C.comp K.inv φ.mapMor) hru
  rw [← hlhs, hassoc, hrhs]

private theorem pb_swap_isPullback {X Y Z : C.Obj} {f : C.Hom X Z} {g : C.Hom Y Z}
    (sq : PullbackSquare C.Obj C.Hom C.comp f g) :
    IsPullback C.Obj C.Hom C.comp sq.snd sq.fst g f where
  comm := sq.comm.symm
  univ := fun a b hab =>
    ⟨sq.lift b a hab.symm, sq.snd_lift b a hab.symm, sq.fst_lift b a hab.symm,
      fun v hv1 hv2 => sq.lift_unique b a hab.symm v hv2 hv1⟩

end GroupoidHelpers

section WeakPullback

private theorem part1
    (C : SubmersionCategory.{u}) (G H K : LieGroupoid C)
    (φ : LieGroupoidMorphism G K) (ψ : LieGroupoidMorphism H K)
    (hMoerdijk : C.IsSubmersion (C.comp K.tgt (C.pb φ.mapObj K.src K.src_subm).snd)) :
    let pbGK := C.pb φ.mapObj K.src K.src_subm
    let pbG1K := C.pb (C.comp K.tgt φ.mapMor) K.src K.src_subm
    ∃ (W : LieGroupoid C)
      (objGK : C.Hom W.obj pbGK.apex) (objH : C.Hom W.obj H.obj)
      (morGK : C.Hom W.mor pbG1K.apex) (morH : C.Hom W.mor H.mor),
      IsPullback C.Obj C.Hom C.comp objGK objH (C.comp K.tgt pbGK.snd) ψ.mapObj ∧
      IsPullback C.Obj C.Hom C.comp morGK morH
        (C.comp K.tgt pbG1K.snd) (C.comp K.src ψ.mapMor) ∧
      C.comp (C.comp pbGK.fst objGK) W.src = C.comp G.src (C.comp pbG1K.fst morGK) ∧
      (∃ h : C.Hom W.mor (C.pb K.src K.tgt K.tgt_subm).apex,
        C.comp (C.pb K.src K.tgt K.tgt_subm).fst h = C.comp pbG1K.snd morGK ∧
        C.comp (C.pb K.src K.tgt K.tgt_subm).snd h =
          C.comp φ.mapMor (C.comp pbG1K.fst morGK) ∧
        C.comp (C.comp pbGK.snd objGK) W.src = C.comp K.mul h) ∧
      C.comp objH W.src = C.comp H.src morH ∧
      C.comp (C.comp pbGK.fst objGK) W.tgt = C.comp G.tgt (C.comp pbG1K.fst morGK) ∧
      (∃ h : C.Hom W.mor (C.pb K.src K.tgt K.tgt_subm).apex,
        C.comp (C.pb K.src K.tgt K.tgt_subm).fst h = C.comp ψ.mapMor morH ∧
        C.comp (C.pb K.src K.tgt K.tgt_subm).snd h = C.comp pbG1K.snd morGK ∧
        C.comp (C.comp pbGK.snd objGK) W.tgt = C.comp K.mul h) ∧
      C.comp objH W.tgt = C.comp H.tgt morH ∧
      C.IsSubmersion W.src ∧
      C.IsSubmersion W.tgt := by
  let pbGK := C.pb φ.mapObj K.src K.src_subm
  let pbG1K := C.pb (C.comp K.tgt φ.mapMor) K.src K.src_subm
  -- Step 1: Object manifold W0
  let W0Pb := C.pb ψ.mapObj (C.comp K.tgt pbGK.snd) hMoerdijk
  let W0 := W0Pb.apex
  let objGK : C.Hom W0 pbGK.apex := W0Pb.snd
  let objH : C.Hom W0 H.obj := W0Pb.fst
  let pG0 : C.Hom W0 G.obj := C.comp pbGK.fst objGK
  let pK0 : C.Hom W0 K.mor := C.comp pbGK.snd objGK
  let pH0 : C.Hom W0 H.obj := objH
  have hpK0_src : C.comp K.src pK0 = C.comp φ.mapObj pG0 := by
    dsimp [pK0, pG0]
    rw [← C.comp_assoc, ← C.comp_assoc, pbGK.comm]
  have hpK0_tgt : C.comp K.tgt pK0 = C.comp ψ.mapObj pH0 := by
    dsimp [pK0, pH0, objGK, objH]
    rw [← C.comp_assoc, ← W0Pb.comm]
  let mkW0 : ∀ {X : C.Obj} (a : C.Hom X G.obj) (α : C.Hom X K.mor) (b : C.Hom X H.obj),
      C.comp φ.mapObj a = C.comp K.src α →
      C.comp ψ.mapObj b = C.comp K.tgt α →
      C.Hom X W0 := fun a α b h1 h2 =>
    W0Pb.lift b (pbGK.lift a α h1) (by
      rw [C.comp_assoc, pbGK.snd_lift]
      exact h2)
  have W0_ext : ∀ {X : C.Obj} (f g : C.Hom X W0),
      C.comp pG0 f = C.comp pG0 g →
      C.comp pK0 f = C.comp pK0 g →
      C.comp pH0 f = C.comp pH0 g → f = g := by
    intro X f g hG hK hH
    have hGK : C.comp objGK f = C.comp objGK g := by
      have hcomm : C.comp φ.mapObj (C.comp pbGK.fst (C.comp objGK g)) =
          C.comp K.src (C.comp pbGK.snd (C.comp objGK g)) := by
        rw [← C.comp_assoc φ.mapObj, pbGK.comm, C.comp_assoc]
      calc C.comp objGK f
          = pbGK.lift (C.comp pbGK.fst (C.comp objGK g)) (C.comp pbGK.snd (C.comp objGK g)) hcomm :=
              pbGK.lift_unique _ _ hcomm (C.comp objGK f)
                (by rw [← C.comp_assoc]; exact hG.trans (C.comp_assoc _ _ _))
                (by rw [← C.comp_assoc]; exact hK.trans (C.comp_assoc _ _ _))
        _ = C.comp objGK g :=
              (pbGK.lift_unique _ _ hcomm (C.comp objGK g) rfl rfl).symm
    have hcommW : C.comp ψ.mapObj (C.comp W0Pb.fst g) =
        C.comp (C.comp K.tgt pbGK.snd) (C.comp W0Pb.snd g) := by
      rw [← C.comp_assoc ψ.mapObj, W0Pb.comm, C.comp_assoc]
    calc f = W0Pb.lift (C.comp W0Pb.fst g) (C.comp W0Pb.snd g) hcommW :=
            W0Pb.lift_unique _ _ hcommW f hH hGK
      _ = g := (W0Pb.lift_unique _ _ hcommW g rfl rfl).symm

  -- Step 2: Show `t_K ∘ pr2 : pbG1K.apex → K.obj` is a submersion
  have hG1K_subm : C.IsSubmersion (C.comp K.tgt pbG1K.snd) := by
    let Q := C.pb pbGK.fst G.tgt G.tgt_subm
    have hQ_subm : C.IsSubmersion Q.fst := C.pb_fst_subm pbGK.fst G.tgt G.tgt_subm
    let eFwd : C.Hom pbG1K.apex Q.apex :=
      Q.lift
        (pbGK.lift (C.comp G.tgt pbG1K.fst) pbG1K.snd (by
          rw [← C.comp_assoc, ← φ.map_tgt]
          exact pbG1K.comm))
        pbG1K.fst
        (by rw [pbGK.fst_lift])
    let eBwd : C.Hom Q.apex pbG1K.apex :=
      pbG1K.lift Q.snd (C.comp pbGK.snd Q.fst) (by
        rw [φ.map_tgt, C.comp_assoc, ← Q.comm, ← C.comp_assoc φ.mapObj, pbGK.comm, C.comp_assoc])
    have h_bwd_fwd : C.comp eBwd eFwd = C.id pbG1K.apex := by
      have hcomm : C.comp (C.comp K.tgt φ.mapMor) pbG1K.fst = C.comp K.src pbG1K.snd := pbG1K.comm
      calc C.comp eBwd eFwd
          = pbG1K.lift pbG1K.fst pbG1K.snd hcomm := by
              apply pbG1K.lift_unique
              · dsimp [eBwd, eFwd]
                rw [← C.comp_assoc, pbG1K.fst_lift, Q.snd_lift]
              · dsimp [eBwd, eFwd]
                rw [← C.comp_assoc, pbG1K.snd_lift, C.comp_assoc, Q.fst_lift, pbGK.snd_lift]
        _ = C.id pbG1K.apex := (pbG1K.lift_unique _ _ hcomm (C.id _) (C.comp_id _) (C.comp_id _)).symm
    have h_fwd_bwd : C.comp eFwd eBwd = C.id Q.apex := by
      have hcomm : C.comp pbGK.fst Q.fst = C.comp G.tgt Q.snd := Q.comm
      calc C.comp eFwd eBwd
          = Q.lift Q.fst Q.snd hcomm := by
              apply Q.lift_unique
              · dsimp [eFwd, eBwd]
                rw [← C.comp_assoc, Q.fst_lift]
                have hcommGK : C.comp φ.mapObj (C.comp pbGK.fst Q.fst) =
                    C.comp K.src (C.comp pbGK.snd Q.fst) := by
                  rw [← C.comp_assoc φ.mapObj, pbGK.comm, C.comp_assoc]
                calc C.comp (pbGK.lift (C.comp G.tgt pbG1K.fst) pbG1K.snd _)
                      (pbG1K.lift Q.snd (C.comp pbGK.snd Q.fst) _)
                    = pbGK.lift (C.comp pbGK.fst Q.fst) (C.comp pbGK.snd Q.fst) hcommGK := by
                        apply pbGK.lift_unique
                        · rw [← C.comp_assoc, pbGK.fst_lift, C.comp_assoc, pbG1K.fst_lift, ← Q.comm]
                        · rw [← C.comp_assoc, pbGK.snd_lift, pbG1K.snd_lift]
                  _ = Q.fst := (pbGK.lift_unique _ _ hcommGK Q.fst rfl rfl).symm
              · dsimp [eFwd, eBwd]
                rw [← C.comp_assoc, Q.snd_lift, pbG1K.fst_lift]
        _ = C.id Q.apex := (Q.lift_unique _ _ hcomm (C.id _) (C.comp_id _) (C.comp_id _)).symm
    have he_subm : C.IsSubmersion eFwd := C.iso_subm eFwd eBwd h_bwd_fwd h_fwd_bwd
    have hfactor : C.comp K.tgt pbG1K.snd = C.comp (C.comp K.tgt pbGK.snd) (C.comp Q.fst eFwd) := by
      dsimp [eFwd]
      rw [Q.fst_lift, C.comp_assoc, pbGK.snd_lift]
    rw [hfactor]
    exact C.comp_subm hMoerdijk (C.comp_subm hQ_subm he_subm)

  -- Step 3: Morphism manifold W1
  let W1Pb := C.pb (C.comp K.src ψ.mapMor) (C.comp K.tgt pbG1K.snd) hG1K_subm
  let W1 := W1Pb.apex
  let morGK : C.Hom W1 pbG1K.apex := W1Pb.snd
  let morH : C.Hom W1 H.mor := W1Pb.fst
  let pG1 : C.Hom W1 G.mor := C.comp pbG1K.fst morGK
  let pK1 : C.Hom W1 K.mor := C.comp pbG1K.snd morGK
  let pH1 : C.Hom W1 H.mor := morH
  have hpK1_src : C.comp K.src pK1 = C.comp K.tgt (C.comp φ.mapMor pG1) := by
    dsimp [pK1, pG1]
    rw [← C.comp_assoc, ← pbG1K.comm, C.comp_assoc, C.comp_assoc]
  have hpK1_tgt : C.comp K.tgt pK1 = C.comp K.src (C.comp ψ.mapMor pH1) := by
    dsimp [pK1, pH1, morGK, morH]
    rw [← C.comp_assoc, ← W1Pb.comm, C.comp_assoc]
  let mkW1 : ∀ {X : C.Obj} (u : C.Hom X G.mor) (γ : C.Hom X K.mor) (v : C.Hom X H.mor),
      C.comp K.tgt (C.comp φ.mapMor u) = C.comp K.src γ →
      C.comp K.src (C.comp ψ.mapMor v) = C.comp K.tgt γ →
      C.Hom X W1 := fun u γ v h1 h2 =>
    W1Pb.lift v (pbG1K.lift u γ (by rw [C.comp_assoc]; exact h1)) (by
      rw [C.comp_assoc K.tgt pbG1K.snd, pbG1K.snd_lift, C.comp_assoc]
      exact h2)
  have W1_ext : ∀ {X : C.Obj} (f g : C.Hom X W1),
      C.comp pG1 f = C.comp pG1 g →
      C.comp pK1 f = C.comp pK1 g →
      C.comp pH1 f = C.comp pH1 g → f = g := by
    intro X f g hG hK hH
    have hGK : C.comp morGK f = C.comp morGK g := by
      have hcomm : C.comp (C.comp K.tgt φ.mapMor) (C.comp pbG1K.fst (C.comp morGK g)) =
          C.comp K.src (C.comp pbG1K.snd (C.comp morGK g)) := by
        rw [← C.comp_assoc (C.comp K.tgt φ.mapMor), pbG1K.comm, C.comp_assoc]
      calc C.comp morGK f
          = pbG1K.lift (C.comp pbG1K.fst (C.comp morGK g))
              (C.comp pbG1K.snd (C.comp morGK g)) hcomm :=
              pbG1K.lift_unique _ _ hcomm (C.comp morGK f)
                (by rw [← C.comp_assoc]; exact hG.trans (C.comp_assoc _ _ _))
                (by rw [← C.comp_assoc]; exact hK.trans (C.comp_assoc _ _ _))
        _ = C.comp morGK g :=
              (pbG1K.lift_unique _ _ hcomm (C.comp morGK g) rfl rfl).symm
    have hcommW : C.comp (C.comp K.src ψ.mapMor) (C.comp W1Pb.fst g) =
        C.comp (C.comp K.tgt pbG1K.snd) (C.comp W1Pb.snd g) := by
      rw [← C.comp_assoc (C.comp K.src ψ.mapMor), W1Pb.comm, C.comp_assoc]
    calc f = W1Pb.lift (C.comp W1Pb.fst g) (C.comp W1Pb.snd g) hcommW :=
            W1Pb.lift_unique _ _ hcommW f hH hGK
      _ = g := (W1Pb.lift_unique _ _ hcommW g rfl rfl).symm

  -- Step 4: Source and target maps of W
  let W_src : C.Hom W1 W0 :=
    mkW0
      (C.comp G.src pG1)
      (gmul K pK1 (C.comp φ.mapMor pG1) hpK1_src)
      (C.comp H.src pH1)
      (by rw [gmul_src, map_src_comp])
      (by rw [gmul_tgt, hpK1_tgt, map_src_comp])
  let W_tgt : C.Hom W1 W0 :=
    mkW0
      (C.comp G.tgt pG1)
      (gmul K (C.comp ψ.mapMor pH1) pK1 hpK1_tgt.symm)
      (C.comp H.tgt pH1)
      (by rw [gmul_src, hpK1_src, map_tgt_comp])
      (by rw [gmul_tgt, map_tgt_comp])

  have W_src_G : C.comp pG0 W_src = C.comp G.src pG1 := by dsimp [pG0, objGK, W_src, mkW0]; rw [C.comp_assoc, W0Pb.snd_lift, pbGK.fst_lift]
  have W_src_K : C.comp pK0 W_src = gmul K pK1 (C.comp φ.mapMor pG1) hpK1_src := by dsimp [pK0, objGK, W_src, mkW0]; rw [C.comp_assoc, W0Pb.snd_lift, pbGK.snd_lift]
  have W_src_H : C.comp pH0 W_src = C.comp H.src pH1 := by dsimp [pH0, objH, W_src, mkW0]; rw [W0Pb.fst_lift]
  have W_tgt_G : C.comp pG0 W_tgt = C.comp G.tgt pG1 := by dsimp [pG0, objGK, W_tgt, mkW0]; rw [C.comp_assoc, W0Pb.snd_lift, pbGK.fst_lift]
  have W_tgt_K : C.comp pK0 W_tgt = gmul K (C.comp ψ.mapMor pH1) pK1 hpK1_tgt.symm := by dsimp [pK0, objGK, W_tgt, mkW0]; rw [C.comp_assoc, W0Pb.snd_lift, pbGK.snd_lift]
  have W_tgt_H : C.comp pH0 W_tgt = C.comp H.tgt pH1 := by dsimp [pH0, objH, W_tgt, mkW0]; rw [W0Pb.fst_lift]

  -- Step 5: Prove `W_src` is a submersion via the isomorphism `W1 ≅ (W0 ×_{G0} G1) ×_{H0} H1`
  have W_src_subm : C.IsSubmersion W_src := by
    let Ps1 := C.pb pG0 G.src G.src_subm
    let Ps2 := C.pb (C.comp pH0 Ps1.fst) H.src H.src_subm
    have hPs1_subm : C.IsSubmersion Ps1.fst := C.pb_fst_subm pG0 G.src G.src_subm
    have hPs2_subm : C.IsSubmersion Ps2.fst := C.pb_fst_subm (C.comp pH0 Ps1.fst) H.src H.src_subm
    let F : C.Hom W1 Ps2.apex :=
      Ps2.lift
        (Ps1.lift W_src pG1 W_src_G)
        pH1
        (by rw [C.comp_assoc, Ps1.fst_lift]; exact W_src_H)
    let w0P : C.Hom Ps2.apex W0 := C.comp Ps1.fst Ps2.fst
    let uP : C.Hom Ps2.apex G.mor := C.comp Ps1.snd Ps2.fst
    let vP : C.Hom Ps2.apex H.mor := Ps2.snd
    have huP_src : C.comp G.src uP = C.comp pG0 w0P := by
      dsimp [uP, w0P]
      rw [← C.comp_assoc, ← Ps1.comm, C.comp_assoc]
    have hvP_src : C.comp H.src vP = C.comp pH0 w0P := by
      dsimp [vP, w0P]
      rw [← Ps2.comm, C.comp_assoc]
    have hcomp_α_invu : C.comp K.src (C.comp pK0 w0P) =
        C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor uP)) := by
      rw [← C.comp_assoc K.src pK0, hpK0_src, C.comp_assoc, ← huP_src, tgt_inv_comp, map_src_comp]
    let G_inv : C.Hom Ps2.apex W1 :=
      mkW1
        uP
        (gmul K (C.comp pK0 w0P) (C.comp K.inv (C.comp φ.mapMor uP)) hcomp_α_invu)
        vP
        (by rw [gmul_src, src_inv_comp])
        (by rw [gmul_tgt, ← C.comp_assoc K.tgt pK0, hpK0_tgt, C.comp_assoc, ← hvP_src, map_src_comp])
    have G_inv_G : C.comp pG1 G_inv = uP := by dsimp [pG1, morGK, G_inv, mkW1]; rw [C.comp_assoc, W1Pb.snd_lift, pbG1K.fst_lift]
    have G_inv_K : C.comp pK1 G_inv =
        gmul K (C.comp pK0 w0P) (C.comp K.inv (C.comp φ.mapMor uP)) hcomp_α_invu := by dsimp [pK1, morGK, G_inv, mkW1]; rw [C.comp_assoc, W1Pb.snd_lift, pbG1K.snd_lift]
    have G_inv_H : C.comp pH1 G_inv = vP := by dsimp [pH1, morH, G_inv, mkW1]; rw [W1Pb.fst_lift]
    have hGF : C.comp G_inv F = C.id W1 := by
      apply W1_ext
      · rw [C.comp_id, ← C.comp_assoc]
        rw [G_inv_G]
        dsimp [uP, F]
        rw [C.comp_assoc, Ps2.fst_lift, Ps1.snd_lift]
      · rw [C.comp_id, ← C.comp_assoc]
        rw [G_inv_K]
        have hcomp_eq : C.comp (gmul K (C.comp pK0 w0P) (C.comp K.inv (C.comp φ.mapMor uP))
            hcomp_α_invu) F =
            gmul K (gmul K pK1 (C.comp φ.mapMor pG1) hpK1_src)
              (C.comp K.inv (C.comp φ.mapMor pG1)) (by rw [gmul_src, tgt_inv_comp]) := by
          have hk1 : C.comp K.src (C.comp (C.comp pK0 w0P) F) =
              C.comp K.tgt (C.comp (C.comp K.inv (C.comp φ.mapMor uP)) F) := by
            exact gmul_comp_compat K F hcomp_α_invu
          rw [gmul_comp K _ _ F hcomp_α_invu hk1]
          apply gmul_congr
          · rw [C.comp_assoc pK0 w0P F]
            dsimp [w0P, F]
            rw [C.comp_assoc Ps1.fst Ps2.fst, Ps2.fst_lift, Ps1.fst_lift]
            exact W_src_K
          · dsimp [uP, F]
            rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, Ps2.fst_lift, Ps1.snd_lift]
        rw [hcomp_eq]
        have h_u_iu : C.comp K.src (C.comp φ.mapMor pG1) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor pG1)) := (tgt_inv_comp K _).symm
        have h_k_uiu : C.comp K.src pK1 =
            C.comp K.tgt (gmul K (C.comp φ.mapMor pG1) (C.comp K.inv (C.comp φ.mapMor pG1)) h_u_iu) := by
          rw [gmul_tgt]; exact hpK1_src
        rw [gmul_assoc K pK1 (C.comp φ.mapMor pG1) (C.comp K.inv (C.comp φ.mapMor pG1))
          hpK1_src h_u_iu _ h_k_uiu]
        have hru := (tgt_unit_comp K (C.comp K.src pK1)).symm
        calc gmul K pK1 (gmul K (C.comp φ.mapMor pG1) (C.comp K.inv (C.comp φ.mapMor pG1)) h_u_iu) h_k_uiu
            = gmul K pK1 (C.comp K.unit (C.comp K.src pK1)) hru :=
                gmul_congr K rfl (by rw [gmul_right_inv K _ h_u_iu, hpK1_src]) h_k_uiu hru
          _ = pK1 := gmul_right_unit K pK1 hru
      · rw [C.comp_id, ← C.comp_assoc]
        rw [G_inv_H]
        dsimp [vP, F]
        rw [Ps2.snd_lift]
    have hFG : C.comp F G_inv = C.id Ps2.apex := by
      have hcomm2 : C.comp (C.comp pH0 Ps1.fst) Ps2.fst = C.comp H.src Ps2.snd := Ps2.comm
      calc C.comp F G_inv
          = Ps2.lift Ps2.fst Ps2.snd hcomm2 := by
              apply Ps2.lift_unique
              · dsimp [F]
                rw [← C.comp_assoc, Ps2.fst_lift]
                have hcomm1' : C.comp pG0 w0P = C.comp G.src uP := huP_src.symm
                calc C.comp (Ps1.lift W_src pG1 W_src_G) G_inv
                    = Ps1.lift w0P uP hcomm1' := by
                        apply Ps1.lift_unique
                        · rw [← C.comp_assoc, Ps1.fst_lift]
                          apply W0_ext
                          · rw [← C.comp_assoc, W_src_G, C.comp_assoc]
                            rw [G_inv_G]
                            exact huP_src
                          · rw [← C.comp_assoc, W_src_K]
                            have hk2 : C.comp K.src (C.comp pK1 G_inv) =
                                C.comp K.tgt (C.comp (C.comp φ.mapMor pG1) G_inv) := by
                              exact gmul_comp_compat K _ hpK1_src
                            rw [gmul_comp K pK1 (C.comp φ.mapMor pG1) G_inv hpK1_src hk2]
                            have hiu_u : C.comp K.src (C.comp K.inv (C.comp φ.mapMor uP)) =
                                C.comp K.tgt (C.comp φ.mapMor uP) := src_inv_comp K _
                            have h1' : C.comp K.src (gmul K (C.comp pK0 w0P)
                                (C.comp K.inv (C.comp φ.mapMor uP)) hcomp_α_invu) =
                                C.comp K.tgt (C.comp φ.mapMor uP) := by
                              rw [gmul_src]; exact hiu_u
                            have h2' : C.comp K.src (C.comp pK0 w0P) =
                                C.comp K.tgt (gmul K (C.comp K.inv (C.comp φ.mapMor uP))
                                  (C.comp φ.mapMor uP) hiu_u) := by
                              rw [gmul_tgt]; exact hcomp_α_invu
                            have hru := (tgt_unit_comp K (C.comp K.src (C.comp pK0 w0P))).symm
                            have hsrc_α : C.comp K.src (C.comp pK0 w0P) =
                                C.comp K.src (C.comp φ.mapMor uP) := by
                              rw [← C.comp_assoc K.src pK0, hpK0_src, C.comp_assoc, ← huP_src,
                                map_src_comp]
                            calc gmul K (C.comp pK1 G_inv) (C.comp (C.comp φ.mapMor pG1) G_inv) hk2
                                = gmul K (gmul K (C.comp pK0 w0P) (C.comp K.inv (C.comp φ.mapMor uP))
                                    hcomp_α_invu) (C.comp φ.mapMor uP) h1' := by
                                    apply gmul_congr
                                    · exact G_inv_K
                                    · rw [C.comp_assoc]; rw [G_inv_G]
                              _ = gmul K (C.comp pK0 w0P) (gmul K (C.comp K.inv (C.comp φ.mapMor uP))
                                    (C.comp φ.mapMor uP) hiu_u) h2' :=
                                    gmul_assoc K _ _ _ hcomp_α_invu hiu_u h1' h2'
                              _ = gmul K (C.comp pK0 w0P)
                                    (C.comp K.unit (C.comp K.src (C.comp pK0 w0P))) hru :=
                                    gmul_congr K rfl (by rw [gmul_left_inv K _ hiu_u, hsrc_α]) h2' hru
                              _ = C.comp pK0 w0P := gmul_right_unit K _ hru
                          · rw [← C.comp_assoc, W_src_H, C.comp_assoc]
                            rw [G_inv_H]
                            exact hvP_src
                        · rw [← C.comp_assoc, Ps1.snd_lift]
                          rw [G_inv_G]
                  _ = Ps2.fst := (Ps1.lift_unique w0P uP hcomm1' Ps2.fst rfl rfl).symm
              · dsimp [F]
                rw [← C.comp_assoc, Ps2.snd_lift]
                rw [G_inv_H]
        _ = C.id Ps2.apex := (Ps2.lift_unique _ _ hcomm2 (C.id _) (C.comp_id _) (C.comp_id _)).symm
    have hF_subm : C.IsSubmersion F := C.iso_subm F G_inv hGF hFG
    have hfactor : W_src = C.comp (C.comp Ps1.fst Ps2.fst) F := by
      dsimp [F]
      rw [C.comp_assoc, Ps2.fst_lift, Ps1.fst_lift]
    rw [hfactor]
    exact C.comp_subm (C.comp_subm hPs1_subm hPs2_subm) hF_subm

  -- Step 6: Inverse map of W, and `W_tgt_subm` via `W_tgt = W_src ∘ W_inv`
  have h_inv_mid1 : C.comp K.src (gmul K (C.comp ψ.mapMor pH1) pK1 hpK1_tgt.symm) =
      C.comp K.tgt (C.comp φ.mapMor pG1) := by
    rw [gmul_src]; exact hpK1_src
  let W_inv : C.Hom W1 W1 :=
    mkW1
      (C.comp G.inv pG1)
      (gmul K (gmul K (C.comp ψ.mapMor pH1) pK1 hpK1_tgt.symm) (C.comp φ.mapMor pG1) h_inv_mid1)
      (C.comp H.inv pH1)
      (by rw [gmul_src, map_tgt_comp, tgt_inv_comp, map_src_comp])
      (by rw [gmul_tgt, gmul_tgt, map_src_comp, src_inv_comp, map_tgt_comp])
  have W_inv_G : C.comp pG1 W_inv = C.comp G.inv pG1 := by dsimp [pG1, morGK, W_inv, mkW1]; rw [C.comp_assoc, W1Pb.snd_lift, pbG1K.fst_lift]
  have W_inv_K : C.comp pK1 W_inv =
      gmul K (gmul K (C.comp ψ.mapMor pH1) pK1 hpK1_tgt.symm) (C.comp φ.mapMor pG1) h_inv_mid1 :=
    by dsimp [pK1, morGK, W_inv, mkW1]; rw [C.comp_assoc, W1Pb.snd_lift, pbG1K.snd_lift]
  have W_inv_H : C.comp pH1 W_inv = C.comp H.inv pH1 := by dsimp [pH1, morH, W_inv, mkW1]; rw [W1Pb.fst_lift]

  have W_src_inv : C.comp W_src W_inv = W_tgt := by
    apply W0_ext
    · rw [← C.comp_assoc, W_src_G, C.comp_assoc, W_inv_G, src_inv_comp, W_tgt_G]
    · rw [← C.comp_assoc, W_src_K, W_tgt_K]
      have hk : C.comp K.src (C.comp pK1 W_inv) =
          C.comp K.tgt (C.comp (C.comp φ.mapMor pG1) W_inv) := by
        exact gmul_comp_compat K _ hpK1_src
      rw [gmul_comp K pK1 (C.comp φ.mapMor pG1) W_inv hpK1_src hk]
      have hφi : C.comp (C.comp φ.mapMor pG1) W_inv = C.comp K.inv (C.comp φ.mapMor pG1) := by
        rw [C.comp_assoc, W_inv_G, ← C.comp_assoc φ.mapMor G.inv, map_inv φ, C.comp_assoc]
      let α' := gmul K (C.comp ψ.mapMor pH1) pK1 hpK1_tgt.symm
      have h_u_iu : C.comp K.src (C.comp φ.mapMor pG1) =
          C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor pG1)) := (tgt_inv_comp K _).symm
      have h1 : C.comp K.src (gmul K α' (C.comp φ.mapMor pG1) h_inv_mid1) =
          C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor pG1)) := by
        rw [gmul_src]; exact h_u_iu
      have h2 : C.comp K.src α' =
          C.comp K.tgt (gmul K (C.comp φ.mapMor pG1) (C.comp K.inv (C.comp φ.mapMor pG1)) h_u_iu) := by
        rw [gmul_tgt]; exact h_inv_mid1
      have hru := (tgt_unit_comp K (C.comp K.src α')).symm
      calc gmul K (C.comp pK1 W_inv) (C.comp (C.comp φ.mapMor pG1) W_inv) hk
          = gmul K (gmul K α' (C.comp φ.mapMor pG1) h_inv_mid1)
              (C.comp K.inv (C.comp φ.mapMor pG1)) h1 :=
              gmul_congr K W_inv_K hφi hk h1
        _ = gmul K α' (gmul K (C.comp φ.mapMor pG1) (C.comp K.inv (C.comp φ.mapMor pG1)) h_u_iu) h2 :=
              gmul_assoc K _ _ _ h_inv_mid1 h_u_iu h1 h2
        _ = gmul K α' (C.comp K.unit (C.comp K.src α')) hru :=
              gmul_congr K rfl (by rw [gmul_right_inv K _ h_u_iu, h_inv_mid1]) h2 hru
        _ = α' := gmul_right_unit K α' hru
    · rw [← C.comp_assoc, W_src_H, C.comp_assoc, W_inv_H, src_inv_comp, W_tgt_H]

  have W_inv_inv : C.comp W_inv W_inv = C.id W1 := by
    apply W1_ext
    · rw [C.comp_id, ← C.comp_assoc, W_inv_G, C.comp_assoc, W_inv_G,
        ← C.comp_assoc G.inv G.inv, ginv_inv G, C.id_comp]
    · rw [C.comp_id, ← C.comp_assoc, W_inv_K]
      have hk1 : C.comp K.src (C.comp (gmul K (C.comp ψ.mapMor pH1) pK1 hpK1_tgt.symm) W_inv) =
          C.comp K.tgt (C.comp (C.comp φ.mapMor pG1) W_inv) := by
        exact gmul_comp_compat K _ h_inv_mid1
      rw [gmul_comp K _ _ W_inv h_inv_mid1 hk1]
      have hmid_inv : C.comp (gmul K (C.comp ψ.mapMor pH1) pK1 hpK1_tgt.symm) W_inv =
          gmul K pK1 (C.comp φ.mapMor pG1) hpK1_src := by
        have hk2 : C.comp K.src (C.comp (C.comp ψ.mapMor pH1) W_inv) =
            C.comp K.tgt (C.comp pK1 W_inv) := by
          exact gmul_comp_compat K _ hpK1_tgt.symm
        rw [gmul_comp K _ _ W_inv hpK1_tgt.symm hk2]
        have hψi : C.comp (C.comp ψ.mapMor pH1) W_inv = C.comp K.inv (C.comp ψ.mapMor pH1) := by
          rw [C.comp_assoc, W_inv_H, ← C.comp_assoc ψ.mapMor H.inv, map_inv ψ, C.comp_assoc]
        have h_iv_v : C.comp K.src (C.comp K.inv (C.comp ψ.mapMor pH1)) =
            C.comp K.tgt (C.comp ψ.mapMor pH1) := src_inv_comp K _
        let γu := gmul K pK1 (C.comp φ.mapMor pG1) hpK1_src
        have h_v_γu : C.comp K.src (C.comp ψ.mapMor pH1) = C.comp K.tgt γu := by
          rw [gmul_tgt]; exact hpK1_tgt.symm
        have h_iv_vγu : C.comp K.src (C.comp K.inv (C.comp ψ.mapMor pH1)) =
            C.comp K.tgt (gmul K (C.comp ψ.mapMor pH1) γu h_v_γu) := by
          rw [gmul_tgt]; exact h_iv_v
        have h_ivv_γu : C.comp K.src (gmul K (C.comp K.inv (C.comp ψ.mapMor pH1))
            (C.comp ψ.mapMor pH1) h_iv_v) = C.comp K.tgt γu := by
          rw [gmul_src]; exact h_v_γu
        have hW_inv_K' : C.comp pK1 W_inv = gmul K (C.comp ψ.mapMor pH1) γu h_v_γu := by
          rw [W_inv_K]
          exact gmul_assoc K (C.comp ψ.mapMor pH1) pK1 (C.comp φ.mapMor pG1)
            hpK1_tgt.symm hpK1_src h_inv_mid1 h_v_γu
        have hlu := src_unit_comp K (C.comp K.tgt γu)
        calc gmul K (C.comp (C.comp ψ.mapMor pH1) W_inv) (C.comp pK1 W_inv) hk2
            = gmul K (C.comp K.inv (C.comp ψ.mapMor pH1))
                (gmul K (C.comp ψ.mapMor pH1) γu h_v_γu) h_iv_vγu :=
                gmul_congr K hψi hW_inv_K' hk2 h_iv_vγu
          _ = gmul K (gmul K (C.comp K.inv (C.comp ψ.mapMor pH1)) (C.comp ψ.mapMor pH1) h_iv_v)
                γu h_ivv_γu :=
                (gmul_assoc K _ _ _ h_iv_v h_v_γu h_ivv_γu h_iv_vγu).symm
          _ = gmul K (C.comp K.unit (C.comp K.tgt γu)) γu hlu :=
                gmul_congr K (by rw [gmul_left_inv K _ h_iv_v, h_v_γu]) rfl h_ivv_γu hlu
          _ = γu := gmul_left_unit K γu hlu
      have hφi : C.comp (C.comp φ.mapMor pG1) W_inv = C.comp K.inv (C.comp φ.mapMor pG1) := by
        rw [C.comp_assoc, W_inv_G, ← C.comp_assoc φ.mapMor G.inv, map_inv φ, C.comp_assoc]
      have h_u_iu : C.comp K.src (C.comp φ.mapMor pG1) =
          C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor pG1)) := (tgt_inv_comp K _).symm
      have h1 : C.comp K.src (gmul K pK1 (C.comp φ.mapMor pG1) hpK1_src) =
          C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor pG1)) := by
        rw [gmul_src]; exact h_u_iu
      have h2 : C.comp K.src pK1 =
          C.comp K.tgt (gmul K (C.comp φ.mapMor pG1) (C.comp K.inv (C.comp φ.mapMor pG1)) h_u_iu) := by
        rw [gmul_tgt]; exact hpK1_src
      have hru := (tgt_unit_comp K (C.comp K.src pK1)).symm
      calc gmul K (C.comp (gmul K (C.comp ψ.mapMor pH1) pK1 hpK1_tgt.symm) W_inv)
            (C.comp (C.comp φ.mapMor pG1) W_inv) hk1
          = gmul K (gmul K pK1 (C.comp φ.mapMor pG1) hpK1_src)
              (C.comp K.inv (C.comp φ.mapMor pG1)) h1 :=
              gmul_congr K hmid_inv hφi hk1 h1
        _ = gmul K pK1 (gmul K (C.comp φ.mapMor pG1) (C.comp K.inv (C.comp φ.mapMor pG1)) h_u_iu) h2 :=
              gmul_assoc K _ _ _ hpK1_src h_u_iu h1 h2
        _ = gmul K pK1 (C.comp K.unit (C.comp K.src pK1)) hru :=
              gmul_congr K rfl (by rw [gmul_right_inv K _ h_u_iu, hpK1_src]) h2 hru
        _ = pK1 := gmul_right_unit K pK1 hru
    · rw [C.comp_id, ← C.comp_assoc, W_inv_H, C.comp_assoc, W_inv_H,
        ← C.comp_assoc H.inv H.inv, ginv_inv H, C.id_comp]

  have W_tgt_inv : C.comp W_tgt W_inv = W_src := by
    rw [← W_src_inv, C.comp_assoc, W_inv_inv, C.comp_id]

  have W_tgt_subm : C.IsSubmersion W_tgt := by
    rw [← W_src_inv]
    exact C.comp_subm W_src_subm (C.iso_subm W_inv W_inv W_inv_inv W_inv_inv)

  -- Step 7: Unit map of W
  let W_unit : C.Hom W0 W1 :=
    mkW1
      (C.comp G.unit pG0)
      pK0
      (C.comp H.unit pH0)
      (by rw [map_tgt_comp, tgt_unit_comp, hpK0_src])
      (by rw [map_src_comp, src_unit_comp, hpK0_tgt])
  have W_unit_G : C.comp pG1 W_unit = C.comp G.unit pG0 := by dsimp [pG1, morGK, W_unit, mkW1]; rw [C.comp_assoc, W1Pb.snd_lift, pbG1K.fst_lift]
  have W_unit_K : C.comp pK1 W_unit = pK0 := by dsimp [pK1, morGK, W_unit, mkW1]; rw [C.comp_assoc, W1Pb.snd_lift, pbG1K.snd_lift]
  have W_unit_H : C.comp pH1 W_unit = C.comp H.unit pH0 := by dsimp [pH1, morH, W_unit, mkW1]; rw [W1Pb.fst_lift]

  have W_src_unit : C.comp W_src W_unit = C.id W0 := by
    apply W0_ext
    · rw [C.comp_id, ← C.comp_assoc, W_src_G, C.comp_assoc, W_unit_G, src_unit_comp]
    · rw [C.comp_id, ← C.comp_assoc, W_src_K]
      have hk : C.comp K.src (C.comp pK1 W_unit) =
          C.comp K.tgt (C.comp (C.comp φ.mapMor pG1) W_unit) := by
        exact gmul_comp_compat K _ hpK1_src
      rw [gmul_comp K pK1 (C.comp φ.mapMor pG1) W_unit hpK1_src hk]
      have hru := (tgt_unit_comp K (C.comp K.src pK0)).symm
      calc gmul K (C.comp pK1 W_unit) (C.comp (C.comp φ.mapMor pG1) W_unit) hk
          = gmul K pK0 (C.comp K.unit (C.comp K.src pK0)) hru :=
              gmul_congr K W_unit_K
                (by rw [C.comp_assoc, W_unit_G, map_unit_comp, ← hpK0_src]) hk hru
        _ = pK0 := gmul_right_unit K pK0 hru
    · rw [C.comp_id, ← C.comp_assoc, W_src_H, C.comp_assoc, W_unit_H, src_unit_comp]

  have W_tgt_unit : C.comp W_tgt W_unit = C.id W0 := by
    apply W0_ext
    · rw [C.comp_id, ← C.comp_assoc, W_tgt_G, C.comp_assoc, W_unit_G, tgt_unit_comp]
    · rw [C.comp_id, ← C.comp_assoc, W_tgt_K]
      have hk : C.comp K.src (C.comp (C.comp ψ.mapMor pH1) W_unit) =
          C.comp K.tgt (C.comp pK1 W_unit) := by
        exact gmul_comp_compat K _ hpK1_tgt.symm
      rw [gmul_comp K (C.comp ψ.mapMor pH1) pK1 W_unit hpK1_tgt.symm hk]
      have hlu := src_unit_comp K (C.comp K.tgt pK0)
      calc gmul K (C.comp (C.comp ψ.mapMor pH1) W_unit) (C.comp pK1 W_unit) hk
          = gmul K (C.comp K.unit (C.comp K.tgt pK0)) pK0 hlu :=
              gmul_congr K
                (by rw [C.comp_assoc, W_unit_H, map_unit_comp, ← hpK0_tgt]) W_unit_K hk hlu
        _ = pK0 := gmul_left_unit K pK0 hlu
    · rw [C.comp_id, ← C.comp_assoc, W_tgt_H, C.comp_assoc, W_unit_H, tgt_unit_comp]

  -- Step 8: Multiplication map of W
  let W2Pb := C.pb W_src W_tgt W_tgt_subm
  let u2 := C.comp pG1 W2Pb.fst
  let γ2 := C.comp pK1 W2Pb.fst
  let v2 := C.comp pH1 W2Pb.fst
  let u1 := C.comp pG1 W2Pb.snd
  let γ1 := C.comp pK1 W2Pb.snd
  let v1 := C.comp pH1 W2Pb.snd
  have hu21 : C.comp G.src u2 = C.comp G.tgt u1 := by
    dsimp [u2, u1]
    rw [← C.comp_assoc, ← W_src_G, C.comp_assoc, W2Pb.comm, ← C.comp_assoc, W_tgt_G, C.comp_assoc]
  have hv21 : C.comp H.src v2 = C.comp H.tgt v1 := by
    dsimp [v2, v1]
    rw [← C.comp_assoc, ← W_src_H, C.comp_assoc, W2Pb.comm, ← C.comp_assoc, W_tgt_H, C.comp_assoc]
  have hγ1_iu2 : C.comp K.src γ1 = C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor u2)) := by
    dsimp [γ1, u2]
    rw [← C.comp_assoc K.src pK1, hpK1_src, C.comp_assoc K.tgt, C.comp_assoc φ.mapMor, map_tgt_comp, ← hu21,
      tgt_inv_comp, map_src_comp]
  have hmid_compat : gmul K γ2 (C.comp φ.mapMor u2)
      (by dsimp [γ2, u2]; rw [← C.comp_assoc K.src pK1, hpK1_src, C.comp_assoc K.tgt, C.comp_assoc φ.mapMor]) =
      gmul K (C.comp ψ.mapMor v1) γ1
      (by dsimp [v1, γ1]; rw [← C.comp_assoc K.tgt pK1, hpK1_tgt, C.comp_assoc K.src, C.comp_assoc ψ.mapMor]) := by
    have h1 := congrArg (C.comp pK0) W2Pb.comm
    rw [← C.comp_assoc pK0 W_src, W_src_K, ← C.comp_assoc pK0 W_tgt, W_tgt_K] at h1
    have hkL : C.comp K.src (C.comp pK1 W2Pb.fst) =
        C.comp K.tgt (C.comp (C.comp φ.mapMor pG1) W2Pb.fst) := by
      exact gmul_comp_compat K _ hpK1_src
    have hkR : C.comp K.src (C.comp (C.comp ψ.mapMor pH1) W2Pb.snd) =
        C.comp K.tgt (C.comp pK1 W2Pb.snd) := by
      exact gmul_comp_compat K _ hpK1_tgt.symm
    rw [gmul_comp K _ _ W2Pb.fst hpK1_src hkL, gmul_comp K _ _ W2Pb.snd hpK1_tgt.symm hkR] at h1
    calc gmul K γ2 (C.comp φ.mapMor u2) _
        = gmul K (C.comp pK1 W2Pb.fst) (C.comp (C.comp φ.mapMor pG1) W2Pb.fst) hkL :=
            gmul_congr K rfl (C.comp_assoc _ _ _).symm _ hkL
      _ = gmul K (C.comp (C.comp ψ.mapMor pH1) W2Pb.snd) (C.comp pK1 W2Pb.snd) hkR := h1
      _ = gmul K (C.comp ψ.mapMor v1) γ1 _ :=
            gmul_congr K (C.comp_assoc _ _ _) rfl hkR _
  let W_mul : C.Hom W2Pb.apex W1 :=
    mkW1
      (gmul G u2 u1 hu21)
      (gmul K γ1 (C.comp K.inv (C.comp φ.mapMor u2)) hγ1_iu2)
      (gmul H v2 v1 hv21)
      (by rw [gmul_src, map_tgt_comp, gmul_tgt, src_inv_comp, map_tgt_comp])
      (by rw [gmul_tgt, map_src_comp, gmul_src, ← C.comp_assoc K.tgt pK1, hpK1_tgt,
        C.comp_assoc K.src, C.comp_assoc ψ.mapMor, map_src_comp])
  have W_mul_G : C.comp pG1 W_mul = gmul G u2 u1 hu21 := by dsimp [pG1, morGK, W_mul, mkW1]; rw [C.comp_assoc, W1Pb.snd_lift, pbG1K.fst_lift]
  have W_mul_K : C.comp pK1 W_mul = gmul K γ1 (C.comp K.inv (C.comp φ.mapMor u2)) hγ1_iu2 :=
    by dsimp [pK1, morGK, W_mul, mkW1]; rw [C.comp_assoc, W1Pb.snd_lift, pbG1K.snd_lift]
  have W_mul_H : C.comp pH1 W_mul = gmul H v2 v1 hv21 := by dsimp [pH1, morH, W_mul, mkW1]; rw [W1Pb.fst_lift]

  have W_mul_lift_G : ∀ {X : C.Obj} (f g : C.Hom X W1) (h : C.comp W_src f = C.comp W_tgt g)
      (hG : C.comp G.src (C.comp pG1 f) = C.comp G.tgt (C.comp pG1 g)),
      C.comp pG1 (C.comp W_mul (W2Pb.lift f g h)) = gmul G (C.comp pG1 f) (C.comp pG1 g) hG := by
    intro X f g h hG
    rw [← C.comp_assoc, W_mul_G]
    have hk : C.comp G.src (C.comp u2 (W2Pb.lift f g h)) =
        C.comp G.tgt (C.comp u1 (W2Pb.lift f g h)) := by
      exact gmul_comp_compat G _ hu21
    rw [gmul_comp G u2 u1 (W2Pb.lift f g h) hu21 hk]
    apply gmul_congr
    · dsimp [u2]; rw [C.comp_assoc, W2Pb.fst_lift]
    · dsimp [u1]; rw [C.comp_assoc, W2Pb.snd_lift]
  have W_mul_lift_K : ∀ {X : C.Obj} (f g : C.Hom X W1) (h : C.comp W_src f = C.comp W_tgt g)
      (hK : C.comp K.src (C.comp pK1 g) =
        C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f)))),
      C.comp pK1 (C.comp W_mul (W2Pb.lift f g h)) =
        gmul K (C.comp pK1 g) (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) hK := by
    intro X f g h hK
    rw [← C.comp_assoc, W_mul_K]
    have hk : C.comp K.src (C.comp γ1 (W2Pb.lift f g h)) =
        C.comp K.tgt (C.comp (C.comp K.inv (C.comp φ.mapMor u2)) (W2Pb.lift f g h)) := by
      exact gmul_comp_compat K _ hγ1_iu2
    rw [gmul_comp K γ1 _ (W2Pb.lift f g h) hγ1_iu2 hk]
    apply gmul_congr
    · dsimp [γ1]; rw [C.comp_assoc, W2Pb.snd_lift]
    · dsimp [u2]; rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, W2Pb.fst_lift]
  have W_mul_lift_H : ∀ {X : C.Obj} (f g : C.Hom X W1) (h : C.comp W_src f = C.comp W_tgt g)
      (hH : C.comp H.src (C.comp pH1 f) = C.comp H.tgt (C.comp pH1 g)),
      C.comp pH1 (C.comp W_mul (W2Pb.lift f g h)) = gmul H (C.comp pH1 f) (C.comp pH1 g) hH := by
    intro X f g h hH
    rw [← C.comp_assoc, W_mul_H]
    have hk : C.comp H.src (C.comp v2 (W2Pb.lift f g h)) =
        C.comp H.tgt (C.comp v1 (W2Pb.lift f g h)) := by
      exact gmul_comp_compat H _ hv21
    rw [gmul_comp H v2 v1 (W2Pb.lift f g h) hv21 hk]
    apply gmul_congr
    · dsimp [v2]; rw [C.comp_assoc, W2Pb.fst_lift]
    · dsimp [v1]; rw [C.comp_assoc, W2Pb.snd_lift]

  have W_src_mul : C.comp W_src W_mul = C.comp W_src W2Pb.snd := by
    apply W0_ext
    · rw [← C.comp_assoc pG0 W_src W_mul, W_src_G, C.comp_assoc, W_mul_G, gmul_src,
        ← C.comp_assoc pG0 W_src W2Pb.snd, W_src_G, C.comp_assoc]
    · rw [← C.comp_assoc pK0 W_src W_mul, W_src_K, ← C.comp_assoc pK0 W_src W2Pb.snd, W_src_K]
      have hkL : C.comp K.src (C.comp pK1 W_mul) =
          C.comp K.tgt (C.comp (C.comp φ.mapMor pG1) W_mul) := by
        exact gmul_comp_compat K _ hpK1_src
      have hkR : C.comp K.src (C.comp pK1 W2Pb.snd) =
          C.comp K.tgt (C.comp (C.comp φ.mapMor pG1) W2Pb.snd) := by
        exact gmul_comp_compat K _ hpK1_src
      rw [gmul_comp K _ _ W_mul hpK1_src hkL, gmul_comp K _ _ W2Pb.snd hpK1_src hkR]
      have h_u2_u1 : C.comp K.src (C.comp φ.mapMor u2) = C.comp K.tgt (C.comp φ.mapMor u1) := by
        rw [map_src_comp, hu21, map_tgt_comp]
      have hφu : C.comp (C.comp φ.mapMor pG1) W_mul =
          gmul K (C.comp φ.mapMor u2) (C.comp φ.mapMor u1) h_u2_u1 := by
        rw [C.comp_assoc, W_mul_G]
        exact gmul_map φ u2 u1 hu21 h_u2_u1
      have h_iu2_u2 : C.comp K.src (C.comp K.inv (C.comp φ.mapMor u2)) =
          C.comp K.tgt (C.comp φ.mapMor u2) := src_inv_comp K _
      have h_iu2_u2u1 : C.comp K.src (C.comp K.inv (C.comp φ.mapMor u2)) =
          C.comp K.tgt (gmul K (C.comp φ.mapMor u2) (C.comp φ.mapMor u1) h_u2_u1) := by
        rw [gmul_tgt]; exact h_iu2_u2
      have h_iu2u2_u1 : C.comp K.src (gmul K (C.comp K.inv (C.comp φ.mapMor u2))
          (C.comp φ.mapMor u2) h_iu2_u2) = C.comp K.tgt (C.comp φ.mapMor u1) := by
        rw [gmul_src]; exact h_u2_u1
      have h_cancel : gmul K (C.comp K.inv (C.comp φ.mapMor u2))
          (gmul K (C.comp φ.mapMor u2) (C.comp φ.mapMor u1) h_u2_u1) h_iu2_u2u1 =
          C.comp φ.mapMor u1 := by
        rw [← gmul_assoc K _ _ _ h_iu2_u2 h_u2_u1 h_iu2u2_u1 h_iu2_u2u1]
        have hlu := src_unit_comp K (C.comp K.tgt (C.comp φ.mapMor u1))
        calc gmul K (gmul K (C.comp K.inv (C.comp φ.mapMor u2)) (C.comp φ.mapMor u2) h_iu2_u2)
              (C.comp φ.mapMor u1) h_iu2u2_u1
            = gmul K (C.comp K.unit (C.comp K.tgt (C.comp φ.mapMor u1)))
                (C.comp φ.mapMor u1) hlu :=
                gmul_congr K (by rw [gmul_left_inv K _ h_iu2_u2, h_u2_u1]) rfl h_iu2u2_u1 hlu
          _ = C.comp φ.mapMor u1 := gmul_left_unit K _ hlu
      have h1 : C.comp K.src (gmul K γ1 (C.comp K.inv (C.comp φ.mapMor u2)) hγ1_iu2) =
          C.comp K.tgt (gmul K (C.comp φ.mapMor u2) (C.comp φ.mapMor u1) h_u2_u1) := by
        rw [gmul_src]; exact h_iu2_u2u1
      have h2 : C.comp K.src γ1 =
          C.comp K.tgt (gmul K (C.comp K.inv (C.comp φ.mapMor u2))
            (gmul K (C.comp φ.mapMor u2) (C.comp φ.mapMor u1) h_u2_u1) h_iu2_u2u1) := by
        rw [gmul_tgt]; exact hγ1_iu2
      calc gmul K (C.comp pK1 W_mul) (C.comp (C.comp φ.mapMor pG1) W_mul) hkL
          = gmul K (gmul K γ1 (C.comp K.inv (C.comp φ.mapMor u2)) hγ1_iu2)
              (gmul K (C.comp φ.mapMor u2) (C.comp φ.mapMor u1) h_u2_u1) h1 :=
              gmul_congr K W_mul_K hφu hkL h1
        _ = gmul K γ1 (gmul K (C.comp K.inv (C.comp φ.mapMor u2))
              (gmul K (C.comp φ.mapMor u2) (C.comp φ.mapMor u1) h_u2_u1) h_iu2_u2u1) h2 :=
              gmul_assoc K _ _ _ hγ1_iu2 h_iu2_u2u1 h1 h2
        _ = gmul K (C.comp pK1 W2Pb.snd) (C.comp (C.comp φ.mapMor pG1) W2Pb.snd) hkR :=
              gmul_congr K rfl (by rw [h_cancel]; dsimp [u1]; exact (C.comp_assoc _ _ _).symm) h2 hkR
    · rw [← C.comp_assoc pH0 W_src W_mul, W_src_H, C.comp_assoc, W_mul_H, gmul_src,
        ← C.comp_assoc pH0 W_src W2Pb.snd, W_src_H, C.comp_assoc]

  have W_tgt_mul : C.comp W_tgt W_mul = C.comp W_tgt W2Pb.fst := by
    apply W0_ext
    · rw [← C.comp_assoc pG0 W_tgt W_mul, W_tgt_G, C.comp_assoc, W_mul_G, gmul_tgt,
        ← C.comp_assoc pG0 W_tgt W2Pb.fst, W_tgt_G, C.comp_assoc]
    · rw [← C.comp_assoc pK0 W_tgt W_mul, W_tgt_K, ← C.comp_assoc pK0 W_tgt W2Pb.fst, W_tgt_K]
      have hkL : C.comp K.src (C.comp (C.comp ψ.mapMor pH1) W_mul) =
          C.comp K.tgt (C.comp pK1 W_mul) := by
        exact gmul_comp_compat K _ hpK1_tgt.symm
      have hkR : C.comp K.src (C.comp (C.comp ψ.mapMor pH1) W2Pb.fst) =
          C.comp K.tgt (C.comp pK1 W2Pb.fst) := by
        exact gmul_comp_compat K _ hpK1_tgt.symm
      rw [gmul_comp K _ _ W_mul hpK1_tgt.symm hkL, gmul_comp K _ _ W2Pb.fst hpK1_tgt.symm hkR]
      have h_v2_v1 : C.comp K.src (C.comp ψ.mapMor v2) = C.comp K.tgt (C.comp ψ.mapMor v1) := by
        rw [map_src_comp, hv21, map_tgt_comp]
      have hψv : C.comp (C.comp ψ.mapMor pH1) W_mul =
          gmul K (C.comp ψ.mapMor v2) (C.comp ψ.mapMor v1) h_v2_v1 := by
        rw [C.comp_assoc, W_mul_H]
        exact gmul_map ψ v2 v1 hv21 h_v2_v1
      have h_v1_γ1 : C.comp K.src (C.comp ψ.mapMor v1) = C.comp K.tgt γ1 := by
        dsimp [v1, γ1]; rw [← C.comp_assoc K.tgt pK1, hpK1_tgt, C.comp_assoc K.src, C.comp_assoc ψ.mapMor]
      have h_v1_γ1iu2 : C.comp K.src (C.comp ψ.mapMor v1) =
          C.comp K.tgt (gmul K γ1 (C.comp K.inv (C.comp φ.mapMor u2)) hγ1_iu2) := by
        rw [gmul_tgt]; exact h_v1_γ1
      have h_v1γ1_iu2 : C.comp K.src (gmul K (C.comp ψ.mapMor v1) γ1 h_v1_γ1) =
          C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor u2)) := by
        rw [gmul_src]; exact hγ1_iu2
      have h_step : gmul K (C.comp ψ.mapMor v1)
          (gmul K γ1 (C.comp K.inv (C.comp φ.mapMor u2)) hγ1_iu2) h_v1_γ1iu2 = γ2 := by
        rw [← gmul_assoc K _ _ _ h_v1_γ1 hγ1_iu2 h_v1γ1_iu2 h_v1_γ1iu2]
        have h_γ2_u2 : C.comp K.src γ2 = C.comp K.tgt (C.comp φ.mapMor u2) := by
          dsimp [γ2, u2]; rw [← C.comp_assoc K.src pK1, hpK1_src, C.comp_assoc K.tgt, C.comp_assoc φ.mapMor]
        have h_u2_iu2 : C.comp K.src (C.comp φ.mapMor u2) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor u2)) := (tgt_inv_comp K _).symm
        have h1' : C.comp K.src (gmul K γ2 (C.comp φ.mapMor u2) h_γ2_u2) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor u2)) := by
          rw [gmul_src]; exact h_u2_iu2
        have h2' : C.comp K.src γ2 =
            C.comp K.tgt (gmul K (C.comp φ.mapMor u2) (C.comp K.inv (C.comp φ.mapMor u2)) h_u2_iu2) := by
          rw [gmul_tgt]; exact h_γ2_u2
        have hru := (tgt_unit_comp K (C.comp K.src γ2)).symm
        calc gmul K (gmul K (C.comp ψ.mapMor v1) γ1 h_v1_γ1)
              (C.comp K.inv (C.comp φ.mapMor u2)) h_v1γ1_iu2
            = gmul K (gmul K γ2 (C.comp φ.mapMor u2) h_γ2_u2)
                (C.comp K.inv (C.comp φ.mapMor u2)) h1' :=
                gmul_congr K hmid_compat.symm rfl h_v1γ1_iu2 h1'
          _ = gmul K γ2 (gmul K (C.comp φ.mapMor u2) (C.comp K.inv (C.comp φ.mapMor u2)) h_u2_iu2) h2' :=
                gmul_assoc K _ _ _ h_γ2_u2 h_u2_iu2 h1' h2'
          _ = gmul K γ2 (C.comp K.unit (C.comp K.src γ2)) hru :=
                gmul_congr K rfl (by rw [gmul_right_inv K _ h_u2_iu2, h_γ2_u2]) h2' hru
          _ = γ2 := gmul_right_unit K γ2 hru
      have h1 : C.comp K.src (gmul K (C.comp ψ.mapMor v2) (C.comp ψ.mapMor v1) h_v2_v1) =
          C.comp K.tgt (gmul K γ1 (C.comp K.inv (C.comp φ.mapMor u2)) hγ1_iu2) := by
        rw [gmul_src]; exact h_v1_γ1iu2
      have h2 : C.comp K.src (C.comp ψ.mapMor v2) =
          C.comp K.tgt (gmul K (C.comp ψ.mapMor v1)
            (gmul K γ1 (C.comp K.inv (C.comp φ.mapMor u2)) hγ1_iu2) h_v1_γ1iu2) := by
        rw [gmul_tgt]; exact h_v2_v1
      calc gmul K (C.comp (C.comp ψ.mapMor pH1) W_mul) (C.comp pK1 W_mul) hkL
          = gmul K (gmul K (C.comp ψ.mapMor v2) (C.comp ψ.mapMor v1) h_v2_v1)
              (gmul K γ1 (C.comp K.inv (C.comp φ.mapMor u2)) hγ1_iu2) h1 :=
              gmul_congr K hψv W_mul_K hkL h1
        _ = gmul K (C.comp ψ.mapMor v2) (gmul K (C.comp ψ.mapMor v1)
              (gmul K γ1 (C.comp K.inv (C.comp φ.mapMor u2)) hγ1_iu2) h_v1_γ1iu2) h2 :=
              gmul_assoc K _ _ _ h_v2_v1 h_v1_γ1iu2 h1 h2
        _ = gmul K (C.comp (C.comp ψ.mapMor pH1) W2Pb.fst) (C.comp pK1 W2Pb.fst) hkR :=
              gmul_congr K (by dsimp [v2]; exact (C.comp_assoc _ _ _).symm) h_step h2 hkR
    · rw [← C.comp_assoc pH0 W_tgt W_mul, W_tgt_H, C.comp_assoc, W_mul_H, gmul_tgt,
        ← C.comp_assoc pH0 W_tgt W2Pb.fst, W_tgt_H, C.comp_assoc]

  -- Assemble the LieGroupoid W
  let W : LieGroupoid C := {
    obj := W0
    mor := W1
    src := W_src
    tgt := W_tgt
    src_subm := W_src_subm
    tgt_subm := W_tgt_subm
    unit := W_unit
    inv := W_inv
    mul := W_mul
    src_unit := W_src_unit
    tgt_unit := W_tgt_unit
    src_inv := W_src_inv
    tgt_inv := W_tgt_inv
    src_mul := W_src_mul
    tgt_mul := W_tgt_mul
    mul_left_unit := by
      intro X f h
      apply W1_ext
      · have hG : C.comp G.src (C.comp pG1 (C.comp W_unit (C.comp W_tgt f))) =
            C.comp G.tgt (C.comp pG1 f) := by
          rw [← C.comp_assoc pG1 W_unit, W_unit_G, C.comp_assoc,
            ← C.comp_assoc pG0 W_tgt, W_tgt_G, C.comp_assoc, src_unit_comp]
        rw [W_mul_lift_G _ _ h hG]
        have hlu := src_unit_comp G (C.comp G.tgt (C.comp pG1 f))
        calc gmul G (C.comp pG1 (C.comp W_unit (C.comp W_tgt f))) (C.comp pG1 f) hG
            = gmul G (C.comp G.unit (C.comp G.tgt (C.comp pG1 f))) (C.comp pG1 f) hlu :=
                gmul_congr G
                  (by rw [← C.comp_assoc pG1 W_unit, W_unit_G, C.comp_assoc,
                    ← C.comp_assoc pG0 W_tgt, W_tgt_G, C.comp_assoc]) rfl hG hlu
          _ = C.comp pG1 f := gmul_left_unit G _ hlu
      · have hiu : C.comp K.inv (C.comp φ.mapMor (C.comp pG1 (C.comp W_unit (C.comp W_tgt f)))) =
            C.comp K.unit (C.comp K.src (C.comp pK1 f)) := by
          rw [← C.comp_assoc pG1 W_unit, W_unit_G, C.comp_assoc,
            ← C.comp_assoc pG0 W_tgt, W_tgt_G, C.comp_assoc,
            map_unit_comp, ← C.comp_assoc K.inv K.unit, ginv_unit K,
            ← C.comp_assoc K.src pK1, hpK1_src, C.comp_assoc K.tgt, C.comp_assoc φ.mapMor, map_tgt_comp]
        have hK : C.comp K.src (C.comp pK1 f) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 (C.comp W_unit (C.comp W_tgt f))))) := by
          rw [hiu, tgt_unit_comp]
        rw [W_mul_lift_K _ _ h hK]
        have hru := (tgt_unit_comp K (C.comp K.src (C.comp pK1 f))).symm
        calc gmul K (C.comp pK1 f)
              (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 (C.comp W_unit (C.comp W_tgt f))))) hK
            = gmul K (C.comp pK1 f) (C.comp K.unit (C.comp K.src (C.comp pK1 f))) hru :=
                gmul_congr K rfl hiu hK hru
          _ = C.comp pK1 f := gmul_right_unit K _ hru
      · have hH : C.comp H.src (C.comp pH1 (C.comp W_unit (C.comp W_tgt f))) =
            C.comp H.tgt (C.comp pH1 f) := by
          rw [← C.comp_assoc pH1 W_unit, W_unit_H, C.comp_assoc,
            ← C.comp_assoc pH0 W_tgt, W_tgt_H, C.comp_assoc, src_unit_comp]
        rw [W_mul_lift_H _ _ h hH]
        have hlu := src_unit_comp H (C.comp H.tgt (C.comp pH1 f))
        calc gmul H (C.comp pH1 (C.comp W_unit (C.comp W_tgt f))) (C.comp pH1 f) hH
            = gmul H (C.comp H.unit (C.comp H.tgt (C.comp pH1 f))) (C.comp pH1 f) hlu :=
                gmul_congr H
                  (by rw [← C.comp_assoc pH1 W_unit, W_unit_H, C.comp_assoc,
                    ← C.comp_assoc pH0 W_tgt, W_tgt_H, C.comp_assoc]) rfl hH hlu
          _ = C.comp pH1 f := gmul_left_unit H _ hlu
    mul_right_unit := by
      intro X f h
      apply W1_ext
      · have hG : C.comp G.src (C.comp pG1 f) =
            C.comp G.tgt (C.comp pG1 (C.comp W_unit (C.comp W_src f))) := by
          rw [← C.comp_assoc pG1 W_unit, W_unit_G, C.comp_assoc G.unit,
            ← C.comp_assoc pG0 W_src, W_src_G, C.comp_assoc G.src, tgt_unit_comp]
        rw [W_mul_lift_G _ _ h hG]
        have hru := (tgt_unit_comp G (C.comp G.src (C.comp pG1 f))).symm
        calc gmul G (C.comp pG1 f) (C.comp pG1 (C.comp W_unit (C.comp W_src f))) hG
            = gmul G (C.comp pG1 f) (C.comp G.unit (C.comp G.src (C.comp pG1 f))) hru :=
                gmul_congr G rfl
                  (by rw [← C.comp_assoc pG1 W_unit, W_unit_G, C.comp_assoc,
                    ← C.comp_assoc pG0 W_src, W_src_G, C.comp_assoc]) hG hru
          _ = C.comp pG1 f := gmul_right_unit G _ hru
      · have h_k_u : C.comp K.src (C.comp pK1 f) = C.comp K.tgt (C.comp φ.mapMor (C.comp pG1 f)) := by
          rw [← C.comp_assoc K.src pK1, hpK1_src, C.comp_assoc, C.comp_assoc]
        have hwk : C.comp pK1 (C.comp W_unit (C.comp W_src f)) =
            gmul K (C.comp pK1 f) (C.comp φ.mapMor (C.comp pG1 f)) h_k_u := by
          rw [← C.comp_assoc pK1 W_unit, W_unit_K, ← C.comp_assoc pK0 W_src, W_src_K]
          have hk : C.comp K.src (C.comp pK1 f) =
              C.comp K.tgt (C.comp (C.comp φ.mapMor pG1) f) := by
            exact gmul_comp_compat K _ hpK1_src
          rw [gmul_comp K _ _ f hpK1_src hk]
          exact gmul_congr K rfl (C.comp_assoc _ _ _) hk h_k_u
        have hK : C.comp K.src (C.comp pK1 (C.comp W_unit (C.comp W_src f))) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) := by
          rw [hwk, gmul_src, tgt_inv_comp]
        rw [W_mul_lift_K _ _ h hK]
        have h_u_iu : C.comp K.src (C.comp φ.mapMor (C.comp pG1 f)) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) := (tgt_inv_comp K _).symm
        have h1 : C.comp K.src (gmul K (C.comp pK1 f) (C.comp φ.mapMor (C.comp pG1 f)) h_k_u) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) := by
          rw [gmul_src]; exact h_u_iu
        have h2 : C.comp K.src (C.comp pK1 f) =
            C.comp K.tgt (gmul K (C.comp φ.mapMor (C.comp pG1 f))
              (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) h_u_iu) := by
          rw [gmul_tgt]; exact h_k_u
        have hru := (tgt_unit_comp K (C.comp K.src (C.comp pK1 f))).symm
        calc gmul K (C.comp pK1 (C.comp W_unit (C.comp W_src f)))
              (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) hK
            = gmul K (gmul K (C.comp pK1 f) (C.comp φ.mapMor (C.comp pG1 f)) h_k_u)
                (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) h1 :=
                gmul_congr K hwk rfl hK h1
          _ = gmul K (C.comp pK1 f) (gmul K (C.comp φ.mapMor (C.comp pG1 f))
                (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) h_u_iu) h2 :=
                gmul_assoc K _ _ _ h_k_u h_u_iu h1 h2
          _ = gmul K (C.comp pK1 f) (C.comp K.unit (C.comp K.src (C.comp pK1 f))) hru :=
                gmul_congr K rfl (by rw [gmul_right_inv K _ h_u_iu, h_k_u]) h2 hru
          _ = C.comp pK1 f := gmul_right_unit K _ hru
      · have hH : C.comp H.src (C.comp pH1 f) =
            C.comp H.tgt (C.comp pH1 (C.comp W_unit (C.comp W_src f))) := by
          rw [← C.comp_assoc pH1 W_unit, W_unit_H, C.comp_assoc H.unit,
            ← C.comp_assoc pH0 W_src, W_src_H, C.comp_assoc H.src, tgt_unit_comp]
        rw [W_mul_lift_H _ _ h hH]
        have hru := (tgt_unit_comp H (C.comp H.src (C.comp pH1 f))).symm
        calc gmul H (C.comp pH1 f) (C.comp pH1 (C.comp W_unit (C.comp W_src f))) hH
            = gmul H (C.comp pH1 f) (C.comp H.unit (C.comp H.src (C.comp pH1 f))) hru :=
                gmul_congr H rfl
                  (by rw [← C.comp_assoc pH1 W_unit, W_unit_H, C.comp_assoc,
                    ← C.comp_assoc pH0 W_src, W_src_H, C.comp_assoc]) hH hru
          _ = C.comp pH1 f := gmul_right_unit H _ hru
    mul_left_inv := by
      intro X f h
      apply W1_ext
      · have hG : C.comp G.src (C.comp pG1 (C.comp W_inv f)) = C.comp G.tgt (C.comp pG1 f) := by
          rw [← C.comp_assoc pG1 W_inv, W_inv_G, C.comp_assoc, src_inv_comp]
        rw [W_mul_lift_G _ _ h hG]
        have hli := src_inv_comp G (C.comp pG1 f)
        calc gmul G (C.comp pG1 (C.comp W_inv f)) (C.comp pG1 f) hG
            = gmul G (C.comp G.inv (C.comp pG1 f)) (C.comp pG1 f) hli :=
                gmul_congr G (by rw [← C.comp_assoc pG1 W_inv, W_inv_G, C.comp_assoc]) rfl hG hli
          _ = C.comp G.unit (C.comp G.src (C.comp pG1 f)) := gmul_left_inv G _ hli
          _ = C.comp pG1 (C.comp W_unit (C.comp W_src f)) := by
                rw [← C.comp_assoc pG1 W_unit, W_unit_G, C.comp_assoc G.unit,
                  ← C.comp_assoc pG0 W_src, W_src_G, C.comp_assoc G.src]
      · have hinv_inv_φ : C.comp K.inv (C.comp φ.mapMor (C.comp pG1 (C.comp W_inv f))) =
            C.comp (C.comp φ.mapMor pG1) f := by
          rw [← C.comp_assoc pG1 W_inv, W_inv_G, C.comp_assoc,
            ← C.comp_assoc φ.mapMor G.inv, map_inv φ, C.comp_assoc,
            ← C.comp_assoc K.inv K.inv, ginv_inv K, C.id_comp, ← C.comp_assoc]
        have hk : C.comp K.src (C.comp pK1 f) =
            C.comp K.tgt (C.comp (C.comp φ.mapMor pG1) f) := by
          exact gmul_comp_compat K _ hpK1_src
        have hK : C.comp K.src (C.comp pK1 f) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 (C.comp W_inv f)))) := by
          rw [hinv_inv_φ]; exact hk
        rw [W_mul_lift_K _ _ h hK]
        calc gmul K (C.comp pK1 f)
              (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 (C.comp W_inv f)))) hK
            = gmul K (C.comp pK1 f) (C.comp (C.comp φ.mapMor pG1) f) hk :=
                gmul_congr K rfl hinv_inv_φ hK hk
          _ = C.comp (gmul K pK1 (C.comp φ.mapMor pG1) hpK1_src) f :=
                (gmul_comp K pK1 (C.comp φ.mapMor pG1) f hpK1_src hk).symm
          _ = C.comp pK1 (C.comp W_unit (C.comp W_src f)) := by
                rw [← C.comp_assoc pK1 W_unit, W_unit_K, ← C.comp_assoc pK0 W_src, W_src_K]
      · have hH : C.comp H.src (C.comp pH1 (C.comp W_inv f)) = C.comp H.tgt (C.comp pH1 f) := by
          rw [← C.comp_assoc pH1 W_inv, W_inv_H, C.comp_assoc, src_inv_comp]
        rw [W_mul_lift_H _ _ h hH]
        have hli := src_inv_comp H (C.comp pH1 f)
        calc gmul H (C.comp pH1 (C.comp W_inv f)) (C.comp pH1 f) hH
            = gmul H (C.comp H.inv (C.comp pH1 f)) (C.comp pH1 f) hli :=
                gmul_congr H (by rw [← C.comp_assoc pH1 W_inv, W_inv_H, C.comp_assoc]) rfl hH hli
          _ = C.comp H.unit (C.comp H.src (C.comp pH1 f)) := gmul_left_inv H _ hli
          _ = C.comp pH1 (C.comp W_unit (C.comp W_src f)) := by
                rw [← C.comp_assoc pH1 W_unit, W_unit_H, C.comp_assoc H.unit,
                  ← C.comp_assoc pH0 W_src, W_src_H, C.comp_assoc H.src]
    mul_right_inv := by
      intro X f h
      apply W1_ext
      · have hG : C.comp G.src (C.comp pG1 f) = C.comp G.tgt (C.comp pG1 (C.comp W_inv f)) := by
          rw [← C.comp_assoc pG1 W_inv, W_inv_G, C.comp_assoc G.inv, tgt_inv_comp]
        rw [W_mul_lift_G _ _ h hG]
        have hri := (tgt_inv_comp G (C.comp pG1 f)).symm
        calc gmul G (C.comp pG1 f) (C.comp pG1 (C.comp W_inv f)) hG
            = gmul G (C.comp pG1 f) (C.comp G.inv (C.comp pG1 f)) hri :=
                gmul_congr G rfl (by rw [← C.comp_assoc pG1 W_inv, W_inv_G, C.comp_assoc]) hG hri
          _ = C.comp G.unit (C.comp G.tgt (C.comp pG1 f)) := gmul_right_inv G _ hri
          _ = C.comp pG1 (C.comp W_unit (C.comp W_tgt f)) := by
                rw [← C.comp_assoc pG1 W_unit, W_unit_G, C.comp_assoc G.unit,
                  ← C.comp_assoc pG0 W_tgt, W_tgt_G, C.comp_assoc G.tgt]
      · let α' := C.comp (gmul K (C.comp ψ.mapMor pH1) pK1 hpK1_tgt.symm) f
        have h_α_u : C.comp K.src α' = C.comp K.tgt (C.comp φ.mapMor (C.comp pG1 f)) := by
          dsimp [α']; rw [← C.comp_assoc K.src, h_inv_mid1, C.comp_assoc, C.comp_assoc]
        have hwk : C.comp pK1 (C.comp W_inv f) =
            gmul K α' (C.comp φ.mapMor (C.comp pG1 f)) h_α_u := by
          rw [← C.comp_assoc pK1 W_inv, W_inv_K]
          have hk : C.comp K.src α' = C.comp K.tgt (C.comp (C.comp φ.mapMor pG1) f) := by
            dsimp [α']; exact gmul_comp_compat K _ h_inv_mid1
          rw [gmul_comp K _ _ f h_inv_mid1 hk]
          exact gmul_congr K rfl (C.comp_assoc _ _ _) hk h_α_u
        have hK : C.comp K.src (C.comp pK1 (C.comp W_inv f)) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) := by
          rw [hwk, gmul_src, tgt_inv_comp]
        rw [W_mul_lift_K _ _ h hK]
        have h_u_iu : C.comp K.src (C.comp φ.mapMor (C.comp pG1 f)) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) := (tgt_inv_comp K _).symm
        have h1 : C.comp K.src (gmul K α' (C.comp φ.mapMor (C.comp pG1 f)) h_α_u) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) := by
          rw [gmul_src]; exact h_u_iu
        have h2 : C.comp K.src α' =
            C.comp K.tgt (gmul K (C.comp φ.mapMor (C.comp pG1 f))
              (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) h_u_iu) := by
          rw [gmul_tgt]; exact h_α_u
        have hru := (tgt_unit_comp K (C.comp K.src α')).symm
        calc gmul K (C.comp pK1 (C.comp W_inv f))
              (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) hK
            = gmul K (gmul K α' (C.comp φ.mapMor (C.comp pG1 f)) h_α_u)
                (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) h1 :=
                gmul_congr K hwk rfl hK h1
          _ = gmul K α' (gmul K (C.comp φ.mapMor (C.comp pG1 f))
                (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) h_u_iu) h2 :=
                gmul_assoc K _ _ _ h_α_u h_u_iu h1 h2
          _ = gmul K α' (C.comp K.unit (C.comp K.src α')) hru :=
                gmul_congr K rfl (by rw [gmul_right_inv K _ h_u_iu, h_α_u]) h2 hru
          _ = α' := gmul_right_unit K α' hru
          _ = C.comp pK1 (C.comp W_unit (C.comp W_tgt f)) := by
                rw [← C.comp_assoc pK1 W_unit, W_unit_K, ← C.comp_assoc pK0 W_tgt, W_tgt_K]
      · have hH : C.comp H.src (C.comp pH1 f) = C.comp H.tgt (C.comp pH1 (C.comp W_inv f)) := by
          rw [← C.comp_assoc pH1 W_inv, W_inv_H, C.comp_assoc H.inv, tgt_inv_comp]
        rw [W_mul_lift_H _ _ h hH]
        have hri := (tgt_inv_comp H (C.comp pH1 f)).symm
        calc gmul H (C.comp pH1 f) (C.comp pH1 (C.comp W_inv f)) hH
            = gmul H (C.comp pH1 f) (C.comp H.inv (C.comp pH1 f)) hri :=
                gmul_congr H rfl (by rw [← C.comp_assoc pH1 W_inv, W_inv_H, C.comp_assoc]) hH hri
          _ = C.comp H.unit (C.comp H.tgt (C.comp pH1 f)) := gmul_right_inv H _ hri
          _ = C.comp pH1 (C.comp W_unit (C.comp W_tgt f)) := by
                rw [← C.comp_assoc pH1 W_unit, W_unit_H, C.comp_assoc H.unit,
                  ← C.comp_assoc pH0 W_tgt, W_tgt_H, C.comp_assoc H.tgt]
    mul_assoc := by
      intro X f g k hfg hgk h1 h2
      have hGfg : C.comp G.src (C.comp pG1 f) = C.comp G.tgt (C.comp pG1 g) := by
        have h' := congrArg (C.comp pG0) hfg
        rw [← C.comp_assoc pG0 W_src, W_src_G, ← C.comp_assoc pG0 W_tgt, W_tgt_G, C.comp_assoc G.src, C.comp_assoc G.tgt] at h'
        exact h'
      have hGgk : C.comp G.src (C.comp pG1 g) = C.comp G.tgt (C.comp pG1 k) := by
        have h' := congrArg (C.comp pG0) hgk
        rw [← C.comp_assoc pG0 W_src, W_src_G, ← C.comp_assoc pG0 W_tgt, W_tgt_G, C.comp_assoc G.src, C.comp_assoc G.tgt] at h'
        exact h'
      have hHfg : C.comp H.src (C.comp pH1 f) = C.comp H.tgt (C.comp pH1 g) := by
        have h' := congrArg (C.comp pH0) hfg
        rw [← C.comp_assoc pH0 W_src, W_src_H, ← C.comp_assoc pH0 W_tgt, W_tgt_H, C.comp_assoc H.src, C.comp_assoc H.tgt] at h'
        exact h'
      have hHgk : C.comp H.src (C.comp pH1 g) = C.comp H.tgt (C.comp pH1 k) := by
        have h' := congrArg (C.comp pH0) hgk
        rw [← C.comp_assoc pH0 W_src, W_src_H, ← C.comp_assoc pH0 W_tgt, W_tgt_H, C.comp_assoc H.src, C.comp_assoc H.tgt] at h'
        exact h'
      apply W1_ext
      · have hG1 : C.comp G.src (C.comp pG1 (C.comp W_mul (W2Pb.lift f g hfg))) =
            C.comp G.tgt (C.comp pG1 k) := by
          rw [W_mul_lift_G f g hfg hGfg, gmul_src]; exact hGgk
        have hG2 : C.comp G.src (C.comp pG1 f) =
            C.comp G.tgt (C.comp pG1 (C.comp W_mul (W2Pb.lift g k hgk))) := by
          rw [W_mul_lift_G g k hgk hGgk, gmul_tgt]; exact hGfg
        rw [W_mul_lift_G _ k h1 hG1, W_mul_lift_G f _ h2 hG2]
        have hG1' : C.comp G.src (gmul G (C.comp pG1 f) (C.comp pG1 g) hGfg) =
            C.comp G.tgt (C.comp pG1 k) := by
          rw [gmul_src]; exact hGgk
        have hG2' : C.comp G.src (C.comp pG1 f) =
            C.comp G.tgt (gmul G (C.comp pG1 g) (C.comp pG1 k) hGgk) := by
          rw [gmul_tgt]; exact hGfg
        calc gmul G (C.comp pG1 (C.comp W_mul (W2Pb.lift f g hfg))) (C.comp pG1 k) hG1
            = gmul G (gmul G (C.comp pG1 f) (C.comp pG1 g) hGfg) (C.comp pG1 k) hG1' :=
                gmul_congr G (W_mul_lift_G f g hfg hGfg) rfl hG1 hG1'
          _ = gmul G (C.comp pG1 f) (gmul G (C.comp pG1 g) (C.comp pG1 k) hGgk) hG2' :=
                gmul_assoc G _ _ _ hGfg hGgk hG1' hG2'
          _ = gmul G (C.comp pG1 f) (C.comp pG1 (C.comp W_mul (W2Pb.lift g k hgk))) hG2 :=
                gmul_congr G rfl (W_mul_lift_G g k hgk hGgk).symm hG2' hG2
      · have hK_k_ig : C.comp K.src (C.comp pK1 k) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 g))) := by
          rw [← C.comp_assoc K.src pK1, hpK1_src, C.comp_assoc K.tgt, C.comp_assoc φ.mapMor, map_tgt_comp, ← hGgk,
            tgt_inv_comp, map_src_comp]
        have hK_ig_if : C.comp K.src (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 g))) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) := by
          rw [src_inv_comp, tgt_inv_comp, map_tgt_comp, ← hGfg, map_src_comp]
        have hK_f_g : C.comp K.src (C.comp φ.mapMor (C.comp pG1 f)) =
            C.comp K.tgt (C.comp φ.mapMor (C.comp pG1 g)) := by
          rw [map_src_comp, hGfg, map_tgt_comp]
        have hinv_fg : C.comp K.inv (C.comp φ.mapMor
            (C.comp pG1 (C.comp W_mul (W2Pb.lift f g hfg)))) =
            gmul K (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 g)))
              (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) hK_ig_if := by
          rw [W_mul_lift_G f g hfg hGfg, gmul_map φ _ _ hGfg hK_f_g]
          exact ginv_mul K _ _ hK_f_g hK_ig_if
        have hK1 : C.comp K.src (C.comp pK1 k) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor
              (C.comp pG1 (C.comp W_mul (W2Pb.lift f g hfg))))) := by
          rw [hinv_fg, gmul_tgt]; exact hK_k_ig
        have hK2 : C.comp K.src (C.comp pK1 (C.comp W_mul (W2Pb.lift g k hgk))) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) := by
          rw [W_mul_lift_K g k hgk hK_k_ig, gmul_src]; exact hK_ig_if
        rw [W_mul_lift_K _ k h1 hK1, W_mul_lift_K f _ h2 hK2]
        have hK_k_igif : C.comp K.src (C.comp pK1 k) =
            C.comp K.tgt (gmul K (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 g)))
              (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) hK_ig_if) := by
          rw [gmul_tgt]; exact hK_k_ig
        have hK_kig_if : C.comp K.src (gmul K (C.comp pK1 k)
            (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 g))) hK_k_ig) =
            C.comp K.tgt (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) := by
          rw [gmul_src]; exact hK_ig_if
        calc gmul K (C.comp pK1 k)
              (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 (C.comp W_mul (W2Pb.lift f g hfg))))) hK1
            = gmul K (C.comp pK1 k) (gmul K (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 g)))
                (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) hK_ig_if) hK_k_igif :=
                gmul_congr K rfl hinv_fg hK1 hK_k_igif
          _ = gmul K (gmul K (C.comp pK1 k) (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 g))) hK_k_ig)
                (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) hK_kig_if :=
                (gmul_assoc K _ _ _ hK_k_ig hK_ig_if hK_kig_if hK_k_igif).symm
          _ = gmul K (C.comp pK1 (C.comp W_mul (W2Pb.lift g k hgk)))
                (C.comp K.inv (C.comp φ.mapMor (C.comp pG1 f))) hK2 :=
                gmul_congr K (W_mul_lift_K g k hgk hK_k_ig).symm rfl hK_kig_if hK2
      · have hH1 : C.comp H.src (C.comp pH1 (C.comp W_mul (W2Pb.lift f g hfg))) =
            C.comp H.tgt (C.comp pH1 k) := by
          rw [W_mul_lift_H f g hfg hHfg, gmul_src]; exact hHgk
        have hH2 : C.comp H.src (C.comp pH1 f) =
            C.comp H.tgt (C.comp pH1 (C.comp W_mul (W2Pb.lift g k hgk))) := by
          rw [W_mul_lift_H g k hgk hHgk, gmul_tgt]; exact hHfg
        rw [W_mul_lift_H _ k h1 hH1, W_mul_lift_H f _ h2 hH2]
        have hH1' : C.comp H.src (gmul H (C.comp pH1 f) (C.comp pH1 g) hHfg) =
            C.comp H.tgt (C.comp pH1 k) := by
          rw [gmul_src]; exact hHgk
        have hH2' : C.comp H.src (C.comp pH1 f) =
            C.comp H.tgt (gmul H (C.comp pH1 g) (C.comp pH1 k) hHgk) := by
          rw [gmul_tgt]; exact hHfg
        calc gmul H (C.comp pH1 (C.comp W_mul (W2Pb.lift f g hfg))) (C.comp pH1 k) hH1
            = gmul H (gmul H (C.comp pH1 f) (C.comp pH1 g) hHfg) (C.comp pH1 k) hH1' :=
                gmul_congr H (W_mul_lift_H f g hfg hHfg) rfl hH1 hH1'
          _ = gmul H (C.comp pH1 f) (gmul H (C.comp pH1 g) (C.comp pH1 k) hHgk) hH2' :=
                gmul_assoc H _ _ _ hHfg hHgk hH1' hH2'
          _ = gmul H (C.comp pH1 f) (C.comp pH1 (C.comp W_mul (W2Pb.lift g k hgk))) hH2 :=
                gmul_congr H rfl (W_mul_lift_H g k hgk hHgk).symm hH2' hH2
  }
  refine ⟨W, objGK, objH, morGK, morH,
    pb_swap_isPullback W0Pb, pb_swap_isPullback W1Pb,
    W_src_G, ?_, W_src_H, W_tgt_G, ?_, W_tgt_H, W_src_subm, W_tgt_subm⟩
  · refine ⟨(C.pb K.src K.tgt K.tgt_subm).lift pK1 (C.comp φ.mapMor pG1) hpK1_src, ?_, ?_, ?_⟩
    · exact (C.pb K.src K.tgt K.tgt_subm).fst_lift _ _ _
    · exact (C.pb K.src K.tgt K.tgt_subm).snd_lift _ _ _
    · exact W_src_K
  · refine ⟨(C.pb K.src K.tgt K.tgt_subm).lift (C.comp ψ.mapMor pH1) pK1 hpK1_tgt.symm, ?_, ?_, ?_⟩
    · exact (C.pb K.src K.tgt K.tgt_subm).fst_lift _ _ _
    · exact (C.pb K.src K.tgt K.tgt_subm).snd_lift _ _ _
    · exact W_tgt_K

end WeakPullback

section Witness

private structure NonemptyType where
  carrier : Type
  nonempty : Nonempty carrier

private def NonemptySetSubmCat : SubmersionCategory.{1} where
  Obj := NonemptyType
  Hom X Y := PLift (X.carrier → Y.carrier)
  id _ := ⟨fun x => x⟩
  comp g f := ⟨fun x => g.down (f.down x)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  IsSubmersion f := ∀ y, ∃ x, f.down x = y
  iso_subm f g _ hfg y := ⟨g.down y, congrFun (congrArg PLift.down hfg) y⟩
  comp_subm hg hf z :=
    match hg z with
    | ⟨y, hy⟩ =>
      match hf y with
      | ⟨x, hx⟩ => ⟨x, by dsimp only; rw [hx, hy]⟩
  pb {X Y Z} f p hp := {
    apex := {
      carrier := { xy : X.carrier × Y.carrier // f.down xy.1 = p.down xy.2 }
      nonempty :=
        match X.nonempty with
        | ⟨x⟩ =>
          match hp (f.down x) with
          | ⟨y, hy⟩ => ⟨⟨(x, y), hy.symm⟩⟩
    }
    fst := ⟨fun s => s.1.1⟩
    snd := ⟨fun s => s.1.2⟩
    comm := by
      apply congrArg PLift.up
      funext s
      exact s.2
    lift a b h := ⟨fun w => ⟨(a.down w, b.down w), congrFun (congrArg PLift.down h) w⟩⟩
    fst_lift _ _ _ := rfl
    snd_lift _ _ _ := rfl
    lift_unique a b _ u hu1 hu2 := by
      apply congrArg PLift.up
      funext w
      apply Subtype.ext
      apply Prod.ext
      · exact congrFun (congrArg PLift.down hu1) w
      · exact congrFun (congrArg PLift.down hu2) w
  }
  pb_fst_subm f p hp x :=
    match hp (f.down x) with
    | ⟨y, hy⟩ => ⟨⟨(x, y), hy.symm⟩, rfl⟩

private def unitObj : NonemptyType := ⟨PUnit, ⟨PUnit.unit⟩⟩
private def boolObj : NonemptyType := ⟨Bool, ⟨false⟩⟩
private def boolPairObj : NonemptyType := ⟨Bool × Bool, ⟨(false, false)⟩⟩

private def unitGroupoid : LieGroupoid NonemptySetSubmCat where
  obj := unitObj
  mor := unitObj
  src := ⟨fun _ => PUnit.unit⟩
  tgt := ⟨fun _ => PUnit.unit⟩
  src_subm _ := ⟨PUnit.unit, rfl⟩
  tgt_subm _ := ⟨PUnit.unit, rfl⟩
  unit := ⟨fun _ => PUnit.unit⟩
  inv := ⟨fun _ => PUnit.unit⟩
  mul := ⟨fun _ => PUnit.unit⟩
  src_unit := rfl
  tgt_unit := rfl
  src_inv := rfl
  tgt_inv := rfl
  src_mul := rfl
  tgt_mul := rfl
  mul_left_unit _ _ := rfl
  mul_right_unit _ _ := rfl
  mul_left_inv _ _ := rfl
  mul_right_inv _ _ := rfl
  mul_assoc _ _ _ _ _ _ _ := rfl

private def pairBoolGroupoid : LieGroupoid NonemptySetSubmCat where
  obj := boolObj
  mor := boolPairObj
  src := ⟨Prod.fst⟩
  tgt := ⟨Prod.snd⟩
  src_subm b := ⟨(b, b), rfl⟩
  tgt_subm b := ⟨(b, b), rfl⟩
  unit := ⟨fun b => (b, b)⟩
  inv := ⟨fun p => (p.2, p.1)⟩
  mul := ⟨fun s => (s.1.2.1, s.1.1.2)⟩
  src_unit := rfl
  tgt_unit := rfl
  src_inv := rfl
  tgt_inv := rfl
  src_mul := rfl
  tgt_mul := rfl
  mul_left_unit f _ := by
    apply congrArg PLift.up
    funext w
    rfl
  mul_right_unit f _ := by
    apply congrArg PLift.up
    funext w
    rfl
  mul_left_inv f _ := by
    apply congrArg PLift.up
    funext w
    rfl
  mul_right_inv f _ := by
    apply congrArg PLift.up
    funext w
    rfl
  mul_assoc f g k _ _ _ _ := by
    apply congrArg PLift.up
    funext w
    rfl

private def constMorphism (b : Bool) : LieGroupoidMorphism unitGroupoid pairBoolGroupoid where
  mapObj := ⟨fun _ => b⟩
  mapMor := ⟨fun _ => (b, b)⟩
  map_src := rfl
  map_tgt := rfl
  map_unit := rfl
  map_mul _ _ _ _ := rfl

private theorem part2 :
    ∃ (C : SubmersionCategory.{1}) (G H K : LieGroupoid C)
      (φ : LieGroupoidMorphism G K) (ψ : LieGroupoidMorphism H K),
      C.IsSubmersion (C.comp K.tgt (C.pb φ.mapObj K.src K.src_subm).snd) ∧
      ¬ C.IsSubmersion φ.mapObj ∧
      ¬ C.IsSubmersion φ.mapMor ∧
      ¬ C.IsSubmersion ψ.mapObj ∧
      ¬ C.IsSubmersion ψ.mapMor := by
  refine ⟨NonemptySetSubmCat, unitGroupoid, unitGroupoid, pairBoolGroupoid,
    constMorphism false, constMorphism true, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    exact ⟨⟨(PUnit.unit, (false, b)), rfl⟩, rfl⟩
  · intro h
    obtain ⟨_, hx⟩ := h true
    exact Bool.noConfusion hx
  · intro h
    obtain ⟨_, hx⟩ := h (true, true)
    exact Bool.noConfusion (congrArg Prod.fst hx)
  · intro h
    obtain ⟨_, hx⟩ := h false
    exact Bool.noConfusion hx
  · intro h
    obtain ⟨_, hx⟩ := h (false, false)
    exact Bool.noConfusion (congrArg Prod.fst hx)

end Witness

end OMA.P_mo_323298

theorem OMA.solution : type_of% @OMA.S_mo_323298.main :=
  ⟨OMA.P_mo_323298.part1, OMA.P_mo_323298.part2⟩
