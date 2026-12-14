import OMAStatements.S_mo_306899

section Mo306899Proof

open OMA.S_mo_306899

private lemma artinHom_ext {G : Type} [Group G] {A B : ArtinRep G}
    {f g : ArtinHom A B} (h : ∀ v, f.toLinearMap v = g.toLinearMap v) : f = g := by
  cases f; cases g
  congr 1
  ext v
  exact h v

private lemma artinTateHom_ext {G : Type} [Group G] {A B : ArtinTate G}
    {f g : ArtinTateHom A B} (h : ∀ i j, f.entry i j = g.entry i j) : f = g := by
  cases f; cases g
  congr 1
  funext i j
  exact h i j

private lemma gradedHom_ext {G : Type} [Group G] {X Y : GradedRep G}
    {f g : GradedHom X Y} (h : ∀ n, f.hom n = g.hom n) : f = g := by
  cases f; cases g
  congr 1
  funext n
  exact h n

private def eqToArtinHom {G : Type} [Group G] {A B : ArtinRep G} (h : A = B) : ArtinHom A B :=
  h ▸ ArtinHom.id A

private lemma eqToArtinHom_comp {G : Type} [Group G] {A B C : ArtinRep G}
    (h1 : A = B) (h2 : B = C) :
    (eqToArtinHom h2).comp (eqToArtinHom h1) = eqToArtinHom (h1.trans h2) := by
  subst h1; subst h2; rfl

private lemma artinHom_comp_assoc {G : Type} [Group G] {A B C D : ArtinRep G}
    (h : ArtinHom C D) (g : ArtinHom B C) (f : ArtinHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  artinHom_ext fun _ => rfl

private lemma artinHom_id_comp {G : Type} [Group G] {A B : ArtinRep G} (f : ArtinHom A B) :
    (ArtinHom.id B).comp f = f :=
  artinHom_ext fun _ => rfl

private lemma artinHom_comp_id {G : Type} [Group G] {A B : ArtinRep G} (f : ArtinHom A B) :
    f.comp (ArtinHom.id A) = f :=
  artinHom_ext fun _ => rfl

private def degPiece {G : Type} [Group G] (A : ArtinTate G) (n : ℕ) : ArtinRep G where
  V := ∀ (i : {i : Fin A.summands.length // (A.summands.get i).2 = n}), (A.summands.get i.1).1.V
  addCommGroup := inferInstance
  module := inferInstance
  ρ :=
    { toFun := fun g =>
        { toFun := fun v i => (A.summands.get i.1).1.ρ g (v i)
          map_add' := fun u v => by funext i; exact map_add _ _ _
          map_smul' := fun r v => by funext i; exact map_smul _ _ _ }
      map_one' := by
        apply LinearMap.ext; intro v; funext i
        change (A.summands.get i.1).1.ρ 1 (v i) = v i
        simp
      map_mul' := fun g h => by
        apply LinearMap.ext; intro v; funext i
        change (A.summands.get i.1).1.ρ (g * h) (v i) =
          (A.summands.get i.1).1.ρ g ((A.summands.get i.1).1.ρ h (v i))
        simp [map_mul] }

private lemma list_max_bound (l : List ℕ) : ∀ x ∈ l, x < l.foldr max 0 + 1 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · omega
    · have := ih x ht; omega

private def F_obj {G : Type} [Group G] (A : ArtinTate G) : GradedRep G where
  deg := degPiece A
  finiteSupport := by
    refine ⟨(A.summands.map Prod.snd).foldr max 0 + 1, fun n hn => ?_⟩
    constructor
    intro u v
    funext ⟨i, hi⟩
    exfalso
    have hmem : (A.summands.get i).2 ∈ A.summands.map Prod.snd :=
      List.mem_map.mpr ⟨A.summands.get i, List.get_mem _ _, rfl⟩
    have hlt := list_max_bound (A.summands.map Prod.snd) _ hmem
    omega

private noncomputable def F_map {G : Type} [Group G] {A B : ArtinTate G}
    (f : ArtinTateHom A B) : GradedHom (F_obj A) (F_obj B) where
  hom := fun n =>
    { toLinearMap :=
        { toFun := fun v j =>
            ∑ i : Fin A.summands.length,
              if hi : (A.summands.get i).2 = n then
                (f.entry i j.1).toLinearMap (v ⟨i, hi⟩)
              else 0
          map_add' := fun u v => by
            funext j
            change (∑ i : Fin A.summands.length,
                if hi : (A.summands.get i).2 = n then
                  (f.entry i j.1).toLinearMap (u ⟨i, hi⟩ + v ⟨i, hi⟩)
                else 0) =
              (∑ i : Fin A.summands.length,
                if hi : (A.summands.get i).2 = n then
                  (f.entry i j.1).toLinearMap (u ⟨i, hi⟩)
                else 0) +
              (∑ i : Fin A.summands.length,
                if hi : (A.summands.get i).2 = n then
                  (f.entry i j.1).toLinearMap (v ⟨i, hi⟩)
                else 0)
            rw [← Finset.sum_add_distrib]
            congr 1; funext i
            split_ifs with hi
            · exact map_add _ _ _
            · simp
          map_smul' := fun r v => by
            funext j
            change (∑ i : Fin A.summands.length,
                if hi : (A.summands.get i).2 = n then
                  (f.entry i j.1).toLinearMap (r • v ⟨i, hi⟩)
                else 0) =
              r • ∑ i : Fin A.summands.length,
                if hi : (A.summands.get i).2 = n then
                  (f.entry i j.1).toLinearMap (v ⟨i, hi⟩)
                else 0
            rw [Finset.smul_sum]
            congr 1; funext i
            split_ifs with hi
            · exact map_smul _ _ _
            · simp }
      comm := fun g v => by
        funext j
        change (∑ i : Fin A.summands.length,
            if hi : (A.summands.get i).2 = n then
              (f.entry i j.1).toLinearMap ((A.summands.get i).1.ρ g (v ⟨i, hi⟩))
            else 0) =
          (B.summands.get j.1).1.ρ g (∑ i : Fin A.summands.length,
            if hi : (A.summands.get i).2 = n then
              (f.entry i j.1).toLinearMap (v ⟨i, hi⟩)
            else 0)
        rw [map_sum]
        congr 1; funext i
        split_ifs with hi
        · exact (f.entry i j.1).comm g (v ⟨i, hi⟩)
        · simp }

private noncomputable def incl {G : Type} [Group G] (A : ArtinTate G)
    (i : Fin A.summands.length) (x : (A.summands.get i).1.V) :
    ((F_obj A).deg (A.summands.get i).2).V :=
  fun k => if h : k.1 = i then (eqToArtinHom (congrArg (fun p => p.1) (congrArg A.summands.get h.symm))).toLinearMap x else 0

private lemma incl_self {G : Type} [Group G] (A : ArtinTate G)
    (i : Fin A.summands.length) (x : (A.summands.get i).1.V) :
    incl A i x ⟨i, rfl⟩ = x := by
  simp [incl, eqToArtinHom, ArtinHom.id]

private lemma incl_ne {G : Type} [Group G] (A : ArtinTate G)
    (i : Fin A.summands.length) (x : (A.summands.get i).1.V)
    (k : {k : Fin A.summands.length // (A.summands.get k).2 = (A.summands.get i).2})
    (h : k.1 ≠ i) :
    incl A i x k = 0 := by
  simp [incl, h]

private lemma F_map_bijective {G : Type} [Group G] (A B : ArtinTate G) :
    Function.Bijective (@F_map G _ A B) := by
  constructor
  · intro f g hfg
    apply artinTateHom_ext
    intro i j
    by_cases hij : (A.summands.get i).2 = (B.summands.get j).2
    · apply artinHom_ext
      intro x
      have h := congrArg
        (fun φ => (φ.hom (A.summands.get i).2).toLinearMap (incl A i x) ⟨j, hij.symm⟩) hfg
      change (∑ k : Fin A.summands.length,
          if hk : (A.summands.get k).2 = (A.summands.get i).2 then
            (f.entry k j).toLinearMap (incl A i x ⟨k, hk⟩)
          else 0) =
        (∑ k : Fin A.summands.length,
          if hk : (A.summands.get k).2 = (A.summands.get i).2 then
            (g.entry k j).toLinearMap (incl A i x ⟨k, hk⟩)
          else 0) at h
      have hsum : ∀ (φ : ArtinTateHom A B),
          (∑ k : Fin A.summands.length,
            if hk : (A.summands.get k).2 = (A.summands.get i).2 then
              (φ.entry k j).toLinearMap (incl A i x ⟨k, hk⟩)
            else 0) = (φ.entry i j).toLinearMap x := by
        intro φ
        rw [Finset.sum_eq_single i]
        · simp [incl_self]
        · intro k _ hki
          split_ifs with hk
          · rw [incl_ne A i x ⟨k, hk⟩ hki, map_zero]
          · rfl
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum f, hsum g] at h
      exact h
    · rw [f.deg_eq i j hij, g.deg_eq i j hij]
  · intro φ
    refine ⟨⟨fun i j =>
      if hij : (A.summands.get i).2 = (B.summands.get j).2 then
        { toLinearMap :=
            { toFun := fun x =>
                (φ.hom (A.summands.get i).2).toLinearMap (incl A i x) ⟨j, hij.symm⟩
              map_add' := fun x y => by
                have hadd : incl A i (x + y) = incl A i x + incl A i y := by
                  funext ⟨k, hk⟩
                  change incl A i (x + y) ⟨k, hk⟩ = incl A i x ⟨k, hk⟩ + incl A i y ⟨k, hk⟩
                  by_cases h : k = i
                  · subst h; simp [incl_self]
                  · simp [incl_ne A i _ ⟨k, hk⟩ h]
                rw [hadd, map_add]; rfl
              map_smul' := fun r x => by
                have hsmul : incl A i (r • x) = r • incl A i x := by
                  funext ⟨k, hk⟩
                  change incl A i (r • x) ⟨k, hk⟩ = r • incl A i x ⟨k, hk⟩
                  by_cases h : k = i
                  · subst h; simp [incl_self]
                  · simp [incl_ne A i _ ⟨k, hk⟩ h]
                rw [hsmul, map_smul]; rfl }
          comm := fun g x => by
            have hρ : incl A i ((A.summands.get i).1.ρ g x) =
                ((F_obj A).deg (A.summands.get i).2).ρ g (incl A i x) := by
              funext ⟨k, hk⟩
              change incl A i ((A.summands.get i).1.ρ g x) ⟨k, hk⟩ =
                (A.summands.get k).1.ρ g (incl A i x ⟨k, hk⟩)
              by_cases h : k = i
              · subst h; simp [incl_self]
              · simp [incl_ne A i _ ⟨k, hk⟩ h]
            change (φ.hom (A.summands.get i).2).toLinearMap (incl A i ((A.summands.get i).1.ρ g x)) ⟨j, hij.symm⟩ =
              (B.summands.get j).1.ρ g ((φ.hom (A.summands.get i).2).toLinearMap (incl A i x) ⟨j, hij.symm⟩)
            rw [hρ, (φ.hom (A.summands.get i).2).comm g (incl A i x)]
            rfl }
      else 0,
      fun i j hij => dif_neg hij⟩, ?_⟩
    apply gradedHom_ext
    intro n
    apply artinHom_ext
    intro v
    funext ⟨j, hj⟩
    have hv : v = ∑ i : Fin A.summands.length,
        if hi : (A.summands.get i).2 = n then
          (eqToArtinHom (congrArg (F_obj A).deg hi)).toLinearMap (incl A i (v ⟨i, hi⟩))
        else 0 := by
      funext ⟨k, hk⟩
      have hsum_app : ∀ (f : Fin A.summands.length → ((F_obj A).deg n).V),
          (∑ i : Fin A.summands.length, f i) ⟨k, hk⟩ = ∑ i : Fin A.summands.length, f i ⟨k, hk⟩ :=
        fun f => Finset.sum_apply _ _ _
      rw [hsum_app]
      rw [Finset.sum_eq_single k]
      · subst hk; simp [eqToArtinHom, ArtinHom.id, incl_self]
      · intro i _ hik
        split_ifs with hi
        · subst hi; simp [eqToArtinHom, ArtinHom.id, incl_ne A i _ ⟨k, hk⟩ (Ne.symm hik)]
        · rfl
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    conv_rhs => rw [hv, map_sum]
    have hsum_app : ∀ (f : Fin A.summands.length → ((F_obj B).deg n).V),
        (∑ i : Fin A.summands.length, f i) ⟨j, hj⟩ = ∑ i : Fin A.summands.length, f i ⟨j, hj⟩ :=
      fun f => Finset.sum_apply _ _ _
    rw [hsum_app]
    have hF : ∀ (f : ArtinTateHom A B),
        ((F_map f).hom n).toLinearMap v ⟨j, hj⟩ =
          ∑ i : Fin A.summands.length,
            if hi : (A.summands.get i).2 = n then (f.entry i j).toLinearMap (v ⟨i, hi⟩) else 0 :=
      fun _ => rfl
    rw [hF]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    split_ifs with hi hij
    · subst hi; rfl
    · exact absurd (hi.trans hj.symm) hij
    · simp; rfl

private noncomputable def suppBound {G : Type} [Group G] (X : GradedRep G) : ℕ :=
  Classical.choose X.finiteSupport

private lemma suppBound_spec {G : Type} [Group G] (X : GradedRep G) :
    ∀ n ≥ suppBound X, Subsingleton (X.deg n).V :=
  Classical.choose_spec X.finiteSupport

private noncomputable def G_obj {G : Type} [Group G] (X : GradedRep G) : ArtinTate G where
  summands := (List.range (suppBound X)).map (fun n => (X.deg n, n))

private lemma G_obj_length {G : Type} [Group G] (X : GradedRep G) :
    (G_obj X).summands.length = suppBound X := by
  simp [G_obj]

private lemma G_obj_get {G : Type} [Group G] (X : GradedRep G)
    (i : Fin (G_obj X).summands.length) :
    (G_obj X).summands.get i = (X.deg i.val, i.val) := by
  rw [List.get_eq_getElem]
  simp [G_obj]

private lemma G_obj_get_fst {G : Type} [Group G] (X : GradedRep G)
    (i : Fin (G_obj X).summands.length) :
    ((G_obj X).summands.get i).1 = X.deg i.val :=
  congrArg Prod.fst (G_obj_get X i)

private lemma G_obj_get_snd {G : Type} [Group G] (X : GradedRep G)
    (i : Fin (G_obj X).summands.length) :
    ((G_obj X).summands.get i).2 = i.val :=
  congrArg Prod.snd (G_obj_get X i)

private noncomputable def G_map {G : Type} [Group G] {X Y : GradedRep G}
    (φ : GradedHom X Y) : ArtinTateHom (G_obj X) (G_obj Y) where
  entry := fun i j =>
    if h : i.val = j.val then
      (eqToArtinHom (by rw [G_obj_get_fst Y j, h])).comp
        ((φ.hom i.val).comp (eqToArtinHom (G_obj_get_fst X i)))
    else 0
  deg_eq := fun i j hij => by
    have hne : i.val ≠ j.val := by
      intro heq
      apply hij
      rw [G_obj_get_snd X i, G_obj_get_snd Y j, heq]
    dsimp; rw [dif_neg hne]

private lemma G_map_bijective {G : Type} [Group G] (X Y : GradedRep G) :
    Function.Bijective (@G_map G _ X Y) := by
  constructor
  · intro φ ψ hφψ
    apply gradedHom_ext
    intro n
    by_cases hX : n < suppBound X
    · by_cases hY : n < suppBound Y
      · let i : Fin (G_obj X).summands.length := ⟨n, by rw [G_obj_length]; exact hX⟩
        let j : Fin (G_obj Y).summands.length := ⟨n, by rw [G_obj_length]; exact hY⟩
        have hij := congrArg (fun f => f.entry i j) hφψ
        dsimp [G_map] at hij
        rw [dif_pos rfl, dif_pos rfl] at hij
        have h1 : (eqToArtinHom (G_obj_get_fst Y j)).comp
            (((eqToArtinHom (G_obj_get_fst Y j).symm).comp
              ((φ.hom n).comp (eqToArtinHom (G_obj_get_fst X i)))).comp
              (eqToArtinHom (G_obj_get_fst X i).symm)) = φ.hom n := by
          rw [artinHom_comp_assoc, artinHom_comp_assoc, eqToArtinHom_comp,
            ← artinHom_comp_assoc, eqToArtinHom_comp]
          exact (artinHom_id_comp _).trans (artinHom_comp_id _)
        have h2 : (eqToArtinHom (G_obj_get_fst Y j)).comp
            (((eqToArtinHom (G_obj_get_fst Y j).symm).comp
              ((ψ.hom n).comp (eqToArtinHom (G_obj_get_fst X i)))).comp
              (eqToArtinHom (G_obj_get_fst X i).symm)) = ψ.hom n := by
          rw [artinHom_comp_assoc, artinHom_comp_assoc, eqToArtinHom_comp,
            ← artinHom_comp_assoc, eqToArtinHom_comp]
          exact (artinHom_id_comp _).trans (artinHom_comp_id _)
        rw [← h1, ← h2]
        exact congrArg (fun t => (eqToArtinHom (G_obj_get_fst Y j)).comp
          (t.comp (eqToArtinHom (G_obj_get_fst X i).symm))) hij
      · have : Subsingleton (Y.deg n).V := suppBound_spec Y n (Nat.le_of_not_lt hY)
        apply artinHom_ext; intro v; exact Subsingleton.elim _ _
    · have : Subsingleton (X.deg n).V := suppBound_spec X n (Nat.le_of_not_lt hX)
      apply artinHom_ext
      intro v
      have hv : v = 0 := Subsingleton.elim v 0
      rw [hv, map_zero, map_zero]
  · intro f
    refine ⟨⟨fun n =>
      if hX : n < suppBound X then
        if hY : n < suppBound Y then
          let i : Fin (G_obj X).summands.length := ⟨n, by rw [G_obj_length]; exact hX⟩
          let j : Fin (G_obj Y).summands.length := ⟨n, by rw [G_obj_length]; exact hY⟩
          (eqToArtinHom (G_obj_get_fst Y j)).comp
            ((f.entry i j).comp (eqToArtinHom (G_obj_get_fst X i).symm))
        else 0
      else 0⟩, ?_⟩
    apply artinTateHom_ext
    intro i j
    by_cases h : i.val = j.val
    · have hX : i.val < suppBound X := by
        have := i.isLt; have := G_obj_length X; omega
      have hY : i.val < suppBound Y := by
        have := j.isLt; have := G_obj_length Y; omega
      dsimp [G_map]
      rw [dif_pos h, dif_pos hX, dif_pos hY]
      have hj : j = ⟨i.val, (G_obj_length Y).symm ▸ hY⟩ := Fin.ext h.symm
      subst hj
      rw [artinHom_comp_assoc, artinHom_comp_assoc, eqToArtinHom_comp,
        ← artinHom_comp_assoc, eqToArtinHom_comp]
      dsimp only [eqToArtinHom]
      rw [artinHom_id_comp, artinHom_comp_id]
    · have hij : ((G_obj X).summands.get i).2 ≠ ((G_obj Y).summands.get j).2 := by
        rw [G_obj_get_snd X i, G_obj_get_snd Y j]; exact h
      rw [f.deg_eq i j hij]
      dsimp [G_map]
      rw [dif_neg h]

private noncomputable def counit {G : Type} [Group G] (X : GradedRep G) :
    GradedHom (F_obj (G_obj X)) X where
  hom := fun n =>
    if hX : n < suppBound X then
      let i : Fin (G_obj X).summands.length := ⟨n, by rw [G_obj_length]; exact hX⟩
      (eqToArtinHom (G_obj_get_fst X i)).comp
        { toLinearMap :=
            { toFun := fun v => v ⟨i, G_obj_get_snd X i⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          comm := fun _ _ => rfl }
    else 0

private noncomputable def counitInv {G : Type} [Group G] (X : GradedRep G) :
    GradedHom X (F_obj (G_obj X)) where
  hom := fun n =>
    { toLinearMap :=
        { toFun := fun v i =>
            (eqToArtinHom (by
              have hin : i.1.val = n := by rw [← G_obj_get_snd X i.1]; exact i.2
              rw [G_obj_get_fst X i.1, hin])).toLinearMap v
          map_add' := fun u v => by funext i; exact map_add _ _ _
          map_smul' := fun r v => by funext i; exact map_smul _ _ _ }
      comm := fun g v => by
        funext i
        exact (eqToArtinHom _).comm g v }

theorem OMA.solution : type_of% @OMA.S_mo_306899.main := by
  intro G _
  refine ⟨F_obj, G_obj, F_map, G_map, F_map_bijective, G_map_bijective, fun X => ?_⟩
  refine ⟨counit X, counitInv X, ?_, ?_⟩
  · intro n
    apply artinHom_ext
    intro v
    by_cases hX : n < suppBound X
    · dsimp [ArtinHom.comp, ArtinHom.id, counit, counitInv]
      rw [dif_pos hX]
      dsimp [ArtinHom.comp]
      change ((eqToArtinHom _).comp (eqToArtinHom _)).toLinearMap v = v
      rw [eqToArtinHom_comp]
      rfl
    · have : Subsingleton (X.deg n).V := suppBound_spec X n (Nat.le_of_not_lt hX)
      exact Subsingleton.elim _ _
  · intro n
    apply artinHom_ext
    intro v
    funext ⟨i, hi⟩
    have hin : i.val = n := by rw [← G_obj_get_snd X i]; exact hi
    have hX : n < suppBound X := by
      have := i.isLt; have := G_obj_length X; omega
    dsimp [ArtinHom.comp, ArtinHom.id, counit, counitInv]
    rw [dif_pos hX]
    dsimp [ArtinHom.comp]
    have hi_eq : (⟨n, by rw [G_obj_length]; exact hX⟩ : Fin (G_obj X).summands.length) = i :=
      Fin.ext hin.symm
    subst hi_eq
    change ((eqToArtinHom _).comp (eqToArtinHom _)).toLinearMap (v ⟨_, _⟩) = v ⟨_, hi⟩
    rw [eqToArtinHom_comp]
    rfl

end Mo306899Proof
