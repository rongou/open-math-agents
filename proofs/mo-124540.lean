import OMAStatements.S_mo_124540

open OMA.S_mo_124540 LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_124540.main := by
  intro K P E _ _ _ _ V _ _ s t f W _ _
  constructor
  · intro a
    constructor
    · intro ha
      let u : W →ₗ[K] (constraints s t f).ker :=
        LinearMap.codRestrict (constraints s t f).ker (LinearMap.pi a) (by
          intro x
          rw [mem_ker]
          funext e
          change f e (a (s e) x) - a (t e) x = 0
          exact sub_eq_zero.mpr (DFunLike.congr_fun (ha e) x))
      refine ⟨u, fun _ => LinearMap.ext fun _ => rfl, ?_⟩
      intro u' hu'
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext v
      exact DFunLike.congr_fun (hu' v) x
    · rintro ⟨u, hu, _⟩ e
      apply LinearMap.ext
      intro x
      have hzero := congr_fun (mem_ker.mp (u x).property) e
      change f e ((u x : ∀ v, V v) (s e)) - (u x : ∀ v, V v) (t e) = 0 at hzero
      have hs := DFunLike.congr_fun (hu (s e)) x
      have ht := DFunLike.congr_fun (hu (t e)) x
      change (u x : ∀ v, V v) (s e) = a (s e) x at hs
      change (u x : ∀ v, V v) (t e) = a (t e) x at ht
      rw [hs, ht] at hzero
      exact sub_eq_zero.mp hzero
  · intro b
    let Q := (relations s t f).range
    let g := LinearMap.lsum K V K b
    have hg (v : P) (x : V v) : g (single K V v x) = b v x :=
      LinearMap.lsum_piSingle K V K b v x
    constructor
    · intro hb
      have hQ : Q ≤ g.ker := by
        rintro _ ⟨z, rfl⟩
        rw [mem_ker]
        simp only [relations, LinearMap.sum_apply, comp_apply, proj_apply, LinearMap.sub_apply,
          map_sum, map_sub, hg]
        exact Finset.sum_eq_zero fun e _ =>
          sub_eq_zero.mpr (DFunLike.congr_fun (hb e) (z e)).symm
      let u := Q.liftQ g hQ
      refine ⟨u, ?_, ?_⟩
      · intro v
        change (u.comp Q.mkQ).comp (single K V v) = b v
        rw [Submodule.liftQ_mkQ]
        exact LinearMap.ext (hg v)
      · intro u' hu'
        apply LinearMap.ext
        intro y
        obtain ⟨x, rfl⟩ := Q.mkQ_surjective y
        have heq : u'.comp Q.mkQ = u.comp Q.mkQ := by
          apply (LinearMap.lsum K V K).symm.injective
          funext v
          change (u'.comp Q.mkQ).comp (single K V v) =
            (u.comp Q.mkQ).comp (single K V v)
          rw [Submodule.liftQ_mkQ]
          exact (hu' v).trans (LinearMap.ext (hg v)).symm
        exact DFunLike.congr_fun heq x
    · rintro ⟨u, hu, _⟩ e
      classical
      apply LinearMap.ext
      intro x
      have hrel : relations s t f (Pi.single e x) =
          single K V (s e) x - single K V (t e) (f e x) :=
        LinearMap.lsum_piSingle K (fun i => V (s i)) K
          (fun i => single K V (s i) - (single K V (t i)).comp (f i)) e x
      have hmem : single K V (s e) x - single K V (t e) (f e x) ∈ Q :=
        ⟨Pi.single e x, hrel⟩
      have hzero : Q.mkQ (single K V (s e) x - single K V (t e) (f e x)) = 0 := by
        change single K V (s e) x - single K V (t e) (f e x) ∈ Q.mkQ.ker
        rwa [Submodule.ker_mkQ]
      rw [map_sub] at hzero
      have heq := congrArg (fun y => u y) (sub_eq_zero.mp hzero)
      exact ((DFunLike.congr_fun (hu (s e)) x).symm.trans
        (heq.trans (DFunLike.congr_fun (hu (t e)) (f e x)))).symm
