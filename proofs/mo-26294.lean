import OMAStatements.S_mo_26294

open OMA.S_mo_26294

namespace OMA.P_mo_26294

theorem part1 (n r : ℕ) (B : Set (Set (Fin n))) : HasBinaryCover B r ↔
    ∃ K : Submodule (ZMod 2) (Fin n → ZMod 2),
      Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ K) ≤ r ∧
        ∀ S ∈ B, ∀ x ∈ K, (∀ i ∉ S, x i = 0) → x = 0 := by
  classical
  let e := Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin n)
  constructor
  · rintro ⟨v, hv⟩
    let T := Finsupp.linearCombination (ZMod 2) v ∘ₗ e.symm.toLinearMap
    refine ⟨LinearMap.ker T, ?_, ?_⟩
    · rw [T.quotKerEquivRange.finrank_eq]
      calc Module.finrank (ZMod 2) (LinearMap.range T)
          ≤ Module.finrank (ZMod 2) (Fin r → ZMod 2) := Submodule.finrank_le _
        _ = r := by simp
    · intro S hS x hx hsupp
      have hli : LinearIndepOn (ZMod 2) v S := hv S hS
      have h1 := (linearIndepOn_iff.1 hli) (e.symm x) ?_ ?_
      · have := congrArg e h1
        simpa using this
      · rw [Finsupp.mem_supported']
        intro i hi
        simpa [e] using hsupp i hi
      · exact LinearMap.mem_ker.1 hx
  · rintro ⟨K, hK, hB⟩
    obtain ⟨F, hF⟩ : ∃ F : ((Fin n → ZMod 2) ⧸ K) →ₗ[ZMod 2] (Fin r → ZMod 2),
        Function.Injective F := by
      set d := Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ K) with hd
      have h : Module.finrank (ZMod 2) (((Fin n → ZMod 2) ⧸ K) × (Fin (r - d) → ZMod 2)) =
          Module.finrank (ZMod 2) (Fin r → ZMod 2) := by
        rw [Module.finrank_prod]
        simp only [Module.finrank_fin_fun]
        omega
      refine ⟨(LinearEquiv.ofFinrankEq _ _ h).toLinearMap ∘ₗ LinearMap.inl (ZMod 2) _ _, ?_⟩
      exact (LinearEquiv.injective _).comp (LinearMap.inl_injective)
    let G := F ∘ₗ K.mkQ ∘ₗ e.toLinearMap
    refine ⟨fun i => G (Finsupp.single i 1), fun S hS => ?_⟩
    have hG : Finsupp.linearCombination (ZMod 2) (fun i => G (Finsupp.single i 1)) = G := by
      ext i
      simp
    have key : LinearIndepOn (ZMod 2) (fun i => G (Finsupp.single i 1)) S := by
      rw [linearIndepOn_iff, hG]
      intro l hl hGl
      have h1 : e l ∈ K := by
        have : K.mkQ (e l) = 0 := hF (by rw [map_zero]; exact hGl)
        simpa using this
      have h2 := hB S hS (e l) h1 (fun i hi => by
        rw [Finsupp.mem_supported'] at hl
        simpa [e] using hl i hi)
      have := congrArg e.symm h2
      simpa using this
    exact key

theorem binLI {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (a b : M) :
    (∀ c d : ZMod 2, c • a + d • b = 0 → c = 0 ∧ d = 0) ↔ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  have hneg : ∀ y : M, -y = y := fun y => by
    calc -y = (-1 : ZMod 2) • y := (neg_one_smul _ _).symm
      _ = (1 : ZMod 2) • y := by congr 1
      _ = y := one_smul _ _
  have key : ∀ x y : M, x + y = 0 ↔ x = y := fun x y => by
    rw [add_eq_zero_iff_eq_neg, hneg]
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  constructor
  · intro h
    refine ⟨fun ha => ?_, fun hb => ?_, fun hab => ?_⟩
    · have := h 1 0 (by rw [ha]; simp)
      exact one_ne_zero this.1
    · have := h 0 1 (by rw [hb]; simp)
      exact one_ne_zero this.2
    · have := h 1 1 (by rw [one_smul, one_smul]; exact (key a b).2 hab)
      exact one_ne_zero this.1
  · rintro ⟨ha, hb, hab⟩ c d hcd
    rcases h01 c with rfl | rfl <;> rcases h01 d with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp at hcd; exact absurd hcd hb
    · simp at hcd; exact absurd hcd ha
    · rw [one_smul, one_smul] at hcd
      exact absurd ((key a b).1 hcd) hab

theorem covLemma {n : ℕ} (G : SimpleGraph (Fin n)) {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] (w : Fin n → M) :
    (∀ S ∈ singletonAndEdgeSets G, LinearIndependent (ZMod 2) (fun i : S => w i)) ↔
      (∀ i, w i ≠ 0) ∧ ∀ i j, G.Adj i j → w i ≠ w j := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have : LinearIndepOn (ZMod 2) w {i} := h {i} (Or.inl ⟨i, rfl⟩)
      exact (linearIndepOn_singleton_iff (ZMod 2)).1 this
    · have : LinearIndepOn (ZMod 2) w {i, j} := h {i, j} (Or.inr ⟨i, j, hij, rfl⟩)
      have := (LinearIndepOn.pair_iff (R := ZMod 2) w hij.ne).1 this
      exact ((binLI _ _).1 this).2.2
  · rintro ⟨h0, hadj⟩ S (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact (linearIndepOn_singleton_iff (ZMod 2)).2 (h0 i)
    · exact (LinearIndepOn.pair_iff (R := ZMod 2) w hij.ne).2
        ((binLI _ _).2 ⟨h0 i, h0 j, hadj i j hij⟩)

theorem colorable_iff {n : ℕ} (G : SimpleGraph (Fin n)) (W : Type*) [Fintype W] :
    G.Colorable (Fintype.card W) ↔ ∃ c : Fin n → W, ∀ i j, G.Adj i j → c i ≠ c j := by
  constructor
  · rintro ⟨C⟩
    exact ⟨fun i => (Fintype.equivFin W).symm (C i),
      fun i j h e => C.valid h ((Fintype.equivFin W).symm.injective e)⟩
  · rintro ⟨c, hc⟩
    exact (SimpleGraph.Coloring.mk c (fun {i j} h => hc i j h)).colorable

def vec {k : ℕ} (a b : Fin k) : Fin k → ZMod 2 :=
  fun j => (if a = j then 1 else 0) + (if b = j then 1 else 0)

theorem vec_zero {k : ℕ} (a b : Fin k) : vec a b = 0 ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    have hba : b ≠ a := Ne.symm hab
    have := congrFun h a
    simp [vec, hba] at this
  · rintro rfl
    funext j
    simp only [vec, Pi.zero_apply]
    split_ifs <;> decide

theorem vec_eq {k : ℕ} (a b c d : Fin k) (hab : a ≠ b) :
    vec a b = vec c d ↔ s(a, b) = s(c, d) := by
  constructor
  · intro h
    have ha := congrFun h a
    have hb := congrFun h b
    rw [Sym2.eq_iff]
    simp only [vec] at ha hb
    split_ifs at ha hb <;> subst_vars <;>
      first
        | simp_all
        | exact absurd ha (by decide)
        | exact absurd hb (by decide)
  · intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · funext j
      simp only [vec]
      exact add_comm _ _

theorem part2 (n r : ℕ) (G : SimpleGraph (Fin n)) :
    HasBinaryCover (singletonAndEdgeSets G) r ↔ G.Colorable (2 ^ r - 1) := by
  classical
  have hW : Fintype.card {w : Fin r → ZMod 2 // w ≠ 0} = 2 ^ r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fun]
    simp
  rw [← hW, colorable_iff]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨h0, h1⟩ := (covLemma G v).1 hv
    exact ⟨fun i => ⟨v i, h0 i⟩, fun i j h e => h1 i j h (congrArg Subtype.val e)⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun i => (c i).1,
      (covLemma G _).2 ⟨fun i => (c i).2, fun i j h e => hc i j h (Subtype.ext e)⟩⟩

theorem part3 (n r : ℕ) (G : SimpleGraph (Fin n)) :
    HasGraphicCover (singletonAndEdgeSets G) r ↔ G.Colorable ((r + 1).choose 2) := by
  classical
  have hW : Fintype.card {p : Sym2 (Fin (r + 1)) // ¬ p.IsDiag} = (r + 1).choose 2 := by
    rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
  have hout : ∀ z : Sym2 (Fin (r + 1)), s(z.out.1, z.out.2) = z := fun z => Quot.out_eq z
  rw [← hW, colorable_iff]
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨h0, h1⟩ := (covLemma G (fun i => vec (a i) (b i))).1 hab
    have hne : ∀ i, a i ≠ b i := fun i e => h0 i ((vec_zero _ _).2 e)
    refine ⟨fun i => ⟨s(a i, b i), ?_⟩, fun i j h e => h1 i j h ?_⟩
    · rw [Sym2.mk_isDiag_iff]
      exact hne i
    · exact (vec_eq (a i) (b i) (a j) (b j) (hne i)).2 (congrArg Subtype.val e)
  · rintro ⟨c, hc⟩
    have hne : ∀ i, (c i).1.out.1 ≠ (c i).1.out.2 := by
      intro i e
      have := (c i).2
      rw [← hout (c i).1, Sym2.mk_isDiag_iff] at this
      exact this e
    refine ⟨fun i => (c i).1.out.1, fun i => (c i).1.out.2,
      (covLemma G (fun i => vec (c i).1.out.1 (c i).1.out.2)).2 ⟨?_, ?_⟩⟩
    · intro i hz
      exact hne i ((vec_zero _ _).1 hz)
    · intro i j h hz
      have := (vec_eq _ _ _ _ (hne i)).1 hz
      rw [hout, hout] at this
      exact hc i j h (Subtype.ext this)

end OMA.P_mo_26294

theorem OMA.solution : type_of% @OMA.S_mo_26294.main := by
  exact ⟨OMA.P_mo_26294.part1, fun n r G =>
    ⟨OMA.P_mo_26294.part2 n r G, OMA.P_mo_26294.part3 n r G⟩⟩
