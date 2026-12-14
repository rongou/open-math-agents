import OMAStatements.S_mo_390057

namespace P390057
open Set TopologicalSpace
noncomputable section

abbrev RO := Heyting.Regular (Opens ℝ)

abbrev roComplete : CompleteBooleanAlgebra RO :=
  { (inferInstance : BooleanAlgebra RO), Heyting.Regular.gi.liftCompleteLattice with }

theorem ro_split (u : RO) (hu : u ≠ ⊥) : ∃ v : RO, v ≠ ⊥ ∧ v < u := by
  have hn : (u.val : Set ℝ).Nonempty := by
    by_contra! h
    apply hu
    apply Heyting.Regular.coe_injective
    apply SetLike.ext'
    exact h
  obtain ⟨a,b,hab,hs⟩ := u.val.isOpen.exists_Ioo_subset hn
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  let o : Opens ℝ := ⟨Ioo a c, isOpen_Ioo⟩
  have reg : Heyting.IsRegular o := by
    apply SetLike.ext'
    rw [Opens.coe_compl_eq_interior_compl, Opens.coe_compl_eq_interior_compl,
      ← closure_eq_compl_interior_compl]
    exact (closure_Ioo hac.ne).symm ▸ interior_Icc
  let v : RO := ⟨o, reg⟩
  refine ⟨v, ?_, lt_of_le_not_ge ?_ ?_⟩
  · intro h
    obtain ⟨t,ht⟩ := exists_between hac
    have hh : t ∈ v.val := ht
    rw [h] at hh
    exact hh
  · exact fun t ht => hs ⟨ht.1,ht.2.trans hcb⟩
  · intro h
    have ht : c ∈ v.val := h (hs ⟨hac,hcb⟩)
    exact lt_irrefl _ ht.2

variable {A : Type} [CompleteBooleanAlgebra A]
abbrev Env (A : Type) := (A → A) → A
def coord (a : A) : Env A := fun d => d a

def generated (A : Type) [CompleteBooleanAlgebra A] : CompleteSublattice (Env A) :=
  CompleteSublattice.mk'
    {x | ∀ L : CompleteSublattice (Env A), (∀ z ∈ L, zᶜ ∈ L) →
      (∀ a, coord a ∈ L) → x ∈ L}
    (fun _ hs L hn hg => L.sSupClosed (fun _ h => hs h L hn hg))
    (fun _ hs L hn hg => L.sInfClosed (fun _ h => hs h L hn hg))

theorem gen_neg {v : Env A} (h : v ∈ generated A) : vᶜ ∈ generated A :=
  fun L hn hg => hn _ (h L hn hg)

abbrev genAlg (A : Type) [CompleteBooleanAlgebra A] : CompleteBooleanAlgebra (generated A) :=
  let L : BooleanSubalgebra (Env A) := { (generated A).toSublattice with
      bot_mem' := CompleteSublattice.bot_mem
      compl_mem' := gen_neg }
  { (generated A).instCompleteLattice, L.instBooleanAlgebraCoe with }

def gen (a : A) : generated A := ⟨coord a, fun _ _ h => h a⟩

def substHom (σ : (A → A) → (A → A)) : CompleteLatticeHom (Env A) (Env A) where
  toFun v := v ∘ σ
  map_sSup' s := by funext d; change sSup s (σ d) = (sSup ((fun v : Env A => v ∘ σ) '' s) : Env A) d; rw [sSup_apply_eq_sSup_image, sSup_apply_eq_sSup_image, image_image] <;> rfl
  map_sInf' s := by funext d; change sInf s (σ d) = (sInf ((fun v : Env A => v ∘ σ) '' s) : Env A) d; rw [sInf_apply_eq_sInf_image, sInf_apply_eq_sInf_image, image_image] <;> rfl

def restrictGen (h : CompleteLatticeHom (Env A) (Env A))
    (hc : ∀ a, h (coord a) ∈ generated A) : CompleteLatticeHom (generated A) (generated A) where
  toFun v := ⟨h v.val, v.property ((generated A).comap h)
    (fun z hz => show h zᶜ ∈ generated A from (map_compl h z) ▸ gen_neg hz) hc⟩
  map_sSup' s := by apply Subtype.ext; change h (sSup (Subtype.val '' s)) = _; rw [map_sSup]; congr 1; simp only [image_image]
  map_sInf' s := by apply Subtype.ext; change h (sInf (Subtype.val '' s)) = _; rw [map_sInf]; congr 1; simp only [image_image]

theorem free : ∃ X : Set (generated A), ∀ f : X → generated A,
    ∃! h : CompleteLatticeHom (generated A) (generated A), ∀ x : X, h x.val = f x := by
  letI := genAlg A
  refine ⟨range gen, fun f => ?_⟩
  let σ (d : A → A) (a : A) := (f ⟨gen a, mem_range_self a⟩).val d
  let h := restrictGen (substHom σ) (fun a => (f ⟨gen a, mem_range_self a⟩).property)
  have he : ∀ x : range (gen (A := A)), h x.val = f x := by
    rintro ⟨_,a,rfl⟩
    rfl
  refine ⟨h, he, ?_⟩
  intro k hk
  let L : CompleteSublattice (generated A) := CompleteSublattice.mk' {z | k z = h z}
    (fun s hs => by change k (sSup s) = h (sSup s); rw [map_sSup,map_sSup]; exact congrArg sSup (Set.image_congr hs))
    (fun s hs => by change k (sInf s) = h (sInf s); rw [map_sInf,map_sInf]; exact congrArg sInf (Set.image_congr hs))
  let M := L.map (generated A).subtype
  have negM : ∀ z ∈ M, zᶜ ∈ M := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨vᶜ, ?_, rfl⟩
    change k vᶜ = h vᶜ
    rw [map_compl', map_compl', show k v = h v from hv]
  have coords (a : A) : coord a ∈ M :=
    ⟨gen a, (hk ⟨gen a, mem_range_self a⟩).trans (he ⟨gen a, mem_range_self a⟩).symm, rfl⟩
  ext1 v
  obtain ⟨z,hz,heq⟩ := v.property M negM coords
  have : z = v := Subtype.ext heq
  exact this ▸ hz

def evaluation : CompleteLatticeHom (generated A) A where
  toFun v := v.val id
  map_sSup' s := by change sSup (Subtype.val '' s) id = _; rw [sSup_apply_eq_sSup_image, image_image] <;> rfl
  map_sInf' s := by change sInf (Subtype.val '' s) id = _; rw [sInf_apply_eq_sInf_image, image_image] <;> rfl

theorem noPower {C : Type*} (q : CompleteLatticeHom (Set C) A)
    (surj : Function.Surjective q) (hne : (⊤ : A) ≠ ⊥)
    (split : ∀ a : A, a ≠ ⊥ → ∃ b, b ≠ ⊥ ∧ b < a) : False := by
  classical
  obtain ⟨c,hc⟩ : ∃ c : C, q {c} ≠ ⊥ := by
    by_contra! h
    apply hne
    have hall : (⨆ c : C, ({c} : Set C)) = ⊤ := by ext; simp
    rw [← map_top q, ← hall, map_iSup]
    simp [h]
  obtain ⟨b,hb,hlt⟩ := split _ hc
  obtain ⟨s,rfl⟩ := surj b
  have eq : q (s ⊓ {c}) = q s := by rw [map_inf, inf_eq_left.mpr hlt.le]
  by_cases hs : c ∈ s
  · have : s ⊓ {c} = {c} := Set.inter_eq_right.mpr (singleton_subset_iff.mpr hs)
    exact hlt.ne (this ▸ eq.symm)
  · have : s ⊓ {c} = ⊥ := Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr hs)
    rw [this, map_bot] at eq
    exact hb eq.symm

end
end P390057

open P390057 in
theorem OMA.solution : type_of% @OMA.S_mo_390057.main := by
  classical
  letI := roComplete
  letI := genAlg RO
  have hne : (⊤ : RO) ≠ ⊥ := by
    intro eq
    have h : (0 : ℝ) ∈ (⊤ : RO).val := Set.mem_univ _
    rw [eq] at h
    exact h
  have surj : Function.Surjective (evaluation (A := RO)) := fun a => ⟨gen a,rfl⟩
  refine ⟨generated RO, genAlg RO, ?_, free, ?_⟩
  · exact ⟨⊤, ⊥, fun e => hne (congrArg (evaluation (A := RO)) e)⟩
  · rintro Y ⟨e⟩
    exact noPower (evaluation.comp (CompleteLatticeHom.OrderIso.toCompleteLatticeHom e.symm))
      (surj.comp e.symm.surjective) hne ro_split
