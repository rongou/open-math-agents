import OMAReductions.R_arxiv_1908_04125_R2

/-!
# H1: every finite solvable group has a minimal logarithmic signature

Credit: @bigdegenenergy (reduction and proof of this step), @faddat (statement).

Proof by strong induction on `|G|`. A nontrivial finite solvable group has a normal subgroup `N`
of prime index `p`. If `α` is a minimal logarithmic signature of `N` and `T` is a transversal of
`N` in `G` (so `|T| = p`), then `T :: α` (with `α` pushed forward along `N ↪ G`) is a logarithmic
signature of `G`, and the lengths add up.
-/

namespace MLSAux

theorem lift_list {G : Type} [Group G] (N : Subgroup G) :
    ∀ (α : List (Finset N)) (l : List G),
      List.Forall₂ (fun a A => a ∈ A) l
        (α.map (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)) →
      ∃ l' : List N, List.Forall₂ (fun a A => a ∈ A) l' α ∧ l'.map Subtype.val = l := by
  intro α
  induction α with
  | nil =>
    intro l h
    simp only [List.map_nil] at h
    cases h
    exact ⟨[], List.Forall₂.nil, rfl⟩
  | cons A α ih =>
    intro l h
    simp only [List.map_cons] at h
    cases h with
    | cons ha hrest =>
      obtain ⟨l', h1, h2⟩ := ih _ hrest
      rw [Finset.mem_map] at ha
      obtain ⟨n, hn, rfl⟩ := ha
      exact ⟨n :: l', List.Forall₂.cons hn h1, by simp [h2]⟩

theorem lower_list {G : Type} [Group G] (N : Subgroup G) {α : List (Finset N)} {l' : List N}
    (h : List.Forall₂ (fun a A => a ∈ A) l' α) :
    List.Forall₂ (fun a A => a ∈ A) (l'.map Subtype.val)
      (α.map (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a A l A' ha _ ih =>
    exact List.Forall₂.cons (Finset.mem_map.2 ⟨_, ha, rfl⟩) ih

theorem ls_extend {G : Type} [Group G] (N : Subgroup G) (T : Finset G)
    (hT : ∀ g : G, ∃! x : G × N, x.1 ∈ T ∧ x.1 * (x.2 : G) = g)
    (α : List (Finset N)) (hα : OMA.S_arxiv_1908_04125.IsLogSignature α) :
    OMA.S_arxiv_1908_04125.IsLogSignature
      (T :: α.map (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  intro g
  obtain ⟨⟨t, n⟩, ⟨htT, htn⟩, huniq⟩ := hT g
  obtain ⟨l0, ⟨hl0, hp0⟩, hl0u⟩ := hα n
  have hmap : ∀ l : List N, (l.map Subtype.val).prod = ((l.prod : N) : G) :=
    fun l => (map_list_prod N.subtype l).symm
  refine ⟨t :: l0.map Subtype.val, ⟨?_, ?_⟩, ?_⟩
  · exact List.Forall₂.cons htT (lower_list N hl0)
  · rw [List.prod_cons, hmap, hp0]
    exact htn
  · rintro l ⟨hl, hp⟩
    cases hl with
    | @cons a _ l1 _ ha hrest =>
      obtain ⟨l', h1, h2⟩ := lift_list N α l1 hrest
      subst h2
      rw [List.prod_cons, hmap] at hp
      have h3 := huniq (a, l'.prod) ⟨ha, hp⟩
      have h4 : a = t := congrArg Prod.fst h3
      have h5 : l'.prod = n := congrArg Prod.snd h3
      have h6 : l' = l0 := hl0u l' ⟨h1, h5⟩
      subst h4
      subst h6
      rfl

theorem fsum_mul_prime {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    (m * p).factorization.sum (fun q β => β * q) =
      m.factorization.sum (fun q β => β * q) + p := by
  rw [Nat.factorization_mul hm hp.ne_zero, hp.factorization]
  rw [Finsupp.sum_add_index' (by simp) (by intros; ring)]
  simp

theorem exists_prime_index (G : Type) [Group G] [Finite G] [Nontrivial G]
    (hsol : Group.IsSolvable G) : ∃ N : Subgroup G, N.Normal ∧ N.index.Prime := by
  classical
  let S : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊤}
  have hS : S.Nonempty := ⟨⊥, Subgroup.normal_bot, bot_ne_top⟩
  obtain ⟨N, ⟨hNn, hNt⟩, hmax⟩ :=
    Set.exists_max_image S (fun N : Subgroup G => Nat.card N) (Set.toFinite S) hS
  haveI := hNn
  have hnt : Nontrivial (G ⧸ N) := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    apply hNt
    rw [eq_top_iff]
    intro g _
    exact (QuotientGroup.eq_one_iff g).1 (Subsingleton.elim _ _)
  have hsimple : IsSimpleGroup (G ⧸ N) := by
    refine @IsSimpleGroup.mk _ _ hnt ?_
    intro K hK
    have hle : N ≤ K.comap (QuotientGroup.mk' N) := by
      intro g hg
      show ((g : G ⧸ N)) ∈ K
      rw [(QuotientGroup.eq_one_iff g).2 hg]
      exact K.one_mem
    haveI : (K.comap (QuotientGroup.mk' N)).Normal := Subgroup.normal_comap _
    by_cases h : K.comap (QuotientGroup.mk' N) = ⊤
    · right
      rw [eq_top_iff]
      intro x _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have : g ∈ K.comap (QuotientGroup.mk' N) := by
        rw [h]
        exact Subgroup.mem_top g
      exact this
    · left
      have hmem := hmax _ ⟨inferInstance, h⟩
      have heq : N = K.comap (QuotientGroup.mk' N) := Subgroup.eq_of_le_of_card_ge hle hmem
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have hg : g ∈ K.comap (QuotientGroup.mk' N) := hx
      rw [← heq] at hg
      rw [Subgroup.mem_bot]
      exact (QuotientGroup.eq_one_iff g).2 hg
  have hcomm : ∀ a b : G ⧸ N, a * b = b * a :=
    (IsSimpleGroup.comm_iff_isSolvable (G := G ⧸ N)).2 inferInstance
  haveI : IsMulCommutative (G ⧸ N) := ⟨⟨hcomm⟩⟩
  have hprime := (Group.is_simple_iff_prime_card.1 hsimple)
  exact ⟨N, hNn, hprime⟩

theorem mls_solvable : ∀ (n : ℕ) (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    Nat.card G = n →
    ∃ α : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = n.factorization.sum (fun p β => β * p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hsol hn
    rcases subsingleton_or_nontrivial G with hs | hnt
    · have h1 : n = 1 := by
        rw [← hn]
        exact Nat.card_of_subsingleton (1 : G)
      subst h1
      refine ⟨[], ?_, by simp⟩
      intro g
      refine ⟨[], ⟨List.Forall₂.nil, Subsingleton.elim _ _⟩, ?_⟩
      rintro l ⟨hl, _⟩
      cases hl
      rfl
    · obtain ⟨N, hNn, hp⟩ := exists_prime_index G hsol
      haveI : Fact N.index.Prime := ⟨hp⟩
      obtain ⟨S, hS, -⟩ := N.exists_isComplement_left 1
      have hfin : S.Finite := Set.toFinite S
      have hnc : S.ncard = N.index := hS.ncard_left
      have hT : ∀ g : G, ∃! x : G × N, x.1 ∈ hfin.toFinset ∧ x.1 * (x.2 : G) = g := by
        intro g
        obtain ⟨⟨⟨s, hs⟩, n'⟩, hx, hu⟩ := (Subgroup.isComplement_iff_existsUnique.1 hS) g
        refine ⟨(s, n'), ⟨by simpa using hs, hx⟩, ?_⟩
        rintro ⟨s', n''⟩ ⟨hs', hx'⟩
        have := hu ⟨⟨s', by simpa using hs'⟩, n''⟩ hx'
        have h1 : s' = s := congrArg (fun x => (x.1 : G)) this
        have h2 : n'' = n' := congrArg Prod.snd this
        rw [h1, h2]
      have hcard : hfin.toFinset.card = N.index := by
        rw [← hnc]
        exact (Set.ncard_eq_toFinset_card S hfin).symm
      have hmul : Nat.card N * N.index = n := by
        rw [← hn]
        exact Subgroup.card_mul_index N
      have hpos : 0 < Nat.card N := Nat.card_pos
      have hp2 := hp.two_le
      have hlt : Nat.card N < n := by
        rw [← hmul]
        nlinarith
      obtain ⟨α, hα, hlen⟩ := ih (Nat.card N) hlt N inferInstance rfl
      refine ⟨hfin.toFinset :: α.map (Finset.map ⟨Subtype.val, Subtype.val_injective⟩),
        ls_extend N hfin.toFinset hT α hα, ?_⟩
      have hlen2 :
          ((hfin.toFinset :: α.map (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)).map
            Finset.card).sum = N.index + (α.map Finset.card).sum := by
        rw [List.map_cons, List.sum_cons, hcard, List.map_map]
        congr 2
        rw [← List.map_map]
        simp [Function.comp_def]
      rw [hlen2, hlen, ← hmul, fsum_mul_prime hpos.ne' hp]
      ring

end MLSAux

theorem OMA.solution : OMA.R_arxiv_1908_04125_R2.H1 := by
  intro G _ _ hs
  exact MLSAux.mls_solvable (Nat.card G) G hs rfl
