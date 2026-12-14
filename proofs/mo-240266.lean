import OMAStatements.S_mo_240266

open Set

theorem OMA.solution : type_of% @OMA.S_mo_240266.main := by
  intro X _ ι _ _ C hC
  let adj : ι → ι → Prop :=
    fun a b => (closure (C a) ∩ C b).Nonempty ∨ (C a ∩ closure (C b)).Nonempty
  constructor
  · intro hconn i j
    by_contra hnot
    let A : Set ι := {k | Relation.ReflTransGen adj i k}
    let B : Set ι := {k | ¬ Relation.ReflTransGen adj i k}
    let SA : Set X := ⋃ k ∈ A, C k
    let SB : Set X := ⋃ k ∈ B, C k
    let U : Set X := (closure SB)ᶜ
    let V : Set X := (closure SA)ᶜ
    have hU : IsOpen U := isOpen_compl_iff.mpr isClosed_closure
    have hV : IsOpen V := isOpen_compl_iff.mpr isClosed_closure
    have hclA : closure SA = ⋃ k ∈ A, closure (C k) :=
      (Set.toFinite A).closure_biUnion C
    have hclB : closure SB = ⋃ k ∈ B, closure (C k) :=
      (Set.toFinite B).closure_biUnion C
    have hSA_U : SA ⊆ U := by
      intro x hxA hxclB
      rw [hclB] at hxclB
      rcases mem_iUnion₂.mp hxA with ⟨a, haA, hxa⟩
      rcases mem_iUnion₂.mp hxclB with ⟨b, hbB, hxb⟩
      have hab : adj a b := Or.inr ⟨x, hxa, hxb⟩
      exact hbB (Relation.ReflTransGen.tail haA hab)
    have hSB_V : SB ⊆ V := by
      intro x hxB hxclA
      rw [hclA] at hxclA
      rcases mem_iUnion₂.mp hxB with ⟨b, hbB, hxb⟩
      rcases mem_iUnion₂.mp hxclA with ⟨a, haA, hxa⟩
      have hab : adj a b := Or.inl ⟨x, hxa, hxb⟩
      exact hbB (Relation.ReflTransGen.tail haA hab)
    have hcover : (⋃ k, C k) ⊆ U ∪ V := by
      intro x hx
      rcases mem_iUnion.mp hx with ⟨k, hxk⟩
      by_cases hk : Relation.ReflTransGen adj i k
      · exact Or.inl (hSA_U (mem_biUnion hk hxk))
      · exact Or.inr (hSB_V (mem_biUnion hk hxk))
    have hneU : ((⋃ k, C k) ∩ U).Nonempty := by
      rcases (hC i).nonempty with ⟨x, hxi⟩
      exact ⟨x, mem_iUnion.mpr ⟨i, hxi⟩, hSA_U (mem_biUnion Relation.ReflTransGen.refl hxi)⟩
    have hneV : ((⋃ k, C k) ∩ V).Nonempty := by
      rcases (hC j).nonempty with ⟨x, hxj⟩
      exact ⟨x, mem_iUnion.mpr ⟨j, hxj⟩, hSB_V (mem_biUnion hnot hxj)⟩
    rcases hconn.2 U V hU hV hcover hneU hneV with ⟨x, hxS, hxU, hxV⟩
    rcases mem_iUnion.mp hxS with ⟨k, hxk⟩
    by_cases hk : Relation.ReflTransGen adj i k
    · exact hxV (subset_closure (mem_biUnion hk hxk))
    · exact hxU (subset_closure (mem_biUnion hk hxk))
  · intro hgraph
    refine ⟨?_, ?_⟩
    · rcases ‹Nonempty ι› with ⟨i⟩
      rcases (hC i).nonempty with ⟨x, hxi⟩
      exact ⟨x, mem_iUnion.mpr ⟨i, hxi⟩⟩
    · intro U V hU hV hcover ⟨x, hxS, hxU⟩ ⟨y, hyS, hyV⟩
      by_contra hdisj
      have hsub : ∀ k, (C k ∩ U).Nonempty → C k ⊆ U := by
        intro k hkU z hzk
        rcases hcover (mem_iUnion.mpr ⟨k, hzk⟩) with hzU | hzV
        · exact hzU
        · exfalso
          rcases (hC k).2 U V hU hV ((subset_iUnion C k).trans hcover) hkU ⟨z, hzk, hzV⟩ with
            ⟨w, hwk, hwUV⟩
          exact hdisj ⟨w, mem_iUnion.mpr ⟨k, hwk⟩, hwUV⟩
      have hstep : ∀ a b, adj a b → (C a ∩ U).Nonempty → (C b ∩ U).Nonempty := by
        intro a b hab haU
        by_contra hbU
        have ha_sub : C a ⊆ U := hsub a haU
        have hb_sub : C b ⊆ V := by
          intro z hzb
          rcases hcover (mem_iUnion.mpr ⟨b, hzb⟩) with hzU | hzV
          · exfalso
            exact hbU ⟨z, hzb, hzU⟩
          · exact hzV
        rcases hab with ⟨z, hzcl, hzb⟩ | ⟨z, hza, hzcl⟩
        · rcases mem_closure_iff.mp hzcl V hV (hb_sub hzb) with ⟨w, hwV, hwa⟩
          exact hdisj ⟨w, mem_iUnion.mpr ⟨a, hwa⟩, ha_sub hwa, hwV⟩
        · rcases mem_closure_iff.mp hzcl U hU (ha_sub hza) with ⟨w, hwU, hwb⟩
          exact hbU ⟨w, hwb, hwU⟩
      have hreach : ∀ a b, Relation.ReflTransGen adj a b → (C a ∩ U).Nonempty → (C b ∩ U).Nonempty := by
        intro a b hrt
        induction hrt with
        | refl => exact id
        | tail _ hab ih => exact fun haU => hstep _ _ hab (ih haU)
      rcases mem_iUnion.mp hxS with ⟨i, hxi⟩
      rcases mem_iUnion.mp hyS with ⟨j, hyj⟩
      have hjU : (C j ∩ U).Nonempty := hreach i j (hgraph i j) ⟨x, hxi, hxU⟩
      rcases (hC j).2 U V hU hV ((subset_iUnion C j).trans hcover) hjU ⟨y, hyj, hyV⟩ with
        ⟨w, hwj, hwUV⟩
      exact hdisj ⟨w, mem_iUnion.mpr ⟨j, hwj⟩, hwUV⟩
