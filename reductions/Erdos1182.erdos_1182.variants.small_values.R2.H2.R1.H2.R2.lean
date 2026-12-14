import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1

/-! Exact penultimate graphs for the three Brandt–Brinkmann–Harmuth templates.
The classification concerns 21, 15 and 3 maximal avoiding graphs. The other
three steps close their possible extensions. The final-step argument is
specialized from the registered BBHFinite.covers induction. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2

open SimpleGraph

private theorem copy_of_map {n k m : ℕ} {G : SimpleGraph (Fin n)} {P : SimpleGraph (Fin k)}
    (hG : ∀ i j, G.Adj i j → m.testBit ((min i j).val*n+(max i j).val) = false)
    (f : Fin n ↪ Fin k) (hf : ∀ i j, i<j → m.testBit (i.val*n+j.val)=false → ¬P.Adj (f i) (f j)) :
    G ⊑ Pᶜ := by
  let hom : G →g Pᶜ :=
    { toFun := f
      map_rel' := by
        intro i j hij
        refine ⟨f.injective.ne hij.ne, ?_⟩
        rcases lt_or_gt_of_ne hij.ne with h | h
        · exact hf i j h (by simpa [min_eq_left h.le,max_eq_right h.le] using hG i j hij)
        · exact fun he => hf j i h (by simpa [min_eq_left h.le,max_eq_right h.le] using hG j i hij.symm) he.symm }
  exact ⟨hom.toCopy f.injective⟩

private theorem via_penultimate {n k : ℕ} (G : SimpleGraph (Fin n)) (L : List ℕ)
    (edge : ℕ → ℕ → ℕ → Prop)
    (classify : ∀ P : SimpleGraph (Fin k), Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) P →
      ¬G ⊑ Pᶜ → ∃ p ∈ L, ∃ e : Fin k ≃ Fin k, ∀ i j, P.Adj i j ↔ edge p (e i).val (e j).val)
    (finish : ∀ p ∈ L, ∀ s : Fin (2^k),
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin (k+1) =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin k, ¬S v.val ∧ ∀ u : Fin k, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    ∃ f : Fin n ↪ Fin (k+1), ∀ i j, G.Adj i j → ¬E (f i) (f j)) :
    ∀ H : SimpleGraph (Fin (k+1)), H.CliqueFree 3 → G ⊑ Hᶜ := by
  classical
  intro C hc
  let fam : Set (SimpleGraph (Fin (k+1))) := {D | D.CliqueFree 3}
  obtain ⟨H,hCH,hm⟩ := fam.toFinite.exists_le_maximal (show C ∈ fam from hc)
  by_contra miss
  have avoid : ¬G ⊑ Hᶜ := fun he => miss (he.mono_right (compl_le_compl hCH))
  obtain ⟨P,S,hP,noP,dom,mem,old⟩ := BBHFinite.saturated_parent G H hm avoid
  obtain ⟨p,hp,e,code⟩ := classify P hP noP
  obtain ⟨w,hw,enc⟩ := BBHFinite.mask_of_set (S.map e.toEmbedding)
  have mask (i : Fin k) : w.testBit (e i).val = true ↔ i∈S :=
    (enc (e i)).trans (Finset.mem_map' ..)
  let R (i j : Fin (k+1)) :=
    if i.val=0 then j.val≠0 ∧ w.testBit (j.val-1) = true else
      if j.val=0 then w.testBit (i.val-1) = true else
      edge p (i.val-1) (j.val-1) ∧ ¬(w.testBit (i.val-1) = true ∧ w.testBit (j.val-1) = true)
  let f := (finSuccEquiv k).trans (e.optionCongr.trans (finSuccEquiv k).symm)
  have f0 : f 0=0 := (finSuccEquiv k).injective (by simp [f])
  have fs (i : Fin k) : f i.succ = (e i).succ :=
    (finSuccEquiv k).injective (by simp [f])
  have lift (x y : Fin (k+1)) : H.Adj x y ↔ R (f x) (f y) := by
    revert y
    refine Fin.cases ?_ (fun i => ?_) x
    · intro y
      refine Fin.cases ?_ (fun j => ?_) y
      · simp [f0,R]
      · simpa [f0,fs,R,mask] using (mem j).symm
    · intro y
      refine Fin.cases ?_ (fun j => ?_) y
      · rw [H.adj_comm]
        simpa [f0,fs,R,mask] using (mem i).symm
      · simpa only [fs,R,Fin.val_succ,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,
          mask,←code] using old i j
  have back (x y : Fin (k+1)) : H.Adj (f.symm x) (f.symm y) ↔ R x y := by
    simpa using lift (f.symm x) (f.symm y)
  rcases finish p hp ⟨w,hw⟩ with ⟨v,none,unhit⟩ | ⟨x,y,ne,miss,empty⟩ | ⟨g,hit⟩
  · have nv : e.symm v∉S := fun hv => none (by simpa using (mask _).mpr hv)
    obtain ⟨i,hi,iv⟩ := dom (e.symm v) nv
    exact (unhit (e i) ((mask i).mpr hi) (by simpa using (code _ _).mp iv)).elim
  · change ∀ z, ¬(R x z ∧ R y z) at empty
    obtain ⟨z,xz,yz⟩ := BBHFinite.saturation_witness hm (f.symm.injective.ne ne)
      (fun a => miss ((back x y).mp a))
    exact (empty (f z) ⟨by simpa using (lift _ z).mp xz,by simpa using (lift _ z).mp yz⟩).elim
  · let h := g.trans f.symm.toEmbedding
    let hom : G →g Hᶜ :=
      { toFun := h
        map_rel' := fun {i j} a => ⟨h.injective.ne a.ne,
          fun adj => hit i j a ((back (g i) (g j)).mp adj)⟩ }
    exact (avoid ⟨hom.toCopy h.injective⟩).elim

def H1 : Prop :=
  ∀ t : Fin 3,
  let n := if t=0 then 9 else 10
  let N := 2*n-2
  let m := ([2251801971660822,618970019714747783169716278,72057645653176374] : List ℕ).getD t 0
  let L := ([[0xfe0000781b024c3c164d1e41010500,0xf80008d0894d21c21e01221163a960,0xf8001380a48c85c239008124239978,0xfe0004700e415431970d4e20241080,0xf8001c08d08a51582d008148429cf8,0x213504a81a81975021306508004021,0xfe0000d809c33039162d8e4040a100,0x22950c48918a15f07a00804040f0c0,0xf8000c60a48c85e00f00c124239958,0xf8001130864384a6325c0211896113,0xfe0006600cc2a84b0d255f00211200,0x614d8530164164c6d266c728000510,0x1f2193b0780fcd0cc298580c30000,0xfe0000780d8154499d0e8f00810600,0xf8001c80a88d05c20f0082282315f8,0xfe0000f00b412c439e0f0f01020840,0x8ea1c5984d834f0b0060142852a04,0x99e19b909c61d23e2088486182200,0xfc000f807c04e49cb8dc60012499b3,0x31c746e1c8dc7380180c0c000070de,0xff0003f81fc1fc3f8fe7f7ffe00000],[0x1613219570c23d09828633c808844428445a08,0x9a056606c244428c22514a45243c0186141121,0x1026c0193542ab0d45282965528b8020808400c,0xc0f2319864a06d0398f31f07a00202020e100,0x6660a6524b512c8698694cd33380408006121,0x25d01ad04bc0d730eb0e922b0ba050a100001,0x3099309660d38332401803482130660c084033,0x46194a2564640e115266142d14dc0303122121,0x1f80005c20d822c319258e29a001060971a0cf2,0x7f007f18f1833066466543d0f5826c000000,0x673098f049e0d9c9386c73831980408003300,0x9c7063b12664999b0db0f04209040871c1120,0xc19cc19c04c61318e4ce4db66d80000c08401e,0xc8c7c8c70e7039c63e1c1f80180c0c00001df8,0x1ff0000ff01fe07f83fc3fc7f9feffff0000000],[0xc229c119110c223403fc003412254a2900d080,0x102780187c2148488a90d11556a2002080105a8,0x1ff0000ff01fe07f83fc3fc7f9feffff0000000]] : List (List ℕ)).getD t []
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin N), Maximal (fun D : SimpleGraph (Fin N) => D.CliqueFree 3) P →
  (¬∃ f : Fin n ↪ Fin N, ∀ i j, i<j → m.testBit (i.val*n+j.val)=false → ¬P.Adj (f i) (f j)) →
  ∃ q∈L, ∃ e : Fin N ≃ Fin N, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true

def H2 : Prop :=
  let L : List ℕ := [0xfe0000781b024c3c164d1e41010500,0xf80008d0894d21c21e01221163a960,0xf8001380a48c85c239008124239978,0xfe0004700e415431970d4e20241080,0xf8001c08d08a51582d008148429cf8,0x213504a81a81975021306508004021,0xfe0000d809c33039162d8e4040a100,0x22950c48918a15f07a00804040f0c0,0xf8000c60a48c85e00f00c124239958,0xf8001130864384a6325c0211896113,0xfe0006600cc2a84b0d255f00211200,0x614d8530164164c6d266c728000510,0x1f2193b0780fcd0cc298580c30000,0xfe0000780d8154499d0e8f00810600,0xf8001c80a88d05c20f0082282315f8,0xfe0000f00b412c439e0f0f01020840,0x8ea1c5984d834f0b0060142852a04,0x99e19b909c61d23e2088486182200,0xfc000f807c04e49cb8dc60012499b3,0x31c746e1c8dc7380180c0c000070de,0xff0003f81fc1fc3f8fe7f7ffe00000]
  let G : SimpleGraph (Fin 9) :=
    { Adj := fun i j => i ≠ j ∧ (2251801971660822 : ℕ).testBit ((min i j).val*9+(max i j).val) = false
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let edge := fun p i j : ℕ => i≠j ∧ p.testBit (max i j*(max i j-1)/2+min i j)=true
  ∀ p ∈ L, ∀ s : Fin (2^16),
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin 17 =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin 16, ¬S v.val ∧ ∀ u : Fin 16, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, G.Adj i j → ¬E (f i) (f j)

def H3 : Prop :=
  let L : List ℕ := [0x1613219570c23d09828633c808844428445a08,0x9a056606c244428c22514a45243c0186141121,0x1026c0193542ab0d45282965528b8020808400c,0xc0f2319864a06d0398f31f07a00202020e100,0x6660a6524b512c8698694cd33380408006121,0x25d01ad04bc0d730eb0e922b0ba050a100001,0x3099309660d38332401803482130660c084033,0x46194a2564640e115266142d14dc0303122121,0x1f80005c20d822c319258e29a001060971a0cf2,0x7f007f18f1833066466543d0f5826c000000,0x673098f049e0d9c9386c73831980408003300,0x9c7063b12664999b0db0f04209040871c1120,0xc19cc19c04c61318e4ce4db66d80000c08401e,0xc8c7c8c70e7039c63e1c1f80180c0c00001df8,0x1ff0000ff01fe07f83fc3fc7f9feffff0000000]
  let G : SimpleGraph (Fin 10) :=
    { Adj := fun i j => i ≠ j ∧ (618970019714747783169716278 : ℕ).testBit ((min i j).val*10+(max i j).val) = false
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let edge := fun p i j : ℕ => i≠j ∧ p.testBit (max i j*(max i j-1)/2+min i j)=true
  ∀ p ∈ L, ∀ s : Fin (2^18),
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin 19 =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin 18, ¬S v.val ∧ ∀ u : Fin 18, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, G.Adj i j → ¬E (f i) (f j)

def H4 : Prop :=
  let L : List ℕ := [0xc229c119110c223403fc003412254a2900d080,0x102780187c2148488a90d11556a2002080105a8,0x1ff0000ff01fe07f83fc3fc7f9feffff0000000]
  let G : SimpleGraph (Fin 10) :=
    { Adj := fun i j => i ≠ j ∧ (72057645653176374 : ℕ).testBit ((min i j).val*10+(max i j).val) = false
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let edge := fun p i j : ℕ => i≠j ∧ p.testBit (max i j*(max i j-1)/2+min i j)=true
  ∀ p ∈ L, ∀ s : Fin (2^18),
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin 19 =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin 18, ¬S v.val ∧ ∀ u : Fin 18, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, G.Adj i j → ¬E (f i) (f j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1.H2 := by
  intro critical h2 h3 h4
  constructor
  · intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    subst m
    apply via_penultimate (n := 9) (k := 16) _ [0xfe0000781b024c3c164d1e41010500,0xf80008d0894d21c21e01221163a960,0xf8001380a48c85c239008124239978,0xfe0004700e415431970d4e20241080,0xf8001c08d08a51582d008148429cf8,0x213504a81a81975021306508004021,0xfe0000d809c33039162d8e4040a100,0x22950c48918a15f07a00804040f0c0,0xf8000c60a48c85e00f00c124239958,0xf8001130864384a6325c0211896113,0xfe0006600cc2a84b0d255f00211200,0x614d8530164164c6d266c728000510,0x1f2193b0780fcd0cc298580c30000,0xfe0000780d8154499d0e8f00810600,0xf8001c80a88d05c20f0082282315f8,0xfe0000f00b412c439e0f0f01020840,0x8ea1c5984d834f0b0060142852a04,0x99e19b909c61d23e2088486182200,0xfc000f807c04e49cb8dc60012499b3,0x31c746e1c8dc7380180c0c000070de,0xff0003f81fc1fc3f8fe7f7ffe00000] (fun p i j => i≠j ∧ p.testBit (max i j*(max i j-1)/2+min i j)=true) ?_ h2
    intro P hP no
    apply critical (0 : Fin 3) P hP
    rintro ⟨f,hf⟩
    exact no (copy_of_map (m := 2251801971660822) (fun _ _ h => h.2) f hf)
  · intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · apply via_penultimate (n := 10) (k := 18) _ [0x1613219570c23d09828633c808844428445a08,0x9a056606c244428c22514a45243c0186141121,0x1026c0193542ab0d45282965528b8020808400c,0xc0f2319864a06d0398f31f07a00202020e100,0x6660a6524b512c8698694cd33380408006121,0x25d01ad04bc0d730eb0e922b0ba050a100001,0x3099309660d38332401803482130660c084033,0x46194a2564640e115266142d14dc0303122121,0x1f80005c20d822c319258e29a001060971a0cf2,0x7f007f18f1833066466543d0f5826c000000,0x673098f049e0d9c9386c73831980408003300,0x9c7063b12664999b0db0f04209040871c1120,0xc19cc19c04c61318e4ce4db66d80000c08401e,0xc8c7c8c70e7039c63e1c1f80180c0c00001df8,0x1ff0000ff01fe07f83fc3fc7f9feffff0000000] (fun p i j => i≠j ∧ p.testBit (max i j*(max i j-1)/2+min i j)=true) ?_ h3
      intro P hP no
      apply critical (1 : Fin 3) P hP
      rintro ⟨f,hf⟩
      exact no (copy_of_map (m := 618970019714747783169716278) (fun _ _ h => h.2) f hf)
    · apply via_penultimate (n := 10) (k := 18) _ [0xc229c119110c223403fc003412254a2900d080,0x102780187c2148488a90d11556a2002080105a8,0x1ff0000ff01fe07f83fc3fc7f9feffff0000000] (fun p i j => i≠j ∧ p.testBit (max i j*(max i j-1)/2+min i j)=true) ?_ h4
      intro P hP no
      apply critical (2 : Fin 3) P hP
      rintro ⟨f,hf⟩
      exact no (copy_of_map (m := 72057645653176374) (fun _ _ h => h.2) f hf)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2
