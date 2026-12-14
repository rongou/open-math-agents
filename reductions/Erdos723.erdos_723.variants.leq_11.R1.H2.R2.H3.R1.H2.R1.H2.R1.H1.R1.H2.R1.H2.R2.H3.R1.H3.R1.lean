import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
import Mathlib

/-! The two three-star blocks and the five earlier double-star blocks are present. Classify the residual block through the two anchor stars, then rule out its seven possible replacement catalogs. -/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1
private def stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
private def rows : Finset (Finset (Fin 16)) := (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) =>
    ∀ s ∈ stars, (r ∩ s).card ≤ 1
private def V : Finset (Finset (Fin 16)) := stars ∪ rows
private def seed : Finset (Finset Nat) := {{34,132,1808,10305,53256},
    {17,72,6432,17026,41988},
    {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816},
    {15,1088,6432,8320,16400,33280},
    {240,513,2056,4098,16640,41988},
    {240,257,516,3072,8194,53256},
    {20,264,5120,10305,17026,32800}}

private def mask (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, 2 ^ i.val

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem mask_injective : Function.Injective mask := by
  let f : Fin 16 ↪ Nat := ⟨Fin.val, Fin.val_injective⟩
  intro x y eq
  apply Finset.map_injective f
  apply Finset.geomSum_injective (n := 2) (by decide)
  simpa [f,mask] using eq

private def codes (k : Finset ↥V) := k.image (fun v => mask v.val)

private def ValidPairs (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V) :=
  ∀ x y : ↥V, x ≠ y →
    (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
    (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)

private def A : Finset (Fin 16) := {0,6,11,13}
private def B : Finset (Fin 16) := {1,7,9,14}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem options {v : ↥V} (hit : 8 ∈ v.val)
    (da : Disjoint v.val A) (db : Disjoint v.val B) :
    v.val = {8,2} ∨ v.val = {8,3} ∨ v.val = {8,15} := by
  rcases Finset.mem_union.mp v.property with hs | hr
  · have rule : ∀ s ∈ stars, 8 ∈ s → Disjoint s A → Disjoint s B → False := by
      intro s hs
      simp only [stars, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    exact (rule _ hs hit da db).elim
  · obtain ⟨hc,legal⟩ := Finset.mem_filter.mp hr
    obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hc).2
    have shape : ∃ t : Fin 16, t ≠ 8 ∧ v.val = {8,t} := by
      rw [eq, Finset.mem_insert, Finset.mem_singleton] at hit
      rcases hit with rfl|rfl
      · exact ⟨j,Ne.symm ne,eq⟩
      · exact ⟨i,ne,eq.trans (Finset.pair_comm ..)⟩
    obtain ⟨t,ne,shape⟩ := shape
    rw [shape] at da db legal ⊢
    have rule : ∀ t : Fin 16, t ≠ 8 → Disjoint {8,t} A → Disjoint {8,t} B →
        ((({8,t} : Finset _) ∩ {4,8,9,10}).card ≤ 1) →
        ((({8,t} : Finset _) ∩ {5,8,11,12}).card ≤ 1) →
        t = 2 ∨ t = 3 ∨ t = 15 := by decide +kernel
    rcases rule t ne da db (legal _ (by decide +kernel)) (legal _ (by decide +kernel)) with rfl|rfl|rfl <;> simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem saturates {P K} (pairs : ValidPairs P K) {p} (hp : p ∈ P)
    (weight : (K p).card + ((K p).filter fun x => x.val ∈ stars).card = 8) :
    (K p).biUnion Subtype.val = Finset.univ := by
  have sc : ∀ s ∈ stars, s.card = 4  := by
    intro s hs
    simp only [stars, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have sizes (v : ↥V) : v.val.card = 2 + (if v.val ∈ stars then 2 else 0) := by
    split_ifs with h
    · exact sc _ h
    · have hr := (Finset.mem_union.mp v.property).resolve_left h
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hr).1).2
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion (fun a ha b hb ne => (pairs a b ne).2 p hp ha hb)]
  simp_rw [sizes]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, smul_eq_mul, Fintype.card_fin]
  omega

/- The unique block through the two anchor stars uses one of three rows at 8. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem anchor_rows {P K} (pairs : ValidPairs P K)
    (weight : ∀ p ∈ P, (K p).card + ((K p).filter fun x => x.val ∈ stars).card = 8) :
    ∃ p ∈ P, 10305 ∈ codes (K p) ∧ 17026 ∈ codes (K p) ∧
      (260 ∈ codes (K p) ∨ 264 ∈ codes (K p) ∨ 33024 ∈ codes (K p)) := by
  let a : ↥V := ⟨A, Finset.mem_union_left _ (by decide +kernel : A ∈ stars)⟩
  let b : ↥V := ⟨B, Finset.mem_union_left _ (by decide +kernel : B ∈ stars)⟩
  have ne : a ≠ b := fun h => (by decide : A ≠ B) (congrArg Subtype.val h)
  obtain ⟨p,⟨hp,ha,hb⟩,_⟩ := (pairs a b ne).1.mp (by decide +kernel : Disjoint A B)
  have all := saturates pairs hp (weight p hp)
  obtain ⟨v,hv,hit⟩ := Finset.mem_biUnion.mp
    (show (8 : Fin 16) ∈ (K p).biUnion Subtype.val by rw [all]; exact Finset.mem_univ _)
  have va : v ≠ a := fun h => (by decide : (8 : Fin 16) ∉ A) (by simpa only [h] using hit)
  have vb : v ≠ b := fun h => (by decide : (8 : Fin 16) ∉ B) (by simpa only [h] using hit)
  have mem (z : ↥V) (hz : z ∈ K p) : mask z.val ∈ codes (K p) := Finset.mem_image_of_mem _ hz
  refine ⟨p,hp,?_,?_,?_⟩
  · exact (by decide +kernel : mask A = 10305) ▸ mem a ha
  · exact (by decide +kernel : mask B = 17026) ▸ mem b hb
  · have m := mem v hv
    rcases options hit ((pairs v a va).2 p hp hv ha) ((pairs v b vb).2 p hp hv hb) with h|h|h
    · exact Or.inl (by simpa only [h,show mask {8,2} = 260 by decide +kernel] using m)
    · exact Or.inr (Or.inl (by simpa only [h,show mask {8,3} = 264 by decide +kernel] using m))
    · exact Or.inr (Or.inr (by simpa only [h,show mask {8,15} = 33024 by decide +kernel] using m))

private def supportRemainder (fixed : Finset (Finset (Fin 16))) := (fixed.biUnion id)ᶜ

private def completionPool (fixed : Finset (Finset (Fin 16))) := (supportRemainder fixed).powerset.filter fun s =>
  s ∈ stars ∨ (s.card = 2 ∧ (stars.filter fun t => 1 < (s ∩ t).card) = ∅)

private def completions (candidates : Finset (Finset (Fin 16))) :
    Nat → Finset (Fin 16) → Finset (Finset (Finset (Fin 16)))
  | 0, _ => {∅}
  | n+1, remaining =>
    if h : remaining.Nonempty then
      (candidates.filter fun t => remaining.min' h ∈ t ∧ t ⊆ remaining).biUnion fun t =>
        (completions candidates n (remaining \ t)).image (insert t)
    else {∅}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem enumerates {pool a : Finset (Finset (Fin 16))} (sub : a ⊆ pool)
    (nonempty : ∀ s ∈ a, s.Nonempty)
    (dist : ∀ s ∈ a, ∀ t ∈ a, s ≠ t → Disjoint s t) (n : Nat) (bound : a.card ≤ n) :
    a ∈ completions pool n (a.biUnion id) := by
  induction n generalizing a with
  | zero =>
    have eq : a = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [eq,completions]
  | succ n ih =>
    by_cases h : (a.biUnion id).Nonempty
    · simp only [completions,dif_pos h,Finset.mem_biUnion]
      obtain ⟨t,ht,hit⟩ := Finset.mem_biUnion.mp (Finset.min'_mem _ h)
      refine ⟨t,Finset.mem_filter.mpr ⟨sub ht,hit,fun i hi =>
        Finset.mem_biUnion.mpr ⟨t,ht,hi⟩⟩,Finset.mem_image.mpr ⟨a.erase t,?_,Finset.insert_erase ht⟩⟩
      have eq : (a.erase t).biUnion id = a.biUnion id \ t := by
        ext i
        simp only [Finset.mem_biUnion,Finset.mem_sdiff,Finset.mem_erase,id_eq]
        constructor
        · rintro ⟨s,⟨ne,hs⟩,hi⟩
          exact ⟨⟨s,hs,hi⟩,Finset.disjoint_left.mp (dist s hs t ht ne) hi⟩
        · rintro ⟨⟨s,hs,hi⟩,out⟩
          exact ⟨s,⟨fun e => out (e ▸ hi),hs⟩,hi⟩
      rw [← eq]
      apply ih (fun s hs => sub (Finset.mem_erase.mp hs).2)
        (fun s hs => nonempty s (Finset.mem_erase.mp hs).2)
        (fun s hs t ht => dist s (Finset.mem_erase.mp hs).2 t (Finset.mem_erase.mp ht).2)
      rw [Finset.card_erase_of_mem ht]
      omega
    · have eq : a = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨i,hi⟩ := nonempty s hs
        exact h ⟨i,Finset.mem_biUnion.mpr ⟨s,hs,hi⟩⟩
      simp [eq,completions]

private def blockDomain (base : Finset (Finset (Fin 16))) : Finset (Finset Nat) :=
  (completions (completionPool base) (completionPool base).card (supportRemainder base)).image
    fun r => (base ∪ r).image mask

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem mem_blockDomain {P K} (pairs : ValidPairs P K) {p} (hp : p ∈ P)
    (w : (K p).card + ((K p).filter fun x => x.val ∈ stars).card = 8)
    (base : Finset (Finset (Fin 16)))
    (hits : ∀ s ∈ base, mask s ∈ codes (K p)) :
    codes (K p) ∈ blockDomain base := by
  classical
  let F := (K p).image Subtype.val
  have incl : base ⊆ F := by
    intro s hs
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp (hits s hs)
    exact Finset.mem_image.mpr ⟨v,hv,mask_injective eq⟩
  let R := F \ base
  have sub : R ⊆ completionPool base := by
    intro s hs
    obtain ⟨sf,ns⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp sf
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro i hi
      apply Finset.mem_compl.mpr
      intro bad
      obtain ⟨t,ht,hit⟩ := Finset.mem_biUnion.mp bad
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (incl ht)
      exact Finset.disjoint_left.mp ((pairs v u (fun e => ns (e ▸ ht))).2 p hp hv hu) hi hit
    · rcases Finset.mem_union.mp v.property with h|h
      · exact Or.inl h
      · obtain ⟨a,b⟩ := Finset.mem_filter.mp h
        refine Or.inr ⟨(Finset.mem_powersetCard.mp a).2,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
        intro t ht
        obtain ⟨ht,bad⟩ := Finset.mem_filter.mp ht
        exact (Nat.not_lt_of_ge (b t ht)) bad
  have distinct : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t := by
    intro s hs t ht ne
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hs).1
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp ht).1
    exact (pairs v u (fun e => ne (congrArg Subtype.val e))).2 p hp hv hu
  have cover : supportRemainder base ⊆ R.biUnion id := by
    intro i hi
    obtain ⟨v,hv,hit⟩ := Finset.mem_biUnion.mp
      (show i ∈ (K p).biUnion Subtype.val by rw [saturates pairs hp w]; exact Finset.mem_univ _)
    apply Finset.mem_biUnion.mpr
    exact ⟨v.val,Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hv,
      fun h => Finset.mem_compl.mp hi (Finset.mem_biUnion.mpr ⟨v.val,h,hit⟩)⟩,hit⟩
  have eq : codes (K p) = (base ∪ R).image mask := by
    have e : base ∪ R = F := by dsimp [R]; grind
    rw [e]
    simp [codes,F,Finset.image_image, Function.comp_def]
  rw [eq]
  have unionEq : R.biUnion id = supportRemainder base := by
    apply Finset.Subset.antisymm _ cover
    intro i hi
    obtain ⟨s,hs,hit⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp (sub hs)).1 hit
  have neR : ∀ s ∈ R, s.Nonempty := by
    intro s hs
    rcases (Finset.mem_filter.mp (sub hs)).2 with h|h
    · have ne : ∅ ∉ stars := by decide +kernel
      exact Finset.nonempty_iff_ne_empty.mpr (fun e => ne (e ▸ h))
    · exact Finset.card_pos.mp (by omega)
  have cert := enumerates sub neR distinct (completionPool base).card (Finset.card_le_card sub)
  rw [unionEq] at cert
  exact Finset.mem_image_of_mem _ cert

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem code_inter {P K} (pairs : ValidPairs P K) {p q}
    (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) :
    (codes (K p) ∩ codes (K q)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra diff
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hi).1
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hj).1
  have back {v : ↥V} (h : mask v.val ∈ codes (K q)) : v ∈ K q := by
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp h
    exact (show u = v from Subtype.ext (mask_injective e)) ▸ hu
  have xy : x ≠ y := fun e => diff (congrArg (fun v : ↥V => mask v.val) e)
  have uniq := (pairs x y xy).1.mp ((pairs x y xy).2 p hp hx hy)
  exact ne (uniq.unique ⟨hp,hx,hy⟩ ⟨hq,back (Finset.mem_inter.mp hi).2,
    back (Finset.mem_inter.mp hj).2⟩)

private def doubleSeed : Fin 6 → Finset Nat :=
  ![{15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816},
    {15,1088,6432,8320,16400,33280},
    {240,513,2056,4098,16640,41988},
    {240,257,516,3072,8194,53256},
    {20,264,5120,10305,17026,32800}]

private def anchorBase : Finset (Finset (Fin 16)) := {{0,6,11,13},{1,7,9,14}}
private def earlier := seed.erase (doubleSeed 5)

private def lastReplacements : Finset (Finset Nat) := {
  {5120,10305,17026,36,264,32784}, {33024,10305,17026,36,1032,4112},
  {32800,10305,17026,5120,260,24}, {5120,10305,17026,260,40,32784},
  {32800,10305,17026,260,1032,4112}, {1056,10305,17026,33024,4100,24},
  {1056,10305,17026,4100,264,32784}}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem last_catalog :
    ((blockDomain anchorBase).filter (fun b => b ≠ doubleSeed 5 ∧
      ∀ t ∈ earlier, (b ∩ t).card ≤ 1)) = lastReplacements := by
  unfold blockDomain
  rw [show supportRemainder anchorBase = {2,3,4,5,8,10,12,15} by decide +kernel,
      show completionPool anchorBase = {{2,4},{2,5},{2,8},{2,12},{3,4},{3,5},{3,8},{3,10},{4,12},{4,15},{5,10},{5,15},{8,15},{10,12}} by decide +kernel]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem last_replacement_required {P K} (pairs : ValidPairs P K)
    (weight : ∀ p ∈ P, (K p).card + ((K p).filter fun x => x.val ∈ stars).card = 8)
    (earlierRealized : ∀ t ∈ seed.erase (doubleSeed 5), ∃ q ∈ P, codes (K q) = t)
    (absent : ¬ ∃ p ∈ P, codes (K p) = doubleSeed 5) :
    ∃ p ∈ P, codes (K p) ∈ lastReplacements := by
  obtain ⟨p,hp,ha,hb,_⟩ := anchor_rows pairs weight
  refine ⟨p,hp,last_catalog ▸ Finset.mem_filter.mpr ⟨?_,?_,?_⟩⟩
  · apply mem_blockDomain pairs hp (weight p hp)
    intro s hs
    simp only [anchorBase,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact (by decide +kernel : mask {0,6,11,13} = 10305) ▸ ha
    · exact (by decide +kernel : mask {1,7,9,14} = 17026) ▸ hb
  · exact fun eq => absent ⟨p,hp,eq⟩
  · intro t ht
    obtain ⟨q,hq,eq⟩ := earlierRealized t ht
    have different : p ≠ q := by
      rintro rfl
      have sep : ∀ z ∈ earlier, ¬ (10305 ∈ z ∧ 17026 ∈ z) := by decide +kernel
      exact sep t ht ⟨eq ▸ ha,eq ▸ hb⟩
    exact eq ▸ code_inter pairs hp hq different

private def Cover (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V) : Prop :=
  P.card = 95 ∧ (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
  (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧ ValidPairs P K
private def Realized (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V) (b : Finset Nat) : Prop :=
  ∃ p ∈ P, codes (K p) = b
private def Case (replacement : Finset Nat) : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V),
    Cover P K ∧ (∀ b ∈ insert replacement earlier, Realized P K b)

def H1 : Prop := Case {5120,10305,17026,36,264,32784} ∧ Case {33024,10305,17026,36,1032,4112}
def H2 : Prop := Case {32800,10305,17026,5120,260,24} ∧ Case {5120,10305,17026,260,40,32784}
def H3 : Prop := Case {32800,10305,17026,260,1032,4112} ∧ Case {1056,10305,17026,33024,4100,24}
def H4 : Prop := Case {1056,10305,17026,4100,264,32784}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H3 := by
  rintro ⟨h0,h1⟩ ⟨h2,h3⟩ ⟨h4,h5⟩ h6 ⟨P,K,cover,⟨ta,tb⟩,first,second,absent⟩
  have earlierCases : ∀ b ∈ earlier, Realized P K b := by
    intro b hb
    have hs : earlier = {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,513,2056,4098,16640,41988},{240,257,516,3072,8194,53256}} := by decide +kernel
    rw [hs] at hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ta
    · exact tb
    · exact first _ (by decide +kernel)
    · exact first _ (by decide +kernel)
    · exact first _ (by decide +kernel)
    · exact second _ (by decide +kernel)
    · exact second _ (by decide +kernel)
  obtain ⟨p,hp,branch⟩ := last_replacement_required cover.2.2.2 cover.2.2.1 earlierCases absent
  have close (b : Finset Nat) (hit : codes (K p) = b) (exclude : Case b) : False := by
    apply exclude
    refine ⟨P,K,cover,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|mem
    · exact ⟨p,hp,hit⟩
    · exact earlierCases x mem
  simp only [lastReplacements,Finset.mem_insert,Finset.mem_singleton] at branch
  rcases branch with h|h|h|h|h|h|h
  · exact close _ h h0
  · exact close _ h h1
  · exact close _ h h2
  · exact close _ h h3
  · exact close _ h h4
  · exact close _ h h5
  · exact close _ h h6

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1
