import OMAStatements.S_mo_236969

/-!
# Convergence of the four-set interval-cover cost along exponential towers

Source: Gabriel Nivasch, MathOverflow 236969, convergence question.
Statement formalized by @shingokmg.
Acknowledgments: @csjune's public desk note of 2026-12-06 suggested a
shared-endpoint construction and a count by length bands. @para1lel's
note of 2026-12-11 discusses summable one-sided errors.

Here we prove two-sided summable control. The key to changing scales
is to count starting points without a long outgoing interval, do the
same after reflection, then join translated copies of an optimal cover.
All interval endpoints in the auxiliary arguments are zero-based and
half-open. No change to the original predicate is required.
-/

namespace Towers
def Covers (N : ℕ) (F : Finset (ℕ × ℕ)) : Prop :=
  ∀ x y : ℕ, x < y → y ≤ N →
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, ∃ d ∈ F, a.1 = x ∧ d.2 = y ∧ a.2 ≤ y ∧ x ≤ b.1 ∧ b.2 ≤ y ∧ x ≤ c.1 ∧ c.2 ≤ y ∧ x ≤ d.1 ∧ b.1 ≤ a.2 ∧ c.1 ≤ b.2 ∧ d.1 ≤ c.2
def bad (N B : ℕ) (F : Finset (ℕ × ℕ)) :=
  (Finset.range N).filter fun x => ¬ ∃ a ∈ F, a.1 = x ∧ B < a.2 - a.1
def long (B : ℕ) (F : Finset (ℕ × ℕ)) := F.filter fun a => B < a.2 - a.1
end Towers

namespace Towers
open OMA.S_mo_236969
noncomputable def g (N : ℕ) : ℝ := (minCoverSize N : ℝ) / N
theorem g_nonneg (N : ℕ) : 0 ≤ g N := by unfold g; positivity
end Towers

open OMA.S_mo_236969 Finset
namespace Towers
def Proper (N : ℕ) (F : Finset (ℕ × ℕ)) := ∀ a ∈ F, a.1 < a.2 ∧ a.2 ≤ N

private def hullP {N : ℕ} (s : Finset (Fin N)) : ℕ × ℕ :=
  if h : s.Nonempty then ((s.min' h).val, (s.max' h).val + 1) else (0,1)

private theorem extendPiece (P : Finset (ℕ × ℕ)) (x y z : ℕ)
    (hc : ∀ i, x ≤ i → i < y → ∃ a ∈ P, a.1 ≤ i ∧ i < a.2)
    (hx : x ≤ z) (hy : z ≤ y) (hlt : x < y) :
    ∃ a ∈ P, a.1 ≤ z ∧ (z < y → z < a.2) ∧ (z = y → y ≤ a.2) := by
  rcases hy.eq_or_lt with h|h
  · subst z
    obtain ⟨a,ha,h1,h2⟩ := hc (y-1) (by omega) (by omega)
    exact ⟨a,ha,by omega,by omega,by omega⟩
  · obtain ⟨a,ha,h1,h2⟩ := hc z hx h
    exact ⟨a,ha,h1,by omega,by omega⟩

set_option maxHeartbeats 1200000 in
theorem optimal (N : ℕ) (hn : 0 < N) :
    ∃ F : Finset (ℕ × ℕ), Covers N F ∧ Proper N F ∧ F.card ≤ minCoverSize N := by
  classical
  have hx : {k | ∃ family : Finset (Finset (Fin N)), family.card = k ∧ CoversIntervals family}.Nonempty := by
    refine ⟨_,univ,rfl,?_⟩
    exact fun a b _ => ⟨{Icc a b}, subset_univ _,by simp,by simp⟩
  obtain ⟨S, hs, hc⟩ : ∃ S : Finset (Finset (Fin N)), S.card = minCoverSize N ∧ CoversIntervals S :=
    Nat.sInf_mem hx
  refine ⟨S.image hullP,?_,?_,card_image_le.trans hs.le⟩
  · intro x y hxy hy
    let l : Fin N := ⟨x, by omega⟩
    let r : Fin N := ⟨y-1, by omega⟩
    obtain ⟨pieces, hsub, hsize, he⟩ := hc l r (by change x ≤ y-1; omega)
    let P := (pieces.filter (fun s => s.Nonempty)).image hullP
    have sub : P ⊆ S.image hullP := Finset.image_mono hullP ((filter_subset _ _).trans hsub)
    have size : P.card ≤ 4 := card_image_le.trans ((card_filter_le _ _).trans hsize)
    have inside : ∀ s ∈ pieces, ∀ i ∈ s, x ≤ i.val ∧ i.val < y := by
      intro s hs' i hi
      have h : i ∈ Icc l r := he ▸ (show i ∈ pieces.biUnion id from mem_biUnion.mpr ⟨s,hs',hi⟩)
      have h' := mem_Icc.mp h
      change x ≤ i.val ∧ i.val ≤ y-1 at h'
      omega
    have bounds : ∀ a ∈ P, x ≤ a.1 ∧ a.2 ≤ y := by
      intro a ha
      obtain ⟨s,hs',rfl⟩ := mem_image.mp ha
      obtain ⟨ht,hne⟩ := mem_filter.mp hs'
      rw [hullP, dif_pos hne]
      exact ⟨(inside s ht _ (min'_mem s hne)).1, (inside s ht _ (max'_mem s hne)).2⟩
    have every : ∀ i, x ≤ i → i < y → ∃ a ∈ P, a.1 ≤ i ∧ i < a.2 := by
      intro i hi hiy
      let j : Fin N := ⟨i,by omega⟩
      have hj : j ∈ pieces.biUnion id := by
        rw [he]; exact mem_Icc.mpr ⟨hi,show i ≤ y-1 by omega⟩
      obtain ⟨s,hs',hj'⟩ := mem_biUnion.mp hj
      change j ∈ s at hj'
      have hne : s.Nonempty := ⟨j,hj'⟩
      refine ⟨_,mem_image_of_mem hullP (mem_filter.mpr ⟨hs',hne⟩),?_⟩
      rw [hullP,dif_pos hne]
      exact ⟨Fin.le_def.mp (min'_le s j hj'), Nat.lt_succ_of_le (Fin.le_def.mp (le_max' s j hj'))⟩
    obtain ⟨a,ha,ax,xa⟩ := every x le_rfl hxy
    obtain ⟨a1,a2⟩ := bounds a ha
    obtain ⟨b,hb,ab,bb,bb'⟩ := extendPiece P x y a.2 every xa.le a2 hxy
    obtain ⟨b1,b2⟩ := bounds b hb
    obtain ⟨c,hc',bc,cc,cc'⟩ := extendPiece P x y b.2 every (by omega) b2 hxy
    obtain ⟨c1,c2⟩ := bounds c hc'
    obtain ⟨d,hd,cd,dd,dd'⟩ := extendPiece P x y c.2 every (by omega) c2 hxy
    obtain ⟨d1,d2⟩ := bounds d hd
    refine ⟨a,sub ha,b,sub hb,c,sub hc',d,sub hd,by omega,?_,a2,b1,b2,c1,c2,d1,ab,bc,cd⟩
    by_contra hne
    obtain ⟨e,he',_,ee⟩ := every d.2 (by omega) (by omega)
    have sub5 : {a,b,c,d,e} ⊆ P := by simpa [insert_subset_iff] using And.intro ha ⟨hb,hc',hd,he'⟩
    have h5 : ({a,b,c,d,e} : Finset _).card = 5 := by
      have na : a ∉ ({b,c,d,e} : Finset _) := by simp only [mem_insert,mem_singleton]; rintro (rfl|rfl|rfl|rfl) <;> omega
      have nb : b ∉ ({c,d,e} : Finset _) := by simp only [mem_insert,mem_singleton]; rintro (rfl|rfl|rfl) <;> omega
      have nc : c ∉ ({d,e} : Finset _) := by simp only [mem_insert,mem_singleton]; rintro (rfl|rfl) <;> omega
      have nd : d ∉ ({e} : Finset _) := by simp only [mem_singleton]; rintro rfl; omega
      rw [card_insert_of_notMem na,card_insert_of_notMem nb,card_insert_of_notMem nc,card_insert_of_notMem nd,card_singleton]
    have := card_le_card sub5
    omega
  · intro a ha
    obtain ⟨s,_,rfl⟩ := mem_image.mp ha
    rw [hullP]
    split
    · rename_i h
      exact ⟨Nat.lt_succ_of_le (Fin.le_def.mp (min'_le s _ (max'_mem s h))),(s.max' h).isLt⟩
    · exact ⟨by decide,hn⟩

theorem fromCover {N : ℕ} {F : Finset (ℕ × ℕ)} (h : Covers N F) : minCoverSize N ≤ F.card := by
  let f := fun a : ℕ × ℕ => (univ : Finset (Fin N)).filter fun i => a.1 ≤ i.val ∧ i.val < a.2
  suffices CoversIntervals (F.image f) from
    (Nat.sInf_le (show (F.image f).card ∈ {k | ∃ s : Finset (Finset (Fin N)), s.card = k ∧ CoversIntervals s} from ⟨_,rfl,this⟩)).trans card_image_le
  intro x y hxy
  obtain ⟨a,ha,b,hb,c,hc,d,hd,e1,e2,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ :=
    h x.val (y.val+1) (Nat.lt_succ_of_le hxy) y.isLt
  refine ⟨{f a,f b,f c,f d},?_,?_,?_⟩
  · simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_image_of_mem f ha,mem_image_of_mem f hb,mem_image_of_mem f hc,mem_image_of_mem f hd⟩
  · exact card_le_four
  · ext i
    simp only [mem_biUnion,mem_insert,mem_singleton,id_eq,mem_Icc,Fin.le_def]
    simp [f]; omega
end Towers

open OMA.S_mo_236969
namespace Towers
open Finset

/-!
For the upper bound we implement the construction suggested by @csjune on the
problem desk. Use one common collection of length-B intervals for both ends.
Between these ends, overlap two intervals of the same dyadic block count.
For short queries, use copies of an optimal length-L family or the two sides
of a boundary. Half-open intervals simplify the endpoint arithmetic.
-/

private def uClip (N : ℕ) (s : Finset ℕ) : Finset (Fin N) :=
  univ.filter fun x => x.val ∈ s

private theorem uPass (N : ℕ) (F : Finset (Finset ℕ))
    (h : ∀ a b : ℕ, a < b → b ≤ N → ∃ p : Finset (Finset ℕ),
      p ⊆ F ∧ p.card ≤ 4 ∧ p.biUnion id = Ico a b) :
    minCoverSize N ≤ F.card := by
  let G := F.image (uClip N)
  have hc : CoversIntervals G := by
    intro a b hab
    obtain ⟨p, hp, hcard, heq⟩ := h a.val (b.val + 1)
      (Nat.lt_succ_of_le hab) b.isLt
    refine ⟨p.image (uClip N), image_mono _ hp, card_image_le.trans hcard, ?_⟩
    ext x
    have hm := Finset.ext_iff.mp heq x.val
    simp only [mem_biUnion, id_eq, mem_Ico] at hm
    simp only [mem_biUnion, id_eq, mem_image, mem_Icc, Fin.le_def]
    constructor
    · rintro ⟨s, ⟨t, ht, rfl⟩, hs⟩
      have := hm.mp ⟨t, ht, (mem_filter.mp hs).2⟩
      omega
    · intro hx
      obtain ⟨t, ht, hxt⟩ := hm.mpr (by omega)
      exact ⟨_, ⟨t, ht, rfl⟩, mem_filter.mpr ⟨mem_univ _, hxt⟩⟩
  exact le_trans (Nat.sInf_le (s := {k | ∃ family : Finset (Finset (Fin N)),
    family.card = k ∧ CoversIntervals family}) ⟨G, rfl, hc⟩) card_image_le

private theorem uOptimal (L : ℕ) :
    ∃ G : Finset (Finset (Fin L)), G.card = minCoverSize L ∧ CoversIntervals G := by
  refine Nat.sInf_mem (s := {k | ∃ G : Finset (Finset (Fin L)), G.card = k ∧ CoversIntervals G}) ?_
  refine ⟨_, univ, rfl, ?_⟩
  intro a b _
  exact ⟨{Icc a b}, subset_univ _, by simp, by simp⟩

private def uMove {L : ℕ} (r : ℕ) (s : Finset (Fin L)) : Finset ℕ :=
  s.image fun x => r + x.val

private theorem uLocal {L : ℕ} {G : Finset (Finset (Fin L))} (hG : CoversIntervals G)
    (r a b : ℕ) (hr : r ≤ a) (hab : a < b) (hb : b ≤ r + L) :
    ∃ p : Finset (Finset ℕ), p ⊆ G.image (uMove r) ∧
      p.card ≤ 4 ∧ p.biUnion id = Ico a b := by
  let u : Fin L := ⟨a - r, by omega⟩
  let v : Fin L := ⟨b - 1 - r, by omega⟩
  obtain ⟨p, hp, hc, he⟩ := hG u v (by simp [Fin.le_def, u, v]; omega)
  refine ⟨p.image (uMove r), image_mono _ hp, card_image_le.trans hc, ?_⟩
  ext x
  simp only [mem_biUnion, id_eq, mem_image, mem_Ico]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, hs⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    have h : y ∈ Icc u v := he ▸ (mem_biUnion.mpr ⟨t, ht, hy⟩ : y ∈ p.biUnion id)
    simp only [mem_Icc, Fin.le_def, u, v] at h
    omega
  · intro hx
    let y : Fin L := ⟨x - r, by omega⟩
    have h : y ∈ p.biUnion id := by
      rw [he, mem_Icc]
      simp only [Fin.le_def, u, v, y]
      omega
    obtain ⟨t, ht, hy⟩ := mem_biUnion.mp h
    exact ⟨_, ⟨t, ht, rfl⟩, mem_image.mpr ⟨y, hy, by dsimp [y]; omega⟩⟩

private def uFits (F : Finset (Finset ℕ)) (a b : ℕ) : Prop :=
  ∃ p : Finset (Finset ℕ), p ⊆ F ∧ p.card ≤ 4 ∧ p.biUnion id = Ico a b

private theorem uTwo {F : Finset (Finset ℕ)} {a b c d : ℕ}
    (h₁ : Ico a b ∈ F) (h₂ : Ico c d ∈ F) (hac : a ≤ c) (hcb : c ≤ b)
    (hbd : b ≤ d) : uFits F a d := by
  refine ⟨{Ico a b, Ico c d}, ?_, ?_, ?_⟩
  · simp [insert_subset_iff, h₁, h₂]
  · exact (card_insert_le _ _).trans (by simp)
  · ext x
    simp only [biUnion_insert, singleton_biUnion, id_eq, mem_union, mem_Ico]
    omega

private theorem uFour {F : Finset (Finset ℕ)} {a b c d e f g h : ℕ}
    (h₁ : Ico a b ∈ F) (h₂ : Ico c d ∈ F) (h₃ : Ico e f ∈ F) (h₄ : Ico g h ∈ F)
    (hcb : c ≤ b) (hed : e ≤ d) (hgf : g ≤ f) (hac : a ≤ c) (hce : c ≤ e)
    (hag : a ≤ g) (hbh : b ≤ h) (hdf : d ≤ f) (hfh : f ≤ h) : uFits F a h := by
  refine ⟨{Ico a b, Ico c d, Ico e f, Ico g h}, ?_, ?_, ?_⟩
  · simp [insert_subset_iff, h₁, h₂, h₃, h₄]
  · refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact (card_insert_le _ _).trans (by simp)
  · ext x
    simp only [biUnion_insert, singleton_biUnion, id_eq, mem_union, mem_Ico]
    omega

private theorem uFar {F : Finset (Finset ℕ)} {N B Q n a b : ℕ}
    (hQ : N ≤ Q * B) (hn : Q ≤ 2^n) (hB : 1 ≤ B) (hab : a + B ≤ b) (hb : b ≤ N)
    (hEnds : ∀ x, x < N → Ico x (x+B) ∈ F)
    (hMid : ∀ i j, i < Q → j ≤ n → Ico (i*B) ((i+2^j)*B) ∈ F) : uFits F a b := by
  have h₁ := hEnds a (by omega)
  have h₂ : Ico (b-B) b ∈ F := by
    simpa only [Nat.sub_add_cancel (show B ≤ b by omega)] using hEnds (b-B) (by omega)
  by_cases ho : b - B ≤ a + B
  · exact uTwo h₁ h₂ (by omega) ho hab
  let p := a / B + 1
  let q := b / B
  have hp₁ : a < p * B := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hB
  have hp₂ : p * B ≤ a + B := by
    dsimp [p]
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hq₁ : q * B ≤ b := Nat.div_mul_le_self _ _
  have hq₂ : b < q * B + B := by
    simpa only [Nat.add_mul, one_mul, mul_comm B, q] using Nat.lt_mul_div_succ b hB
  clear_value p q
  have hqQ : q ≤ Q := le_of_mul_le_mul_right (hq₁.trans (hb.trans hQ)) hB
  have hpq : p < q := lt_of_mul_lt_mul_right (by omega : p*B < q*B) (Nat.zero_le _)
  let j := Nat.log 2 (q - p)
  have hj : j ≤ n := by
    apply Nat.le_of_lt_succ
    exact Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  have hd : 2^j ≤ q-p := Nat.pow_log_le_self _ (by omega)
  have hd' : q-p < 2^j * 2 := by
    simpa only [j, pow_succ] using Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (q-p)
  have hd₀ : 0 < 2^j := by positivity
  have hr := hMid (q-2^j) j (by omega) hj
  rw [Nat.sub_add_cancel (show 2^j ≤ q by omega)] at hr
  exact uFour h₁ (hMid p j (by omega) hj) hr h₂ hp₂
    (Nat.mul_le_mul_right B (by omega)) (by omega) hp₁.le
    (Nat.mul_le_mul_right B (by omega)) (by omega) hab
    (Nat.mul_le_mul_right B (by omega)) hq₁

private theorem uNear {F : Finset (Finset ℕ)} {M B L a b : ℕ}
    {G : Finset (Finset (Fin L))} (hG : CoversIntervals G)
    (hB : 1 ≤ B) (hBL : B ≤ L) (hab : a < b) (hs : b < a+B) (hb : b ≤ M*L)
    (hl : ∀ i j, i < M → j < B → Ico (i*L-j) (i*L) ∈ F)
    (hr : ∀ i j, i < M → j < B → Ico (i*L) (i*L+j) ∈ F)
    (hu : ∀ i, i < M → G.image (uMove (i*L)) ⊆ F) : uFits F a b := by
  let i := a / L
  have hL : 0 < L := by omega
  have hlow : i * L ≤ a := Nat.div_mul_le_self _ _
  have hhigh : a < i * L + L := by
    simpa only [Nat.add_mul, one_mul, mul_comm L, i] using Nat.lt_mul_div_succ a hL
  by_cases h : b ≤ i * L + L
  · have hi : i < M := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
    obtain ⟨p, hp, hcard, he⟩ := uLocal hG _ _ _ hlow hab h
    exact ⟨p, hp.trans (hu _ hi), hcard, he⟩
  have hmid : (i+1)*L = i*L+L := by rw [Nat.add_mul, one_mul]
  have hk : i+1 < M := lt_of_mul_lt_mul_right (by omega : (i+1)*L < M*L) (Nat.zero_le _)
  have ha' := hl (i+1) ((i+1)*L-a) hk (by omega)
  have hb' := hr (i+1) (b-(i+1)*L) hk (by omega)
  rw [show (i+1)*L-((i+1)*L-a) = a by omega] at ha'
  rw [show (i+1)*L+(b-(i+1)*L) = b by omega] at hb'
  exact uTwo ha' hb' (by omega) le_rfl (by omega)

theorem upper (N B L M Q n : ℕ) (hL : N ≤ M * L) (hQ : N ≤ Q * B)
    (hn : Q ≤ 2^n) (hB : 1 ≤ B) (hBL : B ≤ L) :
    minCoverSize N ≤ N + Q * (n + 1) + M * (2 * B + minCoverSize L) := by
  obtain ⟨G, hc, hg⟩ := uOptimal L
  let E := (range N).image fun x => Ico x (x+B)
  let D := (range Q ×ˢ range (n+1)).image fun p =>
    Ico (p.1*B) ((p.1+2^p.2)*B)
  let U := (range M ×ˢ range B).image fun p => Ico (p.1*L-p.2) (p.1*L)
  let V := (range M ×ˢ range B).image fun p => Ico (p.1*L) (p.1*L+p.2)
  let W := (range M ×ˢ G).image fun p => uMove (p.1*L) p.2
  let F := (E ∪ D) ∪ ((U ∪ V) ∪ W)
  refine le_trans (uPass N F ?_) ?_
  · intro a b hab hb
    by_cases hs : a+B ≤ b
    · refine uFar hQ hn hB hs hb ?_ ?_
      · intro x hx
        exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x, mem_range.mpr hx, rfl⟩))
      · intro i j hi hj
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨(i,j), mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr (Nat.lt_succ_of_le hj)⟩, rfl⟩))
    · refine uNear hg hB hBL hab (by omega) (hb.trans hL) ?_ ?_ ?_
      · intro i j hi hj
        exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_image.mpr
          ⟨(i,j), mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩, rfl⟩)))
      · intro i j hi hj
        exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨(i,j), mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩, rfl⟩)))
      · intro i hi s hs'
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hs'
        exact mem_union_right _ (mem_union_right _ (mem_image.mpr
          ⟨(i,t), mem_product.mpr ⟨mem_range.mpr hi, ht⟩, rfl⟩))
  · have hE : E.card ≤ N := card_image_le.trans (by simp)
    have hD : D.card ≤ Q * (n+1) := card_image_le.trans (by simp)
    have hU : U.card ≤ M * B := card_image_le.trans (by simp)
    have hV : V.card ≤ M * B := card_image_le.trans (by simp)
    have hW : W.card ≤ M * minCoverSize L := card_image_le.trans (by simp [hc])
    have hED := (card_union_le E D).trans (Nat.add_le_add hE hD)
    have hUV := (card_union_le U V).trans (Nat.add_le_add hU hV)
    have hUVW := (card_union_le _ W).trans (Nat.add_le_add hUV hW)
    refine (card_union_le _ _).trans ((Nat.add_le_add hED hUVW).trans ?_)
    exact le_of_eq (by ring)

end Towers

namespace Towers
open OMA.S_mo_236969

private theorem uNormalize (M N q a : ℝ) (hm : 0 < M) (hn : 1 ≤ N) (hq : 0 < q) :
    (M*(N*q^2) + M*q*(N+1) + M*(2*(N*q)+a)) / (M*(N*q^2)) ≤
      1 + a/(N*q^2) + 4/q := by
  have hN : 0 < N := by linarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) hq.le]

theorem upper_norm {N q : ℕ} (hN : 0 < N) (hq : 2 ≤ q) (hd : (N * q^2) ∣ (2^N)) :
    g (2^N) ≤ 1 + g (N*q^2) + 4 / (q : ℝ) := by
  obtain ⟨M, hm⟩ := hd
  rw [mul_comm] at hm
  have htop : 0 < 2^N := by positivity
  have hm' : 0 < M := by
    by_contra! bad
    rw [show M = 0 by omega, zero_mul] at hm
    omega
  have hb : 1 ≤ N*q := Nat.mul_pos hN (by omega)
  have hl : N*q ≤ N*q^2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have hQ : 2^N = M*q*(N*q) := hm.trans (by ring)
  have hqn : M*q ≤ 2^N := hQ ▸ Nat.le_mul_of_pos_right _ hb
  have hu := upper (2^N) (N*q) (N*q^2) M (M*q) N hm.le hQ.le hqn hb hl
  unfold g
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity)) ?_
  rw [hm]
  push_cast
  exact uNormalize _ _ _ _ (by exact_mod_cast hm') (by exact_mod_cast hN) (by positivity)
end Towers

open OMA.S_mo_236969 Finset
namespace Towers

/-- Restrict an interval cover to one block and translate it to the origin. -/
private def slice (F : Finset (ℕ × ℕ)) (r b : ℕ) :=
  F.filter fun a => r ≤ a.1 ∧ a.2 ≤ r + b

private theorem slice_card {N : ℕ} {F : Finset (ℕ × ℕ)}
    (hc : Covers N F) (r b : ℕ) (h : r + b ≤ N) :
    minCoverSize b ≤ (slice F r b).card := by
  let dec := fun a : ℕ × ℕ => (a.1 - r, a.2 - r)
  suffices Covers b ((slice F r b).image dec) from (fromCover this).trans card_image_le
  intro x y hxy hy
  obtain ⟨a, ha, e, he, c, hc', d, hd, e₁, e₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ :=
    hc (r+x) (r+y) (by omega) (by omega)
  have hm : ∀ s ∈ F, r ≤ s.1 → s.2 ≤ r + b →
      dec s ∈ (slice F r b).image dec := by
    intro s hs hl hr
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hs, hl, hr⟩)
  refine ⟨_, hm a ha (by omega) (by omega), _, hm e he (by omega) (by omega),
          _, hm c hc' (by omega) (by omega), _, hm d hd (by omega) (by omega), ?_⟩
  dsimp only [dec]
  omega

/-- The families inside different blocks are disjoint, and none of them
contains an interval longer than a block. -/
theorem slice_bound {N b : ℕ} {F : Finset (ℕ × ℕ)} (hc : Covers N F)
    (hp : Proper N F) (hb : 0 < b) (hd : b ∣ N) :
    N / b * minCoverSize b + (long b F).card ≤ F.card := by
  let R := range (N / b)
  let S := fun i => slice F (i*b) b
  have hblock : ∀ i ∈ R, minCoverSize b ≤ (S i).card := by
    intro i hi
    apply slice_card hc
    have hi' : i + 1 ≤ N / b := mem_range.mp hi
    simpa only [Nat.add_mul, one_mul, Nat.div_mul_cancel hd] using Nat.mul_le_mul_right b hi'
  have hdis : (R : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a hai haj
    obtain ⟨ha, h₁, h₂⟩ := mem_filter.mp hai
    obtain ⟨_, h₃, h₄⟩ := mem_filter.mp haj
    have hlt := (hp a ha).1
    rcases lt_or_gt_of_ne hij with he | he
    · have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt he)
      rw [Nat.succ_mul] at this
      omega
    · have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt he)
      rw [Nat.succ_mul] at this
      omega
  have hcount : N / b * minCoverSize b ≤ (R.biUnion S).card := by
    rw [card_biUnion hdis]
    simpa only [R, sum_const, card_range, smul_eq_mul] using sum_le_sum hblock
  have hl : Disjoint (R.biUnion S) (long b F) := by
    apply Finset.disjoint_left.mpr
    intro a ha hlong
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hi
    have h₃ := (mem_filter.mp hlong).2
    omega
  have hs : R.biUnion S ∪ long b F ⊆ F := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hi).1
    · exact (mem_filter.mp h).1
  exact (Nat.add_le_add_right hcount _).trans ((card_union_of_disjoint hl).ge.trans
    (card_le_card hs))

end Towers

namespace Towers

open Finset

/-- A distance scale, open at the lower end. -/
def band (D H : ℕ) (F : Finset (ℕ × ℕ)) :=
  F.filter fun a => D < a.2-a.1 ∧ a.2-a.1 ≤ H

private def marked (B : ℕ) (E : Finset (ℕ × ℕ)) :=
  E.biUnion fun a => Icc (a.1 - B) a.1 ∪ Icc a.2 (a.2+B)

private theorem marked_card (B : ℕ) (E : Finset (ℕ × ℕ)) :
    (marked B E).card ≤ (2*B+2)*E.card := by
  unfold marked
  refine card_biUnion_le.trans ?_
  rw [Nat.mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a _ => (card_union_le _ _).trans ?_
  rw [Nat.card_Icc, Nat.card_Icc]
  omega

private def localLong (G : Finset (ℕ × ℕ)) (u v : ℕ) :=
  G.filter fun a => u ≤ a.1 ∧ a.1 < v

private def pay (G : Finset (ℕ × ℕ)) (X : Finset ℕ) (u v : ℕ) :=
  (localLong G u v).card + (X ∩ Ico u v).card

private theorem pay_add (G : Finset (ℕ × ℕ)) (X : Finset ℕ)
    (u v w : ℕ) (hu : u ≤ v) (hv : v ≤ w) :
    pay G X u v + pay G X v w ≤ pay G X u w := by
  have h : (localLong G u v).card + (localLong G v w).card ≤ (localLong G u w).card := by
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro a ha
      simp only [localLong, mem_union, mem_filter] at ha ⊢
      rcases ha with ⟨hm, h₁, h₂⟩ | ⟨hm, h₁, h₂⟩
      · exact ⟨hm, h₁, lt_of_lt_of_le h₂ hv⟩
      · exact ⟨hm, hu.trans h₁, h₂⟩
    · refine disjoint_left.mpr fun a h₁ h₂ => ?_
      exact (not_lt_of_ge (mem_filter.mp h₂).2.1) (mem_filter.mp h₁).2.2
  have h' : (X ∩ Ico u v).card + (X ∩ Ico v w).card ≤ (X ∩ Ico u w).card := by
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro a ha
      simp only [mem_inter, mem_Ico, mem_union] at ha ⊢
      rcases ha with ⟨hm, h₁, h₂⟩ | ⟨hm, h₁, h₂⟩
      · exact ⟨hm, h₁, lt_of_lt_of_le h₂ hv⟩
      · exact ⟨hm, hu.trans h₁, h₂⟩
    · refine disjoint_left.mpr fun a h₁ h₂ => ?_
      simp only [mem_inter, mem_Ico] at h₁ h₂
      omega
  unfold pay
  omega

private theorem pay_sum (G : Finset (ℕ × ℕ)) (X : Finset ℕ) (u w t : ℕ) :
    ∑ i ∈ range t, pay G X (u+i*w) (u+i*w+w) ≤ pay G X u (u+t*w) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.succ_mul, ← Nat.add_assoc]
    exact (Nat.add_le_add_right ih _).trans (pay_add _ _ _ _ _ (by omega) (by omega))

private theorem unpaid_point {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {u w D : ℕ}
    (h : pay G X u (u+w) < w-D) (f : ℕ × ℕ → ℕ) :
    ∃ x, u+D ≤ x ∧ x < u+w ∧ x ∉ X ∧
      ∀ a ∈ G, u ≤ a.1 → a.1 < u+w → f a ≠ x := by
  by_contra! hh
  have hs : Ico (u+D) (u+w) ⊆ (localLong G u (u+w)).image f ∪ (X ∩ Ico u (u+w)) := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
    by_cases hm : x ∈ X
    · exact mem_union_right _ (mem_inter.mpr ⟨hm, mem_Ico.mpr ⟨by omega,h₂⟩⟩)
    obtain ⟨a,ha,h₃,h₄,he⟩ := hh x h₁ h₂ hm
    exact mem_union_left _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,h₃,h₄⟩,he⟩)
  have hh' := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))
  rw [Nat.card_Ico] at hh'
  unfold pay at h
  omega

private theorem separated {N B D H u v w : ℕ} {F : Finset (ℕ × ℕ)}
    (hc : Covers N F) (hB : 4*B ≤ D) (hw : 2*D ≤ w) (hs : u+2*w ≤ v)
    (hh : v+w ≤ u+H) (hn : v+w ≤ N)
    (hl : pay (long B F) (marked B (band D H F)) u (u+w) < w-D)
    (hr : pay (long B F) (marked B (band D H F)) v (v+w) < w-D) :
    False := by
  obtain ⟨x, hx, hx', hx0, hx1⟩ := unpaid_point hl Prod.fst
  obtain ⟨y, hy, hy', hy0, hy1⟩ := unpaid_point hr Prod.snd
  obtain ⟨a, ha, b, hb, c, hc', d, hd, ha1, hd2, ha2, hb1, hb2, hc1, hc2, hd1, hab, hbc, hcd⟩ :=
    hc x y (by omega) (by omega)
  have mx (e) (he : e ∈ F) (h : x ≤ e.1) (h' : e.1 ≤ x+B) (h'' : e.2 ≤ y) :
      e.2 ≤ e.1+D := by
    by_contra! hf
    apply hx0
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, by omega, by omega⟩,
      mem_union_left _ (mem_Icc.mpr ⟨by omega,h⟩)⟩
  have my (e) (he : e ∈ F) (h : e.2 ≤ y) (h' : y ≤ e.2+B) (h'' : x ≤ e.1) :
      e.2 ≤ e.1+D := by
    by_contra! hf
    apply hy0
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, by omega, by omega⟩,
      mem_union_right _ (mem_Icc.mpr ⟨h,h'⟩)⟩
  have ha' : a.2 ≤ x+B := by
    by_contra! hf
    exact hx1 a (mem_filter.mpr ⟨ha,by omega⟩) (by omega) (by omega) ha1
  have hd' : y ≤ d.1+B := by
    have h := my d hd (by omega) (by omega) hd1
    by_contra! hf
    exact hy1 d (mem_filter.mpr ⟨hd,by omega⟩) (by omega) (by omega) hd2
  have hb' := mx b hb hb1 (by omega) hb2
  have hc'' := my c hc' hc2 (by omega) hc1
  omega

private theorem payment {T W : ℕ} {f : ℕ → ℕ}
    (hs : ∀ i j, i < T → j < T → i+2 ≤ j → f i < W → f j < W → False) :
    (T-2)*W ≤ ∑ i ∈ range T, f i := by
  let E := (range T).filter fun i => f i < W
  have he : E.card ≤ 2 := by
    by_cases h : E.Nonempty
    · let i := E.min' h
      have h₀ := E.min'_mem h
      have hi := mem_filter.mp h₀
      have hp : E ⊆ Ico i (i+2) := by
        intro j hj
        have hj' := mem_filter.mp hj
        refine mem_Ico.mpr ⟨E.min'_le _ hj, ?_⟩
        exact lt_of_not_ge fun hji =>
          hs i j (mem_range.mp hi.1) (mem_range.mp hj'.1) hji hi.2 hj'.2
      exact (card_le_card hp).trans (by rw [Nat.card_Ico]; omega)
    · rw [not_nonempty_iff_eq_empty.mp h]; simp
  let P := range T \ E
  have hp : T-2 ≤ P.card := by
    dsimp [P]
    have hsub : E ⊆ range T := filter_subset _ _
    rw [card_sdiff_of_subset hsub,card_range]
    omega
  calc
    _ ≤ P.card * W := Nat.mul_le_mul_right W hp
    _ = ∑ _ ∈ P, W := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ i ∈ P, f i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      exact le_of_not_gt fun hlt => hn (mem_filter.mpr ⟨hm,hlt⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)


private theorem band_bound {N B D T : ℕ} {F : Finset (ℕ × ℕ)}
    (hc : Covers N F) (hB : 4*B ≤ D) (hT : 2 ≤ T) (hd : D*(T*T) ∣ N) :
    N ≤ (long B F).card + (2*B+2)*(band D (D*(T*T)) F).card + 4*(N/T) := by
  obtain ⟨Q,hq⟩ := hd
  let w := T*D
  let H := T*w
  have hh : D*(T*T) = H := by dsimp [H,w]; ring
  have hw : 2*D ≤ w := Nat.mul_le_mul_right D hT
  have hN : N = Q*H := hq.trans (by rw [hh,Nat.mul_comm])
  rw [hh]
  let G := long B F
  let X := marked B (band D H F)
  have hp (q : ℕ) (hq' : q < Q) :
      (T-2)*(w-D) ≤ pay G X (0+q*H) (0+q*H+H) := by
    let u := 0+q*H
    have hn : u+H ≤ N := by
      have h := Nat.mul_le_mul_right H hq'
      rw [Nat.succ_mul] at h
      dsimp [u]
      omega
    refine le_trans ?_ (pay_sum G X u w T)
    apply payment
    intro i j _ hj hs hl hr
    have h₁ := Nat.mul_le_mul_right w hs
    have h₂ := Nat.mul_le_mul_right w hj
    rw [Nat.add_mul] at h₁
    rw [Nat.succ_mul] at h₂
    change j*w+w ≤ H at h₂
    exact separated hc hB hw (by omega) (by omega) (by omega) hl hr
  have hp' : Q*((T-2)*(w-D)) ≤ G.card + (2*B+2)*(band D H F).card := by
    calc
      _ = ∑ _ ∈ range Q, (T-2)*(w-D) := by rw [sum_const, card_range, Nat.nsmul_eq_mul]
      _ ≤ ∑ q ∈ range Q, pay G X (0+q*H) (0+q*H+H) :=
        sum_le_sum fun q h => hp q (mem_range.mp h)
      _ ≤ pay G X 0 (0+Q*H) := pay_sum _ _ _ _ _
      _ ≤ _ := Nat.add_le_add (card_le_card (filter_subset _ _))
        ((card_le_card inter_subset_left).trans (marked_card _ _))
  refine le_trans ?_ (Nat.add_le_add_right hp' _)
  have hdv : N/T = Q*w := by
    rw [hN, show Q*H = T*(Q*w) from by dsimp [H]; ring]
    exact Nat.mul_div_cancel_left _ (by omega)
  rw [hdv,hN]
  dsimp [H,w]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [Nat.add_sub_cancel_left, Nat.add_mul 2 t D]
  have hd' : 2*D+t*D-D = D+t*D := by omega
  rw [hd']
  nlinarith only [Nat.zero_le (Q * (4*D + t*D))]


private theorem band_add {D H : ℕ} (h : D ≤ H) (F : Finset (ℕ × ℕ)) :
    (band D H F).card + (long H F).card ≤ (long D F).card := by
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro a ha
    simp only [mem_union, band, long,mem_filter] at ha ⊢
    rcases ha with ⟨hm,he,_⟩ | ⟨hm,he⟩
    · exact ⟨hm,he⟩
    · exact ⟨hm,lt_of_le_of_lt h he⟩
  · refine disjoint_left.mpr fun a hl hr => ?_
    exact (not_lt_of_ge (mem_filter.mp hl).2.2) (mem_filter.mp hr).2

private theorem band_total {N B T R : ℕ} {F : Finset (ℕ × ℕ)}
    (hc : Covers N F) (hT : 2 ≤ T) (hd : 4*B * (T*T)^R ∣ N) :
    R*N + (2*B+2)*(long (4*B*(T*T)^R) F).card ≤
      R*(long B F).card + (2*B+2)*F.card + 4*R*(N/T) := by
  induction R with
  | zero =>
    simp only [Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    exact Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
  | succ R ih =>
    rw [pow_succ, ← Nat.mul_assoc] at hd ⊢
    let D := 4*B*(T*T)^R
    have hh : 4*B ≤ D :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by omega) (by omega)) _)
    have hh' : D ≤ D*(T*T) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have h₁ := ih (dvd_trans (dvd_mul_right _ _) hd)
    have h₂ := band_bound hc hh hT hd
    have h₃ := Nat.mul_le_mul_left (2*B+2) (band_add hh' F)
    rw [Nat.mul_add] at h₃
    dsimp [D] at *
    rw [Nat.succ_mul R N, Nat.succ_mul R (long B F).card, Nat.mul_succ 4 R, Nat.add_mul (4*R) 4 (N/T)]
    omega

theorem long_bound {N B T R : ℕ} {F : Finset (ℕ × ℕ)}
    (hc : Covers N F) (_hB : 0 < B) (hT : 2 ≤ T) (hd : 4*B * (T*T)^R ∣ N) :
    R*N ≤ R*(long B F).card + (2*B+2)*F.card + 4*R*(N/T) :=
  (Nat.le_add_right _ _).trans (band_total hc hT hd)

end Towers

namespace Towers
open OMA.S_mo_236969

private theorem normalize_aux {N b q M L A : ℕ} (hb : 0 < b) (hq : 2 ≤ q)
    (hd : b ∣ N)
    (hl : b*q^2*N ≤ b*q^2*L + (2*b+2)*M + 4*(b*q^2)*(N/q))
    (hs : N/b*A + L ≤ M) :
    (b+A)*N*q ≤ q*b*M + 10*b*(N+M) := by
  have h₁ : (2*b+2)*M ≤ 10*b*q*M := by
    apply Nat.mul_le_mul_right
    have h := Nat.mul_le_mul_left (10*b) hq
    omega
  have h₂ : 4*(b*q^2)*(N/q) ≤ 10*b*q*N := by
    calc
      _ = (4*b*q)*(N/q*q) := by ring
      _ ≤ (4*b*q)*N := Nat.mul_le_mul_left _ (Nat.div_mul_le_self N q)
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have h₃ : b*q^2*(N/b*A) = q^2*N*A := by
    calc
      _ = q^2*(N/b*b)*A := by ring
      _ = _ := by rw [Nat.div_mul_cancel hd]
  have h₄ := Nat.mul_le_mul_left (b*q^2) hs
  rw [Nat.mul_add,h₃] at h₄
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
  linarith only [h₁,h₂,hl,h₄]

theorem lower_norm {N b q : ℕ} (hb : 0 < b) (hq : 2 ≤ q)
    (hd : 4*b*(q*q)^(b*q^2) ∣ N) (hN : 0 < N) :
    1 + g b ≤ g N + 10 * (1 + g N) / (q : ℝ) := by
  obtain ⟨F,hc,hp,hF⟩ := optimal N hN
  have hdb : b ∣ N := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left b 4) _) hd
  have hl := long_bound hc hb hq hd
  have hs := slice_bound hc hp hb hdb
  have h := normalize_aux hb hq hdb
    (hl.trans (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hF) _) _)) (hs.trans hF)
  have hr : ((b : ℝ) + minCoverSize b)*N*q ≤
      (q : ℝ)*b*minCoverSize N + 10*b*(N+(minCoverSize N : ℝ)) := by
    exact_mod_cast h
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold g
  field_simp
  linarith only [hr]

end Towers

namespace Towers
open Finset

private def badBand (F : Finset (ℕ × ℕ)) (L : ℕ) :=
  F.filter fun a => L ≤ a.2 - a.1 ∧ a.2 - a.1 ≤ 4 * L ^ 2

/-- Possible query parameters charged to a single interval in the band.
The query begins at x and ends at x+3L²+z. -/
private def badQueries (B L : ℕ) (a : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Icc (a.1 - B) a.1 ×ˢ range (L ^ 2)) ∪
  ((range (L ^ 2)).image (fun z => (a.2 - 3 * L ^ 2 - z, z))) ∪
  ((Icc (a.1 - 2 * L) a.1 ×ˢ Ico a.2 (a.2 + L)).image
    (fun p => (p.1, p.2 - p.1 - 3 * L ^ 2)))

private theorem badQueries_card (B L : ℕ) (a : ℕ × ℕ) (hL : 2 ≤ L) :
    (badQueries B L a).card ≤ (B + 8) * L ^ 2 := by
  unfold badQueries
  refine le_trans (card_union_le _ _) ?_
  refine le_trans (Nat.add_le_add (card_union_le _ _) card_image_le) ?_
  refine le_trans (Nat.add_le_add (Nat.add_le_add (le_refl _) card_image_le) (le_refl _)) ?_
  rw [card_product, card_product, card_range, Nat.card_Icc, Nat.card_Icc, Nat.card_Ico]
  have hb : a.1 + 1 - (a.1 - B) ≤ B + 1 := by omega
  have hc : a.1 + 1 - (a.1 - 2 * L) ≤ 3 * L := by omega
  rw [Nat.add_sub_cancel_left]
  nlinarith [Nat.mul_le_mul_right (L ^ 2) hb, Nat.mul_le_mul_right L hc]

private theorem bad_cover_band {N B L U : ℕ} {F : Finset (ℕ × ℕ)}
    (h : Covers N F) (hlo : B + 2 ≤ L) (hhi : 4 * L ^ 2 ≤ U) :
    ((bad N B F).filter (fun x => x + U ≤ N)) ×ˢ range (L ^ 2) ⊆
      (badBand F L).biUnion (badQueries B L) := by
  rintro ⟨x,z⟩ hmem
  simp only [mem_product, mem_filter, bad, mem_range] at hmem
  obtain ⟨⟨⟨_, hx⟩, hux⟩, hz⟩ := hmem
  let y := x + 3 * L ^ 2 + z
  have hl2 : 2 * L ≤ L ^ 2 := by nlinarith
  have hxy : x < y := by dsimp [y]; omega
  have hyn : y ≤ N := by dsimp [y]; omega
  have hzy : y = x + 3 * L ^ 2 + z := rfl
  obtain ⟨a,ha,b,hb,c,hc,d,hd,haa,hdd,_,hxb,hby,hxc,hcy,hxd,hab,hbc,hcd⟩ :=
    h x y hxy hyn
  have haB : a.2 - a.1 ≤ B := by
    exact le_of_not_gt fun hB => hx ⟨a,ha,haa,hB⟩
  by_cases hbl : x + 2 * L ≤ b.2
  · refine mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb, by omega⟩, ?_⟩
    exact mem_union.mpr (.inl (mem_union.mpr (.inl
      (mem_product.mpr ⟨mem_Icc.mpr (by omega), mem_range.mpr hz⟩))))
  by_cases hdl : d.1 + L ≤ y
  · refine mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨hd, by omega⟩, ?_⟩
    refine mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨z,mem_range.mpr hz,?_⟩))))
    exact Prod.ext (by dsimp; omega) rfl
  · refine mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨hc, by omega⟩, ?_⟩
    refine mem_union.mpr (.inr (mem_image.mpr ⟨(x,y), ?_, ?_⟩))
    · exact mem_product.mpr ⟨mem_Icc.mpr (by omega), mem_Ico.mpr (by omega)⟩
    · exact Prod.ext rfl (by dsimp; omega)

private theorem bad_band_bound {N B L U : ℕ} {F : Finset (ℕ × ℕ)}
    (h : Covers N F) (hlo : B + 2 ≤ L) (hhi : 4 * L ^ 2 ≤ U) :
    (bad N B F).card ≤ U + (B + 8) * (badBand F L).card := by
  have hq := card_le_card (bad_cover_band h hlo hhi)
  rw [card_product, card_range] at hq
  have hs := sum_le_card_nsmul (badBand F L) (fun a => (badQueries B L a).card)
    ((B + 8) * L ^ 2) (fun a _ => badQueries_card B L a (by omega))
  rw [smul_eq_mul, ← mul_assoc, mul_comm (badBand F L).card] at hs
  have he := Nat.le_of_mul_le_mul_right (hq.trans (card_biUnion_le.trans hs))
    (pow_pos (by omega : 0 < L) 2)
  have hsub : bad N B F ⊆ Ico (N-U) N ∪ (bad N B F).filter (fun x => x + U ≤ N) := by
    intro x hx
    have hx' := mem_range.mp (mem_filter.mp hx).1
    by_cases hs' : x + U ≤ N
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hx, hs'⟩))
    · exact mem_union.mpr (.inl (mem_Ico.mpr (by omega)))
  have htail : (Ico (N-U) N).card ≤ U := by rw [Nat.card_Ico]; omega
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add htail he))

theorem bad_bound {N B D U : ℕ} {F : Finset (ℕ × ℕ)} (h : Covers N F) (L : ℕ → ℕ)
    (hlo : ∀ i < D, B + 2 ≤ L i) (hhi : ∀ i < D, 4 * L i ^ 2 ≤ U)
    (hsep : ∀ i j, i < j → j < D → 4 * L i ^ 2 < L j) :
    (bad N B F).card * D ≤ U * D + (B + 8) * F.card := by
  have hd : (↑(range D) : Set ℕ).PairwiseDisjoint (fun i => badBand F (L i)) := by
    intro i hi j hj hne
    refine disjoint_left.mpr ?_
    intro a ha hb
    have hai := (mem_filter.mp ha).2
    have haj := (mem_filter.mp hb).2
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact (hsep i j hij (mem_range.mp hj)).not_ge (haj.1.trans hai.2)
    · exact (hsep j i hji (mem_range.mp hi)).not_ge (hai.1.trans haj.2)
  have hsum : ∑ i ∈ range D, (badBand F (L i)).card ≤ F.card := by
    rw [← card_biUnion hd]
    apply card_le_card
    intro a ha
    obtain ⟨i, _, hia⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp hia).1
  calc
    _ = ∑ _ ∈ range D, (bad N B F).card := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ range D, (U + (B + 8) * (badBand F (L i)).card) :=
      sum_le_sum fun i hi => bad_band_bound h (hlo i (mem_range.mp hi)) (hhi i (mem_range.mp hi))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_comm D, ← mul_sum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum) _

theorem bad_small {N B : ℕ} {F : Finset (ℕ × ℕ)} (h : Covers N F)
    (hN : 2 ^ ((B+4) * 2 ^ (B^3+2)) * B ≤ N)
    (hB : 2 ≤ B) : (bad N B F).card * B ≤ 6 * (N + F.card) := by
  let L (i : ℕ) := 2 ^ ((B + 4) * 2 ^ i - 3)
  let U := 2 ^ ((B + 4) * 2 ^ (B ^ 3 + 2))
  have hpow (i : ℕ) : B + 4 ≤ (B + 4) * 2 ^ i :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hlo (i : ℕ) (_ : i < B ^ 3) : B + 2 ≤ L i := by
    unfold L
    exact (show B + 2 ≤ (B + 4) * 2 ^ i - 3 + 1 by have := hpow i; omega).trans
      Nat.lt_two_pow_self
  have hsep (i j : ℕ) (hij : i < j) : 4 * L i ^ 2 < L j := by
    have hi := hpow i
    have hj := Nat.mul_le_mul_left (B+4) (Nat.pow_le_pow_right (by decide : 0 < 2) hij)
    rw [pow_succ, ← mul_assoc] at hj
    unfold L
    rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by norm_num; omega)
  have hhi (i : ℕ) (hi : i < B ^ 3) : 4 * L i ^ 2 ≤ U := by
    refine (hsep i (B^3+2) (by omega)).le.trans ?_
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ 3)
  have hh := bad_bound h L hlo hhi (fun i j hij _ => hsep i j hij)
  have hU : U * B ≤ N := hN
  apply Nat.le_of_mul_le_mul_right (c := B ^ 2) _ (by positivity)
  rw [mul_assoc, ← pow_succ']
  refine hh.trans ?_
  have ha : U * B ^ 3 ≤ N * B ^ 2 := by
    rw [show (3:ℕ) = 2+1 by decide, pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul_right _ hU
  have hb : (B + 8) * F.card ≤ (5 * B ^ 2) * F.card :=
    Nat.mul_le_mul_right _ (by nlinarith)
  nlinarith
end Towers

namespace Towers
open OMA.S_mo_236969 Finset
private def revP (N : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (N - a.2,N - a.1)

private theorem coverRev {N : ℕ} {F : Finset (ℕ × ℕ)}
    (hf : Covers N F) : Covers N (F.image (revP N)) := by
  intro x y hxy hy
  obtain ⟨a,ha,b,hb,c,hc,d,hd,e1,e2,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ :=
    hf (N-y) (N-x) (by omega) (by omega)
  refine ⟨_,mem_image_of_mem (revP N) hd,_,mem_image_of_mem (revP N) hc,
    _,mem_image_of_mem (revP N) hb,_,mem_image_of_mem (revP N) ha,?_⟩
  simp only [revP]
  omega

private def addEnds (N B : ℕ) (F : Finset (ℕ × ℕ)) :=
  F ∪ ((bad N B F).image (fun x => (x,N))) ∪
    ((bad N B (F.image (revP N))).image (fun x => (0,N-x)))

private def shiftP (s : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (s + a.1,s + a.2)

private def copies (N C : ℕ) (G : Finset (ℕ × ℕ)) :=
  (range C).biUnion (fun i => G.image (shiftP (i*N)))

private def joins (N B C : ℕ) :=
  ((range C ×ˢ range C) ×ˢ range (N/B+1)).image
    fun p => (p.1.1*N + min N ((p.2+1)*B),p.1.2*N)

private def ends (N B C : ℕ) :=
  (range C ×ˢ range (N/B+1)).image
    fun p => (p.1*N,p.1*N + (N - min N ((p.2+1)*B)))

private def glueF (N B C : ℕ) (F : Finset (ℕ × ℕ)) :=
  copies N C (addEnds N B F) ∪ joins N B C ∪ ends N B C

private theorem glueSize (N B C : ℕ) (F : Finset (ℕ × ℕ)) :
    (glueF N B C F).card ≤ C * (F.card + (bad N B F).card +
      (bad N B (F.image (revP N))).card) + (C*C)*(N/B+1) + C*(N/B+1) := by
  have he : (addEnds N B F).card ≤ F.card + (bad N B F).card +
      (bad N B (F.image (revP N))).card :=
    (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl card_image_le)) card_image_le)
  refine (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · unfold copies
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (s := range C) (g := fun _ => F.card + (bad N B F).card +
      (bad N B (F.image (revP N))).card) (fun i _ => card_image_le.trans he)).trans ?_
    simp
  · unfold joins
    exact card_image_le.trans (by simp)
  · unfold ends
    exact card_image_le.trans (by simp)

private theorem leftP {N B : ℕ} {F : Finset (ℕ × ℕ)} (hp : Proper N F)
    (_hB : 0 < B) {x : ℕ} (hx : x < N) :
    ∃ a ∈ addEnds N B F, a.1 = x ∧ a.2 ≤ N ∧ min N ((x/B+1)*B) ≤ a.2 := by
  by_cases h : ∃ a ∈ F, a.1 = x ∧ B < a.2 - a.1
  · obtain ⟨a,ha,hax,hw⟩ := h
    refine ⟨a,mem_union_left _ (mem_union_left _ ha),hax,(hp a ha).2,
      min_le_of_right_le ?_⟩
    have := Nat.div_mul_le_self x B
    rw [Nat.add_mul,one_mul]
    omega
  · have ht : x ∈ bad N B F := mem_filter.mpr ⟨mem_range.mpr hx,h⟩
    exact ⟨_,mem_union_left _ (mem_union_right _ (mem_image_of_mem (fun y => (y,N)) ht)),
      rfl,le_rfl,min_le_left _ _⟩

private theorem rightP {N B : ℕ} {F : Finset (ℕ × ℕ)} (hp : Proper N F)
    (_hB : 0 < B) {y : ℕ} (h : y ≤ N) (hy : 0 < y) :
    ∃ a ∈ addEnds N B F, a.2 = y ∧ a.1 ≤ N - min N (((N-y)/B+1)*B) := by
  by_cases he : ∃ a ∈ F.image (revP N), a.1 = N-y ∧ B < a.2 - a.1
  · obtain ⟨z,hz,hzy,hw⟩ := he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    simp only [revP] at hzy hw
    have := hp a ha
    have hg := Nat.div_mul_le_self (N-y) B
    refine ⟨a,mem_union_left _ (mem_union_left _ ha),by omega,?_⟩
    rw [Nat.add_mul,one_mul]
    omega
  · have ht : N-y ∈ bad N B (F.image (revP N)) := mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩
    refine ⟨_,mem_union_right _ (mem_image_of_mem (fun z => (0,N-z)) ht),?_,Nat.zero_le _⟩
    change N-(N-y) = y
    omega

private theorem atCopy {N B C i : ℕ} {F : Finset (ℕ × ℕ)}
    (hi : i < C) {a : ℕ × ℕ} (ha : a ∈ addEnds N B F) :
    shiftP (i*N) a ∈ glueF N B C F :=
  mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
    ⟨i,mem_range.mpr hi,mem_image_of_mem _ ha⟩))

set_option maxHeartbeats 1500000 in
private theorem glueCovers {N B C : ℕ} {F : Finset (ℕ × ℕ)}
    (hf : Covers N F) (hp : Proper N F) (hn : 0 < N) (hb : 0 < B) :
    Covers (N*C) (glueF N B C F) := by
  intro X Y hxy hy
  let i := X / N
  let j := (Y-1) / N
  let x := X - i*N
  let y := Y - j*N
  have hi : i < C := (Nat.div_lt_iff_lt_mul hn).mpr (by rw [mul_comm];omega)
  have hj : j < C := (Nat.div_lt_iff_lt_mul hn).mpr (by rw [mul_comm];omega)
  have hl : i*N ≤ X := Nat.div_mul_le_self X N
  have hr : j*N ≤ Y-1 := Nat.div_mul_le_self (Y-1) N
  have hx' : X < i*N + N := by
    rw [← Nat.succ_mul, Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hn
  have hy' : Y-1 < j*N + N := by
    rw [← Nat.succ_mul, Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hn
  have hx : x < N := by unfold x; omega
  have hy0 : 0 < y := by unfold y; omega
  have hy1 : y ≤ N := by unfold y; omega
  have ex : i*N+x = X := by unfold x;omega
  have ey : j*N+y = Y := by unfold y;omega
  have hij : i ≤ j := Nat.div_le_div_right (show X ≤ Y-1 by omega)
  rcases hij.eq_or_lt with eq|hlt
  · rw [eq] at ex
    obtain ⟨a,ha,b,hb',c,hc,d,hd,e1,e2,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ :=
      hf x y (by omega) hy1
    have hlift : ∀ z ∈ F, shiftP (j*N) z ∈ glueF N B C F := fun z hz =>
      atCopy hj (mem_union_left _ (mem_union_left _ hz))
    refine ⟨_,hlift a ha,_,hlift b hb',_,hlift c hc,_,hlift d hd,?_⟩
    simp only [shiftP]
    omega
  · have hsep : i*N + N ≤ j*N := (Nat.succ_mul i N) ▸ Nat.mul_le_mul_right N hlt
    obtain ⟨a,ha,ea,ha1,ha2⟩ := leftP hp hb hx
    obtain ⟨d,hd,ed,hd1⟩ := rightP hp hb hy1 hy0
    have hm : i*N + min N ((x/B+1)*B) ≥ X := by
      have h := Nat.lt_mul_div_succ x hb
      rw [Nat.mul_comm B] at h
      rw [Nat.add_mul,one_mul] at h ⊢
      omega
    have hm' : N - min N (((N-y)/B+1)*B) ≤ y := by
      have h := Nat.lt_mul_div_succ (N-y) hb
      rw [Nat.mul_comm B] at h
      rw [Nat.add_mul,one_mul] at h ⊢
      omega
    have hba : (i*N + min N ((x/B+1)*B),j*N) ∈ joins N B C :=
      mem_image.mpr ⟨((i,j),x/B), mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,
          mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx.le))⟩,rfl⟩
    have hcd : (j*N,j*N+(N - min N (((N-y)/B+1)*B))) ∈ ends N B C :=
      mem_image.mpr ⟨(j,(N-y)/B),mem_product.mpr ⟨mem_range.mpr hj,
          mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le N y)))⟩,rfl⟩
    refine ⟨_,atCopy hi ha,_,mem_union_left _ (mem_union_right _ hba),_,mem_union_right _ hcd,
      _,atCopy hj hd,?_⟩
    simp only [shiftP]
    omega
end Towers

namespace Towers
open OMA.S_mo_236969 Finset
private theorem glueCount (N C q : ℕ) (hq : 2 ≤ q) (hc : C ≤ q^3)
    (hN : 2 ^ ((q^6+4) * 2 ^ ((q^6)^3+2)) * q^6 ≤ N) :
    q * minCoverSize (N*C) ≤ q*C*minCoverSize N + 16*C*(N+minCoverSize N) := by
  let B := q ^ 6
  have hB : 2 ≤ B := le_trans hq (Nat.le_self_pow (by decide) _)
  have hBN : B ≤ N := le_trans (Nat.le_mul_of_pos_left B (by positivity)) hN
  have hn : 0 < N := by omega
  obtain ⟨F,hf,hp,hs⟩ := optimal N hn
  have h0 := (fromCover (glueCovers (C := C) hf hp hn (show 0 < B by omega))).trans
    (glueSize N B C F)
  let u := (bad N B F).card
  let v := (bad N B (F.image (revP N))).card
  have hu : u * q ≤ 6 * (N + minCoverSize N) :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 6 ≠ 0) q)).trans
      ((bad_small hf hN hB).trans (Nat.mul_le_mul_left 6 (Nat.add_le_add_left hs N)))
  have hv : v * q ≤ 6 * (N + minCoverSize N) :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 6 ≠ 0) q)).trans
      ((bad_small (coverRev hf) hN hB).trans (Nat.mul_le_mul_left 6
        (Nat.add_le_add_left (card_image_le.trans hs) N)))
  have hdiv : (N/B+1)*B ≤ 2*N := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self N B
    omega
  have hqB : q ≤ B := Nat.le_self_pow (by decide) _
  have hC : C*q ≤ B :=
    (Nat.mul_le_mul_right q hc).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by decide))
  have hdiv1 : (N/B+1)*(C*q) ≤ 2*N := (Nat.mul_le_mul_left _ hC).trans hdiv
  have hdiv2 : (N/B+1)*q ≤ 2*N := (Nat.mul_le_mul_left _ hqB).trans hdiv
  apply (Nat.mul_le_mul_left q h0).trans
  change q * (C * (F.card + u + v) + C*C*(N/B+1) + C*(N/B+1)) ≤ _
  have e : q * (F.card + u + v) + (N/B+1)*(C*q) + (N/B+1)*q ≤
      q*minCoverSize N + 16*(N+minCoverSize N) := by
    nlinarith [Nat.mul_le_mul_left q hs]
  convert Nat.mul_le_mul_left C e using 1 <;> ring

theorem glue_norm {N C q : ℕ} (hq : 2 ≤ q) (hC : 0 < C) (hc : C ≤ q^3)
    (hN : 2 ^ ((q^6+4) * 2 ^ ((q^6)^3+2)) * q^6 ≤ N) :
    g (N*C) ≤ g N + 16*(1+g N) / (q:ℝ) := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h : (q:ℝ) * minCoverSize (N*C) ≤ (q:ℝ)*C*minCoverSize N +
      16*(C:ℝ)*((N:ℝ)+minCoverSize N) := by exact_mod_cast glueCount N C q hq hc hN
  unfold g
  rw [Nat.cast_mul]
  field_simp
  linarith
end Towers

namespace Towers
open OMA.S_mo_236969

private theorem growth_twice (t : ℕ) : 2*t ≤ 2^t := by
  cases t with
  | zero => decide
  | succ t =>
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self

private theorem growth_large {t : ℕ} (h : 3 ≤ t) : 2*t+1 ≤ 2^t := by
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; omega

private theorem growth_lower {n : ℕ} (hn : 0 < n) (j : ℕ) :
    25 * (j + 10) ≤ tower n (j+5) := by
  induction j with
  | zero =>
    have h0 : 1 ≤ tower n 0 := hn
    have h1 := growth_twice (tower n 0)
    have h2 := growth_twice (tower n 1)
    have h3 := growth_twice (tower n 2)
    have h4 := growth_twice (tower n 3)
    have ht : 16 ≤ tower n 4 := by
      change 2 * tower n 0 ≤ tower n 1 at h1
      change 2 * tower n 1 ≤ tower n 2 at h2
      change 2 * tower n 2 ≤ tower n 3 at h3
      change 2 * tower n 3 ≤ tower n 4 at h4
      omega
    rw [Nat.zero_add, tower]
    exact le_trans (by decide : 25 * (0 + 10) ≤ 2 ^ 16)
      (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  | succ j ih =>
    have ht := growth_twice (tower n (j+5))
    change 25 * (j+1+10) ≤ tower n ((j+5)+1)
    rw [tower]
    omega

private theorem growth_aux {t u : ℕ} (hu : 3 ≤ u) (ht : 25*u ≤ t) :
    (2^(6*u)+4) * 2^(2^(18*u) + 2) + 9 * u ≤ 2^(2^t) := by
  have h1 : 6*u < 2^(6*u) := Nat.lt_two_pow_self
  have h2 : 18*u < 2^(18*u) := Nat.lt_two_pow_self
  have h3 : 2^(18*u+1) ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  rw [pow_succ] at h3
  have h4 : 6*u+1 + (2^(18*u)+2) + 1 ≤ 2^t := by omega
  have h5 : 2^(6*u)+4 ≤ 2^(6*u+1) := by rw [pow_succ]; omega
  have h6 := Nat.mul_le_mul_right (2^(2^(18*u)+2)) h5
  rw [← pow_add] at h6
  have h7 : 2 ^ (6*u+1 + (2^(18*u)+2) + 1) ≤ 2^(2^t) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) h4
  rw [pow_succ] at h7
  have h8 : 6*u+1 + (2^(18*u)+2) < 2^(6*u+1 + (2^(18*u)+2)) :=
    Nat.lt_two_pow_self
  omega

private theorem growth_dvd {u T : ℕ} (hu : 3 ≤ u) (ht : 3*u ≤ T) :
    let q := 2 ^ u
    let b := 2 ^ (T-3*u)
    (2^T * q^2) ∣ (2^2^T) ∧ 4*b*(q*q)^(b*q^2) ∣ (2^2^T) := by
  intro q b
  have hq : 2*u+1 ≤ q := growth_large hu
  have hq' : 2 ≤ q := by omega
  have hb : T-3*u < b := Nat.lt_two_pow_self
  have hb' : 0 < b := by omega
  have hbq : T-3*u+2 ≤ b * q ^ 2 := by
    have h2 : 2 ≤ q ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left b h2]
  have hBT : b * q^3 = 2^T := by
    unfold b q
    rw [← pow_mul, ← pow_add, mul_comm u, Nat.sub_add_cancel ht]
  constructor
  · unfold q
    rw [← pow_mul, ← pow_add]
    exact pow_dvd_pow 2 ((show T + u * 2 ≤ 2*T by omega).trans (growth_twice T))
  · have hd : 2+(T-3*u)+(u+u)*(b*q^2) ≤ 2^T := by
      rw [← hBT]
      nlinarith [Nat.mul_le_mul_left (b * q^2) hq]
    have he : 4 * b * (q * q) ^ (b * q^2) =
        2 ^ (2+(T-3*u)+(u+u)*(b*q^2)) := by
      rw [pow_add, pow_add, pow_mul (2 : ℕ) (u+u), pow_add (2 : ℕ) u u]
      rfl
    rw [he]
    exact pow_dvd_pow 2 hd

theorem tower_growth {n k : ℕ} (hn : 0 < n) (hk : 9 ≤ k) :
    let q := 2^(k+1)
    let N := tower n k
    ∃ b : ℕ, 0 < b ∧ N = b*q^3 ∧
      (2 ^ ((q^6+4) * 2 ^ ((q^6)^3+2))) * q^6 ≤ b ∧
      (N * q^2) ∣ (2^N) ∧ 4*b*(q*q)^(b*q^2) ∣ (2^N) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 8 ≤ k by omega)
  let u := j+8+1
  let t := tower n (j+5)
  let T := 2^(2^t)
  have hu : 3 ≤ u := by dsimp [u]; omega
  have ht : 25*u ≤ t := by
    exact (show 25*u ≤ 25*(j+10) by dsimp [u]; omega).trans (growth_lower hn j)
  have hbig : (2^(6*u)+4) * 2^(2^(18*u) + 2) + 9*u ≤ T := growth_aux hu ht
  have hT : 3*u ≤ T := by omega
  intro q N
  have hN : N = 2 ^ T := by
    change tower n (((j+5)+1)+1+1) = 2 ^ (2 ^ (2 ^ tower n (j+5)))
    rw [tower,tower,tower]
  have hq : q = 2 ^ u := rfl
  rw [hN,hq]
  refine ⟨2 ^ (T - 3*u), by positivity, ?_, ?_, growth_dvd hu hT⟩
  · rw [← pow_mul, ← pow_add, mul_comm u, Nat.sub_add_cancel hT]
  · have he : (2^u)^6 = 2^(6*u) := by rw [← pow_mul, mul_comm]
    have he' : (2^(6*u))^3 = 2^(18*u) := by
      rw [← pow_mul]
      congr 1
      omega
    rw [he, he', ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Towers

namespace Towers
open Filter Topology

theorem criterion (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (h : ∀ k : ℕ, 9 ≤ k → |f (k+1) - f k - 1| ≤
      100 * (1 + f k + f (k+1)) / 2^(k+1)) :
    ∃ c : ℝ, Filter.Tendsto (fun k => f k - (k : ℝ)) Filter.atTop (nhds c) := by
  have hstep (k : ℕ) (hk : 9 ≤ k) : f (k+1) + 10 ≤ (3/2) * (f k + 10) := by
    have hp : (800 : ℝ) ≤ 2 ^ (k+1) :=
      le_trans (by norm_num : (800 : ℝ) ≤ 2 ^ 10)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))
    have hk' := (le_abs_self _).trans (h k hk)
    have hs := div_le_div_of_nonneg_left
      (show 0 ≤ 100 * (1 + f k + f (k+1)) by have h₁ := hf k; have h₂ := hf (k+1); positivity)
      (by norm_num : (0:ℝ) < 800) hp
    linarith [hk'.trans hs, hf k]
  have hb (k : ℕ) (hk : 9 ≤ k) : f k + 10 ≤ (3/2)^k * (f 9 + 10) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num; linarith [hf 9]
    | succ k hk ih =>
      rw [pow_succ', mul_assoc]
      exact (hstep k hk).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  let g (k : ℕ) : ℝ := f k - (k : ℝ)
  have hm : Summable (fun k => 150 * (f 9 + 10) * ((3/4:ℝ)^k)) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_left _
  have hd : Summable (fun k => g (k+1) - g k) := by
    refine Summable.of_norm_bounded_eventually_nat hm ?_
    filter_upwards [eventually_ge_atTop 9] with k hk
    rw [Real.norm_eq_abs, show g (k+1) - g k = f (k+1) - f k - 1 by
      dsimp [g]; push_cast; ring]
    refine (h k hk).trans ?_
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ (k+1)), pow_succ, ← mul_assoc,
      mul_assoc _ ((3/4:ℝ)^k), ← mul_pow, show (3/4:ℝ)*2 = 3/2 by norm_num]
    linarith [hb k hk, hstep k hk, hf k]
  have ht := hd.hasSum.tendsto_sum_nat.add_const (g 0)
  simp only [Finset.sum_range_sub, sub_add_cancel] at ht
  exact ⟨_, ht⟩

end Towers

namespace Towers
open OMA.S_mo_236969

private theorem balance (x y z w q : ℝ) (hq : 10 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : y ≤ 1 + z + 4 / q)
    (hl : 1 + w ≤ y + 10 * (1 + y) / q)
    (hz : z ≤ x + 16 * (1 + x) / q)
    (hw : x ≤ w + 16 * (1 + w) / q) :
    |y - x - 1| ≤ 100 * (1 + x + y) / q := by
  have hq' : 0 < q := by linarith
  have hwy : 1+w ≤ 2*(1+y) := by
    have ht : 10 * (1+y) / q ≤ 1 + y := (div_le_iff₀ hq').mpr
      (by nlinarith)
    linarith
  rw [abs_le]
  constructor
  · have hf : 10 * (1+y) / q + 16*(1+w) / q ≤ 100 * (1+x+y) / q := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hq'.le
    linarith
  · have hf : 4 / q + 16*(1+x) / q ≤ 100 * (1+x+y) / q := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hq'.le
    linarith

theorem increment {n k : ℕ} (hn : 0 < n) (hk : 9 ≤ k) :
    |g (tower n (k+1)) - g (tower n k) - 1| ≤
      100 * (1 + g (tower n k) + g (tower n (k+1))) / 2^(k+1) := by
  let q : ℕ := 2^(k+1)
  let N := tower n k
  have hq10 : 10 ≤ q := le_trans (by decide : 10 ≤ (2:ℕ)^4)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hq : 2 ≤ q := by omega
  obtain ⟨b,hb,hN,hlarge,hup,hlo⟩ := tower_growth hn hk
  change N = b*q^3 at hN
  have hnb : b ≤ N := hN.symm ▸ Nat.le_mul_of_pos_right b (by positivity : 0 < q^3)
  have hp := hb.trans_le hnb
  have hcast : (q:ℝ) = 2^(k+1) := by unfold q; norm_cast
  rw [tower, ← hcast]
  refine balance (g N) (g (2^N)) (g (N*q^2)) (g b) q (by exact_mod_cast hq10)
    (g_nonneg _) (g_nonneg _) (upper_norm hp hq hup) (lower_norm hb hq hlo (by positivity)) ?_ ?_
  · exact glue_norm hq (by positivity) (Nat.pow_le_pow_right (by omega) (by decide))
      (hlarge.trans hnb)
  · rw [hN]
    exact glue_norm hq (by positivity) le_rfl hlarge
end Towers

open Towers OMA.S_mo_236969

theorem OMA.solution : type_of% @OMA.S_mo_236969.main := by
  intro n hn
  exact criterion (fun k => g (tower n k)) (fun k => g_nonneg _) (fun _ hk => increment hn hk)
