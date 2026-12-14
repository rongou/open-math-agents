import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Basic

/-!
Boundary-lens parity, order-reversal symmetry, and multi-scale signotope
cup-cap saturation for the seventeen-point Erdos-Szekeres problem.

Restricting an apex-normalized rank-three signotope on Fin 17 to the sixteen
non-apex vertices yields a rank-three signotope on Fin 16. We discharge any
five-cup via the apex, any six-cap directly, and any pair of shared-endpoint
opposite consecutive chains of total size eight via boundary-lens parity.
Order-reversal reflection normalizes the central triples (6, 7, 8) and
(7, 8, 9), while the abstract rank-three signotope Erdos-Szekeres theorem
saturates every eleven-subset with a four-cap and every seven-subset with a
monotone four-set.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R3

/-- Equal turns at the outer ends of a four-point packet force both middle turns. -/
private theorem packet_middle {n : ℕ} {g : Fin n → Fin n → Fin n → Bool}
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d)) {a b c d : Fin n} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (left : g a b c = t) (right : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases packet a b c d ab bc cd with h | h | h <;> grind

/-- In a finite increasing chain, consecutive triples determine all triples. -/
private theorem chain_triple {n : ℕ} {g : Fin n → Fin n → Fin n → Bool}
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d)) {S : Finset (Fin n)} {t : Bool}
    (chain : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t)
    (a b c : Fin n) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : a < b) (bc : b < c) : g a b c = t := by
  classical
  by_cases consecutive : ∀ x ∈ S, a < x → x < c → x = b
  · exact chain a ha b hb c hc ab bc consecutive
  · push Not at consecutive
    obtain ⟨x, hx, ax, xc, ne⟩ := consecutive
    rcases lt_or_gt_of_ne ne with xb | bx
    · exact (packet_middle packet ax xb bc
        (chain_triple packet chain a x b ha hx hb ax xb)
        (chain_triple packet chain x b c hx hb hc xb bc)).2
    · exact (packet_middle packet ab bx xc
        (chain_triple packet chain a b x ha hb hx ab bx)
        (chain_triple packet chain b x c hb hx hc bx xc)).1
termination_by c.val - a.val
decreasing_by all_goals omega

/-- On a two-chain boundary, triples touching an endpoint follow the side of the middle label. -/
private theorem endpoint_signs {n : ℕ} {g : Fin n → Fin n → Fin n → Bool}
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    {S : Finset (Fin n)} {lo hi : Fin n} {side : Fin n → Bool}
    (bd : ∀ t : Bool, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (a = lo ∨ a = hi ∨ side a = t) → (b = lo ∨ b = hi ∨ side b = t) →
      (c = lo ∨ c = hi ∨ side c = t) → g a b c = t) (hl : lo ∈ S) (hr : hi ∈ S)
    {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) (lx : lo < x) (xy : x < y) (yr : y < hi) :
    g lo x y = side x ∧ g x y hi = side y := by
  have left (t) : lo = lo ∨ lo = hi ∨ side lo = t := Or.inl rfl
  have right (t) : hi = lo ∨ hi = hi ∨ side hi = t := Or.inr (Or.inl rfl)
  have own (z) : z = lo ∨ z = hi ∨ side z = side z := Or.inr (Or.inr rfl)
  have xsign := bd _ _ hl _ hx _ hr lx (xy.trans yr) (left _) (own x) (right _)
  have ysign := bd _ _ hl _ hy _ hr (lx.trans xy) yr (left _) (own y) (right _)
  by_cases same : side x = side y
  · exact ⟨bd _ _ hl _ hx _ hy lx xy (left _) (own x) (Or.inr (Or.inr same.symm)),
           bd _ _ hx _ hy _ hr xy yr (Or.inr (Or.inr same)) (own y) (right _)⟩
  · rcases packet lo x y hi lx xy yr with h | h | h <;> grind

/-- Every quadruple anchored at the least boundary vertex has even parity. -/
private theorem boundary_even {n : ℕ} {g : Fin n → Fin n → Fin n → Bool}
    (packet : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    {S : Finset (Fin n)} {lo hi : Fin n} {side : Fin n → Bool}
    (bd : ∀ t : Bool, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (a = lo ∨ a = hi ∨ side a = t) → (b = lo ∨ b = hi ∨ side b = t) →
      (c = lo ∨ c = hi ∨ side c = t) → g a b c = t) (hl : lo ∈ S) (hr : hi ∈ S)
    {a b c : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (la : lo < a) (ab : a < b) (bc : b < c) (cr : c ≤ hi) :
    (((g lo a b).xor (g lo a c)).xor (g lo b c)).xor (g a b c) = false := by
  have first := endpoint_signs packet bd hl hr ha hb la ab (bc.trans_le cr)
  have pairs : g lo a b = g lo a c ∧ g lo b c = g a b c := by
    rcases cr.lt_or_eq with strict | rfl
    · have second := endpoint_signs packet bd hl hr ha hc la (ab.trans bc) strict
      have third := endpoint_signs packet bd hl hr hb hc (la.trans ab) bc strict
      refine ⟨first.1.trans second.1.symm, ?_⟩
      by_cases sameAB : side a = side b
      · by_cases sameBC : side b = side c
        · have same := bd (side b) _ ha _ hb _ hc ab bc
            (Or.inr (Or.inr sameAB)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr sameBC.symm))
          exact third.1.trans same.symm
        · rcases packet a b c hi ab bc strict with h | h | h <;> grind
      · rcases packet lo a b c la ab bc with h | h | h <;> grind
    · have atHi (x) (hx : x ∈ S) (lx : lo < x) (xr : x < c) : g lo x c = side x :=
        bd _ _ hl _ hx _ hr lx xr (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
      exact ⟨first.1.trans (atHi _ ha la (ab.trans bc)).symm,
        (atHi _ hb (la.trans ab) bc).trans first.2.symm⟩
  simp [pairs.1, pairs.2]

/-- A five-cup on Fin 16 adjoined with the apex 0 forms a six-element anchored-even set. -/
private theorem lift_cup5 {g : Fin 17 → Fin 17 → Fin 17 → Bool}
    (anchor : ∀ b c : Fin 17, 0 < b → b < c → g 0 b c = true)
    (U : Finset (Fin 16)) (hcard : U.card = 5)
    (hU : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → g a.succ b.succ c.succ = true) :
    ∃ S : Finset (Fin 17), S.card = 6 ∧ ∃ v ∈ S, (∀ a ∈ S, v ≤ a) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, v < a → a < b → b < c →
        (((g v a b).xor (g v a c)).xor (g v b c)).xor (g a b c) = false := by
  let lift := Fin.succEmb 16
  have fresh : (0 : Fin 17) ∉ U.map lift := by simp [lift, Finset.mem_map]
  refine ⟨insert 0 (U.map lift), by simp [fresh, hcard], 0, Finset.mem_insert_self ..,
    fun _ _ => Fin.zero_le _, ?_⟩
  intro a ha b hb c hc za ab bc
  have preimage {x : Fin 17} (hx : x ∈ insert 0 (U.map lift)) (pos : 0 < x) :
      ∃ i ∈ U, lift i = x :=
    Finset.mem_map.mp ((Finset.mem_insert.mp hx).resolve_left pos.ne')
  obtain ⟨i, hi, rfl⟩ := preimage ha za
  obtain ⟨j, hj, rfl⟩ := preimage hb (za.trans ab)
  obtain ⟨k, hk, rfl⟩ := preimage hc ((za.trans ab).trans bc)
  have last : g (lift i) (lift j) (lift k) = true :=
    hU i hi j hj k hk (Fin.succ_lt_succ_iff.mp ab) (Fin.succ_lt_succ_iff.mp bc)
  simp [anchor _ _ za ab, anchor _ _ za (ab.trans bc), anchor _ _ (za.trans ab) bc, last]

/-- A six-cap on Fin 16 lifts directly to a six-element anchored-even subset of Fin 17. -/
private theorem lift_cap6 {g : Fin 17 → Fin 17 → Fin 17 → Bool}
    (V : Finset (Fin 16)) (hcard : V.card = 6)
    (hV : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a < b → b < c → g a.succ b.succ c.succ = false) :
    ∃ S : Finset (Fin 17), S.card = 6 ∧ ∃ v ∈ S, (∀ a ∈ S, v ≤ a) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, v < a → a < b → b < c →
        (((g v a b).xor (g v a c)).xor (g v b c)).xor (g a b c) = false := by
  let lift := Fin.succEmb 16
  have hne : V.Nonempty := Finset.card_pos.mp (by omega)
  let lo : Fin 16 := V.min' hne
  have hlo : lo ∈ V := Finset.min'_mem V hne
  refine ⟨V.map lift, by simpa using hcard, lift lo, Finset.mem_map.mpr ⟨lo, hlo, rfl⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    exact Fin.succ_le_succ_iff.mpr (Finset.min'_le V x hx)
  · intro a ha b hb c hc la ab bc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hc
    have hlx : lo < x := Fin.succ_lt_succ_iff.mp la
    have hxy : x < y := Fin.succ_lt_succ_iff.mp ab
    have hyz : y < z := Fin.succ_lt_succ_iff.mp bc
    have h1 := hV lo hlo x hx y hy hlx hxy
    have h2 := hV lo hlo x hx z hz hlx (hxy.trans hyz)
    have h3 := hV lo hlo y hy z hz (hlx.trans hxy) hyz
    have h4 := hV x hx y hy z hz hxy hyz
    simp [lift, h1, h2, h3, h4]

/-- Shared-endpoint opposite consecutive chains summing to eight vertices lift to a convex six-set. -/
private theorem lift_chains {g : Fin 17 → Fin 17 → Fin 17 → Bool}
    (ordered : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (g a.succ b.succ c.succ = g a.succ b.succ d.succ ∧
        g a.succ b.succ d.succ = g a.succ c.succ d.succ) ∨
      (g a.succ b.succ c.succ = g a.succ b.succ d.succ ∧
        g a.succ c.succ d.succ = g b.succ c.succ d.succ) ∨
      (g a.succ b.succ d.succ = g a.succ c.succ d.succ ∧
        g a.succ c.succ d.succ = g b.succ c.succ d.succ))
    (lo hi : Fin 16) (A B : Finset (Fin 16))
    (lr : lo < hi) (la : lo ∈ A) (lb : lo ∈ B) (ra : hi ∈ A) (rb : hi ∈ B)
    (bounds : ∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi)
    (neg : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
      (∀ x ∈ A, a < x → x < c → x = b) → g a.succ b.succ c.succ = false)
    (pos : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
      (∀ x ∈ B, a < x → x < c → x = b) → g a.succ b.succ c.succ = true)
    (total : A.card + B.card = 8) :
    ∃ S : Finset (Fin 17), S.card = 6 ∧ ∃ v ∈ S, (∀ a ∈ S, v ≤ a) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, v < a → a < b → b < c →
        (((g v a b).xor (g v a c)).xor (g v b c)).xor (g a b c) = false := by
  classical
  let tail : Fin 16 → Fin 16 → Fin 16 → Bool := fun a b c => g a.succ b.succ c.succ
  let lift := Fin.succEmb 16
  have overlap {x} (xa : x ∈ A) (xb : x ∈ B) : x = lo ∨ x = hi := by
    by_contra! h
    have lx := lt_of_le_of_ne (bounds x (Finset.mem_union_left _ xa)).1 h.1.symm
    have xr := lt_of_le_of_ne (bounds x (Finset.mem_union_left _ xa)).2 h.2
    have zero := chain_triple ordered neg lo x hi la xa ra lx xr
    have one := chain_triple ordered pos lo x hi lb xb rb lx xr
    simp_all
  have inter : A ∩ B = {lo, hi} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => overlap h.1 h.2,
      fun h => h.elim (fun e => e ▸ ⟨la, lb⟩) (fun e => e ▸ ⟨ra, rb⟩)⟩
  have card := Finset.card_union_add_card_inter A B
  rw [inter] at card
  simp [lr.ne] at card
  have six : (A ∪ B).card = 6 := by omega
  let T := A ∪ B
  let side (x : Fin 16) := decide (x ∈ B)
  have hl : lo ∈ T := Finset.mem_union_left _ la
  have hr : hi ∈ T := Finset.mem_union_left _ ra
  have bd : ∀ t : Bool, ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c →
      (a = lo ∨ a = hi ∨ side a = t) → (b = lo ∨ b = hi ∨ side b = t) →
      (c = lo ∨ c = hi ∨ side c = t) → tail a b c = t := by
    intro t a ha b hb c hc ab bc sa sb sc
    have inNeg {x} (hx : x ∈ A ∪ B)
        (onSide : x = lo ∨ x = hi ∨ decide (x ∈ B) = false) : x ∈ A := by
      rcases onSide with rfl | rfl | outside
      · exact la
      · exact ra
      · exact (Finset.mem_union.mp hx).resolve_right (of_decide_eq_false outside)
    have inPos {x} (onSide : x = lo ∨ x = hi ∨ decide (x ∈ B) = true) : x ∈ B := by
      rcases onSide with rfl | rfl | inside
      · exact lb
      · exact rb
      · exact of_decide_eq_true inside
    cases t
    · exact chain_triple ordered neg a b c (inNeg ha sa) (inNeg hb sb) (inNeg hc sc) ab bc
    · exact chain_triple ordered pos a b c (inPos sa) (inPos sb) (inPos sc) ab bc
  refine ⟨T.map lift, by simpa [T] using six, lift lo, Finset.mem_map.mpr ⟨lo, hl, rfl⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    exact Fin.succ_le_succ_iff.mpr (bounds x hx).1
  · intro a ha b hb c hc la ab bc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hc
    exact boundary_even ordered bd hl hr hx hy hz (Fin.succ_lt_succ_iff.mp la)
      (Fin.succ_lt_succ_iff.mp ab) (Fin.succ_lt_succ_iff.mp bc) (bounds z hz).2

/-- Order reversal on Fin 16 preserves the rank-three signotope packet axiom. -/
private theorem rev_packet {f : Fin 16 → Fin 16 → Fin 16 → Bool}
    (hpack : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (f a b c = f a b d ∧ f a b d = f a c d) ∨
      (f a b c = f a b d ∧ f a c d = f b c d) ∨
      (f a b d = f a c d ∧ f a c d = f b c d)) :
    ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (f (Fin.rev c) (Fin.rev b) (Fin.rev a) = f (Fin.rev d) (Fin.rev b) (Fin.rev a) ∧
        f (Fin.rev d) (Fin.rev b) (Fin.rev a) = f (Fin.rev d) (Fin.rev c) (Fin.rev a)) ∨
      (f (Fin.rev c) (Fin.rev b) (Fin.rev a) = f (Fin.rev d) (Fin.rev b) (Fin.rev a) ∧
        f (Fin.rev d) (Fin.rev c) (Fin.rev a) = f (Fin.rev d) (Fin.rev c) (Fin.rev b)) ∨
      (f (Fin.rev d) (Fin.rev b) (Fin.rev a) = f (Fin.rev d) (Fin.rev c) (Fin.rev a) ∧
        f (Fin.rev d) (Fin.rev c) (Fin.rev a) = f (Fin.rev d) (Fin.rev c) (Fin.rev b)) := by
  intro a b c d hab hbc hcd
  rcases hpack (Fin.rev d) (Fin.rev c) (Fin.rev b) (Fin.rev a)
      (Fin.rev_lt_rev.mpr hcd) (Fin.rev_lt_rev.mpr hbc) (Fin.rev_lt_rev.mpr hab) with
      ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inr (Or.inr ⟨e2.symm, e1.symm⟩)
  · exact Or.inr (Or.inl ⟨e2.symm, e1.symm⟩)
  · exact Or.inl ⟨e2.symm, e1.symm⟩

/-- Order reversal transports homogeneous cups and caps back to the original signotope. -/
private theorem rev_mono {f : Fin 16 → Fin 16 → Fin 16 → Bool} {k : ℕ} {t : Bool}
    (S : Finset (Fin 16)) (hcard : S.card = k)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      f (Fin.rev c) (Fin.rev b) (Fin.rev a) = t) :
    ∃ T : Finset (Fin 16), T.card = k ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c → f a b c = t := by
  classical
  refine ⟨S.image Fin.rev, by rw [Finset.card_image_of_injective S Fin.rev_injective, hcard], ?_⟩
  intro a ha b hb c hc hab hbc
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
  exact hS c' hc' b' hb' a' ha' (Fin.rev_lt_rev.mp hbc) (Fin.rev_lt_rev.mp hab)

/-- Order reversal transports consecutive-triple chains back to the original signotope. -/
private theorem rev_chain {f : Fin 16 → Fin 16 → Fin 16 → Bool} {t : Bool}
    (S : Finset (Fin 16))
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) →
      f (Fin.rev c) (Fin.rev b) (Fin.rev a) = t) :
    ∀ a ∈ S.image Fin.rev, ∀ b ∈ S.image Fin.rev, ∀ c ∈ S.image Fin.rev, a < b → b < c →
      (∀ x ∈ S.image Fin.rev, a < x → x < c → x = b) → f a b c = t := by
  classical
  intro a ha b hb c hc hab hbc hconsec
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
  have hcb : c' < b' := Fin.rev_lt_rev.mp hbc
  have hba : b' < a' := Fin.rev_lt_rev.mp hab
  refine hS c' hc' b' hb' a' ha' hcb hba ?_
  intro x hx hcx hxa
  have hfx : Fin.rev x = Fin.rev b' :=
    hconsec (Fin.rev x) (Finset.mem_image_of_mem Fin.rev hx)
      (Fin.rev_lt_rev.mpr hxa) (Fin.rev_lt_rev.mpr hcx)
  exact Fin.rev_injective hfx

/-- Order reversal transports shared-endpoint opposite consecutive chains back to the original signotope. -/
private theorem rev_joined {f : Fin 16 → Fin 16 → Fin 16 → Bool}
    (lo hi : Fin 16) (A B : Finset (Fin 16))
    (lr : lo < hi) (la : lo ∈ A) (lb : lo ∈ B) (ra : hi ∈ A) (rb : hi ∈ B)
    (bounds : ∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi)
    (neg : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
      (∀ x ∈ A, a < x → x < c → x = b) →
      f (Fin.rev c) (Fin.rev b) (Fin.rev a) = false)
    (pos : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
      (∀ x ∈ B, a < x → x < c → x = b) →
      f (Fin.rev c) (Fin.rev b) (Fin.rev a) = true)
    (total : A.card + B.card = 8) :
    ∃ lo' hi' : Fin 16, ∃ A' B' : Finset (Fin 16),
      lo' < hi' ∧ lo' ∈ A' ∧ lo' ∈ B' ∧ hi' ∈ A' ∧ hi' ∈ B' ∧
      (∀ x ∈ A' ∪ B', lo' ≤ x ∧ x ≤ hi') ∧
      (∀ a ∈ A', ∀ b ∈ A', ∀ c ∈ A', a < b → b < c →
        (∀ x ∈ A', a < x → x < c → x = b) → f a b c = false) ∧
      (∀ a ∈ B', ∀ b ∈ B', ∀ c ∈ B', a < b → b < c →
        (∀ x ∈ B', a < x → x < c → x = b) → f a b c = true) ∧
      A'.card + B'.card = 8 := by
  classical
  refine ⟨Fin.rev hi, Fin.rev lo, A.image Fin.rev, B.image Fin.rev,
    Fin.rev_lt_rev.mpr lr,
    Finset.mem_image_of_mem Fin.rev ra, Finset.mem_image_of_mem Fin.rev rb,
    Finset.mem_image_of_mem Fin.rev la, Finset.mem_image_of_mem Fin.rev lb,
    ?_, rev_chain A neg, rev_chain B pos, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxA
      have hb := bounds y (Finset.mem_union_left _ hy)
      exact ⟨Fin.rev_le_rev.mpr hb.2, Fin.rev_le_rev.mpr hb.1⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxB
      have hb := bounds y (Finset.mem_union_right _ hy)
      exact ⟨Fin.rev_le_rev.mpr hb.2, Fin.rev_le_rev.mpr hb.1⟩
  · rw [Finset.card_image_of_injective A Fin.rev_injective,
        Finset.card_image_of_injective B Fin.rev_injective, total]

/-- Pull back the abstract cup-cap theorem to any critical-size subset of Fin 16 via order embedding. -/
private theorem restrict_cup_cap
    (hcupcap : ∀ r s : ℕ,
      let N := (r + s).choose r + 1
      ∀ f : Fin N → Fin N → Fin N → Bool,
        (∀ a b c d : Fin N, a < b → b < c → c < d →
          (f a b c = f a b d ∧ f a b d = f a c d) ∨
          (f a b c = f a b d ∧ f a c d = f b c d) ∨
          (f a b d = f a c d ∧ f a c d = f b c d)) →
        (∃ C : Finset (Fin N), C.card = r + 2 ∧
          ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → f a b c = true) ∨
        (∃ D : Finset (Fin N), D.card = s + 2 ∧
          ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a < b → b < c → f a b c = false))
    {f : Fin 16 → Fin 16 → Fin 16 → Bool}
    (hpack : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (f a b c = f a b d ∧ f a b d = f a c d) ∨
      (f a b c = f a b d ∧ f a c d = f b c d) ∨
      (f a b d = f a c d ∧ f a c d = f b c d))
    (r s : ℕ) (W : Finset (Fin 16)) (hW : W.card = (r + s).choose r + 1) :
    (∃ C ⊆ W, C.card = r + 2 ∧
      ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → f a b c = true) ∨
    (∃ D ⊆ W, D.card = s + 2 ∧
      ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a < b → b < c → f a b c = false) := by
  let N := (r + s).choose r + 1
  let emb : Fin N ↪o Fin 16 := W.orderEmbOfFin hW
  let fW : Fin N → Fin N → Fin N → Bool := fun a b c => f (emb a) (emb b) (emb c)
  have hpackW : ∀ a b c d : Fin N, a < b → b < c → c < d →
      (fW a b c = fW a b d ∧ fW a b d = fW a c d) ∨
      (fW a b c = fW a b d ∧ fW a c d = fW b c d) ∨
      (fW a b d = fW a c d ∧ fW a c d = fW b c d) := fun a b c d hab hbc hcd =>
    hpack (emb a) (emb b) (emb c) (emb d)
      (emb.strictMono hab) (emb.strictMono hbc) (emb.strictMono hcd)
  rcases hcupcap r s fW hpackW with ⟨C, hCcard, hC⟩ | ⟨D, hDcard, hD⟩
  · left
    refine ⟨C.map emb.toEmbedding, ?_, by simpa using hCcard, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.orderEmbOfFin_mem W hW i
    · intro a ha b hb c hc hab hbc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hc
      exact hC i hi j hj k hk (emb.strictMono.lt_iff_lt.mp hab) (emb.strictMono.lt_iff_lt.mp hbc)
  · right
    refine ⟨D.map emb.toEmbedding, ?_, by simpa using hDcard, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.orderEmbOfFin_mem W hW i
    · intro a ha b hb c hc hab hbc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hc
      exact hD i hi j hj k hk (emb.strictMono.lt_iff_lt.mp hab) (emb.strictMono.lt_iff_lt.mp hbc)

/-- Every rank-three signotope of critical binomial size contains a homogeneous cup or cap. -/
def H1 : Prop :=
  ∀ r s : ℕ,
    let N := (r + s).choose r + 1
    ∀ f : Fin N → Fin N → Fin N → Bool,
      (∀ a b c d : Fin N, a < b → b < c → c < d →
        (f a b c = f a b d ∧ f a b d = f a c d) ∨
        (f a b c = f a b d ∧ f a c d = f b c d) ∨
        (f a b d = f a c d ∧ f a c d = f b c d)) →
      (∃ C : Finset (Fin N), C.card = r + 2 ∧
        ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → f a b c = true) ∨
      (∃ D : Finset (Fin N), D.card = s + 2 ∧
        ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a < b → b < c → f a b c = false)

/-- Every reflection-normalized, five-cup-free, six-cap-free, multi-scale saturated rank-three
signotope on Fin 16 admits shared-endpoint opposite consecutive chains summing to eight vertices. -/
def H2 : Prop :=
  ∀ f : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (f a b c = f a b d ∧ f a b d = f a c d) ∨
    (f a b c = f a b d ∧ f a c d = f b c d) ∨
    (f a b d = f a c d ∧ f a c d = f b c d)
  let mono (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → f a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → f a b c = t
  packet →
  (f 6 7 8 = f 7 8 9 ∨ (f 6 7 8 = true ∧ f 7 8 9 = false)) →
  (¬ ∃ U : Finset (Fin 16), U.card = 5 ∧ mono U true) →
  (¬ ∃ V : Finset (Fin 16), V.card = 6 ∧ mono V false) →
  (∀ W : Finset (Fin 16), W.card = 11 →
    ∃ D ⊆ W, D.card = 4 ∧ mono D false) →
  (∀ W : Finset (Fin 16), W.card = 7 →
    (∃ C ⊆ W, C.card = 4 ∧ mono C true) ∨
    (∃ D ⊆ W, D.card = 4 ∧ mono D false)) →
  ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card + B.card = 8

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 g hpack hapex
  let tail : Fin 16 → Fin 16 → Fin 16 → Bool := fun a b c => g a.succ b.succ c.succ
  have hpack16 : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (tail a b c = tail a b d ∧ tail a b d = tail a c d) ∨
      (tail a b c = tail a b d ∧ tail a c d = tail b c d) ∨
      (tail a b d = tail a c d ∧ tail a c d = tail b c d) := fun a b c d hab hbc hcd =>
    hpack a.succ b.succ c.succ d.succ (Fin.succ_lt_succ_iff.mpr hab)
      (Fin.succ_lt_succ_iff.mpr hbc) (Fin.succ_lt_succ_iff.mpr hcd)
  by_cases hcup5 : ∃ U : Finset (Fin 16), U.card = 5 ∧
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → tail a b c = true
  · obtain ⟨U, hUcard, hU⟩ := hcup5
    exact lift_cup5 hapex U hUcard hU
  · by_cases hcap6 : ∃ V : Finset (Fin 16), V.card = 6 ∧
        ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a < b → b < c → tail a b c = false
    · obtain ⟨V, hVcard, hV⟩ := hcap6
      exact lift_cap6 V hVcard hV
    · have solveNormalized : ∀ f : Fin 16 → Fin 16 → Fin 16 → Bool,
          (∀ a b c d : Fin 16, a < b → b < c → c < d →
            (f a b c = f a b d ∧ f a b d = f a c d) ∨
            (f a b c = f a b d ∧ f a c d = f b c d) ∨
            (f a b d = f a c d ∧ f a c d = f b c d)) →
          (f 6 7 8 = f 7 8 9 ∨ (f 6 7 8 = true ∧ f 7 8 9 = false)) →
          (¬ ∃ U : Finset (Fin 16), U.card = 5 ∧
            ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → f a b c = true) →
          (¬ ∃ V : Finset (Fin 16), V.card = 6 ∧
            ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a < b → b < c → f a b c = false) →
          ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
            lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
            (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
            (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
              (∀ x ∈ A, a < x → x < c → x = b) → f a b c = false) ∧
            (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
              (∀ x ∈ B, a < x → x < c → x = b) → f a b c = true) ∧
            A.card + B.card = 8 := by
        intro f hpf hnorm hno5 hno6
        have hsat11 : ∀ W : Finset (Fin 16), W.card = 11 →
            ∃ D ⊆ W, D.card = 4 ∧
              ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a < b → b < c → f a b c = false := by
          intro W hW
          have hW' : W.card = (3 + 2).choose 3 + 1 := by
            have hc : (3 + 2).choose 3 + 1 = 11 := by decide
            omega
          rcases restrict_cup_cap h1 hpf 3 2 W hW' with ⟨C, _, hCcard, hC⟩ | ⟨D, hDW, hDcard, hD⟩
          · exact False.elim (hno5 ⟨C, hCcard, hC⟩)
          · exact ⟨D, hDW, hDcard, hD⟩
        have hsat7 : ∀ W : Finset (Fin 16), W.card = 7 →
            (∃ C ⊆ W, C.card = 4 ∧
              ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → f a b c = true) ∨
            (∃ D ⊆ W, D.card = 4 ∧
              ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a < b → b < c → f a b c = false) := by
          intro W hW
          have hW' : W.card = (2 + 2).choose 2 + 1 := by
            have hc : (2 + 2).choose 2 + 1 = 7 := by decide
            omega
          exact restrict_cup_cap h1 hpf 2 2 W hW'
        exact h2 f hpf hnorm hno5 hno6 hsat11 hsat7
      have joined : ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
          lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
          (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
          (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
            (∀ x ∈ A, a < x → x < c → x = b) → tail a b c = false) ∧
          (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
            (∀ x ∈ B, a < x → x < c → x = b) → tail a b c = true) ∧
          A.card + B.card = 8 := by
        cases h678 : tail 6 7 8 <;> cases h789 : tail 7 8 9
        · exact solveNormalized tail hpack16 (Or.inl (h678.trans h789.symm)) hcup5 hcap6
        · let revtail : Fin 16 → Fin 16 → Fin 16 → Bool :=
            fun a b c => tail (Fin.rev c) (Fin.rev b) (Fin.rev a)
          have hpackRev := rev_packet hpack16
          have hnormRev : revtail 6 7 8 = revtail 7 8 9 ∨
              (revtail 6 7 8 = true ∧ revtail 7 8 9 = false) := by
            right
            have hr6 : Fin.rev (6 : Fin 16) = 9 := by decide
            have hr7 : Fin.rev (7 : Fin 16) = 8 := by decide
            have hr8 : Fin.rev (8 : Fin 16) = 7 := by decide
            have hr9 : Fin.rev (9 : Fin 16) = 6 := by decide
            exact ⟨by simpa [revtail, hr6, hr7, hr8] using h789,
                   by simpa [revtail, hr7, hr8, hr9] using h678⟩
          have hno5Rev : ¬ ∃ U : Finset (Fin 16), U.card = 5 ∧
              ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c → revtail a b c = true := by
            rintro ⟨U, hUcard, hU⟩
            exact hcup5 (rev_mono U hUcard hU)
          have hno6Rev : ¬ ∃ V : Finset (Fin 16), V.card = 6 ∧
              ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a < b → b < c → revtail a b c = false := by
            rintro ⟨V, hVcard, hV⟩
            exact hcap6 (rev_mono V hVcard hV)
          obtain ⟨lo, hi, A, B, lr, la, lb, ra, rb, bounds, neg, pos, total⟩ :=
            solveNormalized revtail hpackRev hnormRev hno5Rev hno6Rev
          exact rev_joined lo hi A B lr la lb ra rb bounds neg pos total
        · exact solveNormalized tail hpack16 (Or.inr ⟨h678, h789⟩) hcup5 hcap6
        · exact solveNormalized tail hpack16 (Or.inl (h678.trans h789.symm)) hcup5 hcap6
      obtain ⟨lo, hi, A, B, lr, la, lb, ra, rb, bounds, neg, pos, total⟩ := joined
      exact lift_chains hpack16 lo hi A B lr la lb ra rb bounds neg pos total

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R3
