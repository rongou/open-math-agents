import FormalConjectures.ErdosProblems.«707»
import Mathlib.Tactic

/-! Shorter proof that `{1, 2, 4, 8, 13}` embeds in no finite perfect difference set via Baer's polarity argument. -/
open Finset

namespace P

private lemma ec {α : Type*} [DecidableEq α] (T : Finset α) (f : α → α)
    (hm : ∀ x ∈ T, f x ∈ T) (hi : ∀ x ∈ T, f (f x) = x) (hn : ∀ x ∈ T, f x ≠ x) :
    Even T.card := by
  induction hn_eq : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [← hn_eq]
    · let T' := (T.erase (f x)).erase x
      have hx' : x ∈ T.erase (f x) := mem_erase.2 ⟨(hn x hx).symm, hx⟩
      have hcard : T'.card + 2 = T.card := by
        have h1 := card_erase_add_one hx'
        have h2 := card_erase_add_one (hm x hx)
        dsimp [T']; omega
      have hev : Even T'.card := ih T'.card (by omega) T'
        (fun z hz => by
          rcases mem_erase.1 hz with ⟨hzx, hz'⟩
          rcases mem_erase.1 hz' with ⟨hzfx, hzT⟩
          refine mem_erase.2 ⟨fun e => hzfx (by rw [← hi z hzT, e]),
            mem_erase.2 ⟨fun e => hzx (by rw [← hi z hzT, e, hi x hx]), hm z hzT⟩⟩)
        (fun z hz => hi z (mem_of_mem_erase (mem_of_mem_erase hz)))
        (fun z hz => hn z (mem_of_mem_erase (mem_of_mem_erase hz))) rfl
      rw [← hn_eq, ← hcard]; exact hev.add (by decide)

private lemma nc {v k : ℕ} (hk0 : 0 < k) (hkv : k < v) : (k : ZMod v) ≠ 0 := fun h0 =>
  absurd (Nat.le_of_dvd hk0 ((ZMod.natCast_eq_zero_iff k v).1 h0)) (by omega)

end P

theorem OMA.solution : type_of% @Erdos707.erdos_707.variants.counterexample_mian_chowla := by
  open P in
  rintro A rfl
  refine ⟨(by simp : ({1, 2, 4, 8, 13} : Set ℕ).Finite).to_subtype, ?_, ?_⟩
  · have hdec : ∀ a ∈ ({1, 2, 4, 8, 13} : Finset ℕ), ∀ b ∈ ({1, 2, 4, 8, 13} : Finset ℕ),
        ∀ c ∈ ({1, 2, 4, 8, 13} : Finset ℕ), ∀ d ∈ ({1, 2, 4, 8, 13} : Finset ℕ),
        a + c = b + d → (a = b ∧ c = d) ∨ (a = d ∧ c = b) := by decide
    exact fun a ha b hb c hc d hd h =>
      hdec a (by simpa using ha) b (by simpa using hb) c (by simpa using hc) d (by simpa using hd) h
  · intro B v hv hAB hPDS
    classical
    have : NeZero v := ⟨by omega⟩
    have hinj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, (b₁ : ZMod v) = b₂ → b₁ = b₂ := fun b₁ hb₁ b₂ hb₂ heq => by
      by_contra hne
      exact hPDS.mapsTo (x := (b₁, b₂)) (Set.mem_offDiag.2 ⟨hb₁, hb₂, hne⟩) (sub_eq_zero.2 heq)
    let S : Finset (ZMod v) := univ.filter fun x => ∃ b ∈ B, (b : ZMod v) = x
    have hmem : ∀ b ∈ B, (b : ZMod v) ∈ S := fun b hb =>
      mem_filter.2 ⟨mem_univ _, b, hb, rfl⟩
    have huniq : ∀ d : ZMod v, d ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a - b = d ∧
        ∀ a' ∈ S, ∀ b' ∈ S, a' ≠ b' → a' - b' = d → a' = a ∧ b' = b := by
      intro d hd
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hdiff⟩ := hPDS.surjOn hd
      refine ⟨a, hmem a ha, b, hmem b hb, fun h => hab (hinj a ha b hb h), hdiff, ?_⟩
      intro x hx y hy hxy hxyd
      obtain ⟨a', ha', rfl⟩ := (mem_filter.1 hx).2
      obtain ⟨b', hb', rfl⟩ := (mem_filter.1 hy).2
      have heq := hPDS.injOn (x₁ := (a', b')) (x₂ := (a, b))
        (Set.mem_offDiag.2 ⟨ha', hb', fun h => hxy (congrArg Nat.cast h)⟩)
        (Set.mem_offDiag.2 ⟨ha, hb, hab⟩) (hxyd.trans hdiff.symm)
      exact ⟨congrArg Nat.cast (congrArg Prod.fst heq), congrArg Nat.cast (congrArg Prod.snd heq)⟩
    have hcard_eq : S.card * (S.card - 1) = v - 1 := by
      have hbij : S.offDiag.card = (univ.erase (0 : ZMod v)).card :=
        card_bij (fun p _ => p.1 - p.2)
          (fun p hp => mem_erase.2 ⟨sub_ne_zero.2 (mem_offDiag.1 hp).2.2, mem_univ _⟩)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            rcases mem_offDiag.1 hp₁ with ⟨h1a, h1b, h1ne⟩
            rcases mem_offDiag.1 hp₂ with ⟨h2a, h2b, h2ne⟩
            obtain ⟨_, _, _, _, _, _, hu⟩ := huniq (p₁.1 - p₁.2) (sub_ne_zero.2 h1ne)
            have e1 := hu p₁.1 h1a p₁.2 h1b h1ne rfl
            have e2 := hu p₂.1 h2a p₂.2 h2b h2ne heq.symm
            exact Prod.ext (e1.1.trans e2.1.symm) (e1.2.trans e2.2.symm))
          (fun d hd => by
            obtain ⟨a, ha, b, hb, hab, hdiff, _⟩ := huniq d (mem_erase.1 hd).1
            exact ⟨(a, b), mem_offDiag.2 ⟨ha, hb, hab⟩, hdiff⟩)
      have hoff : S.card * (S.card - 1) = S.offDiag.card := by
        rw [offDiag_card]; rcases S.card with _ | k <;> simp [Nat.succ_mul, Nat.mul_succ]
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at hbij
      omega
    have hcard5 : 5 ≤ S.card := by
      let Af : Finset ℕ := {1, 2, 4, 8, 13}
      have hAf : ∀ x ∈ Af, x ∈ B := fun x hx => hAB (by simpa [Af] using hx)
      have hsub : Af.image (Nat.cast : ℕ → ZMod v) ⊆ S := fun z hz => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz; exact hmem x (hAf x hx)
      have hc : (Af.image (Nat.cast : ℕ → ZMod v)).card = 5 := by
        rw [card_image_of_injOn fun x₁ hx₁ x₂ hx₂ e => hinj x₁ (hAf x₁ hx₁) x₂ (hAf x₂ hx₂) e]
        decide
      exact hc ▸ card_le_card hsub
    set q := S.card - 1
    have hq_card : S.card = q + 1 := by omega
    have hv_eq : v = q ^ 2 + q + 1 := by
      have : (q + 1) * q = v - 1 := hq_card ▸ hcard_eq
      have : (q + 1) * q + 1 = v := by omega
      nlinarith
    have hv_ge : 21 ≤ v := by nlinarith
    have hv_odd : Odd v := by rcases Nat.even_mul_succ_self q with ⟨m, hm⟩; exact ⟨m, by nlinarith⟩
    obtain ⟨u, hu⟩ : IsUnit (2 : ZMod v) := by
      simpa using (ZMod.isUnit_iff_coprime 2 v).2 (Nat.coprime_two_left.2 hv_odd)
    let L (y : ZMod v) : Finset (ZMod v) := S.image (· + y)
    have memL {y x : ZMod v} : x ∈ L y ↔ x - y ∈ S :=
      ⟨fun h => by obtain ⟨s, hs, rfl⟩ := mem_image.1 h; simpa using hs,
       fun h => mem_image.2 ⟨x - y, h, sub_add_cancel x y⟩⟩
    have cardL (y : ZMod v) : (L y).card = q + 1 := by
      rw [card_image_of_injective _ (add_left_injective y), hq_card]
    let Abs : Finset (ZMod v) := S.image fun s => (↑(u⁻¹) : ZMod v) * s
    have memAbs {x : ZMod v} : x ∈ Abs ↔ (2 : ZMod v) * x ∈ S := by
      constructor
      · intro h; obtain ⟨s, hs, rfl⟩ := mem_image.1 h
        rwa [← hu, ← mul_assoc, Units.mul_inv, one_mul]
      · intro h; refine mem_image.2 ⟨2 * x, h, ?_⟩
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    have cardAbs : Abs.card = q + 1 := by
      rw [card_image_of_injective _ fun a b e => by
        simpa [← mul_assoc] using congrArg ((u : ZMod v) * ·) e, hq_card]
    have hline_uniq : ∀ {x₁ x₂ : ZMod v}, x₁ ≠ x₂ →
        ∃ y, x₁ ∈ L y ∧ x₂ ∈ L y ∧ ∀ y', x₁ ∈ L y' → x₂ ∈ L y' → y' = y := by
      intro x₁ x₂ hx
      obtain ⟨a, ha, b, hb, _, hd, hu'⟩ := huniq (x₁ - x₂) (sub_ne_zero.2 hx)
      refine ⟨x₁ - a, memL.2 (by convert ha using 1; ring), memL.2 (by convert hb using 1; linear_combination hd),
        fun y' h1 h2 => ?_⟩
      obtain ⟨e, _⟩ := hu' (x₁ - y') (memL.1 h1) (x₂ - y') (memL.1 h2)
        (fun h => hx (by linear_combination h)) (by ring)
      linear_combination -e
    have habs_inter : ∀ {y : ZMod v}, -(2 : ZMod v) * y ∈ S → L y ∩ Abs = {-y} := by
      intro y hy; ext p; simp only [mem_inter, memL, memAbs, mem_singleton]
      refine ⟨fun ⟨hpy, h2p⟩ => ?_, fun h => by subst h; exact ⟨by convert hy using 1; ring, by convert hy using 1; ring⟩⟩
      by_contra hne
      have hsn : p + y ≠ 0 := fun h => hne (by linear_combination h)
      obtain ⟨_, _, _, _, _, _, hu'⟩ := huniq (p + y) hsn
      have e1 := hu' (p - y) hpy (-(2 : ZMod v) * y) hy (fun h => hsn (by linear_combination h)) (by ring)
      have e2 := hu' (2 * p) h2p (p - y) hpy (fun h => hsn (by linear_combination h)) (by ring)
      exact hne (by linear_combination -(e1.1.trans e2.1.symm))
    have hnon_abs_even : ∀ {y : ZMod v}, -(2 : ZMod v) * y ∉ S → Even (L y \ Abs).card := by
      intro y hy
      have hne0 : ∀ p ∈ L y, p + y ≠ 0 := fun p hp h0 =>
        hy (by convert memL.1 hp using 1; linear_combination -h0)
      have hpart : ∀ p, p + y ≠ 0 → ∃ p' ∈ L y, p' + p ∈ S ∧ ∀ q ∈ L y, q + p ∈ S → q = p' := by
        intro p hp
        obtain ⟨a, ha, b, hb, _, hd, hu'⟩ := huniq (p + y) hp
        refine ⟨b + y, memL.2 (by convert hb using 1; ring), by convert ha using 1; linear_combination -hd,
          fun r hr1 hr2 => ?_⟩
        have e := (hu' (r + p) hr2 (r - y) (memL.1 hr1) (fun h => hp (by linear_combination h)) (by ring)).2
        linear_combination e
      let f : ZMod v → ZMod v := fun p => if h : p + y ≠ 0 then Classical.choose (hpart p h) else p
      have hf : ∀ p ∈ L y, f p ∈ L y ∧ f p + p ∈ S ∧ ∀ r ∈ L y, r + p ∈ S → r = f p := fun p hp => by
        simp only [f, dif_pos (hne0 p hp)]; exact Classical.choose_spec (hpart p (hne0 p hp))
      have hinv : ∀ p ∈ L y, f (f p) = p := fun p hp => by
        obtain ⟨hfp, hsum, _⟩ := hf p hp
        exact ((hf (f p) hfp).2.2 p hp (by convert hsum using 1; ring)).symm
      have hfix : ∀ p ∈ L y, f p = p ↔ p ∈ Abs := fun p hp =>
        ⟨fun e => memAbs.2 (by convert (hf p hp).2.1 using 1; rw [e]; ring),
         fun h => ((hf p hp).2.2 p hp (by convert memAbs.1 h using 1; ring)).symm⟩
      refine ec (L y \ Abs) f
        (fun p hp => by
          rcases mem_sdiff.1 hp with ⟨hpL, hpA⟩
          have hfpL := (hf p hpL).1
          refine mem_sdiff.2 ⟨hfpL, fun hfpA => hpA ?_⟩
          have e := (hfix (f p) hfpL).2 hfpA
          rw [hinv p hpL] at e; exact e ▸ hfpA)
        (fun p hp => hinv p (mem_sdiff.1 hp).1)
        (fun p hp e => (mem_sdiff.1 hp).2 ((hfix p (mem_sdiff.1 hp).1).1 e))
    have hS_elt (k : ℕ) (hk : k ∈ ({1, 2, 4, 8, 13} : Set ℕ)) : (k : ZMod v) ∈ S := hmem k (hAB hk)
    have h1S : (1 : ZMod v) ∈ S := by simpa using hS_elt 1 (by simp)
    have h2S : (2 : ZMod v) ∈ S := by simpa using hS_elt 2 (by simp)
    have h4S : (4 : ZMod v) ∈ S := by simpa using hS_elt 4 (by simp)
    have h8S : (8 : ZMod v) ∈ S := by simpa using hS_elt 8 (by simp)
    have h13S : (13 : ZMod v) ∈ S := by simpa using hS_elt 13 (by simp)
    have ha1 : (1 : ZMod v) ∈ Abs := memAbs.2 (by convert h2S using 1; ring)
    have ha2 : (2 : ZMod v) ∈ Abs := memAbs.2 (by convert h4S using 1; ring)
    have ha4 : (4 : ZMod v) ∈ Abs := memAbs.2 (by convert h8S using 1; ring)
    have hl0 {x : ZMod v} (hx : x ∈ S) : x ∈ L 0 := memL.2 (by simpa using hx)
    have hne1 : (1 : ZMod v) ≠ 0 := by simpa using nc (v := v) (k := 1) (by omega) (by omega)
    have hne2 : (2 : ZMod v) ≠ 0 := by simpa using nc (v := v) (k := 2) (by omega) (by omega)
    have hne3 : (3 : ZMod v) ≠ 0 := by simpa using nc (v := v) (k := 3) (by omega) (by omega)
    have hne12 : (12 : ZMod v) ≠ 0 := by simpa using nc (v := v) (k := 12) (by omega) (by omega)
    have hcard3 : 3 ≤ (L 0 ∩ Abs).card := by
      have hsub : ({1, 2, 4} : Finset (ZMod v)) ⊆ L 0 ∩ Abs := fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_inter.2 ⟨hl0 h1S, ha1⟩
        · exact mem_inter.2 ⟨hl0 h2S, ha2⟩
        · exact mem_inter.2 ⟨hl0 h4S, ha4⟩
      have hc : ({1, 2, 4} : Finset (ZMod v)).card = 3 := by
        have h12 : (1 : ZMod v) ≠ 2 := fun h => hne1 (by linear_combination -h)
        have h14 : (1 : ZMod v) ≠ 4 := fun h => hne3 (by linear_combination -h)
        have h24 : (2 : ZMod v) ≠ 4 := fun h => hne2 (by linear_combination -h)
        rw [card_insert_of_notMem (by simp [h12, h14]),
          card_insert_of_notMem (by simp [h24]), card_singleton]
      exact hc ▸ card_le_card hsub
    rcases Nat.even_or_odd q with ⟨kq, hq_even⟩ | ⟨kq, hq_odd⟩
    · have hline_pos : ∀ y : ZMod v, 1 ≤ (L y ∩ Abs).card := fun y => by
        by_cases hy : -(2 : ZMod v) * y ∈ S
        · rw [habs_inter hy]; simp
        · have htot := card_inter_add_card_sdiff (L y) Abs
          rw [cardL] at htot
          rcases hnon_abs_even hy with ⟨m, hm⟩; omega
      have h8A : (8 : ZMod v) ∈ Abs := by
        by_contra h8nA
        let Y : Finset (ZMod v) := univ.filter fun y => (8 : ZMod v) ∈ L y
        have hYcard : Y.card = q + 1 := by
          have : Y.card = S.card := card_bij (fun y _ => (8 : ZMod v) - y)
            (fun y hy => memL.1 (mem_filter.1 hy).2)
            (fun _ _ _ _ e => by linear_combination -e)
            (fun s hs => ⟨8 - s, mem_filter.2 ⟨mem_univ _, memL.2 (by convert hs using 1; ring)⟩, by ring⟩)
          rw [this, hq_card]
        have hbiU : Y.biUnion (fun y => L y ∩ Abs) = Abs := by
          ext a; simp only [mem_biUnion, mem_inter, Y, mem_filter, mem_univ, true_and]
          refine ⟨fun ⟨_, _, _, ha⟩ => ha, fun ha => ?_⟩
          obtain ⟨y, h8y, hay, _⟩ := hline_uniq fun e : (8 : ZMod v) = a => h8nA (e ▸ ha)
          exact ⟨y, h8y, hay, ha⟩
        have hdisj : (Y : Set (ZMod v)).PairwiseDisjoint fun y => L y ∩ Abs := fun y₁ hy₁ y₂ hy₂ hne => by
          rw [Function.onFun, disjoint_left]; intro a ha1 ha2
          obtain ⟨_, _, _, hu'⟩ := hline_uniq fun e : (8 : ZMod v) = a => h8nA (e ▸ (mem_inter.1 ha1).2)
          exact hne ((hu' y₁ (mem_filter.1 hy₁).2 (mem_inter.1 ha1).1).trans
            (hu' y₂ (mem_filter.1 hy₂).2 (mem_inter.1 ha2).1).symm)
        have hsum : ∑ y ∈ Y, (L y ∩ Abs).card = ∑ _ ∈ Y, 1 := by
          rw [← card_biUnion hdisj, hbiU, cardAbs, sum_const, smul_eq_mul, mul_one, hYcard]
        have h0Y : (0 : ZMod v) ∈ Y := mem_filter.2 ⟨mem_univ _, hl0 h8S⟩
        have h1 := ((sum_eq_sum_iff_of_le fun y _ => hline_pos y).1 hsum.symm 0 h0Y).symm
        omega
      have h16S : (16 : ZMod v) ∈ S := by convert memAbs.1 h8A using 1; ring
      obtain ⟨_, _, _, _, _, _, hu3⟩ := huniq 3 hne3
      have e1 := hu3 16 h16S 13 h13S (fun h => hne3 (by linear_combination h)) (by ring)
      have e2 := hu3 4 h4S 1 h1S (fun h => hne3 (by linear_combination h)) (by ring)
      exact hne12 (by linear_combination e1.1.trans e2.1.symm)
    · let Y : Finset (ZMod v) := univ.filter fun y => (1 : ZMod v) ∈ L y ∧ y ≠ -1
      have hYcard : Y.card = q := by
        have hbij : Y.card = (S.erase (2 : ZMod v)).card := card_bij (fun y _ => (1 : ZMod v) - y)
          (fun y hy => by
            rcases (mem_filter.1 hy).2 with ⟨h1L, hyne⟩
            exact mem_erase.2 ⟨fun e => hyne (by linear_combination -e), memL.1 h1L⟩)
          (fun _ _ _ _ e => by linear_combination -e)
          (fun s hs => by
            rcases mem_erase.1 hs with ⟨hsne, hsS⟩
            exact ⟨1 - s, mem_filter.2 ⟨mem_univ _, memL.2 (by convert hsS using 1; ring),
              fun e => hsne (by linear_combination -e)⟩, by ring⟩)
        rw [hbij, card_erase_of_mem h2S, hq_card]; omega
      have hge1 : ∀ y ∈ Y, 1 ≤ ((L y ∩ Abs).erase 1).card := fun y hy => by
        rcases (mem_filter.1 hy).2 with ⟨h1L, hyne⟩
        have h1in : (1 : ZMod v) ∈ L y ∩ Abs := mem_inter.2 ⟨h1L, ha1⟩
        have hnot_tan : -(2 : ZMod v) * y ∉ S := fun htan => by
          rw [habs_inter htan] at h1in
          exact hyne (by linear_combination mem_singleton.1 h1in)
        have htot := card_inter_add_card_sdiff (L y) Abs
        rw [cardL] at htot
        have hpos : 1 ≤ (L y ∩ Abs).card := card_pos.2 ⟨1, h1in⟩
        have her := card_erase_of_mem h1in
        rcases hnon_abs_even hnot_tan with ⟨m, hm⟩; omega
      have hbiU : Y.biUnion (fun y => (L y ∩ Abs).erase 1) = Abs.erase 1 := by
        ext a; simp only [mem_biUnion, mem_erase, mem_inter, Y, mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨_, _, hane, _, haA⟩ => ⟨hane, haA⟩, fun ⟨hane, haA⟩ => ?_⟩
        obtain ⟨y, h1y, hay, _⟩ := hline_uniq (Ne.symm hane)
        have hyne : y ≠ -1 := fun h => by
          subst h
          have ha_in : a ∈ L (-1) ∩ Abs := mem_inter.2 ⟨hay, haA⟩
          rw [habs_inter (by convert h2S using 1; ring)] at ha_in
          exact hane (by simpa using mem_singleton.1 ha_in)
        exact ⟨y, ⟨h1y, hyne⟩, hane, hay, haA⟩
      have hdisj : (Y : Set (ZMod v)).PairwiseDisjoint fun y => (L y ∩ Abs).erase 1 := fun y₁ hy₁ y₂ hy₂ hne => by
        rw [Function.onFun, disjoint_left]; intro a ha1' ha2'
        obtain ⟨_, _, _, hu'⟩ := hline_uniq (Ne.symm (mem_erase.1 ha1').1)
        exact hne ((hu' y₁ (mem_filter.1 hy₁).2.1 (mem_inter.1 (mem_erase.1 ha1').2).1).trans
          (hu' y₂ (mem_filter.1 hy₂).2.1 (mem_inter.1 (mem_erase.1 ha2').2).1).symm)
      have hsum : ∑ y ∈ Y, ((L y ∩ Abs).erase 1).card = ∑ _ ∈ Y, 1 := by
        rw [← card_biUnion hdisj, hbiU, card_erase_of_mem ha1, cardAbs,
          sum_const, smul_eq_mul, mul_one, hYcard]; omega
      have h0Y : (0 : ZMod v) ∈ Y := mem_filter.2 ⟨mem_univ _, hl0 h1S,
        fun e => hne1 (by linear_combination e)⟩
      have h1 := ((sum_eq_sum_iff_of_le hge1).1 hsum.symm 0 h0Y).symm
      have her := card_erase_of_mem (mem_inter.2 ⟨hl0 h1S, ha1⟩)
      omega
