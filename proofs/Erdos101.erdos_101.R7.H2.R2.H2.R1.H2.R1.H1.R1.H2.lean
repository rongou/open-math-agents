import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Air-crypto

/-!
# Separating ordered quadruples by three cuts

Rank the vertices and divide their ranks into a fixed number of consecutive
blocks. Linearity injects every quadruple with two adjacent vertices in one
block into a pair consisting of a rank and a short positive gap. This loses at
most half the prescribed quadratic density. One pattern of the two middle blocks then
retains a fixed share of the remaining quadruples. The minima of the three
right-hand coordinate sets give the cuts.
-/

namespace OrderedQuadrupleCuts
open Finset

theorem separated_quadruple_bound
    (δ : ℝ) (hδ : 0 < δ) (C : ℕ) (hCδ : 4 < (C : ℝ) * δ) :
    ∀ (n : ℕ) (X : Finset ℝ) (E : Finset (ℝ × ℝ)) (y z : ℝ × ℝ → ℝ),
    C ≤ n → X.card ≤ n → E ⊆ X ×ˢ X →
    (∀ e ∈ E, y e ∈ X ∧ z e ∈ X ∧ e.1 < y e ∧ y e < z e ∧ z e < e.2) →
    (∀ e ∈ E, ∀ d ∈ E, e ≠ d →
      (({e.1, y e, z e, e.2} : Finset ℝ) ∩ {d.1, y d, z d, d.2}).card ≤ 1) →
    δ * (n : ℝ)^2 ≤ E.card →
    ∃ a b c : ℝ, a < b ∧ b < c ∧ (δ / (2 * (C : ℝ)^2)) * (n : ℝ)^2 ≤
      ((E.filter (fun e => e.1 < a ∧ a ≤ y e ∧ y e < b ∧
        b ≤ z e ∧ z e < c ∧ c ≤ e.2)).card : ℝ) := by
  classical
  have hCpos : 0 < C := by
    by_contra! h
    have he : C = 0 := by omega
    norm_num [he] at hCδ
  let η := δ / (2 * (C : ℝ)^2)
  intro n X E y z hn hX hE hyz hlin hdens
  have hnpos : 0 < n := hCpos.trans_le hn
  let L := n / C + 1
  have hL : 0 < L := by simp [L]
  have hLC : n < L * C := by
    have hmod := Nat.mod_lt n hCpos
    have hdiv := Nat.mod_add_div n C
    dsimp [L]
    rw [Nat.add_mul, Nat.mul_comm (n / C)]
    omega
  have hLlim : L * C ≤ 2 * n := by
    dsimp [L]
    rw [Nat.add_mul]
    have hdiv := Nat.div_mul_le_self n C
    omega
  let r : ℝ → ℕ := fun t => if ht : t ∈ X then ((X.orderIsoOfFin rfl).symm ⟨t,ht⟩).val else 0
  have hr_lt (t : ℝ) (ht : t ∈ X) : r t < n := by
    dsimp [r]
    rw [dif_pos ht]
    exact ((X.orderIsoOfFin rfl).symm ⟨t,ht⟩).isLt.trans_le hX
  have hr_order {t u : ℝ} (ht : t ∈ X) (hu : u ∈ X) : r t < r u ↔ t < u := by
    dsimp [r]
    rw [dif_pos ht, dif_pos hu]
    exact (X.orderIsoOfFin rfl).symm.lt_iff_lt
  have hr_inj {t u : ℝ} (ht : t ∈ X) (hu : u ∈ X) (heq : r t = r u) : t = u := by
    rcases lt_trichotomy t u with hl | he | hg
    · exact False.elim (((hr_order ht hu).2 hl).ne heq)
    · exact he
    · exact False.elim (((hr_order hu ht).2 hg).ne heq.symm)
  let v (e : ℝ × ℝ) (i : Fin 4) : ℝ := ![e.1, y e, z e, e.2] i
  let row (e : ℝ × ℝ) : Finset ℝ := {e.1, y e, z e, e.2}
  have hv (e : ℝ × ℝ) (i : Fin 4) : v e i ∈ row e := by
    fin_cases i <;> simp [v,row]
  have hvX {e : ℝ × ℝ} (he : e ∈ E) (i : Fin 4) : v e i ∈ X := by
    have he' := mem_product.mp (hE he)
    have hh := hyz e he
    fin_cases i
    · exact he'.1
    · exact hh.1
    · exact hh.2.1
    · exact he'.2
  have hstep {e : ℝ × ℝ} (he : e ∈ E) (i : Fin 3) :
      v e i.castSucc < v e i.succ := by
    have hh := hyz e he
    fin_cases i
    · exact hh.2.2.1
    · exact hh.2.2.2.1
    · exact hh.2.2.2.2
  let B (e : ℝ × ℝ) (i : Fin 4) := r (v e i) / L
  have hBlt {e : ℝ × ℝ} (he : e ∈ E) (i : Fin 4) : B e i < C :=
    (Nat.div_lt_iff_lt_mul hL).mpr ((hr_lt _ (hvX he i)).trans (by simpa only [Nat.mul_comm] using hLC))
  let bad := E.filter fun e => ∃ i : Fin 3, B e i.castSucc = B e i.succ
  let good := E.filter fun e => ¬∃ i : Fin 3, B e i.castSucc = B e i.succ
  have hbadE (e) (he : e ∈ bad) : e ∈ E := (mem_filter.mp he).1
  have hgoodE (e) (he : e ∈ good) : e ∈ E := (mem_filter.mp he).1
  have bad_witness (e : ℝ × ℝ) (he : e ∈ bad) :
      ∃ i : Fin 3, B e i.castSucc = B e i.succ := (mem_filter.mp he).2
  let j (e : ℝ × ℝ) : Fin 3 := if h : e ∈ bad then Classical.choose (bad_witness e h) else 0
  have hj (e) (he : e ∈ bad) :
      B e (j e).castSucc = B e (j e).succ := by
    dsimp [j]
    rw [dif_pos he]
    exact Classical.choose_spec (bad_witness e he)
  let pair (e : ℝ × ℝ) : ℕ × ℕ :=
    (r (v e (j e).castSucc), r (v e (j e).succ) - r (v e (j e).castSucc))
  have hnear (e) (he : e ∈ bad) :
      pair e ∈ (range n) ×ˢ (range L) := by
    have hEx := hbadE e he
    apply mem_product.mpr
    refine ⟨mem_range.mpr (hr_lt _ (hvX hEx _)), mem_range.mpr ?_⟩
    let p := r (v e (j e).castSucc)
    let q := r (v e (j e).succ)
    have hsame : p / L = q / L := hj e he
    have ha := Nat.mod_add_div p L
    have hb := Nat.mod_add_div q L
    rw [← hsame] at hb
    have hqa := Nat.mod_lt q hL
    change q - p < L
    omega
  have hinj : Set.InjOn pair (↑bad : Set (ℝ × ℝ)) := by
    intro e he d hd heq
    have hEb := hbadE e (mem_coe.mp he)
    have hEd := hbadE d (mem_coe.mp hd)
    have hlt₁ := (hr_order (hvX hEb _) (hvX hEb _)).2 (hstep hEb (j e))
    have hlt₂ := (hr_order (hvX hEd _) (hvX hEd _)).2 (hstep hEd (j d))
    have hfirst := congrArg Prod.fst heq
    have hsecond := congrArg Prod.snd heq
    dsimp [pair] at hfirst hsecond
    have hleft := hr_inj (hvX hEb _) (hvX hEd _) hfirst
    have hright : v e (j e).succ = v d (j d).succ := hr_inj (hvX hEb _) (hvX hEd _) (by omega)
    by_contra hne
    have hab : ({v e (j e).castSucc, v e (j e).succ} : Finset ℝ) ⊆ row e ∩ row d := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
      exact ⟨⟨hv e _, hleft ▸ hv d _⟩, hv e _, hright ▸ hv d _⟩
    have hcard := card_le_card hab
    rw [card_pair (hstep hEb (j e)).ne] at hcard
    have hh : (row e ∩ row d).card ≤ 1 := hlin e hEb d hEd hne
    omega
  have hbad : bad.card ≤ n * L := by
    have hh := card_le_card_of_injOn pair hnear hinj
    simpa using hh
  have hpart : bad.card + good.card = E.card :=
    card_filter_add_card_filter_not (fun e => ∃ i : Fin 3, B e i.castSucc = B e i.succ)
  have hbadR : (bad.card : ℝ) * C ≤ 2 * (n : ℝ)^2 := by
    have h₁ : (bad.card : ℝ) ≤ (n : ℝ) * L := by exact_mod_cast hbad
    have h₂ : (L : ℝ) * C ≤ 2 * (n : ℝ) := by exact_mod_cast hLlim
    calc
      _ ≤ ((n : ℝ) * L) * C := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = (n : ℝ) * ((L : ℝ) * C) := mul_assoc _ _ _
      _ ≤ (n : ℝ) * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hCR : 0 < (C : ℝ) := by exact_mod_cast hCpos
  have hbadR' : (bad.card : ℝ) ≤ δ * (n : ℝ)^2 / 2 := by
    apply (mul_le_mul_iff_right₀ hCR).mp
    have h := mul_le_mul_of_nonneg_right hCδ.le (sq_nonneg (n : ℝ))
    nlinarith only [h,hbadR]
  have hgood : δ * (n : ℝ)^2 / 2 ≤ good.card := by
    have hs : (bad.card : ℝ) + good.card = E.card := by exact_mod_cast hpart
    linarith
  let code (e : ℝ × ℝ) : Fin 2 → Fin C := fun i =>
    if he : e ∈ E then ⟨B e i.succ.castSucc, hBlt he i.succ.castSucc⟩ else ⟨0,hCpos⟩
  have hcode (e) (he : e ∈ E) (i : Fin 2) : (code e i).val = B e i.succ.castSucc := by
    simp [code,he]
  let fib (κ : Fin 2 → Fin C) := good.filter fun e => code e = κ
  obtain ⟨κ, -, hκ⟩ := exists_max_image (univ : Finset (Fin 2 → Fin C))
    (fun c => (fib c).card) ⟨fun _ => ⟨0,hCpos⟩, mem_univ _⟩
  have hfib : good.card ≤ C^2 * (fib κ).card := by
    calc
      _ = ∑ c : Fin 2 → Fin C, (fib c).card :=
        card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
      _ ≤ ∑ _c : Fin 2 → Fin C, (fib κ).card := sum_le_sum hκ
      _ = _ := by simp
  have hfibR : (good.card : ℝ) ≤ (C : ℝ)^2 * (fib κ).card := by exact_mod_cast hfib
  have hmany : η * (n : ℝ)^2 ≤ (fib κ).card := by
    have hC2 : 0 < (C : ℝ)^2 := by positivity
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [hgood,hfibR]
  have hnon : (fib κ).Nonempty := by
    apply card_pos.mp
    have hposη : 0 < η := by dsimp [η]; positivity
    exact_mod_cast lt_of_lt_of_le (mul_pos hposη (sq_pos_of_pos hnR)) hmany
  let G := fib κ
  let a := (G.image y).min' (hnon.image _)
  let b := (G.image z).min' (hnon.image _)
  let c := (G.image Prod.snd).min' (hnon.image _)
  obtain ⟨ea,ha,hea⟩ := mem_image.mp (min'_mem (G.image y) (hnon.image _))
  obtain ⟨eb,hb,heb⟩ := mem_image.mp (min'_mem (G.image z) (hnon.image _))
  obtain ⟨ec,hc,hec⟩ := mem_image.mp (min'_mem (G.image Prod.snd) (hnon.image _))
  have hin (e) (he : e ∈ G) : e ∈ good := (mem_filter.mp he).1
  have hbcode (e) (he : e ∈ G) (i : Fin 2) : B e i.succ.castSucc = (κ i).val := by
    rw [← hcode e (hgoodE e (hin e he)), (mem_filter.mp he).2]
  have hstrict (e) (he : e ∈ G) (i : Fin 3) : B e i.castSucc < B e i.succ := by
    have he' := hgoodE e (hin e he)
    have hmono : B e i.castSucc ≤ B e i.succ :=
      Nat.div_le_div_right ((hr_order (hvX he' _) (hvX he' _)).2 (hstep he' i)).le
    exact lt_of_le_of_ne hmono fun h => (mem_filter.mp (hin e he)).2 ⟨i,h⟩
  have hsep (e f) (he : e ∈ G) (hf : f ∈ G) (i : Fin 3) :
      v e i.castSucc < v f i.succ := by
    have he' := hgoodE e (hin e he)
    have hf' := hgoodE f (hin f hf)
    have hleft : B e (1 : Fin 4) = B f (1 : Fin 4) :=
      (hbcode e he 0).trans (hbcode f hf 0).symm
    have hright : B e (2 : Fin 4) = B f (2 : Fin 4) :=
      (hbcode e he 1).trans (hbcode f hf 1).symm
    have hlt : B e i.castSucc < B f i.succ := by
      fin_cases i
      · exact (hstrict e he 0).trans_eq hleft
      · exact (hstrict e he 1).trans_eq hright
      · exact lt_of_eq_of_lt hright (hstrict f hf 2)
    apply (hr_order (hvX he' _) (hvX hf' _)).1
    by_contra! h
    exact (Nat.not_le_of_lt hlt) (Nat.div_le_div_right h)
  have hsepG (e) (he : e ∈ G) :
      e.1 < a ∧ a ≤ y e ∧ y e < b ∧ b ≤ z e ∧ z e < c ∧ c ≤ e.2 := by
    have ha' : a ≤ y e := min'_le _ _ (mem_image.mpr ⟨e,he,rfl⟩)
    have hb' : b ≤ z e := min'_le _ _ (mem_image.mpr ⟨e,he,rfl⟩)
    have hc' : c ≤ e.2 := min'_le _ _ (mem_image.mpr ⟨e,he,rfl⟩)
    have h₁ : e.1 < y ea := hsep e ea he ha 0
    have h₂ : y e < z eb := hsep e eb he hb 1
    have h₃ : z e < ec.2 := hsep e ec he hc 2
    rw [hea] at h₁
    rw [heb] at h₂
    rw [hec] at h₃
    exact ⟨h₁,ha',h₂,hb',h₃,hc'⟩
  obtain ⟨e,he⟩ := hnon
  have hh := hsepG e he
  refine ⟨a,b,c,hh.2.1.trans_lt hh.2.2.1,hh.2.2.2.1.trans_lt hh.2.2.2.2.1,
    hmany.trans ?_⟩
  exact_mod_cast card_le_card (fun e he => mem_filter.mpr ⟨hgoodE e (hin e he),hsepG e he⟩)


end OrderedQuadrupleCuts

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro δ hδ
  obtain ⟨C, hC⟩ := exists_nat_gt (4 / δ)
  have hCδ : 4 < (C : ℝ) * δ := (div_lt_iff₀ hδ).mp hC
  have hC' : (C : ℝ) ≠ 0 := by
    intro h
    norm_num [h] at hCδ
  have hC0 : 0 < (C : ℝ) := lt_of_le_of_ne (by positivity) hC'.symm
  exact ⟨δ / (2 * (C : ℝ)^2), by positivity, C,
    OrderedQuadrupleCuts.separated_quadruple_bound δ hδ C hCδ⟩
