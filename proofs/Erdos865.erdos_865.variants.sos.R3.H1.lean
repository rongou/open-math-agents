import OMAReductions.R_Erdos865_erdos_865_variants_sos_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos865.erdos_865.variants.sos.lean (author @gityosnax; its OMA.Star dense-doubles code comes from proofs/Erdos865.erdos_865.variants.upper_bound.lean, PR #5131)
-- The declarations below are copied verbatim from that merged proof, trimmed to the ones this step uses.

-- Namespaces opened by the sections below (some lose all their declarations to pruning).
namespace OMA.CT
end OMA.CT
namespace OMA.Four
end OMA.Four
namespace OMA.GSrcLean
end OMA.GSrcLean
namespace OMA.Residue
end OMA.Residue
namespace OMA.TheoremG
end OMA.TheoremG

-- from module LemmaD
section
namespace OMA.Residue
open Finset
open scoped Classical
noncomputable section
end
end OMA.Residue
end

-- from module OMAReductions.R_Erdos865_erdos_865_variants_sos_R1
section
namespace OMA.R_Erdos865_erdos_865_variants_sos_R1
open Filter Asymptotics Finset Erdos865
end OMA.R_Erdos865_erdos_865_variants_sos_R1
end

-- from module Base
section
namespace OMA.Cipollini
open Finset Filter
end OMA.Cipollini
namespace OMA
open Finset Filter
namespace Star
lemma cast_div_le (a k : ℕ) (hk : 0 < k) : ((a / k : ℕ) : ℝ) ≤ (a : ℝ) / k := by
  rw [le_div_iff₀ (by exact_mod_cast hk : (0:ℝ) < k)]
  calc ((a / k : ℕ) : ℝ) * k = ((a / k * k : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ (a : ℝ) := by exact_mod_cast Nat.div_mul_le_self a k
lemma cast_div_lt_mul_add (a k : ℕ) (hk : 0 < k) : (a : ℝ) < ((a / k : ℕ) : ℝ) * k + k := by
  have h2 : (a / k) * k + a % k = a := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod a k
  have h : ((a / k : ℕ) : ℝ) * k + ((a % k : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast h2
  have hmod : ((a % k : ℕ) : ℝ) < k := by exact_mod_cast Nat.mod_lt a hk
  linarith
lemma cast_div_gt_sub_one (a k : ℕ) (hk : 0 < k) : (a : ℝ) / k - 1 < ((a / k : ℕ) : ℝ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := cast_div_lt_mul_add a k hk
  have h2 : (a : ℝ) / k < ((a / k : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hk']
    have h3 : (((a / k : ℕ) : ℝ) + 1) * k = ((a / k : ℕ) : ℝ) * k + k := by ring
    linarith
  linarith
noncomputable def mB (δ : ℝ) : ℕ := cornersTheoremBound (δ / 6)
lemma mB_pos (δ : ℝ) : 1 ≤ mB δ := by
  unfold mB cornersTheoremBound
  omega
def grid (N d r : ℕ) : Finset ℕ :=
  (Finset.range ((N - r) / d + 1)).image (fun j => r + j * d)
def res (d x : ℕ) : ℕ := (x - 1) % d + 1
lemma res_le (d x : ℕ) (hd : 1 ≤ d) : 1 ≤ res d x ∧ res d x ≤ d := by
  have h1 : (x - 1) % d < d := Nat.mod_lt (x - 1) hd
  unfold res
  omega
lemma mem_grid {N d r x : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) (hd1 : 1 ≤ d) (hrN : r ≤ N) :
    x ∈ grid N d r ↔ x ∈ Finset.Icc 1 N ∧ (x - 1) % d = (r - 1) % d := by
  constructor
  · intro hx
    simp only [grid, mem_image, mem_range] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    have hjd : j * d ≤ (N - r) / d * d := Nat.mul_le_mul_right d (Nat.le_of_lt_succ hj)
    have hjd2 : (N - r) / d * d ≤ N - r := Nat.div_mul_le_self _ _
    have hxr : j * d ≤ N - r := Nat.le_trans hjd hjd2
    have hx1 : x = r + j * d := by omega
    refine ⟨Finset.mem_Icc.2 ⟨by omega, ?_⟩, ?_⟩
    · omega
    · have hsplit : x - 1 = (r - 1) + j * d := by omega
      rw [hsplit, Nat.add_mul_mod_self_right]
  · rintro ⟨hx, hxmod⟩
    simp only [Finset.mem_Icc] at hx
    obtain ⟨hx1, hxN⟩ := hx
    have hd0 : 0 < d := hd1
    have hq : (x / d) * d + x % d = x := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod x d
    have hs_lt : x % d < d := Nat.mod_lt x hd0
    rcases Nat.eq_zero_or_pos (x % d) with hs0 | hs0
    · 
      have hxd : (x / d) * d = x := by omega
      have hqpos : 1 ≤ x / d := by
        by_contra hcon
        have h0 : x / d = 0 := Nat.lt_one_iff.1 (Nat.not_le.1 hcon)
        rw [h0, Nat.zero_mul] at hxd
        omega
      have hge : d ≤ x := by rw [← hxd]; exact Nat.le_mul_of_pos_left d hqpos
      have hmodx1 : (x - 1) % d = d - 1 := by
        have hsplit : x - 1 = (d - 1) + (x / d - 1) * d := by
          have hexp : (x / d - 1) * d = (x / d) * d - d := by rw [Nat.sub_mul, Nat.one_mul]
          rw [hexp, hxd]
          omega
        rw [hsplit, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hr_eq : r = d := by
        have h1 : (r - 1) % d = d - 1 := by rw [← hxmod]; exact hmodx1
        have h2 : r - 1 < d := by omega
        rw [Nat.mod_eq_of_lt h2] at h1
        omega
      simp only [grid, mem_image, mem_range]
      refine ⟨x / d - 1, ?_, ?_⟩
      · show x / d - 1 < (N - r) / d + 1
        rw [hr_eq]
        have hexp : (x / d - 1) * d = (x / d) * d - d := by rw [Nat.sub_mul, Nat.one_mul]
        have hmul : (x / d - 1) * d ≤ N - d := by omega
        exact Nat.lt_succ_of_le (Nat.le_div_iff_mul_le hd0 |>.2 hmul)
      · show r + (x / d - 1) * d = x
        rw [hr_eq]
        have hexp : (x / d - 1) * d = (x / d) * d - d := by rw [Nat.sub_mul, Nat.one_mul]
        omega
    · 
      have hmodx1 : (x - 1) % d = x % d - 1 := by
        have hsplit : x - 1 = (x % d - 1) + (x / d) * d := by omega
        rw [hsplit, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hr_eq : r = x % d := by
        have h1 : (r - 1) % d = x % d - 1 := by rw [← hxmod]; exact hmodx1
        have h2 : r - 1 < d := by omega
        rw [Nat.mod_eq_of_lt h2] at h1
        omega
      simp only [grid, mem_image, mem_range]
      refine ⟨x / d, ?_, ?_⟩
      · show x / d < (N - r) / d + 1
        rw [hr_eq]
        have hmul : (x / d) * d ≤ N - x % d := by omega
        exact Nat.lt_succ_of_le (Nat.le_div_iff_mul_le hd0 |>.2 hmul)
      · show r + (x / d) * d = x
        rw [hr_eq]
        omega
lemma card_grid (N d r : ℕ) (hd : 1 ≤ d) : (grid N d r).card = (N - r) / d + 1 := by
  have hinj : Set.InjOn (fun j => r + j * d) ↑(Finset.range ((N - r) / d + 1)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, mem_range] at ha hb
    dsimp only at hab
    have this : a * d = b * d := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) this
  rw [grid, Finset.card_image_of_injOn hinj, Finset.card_range]
def pairSet (C : Finset ℕ) : Finset (ℕ × ℕ) :=
  (C ×ˢ C).filter (fun p => p.1 ≠ p.2 ∧ ∃ y ∈ C, p.1 + p.2 = 2 * y)
lemma mem_pairSet {C : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ pairSet C ↔ p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2 ∧ ∃ y ∈ C, p.1 + p.2 = 2 * y := by
  constructor
  · intro h
    simp only [pairSet, mem_filter] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hm := mem_product.1 h1
    exact ⟨hm.1, hm.2, h2, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [pairSet, mem_filter]
    exact ⟨mem_product.2 ⟨h1, h2⟩, h3, h4⟩
lemma res_eq {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) (x : ℕ) :
    res d x = r ↔ (x - 1) % d = (r - 1) % d := by
  have h1 : r - 1 < d := by omega
  unfold res
  rw [Nat.mod_eq_of_lt h1]
  omega
lemma grid_eq_filter {N d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) (hd1 : 1 ≤ d) (hrN : r ≤ N) :
    grid N d r = (Finset.Icc 1 N).filter (fun x => res d x = r) := by
  ext x
  rw [mem_filter, mem_grid hr1 hrd hd1 hrN, res_eq hr1 hrd]
lemma sum_inter_grid {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) (C : Finset ℕ)
    (hC : C ⊆ Finset.Icc 1 N) :
    ∑ r ∈ Finset.Icc 1 d, (C ∩ grid N d r).card = C.card := by
  classical
  have hmap : Set.MapsTo (res d) ↑C ↑(Finset.Icc 1 d) := by
    intro x hx
    simp only [Finset.mem_coe]
    have hx' := hC hx
    have hle := res_le d x hd1
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  have hcard : C.card = ∑ r ∈ Finset.Icc 1 d, (C.filter (fun x => res d x = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  rw [hcard]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
  have hrd : r ≤ d := (Finset.mem_Icc.1 hr).2
  have hrN : r ≤ N := Nat.le_trans hrd hdN
  have hfilter : C.filter (fun x => res d x = r) = C ∩ grid N d r := by
    ext x
    constructor
    · intro hx
      have hxc : x ∈ C := (mem_filter.1 hx).1
      have hres : res d x = r := (mem_filter.1 hx).2
      refine mem_inter.2 ⟨hxc, ?_⟩
      rw [mem_grid hr1 hrd hd1 hrN]
      exact ⟨hC hxc, (res_eq hr1 hrd x).1 hres⟩
    · intro hx
      obtain ⟨hxc, hxg⟩ := mem_inter.1 hx
      refine mem_filter.2 ⟨hxc, ?_⟩
      rw [res_eq hr1 hrd x]
      exact ((mem_grid hr1 hrd hd1 hrN).1 hxg).2
  rw [hfilter]
lemma sum_grid_N {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    ∑ r ∈ Finset.Icc 1 d, (grid N d r).card = N := by
  classical
  have hmap : Set.MapsTo (res d) ↑(Finset.Icc 1 N) ↑(Finset.Icc 1 d) := by
    intro x hx
    simp only [Finset.mem_coe] at hx
    have hle := res_le d x hd1
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  have hcard : (Finset.Icc 1 N).card =
      ∑ r ∈ Finset.Icc 1 d, ((Finset.Icc 1 N).filter (fun x => res d x = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  have hIcc : (Finset.Icc 1 N).card = N := by simp
  rw [hIcc] at hcard
  calc ∑ r ∈ Finset.Icc 1 d, (grid N d r).card
      = ∑ r ∈ Finset.Icc 1 d, ((Finset.Icc 1 N).filter (fun x => res d x = r)).card := by
        refine Finset.sum_congr rfl ?_
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
        have hrd : r ≤ d := (Finset.mem_Icc.1 hr).2
        have hrN : r ≤ N := Nat.le_trans hrd hdN
        rw [grid_eq_filter hr1 hrd hd1 hrN]
    _ = N := hcard.symm
lemma grid_len_ge {δ : ℝ} {N d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) (hd0 : 0 < d)
    (hmd : mB δ * d ≤ N) : mB δ ≤ (N - r) / d + 1 := by
  have key : (mB δ - 1) * d ≤ N - r := by
    have h1 : (mB δ - 1) * d = mB δ * d - d := by
      rw [Nat.sub_mul, Nat.one_mul]
    have h2 : mB δ * d ≤ N := hmd
    have : d ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left d (mB_pos δ)) hmd
    omega
  have := Nat.le_div_iff_mul_le hd0 |>.2 key
  omega
lemma grid_len_le {δ : ℝ} {N d r : ℕ} (hd0 : 0 < d) (hr1 : 1 ≤ r)
    (hD1 : N / (2 * mB δ) + 1 ≤ d) : (N - r) / d + 1 ≤ 2 * mB δ := by
  have h1 : (2 * mB δ) * (N / (2 * mB δ)) + N % (2 * mB δ) = N :=
    Nat.div_add_mod N (2 * mB δ)
  have h2 : (2 * mB δ) * (N / (2 * mB δ)) + 2 * mB δ ≤ (2 * mB δ) * d := by
    have h := Nat.mul_le_mul_left (2 * mB δ) hD1
    rwa [Nat.mul_add, Nat.mul_one] at h
  have h3 : N % (2 * mB δ) < 2 * mB δ := Nat.mod_lt _ (by have := mB_pos δ; omega)
  have hlt : N < 2 * mB δ * d := by
    calc N = (2 * mB δ) * (N / (2 * mB δ)) + N % (2 * mB δ) := h1.symm
      _ < (2 * mB δ) * (N / (2 * mB δ)) + 2 * mB δ := by omega
      _ ≤ 2 * mB δ * d := h2
  have hdiv : (N - r) / d < 2 * mB δ := Nat.div_lt_iff_lt_mul hd0 |>.2 (by omega)
  omega
lemma rich_grid_pair {N d r : ℕ} {δ : ℝ} {C : Finset ℕ} (hδ : 0 < δ)
    (hr1 : 1 ≤ r) (hrd : r ≤ d) (hd1 : 1 ≤ d) (hrN : r ≤ N)
    (hmd : mB δ * d ≤ N) (hD1 : N / (2 * mB δ) + 1 ≤ d)
    (hrich : (δ/2) * (((N - r) / d + 1 : ℕ) : ℝ) ≤ ((C ∩ grid N d r).card : ℝ)) :
    ∃ p : ℕ × ℕ, ∃ t : ℕ, p ∈ pairSet C ∧ 1 ≤ t ∧ t * d = p.2 - p.1 ∧
      (p.1 - 1) % d + 1 = r ∧ t < 2 * mB δ := by
  have hd0 : 0 < d := hd1
  have hmL : mB δ ≤ (N - r) / d + 1 := grid_len_ge hr1 hrd hd0 hmd
  have hLle : (N - r) / d + 1 ≤ 2 * mB δ := grid_len_le hd0 hr1 hD1
  have hinj : Set.InjOn (fun j => r + j * d)
      ↑((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, mem_filter] at ha hb
    dsimp only at hab
    have hae : a * d = b * d := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) hae
  have himg : ((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C)).image
      (fun j => r + j * d) = C ∩ grid N d r := by
    ext x
    constructor
    · intro hx
      simp only [mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hj' := mem_filter.1 hj
      refine mem_inter.2 ⟨hj'.2, ?_⟩
      simp only [grid, mem_image]
      exact ⟨j, hj'.1, rfl⟩
    · intro hx
      obtain ⟨hxC, hxg⟩ := mem_inter.1 hx
      simp only [grid, mem_image] at hxg
      obtain ⟨j, hj, rfl⟩ := hxg
      refine mem_image.2 ⟨j, mem_filter.2 ⟨hj, hxC⟩, rfl⟩
  have hbij : (C ∩ grid N d r).card =
      ((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C)).card := by
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hAε : (δ/2) * (((N - r) / d + 1 : ℕ) : ℝ) ≤
      (((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C)).card : ℝ) := by
    rw [← hbij]
    exact hrich
  have hRoth := roth_3ap_theorem_nat (δ/2) (by positivity)
    (by rw [show ((δ:ℝ)/2)/3 = δ/6 from by ring]; exact hmL)
    ((Finset.range ((N - r) / d + 1)).filter (fun j => r + j * d ∈ C))
    (Finset.filter_subset _ _) hAε
  rw [threeAPFree_iff_eq_right] at hRoth
  push_neg at hRoth
  obtain ⟨ja, hja, jb, hjb, jc, hjc, hsum, hne⟩ := hRoth
  have hmema := mem_filter.1 (Finset.mem_coe.1 hja)
  have hmemb := mem_filter.1 (Finset.mem_coe.1 hjb)
  have hememc := mem_filter.1 (Finset.mem_coe.1 hjc)
  have hjaL := Finset.mem_range.1 hmema.1
  have hjbL := Finset.mem_range.1 hmemb.1
  have hjcL := Finset.mem_range.1 hememc.1
  rcases Nat.lt_or_ge ja jc with hlt | hge
  · refine ⟨(r + ja * d, r + jc * d), jc - ja, ?_, ?_, ?_, ?_, ?_⟩
    · refine mem_pairSet.2 ⟨hmema.2, hememc.2, ?_, ⟨r + jb * d, hmemb.2, ?_⟩⟩
      · intro hcon
        have hcancel : ja * d = jc * d := by omega
        have : ja = jc := Nat.eq_of_mul_eq_mul_right hd0 hcancel
        omega
      · have hmul : ja * d + jc * d = jb * d + jb * d := by
          rw [← Nat.add_mul, ← Nat.add_mul, hsum]
        omega
    · omega
    · have hexp : (jc - ja) * d = (r + jc * d) - (r + ja * d) := by
        have hsub : (jc - ja) * d = jc * d - ja * d := by rw [Nat.sub_mul]
        omega
      omega
    · have hs : r + ja * d - 1 = (r - 1) + ja * d := by omega
      rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
  · have hgt : jc < ja := by omega
    refine ⟨(r + jc * d, r + ja * d), ja - jc, ?_, ?_, ?_, ?_, ?_⟩
    · refine mem_pairSet.2 ⟨hememc.2, hmema.2, ?_, ⟨r + jb * d, hmemb.2, ?_⟩⟩
      · intro hcon
        have hcancel : ja * d = jc * d := by omega
        have : ja = jc := Nat.eq_of_mul_eq_mul_right hd0 hcancel
        omega
      · have hmul : ja * d + jc * d = jb * d + jb * d := by
          rw [← Nat.add_mul, ← Nat.add_mul, hsum]
        omega
    · omega
    · have hexp : (ja - jc) * d = (r + ja * d) - (r + jc * d) := by
        have hsub : (ja - jc) * d = ja * d - jc * d := by rw [Nat.sub_mul]
        omega
      omega
    · have hs : r + jc * d - 1 = (r - 1) + jc * d := by omega
      rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
lemma pairSet_lower {N : ℕ} {δ : ℝ} {C : Finset ℕ} (hδ : 0 < δ)
    (hC : C ⊆ Finset.Icc 1 N) (hcard : δ * (N : ℝ) ≤ (C.card : ℝ))
    (hN : 4 * mB δ ≤ N) :
    (δ / (32 * ((mB δ : ℕ) : ℝ)^3)) * N^2 ≤ ((pairSet C).card : ℝ) := by
  classical
  set m := mB δ with hmdef
  have hm1 : 1 ≤ m := mB_pos δ
  have hmR : (0:ℝ) < (m : ℝ) := by positivity
  have hmR2 : (0:ℝ) < 2 * (m : ℝ) := by positivity
  have hmR3 : (0:ℝ) < 32 * ((m : ℝ)^3) := by positivity
  
  set D₁ := N / (2 * m) + 1 with hD₁def
  set D₂ := N / m with hD₂def
  
  have key : ∀ d ∈ Finset.Icc D₁ D₂,
      (δ/2) * N ≤ (((Finset.Icc 1 d).filter
        (fun r => (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) * (2*m) := by
    intro d hd
    have hd1 : 1 ≤ d := by
      have hD₁pos : 1 ≤ D₁ := by
        rw [hD₁def]
        have : 0 ≤ N / (2*m) := Nat.zero_le _
        omega
      have : D₁ ≤ d := (Finset.mem_Icc.1 hd).1
      omega
    have hdN : d ≤ N := by
      have hD₂le : d ≤ D₂ := (Finset.mem_Icc.1 hd).2
      have hD₂N : D₂ ≤ N := Nat.div_le_self N m
      omega
    have hD1 : N / (2 * m) + 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have hmd : m * d ≤ N := by
      have hD₂le : d ≤ D₂ := (Finset.mem_Icc.1 hd).2
      have hle : D₂ * m ≤ N := Nat.div_mul_le_self N m
      have hmono : m * d ≤ m * D₂ := Nat.mul_le_mul_left m hD₂le
      have hcomm : m * D₂ = D₂ * m := Nat.mul_comm _ _
      omega
    set R := (Finset.Icc 1 d).filter
      (fun r => (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ)) with hRdef
    
    have hsplit : ∑ r ∈ R, ((C ∩ grid N d r).card:ℝ)
        + ∑ r ∈ (Finset.Icc 1 d).filter
            (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
            ((C ∩ grid N d r).card:ℝ)
        = ∑ r ∈ Finset.Icc 1 d, ((C ∩ grid N d r).card:ℝ) :=
      Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 d)
        (fun r => (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))
        (fun r => ((C ∩ grid N d r).card:ℝ))
    
    have hpoor : ∑ r ∈ (Finset.Icc 1 d).filter
          (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
          ((C ∩ grid N d r).card:ℝ) ≤ (δ/2) * N := by
      have h1 : ∀ r ∈ (Finset.Icc 1 d).filter
          (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
          ((C ∩ grid N d r).card:ℝ) ≤ (δ/2) * ((grid N d r).card:ℝ) := by
        intro r hr
        simp only [mem_filter] at hr
        exact le_of_lt (not_le.1 hr.2)
      have h2 : ∀ r : ℕ, (δ/2) * ((grid N d r).card:ℝ) ≥ 0 := by
        intro _
        positivity
      calc ∑ r ∈ (Finset.Icc 1 d).filter
            (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
            ((C ∩ grid N d r).card:ℝ)
          ≤ ∑ r ∈ (Finset.Icc 1 d).filter
            (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
            (δ/2) * ((grid N d r).card:ℝ) := Finset.sum_le_sum h1
        _ ≤ ∑ r ∈ Finset.Icc 1 d, (δ/2) * ((grid N d r).card:ℝ) :=
            Finset.sum_mono_set_of_nonneg h2 (Finset.filter_subset _ _)
        _ = (δ/2) * N := by
            have hsumcast : ∑ r ∈ Finset.Icc 1 d, ((grid N d r).card:ℝ) = (N:ℝ) := by
              have hsum := sum_grid_N hd1 hdN
              exact_mod_cast hsum
            rw [← Finset.mul_sum, hsumcast]
    
    have hfull : ∑ r ∈ Finset.Icc 1 d, ((C ∩ grid N d r).card:ℝ) = (C.card : ℝ) := by
      have h := sum_inter_grid hd1 hdN C hC
      exact_mod_cast h
    have hrichmass : (δ/2) * N ≤ ∑ r ∈ R, ((C ∩ grid N d r).card:ℝ) := by
      have h4 : ∑ r ∈ R, ((C ∩ grid N d r).card:ℝ)
          = ∑ r ∈ Finset.Icc 1 d, ((C ∩ grid N d r).card:ℝ)
            - ∑ r ∈ (Finset.Icc 1 d).filter
              (fun r => ¬ ((δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))),
              ((C ∩ grid N d r).card:ℝ) := by
        rw [← hsplit]
        linarith
      rw [h4, hfull]
      linarith
    
    have hcap : ∀ r ∈ R, ((C ∩ grid N d r).card:ℝ) ≤ 2 * (m:ℝ) := by
      intro r hr
      rw [hRdef] at hr
      simp only [mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨hr1, hrd⟩, -⟩ := hr
      have hle : (grid N d r).card ≤ 2 * m := by
        have hd0 : 0 < d := by omega
        have hlen : (N - r)/d + 1 ≤ 2 * m := grid_len_le (δ := δ) (N := N) (d := d) (r := r) hd0 hr1 hD1
        rw [card_grid N d r (by omega)]
        exact hlen
      have hsub : (C ∩ grid N d r).card ≤ (grid N d r).card :=
        Finset.card_le_card (Finset.inter_subset_right)
      have h1 : ((C ∩ grid N d r).card : ℝ) ≤ ((grid N d r).card : ℝ) := by
        exact_mod_cast hsub
      have h2 : ((grid N d r).card : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
        exact_mod_cast hle
      have h3 : ((2 * m : ℕ) : ℝ) = 2 * (m:ℝ) := by push_cast; ring
      linarith
    calc (δ/2) * N ≤ ∑ r ∈ R, ((C ∩ grid N d r).card:ℝ) := hrichmass
      _ ≤ ∑ r ∈ R, 2 * (m:ℝ) := Finset.sum_le_sum hcap
      _ = (R.card : ℝ) * (2*m) := by rw [Finset.sum_const]; ring
  
  set RG : Finset (ℕ × ℕ) := (Finset.Icc D₁ D₂).biUnion (fun d =>
    ((Finset.Icc 1 d).filter (fun r =>
      (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).image (fun r => (d, r)))
    with hRGdef
  have hRGmem : ∀ d r : ℕ, (d, r) ∈ RG ↔ d ∈ Finset.Icc D₁ D₂ ∧ 1 ≤ r ∧ r ≤ d ∧
      (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ) := by
    intro d r
    rw [hRGdef, mem_biUnion]
    constructor
    · rintro ⟨d₀, hd₀, hmem⟩
      obtain ⟨r', hr'mem, hdeq⟩ := Finset.mem_image.1 hmem
      obtain ⟨rfl, rfl⟩ : d₀ = d ∧ r' = r := Prod.ext_iff.1 hdeq
      obtain ⟨hmem2, hrich⟩ := Finset.mem_filter.1 hr'mem
      obtain ⟨hr1, hrd⟩ := Finset.mem_Icc.1 hmem2
      exact ⟨hd₀, hr1, hrd, hrich⟩
    · rintro ⟨hdc, hr1, hrd, hrich⟩
      refine ⟨d, hdc, Finset.mem_image.2 ⟨r, ?_, rfl⟩⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hr1, hrd⟩, hrich⟩
  
  have hall : ∀ q ∈ RG, ∃ p : ℕ × ℕ, ∃ t : ℕ, p ∈ pairSet C ∧ 1 ≤ t ∧
      t * q.1 = p.2 - p.1 ∧ (p.1 - 1) % q.1 + 1 = q.2 ∧ t < 2 * m := by
    rintro ⟨d, r⟩ hq
    obtain ⟨hdc, hr1, hrd, hrich⟩ := (hRGmem d r).1 hq
    have hD₁pos : 1 ≤ D₁ := by
      rw [hD₁def]
      have : 0 ≤ N / (2*m) := Nat.zero_le _
      omega
    have hd1 : 1 ≤ d := Nat.le_trans hD₁pos (Finset.mem_Icc.1 hdc).1
    have hdN : d ≤ N := by
      have hD₂le : d ≤ D₂ := (Finset.mem_Icc.1 hdc).2
      have hD₂N : D₂ ≤ N := Nat.div_le_self N m
      omega
    have hD1 : N / (2 * m) + 1 ≤ d := (Finset.mem_Icc.1 hdc).1
    have hmd : m * d ≤ N := by
      have hD₂le : d ≤ D₂ := (Finset.mem_Icc.1 hdc).2
      have hle : D₂ * m ≤ N := Nat.div_mul_le_self N m
      have hmono : m * d ≤ m * D₂ := Nat.mul_le_mul_left m hD₂le
      have hcomm : m * D₂ = D₂ * m := Nat.mul_comm _ _
      omega
    have hrN : r ≤ N := by omega
    have hrich' : (δ/2) * (((N - r)/d + 1 : ℕ):ℝ) ≤ ((C ∩ grid N d r).card:ℝ) := by
      rw [← card_grid N d r hd1]
      exact hrich
    exact rich_grid_pair hδ hr1 hrd hd1 hrN hmd hD1 hrich'
  have hall' : ∀ a : {q // q ∈ RG}, ∃ p : ℕ × ℕ, ∃ t : ℕ, p ∈ pairSet C ∧ 1 ≤ t ∧
      t * a.val.1 = p.2 - p.1 ∧ (p.1 - 1) % a.val.1 + 1 = a.val.2 ∧ t < 2 * m := by
    intro a
    exact hall a.val a.property
  choose pw tw hpw ht1 hspan hres htlt using hall'
  
  have hAmB : N / (2*m) ≤ N / m := Nat.div_le_div_left (by omega) (by omega)
  have hcardIcc : (Finset.Icc D₁ D₂).card = N / m - N / (2*m) := by
    have h : (Finset.Icc D₁ D₂).card = D₂ + 1 - D₁ := by simp
    rw [h, hD₁def, hD₂def]
    omega
  have hcast : ((Finset.Icc D₁ D₂).card : ℝ) = ((N/m : ℕ) : ℝ) - ((N/(2*m) : ℕ) : ℝ) := by
    rw [hcardIcc, Nat.cast_sub hAmB]
  have hlevels : ((N:ℝ))/(4*(m:ℝ)) ≤ ((Finset.Icc D₁ D₂).card : ℝ) := by
    have h1 : ((N/m : ℕ) : ℝ) > (N:ℝ)/m - 1 := cast_div_gt_sub_one N m (by omega)
    have h2 : ((N/(2*m) : ℕ) : ℝ) ≤ (N:ℝ)/(2*(m:ℝ)) := by
      have h2a := cast_div_le N (2*m) (by omega)
      have h2b : ((2*m : ℕ) : ℝ) = 2*(m:ℝ) := by push_cast; ring
      rw [h2b] at h2a
      exact h2a
    have hX : (N:ℝ)/m = 4 * ((N:ℝ)/(4*(m:ℝ))) := by field_simp
    have hY : (N:ℝ)/(2*(m:ℝ)) = 2 * ((N:ℝ)/(4*(m:ℝ))) := by field_simp; ring
    have hZ : (1:ℝ) ≤ (N:ℝ)/(4*(m:ℝ)) := by
      have hcast2 : ((4*m : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
      have h4m : ((4*m : ℕ) : ℝ) = 4*(m:ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
      rw [le_div_iff₀ (by linarith : (0:ℝ) < 4*(m:ℝ))]
      linarith
    rw [hcast]
    linarith
  
  have hfib : (RG.card : ℝ) = ∑ d ∈ Finset.Icc D₁ D₂,
      (((Finset.Icc 1 d).filter (fun r =>
        (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) := by
    have hmaps : Set.MapsTo (Prod.fst : ℕ × ℕ → ℕ) ↑RG ↑(Finset.Icc D₁ D₂) := by
      intro q hq
      simp only [Finset.mem_coe]
      obtain ⟨hdc, -⟩ := (hRGmem q.1 q.2).1 hq
      exact hdc
    have hcard : RG.card = ∑ d ∈ Finset.Icc D₁ D₂,
        (RG.filter (fun q => Prod.fst q = d)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have heq : ∀ d ∈ Finset.Icc D₁ D₂,
        (RG.filter (fun q => Prod.fst q = d)) =
        (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).image
          (fun r => (d, r))) := by
      intro d hd
      ext q
      constructor
      · intro hq
        obtain ⟨hqRG, hqd⟩ : q ∈ RG ∧ Prod.fst q = d := Finset.mem_filter.1 hq
        obtain ⟨-, hr1, hrd, hrich⟩ := (hRGmem q.1 q.2).1 hqRG
        rw [hqd] at hrd hrich
        refine Finset.mem_image.2 ⟨q.2, ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hr1, hrd⟩, hrich⟩
        · exact Prod.ext_iff.2 ⟨hqd.symm, rfl⟩
      · intro hq
        obtain ⟨r', hr'mem, hqr⟩ := Finset.mem_image.1 hq
        obtain ⟨rfl, rfl⟩ : d = q.1 ∧ r' = q.2 := Prod.ext_iff.1 hqr
        obtain ⟨hIcc, hrich⟩ := Finset.mem_filter.1 hr'mem
        obtain ⟨hr1, hrd⟩ := Finset.mem_Icc.1 hIcc
        exact Finset.mem_filter.2 ⟨(hRGmem q.1 q.2).2 ⟨hd, hr1, hrd, hrich⟩, rfl⟩
    calc (RG.card : ℝ) = ∑ d ∈ Finset.Icc D₁ D₂,
          ((RG.filter (fun q => Prod.fst q = d)).card : ℝ) := by
          exact_mod_cast hcard
      _ = ∑ d ∈ Finset.Icc D₁ D₂,
          ((((Finset.Icc 1 d).filter (fun r =>
            (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).image
            (fun r => (d, r))).card : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          rw [heq d hd]
      _ = ∑ d ∈ Finset.Icc D₁ D₂,
          (((Finset.Icc 1 d).filter (fun r =>
            (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          exact_mod_cast Finset.card_image_of_injOn
            (f := fun r => (d, r)) (s := (Finset.Icc 1 d).filter (fun r =>
              (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ)))
            (by
              intro a ha b hb hab
              have h : d = d ∧ a = b := Prod.ext_iff.1 hab
              omega)
  
  have hsumbound : ((Finset.Icc D₁ D₂).card : ℝ) * ((δ/2)*(N:ℝ)) ≤ (2*(m:ℝ)) * (RG.card:ℝ) := by
    have hterm : ∀ d ∈ Finset.Icc D₁ D₂,
        ((δ/2)*(N:ℝ)) ≤ (2*(m:ℝ)) * (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) :=
      fun d hd => le_trans (key d hd) (by rw [mul_comm])
    have h1 : ∑ d ∈ Finset.Icc D₁ D₂, ((δ/2)*(N:ℝ)) ≤ ∑ d ∈ Finset.Icc D₁ D₂,
        (2*(m:ℝ)) * (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) :=
      Finset.sum_le_sum hterm
    have h2 : ∑ d ∈ Finset.Icc D₁ D₂, ((δ/2)*(N:ℝ))
        = ((Finset.Icc D₁ D₂).card : ℝ) * ((δ/2)*(N:ℝ)) := by
      simp [Finset.sum_const]
    have h3 : ∑ d ∈ Finset.Icc D₁ D₂, (2*(m:ℝ)) * (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ)
        = (2*(m:ℝ)) * ∑ d ∈ Finset.Icc D₁ D₂, (((Finset.Icc 1 d).filter (fun r =>
          (δ/2)*((grid N d r).card:ℝ) ≤ ((C ∩ grid N d r).card:ℝ))).card : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    rw [← h2, hfib, ← h3]
    exact h1
  
  have hinj : ∀ a₁ a₂ : {q // q ∈ RG}, (pw a₁, tw a₁) = (pw a₂, tw a₂) → a₁ = a₂ := by
    intro a₁ a₂ heq
    obtain ⟨heqp, heqt⟩ : pw a₁ = pw a₂ ∧ tw a₁ = tw a₂ := Prod.ext_iff.1 heq
    have hs1 := hspan a₁
    have hs2 := hspan a₂
    rw [heqp, heqt] at hs1
    have hdeq : a₁.val.1 = a₂.val.1 := by
      have h0 : (0:ℕ) < tw a₂ := ht1 a₂
      have hmid : tw a₂ * a₁.val.1 = tw a₂ * a₂.val.1 := by omega
      exact Nat.eq_of_mul_eq_mul_left h0 hmid
    have hr1' := hres a₁
    have hr2' := hres a₂
    rw [heqp, hdeq] at hr1'
    have hlast : a₁.val.2 = a₂.val.2 := by rw [← hr1', ← hr2']
    exact Subtype.ext (Prod.ext hdeq hlast)
  have himgcard : ((Finset.attach RG).image (fun a => (pw a, tw a))).card =
      (Finset.attach RG).card :=
    Finset.card_image_of_injOn (by
      intro a₁ _ a₂ _ hab
      exact hinj a₁ a₂ hab)
  have hsub : ((Finset.attach RG).image (fun a => (pw a, tw a))) ⊆
      (pairSet C) ×ˢ (Finset.range (2*m)) := by
    intro q hq
    simp only [mem_image] at hq
    obtain ⟨a, _, rfl⟩ := hq
    exact mem_product.2 ⟨hpw a, Finset.mem_range.2 (htlt a)⟩
  have hprod : ((pairSet C) ×ˢ (Finset.range (2*m))).card = (pairSet C).card * (2*m) := by
    rw [Finset.card_product, Finset.card_range]
  have hchain : (RG.card : ℝ) ≤ ((pairSet C).card : ℝ) * (2*m) := by
    calc (RG.card : ℝ) = ((Finset.attach RG).card : ℝ) := by
          exact_mod_cast (Finset.card_attach (s := RG)).symm
      _ = (((Finset.attach RG).image (fun a => (pw a, tw a))).card : ℝ) := by
          exact_mod_cast himgcard.symm
      _ ≤ (((pairSet C) ×ˢ (Finset.range (2*m))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = ((pairSet C).card : ℝ) * (2*m) := by
          exact_mod_cast hprod
  
  have hstep1 : ((N:ℝ))/(4*(m:ℝ)) * ((δ/2)*(N:ℝ)) ≤
      ((Finset.Icc D₁ D₂).card : ℝ) * ((δ/2)*(N:ℝ)) :=
    mul_le_mul_of_nonneg_right hlevels (by positivity)
  have hstep4 : (2*(m:ℝ)) * (RG.card:ℝ) ≤ (2*(m:ℝ)) * (((pairSet C).card : ℝ) * (2*(m:ℝ))) :=
    mul_le_mul_of_nonneg_left hchain (by positivity)
  have hchain' : ((N:ℝ)/(4*(m:ℝ))) * ((δ/2)*(N:ℝ)) ≤
      (2*(m:ℝ)) * (((pairSet C).card : ℝ) * (2*(m:ℝ))) := by
    linarith [hstep1, hsumbound, hstep4]
  have hnorm1 : ((N:ℝ)/(4*(m:ℝ))) * ((δ/2)*(N:ℝ)) =
      (4*(m:ℝ)^2) * ((δ/(32*(m:ℝ)^3)) * (N:ℝ)^2) := by
    field_simp; ring
  have hnorm2 : (2*(m:ℝ)) * (((pairSet C).card : ℝ) * (2*(m:ℝ))) =
      (4*(m:ℝ)^2) * ((pairSet C).card : ℝ) := by ring
  rw [hnorm1, hnorm2] at hchain'
  exact (mul_le_mul_iff_of_pos_left (by positivity : (0:ℝ) < 4*(m:ℝ)^2)).1 hchain'
lemma exists_star {N : ℕ} {δ : ℝ} {C : Finset ℕ} (hδ : 0 < δ)
    (hC : C ⊆ Finset.Icc 1 N) (hcard : δ * (N : ℝ) ≤ (C.card : ℝ))
    (hN : 4 * mB δ ≤ N) :
    ∃ x ∈ C, (δ / (32 * ((mB δ : ℕ) : ℝ)^3)) * (N : ℝ) ≤
      ((C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card : ℝ) := by
  classical
  set c := δ / (32 * ((mB δ : ℕ) : ℝ)^3) with hcdef
  have hmB1 : (1:ℕ) ≤ mB δ := mB_pos δ
  have hmBR : (0:ℝ) < ((mB δ : ℕ) : ℝ) := by
    have h1 : (0:ℕ) < mB δ := by omega
    exact_mod_cast h1
  have hden : (0:ℝ) < 32 * ((mB δ : ℕ) : ℝ)^3 :=
    mul_pos (by positivity) (pow_pos hmBR 3)
  have hcpos : (0:ℝ) < c := by rw [hcdef]; exact div_pos hδ hden
  have hNn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  by_contra hcon
  push_neg at hcon
  have hpair := pairSet_lower hδ hC hcard hN
  rw [← hcdef] at hpair
  have hCne : C.Nonempty := by
    have hNpos : (0:ℕ) < N := by omega
    have hpos : (0:ℝ) < δ * (N:ℝ) := mul_pos hδ (by exact_mod_cast hNpos)
    have hCpos : (0:ℝ) < (C.card : ℝ) := lt_of_lt_of_le hpos hcard
    exact Finset.card_pos.1 (Nat.cast_pos.1 hCpos)
  have hmaps : Set.MapsTo (Prod.fst : ℕ × ℕ → ℕ) ↑(pairSet C) ↑C := by
    intro p hp
    simp only [Finset.mem_coe]
    exact (mem_pairSet.1 hp).1
  have hfib : (pairSet C).card = ∑ x ∈ C, ((pairSet C).filter (fun p => p.1 = x)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hsub : ∀ x ∈ C, (((pairSet C).filter (fun p => p.1 = x)).image Prod.snd) ⊆
      (C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)) := by
    intro x hx z hz
    obtain ⟨p, hp_mem, hz_eq⟩ := Finset.mem_image.1 hz
    obtain ⟨hp_mem', hpx⟩ : p ∈ pairSet C ∧ p.1 = x := Finset.mem_filter.1 hp_mem
    obtain ⟨-, h2, hne, hy⟩ := mem_pairSet.1 hp_mem'
    refine Finset.mem_filter.2 ⟨hz_eq ▸ h2, ⟨?_, ?_⟩⟩
    · rw [← hz_eq, ← hpx]; exact hne.symm
    · obtain ⟨y, hyC, hyp⟩ := hy
      refine ⟨y, hyC, ?_⟩
      rw [← hpx, ← hz_eq]
      exact hyp
  have hcardimg : ∀ x ∈ C, ((pairSet C).filter (fun p => p.1 = x)).card =
      (((pairSet C).filter (fun p => p.1 = x)).image Prod.snd).card := by
    intro x hx
    refine (Finset.card_image_of_injOn ?_).symm
    intro a ha b hb hab
    have ha' : a.1 = x := (Finset.mem_filter.1 ha).2
    have hb' : b.1 = x := (Finset.mem_filter.1 hb).2
    exact Prod.ext (by rw [ha', hb']) hab
  have hsumR : ((pairSet C).card : ℝ) = ∑ x ∈ C,
      (((pairSet C).filter (fun p => p.1 = x)).card : ℝ) := by
    exact_mod_cast hfib
  have hle : ∑ x ∈ C, (((pairSet C).filter (fun p => p.1 = x)).card : ℝ) ≤
      ∑ x ∈ C, ((C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card : ℝ) := by
    refine Finset.sum_le_sum (fun x hx => ?_)
    have h1 := hsub x hx
    have h2 := hcardimg x hx
    have h3 : (((pairSet C).filter (fun p => p.1 = x)).image Prod.snd).card ≤
        (C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card :=
      Finset.card_le_card h1
    exact_mod_cast ((le_of_eq h2).trans h3)
  have hstrict : ∑ x ∈ C, ((C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card : ℝ) <
      (C.card : ℝ) * (c * (N:ℝ)) := by
    have h2 : ∑ x ∈ C, ((C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y)).card : ℝ) <
        ∑ x ∈ C, (c * (N:ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hCne (fun x hx => hcon x hx)
    have h3 : ∑ x ∈ C, (c * (N:ℝ)) = (C.card : ℝ) * (c * (N:ℝ)) := by
      simp [Finset.sum_const]
    linarith
  have hCN : (C.card : ℝ) ≤ (N:ℝ) := by
    have h1 : C.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hC
    have h2 : (Finset.Icc 1 N).card = N := by simp
    rw [h2] at h1
    exact_mod_cast h1
  have h4 : (C.card : ℝ) * (c * (N:ℝ)) ≤ (N:ℝ) * (c * (N:ℝ)) :=
    mul_le_mul_of_nonneg_right hCN (mul_nonneg hcpos.le hNn)
  have h5 : (N:ℝ) * (c * (N:ℝ)) = c * (N:ℝ)^2 := by ring
  linarith
lemma star_step {N : ℕ} {δ : ℝ} {C : Finset ℕ} (hδ : 0 < δ)
    (hC : C ⊆ Finset.Icc 1 N) (hcard : δ * (N : ℝ) ≤ (C.card : ℝ))
    (hN : 4 * mB δ ≤ N) :
    ∃ x ∈ C, ∃ C' : Finset ℕ, C' ⊆ C ∧
      (δ / (32 * ((mB δ : ℕ) : ℝ)^3)) * (N : ℝ) ≤ (C'.card : ℝ) ∧
      ∀ z ∈ C', z ≠ x ∧ ∃ y ∈ C, x + z = 2*y := by
  obtain ⟨x, hx, hxle⟩ := exists_star hδ hC hcard hN
  refine ⟨x, hx, C.filter (fun z => z ≠ x ∧ ∃ y ∈ C, x + z = 2*y),
    fun z hz => (Finset.mem_filter.1 hz).1, hxle, ?_⟩
  intro z hz
  exact (Finset.mem_filter.1 hz).2
noncomputable def dens (δ : ℝ) : ℕ → ℝ
  | 0 => δ
  | j+1 => dens δ j / (32 * ((mB (dens δ j) : ℕ) : ℝ)^3)
lemma dens_zero (δ : ℝ) : dens δ 0 = δ := rfl
lemma dens_succ (δ : ℝ) (j : ℕ) :
    dens δ (j+1) = dens δ j / (32 * ((mB (dens δ j) : ℕ) : ℝ)^3) := rfl
lemma mB_cast_pos (ρ : ℝ) : (0:ℝ) < ((mB ρ : ℕ) : ℝ) := by
  have h2 := mB_pos ρ
  have h1 : (0:ℕ) < mB ρ := by omega
  exact_mod_cast h1
lemma dens_pos {δ : ℝ} (hδ : 0 < δ) : ∀ j, 0 < dens δ j := by
  intro j
  induction j with
  | zero => rw [dens_zero]; exact hδ
  | succ j ih =>
    rw [dens_succ]
    exact div_pos ih (mul_pos (by positivity) (pow_pos (mB_cast_pos _) 3))
lemma star_chain {N k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hN : ∀ j ≤ k, 4 * mB (dens δ j) ≤ N)
    {D : Finset ℕ} (hDIcc : D ⊆ Finset.Icc 1 N) (hDcard : δ * (N:ℝ) ≤ (D.card : ℝ)) :
    ∃ (L : List ℕ), L.length = k ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ D) ∧
      (∀ x ∈ L, ∀ z ∈ L, x ≠ z → ∃ y ∈ D, x + z = 2*y) := by
  have main : ∀ j : ℕ, j ≤ k → ∃ (L : List ℕ) (C' : Finset ℕ),
      L.length = j ∧ L.Nodup ∧
      (∀ x ∈ L, x ∈ D) ∧
      (∀ x ∈ L, x ∉ C') ∧
      (∀ x ∈ L, ∀ z ∈ L, x ≠ z → ∃ y ∈ D, x + z = 2*y) ∧
      (∀ x ∈ L, ∀ z ∈ C', ∃ y ∈ D, x + z = 2*y) ∧
      C' ⊆ D ∧ (dens δ j)*(N:ℝ) ≤ (C'.card : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨[], D, rfl, List.nodup_nil, ?_, ?_, ?_, ?_, le_refl D, ?_⟩
      · intro x hx
        simp at hx
      · intro x hx
        simp at hx
      · intro x hx z hz hxz
        simp at hx
      · intro x hx
        simp at hx
      · rw [dens_zero]
        exact hDcard
    | succ j ih =>
      intro hjk
      obtain ⟨L, C', hlen, hnd, hLD, hLout, hLpair, hLfuture, hC'D, hC'card⟩ :=
        ih (le_trans (Nat.le_succ j) hjk)
      have hdens := dens_pos hδ j
      obtain ⟨x, hxC', C'', hC''C', hC''card, hC''prop⟩ :=
        star_step (δ := dens δ j) hdens (hC'D.trans hDIcc) hC'card
          (hN j (le_trans (Nat.le_succ j) hjk))
      have hxnotinL : x ∉ L := by
        intro hxin
        exact hLout x hxin hxC'
      have hnewcard : dens δ (j+1) * (N:ℝ) ≤ (C''.card : ℝ) := by
        rw [dens_succ]
        exact hC''card
      refine ⟨x :: L, C'', by simp [hlen], List.nodup_cons.2 ⟨hxnotinL, hnd⟩, ?_, ?_, ?_, ?_,
        hC''C'.trans hC'D, hnewcard⟩
      · intro a ha
        by_cases hax : a = x
        · subst a
          exact hC'D hxC'
        · have haL : a ∈ L := (List.mem_cons.1 ha).resolve_left hax
          exact hLD a haL
      · intro a ha hain
        by_cases hax : a = x
        · subst a
          obtain ⟨hne, -⟩ := hC''prop x hain
          exact hne rfl
        · have haL : a ∈ L := (List.mem_cons.1 ha).resolve_left hax
          exact hLout a haL (hC''C' hain)
      · intro a ha z hz haz
        by_cases hax : a = x
        · subst a
          by_cases hzx : z = x
          · subst z
            exact absurd haz (fun h => h rfl)
          · have hzL : z ∈ L := (List.mem_cons.1 hz).resolve_left hzx
            obtain ⟨y, hyD, hyp⟩ := hLfuture z hzL x hxC'
            exact ⟨y, hyD, by rw [Nat.add_comm]; exact hyp⟩
        · have haL : a ∈ L := (List.mem_cons.1 ha).resolve_left hax
          by_cases hzx : z = x
          · subst z
            obtain ⟨y, hyD, hyp⟩ := hLfuture a haL x hxC'
            exact ⟨y, hyD, hyp⟩
          · have hzL : z ∈ L := (List.mem_cons.1 hz).resolve_left hzx
            exact hLpair a haL z hzL haz
      · intro a ha z hz
        by_cases hax : a = x
        · subst a
          obtain ⟨-, hy⟩ := hC''prop z hz
          obtain ⟨y, hyC', hyp⟩ := hy
          exact ⟨y, hC'D hyC', hyp⟩
        · have haL : a ∈ L := (List.mem_cons.1 ha).resolve_left hax
          obtain ⟨y, hyD, hyp⟩ := hLfuture a haL z (hC''C' hz)
          exact ⟨y, hyD, hyp⟩
  obtain ⟨L, C', hlen, hnd, hLD, -, hLpair, -, -, -⟩ := main k (le_refl k)
  exact ⟨L, hlen, hnd, hLD, hLpair⟩
lemma case2_clique {N k : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    {ε : ℝ} (hε : 0 < ε) (hN : ∀ j ≤ k, 4 * mB (dens ε j) ≤ N)
    (hDcard : ε * (N:ℝ) ≤ ((A.filter (fun a => 2*a ≤ N ∧ 2*a ∈ A)).card : ℝ)) :
    ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A := by
  set D := A.filter (fun a => 2*a ≤ N ∧ 2*a ∈ A) with hDdef
  have hDIcc : D ⊆ Finset.Icc 1 N := (Finset.filter_subset (p := fun a => 2*a ≤ N ∧ 2*a ∈ A) A).trans hA
  obtain ⟨L, hlen, hnd, hLD, hLpair⟩ := star_chain hε hN hDIcc hDcard
  refine ⟨L.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    have hxD : x ∈ D := hLD x (List.mem_toFinset.1 hx)
    exact (Finset.mem_filter.1 hxD).1
  · rw [List.toFinset_card_of_nodup hnd]
    exact hlen
  · intro x hx z hz hxz
    obtain ⟨y, hyD, hyp⟩ :=
      hLpair x (List.mem_toFinset.1 hx) z (List.mem_toFinset.1 hz) hxz
    have hyA : 2*y ∈ A := ((Finset.mem_filter.1 hyD).2).2
    rw [hyp]
    exact hyA
noncomputable def Nbig (δ : ℝ) (k : ℕ) : ℕ :=
  ((Finset.range (k+1)).image (fun j => 4 * mB (dens δ j))).max'
    (⟨4 * mB (dens δ 0), Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩)
lemma le_Nbig (δ : ℝ) (k j : ℕ) (hj : j ≤ k) : 4 * mB (dens δ j) ≤ Nbig δ k := by
  refine Finset.le_max' ((Finset.range (k+1)).image (fun j => 4 * mB (dens δ j))) _ ?_
  exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩
end Star
end OMA
namespace OMA.Cipollini
open Finset Filter
end OMA.Cipollini
namespace OMA.Four
open Finset Filter
noncomputable section
open scoped Classical
end
end OMA.Four
namespace OMA.Four
open Finset Filter
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset Filter
open scoped Classical
noncomputable section
abbrev oddZ (x : ℤ) := x%2=1
end
end OMA.Four
namespace OMA.Four
open Finset Filter
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset Filter
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
end

-- from module AStar
section
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
end

-- from module CT
section
namespace OMA.CT
open Finset OMA.Four
open scoped Classical
noncomputable section
end
end OMA.CT
end

-- from module CTRes
section
namespace OMA.CT
open Finset OMA.Four
open scoped Classical
noncomputable section
end
end OMA.CT
end

-- from module Residue
section
namespace OMA.Residue
open Finset OMA.Four
open scoped Classical
noncomputable section
def IsClique (p : ℤ → Prop) (K : Finset ℤ) : Prop :=
  (∀ a ∈ K, 0 < a ∧ p a) ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → p (a + b)
end
end OMA.Residue
end

-- from module ResidueAll
section
namespace OMA.Residue
open Finset OMA.Four Filter
open scoped Classical
noncomputable section
end
end OMA.Residue
end

-- from module Clean
section
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
end
end OMA.Four
end

-- from module GBudget
section
namespace OMA.TheoremG
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.TheoremG
end

-- from module GMove
section
namespace OMA.TheoremG
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.TheoremG
end

-- from module GSrcDefs
section
namespace OMA.GSrcLean
open OMA.Four OMA.Residue
end OMA.GSrcLean
end

-- from module AllKDefs
section
namespace OMA.AllK
open Finset Filter OMA.Four OMA.Residue OMA.GSrcLean
end OMA.AllK
end

-- from module GSteps
section
namespace OMA.TheoremG
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.TheoremG
end

-- from module Main
section
namespace OMA.Four
open Finset
open scoped Classical
noncomputable section
open Filter
end
end OMA.Four
end

-- from module ASCount
section
namespace OMA.AllK.ASProof
open Finset Filter OMA.Four OMA.Residue OMA.GSrcLean
end OMA.AllK.ASProof
end

-- from module ASNat
section
namespace OMA.AllK.ASProof
open Finset Filter Asymptotics OMA.Four OMA.Residue
def NatClique (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A
theorem dense_doubles (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N,
      δ*(N:ℝ) ≤ ((A.filter (fun a => 2*a ≤ N ∧ 2*a ∈ A)).card : ℝ) →
      NatClique A (k+1) := by
  classical
  filter_upwards [eventually_ge_atTop (OMA.Star.Nbig δ (k+1))] with N hN A hA hD
  exact OMA.Star.case2_clique hA hδ
    (fun j hj => (OMA.Star.le_Nbig δ (k+1) j hj).trans hN) hD
end OMA.AllK.ASProof
end

-- from module GAssembly
section
namespace OMA.TheoremG
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.TheoremG
end

-- from module K6Basic
section
namespace OMA.Six
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.Six
end

-- from module S4Basic
section
namespace OMA.AllK.S4Proof
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.AllK.S4Proof
end

-- from module ASPlain
section
namespace OMA.AllK.ASProof
open Finset Filter OMA.Four OMA.Residue
end OMA.AllK.ASProof
end

-- from module ASShape
section
namespace OMA.AllK.ASProof
open Finset Filter OMA.Four OMA.Residue OMA.GSrcLean
end OMA.AllK.ASProof
end

-- from module K6Budget
section
namespace OMA.Six
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.Six
end

-- from module S4Limit
section
namespace OMA.AllK.S4Proof
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.AllK.S4Proof
end

-- from module S4Pivot
section
namespace OMA.AllK.S4Proof
open Finset OMA.Four OMA.Residue OMA.CT
open scoped Classical
noncomputable section
end
end OMA.AllK.S4Proof
end

-- from module S4Residue
section
namespace OMA.AllK.S4Proof
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.AllK.S4Proof
end

-- from module S4Upper
section
namespace OMA.AllK.S4Proof
open Finset OMA.Four OMA.Residue OMA.CT
open scoped Classical
noncomputable section
end
end OMA.AllK.S4Proof
end

-- from module ASFour
section
namespace OMA.AllK.ASProof
open Finset Filter OMA.Four OMA.Residue
end OMA.AllK.ASProof
end

-- from module ASSource
section
namespace OMA.AllK.ASProof
open Finset Filter OMA.Four OMA.Residue OMA.GSrcLean
end OMA.AllK.ASProof
end

-- from module GSAssembly
section
namespace OMA.GSrcLean
open Finset Filter Asymptotics OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean
end

-- from module K6Top
section
namespace OMA.Six
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.Six
end

-- from module RBMoves
section
namespace OMA.AllK.RBProof
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.AllK.RBProof
end

-- from module RBShapedG
section
namespace OMA.AllK.RBProof
open Finset Filter OMA.Four OMA.Residue OMA.TheoremG
open scoped Classical
end OMA.AllK.RBProof
end

-- from module S4Finite
section
namespace OMA.AllK.S4Proof
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.AllK.S4Proof
end

-- from module ASStep
section
namespace OMA.AllK.ASProof
open Finset Filter OMA.Four OMA.Residue OMA.GSrcLean
end OMA.AllK.ASProof
end

-- from module GSASArithmetic
section
namespace OMA.GSrcLean
end OMA.GSrcLean
end

-- from module GSBudget
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSGeometry
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean
end

-- from module GSSAssembly
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean.Shaped
end

-- from module RBCount
section
namespace OMA.AllK.RBProof
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.AllK.RBProof
end

-- from module RBResidues
section
namespace OMA.AllK.RBProof
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.AllK.RBProof
end

-- from module S4Main
section
namespace OMA.AllK
open Finset Filter OMA.Four OMA.Residue
end OMA.AllK
end

-- from module ASOfficial
section
namespace OMA.AllK.ASProof
open Finset Filter Asymptotics OMA.Four OMA.Residue
end OMA.AllK.ASProof
end

-- from module GSCollision
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean
end

-- from module GSLowSource
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean
end

-- from module GSOneOdd
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean
end

-- from module RBExtend
section
namespace OMA.AllK.RBProof
open Finset Filter OMA.Four OMA.Residue OMA.TheoremG
open scoped Classical
end OMA.AllK.RBProof
end

-- from module ASMain
section
namespace OMA.AllK
open Finset Filter Asymptotics OMA.Four OMA.Residue OMA.GSrcLean
end OMA.AllK
end

-- from module GSCharge
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean
end

-- from module K6Level
section
namespace OMA.Six
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.Six
end

-- from module RBBase
section
namespace OMA.AllK.RBProof
open Finset Filter OMA.Four OMA.Residue OMA.TheoremG
open scoped Classical
end OMA.AllK.RBProof
end

-- from module GSWindow
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module RBMain
section
namespace OMA.AllK
open Finset Filter OMA.Four OMA.Residue
end OMA.AllK
end

-- from module AllKFinal
section
namespace OMA.AllK
end OMA.AllK
end

-- from module GSClassCount
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSHigh
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSSCollision
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean.Shaped
end

-- from module GSClimb
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
structure Persistent (t j : ℕ) (p : ℤ → Prop) (Q S : Finset ℤ) (κ d1 : ℤ) : Prop where
  clique : IsClique p Q
  card : Q.card=j+3
  bound : ∀ x ∈ Q, x ≤ 8*(t:ℤ)*4^j
  kappa : κ%4=2
  evenClass : ∀ x ∈ Q, x%4=2 → x%8=κ%8
  offsets : S=insert 0 (Q.filter (fun x => x%4=0))
  offsetBound : ∀ d ∈ S, d ≤ d1
  small : d1 ≤ 2*(t:ℤ)*4^j
  size : S.card ≤ j+2
  oddNonempty : (Q.filter oddZ).Nonempty
  oddSize : (Q.filter oddZ).card ≤ j+2
end OMA.GSrcLean
end

-- from module K6Res
section
namespace OMA.Six
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.Six
end

-- from module GSRegressCount
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean
end

-- from module GSRegress
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean
end

-- from module GSAlternating
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
structure Alternating (t j : ℕ) (p : ℤ → Prop) (Q : Finset ℤ) (r s : ℤ) : Prop where
  clique : IsClique p Q
  card : Q.card=j+3
  bound : ∀ x ∈ Q, x ≤ 8*(t:ℤ)*4^j
  rodd : r%2=1
  sodd : s%2=1
  sum : (r+s)%8=4
  classes : ∀ x ∈ Q, x%2=1 → x%8=r%8 ∨ x%8=s%8
  rmem : ∃ x ∈ Q, x%8=r%8
  smem : ∃ x ∈ Q, x%8=s%8
  active : ∀ x ∈ Q, x%8=r%8 → x ≤ 2*(t:ℤ)*4^j
  evenSize : ((insert 0 Q).filter (fun x => x%2=0)).card ≤ 5
end OMA.GSrcLean
end

-- from module GSLowBudget
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSLowCollision
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSForcing
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSLowKernels
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSSClimb
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean.Shaped
end

-- from module GSTriangle
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean
end

-- from module GSMixed
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSShortTriangle
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical

end OMA.GSrcLean
end

-- from module GSMixedShapes
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSZero
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSASExclusion
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSZeroShapes
section
namespace OMA.GSrcLean
open Finset OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSBottomCounts
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSFamilies
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSRemainingB
section
namespace OMA.GSrcLean
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean
end

-- from module GSSBudget
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean.Shaped
end

-- from module GSSExtension
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean.Shaped
end

-- from module GSSQuarter
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean.Shaped
end

-- from module GSSDefects
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean.Shaped
end

-- from module GSSLow
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean.Shaped
end

-- from module GSSLowKernels
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean.Shaped
end

-- from module GSSMixed
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean.Shaped
end

-- from module GSSOneOdd
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean.Shaped
end

-- from module GSSAS
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean.Shaped
end

-- from module GSSZero
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
noncomputable section
end
end OMA.GSrcLean.Shaped
end

-- from module GSSBottom
section
namespace OMA.GSrcLean.Shaped
open Finset Filter OMA.Four OMA.Residue
open scoped Classical
end OMA.GSrcLean.Shaped
end

-- from module GSShapedMain
section
namespace OMA.GSrcLean
end OMA.GSrcLean
end

-- from module AllKComplete
section
namespace OMA.AllK
end OMA.AllK
end

-- Site glue: the official statement for every k >= 2 through the merged reduction R1 (copied above). R1's H1,
-- the k = 3 bound 5/8, is OMA.Cipollini.atThreshold; R1's main supplies k = 2 (the upstream theorem
-- erdos_865.variants.k2) and the lower bounds. R1's H2: k = 4 from S_4, and k >= 5 from RSC(m) for every
-- m >= 1 (the base case, the shaped Theorem G and the shaped type (II) step), each followed by dense doubles.
-- Step proof (proverF2r for @YevhenDiachenko0): a consequence of the copied lemmas.
theorem OMA.solution : OMA.R_Erdos865_erdos_865_variants_sos_R3.H1 := by
  intro k δ hδ
  rcases k with _ | k
  · exact Filter.Eventually.of_forall fun N A _ _ =>
      ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
  · filter_upwards [OMA.AllK.ASProof.dense_doubles k δ hδ] with N hN A hA hD
    refine hN A hA (hD.trans ?_)
    exact_mod_cast Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, (Finset.mem_Icc.mp (hA hx.2)).2, hx.2⟩)
