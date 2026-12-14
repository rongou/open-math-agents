import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2_H3_R1

-- Step Erdos101.erdos_101.R9.H2.R5.H2.R1.H1.R2.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R9.H2.R5.H2.R1.H1.R2.H3.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H1 has the same text as hypothesis H1 of reduction Erdos101.erdos_101.R9.H2.R5.H2.R1.H1.R1.H3.R1, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R9.H2.R5.H2.R1.H1.R1.H3.R1.H1.lean

/-! Balanced blocks of sorted coordinates separate four vertices. -/

private lemma cutAtRank {n : ℕ} (hn : 0 < n) (y : Fin n ↪o ℝ) (t : ℕ) :
    ∃ c : ℝ, ∀ i : Fin n, (i.val < t → y i < c) ∧ (t ≤ i.val → c < y i) := by
  by_cases hz : t = 0
  · refine ⟨y ⟨0,hn⟩ - 1, fun i => ⟨by omega, fun _ => ?_⟩⟩
    have := y.monotone (show (⟨0,hn⟩ : Fin n) ≤ i from Nat.zero_le _)
    linarith
  by_cases ht : t < n
  · let a : Fin n := ⟨t-1,by omega⟩
    let b : Fin n := ⟨t,ht⟩
    obtain ⟨c,ha,hb⟩ := exists_between (y.strictMono (show a < b by
      change t-1 < t
      omega))
    exact ⟨c, fun i => ⟨fun h => (y.monotone (show i ≤ a from Nat.le_pred_of_lt h)).trans_lt ha,
      fun h => hb.trans_le (y.monotone (show b ≤ i from h))⟩⟩
  · refine ⟨y ⟨n-1,by omega⟩ + 1, fun i => ⟨fun _ => ?_, by have := i.isLt; omega⟩⟩
    have := y.monotone (show i ≤ (⟨n-1,by omega⟩ : Fin n) from Nat.le_pred_of_lt i.isLt)
    linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2_H3_R1.H1 := by
  classical
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (2/ε)
  have hKpos : 0 < K := by
    have : (0 : ℝ) < K := lt_trans (by positivity : (0 : ℝ) < 2/ε) hK
    exact_mod_cast this
  let E := Fin 5 → Fin (K+1)
  let e := Fintype.equivFin E
  refine ⟨Fintype.card E,K,?_⟩
  intro α V x hN hx
  let X := V.image x
  have hX : X.card = V.card := Finset.card_image_of_injOn hx
  let y := X.orderEmbOfFin hX
  let r (v : α) : ℕ := if h : x v ∈ X then
    ((X.orderIsoOfFin hX).symm ⟨x v,h⟩).val else 0
  have hr (v) (hv : v ∈ V) : ∃ i : Fin V.card, r v = i.val ∧ y i = x v := by
    have hm : x v ∈ X := Finset.mem_image_of_mem _ hv
    refine ⟨(X.orderIsoOfFin hX).symm ⟨x v,hm⟩, by simp [r,hm], ?_⟩
    exact congrArg Subtype.val ((X.orderIsoOfFin hX).apply_symm_apply ⟨x v,hm⟩)
  let k := V.card / K + 1
  have hk : 0 < k := Nat.succ_pos _
  have hmax : V.card < K*k := by
    dsimp [k]
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_lt V.card hKpos
    have := Nat.mod_add_div V.card K
    omega
  let b (v : α) := r v / k
  let D := (V ×ˢ V).filter (fun p => p.1 ≠ p.2 ∧ b p.1 = b p.2)
  let enc (p : α × α) := (p.1,r p.2 % k)
  have henc : Set.InjOn enc (↑D : Set _) := by
    rintro ⟨a,u⟩ hu ⟨a',v⟩ hv he
    obtain ⟨hm,_,hb⟩ := Finset.mem_filter.mp hu
    obtain ⟨hm',_,hb'⟩ := Finset.mem_filter.mp hv
    obtain ⟨rfl,hmr⟩ := Prod.mk.inj he
    have hd : r u / k = r v / k := hb.symm.trans hb'
    have hrv : r u = r v := by
      rw [← Nat.mod_add_div (r u) k, hmr, hd, Nat.mod_add_div]
    have huV := (Finset.mem_product.mp hm).2
    have hvV := (Finset.mem_product.mp hm').2
    obtain ⟨i,hi,hxi⟩ := hr u huV
    obtain ⟨j,hj,hxj⟩ := hr v hvV
    obtain rfl : i = j := Fin.ext (hi.symm.trans (hrv.trans hj))
    exact congrArg (Prod.mk _) (hx huV hvV (hxi.symm.trans hxj))
  have hcard : D.card ≤ V.card*k := by
    rw [← Finset.card_image_of_injOn henc]
    calc
      _ ≤ (V ×ˢ Finset.range k).card := Finset.card_le_card (by
        intro p hp
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1,
          Finset.mem_range.mpr (Nat.mod_lt _ hk)⟩)
      _ = _ := by simp
  choose cut hcut using cutAtRank (hKpos.trans_le hN) y
  let raw (s : E) (i : Fin 5) := cut ((s i).val*k)
  let safe (s : E) : Fin 5 → ℝ := if StrictMono (raw s) then raw s else fun i => i.val
  let c : Fin (Fintype.card E + 1) → Fin 5 → ℝ := Fin.lastCases (safe (fun _ => 0)) (fun j => safe (e.symm j))
  refine ⟨D,c,?_,fun p hp => (Finset.mem_filter.mp hp).2.1,?_,?_⟩
  · have hkn : k*K ≤ 2*V.card := by
      dsimp [k]
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.div_mul_le_self V.card K
      omega
    have hkn' : (k : ℝ)*K ≤ 2*V.card := by exact_mod_cast hkn
    have hεK := (div_lt_iff₀ hε).mp hK
    have hbound : (k : ℝ) ≤ ε*V.card := by
      apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < K by exact_mod_cast hKpos)).mp
      · nlinarith [mul_le_mul_of_nonneg_left hεK.le (show 0 ≤ (V.card : ℝ) by positivity)]
    have hc' : (D.card : ℝ) ≤ V.card * (k : ℝ) := by exact_mod_cast hcard
    nlinarith [mul_le_mul_of_nonneg_left hbound (show 0 ≤ (V.card : ℝ) by positivity)]
  · intro j
    have hs (s : E) : StrictMono (safe s) := by
      dsimp [safe]
      split_ifs with h
      · exact h
      · intro a b hab
        exact Nat.cast_lt.mpr (show a.val < b.val from hab)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [c, Fin.lastCases_last] using hs (fun _ => 0)
    · simpa only [c, Fin.lastCases_castSucc] using hs (e.symm i)
  · intro A hAV h4 hfree
    have hinj : Set.InjOn b (↑A : Set α) := by
      intro u hu v hv huv
      by_contra hne
      exact hfree (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hAV hu,hAV hv⟩,
        hne,huv⟩) ⟨hu,hv⟩
    let B := A.image b
    let z := B.orderEmbOfCardLe (k := 4) (by simpa [B,Finset.card_image_of_injOn hinj] using h4)
    have hz (i : Fin 4) : z i ∈ B := Finset.orderEmbOfCardLe_mem ..
    have witness (i : Fin 4) : ∃ v ∈ A, b v = z i := Finset.mem_image.mp (hz i)
    have ltK (i : Fin 4) : z i < K := by
      obtain ⟨v,hv,he⟩ := witness i
      obtain ⟨j,hj,_⟩ := hr v (hAV hv)
      rw [← he]
      exact (Nat.div_lt_iff_lt_mul hk).mpr ((hj ▸ j.isLt).trans hmax)
    let s : E := Fin.lastCases ⟨K,Nat.lt_succ_self _⟩
      (fun i => ⟨z i,(ltK i).trans (Nat.lt_succ_self _)⟩)
    have intervals (i : Fin 4) : ∃ v ∈ A, raw s i.castSucc < x v ∧ x v < raw s i.succ := by
      obtain ⟨v,hv,he⟩ := witness i
      obtain ⟨j,hj,hxj⟩ := hr v (hAV hv)
      have hl : (s i.castSucc).val = z i := by simp [s]
      have hu : z i < (s i.succ).val := by
        refine Fin.lastCases ?_ (fun t => ?_) i
        · change z (Fin.last 3) < (s (Fin.last 4)).val
          simpa only [s, Fin.lastCases_last] using ltK (Fin.last 3)
        · rw [← Fin.castSucc_succ]
          simpa only [s, Fin.lastCases_castSucc] using z.strictMono (show t.castSucc < t.succ from Fin.castSucc_lt_succ)
      refine ⟨v,hv,?_,?_⟩
      · apply hxj ▸ (hcut _ j).2
        rw [hl, ← he, ← hj]
        exact Nat.div_mul_le_self _ _
      · apply hxj ▸ (hcut _ j).1
        rw [← hj]
        exact (Nat.div_lt_iff_lt_mul hk).mp (he.trans_lt hu)
    have hs : StrictMono (raw s) := Fin.strictMono_iff_lt_succ.mpr fun i => by
      obtain ⟨v,_,hl,hu⟩ := intervals i
      exact hl.trans hu
    refine ⟨(e s).castSucc,?_⟩
    simpa [c,safe,hs] using intervals
