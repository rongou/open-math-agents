import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R2

-- Credit: @leirosario97-debug. The team plan is recorded in desk note 417654.



namespace CarryDensityScout

open Finset

theorem mask_power (p : ℝ) (hp : 3 ≤ p) (J : ℕ) :
    ((p + 1) / (2*p))^J ≤ (1/2 : ℝ)^J + 3/p * (2/3 : ℝ)^J := by
  have hpos : 0 < p := by linarith
  have he : (p + 1)/(2*p) = 1/2 + 1/(2*p) := by field_simp <;> ring
  have hceil : (p + 1)/(2*p) ≤ 2/3 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  induction J with
  | zero => simp; positivity
  | succ J ih =>
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (p+1)/(2*p)) hceil J
    have h₁ := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/2)
    have h₂ := mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ) ≤ 1/(2*p))
    rw [pow_succ, pow_succ, pow_succ]
    calc
      _ = 1/2 * ((p+1)/(2*p))^J + 1/(2*p) * ((p+1)/(2*p))^J := by
        conv_lhs => rhs; rw [he]
        ring
      _ ≤ _ := add_le_add h₁ h₂
      _ = _ := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

theorem harmonic_dyadic (L : ℕ) :
    (∑ i ∈ range (2^L), (1:ℝ)/((i:ℝ)+1)) ≤ 1 + (L:ℝ) := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    let b := 2^L
    have hb : 0 < b := by dsimp [b]; positivity
    have hblock : (∑ i ∈ range b, (1:ℝ)/(((b+i:ℕ):ℝ)+1)) ≤ 1 := by
      calc
        _ ≤ ∑ i ∈ range b, (1:ℝ)/(b:ℝ) := by
          apply sum_le_sum
          intro i _
          apply one_div_le_one_div_of_le (by exact_mod_cast hb)
          push_cast
          linarith [show (0:ℝ) ≤ i by positivity]
        _ = 1 := by simp [nsmul_eq_mul, Nat.ne_of_gt hb]
    rw [show 2^(L+1) = b+b by dsimp [b]; rw [pow_succ]; omega, sum_range_add]
    push_cast
    change (∑ i ∈ range b, (1:ℝ)/((i:ℝ)+1)) + _ ≤ _
    push_cast at hblock
    linarith

theorem square_sum (R : ℕ) :
    (∑ i ∈ range R, (1:ℝ)/((i:ℝ)+2)^2) ≤ 1 - 1/((R:ℝ)+1) := by
  induction R with
  | zero => norm_num
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have ht : 1/((R:ℝ)+2)^2 ≤ 1/((R:ℝ)+1) - 1/((R:ℝ)+2) := by
      field_simp <;> nlinarith [show (0:ℝ) ≤ R by positivity]
    rw [show (R:ℝ)+1+1 = (R:ℝ)+2 by ring]
    linarith

theorem cutoff_base {p X J : ℕ} (hp : 0 < p) (h : p^(J+2) ≤ X) :
    p < 2^(Nat.log 2 X / (J+2) + 1) := by
  have ha := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hp.ne') (J+2)
  rw [← pow_mul] at ha
  have hb := Nat.le_log_of_pow_le (by decide : 1 < 2) (ha.trans h)
  have hc : Nat.log 2 p ≤ Nat.log 2 X / (J+2) :=
    (Nat.le_div_iff_mul_le (by omega)).2 hb
  exact Nat.lt_pow_of_log_lt (by decide) (by omega)

theorem geometric_rate (J : ℕ) :
    (1 + (J:ℝ)) * (1/2:ℝ)^J ≤ 1 ∧
    (2 + (J:ℝ)) * (2/3:ℝ)^J ≤ 2 := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rcases ih with ⟨h₁, h₂⟩
    push_cast
    rw [pow_succ, pow_succ]
    constructor
    · nlinarith [show 0 ≤ (J:ℝ)*(1/2:ℝ)^J by positivity]
    · nlinarith [show 0 ≤ (J:ℝ)*(2/3:ℝ)^J by positivity]

theorem scaled_harmonic_rate (L J : ℕ)
    (hL : ((L:ℝ)-1)*((J:ℝ)+2) ≤ (2:ℝ)^(J+1)) :
    ((J:ℝ)+1)*((1/2:ℝ)^J*(1+(L:ℝ)) + 3*(2/3:ℝ)^J) ≤ 10 := by
  obtain ⟨h₁,h₂⟩ := geometric_rate J
  have hi : (2:ℝ)^J*(1/2:ℝ)^J = 1 := by
    rw [← mul_pow]; norm_num
  have hx := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (1/2:ℝ)^J)
  rw [pow_succ] at hx
  by_cases h : 1 ≤ L
  · have hn : 0 ≤ ((L:ℝ)-1)*(1/2:ℝ)^J := by
      have : (1:ℝ) ≤ L := by exact_mod_cast h
      positivity
    nlinarith [show 0 ≤ (2/3:ℝ)^J by positivity]
  · have hz : L = 0 := by omega
    subst L
    norm_num at *
    nlinarith [show 0 ≤ (2/3:ℝ)^J by positivity]

end CarryDensityScout




namespace CarryDensityCount
open Finset

def words (p : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | j+1 => ((range ((p+1)/2) ×ˢ words p j).image
    (fun a => p^j*a.1 + a.2))

theorem words_card (p j : ℕ) : (words p j).card ≤ ((p+1)/2)^j := by
  induction j with
  | zero => simp [words]
  | succ j ih =>
    calc
      _ ≤ (range ((p+1)/2) ×ˢ words p j).card := card_image_le
      _ ≤ _ := by
        rw [card_product, card_range, pow_succ']
        exact Nat.mul_le_mul_left _ ih

theorem words_mem (p x j : ℕ) (hp : 0 < p)
    (low : ∀ r, 1 ≤ r → r ≤ j → 2*(x % p^r) < p^r) :
    x % p^j ∈ words p j := by
  induction j with
  | zero => simpa [words] using Nat.mod_one x
  | succ j ih =>
    let s := p^j
    let v := x % p^(j+1)
    have hs : 0 < s := pow_pos hp _
    have hv : 2*v < s*p := by simpa [v,s,pow_succ] using low (j+1) (by omega) le_rfl
    have hmul := Nat.div_mul_le_self v s
    have hd : 2*(v/s) < p := by
      by_contra! h
      have h' := Nat.mul_le_mul_right s h
      nlinarith
    have hm : v % s = x % s := Nat.mod_mod_of_dvd _ (by
      dsimp [s]
      rw [pow_succ]
      exact dvd_mul_right _ _)
    apply mem_image.mpr
    refine ⟨(v/s, v%s), mem_product.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
    · rw [hm]
      exact ih (fun r hr hr' => low r hr (by omega))
    · change s*(v/s) + v%s = v
      simpa [Nat.add_comm] using Nat.mod_add_div v s

def rows (M T p i j : ℕ) : Finset ℕ := (range T).filter (fun t =>
  (M*(t+1)-1)%p = i ∧ ((Icc 1 j).filter (fun r =>
    p^r ≤ 2*((M*(t+1)-1-i)/p % p^r))) = ∅)

theorem mem_rows {M T p i j t : ℕ} : t ∈ rows M T p i j ↔
    t ∈ range T ∧ (M*(t+1)-1)%p = i ∧
    ∀ r ∈ Icc 1 j, 2*((M*(t+1)-1-i)/p % p^r) < p^r := by
  simp only [rows, mem_filter, filter_eq_empty_iff, not_le]

theorem rows_card (M T p i j : ℕ) (hM : 0 < M) (hp : 0 < p) :
    (rows M T p i j).card ≤ (M*T / p^(j+1)+1)*((p+1)/2)^j := by
  let x (t : ℕ) := (M*(t+1)-1-i)/p
  let s := p^j
  let f (t : ℕ) := (x t / s, x t % s)
  let Z := range (M*T / p^(j+1)+1) ×ˢ words p j
  have h : (rows M T p i j).card ≤ Z.card := by
    apply card_le_card_of_injOn f
    · intro t ht
      obtain ⟨ht,hi,hr⟩ := mem_rows.mp ht
      apply mem_product.mpr
      constructor
      · apply mem_range.mpr
        change (M*(t+1)-1-i)/p/p^j < _
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        have hmt := Nat.mul_le_mul_left M (show t+1 ≤ T from mem_range.mp ht)
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      · exact words_mem p (x t) j hp (fun r hr₁ hr₂ => hr r (mem_Icc.mpr ⟨hr₁,hr₂⟩))
    · intro t ht u hu heq
      have hv₁ := congrArg Prod.fst heq
      have hv₂ := congrArg Prod.snd heq
      change x t / s = x u / s at hv₁
      change x t % s = x u % s at hv₂
      have hx : x t = x u := by
        have ha := Nat.mod_add_div (x t) s
        rw [hv₁,hv₂,Nat.mod_add_div] at ha
        exact ha.symm
      have restore (v : ℕ) (hv : v ∈ rows M T p i j) :
          i + p*x v = M*(v+1)-1 := by
        have hmod := (mem_rows.mp hv).2.1
        have hd := Nat.mod_add_div (M*(v+1)-1) p
        rw [hmod] at hd
        have hsub : M*(v+1)-1-i = p*((M*(v+1)-1)/p) := by omega
        simp [x,hsub,hp.ne',hd]
      have h₁ := restore t ht
      have h₂ := restore u hu
      rw [hx] at h₁
      have hm₁ : 0 < M*(t+1) := by positivity
      have hm₂ : 0 < M*(u+1) := by positivity
      have he : M*(t+1) = M*(u+1) := by omega
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hM he)
  apply h.trans
  exact (by simpa [Z] using Nat.mul_le_mul_left (M*T / p^(j+1)+1) (words_card p j))

end CarryDensityCount


namespace CarryDensityAssembly
open Finset CarryDensityCount CarryDensityScout

def activeRows (M T i J p : ℕ) : Finset ℕ :=
  if p^(J+2) ≤ M*T then rows M T p i J else ∅

theorem activeRows_bound (M T i J u : ℕ) (hM : 0 < M) :
    let p := u+3
    ((activeRows M T i J p).card : ℝ) ≤
      (2*(M*T:ℕ):ℝ) * ((1/2:ℝ)^J / ((u:ℝ)+1) +
        3*(2/3:ℝ)^J / ((u:ℝ)+2)^2) := by
  dsimp only
  let p := u+3
  let X := M*T
  let q := p^(J+1)
  have hp : 0 < p := by dsimp [p]; omega
  have hpR : (3:ℝ) ≤ p := by dsimp [p]; push_cast; linarith [show (0:ℝ) ≤ u by positivity]
  by_cases hc : p^(J+2) ≤ X
  · have hq : q ≤ X := (Nat.pow_le_pow_right hp (by omega : J+1 ≤ J+2)).trans hc
    have hc₁ : ((X/q + 1 : ℕ):ℝ) * (q:ℝ) ≤ 2*(X:ℝ) := by
      exact_mod_cast (show (X/q+1)*q ≤ 2*X by
        rw [Nat.add_mul, Nat.one_mul]
        have := Nat.div_mul_le_self X q
        omega)
    have hqr : 0 < (q:ℝ) := by dsimp [q]; positivity
    have hb : (((p+1)/2:ℕ):ℝ) ≤ ((p:ℝ)+1)/2 := by
      have h := Nat.div_mul_le_self (p+1) 2
      exact (le_div_iff₀ (by norm_num)).2 (by exact_mod_cast h)
    have hrow := rows_card M T p i J hM hp
    have hrowR : ((rows M T p i J).card : ℝ) ≤
        ((X/q+1:ℕ):ℝ) * ((((p+1)/2:ℕ):ℝ)^J) := by exact_mod_cast hrow
    have hprod := mul_le_mul ((le_div_iff₀ hqr).2 hc₁)
      (pow_le_pow_left₀ (by positivity) hb J) (by positivity) (by positivity)
    have hident : 2*(X:ℝ)/(q:ℝ)*(((p:ℝ)+1)/2)^J =
        2*(X:ℝ)*(((p:ℝ)+1)/(2*(p:ℝ)))^J/(p:ℝ) := by
      dsimp [q]
      push_cast
      rw [pow_succ]
      simp only [div_pow,mul_pow]
      field_simp
    have hm := mask_power (p:ℝ) hpR J
    have hsmall : ((1/2:ℝ)^J + 3/(p:ℝ)*(2/3:ℝ)^J)/(p:ℝ) ≤
        (1/2:ℝ)^J / ((u:ℝ)+1) + 3*(2/3:ℝ)^J / ((u:ℝ)+2)^2 := by
      rw [add_div]
      apply add_le_add
      · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        dsimp [p]; push_cast; linarith
      · rw [show 3/(p:ℝ)*(2/3:ℝ)^J/(p:ℝ) = 3*(2/3:ℝ)^J/(p:ℝ)^2 by ring]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        dsimp [p]; push_cast; nlinarith [show (0:ℝ) ≤ u by positivity]
    change ((activeRows M T i J p).card:ℝ) ≤ _
    rw [activeRows, if_pos hc]
    push_cast
    calc
      _ ≤ _ := hrowR.trans hprod
      _ = _ := hident
      _ = 2*(X:ℝ)*((((p:ℝ)+1)/(2*(p:ℝ)))^J/(p:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right hm (by positivity)).trans hsmall) (by positivity)
      _ = _ := by simp [X]
  · change ((activeRows M T i J p).card:ℝ) ≤ _
    rw [activeRows, if_neg hc]
    simp only [card_empty, Nat.cast_zero]
    positivity

theorem layer_bound (M T i J L : ℕ) (hM : 0 < M) :
    (((range (2^L)).biUnion (fun u => activeRows M T i J (u+3))).card : ℝ) ≤
      2*(M*T:ℕ)*((1/2:ℝ)^J*(1+(L:ℝ)) + 3*(2/3:ℝ)^J) := by
  have hcard := card_biUnion_le (s := range (2^L)) (t := fun u => activeRows M T i J (u+3))
  have hcast : (((range (2^L)).biUnion (fun u => activeRows M T i J (u+3))).card : ℝ) ≤
      ∑ u ∈ range (2^L), ((activeRows M T i J (u+3)).card:ℝ) := by exact_mod_cast hcard
  apply hcast.trans
  calc
    _ ≤ _ := sum_le_sum (fun u _ => activeRows_bound M T i J u hM)
    _ = 2*(M*T:ℕ)*((1/2:ℝ)^J*(∑ u ∈ range (2^L), 1/((u:ℝ)+1)) +
      3*(2/3:ℝ)^J*(∑ u ∈ range (2^L), 1/((u:ℝ)+2)^2)) := by
        simp only [mul_sum,sum_add_distrib,mul_add,div_eq_mul_inv,one_mul,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add (mul_le_mul_of_nonneg_left (harmonic_dyadic L) (by positivity))
      calc
        _ ≤ 3*(2/3:ℝ)^J*1 := mul_le_mul_of_nonneg_left
          ((square_sum _).trans (sub_le_self _ (by positivity)))
          (by positivity)
        _ = _ := mul_one _

end CarryDensityAssembly


open Finset CarryDensityCount CarryDensityScout CarryDensityAssembly

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R2.H2 := by
  classical
  intro k B M hB hk hM _ C hC
  let K := 20*C*M*(k+1)
  refine ⟨2^(2^K), ?_⟩
  intro T hT
  let X := M*T
  let J := Nat.log 2 (Nat.log 2 X)
  let L := Nat.log 2 X / (J+2) + 1
  let layer (i : ℕ) := (range (2^L)).biUnion (fun u => activeRows M T i J (u+3))
  let E := (range (k+1)).biUnion layer
  have hm : 0 < M := by omega
  have htX : T ≤ X := Nat.le_mul_of_pos_left _ hm
  have hK : K ≤ J := Nat.le_log_of_pow_le (by decide)
    (Nat.le_log_of_pow_le (by decide) (hT.trans htX))
  have hlog : Nat.log 2 X < 2^(J+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hL : ((L:ℝ)-1)*((J:ℝ)+2) ≤ (2:ℝ)^(J+1) := by
    have h := Nat.div_mul_le_self (Nat.log 2 X) (J+2)
    dsimp only [L]
    push_cast
    rw [add_sub_cancel_right]
    exact_mod_cast h.trans hlog.le
  refine ⟨E, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
    obtain ⟨u,hu,ht⟩ := mem_biUnion.mp ht
    unfold activeRows at ht
    split at ht
    · exact (mem_rows.mp ht).1
    · simpa using ht
  · let A := (1/2:ℝ)^J*(1+(L:ℝ)) + 3*(2/3:ℝ)^J
    have ha : 0 ≤ A := by dsimp [A]; positivity
    have hscale : ((J:ℝ)+1)*A ≤ 10 := scaled_harmonic_rate L J hL
    have hsum : (E.card:ℝ) ≤ ∑ i ∈ range (k+1), ((layer i).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s := range (k+1)) (t := layer))
    have htotal : (E.card:ℝ) ≤ ((k:ℝ)+1)*(2*(X:ℝ)*A) := by
      apply hsum.trans
      calc
        _ ≤ ∑ _i ∈ range (k+1), 2*(X:ℝ)*A :=
          sum_le_sum (fun i _ => layer_bound M T i J L hm)
        _ = _ := by simp [nsmul_eq_mul]
    have hcoef : 20*(C:ℝ)*M*((k:ℝ)+1) ≤ (J:ℝ)+1 := by
      have h : 20*(C:ℝ)*M*((k:ℝ)+1) ≤ (J:ℝ) := by exact_mod_cast hK
      linarith
    have hprod := mul_le_mul_of_nonneg_right hcoef ha
    have hone : (C:ℝ)*((k:ℝ)+1)*2*M*A ≤ 1 := by nlinarith
    have hend := mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ (C:ℝ))
    have ht := mul_le_mul_of_nonneg_right hone (by positivity : 0 ≤ (T:ℝ))
    dsimp [X] at hend
    push_cast at hend
    exact_mod_cast (show (C:ℝ)*E.card ≤ (T:ℝ) by nlinarith)
  · intro t ht hnot p hp hpB hc i hi hmod
    by_contra! hn
    apply hnot
    have hp3 : 3 ≤ p := by omega
    have hpL := cutoff_base hp.pos hc
    apply mem_biUnion.mpr
    refine ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr ?_⟩
    refine ⟨p-3, mem_range.mpr (by change p < 2^L at hpL; omega), ?_⟩
    rw [Nat.sub_add_cancel hp3, activeRows, if_pos hc]
    apply mem_rows.mpr
    refine ⟨mem_range.mpr ht,hmod,?_⟩
    intro r hr
    have h₁ := (mem_Icc.mp hr).1
    exact hn.2 r h₁
