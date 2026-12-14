import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-! Four-cycle supersaturation on the upper side of the hexagon problem. -/

open Finset SimpleGraph
open scoped Classical

namespace SquarePrice




theorem quartic {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ s^4 - 3*s^2 + (1414213562/1000000000:ℝ)*s + (61141/100000:ℝ) := by
  let a : ℝ := 10833505/10000000
  have h₁ : 0 ≤ s^2 + 2*a*s + 3*a^2-3 := by
    dsimp [a]
    nlinarith only [sq_nonneg s,hs]
  have h₂ : 0 ≤ (1414213562/1000000000:ℝ) + 4*a^3-6*a := by norm_num [a]
  have h₃ : 0 ≤ (61141/100000:ℝ)+3*a^2-3*a^4 := by norm_num [a]
  have e := mul_nonneg (sq_nonneg (s-a)) h₁
  have f := mul_nonneg h₂ hs
  dsimp only [a] at e f h₃ ⊢
  linarith only [e,f,h₃]

theorem one_book {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    3 ≤ x*y/2 + 1/x + 1/y + (61141/100000:ℝ)*x := by
  let s := 1/Real.sqrt x
  have sp : 0<s := one_div_pos.mpr (Real.sqrt_pos.2 hx)
  have iden : x=1/s^2 := by
    dsimp only [s]
    rw [one_div_pow,one_div_one_div,Real.sq_sqrt hx.le]
  rw [iden]
  let r : ℝ := 1414213562/1000000000
  have rp : 0 ≤ 2-r^2 := by norm_num [r]
  have aux : 2*r*s*y ≤ y^2 + 2*s^2 := by
    nlinarith only [sq_nonneg (y-r*s),mul_nonneg rp (sq_nonneg s)]
  have h := quartic sp.le
  change 0 ≤ s^4 - 3*s^2 + r*s + (61141/100000:ℝ) at h
  have g := mul_nonneg h hy.le
  skip
  field_simp
  dsimp only [r] at aux g
  linarith only [aux,g]

theorem either_lost {x : ℝ} (hx : 0<x) : 3 ≤ 9/4*x+1/x := by
  field_simp
  nlinarith only [sq_nonneg (3*x-2)]

theorem both_books {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    3 ≤ x*y/4+1/x+1/y+(61141/100000:ℝ)*x+(61141/100000:ℝ)*y := by
  have h {z : ℝ} (hz : 0<z) : 3/2 ≤ 1/z+(61141/100000:ℝ)*z := by
    skip
    field_simp
    nlinarith only [sq_nonneg (3*z-4),sq_nonneg z]
  nlinarith only [h hx,h hy,mul_nonneg hx.le hy.le]

theorem end_price {x k l a b z : ℝ}
    (hx : 0 ≤ x) (hk : 0 ≤ k) (hkx : k ≤ x) (hl : 0 ≤ l)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : x-k/2-l ≤ a)
    (z0 : z ≤ x*b) (z1 : z ≤ x*b/2+(61141/100000:ℝ)*x) (z2 : z ≤ 9/4*x) :
    z ≤ a*b+(61141/100000:ℝ)*k+9/2*l := by
  skip
  by_cases low : b ≤ 2*(61141/100000:ℝ)
  · nlinarith only [z0,mul_le_mul_of_nonneg_right hq hb,
      mul_nonneg hk (sub_nonneg.mpr low),mul_nonneg hl (sub_nonneg.mpr
        (low.trans (by norm_num : 2*(61141/100000:ℝ) ≤ 9/2)))]
  by_cases mid : b ≤ 9/2
  · nlinarith only [z1,mul_le_mul_of_nonneg_right hq hb,
      mul_nonneg (sub_nonneg.mpr hkx) (sub_nonneg.mpr (le_of_not_ge low)),
      mul_nonneg hl (sub_nonneg.mpr mid)]
  have hb' : 9/2 ≤ b := le_of_not_ge mid
  have hp : (0:ℝ) ≤ 61141/100000 := by norm_num 
  nlinarith only [z2,mul_nonneg ha (sub_nonneg.mpr hb'),hq,hkx,mul_nonneg hp hk]

theorem pair_price {x y k j l m a b : ℝ} (hx : 0<x) (hy : 0<y)
    (hk : 0≤k) (hkx : k≤x) (hj : 0≤j) (hjy : j≤y) (hl : 0≤l) (hm : 0 ≤ m)
    (ha : 0≤a) (hb : 0≤b) (hq : x-k/2-l≤a) (hr : y-j/2-m≤b) :
    3 ≤ a*b + 1/x + 1/y + (61141/100000:ℝ)*(k+j) + 9/2*(l+m) := by
  let F := fun (z : ℝ) => 3-1/x-1/y-z
  have ix : 0 ≤ 1/x := by positivity
  have iy : 0 ≤ 1/y := by positivity
  have px : 0 ≤ (61141/100000:ℝ)*x := by exact mul_nonneg (by norm_num ) hx.le
  have pj : 0 ≤ (61141/100000:ℝ)*j := by exact mul_nonneg (by norm_num ) hj
  have c0 := @end_price y j m b x (F 0) hy.le hj hjy hm hb hx.le hr
    (by dsimp [F]; linarith only [UpperDegree.cubic_edge_lower hx hy (D:=1) (by norm_num)])
    (by dsimp [F]; linarith only [one_book hy hx])
    (by dsimp [F]; linarith only [either_lost hy,ix])
  have c1 := @end_price y j m b (x/2) (F ((61141/100000:ℝ)*x)) hy.le hj hjy hm hb (by positivity) hr
    (by dsimp [F]; linarith only [one_book hx hy])
    (by dsimp [F]; linarith only [both_books hx hy])
    (by dsimp [F]; linarith only [either_lost hy,ix,px])
  have cf := @end_price x k l a b (F ((61141/100000:ℝ)*j+9/2*m)) hx.le hk hkx hl ha hb hq
    (by dsimp [F] at *; linarith only [c0])
    (by dsimp [F] at *; linarith only [c1])
    (by dsimp [F]; linarith only [either_lost hx,iy,pj,hm])
  dsimp [F] at cf
  linarith only [cf]

open UpperTurns

theorem degree_sum_real {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ v, (G.degree v : ℝ)) = 2*G.edgeFinset.card := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem book_budget {n : ℕ} {G : SimpleGraph (Fin n)} (hf : (cycleGraph 6).Free G) :
    ∃ K : Fin n → Fin n → ℕ,
      (∀ u v, K u v ≤ G.degree v) ∧
      (∀ u v z, z ≠ v → G.Adj u z → (G.neighborFinset v ∩ G.neighborFinset z).card ≤ K u v) ∧
      (∑ d : G.Dart, (K d.snd d.fst : ℝ)) ≤
        6*(G.edgeFinset.card : ℝ) + (G.labelledCopyCount (cycleGraph 4) : ℝ)/2 := by
  classical
  let c := fun v z => (G.neighborFinset v ∩ G.neighborFinset z).card
  let Z := fun v => univ.filter (fun z => z≠v ∧ 4 ≤ c v z)
  let W := fun u v => 3 + ∑ z ∈ Z v, if G.Adj z u then c v z-3 else 0
  let K := fun u v => min (W u v) (G.degree v)
  refine ⟨K,fun u v => min_le_right _ _,?_,?_⟩
  · intro u v z zv uz
    apply le_min
    · change c v z ≤ 3 + _
      by_cases small : c v z ≤ 3
      · omega
      have h := single_le_sum (s := Z v) (f := fun w => if G.Adj w u then c v w-3 else 0)
        (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,zv,by omega⟩)
      simp only [uz.symm,if_true] at h
      omega
    · simpa only [card_neighborFinset_eq_degree] using card_le_card
        (inter_subset_left (s₁ := G.neighborFinset v) (s₂ := G.neighborFinset z))
  · have count (v z : Fin n) : ∑ u ∈ G.neighborFinset v, (if G.Adj z u then c v z-3 else 0) = c v z*(c v z-3) := by
      have eq : (G.neighborFinset v).filter (fun u => G.Adj z u) =
          G.neighborFinset v ∩ G.neighborFinset z := by
        ext u
        simp only [mem_filter,mem_inter,mem_neighborFinset]
      rw [← sum_filter,eq,sum_const,nsmul_eq_mul,Nat.cast_id]
    have row (v : Fin n) :
        ∑ u ∈ G.neighborFinset v, K u v ≤ 3*G.degree v + ∑ z ∈ Z v, c v z*(c v z-1) := by
      apply (sum_le_sum (s := G.neighborFinset v) (fun u _ => min_le_left (W u v) (G.degree v))).trans
      dsimp only [W]
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_neighborFinset_eq_degree,sum_comm]
      simp only [count,mul_comm (G.degree v) 3]
      exact Nat.add_le_add_left (sum_le_sum (fun z _ => Nat.mul_le_mul_left _ (by omega))) _
    have mass := sum_le_sum (s:=univ) (fun v _ => row v)
    rw [sum_add_distrib,← mul_sum,G.sum_degrees_eq_twice_card_edges] at mass
    have squares : 2*(∑ v, ∑ z ∈ Z v, c v z*(c v z-1)) ≤ G.labelledCopyCount (cycleGraph 4) := wide_squares hf
    have tot : 2*(∑ v, ∑ u ∈ G.neighborFinset v, K u v) ≤
        12*G.edgeFinset.card + G.labelledCopyCount (cycleGraph 4) := by omega
    have re : 2*(∑ v, ∑ u ∈ G.neighborFinset v, (K u v:ℝ)) ≤
        12*(G.edgeFinset.card:ℝ) + G.labelledCopyCount (cycleGraph 4) := by exact_mod_cast tot
    rw [sum_darts_by_neighbors G (fun v u => (K u v:ℝ))]
    linarith only [re]

theorem triangle_budget {n : ℕ} {G : SimpleGraph (Fin n)} (hf : (cycleGraph 6).Free G) :
    ∑ d : G.Dart, (2+((G.neighborFinset d.fst ∩ G.neighborFinset d.snd).card : ℝ))
      ≤ 12*(G.edgeFinset.card:ℝ) := by
  classical
  rw [sum_darts_by_neighbors G (fun v u => (2+((G.neighborFinset v ∩ G.neighborFinset u).card : ℝ)))]
  have row (v : Fin n) :
      (∑ u ∈ G.neighborFinset v, (2+((G.neighborFinset v ∩ G.neighborFinset u).card : ℝ))) ≤ 6*G.degree v := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree]
    have tri : ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v ∩ G.neighborFinset u).card : ℝ) ≤ 4*G.degree v := by
      exact_mod_cast local_triangle_sum hf v
    linarith only [tri]
  have all := sum_le_sum (s:=univ) (fun v _ => row v)
  rw [← mul_sum,degree_sum_real] at all
  linarith only [all]

theorem scaled_pair_price {D x y k j l m a b : ℝ} (hp : 0<D) (hx : 0<x) (hy : 0<y)
    (hk : 0 ≤ k) (hkx : k ≤ x) (hj : 0 ≤ j) (hjy : j ≤ y) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : x-k/2-l ≤ a) (hr : y-j/2-m ≤ b) :
    3*D^2 ≤ a*b + D^3*(1/x+1/y) + D*((61141/100000:ℝ)*(k+j)+9/2*(l+m)) := by
  have qq {x k l a : ℝ} (h : x-k/2-l ≤ a) : x/D-k/D/2-l/D ≤ a/D := by
    convert! div_le_div_of_nonneg_right h hp.le using 1 <;> ring
  have base := pair_price (div_pos hx hp) (div_pos hy hp) (div_nonneg hk hp.le)
    (div_le_div_of_nonneg_right hkx hp.le) (div_nonneg hj hp.le) (div_le_div_of_nonneg_right hjy hp.le)
    (div_nonneg hl hp.le) (div_nonneg hm hp.le) (div_nonneg ha hp.le) (div_nonneg hb hp.le)
    (qq hq) (qq hr)
  convert! mul_le_mul_of_nonneg_right base (sq_nonneg D) using 1 <;> field_simp [hp.ne',hx.ne',hy.ne'] <;> ring

theorem finite_bound {n : ℕ} {G : SimpleGraph (Fin n)} (hf : (cycleGraph 6).Free G)
    (E : Finset (Fin n × Fin n))
    (cover : ∀ {x u v y}, G.Adj x u → G.Adj u v → G.Adj v y →
      x≠v → y≠u → x≠y → (x,y)∈E) {D : ℝ} (hp : 0<D) :
    6*(G.edgeFinset.card:ℝ)*D^2 ≤ E.card+2*n*D^3+
      D*((61141/100000:ℝ)*(G.labelledCopyCount (cycleGraph 4):ℝ)+(12*(61141/100000:ℝ)+108)*G.edgeFinset.card) := by
  classical
  obtain ⟨K,small,bound,budget⟩ := book_budget hf
  let R := fun u v => (G.neighborFinset u ∩ G.neighborFinset v).card
  let L := fun u v => 2+(R v u:ℝ)
  obtain ⟨S,T,pol,quota⟩ := ordered_edge_quotas hf K R bound
    (fun v z adj => by simp [R,inter_comm])
  let A := fun u v => ((S u v).card+((T u v).card:ℝ))/2
  have ap (u v) : 0 ≤ A u v := by dsimp only [A]; positivity
  have lp (u v) : 0 ≤ L u v := by dsimp only [L]; positivity
  have q {u v : Fin n} (h : G.Adj u v) :
      (G.degree v:ℝ)-(K u v:ℝ)/2-L u v ≤ A u v := by
    have raw := quota u v h
    have eq : R u v = R v u := by simp [R,inter_comm]
    have nat : 2*G.degree v ≤ (S u v).card+(T u v).card+2*(2+R v u)+K u v := by omega
    have re : 2*(G.degree v:ℝ) ≤ (S u v).card+((T u v).card:ℝ)+2*(2+(R v u:ℝ))+(K u v:ℝ) := by
      exact_mod_cast nat
    dsimp only [A,L]
    linarith only [re]
  have one (U : Fin n → Fin n → Finset (Fin n)) (hU : U ∈ [S,T])
      (W : Fin n → Fin n → Finset (Fin n)) (hW : W ∈ [S,T]) :
      (∑ d : G.Dart, ((U d.snd d.fst).card:ℝ)*(W d.fst d.snd).card) ≤ E.card := by
    exact_mod_cast policy_capacity_on hf (le_refl G) U W (pol U hU).1 (pol W hW).1 (pol U hU).2
      (pol W hW).2 E (by
        intro a b x y ab hx hy
        obtain ⟨ax,xb,bx⟩ := (pol U hU).1 hx
        obtain ⟨by',ya,ay⟩ := (pol W hW).1 hy
        exact cover ax.symm ab by' xb ya (fun e => ay (e ▸ ax)))
  have cap : ∑ d : G.Dart, A d.snd d.fst * A d.fst d.snd ≤ E.card := by
    have cs := one S (by simp) S (by simp)
    have ct := one S (by simp) T (by simp)
    have tc := one T (by simp) S (by simp)
    have tt := one T (by simp) T (by simp)
    dsimp only [A]
    simp only [div_mul_div_comm,add_mul,mul_add,← sum_div,sum_add_distrib]
    linarith only [cs,ct,tc,tt]
  have dp {u v : Fin n} (h : G.Adj u v) : 0 < (G.degree u:ℝ) := by
    exact_mod_cast (G.degree_pos_iff_exists_adj u).mpr ⟨v,h⟩
  have row (d : G.Dart) := scaled_pair_price hp (dp d.adj) (dp d.adj.symm)
    (Nat.cast_nonneg (K d.snd d.fst)) (by exact_mod_cast small d.snd d.fst)
    (Nat.cast_nonneg (K d.fst d.snd)) (by exact_mod_cast small d.fst d.snd)
    (lp d.snd d.fst) (lp d.fst d.snd) (ap d.snd d.fst) (ap d.fst d.snd) (q d.adj.symm) (q d.adj)
  have sm := sum_le_sum (s:=univ) (fun d _ => row d)
  simp only [sum_const,card_univ,nsmul_eq_mul,G.dart_card_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat,
    sum_add_distrib,← mul_sum] at sm
  have swap (w : Fin n → Fin n → ℝ) : (∑ d : G.Dart, w d.fst d.snd) = ∑ d : G.Dart, w d.snd d.fst :=
    Equiv.sum_comp ((Dart.symm_involutive (G := G)).toPerm _) (fun d : G.Dart => w d.snd d.fst)
  rw [swap (fun u v => (K u v:ℝ)),swap L,← swap (fun u _ => (1:ℝ)/G.degree u)] at sm
  have il := UpperDegree.inverse_sum G
  simp only [Fintype.card_fin] at il
  have tl : ∑ d : G.Dart, L d.snd d.fst ≤ 12*(G.edgeFinset.card:ℝ) := triangle_budget hf
  have ppos : 0 ≤ (61141/100000:ℝ) := by norm_num 
  linarith only [sm,cap,mul_le_mul_of_nonneg_left il (pow_nonneg hp.le 3),
    mul_le_mul_of_nonneg_left budget (mul_nonneg hp.le ppos),
    mul_le_mul_of_nonneg_left tl hp.le]

end SquarePrice

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact SquarePrice.finite_bound
