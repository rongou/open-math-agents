import OMAStatements.S_arxiv_2405_01166

-- Problem: Every theta graph theta(a,b,c) (a >= b >= c >= 1, b >= 2) is e-positive (Wang 2024, arXiv:2405.01166, Conjecture 4.1)
-- Upstream: formal-conjectures statements/arxiv-2405.01166.lean (declaration OMA.S_arxiv_2405_01166.main)
-- Credit: @hjamet
-- Licensed under the Apache License, Version 2.0 (the License); you may not use this file except in compliance with the License.
-- Proof architecture:
--   H1: Self-contained proof of the Chen-He-Wang (arXiv:2410.07581) signed composition expansion via a 3-variable power series identity.
--   H2Core: Reduction of partition-averaged e-coefficients to single-h lower bounds via prefix-CDF convexity and second-moment bounds (plus 1 in parts).
--   Kronecker + H2Poly: 55-cone exact algebraic certification of SingleHIneqProp via Kronecker-packed positive polynomial certificates.

namespace OMA.P_arxiv_2405_01166
def F_comp (s : List ℕ) (t : ℕ) : ℚ :=
  ∑ r ∈ Finset.range s.length, ∑ j ∈ Finset.range (s[r]?.getD 0),
    if (s.take r).sum + j + 1 ≤ t then ((s[r]?.getD 0 - (j + 1) : ℕ) : ℚ) else 0

def chwWeight (p : List ℕ) : ℚ :=
  (p.headD 0 : ℚ) * ((p.drop 1).map (fun i => ((i : ℚ) - 1))).prod

noncomputable def chwCoeff (a b c : ℕ) {n : ℕ} (l : Nat.Partition n) : ℚ :=
  ∑ p ∈ l.parts.toList.permutations.toFinset,
    chwWeight p * (F_comp p a + F_comp p b + F_comp p c - F_comp p p.sum - F_comp p 1)

def v1_exact (L d : ℚ) : ℚ := d * (L - d) / (L * (L + 2))
def v2_bound (L d YL : ℚ) : ℚ := YL / (12 * L) - |L - 2 * d| ^ 3 / (12 * L ^ 2)
def W_ex (L g d YL : ℚ) : ℚ := (6 * g * d + 3 * (d - g) * L - 2 * L ^ 2 - YL) / 6
def W_s0 (L g d v : ℚ) : ℚ :=
  (3 * g * d ^ 2 + d ^ 3 + (min d (L - d)) ^ 2 - (max 0 (2 * d - L)) ^ 3) / (6 * L) + (g - d - 1) * v
def W_s2 (L g d YL v : ℚ) : ℚ :=
  (3 * g * d ^ 2 + d ^ 3) / (6 * L) + (g + L - d) * v - YL / 12 - (2 * d - L) ^ 3 / (12 * L)
def W_s3 (L g d YL v : ℚ) : ℚ :=
  (3 * g * d ^ 2 + d ^ 3) / (6 * L) + (g + d) * v - YL / 6
def W_triple_term (L w h d u_raw : ℚ) : ℚ :=
  let uu := max 0 (u_raw - h)
  let cU := w + u_raw - 2 - 2 * h
  let e := min d (L - d)
  if uu = 0 then cU * (d ^ 2 / (2 * L) + v1_exact L d)
  else
    cU * d ^ 2 / (2 * L) - uu ^ 3 / (3 * L) + uu ^ 2 / (2 * L) + v1_exact L uu
      + (cU - 2 * uu) * v1_exact L d
      - (if uu ≤ e then 0 else (uu - e) ^ 2 * (3 * L - 4 * e - 2 * uu) / (6 * L))
def W_triple_h (M g h a b c : ℚ) : ℚ :=
  let L := M - h
  let w := 2 * g + 2 - M
  let R := M - g - 1
  (R + h) * (R + h + 1)
    + W_triple_term L w h (M - a) (g + 1 - a)
    + W_triple_term L w h (M - b) (g + 1 - b)
    + W_triple_term L w h (M - c) (g + 1 - c)
def single_h_rhs (M g h a b c : ℚ) : ℚ :=
  let B0 := a ^ 2 + b ^ 2 + c ^ 2 - g ^ 2 - M - 1
  (1 + g * (h - 1) / (M * (g - 1))) * B0 - (h - 1) * (g - h) / (g - 1)

abbrev SingleHIneqProp : Prop :=
  ∀ M g h a b c : ℕ, ∀ YL Wa Wb Wc : ℚ,
    g < M → a < g → c ≤ b → b ≤ a → a + b + c = M + g + 1 →
    2 ≤ h → h ≤ g → 2 ≤ M - h →
    0 ≤ YL → YL ≤ (min g (M - h) : ℚ) * ((M - h : ℕ) : ℚ) →
    (M - h ≤ M - a → W_ex (M - h) g (M - a) YL ≤ Wa) →
    (M - h ≤ M - b → W_ex (M - h) g (M - b) YL ≤ Wb) →
    (M - h ≤ M - c → W_ex (M - h) g (M - c) YL ≤ Wc) →
    (M - a ≤ M - h → W_s0 (M - h) g (M - a) (v1_exact (M - h) (M - a)) ≤ Wa) →
    (M - b ≤ M - h → W_s0 (M - h) g (M - b) (v1_exact (M - h) (M - b)) ≤ Wb) →
    (M - c ≤ M - h → W_s0 (M - h) g (M - c) (v1_exact (M - h) (M - c)) ≤ Wc) →
    (M - a ≤ M - h → W_s0 (M - h) g (M - a) (v2_bound (M - h) (M - a) YL) ≤ Wa) →
    (M - b ≤ M - h → W_s0 (M - h) g (M - b) (v2_bound (M - h) (M - b) YL) ≤ Wb) →
    (M - c ≤ M - h → M - h < 2 * (M - c) → W_s2 (M - h) g (M - c) YL (v1_exact (M - h) (M - c)) ≤ Wc) →
    (M - c ≤ M - h → M - h < 2 * (M - c) → W_s2 (M - h) g (M - c) YL (v2_bound (M - h) (M - c) YL) ≤ Wc) →
    (M - c ≤ M - h → M - h < 2 * (M - c) → W_s3 (M - h) g (M - c) YL (v1_exact (M - h) (M - c)) ≤ Wc) →
    (M - c ≤ M - h → 2 * h ≤ (2 * g + 2 - M) + (g + 1 - a) - 2 → W_triple_h M g h a b c ≤ Wa + Wb + Wc) →
    single_h_rhs M g h a b c ≤ 2 * (Wa + Wb + Wc)
end OMA.P_arxiv_2405_01166

namespace OMA.P_arxiv_2405_01166.H1
open OMA.S_arxiv_2405_01166 Finset.HasAntidiagonal
noncomputable section
abbrev fRg:=Finset.range
alias fSC:=Finset.sum_congr
alias fMF:=Finset.mem_filter
alias fMR:=Finset.mem_range
alias fSA:=Finset.sum_add_distrib
alias fSS:=Finset.sum_sub_distrib
alias fMS:=Finset.mul_sum
alias fSM:=Finset.sum_mul
alias fSZ:=Finset.sum_eq_zero
alias fSE:=Finset.sum_eq_single
alias fSB:=Finset.sum_bij
alias fSI:=Finset.sum_ite
alias pCM:=PowerSeries.coeff_mk
alias pCA:=PowerSeries.coeff_mul
alias pCC:=PowerSeries.coeff_C
alias pCX:=PowerSeries.coeff_X
def z134 {A:Type*} [CommRing A]
  (ta tb tc Ea Eb Ec Epa Epb Epc Eppa Eppb:A):A :=
 ta^3*(ta-tb)*(ta-tc)*(tb-tc)^2*(Epa^2-Ea*Eppa)*Eb^2*Ec
+ta^2*(tb-tc)^2*(2*ta*tb+ta*tc-3*tb*tc)*Ea*Epa*Eb^2*Ec
+tb^3*(ta-tb)*(ta-tc)^2*(tb-tc)*Ea^2*(Epb^2-Eb*Eppb)*Ec
 - tb^2*(ta-tc)^2*(2*ta*tb-3*ta*tc+tb*tc)*Ea^2*Eb*Epb*Ec
 - tc^3*(ta-tb)^3*Ea^2*Eb^2*Epc
def z125 {A:Type*} [CommRing A]
  (ta tb tc Ea Eb Ec Epa Epb Epc Eppa:A):A :=
 ta^2*(ta-tb)*(ta-tc)*(tb-tc)*(Epa^2-Ea*Eppa)*Eb*Ec
+ta*(tb-tc)*(ta*tb+ta*tc-2*tb*tc)*Ea*Epa*Eb*Ec
 - tb^2*(ta-tc)^2*Ea^2*Epb*Ec
+tc^2*(ta-tb)^2*Ea^2*Eb*Epc
def z120 {A:Type*} [CommRing A] (u v Eu Ev Epu Epv Eppv:A):A :=
 let Du:=Eu-u*Epu
 let Dv:=Ev-v*Epv
 Du*(v^2*(v^2*Eppv-u*(Epv+v*Eppv)+u*Epu))
+u*Epu*(v^2*(v*(v-u)*Eppv+Dv-Du))
def z113 {A:Type*} [CommRing A]
  (t1 t2 t3 E1 E2 E3 Ep1 Ep2 Ep3 Epp1 Epp2 Epp3:A):A :=
 let D1:=E1-t1*Ep1
 let D2:=E2-t2*Ep2
 let D3:=E3-t3*Ep3
 let V:=(t1-t2)*(t1-t3)*(t2-t3)
 let S0:=t1^2*(t2-t3)*Ep1*E2*E3
  - t2^2*(t1-t3)*E1*Ep2*E3
 +t3^2*(t1-t2)*E1*E2*Ep3
 let U3:=-t1*(t2-t3)*Ep1*E2*E3
 +t2*(t1-t3)*E1*Ep2*E3
  - t3*(t1-t2)*E1*E2*Ep3
 V*S0^2
 - (D3*(t1-t3)*(t2-t3)*z134 t1 t2 t3 E1 E2 E3 Ep1 Ep2 Ep3 Epp1 Epp2
 +D2*(t1-t2)*(t2-t3)*z134 t1 t3 t2 E1 E3 E2 Ep1 Ep3 Ep2 Epp1 Epp3
 +D1*(t1-t2)*(t1-t3)*z134 t2 t3 t1 E2 E3 E1 Ep2 Ep3 Ep1 Epp2 Epp3)
+(D2*D3*V*(t2-t3)*z125 t1 t2 t3 E1 E2 E3 Ep1 Ep2 Ep3 Epp1
 +D1*D3*V*(t1-t3)*z125 t2 t1 t3 E2 E1 E3 Ep2 Ep1 Ep3 Epp2
 +D1*D2*V*(t1-t2)*z125 t3 t1 t2 E3 E1 E2 Ep3 Ep1 Ep2 Epp3)
 - D1*D2*D3*V^2*U3
def z116 {A:Type*} [CommRing A]
  (t1 t2 t3 E1 E2 E3 Ep1 Ep2 Ep3 Epp1 Epp2 Epp3:A):A :=
 let D1:=E1-t1*Ep1
 let D2:=E2-t2*Ep2
 let D3:=E3-t3*Ep3
 let V:=(t1-t2)*(t1-t3)*(t2-t3)
 let R1:=(t2-t3) *
  (D3*(t1-t3)^2*(t2-t3)^2*z120 t2 t1 E2 E1 Ep2 Ep1 Epp1
 +D2*(t1-t2)^2*(t2-t3)^2*z120 t3 t1 E3 E1 Ep3 Ep1 Epp1
  - D2*D3*V^2*t1^2*Epp1)
 let R2:=-(t1-t3) *
  (D3*(t1-t3)^2*(t2-t3)^2*z120 t1 t2 E1 E2 Ep1 Ep2 Epp2
 +D1*(t1-t2)^2*(t1-t3)^2*z120 t3 t2 E3 E2 Ep3 Ep2 Epp2
  - D1*D3*V^2*t2^2*Epp2)
 let R3:=(t1-t2) *
  (D2*(t1-t2)^2*(t2-t3)^2*z120 t1 t3 E1 E3 Ep1 Ep3 Epp3
 +D1*(t1-t2)^2*(t1-t3)^2*z120 t2 t3 E2 E3 Ep2 Ep3 Epp3
  - D1*D2*V^2*t3^2*Epp3)
 E1*E2*E3*(R1+R2+R3)
set_option maxHeartbeats 1600000 in
lemma z22 {A:Type*} [CommRing A]
  (t1 t2 t3 E1 E2 E3 Ep1 Ep2 Ep3 Epp1 Epp2 Epp3:A) :
  z113 t1 t2 t3 E1 E2 E3 Ep1 Ep2 Ep3 Epp1 Epp2 Epp3 =
   z116 t1 t2 t3 E1 E2 E3 Ep1 Ep2 Ep3 Epp1 Epp2 Epp3:=by
 unfold z113 z116 z134 z125 z120
 ring
abbrev R (N:ℕ):=MvPolynomial (Fin N) ℚ
abbrev e (N:ℕ) (k:ℕ):R N:=MvPolynomial.esymm (Fin N) ℚ k
abbrev xVar {N:ℕ} (c:Fin N):R N:=MvPolynomial.X c
abbrev PS1 (N:ℕ):=PowerSeries (R N)
abbrev PS2 (N:ℕ):=PowerSeries (PS1 N)
abbrev PS3 (N:ℕ):=PowerSeries (PS2 N)
abbrev T (N:ℕ):PS1 N:=PowerSeries.X
def φ3 (N:ℕ):PS1 N →+* PS3 N :=
 (PowerSeries.C:PS2 N →+* PS3 N).comp (PowerSeries.C:PS1 N →+* PS2 N)
def φ2 (N:ℕ):PS1 N →+* PS3 N :=
 (PowerSeries.C:PS2 N →+* PS3 N).comp (PowerSeries.map (PowerSeries.C:R N →+* PS1 N))
def φ1 (N:ℕ):PS1 N →+* PS3 N :=
 PowerSeries.map ((PowerSeries.C:PS1 N →+* PS2 N).comp (PowerSeries.C:R N →+* PS1 N))
def C3 (N:ℕ):R N →+* PS3 N :=
 (φ3 N).comp (PowerSeries.C:R N →+* PS1 N)
abbrev t1 (N:ℕ):PS3 N:=φ1 N (T N)
abbrev t2 (N:ℕ):PS3 N:=φ2 N (T N)
abbrev t3 (N:ℕ):PS3 N:=φ3 N (T N)
def z138 {N:ℕ} (a b c:ℕ) (F:PS3 N):R N :=
 PowerSeries.coeff c (PowerSeries.coeff b (PowerSeries.coeff a F))
def mk3 {N:ℕ} (f:ℕ->ℕ->ℕ->R N):PS3 N :=
 PowerSeries.mk fun a=>PowerSeries.mk fun b=>PowerSeries.mk fun c=>f a b c
lemma z99 {N:ℕ} (f:ℕ->ℕ->ℕ->R N) (a b c:ℕ) :
  z138 a b c (mk3 f)=f a b c:=by
 simp [z138,mk3]
lemma ext3 {N:ℕ} {F G:PS3 N} (h:∀ a b c,z138 a b c F=z138 a b c G) :
  F=G :=
 PowerSeries.ext fun a=>PowerSeries.ext fun b=>PowerSeries.ext fun c=>h a b c
lemma z84 {N:ℕ} (a b c:ℕ):z138 a b c (0:PS3 N)=0:=by
 simp [z138]
lemma z87 {N:ℕ} (a b c:ℕ) :
  z138 a b c (1:PS3 N)=if a=0∧b=0∧c=0 then 1 else 0:=by
 by_cases ha:a=0 <;> by_cases hb:b=0 <;> by_cases hc:c=0 <;>
  simp [z138,PowerSeries.coeff_one,ha,hb,hc]
lemma z91 {N:ℕ} (a b c:ℕ) (F G:PS3 N) :
  z138 a b c (F+G)=z138 a b c F+z138 a b c G:=by
 simp [z138]
lemma z85 {N:ℕ} (a b c:ℕ) (F G:PS3 N) :
  z138 a b c (F-G)=z138 a b c F-z138 a b c G:=by
 simp [z138]
lemma z89 {N:ℕ} (a b c:ℕ) (F:PS3 N) :
  z138 a b c (-F)=-z138 a b c F:=by
 simp [z138]
lemma z88 {N:ℕ} {ι:Type*} (s:Finset ι) (f:ι->PS3 N) (a b c:ℕ) :
  z138 a b c (∑ i ∈ s,f i)=∑ i ∈ s,z138 a b c (f i):=by
 simp [z138]
lemma z102 {N:ℕ} (a b c:ℕ) (F G:PS3 N) :
  z138 a b c (F*G) =
   ∑ p ∈ antidiagonal a,
    ∑ q ∈ antidiagonal b,
     ∑ r ∈ antidiagonal c,
      z138 p.1 q.1 r.1 F*z138 p.2 q.2 r.2 G:=by
 unfold z138
 rw [pCA,map_sum,map_sum]
 refine fSC rfl fun p _=>?_
 rw [pCA,map_sum]
 refine fSC rfl fun q _=>?_
 rw [pCA]
lemma z12 {N:ℕ} {a b c:ℕ} {F₁ F₂ G:PS3 N}
  (h:∀ a'≤ a,∀ b' c',z138 a' b' c' F₁=z138 a' b' c' F₂) :
  z138 a b c (F₁*G)=z138 a b c (F₂*G):=by
 rw [z102,z102]
 refine fSC rfl fun p hp=>fSC rfl fun q _ =>
  fSC rfl fun r _=>?_
 have hp1:p.1<=a:=by
  have:=mem_antidiagonal.mp hp
  omega
 rw [h p.1 hp1 q.1 r.1]
lemma z115 {N:ℕ} (a b c:ℕ) (f:PS1 N) :
  z138 a b c (φ1 N f)=if b=0∧c=0 then PowerSeries.coeff a f else 0:=by
 by_cases hb:b=0 <;> by_cases hc:c=0 <;>
  simp [z138,φ1,PowerSeries.coeff_map,pCC,hb,hc]
lemma z105 {N:ℕ} (a b c:ℕ) (f:PS1 N) :
  z138 a b c (φ2 N f)=if a=0∧c=0 then PowerSeries.coeff b f else 0:=by
 by_cases ha:a=0 <;> by_cases hc:c=0 <;>
  simp [z138,φ2,PowerSeries.coeff_map,pCC,ha,hc]
lemma z107 {N:ℕ} (a b c:ℕ) (f:PS1 N) :
  z138 a b c (φ3 N f)=if a=0∧b=0 then PowerSeries.coeff c f else 0:=by
 by_cases ha:a=0 <;> by_cases hb:b=0 <;>
  simp [z138,φ3,pCC,ha,hb]
lemma φ1_C {N:ℕ} (r:R N):φ1 N (PowerSeries.C r)=C3 N r:=by
 refine ext3 fun a b c=>?_
 simp only [z115,C3,RingHom.comp_apply,z107,pCC]
 split_ifs <;> tauto
lemma φ2_C {N:ℕ} (r:R N):φ2 N (PowerSeries.C r)=C3 N r:=by
 refine ext3 fun a b c=>?_
 simp only [z105,C3,RingHom.comp_apply,z107,pCC]
 split_ifs <;> tauto
lemma φ3_C {N:ℕ} (r:R N):φ3 N (PowerSeries.C r)=C3 N r:=rfl
lemma z56 {N:ℕ} (a b c:ℕ) (r:R N) (F:PS3 N) :
  z138 a b c (C3 N r*F)=r*z138 a b c F:=by
 simp [z138,C3,φ3,PowerSeries.coeff_C_mul]
lemma z39 {N:ℕ} (a b c:ℕ) (f g h:PS1 N) :
  z138 a b c (φ1 N f*φ2 N g*φ3 N h) =
   PowerSeries.coeff a f*PowerSeries.coeff b g*PowerSeries.coeff c h:=by
 have h23:φ2 N g*φ3 N h =
   PowerSeries.C (PowerSeries.map (PowerSeries.C:R N →+* PS1 N) g*PowerSeries.C h):=by
  simp [φ2,φ3,map_mul]
 rw [mul_assoc,h23,z138,PowerSeries.coeff_mul_C]
 have hf:PowerSeries.coeff a (φ1 N f) =
   PowerSeries.C (PowerSeries.C (PowerSeries.coeff a f)):=by
  simp [φ1,PowerSeries.coeff_map]
 rw [hf,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_C,PowerSeries.coeff_map,
  PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,mul_assoc]
lemma z160 {N:ℕ}:t1 N=PowerSeries.X:=by
 simp [t1,φ1,T]
lemma z147 {N:ℕ}:t2 N=PowerSeries.C PowerSeries.X:=by
 simp [t2,φ2,T]
lemma z146 {N:ℕ}:t3 N=PowerSeries.C (PowerSeries.C PowerSeries.X):=rfl
lemma z52 {N:ℕ} (a b c:ℕ) (F:PS3 N) :
  z138 a b c (t1 N*F)=match a with | 0=>0 | a'+1=>z138 a' b c F:=by
 rw [z160,z138]
 cases a with
 | zero=>simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
 | succ a'=>rw [PowerSeries.coeff_succ_X_mul];rfl
lemma z59 {N:ℕ} (a b c:ℕ) (F:PS3 N) :
  z138 a b c (t2 N*F)=match b with | 0=>0 | b'+1=>z138 a b' c F:=by
 rw [z147,z138,PowerSeries.coeff_C_mul]
 cases b with
 | zero=>simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
 | succ b'=>rw [PowerSeries.coeff_succ_X_mul];rfl
lemma z55 {N:ℕ} (a b c:ℕ) (F:PS3 N) :
  z138 a b c (t3 N*F)=match c with | 0=>0 | c'+1=>z138 a b c' F:=by
 rw [z146,z138,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul]
 cases c with
 | zero=>simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
 | succ c'=>rw [PowerSeries.coeff_succ_X_mul];rfl
lemma z19 {N:ℕ} (p a b c:ℕ) (F:PS3 N) :
    z138 a b c (t1 N^p*F)=if p<=a then z138 (a-p) b c F else 0:=by
  induction p generalizing a with
  | zero=>simp
  | succ p ih =>
    rw [pow_succ',mul_assoc,z52]
    cases a with
    | zero=>simp
    | succ a' =>
      dsimp only
      rw [ih a']
      by_cases h:p<=a'
      . rw [if_pos h,if_pos (by omega),Nat.succ_sub_succ]
      . rw [if_neg h,if_neg (by omega)]
lemma z23 (N:ℕ):t1 N-t2 N≠0:=by
 intro h
 have h1:=congrArg (z138 1 0 0) h
 rw [z85,z84,z115,z105] at h1
 simp [T] at h1
lemma z21 (N:ℕ):t1 N-t3 N≠0:=by
 intro h
 have h1:=congrArg (z138 1 0 0) h
 rw [z85,z84,z115,z107] at h1
 simp [T] at h1
lemma z26 (N:ℕ):t2 N-t3 N≠0:=by
 intro h
 have h1:=congrArg (z138 0 1 0) h
 rw [z85,z84,z105,z107] at h1
 simp [T] at h1
def z142 (N:ℕ):PS3 N →+* PS3 N where
 toFun F:=mk3 fun a b c=>z138 b a c F
 map_one':=by
  refine ext3 fun a b c=>?_
  simp only [z99,z87]
  split_ifs <;> tauto
 map_mul' F G:=by
  refine ext3 fun a b c=>?_
  rw [z99,z102,z102,Finset.sum_comm]
  refine fSC rfl fun p _=>fSC rfl fun q _ =>
   fSC rfl fun r _=>by simp [z99]
 map_zero':=by refine ext3 fun a b c=>by simp [z99,z84]
 map_add' F G:=by refine ext3 fun a b c=>by simp [z99,z91]
def z145 (N:ℕ):PS3 N →+* PS3 N where
 toFun F:=mk3 fun a b c=>z138 a c b F
 map_one':=by
  refine ext3 fun a b c=>?_
  simp only [z99,z87]
  split_ifs <;> tauto
 map_mul' F G:=by
  refine ext3 fun a b c=>?_
  rw [z99,z102,z102]
  refine fSC rfl fun p _=>?_
  rw [Finset.sum_comm]
  refine fSC rfl fun q _=>fSC rfl fun r _=>by simp [z99]
 map_zero':=by refine ext3 fun a b c=>by simp [z99,z84]
 map_add' F G:=by refine ext3 fun a b c=>by simp [z99,z91]
lemma z53 {N:ℕ} (a b c:ℕ) (F:PS3 N) :
  z138 a b c (z142 N F)=z138 b a c F:=by
 simp [z142,z99]
lemma z54 {N:ℕ} (a b c:ℕ) (F:PS3 N) :
  z138 a b c (z145 N F)=z138 a c b F:=by
 simp [z145,z99]
lemma z112 {N:ℕ} (f:PS1 N):z142 N (φ1 N f)=φ2 N f:=by
 refine ext3 fun a b c=>by rw [z53,z115,z105]
lemma z111 {N:ℕ} (f:PS1 N):z142 N (φ2 N f)=φ1 N f:=by
 refine ext3 fun a b c=>by rw [z53,z115,z105]
lemma z106 {N:ℕ} (f:PS1 N):z142 N (φ3 N f)=φ3 N f:=by
 refine ext3 fun a b c=>?_
 rw [z53,z107,z107]
 split_ifs <;> tauto
lemma z114 {N:ℕ} (f:PS1 N):z145 N (φ1 N f)=φ1 N f:=by
 refine ext3 fun a b c=>?_
 rw [z54,z115,z115]
 split_ifs <;> tauto
lemma z110 {N:ℕ} (f:PS1 N):z145 N (φ2 N f)=φ3 N f:=by
 refine ext3 fun a b c=>by rw [z54,z105,z107]
lemma z108 {N:ℕ} (f:PS1 N):z145 N (φ3 N f)=φ2 N f:=by
 refine ext3 fun a b c=>by rw [z54,z105,z107]
def E (N:ℕ):PS1 N :=
 ∏ c:Fin N,(1+PowerSeries.C (xVar c)*T N)
def E' (N:ℕ):PS1 N :=
 PowerSeries.derivative (R N) (E N)
def E'' (N:ℕ):PS1 N :=
 PowerSeries.derivative (R N) (E' N)
def D (N:ℕ):PS1 N :=
 E N-T N*E' N
def E_c {N:ℕ} (c:Fin N):PS1 N :=
 ∏ i ∈ Finset.univ.erase c,(1+PowerSeries.C (xVar i)*T N)
lemma z20 {A:Type*} [CommRing A] (r:A) (m k:ℕ) :
  PowerSeries.coeff k (PowerSeries.C r*(PowerSeries.X:PowerSeries A)^m) =
   if k=m then r else 0:=by
 rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
 split_ifs <;> simp
lemma z41 {A:Type*} [CommRing A] (m k:ℕ) (f:PowerSeries A) :
  PowerSeries.coeff (k+m) ((PowerSeries.X:PowerSeries A)^m*f) =
   PowerSeries.coeff k f:=by
 induction m generalizing k with
 | zero=>simp
 | succ m ih =>
  rw [pow_succ',mul_assoc,<-Nat.add_assoc,PowerSeries.coeff_succ_X_mul,ih]
lemma z16 {A:Type*} [CommRing A] {m k:ℕ} (h:k < m)
  (f:PowerSeries A) :
  PowerSeries.coeff k ((PowerSeries.X:PowerSeries A)^m*f)=0:=by
 induction m generalizing k with
 | zero=>omega
 | succ m ih =>
  cases k with
  | zero =>
   rw [pow_succ',mul_assoc]
   simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
   rw [pow_succ',mul_assoc,PowerSeries.coeff_succ_X_mul]
   exact ih (by omega)
lemma z77 {A:Type*} [CommRing A] (n:ℕ) (f:PowerSeries A) :
  PowerSeries.coeff n ((PowerSeries.X:PowerSeries A)*f) =
   match n with | 0=>0 | m+1=>PowerSeries.coeff m f:=by
 rw [← pow_one (PowerSeries.X:PowerSeries A)]
 cases n with
 | zero=>exact z16 Nat.one_pos f
 | succ m=>exact z41 1 m f
lemma z49 {A:Type*} [CommRing A] (n:ℕ) (f:PowerSeries A) :
  PowerSeries.coeff n ((PowerSeries.X:PowerSeries A)^2*f) =
   match n with | 0=>0 | 1=>0 | m+2=>PowerSeries.coeff m f:=by
 match n with
 | 0=>exact z16 (by omega) f
 | 1=>exact z16 (by omega) f
 | m+2=>exact z41 2 m f
lemma z8 (N k:ℕ) (x:R N) :
  x*(k:R N)=(k:ℚ) • x:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  push_cast
  rw [mul_add,mul_one,add_smul,one_smul,ih]
lemma z135 (N k:ℕ):PowerSeries.coeff k (E N)=e N k:=by
 have hprod:E N=∑ t ∈ (Finset.univ:Finset (Fin N)).powerset,
   PowerSeries.C (∏ c ∈ t,xVar c)*T N^t.card:=by
  rw [E,Finset.prod_one_add]
  refine fSC rfl fun t _=>?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,map_prod]
 rw [hprod,map_sum]
 simp only [z20]
 unfold e
 rw [MvPolynomial.esymm,<-Finset.sum_filter]
 refine fSC ?_ fun _ _=>rfl
 ext t
 simp [Finset.mem_powersetCard,eq_comm]
lemma z123 (N k:ℕ) :
  PowerSeries.coeff k (E' N)=((k:ℚ)+1) • e N (k+1):=by
 rw [E',PowerSeries.coeff_derivative,z135,<-Nat.cast_succ,z8]
 push_cast
 rfl
lemma z109 (N k:ℕ) :
  PowerSeries.coeff k (E'' N)=(((k:ℚ)+1)*((k:ℚ)+2)) • e N (k+2):=by
 rw [E'',PowerSeries.coeff_derivative,z123,<-Nat.cast_succ k,z8,
 <-mul_smul]
 congr 1
 push_cast
 ring
lemma z133 (N k:ℕ) :
  PowerSeries.coeff k (D N)=(1-(k:ℚ)) • e N k:=by
 rw [D,map_sub,z135,z77]
 cases k with
 | zero=>simp
 | succ m =>
  dsimp only
  rw [z123]
  have h1:e N (m+1)=(1:ℚ) • e N (m+1):=(one_smul ℚ _).symm
  conv_lhs=>lhs;rw [h1]
  rw [← sub_smul]
  congr 1
  push_cast
  ring
lemma z44 (N:ℕ):PowerSeries.constantCoeff (E N)=1:=by
 rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,z135,e,MvPolynomial.esymm_zero]
lemma z117 (N:ℕ):IsUnit (E N) :=
 PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [z44];exact isUnit_one)
lemma z36 (N:ℕ):PowerSeries.constantCoeff (D N)=1:=by
 rw [D,map_sub,map_mul,PowerSeries.constantCoeff_X,zero_mul,sub_zero,z44]
lemma z121 (N:ℕ):IsUnit (D N) :=
 PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [z36];exact isUnit_one)
lemma z96 {N:ℕ} (c:Fin N):IsUnit (1+PowerSeries.C (xVar c)*T N) :=
 PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [T])
def z139 {N:ℕ} (c:Fin N):PS1 N :=
 ↑((z96 c).unit⁻¹)
lemma z45 {N:ℕ} (c:Fin N) :
  (1+PowerSeries.C (xVar c)*T N)*z139 c=1 :=
 (z96 c).mul_val_inv
lemma z92 {ι:Type*} [DecidableEq ι] {A:Type*} [CommRing A]
  (s:Finset ι) (f:ι->PowerSeries A) :
  PowerSeries.derivative A (∏ i ∈ s,f i) =
   ∑ i ∈ s,PowerSeries.derivative A (f i)*∏ j ∈ s.erase i,f j:=by
 induction s using Finset.induction_on with
 | empty=>simp [Derivation.map_one_eq_zero]
 | @insert a s ha ih =>
  rw [Finset.prod_insert ha,Derivation.leibniz,ih,smul_eq_mul,smul_eq_mul,
   fMS,Finset.sum_insert ha,Finset.erase_insert ha,add_comm,
   mul_comm (∏ i ∈ s,f i)]
  congr 1
  refine fSC rfl fun i hi=>?_
  have hia:i≠a:=fun h=>ha (h ▸ hi)
  rw [Finset.erase_insert_of_ne hia.symm,Finset.prod_insert (by simp [ha]),mul_left_comm]
lemma z69 {N:ℕ} (c:Fin N) :
  PowerSeries.derivative (R N) (1+PowerSeries.C (xVar c)*T N)=PowerSeries.C (xVar c):=by
 rw [map_add,PowerSeries.derivative_one,zero_add,Derivation.leibniz,
  PowerSeries.derivative_C,PowerSeries.derivative_X,smul_eq_mul,smul_eq_mul,
  mul_one,mul_zero,add_zero]
lemma z67 {N:ℕ} (c:Fin N) :
  E N=(1+PowerSeries.C (xVar c)*T N)*E_c c:=by
 rw [E,E_c,<-Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
lemma z104 (N:ℕ) :
  E' N=∑ c:Fin N,PowerSeries.C (xVar c)*E_c c:=by
 rw [E',E,z92]
 refine fSC rfl fun c _=>?_
 rw [z69,E_c]
lemma z68 {N:ℕ} (c:Fin N) :
    PowerSeries.derivative (R N) (z139 c)=-(PowerSeries.C (xVar c)*z139 c^2):=by
  have hd:=congrArg (PowerSeries.derivative (R N)) (z45 c)
  rw [Derivation.leibniz,PowerSeries.derivative_one,z69,smul_eq_mul,smul_eq_mul] at hd
  have hm:=congrArg (z139 c*·) hd
  rw [mul_zero,mul_add] at hm
  have h1:z139 c*((1+PowerSeries.C (xVar c)*T N) *
      PowerSeries.derivative (R N) (z139 c))=PowerSeries.derivative (R N) (z139 c):=by
    rw [← mul_assoc,mul_comm (z139 c),z45,one_mul]
  rw [h1] at hm
  have alg:∀ {A:Type} [CommRing A] (a b x:A),a+b*(b*x)=0->a=-(x*b^2) :=
    fun a b x h=>by linear_combination h
  exact alg (PowerSeries.derivative (R N) (z139 c)) (z139 c) (PowerSeries.C (xVar c)) hm
def z156 (N:ℕ):PS1 N :=
 ∑ c:Fin N,PowerSeries.C (xVar c)*z139 c
def z154 (N:ℕ):PS1 N :=
 ∑ c:Fin N,PowerSeries.C (xVar c^2)*z139 c^2
lemma z124 (N:ℕ):E N*z156 N=E' N:=by
 rw [z156,z104,fMS]
 refine fSC rfl fun c _=>?_
 rw [z67 c]
 have alg:∀ {A:Type} [CommRing A] (f ec cx q:A),f*q=1->(f*ec)*(cx*q)=cx*ec :=
  fun f ec cx q h=>by linear_combination ec*cx*h
 exact alg (1+PowerSeries.C (xVar c)*T N) (E_c c) (PowerSeries.C (xVar c)) (z139 c)
  (z45 c)
lemma z83 (N:ℕ):PowerSeries.derivative (R N) (z156 N)=-z154 N:=by
 rw [z156,z154,map_sum,<-Finset.sum_neg_distrib]
 refine fSC rfl fun c _=>?_
 rw [Derivation.leibniz,PowerSeries.derivative_C,z68,smul_eq_mul,smul_eq_mul,
  mul_zero,add_zero,map_pow]
 have alg:∀ {A:Type} [CommRing A] (a b:A),a*-(a*b^2)=-(a^2*b^2) :=
  fun _ _=>by ring
 exact alg (PowerSeries.C (xVar c)) (z139 c)
lemma z93 (N:ℕ):E N^2*z154 N=E' N^2-E N*E'' N:=by
 have hd:=congrArg (PowerSeries.derivative (R N)) (z124 N)
 rw [Derivation.leibniz,z83,smul_eq_mul,smul_eq_mul] at hd
 change E N*(-z154 N)+z156 N*E' N=E'' N at hd
 have alg:∀ {A:Type} [CommRing A] (e0 ep epp l m:A),
   e0*l=ep->e0*(-m)+l*ep=epp->e0^2*m=ep^2-e0*epp :=
  fun e0 ep epp l m h1 h2=>by linear_combination ep*h1-e0*h2
 exact alg (E N) (E' N) (E'' N) (z156 N) (z154 N) (z124 N) hd
def z140:ℕ->Finset (List ℕ)
  | 0=>{[]}
  | 1=>∅
  | n+2=>(fRg (n+1)).biUnion fun u=>(z140 (n-u)).image ((u+2) :: ·)
lemma z95 (n:ℕ) (w:List ℕ) :
    w ∈ z140 n<->w.sum=n∧∀ x ∈ w,2<=x:=by
  revert w
  refine Nat.strongRecOn (motive:=fun n=>∀ w,w ∈ z140 n<->w.sum=n∧∀ x ∈ w,2<=x)
    n (fun n ih w=>?_)
  match n with
  | 0 =>
    simp only [z140,Finset.mem_singleton]
    cases w with
    | nil=>simp
    | cons u r =>
      simp only [reduceCtorEq,List.sum_cons,List.mem_cons,forall_eq_or_imp,false_iff,not_and]
      intro hsum hu
      omega
  | 1 =>
    simp only [z140,Finset.notMem_empty,false_iff,not_and]
    cases w with
    | nil=>simp
    | cons u r =>
      simp only [List.sum_cons,List.mem_cons,forall_eq_or_imp]
      intro hsum hu
      omega
  | m+2 =>
    rw [z140,Finset.mem_biUnion]
    constructor
    . rintro ⟨u,hu,hw⟩
      rw [Finset.mem_image] at hw
      rcases hw with ⟨r,hr,rfl⟩
      have hrec:=(ih (m-u) (by omega) r).mp hr
      rw [fMR] at hu
      refine ⟨by simp [hrec.1];omega,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      . omega
      . exact hrec.2 x hx'
    . rintro ⟨hsum,hge⟩
      cases w with
      | nil=>simp at hsum
      | cons g r =>
        have hg:2<=g:=hge g (List.mem_cons_self ..)
        simp only [List.sum_cons] at hsum
        refine ⟨g-2,fMR.mpr (by omega),Finset.mem_image.mpr ⟨r,?_,?_⟩⟩
        . exact (ih (m-(g-2)) (by omega) r).mpr
            ⟨by omega,fun x hx=>hge x (List.mem_cons_of_mem g hx)⟩
        . congr 1;omega
lemma z17 (n:ℕ) {M:Type*} [AddCommMonoid M] (f:List ℕ->M) :
    (∑ w ∈ z140 (n+2),f w) =
      ∑ u ∈ fRg (n+1),∑ r ∈ z140 (n-u),f ((u+2) :: r):=by
  rw [z140,Finset.sum_biUnion]
  . refine fSC rfl fun u _=>?_
    rw [Finset.sum_image]
    intro r₁ _ r₂ _ h
    exact (List.cons.inj h).2
  . intro u₁ _ u₂ _ hne s h1 h2 w hw
    rcases Finset.mem_image.mp (h1 hw) with ⟨r₁,_,hr₁⟩
    rcases Finset.mem_image.mp (h2 hw) with ⟨r₂,_,hr₂⟩
    have hcons:(u₁+2) :: r₁=(u₂+2) :: r₂:=hr₁.trans hr₂.symm
    have heq:=(List.cons.inj hcons).1
    omega
def z143 (N:ℕ) (w:List ℕ):R N :=
 ((w.map fun i:ℕ=>((i:ℚ)-1)).prod) • (w.map (e N)).prod
lemma z86 (N:ℕ):z143 N []=1:=by simp [z143]
lemma z78 (N g:ℕ) (r:List ℕ) :
  z143 N (g :: r)=(((g:ℚ)-1) • e N g)*z143 N r:=by
 rw [z143,z143,List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,
  smul_mul_smul_comm]
lemma z58 (N:ℕ) (w₁ w₂:List ℕ) :
  z143 N (w₁ ++ w₂)=z143 N w₁*z143 N w₂:=by
 rw [z143,z143,z143,List.map_append,List.prod_append,List.map_append,List.prod_append,
  smul_mul_smul_comm]
lemma z5 {N:ℕ} {w:List ℕ} (h1:1 ∈ w):z143 N w=0:=by
 have hz:(0:ℚ) ∈ w.map (fun i:ℕ=>((i:ℚ)-1)) :=
  List.mem_map.mpr ⟨1,h1,by norm_num⟩
 simp [z143,List.prod_eq_zero hz]
def z155 (N:ℕ):PS1 N :=
 PowerSeries.mk fun n=>∑ w ∈ z140 n,z143 N w
lemma z38 (N n:ℕ) :
  PowerSeries.coeff n (1-D N) =
   match n with
   | 0=>0
   | 1=>0
   | u+2=>(((u+2:ℕ):ℚ)-1) • e N (u+2):=by
 rw [map_sub,PowerSeries.coeff_one,z133]
 match n with
 | 0=>simp [e,MvPolynomial.esymm_zero]
 | 1=>simp
 | u+2 =>
  rw [if_neg (by omega),zero_sub,<-neg_smul]
  congr 1
  push_cast
  ring
lemma z129 (N:ℕ):D N*z155 N=1:=by
  have hAG:z155 N=1+(1-D N)*z155 N:=by
    refine PowerSeries.ext fun n=>?_
    rw [map_add,PowerSeries.coeff_one,pCA]
    simp only [z155,pCM]
    match n with
    | 0=>simp [z140,z86,z38]
    | 1 =>
      have h1:antidiagonal (1:ℕ)={(0,1),(1,0)}:=by decide
      rw [h1]
      simp [z140,z38]
    | m+2 =>
      rw [if_neg (by omega),zero_add,z17]
      have hflt :
          (∑ x ∈ antidiagonal (m+2),
              PowerSeries.coeff x.1 (1-D N)*∑ w ∈ z140 x.2,z143 N w) =
          ∑ x ∈ (antidiagonal (m+2)).filter (fun x=>2<=x.1),
            PowerSeries.coeff x.1 (1-D N)*∑ w ∈ z140 x.2,z143 N w:=by
        rw [← Finset.sum_filter_add_sum_filter_not
          (antidiagonal (m+2)) (fun x=>2<=x.1)]
        have hzero :
            (∑ x ∈ (antidiagonal (m+2)).filter (fun x=>¬ 2<=x.1),
              PowerSeries.coeff x.1 (1-D N)*∑ w ∈ z140 x.2,z143 N w)=0:=by
          refine fSZ fun x hx=>?_
          have hlt:x.1 < 2:=Nat.lt_of_not_le (fMF.mp hx).2
          have hx0:x.1=0∨x.1=1:=by omega
          rcases hx0 with hx0 | hx1
          . rw [hx0,z38,zero_mul]
          . rw [hx1,z38,zero_mul]
        rw [hzero,add_zero]
      rw [hflt]
      symm
      refine Finset.sum_nbij'
        (fun x:ℕ × ℕ=>x.1-2)
        (fun u:ℕ=>(u+2,m-u))
        ?_ ?_ ?_ ?_ ?_
      . intro x hx
        simp only [fMF,mem_antidiagonal] at hx
        exact fMR.mpr (by omega)
      . intro u hu
        rw [fMR] at hu
        simp only [fMF,mem_antidiagonal]
        omega
      . intro x hx
        simp only [fMF,mem_antidiagonal] at hx
        exact Prod.ext (by omega) (by omega)
      . intro u _
        simp
      . intro x hx
        simp only [fMF,mem_antidiagonal] at hx
        have h1:x.1=(x.1-2)+2:=by omega
        have h2:x.2=m-(x.1-2):=by omega
        rw [h1,h2,z38,fMS]
        simp only [Nat.add_sub_cancel]
        refine fSC rfl fun r _=>?_
        rw [z78]
  have alg:∀ {A:Type} [CommRing A] (d g:A),g=1+(1-d)*g->d*g=1 :=
    fun _ _ h=>by linear_combination h
  exact alg (D N) (z155 N) hAG
def z98 {N:ℕ}:{k:ℕ}->Fin N->(Fin k->Fin N)->Fin N->Prop
 | 0,u,_,v=>u≠v
 | _+1,u,f,v=>u≠f 0∧z98 (f 0) (fun i=>f i.succ) v
lemma z11 {N:ℕ} {k:ℕ} (hk:1<=k) (u v:Fin N)
    (f:Fin k->Fin N) :
    z98 u f v ↔
      u≠f ⟨0,by omega⟩ ∧
        (∀ i:Fin (k-1),f ⟨i.1,by omega⟩≠f ⟨i.1+1,by omega⟩) ∧
        f ⟨k-1,by omega⟩≠v:=by
  induction k generalizing u with
  | zero=>omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [z98]
      exact ⟨fun ⟨h1,h2⟩=>⟨h1,fun i=>absurd i.2 (by omega),h2⟩,
        fun ⟨h1,_,h2⟩=>⟨h1,h2⟩⟩
    | succ m' =>
      change (u≠f 0∧z98 (f 0) (fun i:Fin (m'+1)=>f i.succ) v)<->_
      rw [ih (by omega)]
      constructor
      . rintro ⟨h0,h1,hall,hlast⟩
        refine ⟨h0,?_,hlast⟩
        intro i
        by_cases hi:i.1=0
        . convert h1 using 2 <;> exact Fin.ext (by simp [hi])
        . have hj:=hall ⟨i.1-1,by omega⟩
          convert hj using 2 <;> exact Fin.ext (by simp;omega)
      . rintro ⟨h0,hall,hlast⟩
        refine ⟨h0,?_,?_,hlast⟩
        . simpa using hall ⟨0,by omega⟩
        . intro i
          have:=hall ⟨i.1+1,by omega⟩
          convert this using 2 <;> exact Fin.ext (by simp)
def z144 {N:ℕ}:ℕ->Fin N->Fin N->R N
 | 0,u,v=>if u=v then 0 else 1
 | k+1,u,v=>∑ w ∈ Finset.univ.erase u,xVar w*z144 k w v
open Classical in
lemma z24 {N:ℕ} (k:ℕ) (u v:Fin N) :
    z144 k u v =
      ∑ f:Fin k->Fin N,if z98 u f v then ∏ i:Fin k,xVar (f i) else 0:=by
  induction k generalizing u with
  | zero =>
    rw [z144,Fintype.sum_unique]
    simp [z98]
  | succ k ih =>
    rw [z144]
    let eF:(Fin (k+1)->Fin N) ≃ Fin N × (Fin k->Fin N) :=
      { toFun:=fun f=>(f 0,fun i=>f i.succ)
        invFun:=fun p=>Fin.cons p.1 p.2
        left_inv:=fun f=>by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv:=fun ⟨w,g⟩=>by
          refine Prod.ext ?_ (funext fun i=>?_) <;> simp }
    rw [← Equiv.sum_comp eF.symm,Fintype.sum_prod_type]
    have herase:Finset.univ.erase u=Finset.univ.filter (fun w:Fin N=>u≠w):=by
      ext w;simp [Finset.mem_erase,ne_comm]
    rw [herase,Finset.sum_filter]
    refine fSC rfl fun w _=>?_
    have hinner:∀ g:Fin k->Fin N,
        (if z98 u (eF.symm (w,g)) v then ∏ i:Fin (k+1),xVar (eF.symm (w,g) i) else 0) =
          if u≠w then
            xVar w*(if z98 w g v then ∏ i:Fin k,xVar (g i) else 0)
          else 0:=by
      intro g
      have h0:eF.symm (w,g) 0=w:=by simp [eF]
      have hs:(fun i:Fin k=>eF.symm (w,g) i.succ)=g:=by funext i;simp [eF]
      have hp:z98 u (eF.symm (w,g)) v<->u≠w∧z98 w g v:=by
        simp [z98,h0,hs]
      have hprod:(∏ i:Fin (k+1),xVar (eF.symm (w,g) i)) =
          xVar w*∏ i:Fin k,xVar (g i):=by
        rw [Fin.prod_univ_succ]
        simp [eF]
      by_cases huw:u≠w <;> by_cases hpg:z98 w g v
      . rw [if_pos (hp.mpr ⟨huw,hpg⟩),if_pos huw,if_pos hpg,hprod]
      . rw [if_neg (mt hp.mp (fun h=>hpg h.2)),if_pos huw,if_neg hpg,mul_zero]
      . rw [if_neg (mt hp.mp (fun h=>huw h.1)),if_neg huw]
      . rw [if_neg (mt hp.mp (fun h=>huw h.1)),if_neg huw]
    simp_rw [hinner]
    split_ifs with huw
    . rw [← fMS,ih]
    . simp
def z152 {N:ℕ} (u v:Fin N):PS1 N :=
 PowerSeries.mk fun k=>match k with | 0=>0 | m+1=>z144 m u v
def z161 {N:ℕ} (v:Fin N):PS1 N :=
 ∑ w:Fin N,PowerSeries.C (xVar w)*z152 w v
lemma z51 {N:ℕ} (u v:Fin N) :
    (1+PowerSeries.C (xVar u)*T N)*z152 u v =
      T N*(1+z161 v)-if u=v then T N else 0:=by
  refine PowerSeries.ext fun k=>?_
  rw [add_mul,one_mul,map_add,map_sub,mul_comm (PowerSeries.C (xVar u)) (T N),mul_assoc,
    z77,z77]
  match k with
  | 0 =>
    simp only [z152,pCM,add_zero,zero_sub]
    split_ifs <;> simp [T]
  | 1 =>
    simp only [z152,pCM,PowerSeries.coeff_C_mul,mul_zero,add_zero,
      map_add,PowerSeries.coeff_one,↓reduceIte,z161,map_sum,Finset.sum_const_zero]
    rw [z144]
    split_ifs with huv <;> simp [T]
  | m+2 =>
    dsimp only
    have hT0:PowerSeries.coeff (m+2) (if u=v then T N else 0)=0:=by
      split_ifs <;> simp [T,pCX]
    rw [hT0,sub_zero,map_add,PowerSeries.coeff_one,if_neg (by omega),zero_add,
      PowerSeries.coeff_C_mul]
    simp only [z152,pCM,z161,map_sum,PowerSeries.coeff_C_mul]
    rw [z144,Finset.sum_erase_add _ _ (Finset.mem_univ u)]
lemma z10 {N:ℕ} (v:Fin N) :
    D N*(1+z161 v)=E_c v:=by
  have hsum :
      (∑ u:Fin N,PowerSeries.C (xVar u)*E_c u *
          ((1+PowerSeries.C (xVar u)*T N)*z152 u v)) =
      ∑ u:Fin N,PowerSeries.C (xVar u)*E_c u *
          (T N*(1+z161 v)-if u=v then T N else 0) :=
    fSC rfl fun u _=>by rw [z51]
  have hL :
      (∑ u:Fin N,PowerSeries.C (xVar u)*E_c u *
          ((1+PowerSeries.C (xVar u)*T N)*z152 u v))=E N*z161 v:=by
    rw [z161,fMS]
    refine fSC rfl fun u _=>?_
    rw [z67 u]
    have alg:∀ {A:Type} [CommRing A] (cx ec f p:A),
        cx*ec*(f*p)=f*ec*(cx*p):=fun _ _ _ _=>by ring
    exact alg (PowerSeries.C (xVar u)) (E_c u) (1+PowerSeries.C (xVar u)*T N) (z152 u v)
  have hR :
      (∑ u:Fin N,PowerSeries.C (xVar u)*E_c u *
          (T N*(1+z161 v)-if u=v then T N else 0)) =
      E' N*(T N*(1+z161 v))-PowerSeries.C (xVar v)*E_c v*T N:=by
    simp_rw [mul_sub]
    rw [fSS,<-fSM,<-z104]
    refine congrArg (E' N*(T N*(1+z161 v)) - ·) ?_
    have hite:∀ u:Fin N,
        PowerSeries.C (xVar u)*E_c u*(if u=v then T N else 0) =
          if u=v then PowerSeries.C (xVar u)*E_c u*T N else 0:=fun u=>by
      split_ifs <;> simp
    simp_rw [hite,Finset.sum_ite_eq',if_pos (Finset.mem_univ v)]
  rw [hL,hR] at hsum
  have hD:D N=E N-T N*E' N:=rfl
  have alg:∀ {A:Type} [CommRing A] (e0 ep d t s cx ec:A),
      d=e0-t*ep->e0=(1+cx*t)*ec->e0*s=ep*(t*(1+s))-cx*ec*t →
      d*(1+s)=ec:=fun e0 ep d t s cx ec hD hE hS=>by
    linear_combination (1+s)*hD+hE+hS
  exact alg (E N) (E' N) (D N) (T N) (z161 v) (PowerSeries.C (xVar v)) (E_c v) hD
    (z67 v) hsum
lemma z122 {N:ℕ} (u v:Fin N) :
    z152 u v =
      T N*(E N*z155 N)*z139 u*z139 v-if u=v then T N*z139 u else 0:=by
  have h1:=z51 u v
  have h2:=z10 v
  have hS:1+z161 v=z155 N*E_c v:=by
    have alg:∀ {A:Type} [CommRing A] (d g s ec:A),
        d*g=1->d*s=ec->s=g*ec:=fun d g s ec h1 h2=>by
      linear_combination -s*h1+g*h2
    exact alg (D N) (z155 N) (1+z161 v) (E_c v) (z129 N) h2
  have hEc:E_c v=E N*z139 v:=by
    have alg:∀ {A:Type} [CommRing A] (f ec e0 q:A),
        f*q=1->e0=f*ec->ec=e0*q:=fun f ec e0 q h1 h2=>by
      linear_combination -ec*h1-q*h2
    exact alg (1+PowerSeries.C (xVar v)*T N) (E_c v) (E N) (z139 v)
      (z45 v) (z67 v)
  rw [hS,hEc] at h1
  by_cases huv:u=v
  . rw [if_pos huv] at h1 ⊢
    have alg:∀ {A:Type} [CommRing A] (f q p t e0 g qv:A),
        f*q=1->f*p=t*(g*(e0*qv))-t->p=t*(e0*g)*q*qv-t*q :=
      fun f q p t e0 g qv hq hp=>by linear_combination -p*hq+q*hp
    exact alg (1+PowerSeries.C (xVar u)*T N) (z139 u) (z152 u v) (T N) (E N) (z155 N)
      (z139 v) (z45 u) h1
  . rw [if_neg huv,sub_zero] at h1 ⊢
    have alg:∀ {A:Type} [CommRing A] (f q p t e0 g qv:A),
        f*q=1->f*p=t*(g*(e0*qv))->p=t*(e0*g)*q*qv :=
      fun f q p t e0 g qv hq hp=>by linear_combination -p*hq+q*hp
    exact alg (1+PowerSeries.C (xVar u)*T N) (z139 u) (z152 u v) (T N) (E N) (z155 N)
      (z139 v) (z45 u) h1
lemma z79 {N:ℕ} (k:ℕ) (u v:Fin N):z144 k v u=z144 k u v:=by
  have hser:z152 v u=z152 u v:=by
    rw [z122,z122]
    by_cases h:u=v
    . subst h;rfl
    . rw [if_neg h,if_neg (Ne.symm h),sub_zero,sub_zero]
      have alg:∀ {A:Type} [CommRing A] (a b c:A),a*b*c=a*c*b:=fun _ _ _=>by ring
      exact alg (T N*(E N*z155 N)) (z139 v) (z139 u)
  have hc:=congrArg (PowerSeries.coeff (k+1)) hser
  simpa [z152] using hc
def z101 (a b c:ℕ) (hba:b<=a) (hb:2<=b) (hc:1<=c) :
    (Unit ⊕ Unit ⊕ Fin (a-1) ⊕ Fin (b-1) ⊕ Fin (c-1)) ≃ Fin (a+b+c-1) where
  toFun
    | Sum.inl ()=>⟨0,by omega⟩
    | Sum.inr (Sum.inl ())=>⟨a,by omega⟩
    | Sum.inr (Sum.inr (Sum.inl i))=>⟨i.1+1,by omega⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))=>⟨a+1+j.1,by omega⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))=>⟨a+b+k.1,by omega⟩
  invFun v :=
    if v.1=0 then Sum.inl ()
    else if v.1=a then Sum.inr (Sum.inl ())
    else if h1:v.1 < a then Sum.inr (Sum.inr (Sum.inl ⟨v.1-1,by omega⟩))
    else if h2:v.1 < a+b then Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨v.1-(a+1),by omega⟩)))
    else Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v.1-(a+b),by omega⟩)))
  left_inv x:=by
    rcases x with ⟨⟩ | ⟨⟩ | i | j | k
    . simp
    . simp [show a≠0 by omega]
    . simp only [show ¬(i.1+1=0) by omega,↓reduceIte,show ¬(i.1+1=a) by omega,
        show i.1+1 < a by omega,↓reduceDIte]
      congr 3
    . simp only [show ¬(a+1+j.1=0) by omega,↓reduceIte,show ¬(a+1+j.1=a) by omega,
        show ¬(a+1+j.1 < a) by omega,↓reduceDIte,show a+1+j.1 < a+b by omega]
      congr 4;exact Fin.ext (by simp)
    . simp only [show ¬(a+b+k.1=0) by omega,↓reduceIte,show ¬(a+b+k.1=a) by omega,
        show ¬(a+b+k.1 < a) by omega,↓reduceDIte,show ¬(a+b+k.1 < a+b) by omega]
      congr 4;exact Fin.ext (by simp)
  right_inv v:=by
    by_cases h0:v.1=0
    . simp only [h0,↓reduceIte];exact Fin.ext (by simp [h0])
    . by_cases ha:v.1=a
      . simp only [ha,show a≠0 by omega,↓reduceIte];exact Fin.ext (by simp [ha])
      . by_cases h1:v.1 < a
        . simp only [h0,ha,h1,↓reduceIte,↓reduceDIte];exact Fin.ext (by dsimp;omega)
        . by_cases h2:v.1 < a+b
          . simp only [h0,ha,h1,h2,↓reduceIte,↓reduceDIte];exact Fin.ext (by dsimp;omega)
          . simp only [h0,ha,h1,h2,↓reduceIte,↓reduceDIte];exact Fin.ext (by dsimp;omega)
lemma z60 (a b c N:ℕ) (hba:b<=a) (hb:2<=b) (hc:1<=c)
    (κ:Fin (a+b+c-1)->Fin N) :
    (∀ x y,(theta a b c).Adj x y->κ x≠κ y) ↔
      (z98 (κ ⟨0,by omega⟩) (fun i:Fin (a-1)=>κ ⟨i.1+1,by omega⟩)
          (κ ⟨a,by omega⟩) ∧
       z98 (κ ⟨a,by omega⟩) (fun j:Fin (b-1)=>κ ⟨a+1+j.1,by omega⟩)
          (κ ⟨0,by omega⟩) ∧
       z98 (κ ⟨0,by omega⟩) (fun k:Fin (c-1)=>κ ⟨a+b+k.1,by omega⟩)
          (κ ⟨a,by omega⟩)):=by
  have ha2:2<=a:=by omega
  rw [z11 (by omega),z11 (by omega)]
  constructor
  . intro h
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
    . exact h _ _ ⟨by simp [Fin.ext_iff],Or.inl (Or.inl ⟨by dsimp,by dsimp;omega⟩)⟩
    . intro i
      exact h _ _ ⟨by simp [Fin.ext_iff],Or.inl (Or.inl ⟨by dsimp,by dsimp;omega⟩)⟩
    . exact h _ _ ⟨by simp [Fin.ext_iff];omega,Or.inl (Or.inl ⟨by dsimp;omega,by dsimp;omega⟩)⟩
    . exact h _ _ ⟨by simp [Fin.ext_iff],Or.inl (Or.inl ⟨by dsimp,by dsimp;omega⟩)⟩
    . intro j
      exact h _ _ ⟨by simp [Fin.ext_iff],Or.inl (Or.inl ⟨by dsimp;omega,by dsimp;omega⟩)⟩
    . exact (h ⟨0,by omega⟩ ⟨a+1+(b-1-1),by omega⟩
        ⟨by simp [Fin.ext_iff];omega,Or.inl (Or.inr (Or.inl ⟨rfl,by dsimp;omega⟩))⟩).symm
    . by_cases hc1:c=1
      . subst hc1
        simp only [z98]
        exact h _ _ ⟨by simp [Fin.ext_iff];omega,
          Or.inl (Or.inr (Or.inr ⟨0,by omega,by simp [pathVertex],by simp [pathVertex]⟩))⟩
      . rw [z11 (by omega)]
        refine ⟨?_,?_,?_⟩
        . exact h _ _ ⟨by simp [Fin.ext_iff];omega,
            Or.inl (Or.inr (Or.inr ⟨0,by omega,by simp [pathVertex],
              by simp [pathVertex,show (1:ℕ)≠c by omega]⟩))⟩
        . intro k
          exact h _ _ ⟨by simp [Fin.ext_iff],
            Or.inl (Or.inr (Or.inr ⟨k.1+1,by omega,
              by simp [pathVertex,show k.1+1≠c by omega],
              by simp [pathVertex,show k.1+1+1≠c by omega]⟩))⟩
        . exact h _ _ ⟨by simp [Fin.ext_iff];omega,
            Or.inl (Or.inr (Or.inr ⟨c-1,by omega,
              by simp [pathVertex,show c-1≠0 by omega,show c-1≠c by omega];omega,
              by simp [pathVertex,show c-1+1=c by omega,show c≠0 by omega]⟩))⟩
  . rintro ⟨⟨hp10,hp1i,hp1l⟩,⟨hp20,hp2i,hp2l⟩,hp3⟩ x y hxy
    have hrel:∀ u v:Fin (a+b+c-1),thetaRel a b c u.1 v.1->κ u≠κ v:=by
      intro u v huv
      rcases huv with ⟨hv,hlt⟩ | ⟨hu,hv⟩ | ⟨k,hk,hu,hv⟩
      . by_cases hu0:u.1=0
        . convert hp10 using 2 <;> exact Fin.ext (by dsimp;omega)
        . by_cases hua:u.1 < a-1
          . have:=hp1i ⟨u.1-1,by omega⟩
            convert this using 2 <;> exact Fin.ext (by dsimp;omega)
          . by_cases huea1:u.1=a-1
            . convert hp1l using 2 <;> exact Fin.ext (by dsimp;omega)
            . by_cases huea:u.1=a
              . convert hp20 using 2 <;> exact Fin.ext (by dsimp;omega)
              . have:=hp2i ⟨u.1-(a+1),by omega⟩
                convert this using 2 <;> exact Fin.ext (by dsimp;omega)
      . exact (by convert hp2l using 2 <;> exact Fin.ext (by dsimp;omega) :
          κ v≠κ u).symm
      . by_cases hc1:c=1
        . subst hc1
          simp only [z98] at hp3
          have hk0:k=0:=by omega
          subst hk0
          simp only [pathVertex] at hu hv
          convert hp3 using 2 <;> exact Fin.ext (by dsimp at hu hv ⊢;omega)
        . rw [z11 (by omega)] at hp3
          rcases hp3 with ⟨hp30,hp3i,hp3l⟩
          by_cases hk0:k=0
          . subst hk0
            simp only [pathVertex,↓reduceIte,show (1:ℕ)≠0 by omega,
              show (1:ℕ)≠c by omega] at hu hv
            convert hp30 using 2 <;> exact Fin.ext (by dsimp;omega)
          . by_cases hkl:k=c-1
            . subst hkl
              simp only [pathVertex,show c-1≠0 by omega,show c-1≠c by omega,
                ↓reduceIte,show c-1+1=c by omega,show c≠0 by omega] at hu hv
              convert hp3l using 2 <;> exact Fin.ext (by dsimp;omega)
            . simp only [pathVertex,show k≠0 by omega,show k≠c by omega,↓reduceIte,
                show k+1≠0 by omega,show k+1≠c by omega] at hu hv
              have:=hp3i ⟨k-1,by omega⟩
              convert this using 2 <;> exact Fin.ext (by dsimp;omega)
    rcases hxy with ⟨_,h1 | h2⟩
    . exact hrel x y h1
    . exact (hrel y x h2).symm
lemma z15 (N a b c:ℕ) (hba:b<=a) (hb:2<=b) (hc:1<=c) :
    chromSymm (theta a b c) N =
      ∑ u:Fin N,∑ v:Fin N,
        xVar u*xVar v*z144 (a-1) u v*z144 (b-1) u v*z144 (c-1) u v:=by
  classical
  let ev:=z101 a b c hba hb hc
  let eκ:(Fin (a+b+c-1)->Fin N) ≃
      Fin N × Fin N × (Fin (a-1)->Fin N) × (Fin (b-1)->Fin N) × (Fin (c-1)->Fin N) :=
    { toFun:=fun κ =>
        (κ (ev (Sum.inl ())),
         κ (ev (Sum.inr (Sum.inl ()))),
         fun i=>κ (ev (Sum.inr (Sum.inr (Sum.inl i)))),
         fun j=>κ (ev (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))),
         fun k=>κ (ev (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))))
      invFun:=fun p v=>match ev.symm v with
        | Sum.inl ()=>p.1
        | Sum.inr (Sum.inl ())=>p.2.1
        | Sum.inr (Sum.inr (Sum.inl i))=>p.2.2.1 i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))=>p.2.2.2.1 j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))=>p.2.2.2.2 k
      left_inv:=fun κ=>by
        funext v
        have hv:=ev.apply_symm_apply v
        rcases h:ev.symm v with ⟨⟩ | ⟨⟩ | i | j | k <;>
          (rw [h] at hv;dsimp;rw [h];exact congrArg κ hv)
      right_inv:=fun ⟨u,v,f1,f2,f3⟩=>by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun i=>?_)
          (Prod.ext (funext fun j=>?_) (funext fun k=>?_)))) <;>
          (dsimp only;rw [ev.symm_apply_apply]) }
  have h0:chromSymm (theta a b c) N =
    ∑ p,if ∀ x y,(theta a b c).Adj x y->eκ.symm p x≠eκ.symm p y then
      ∏ v,xVar (eκ.symm p v) else 0:=by
    rw [chromSymm,Finset.sum_filter]
    convert (Equiv.sum_comp eκ.symm
      (fun κ=>if ∀ x y,(theta a b c).Adj x y->κ x≠κ y then ∏ v,xVar (κ v) else 0)).symm
  rw [h0,Fintype.sum_prod_type]
  refine fSC rfl fun u _=>?_
  rw [Fintype.sum_prod_type]
  refine fSC rfl fun v _=>?_
  rw [Fintype.sum_prod_type]
  have h3:∀ f1:Fin (a-1)->Fin N,
      (∑ p:(Fin (b-1)->Fin N) × (Fin (c-1)->Fin N),
        if ∀ x y,(theta a b c).Adj x y →
            eκ.symm (u,v,f1,p.1,p.2) x≠eκ.symm (u,v,f1,p.1,p.2) y then
          ∏ w,xVar (eκ.symm (u,v,f1,p.1,p.2) w)
        else 0) =
      (if z98 u f1 v then ∏ i,xVar (f1 i) else 0) *
        (xVar u*xVar v*z144 (b-1) v u*z144 (c-1) u v):=by
    intro f1
    rw [Fintype.sum_prod_type]
    have hterm:∀ f2 f3,
        (if ∀ x y,(theta a b c).Adj x y →
            eκ.symm (u,v,f1,f2,f3) x≠eκ.symm (u,v,f1,f2,f3) y then
          ∏ w,xVar (eκ.symm (u,v,f1,f2,f3) w)
        else 0) =
        ((if z98 u f1 v then ∏ i,xVar (f1 i) else 0)*(xVar u*xVar v)) *
          ((if z98 v f2 u then ∏ j,xVar (f2 j) else 0) *
            (if z98 u f3 v then ∏ k,xVar (f3 k) else 0)):=by
      intro f2 f3
      have hr:=eκ.right_inv (u,v,f1,f2,f3)
      have hu:eκ.symm (u,v,f1,f2,f3) ⟨0,by omega⟩=u:=congrArg Prod.fst hr
      have hv:eκ.symm (u,v,f1,f2,f3) ⟨a,by omega⟩=v:=congrArg (Prod.fst ∘ Prod.snd) hr
      have hf1:∀ i:Fin (a-1),eκ.symm (u,v,f1,f2,f3) ⟨i.1+1,by omega⟩=f1 i :=
        fun i=>congrFun (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hr) i
      have hf2:∀ j:Fin (b-1),eκ.symm (u,v,f1,f2,f3) ⟨a+1+j.1,by omega⟩=f2 j :=
        fun j=>congrFun (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hr) j
      have hf3:∀ k:Fin (c-1),eκ.symm (u,v,f1,f2,f3) ⟨a+b+k.1,by omega⟩=f3 k :=
        fun k=>congrFun (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hr) k
      have hcond:(∀ x y,(theta a b c).Adj x y →
          eκ.symm (u,v,f1,f2,f3) x≠eκ.symm (u,v,f1,f2,f3) y) ↔
          z98 u f1 v∧z98 v f2 u∧z98 u f3 v:=by
        rw [z60 a b c N hba hb hc,hu,hv]
        simp_rw [hf1,hf2,hf3]
      have hprod:(∏ w,xVar (eκ.symm (u,v,f1,f2,f3) w)) =
          ((∏ i,xVar (f1 i))*(xVar u*xVar v))*((∏ j,xVar (f2 j))*(∏ k,xVar (f3 k))):=by
        rw [← Equiv.prod_comp ev (fun w=>xVar (eκ.symm (u,v,f1,f2,f3) w)),
          Fintype.prod_sum_type,Fintype.prod_sum_type,
          Fintype.prod_sum_type,Fintype.prod_sum_type,
          Fintype.prod_unique,Fintype.prod_unique]
        have hu':eκ.symm (u,v,f1,f2,f3) (ev (Sum.inl ()))=u:=hu
        have hv':eκ.symm (u,v,f1,f2,f3) (ev (Sum.inr (Sum.inl ())))=v:=hv
        have hf1':∀ i,eκ.symm (u,v,f1,f2,f3) (ev (Sum.inr (Sum.inr (Sum.inl i))))=f1 i:=hf1
        have hf2':∀ j,eκ.symm (u,v,f1,f2,f3) (ev (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))=f2 j:=hf2
        have hf3':∀ k,eκ.symm (u,v,f1,f2,f3) (ev (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))))=f3 k:=hf3
        simp only [hu',hv',hf1',hf2',hf3']
        ring
      by_cases c1:z98 u f1 v <;> by_cases c2:z98 v f2 u <;>
        by_cases c3:z98 u f3 v
      . rw [if_pos (hcond.mpr ⟨c1,c2,c3⟩),if_pos c1,if_pos c2,if_pos c3,hprod]
      . rw [if_neg (mt hcond.mp (fun h=>c3 h.2.2)),if_pos c1,if_pos c2,if_neg c3];ring
      . rw [if_neg (mt hcond.mp (fun h=>c2 h.2.1)),if_pos c1,if_neg c2];ring
      . rw [if_neg (mt hcond.mp (fun h=>c2 h.2.1)),if_pos c1,if_neg c2];ring
      . rw [if_neg (mt hcond.mp (fun h=>c1 h.1)),if_neg c1];ring
      . rw [if_neg (mt hcond.mp (fun h=>c1 h.1)),if_neg c1];ring
      . rw [if_neg (mt hcond.mp (fun h=>c1 h.1)),if_neg c1];ring
      . rw [if_neg (mt hcond.mp (fun h=>c1 h.1)),if_neg c1];ring
    simp_rw [hterm,<-fMS,<-fSM,<-z24]
    ring
  simp_rw [h3,<-fSM,<-z24,z79 (b-1) u v]
  ring
def z137 (N:ℕ):PS3 N :=
 ∑ u:Fin N,∑ v:Fin N,
  C3 N (xVar u*xVar v)*φ1 N (z152 u v)*φ2 N (z152 u v)*φ3 N (z152 u v)
lemma z47 (N a b c:ℕ) (ha:1<=a) (hb:1<=b) (hc:1<=c) :
  z138 a b c (z137 N) =
   ∑ u:Fin N,∑ v:Fin N,
    xVar u*xVar v*z144 (a-1) u v*z144 (b-1) u v*z144 (c-1) u v:=by
 rw [z137,z88]
 refine fSC rfl fun u _=>?_
 rw [z88]
 refine fSC rfl fun v _=>?_
 rw [mul_assoc,mul_assoc,z56,<-mul_assoc,z39]
 have ha':a=(a-1)+1:=by omega
 have hb':b=(b-1)+1:=by omega
 have hc':c=(c-1)+1:=by omega
 conv_lhs=>rw [ha',hb',hc']
 simp only [z152,pCM]
 ring
lemma z126 {A:Type*} [CommRing A] {ta tb tc x a b c:A}
    (ha:(1+x*ta)*a=1) (hb:(1+x*tb)*b=1) (hc:(1+x*tc)*c=1) :
    (ta-tb)*(ta-tc)*(tb-tc)*(x*a*b*c) =
      ta^2*(tb-tc)*(x*a)-tb^2*(ta-tc)*(x*b)+tc^2*(ta-tb)*(x*c):=by
  have key:(ta-tb)*(ta-tc)*(tb-tc) =
      ta^2*(tb-tc)*(1+x*tb)*(1+x*tc)
      - tb^2*(ta-tc)*(1+x*ta)*(1+x*tc)
     +tc^2*(ta-tb)*(1+x*ta)*(1+x*tb):=by ring
  calc (ta-tb)*(ta-tc)*(tb-tc)*(x*a*b*c)
     =ta^2*(tb-tc)*(x*a)*((1+x*tb)*b)*((1+x*tc)*c)
        - tb^2*(ta-tc)*(x*b)*((1+x*ta)*a)*((1+x*tc)*c)
       +tc^2*(ta-tb)*(x*c)*((1+x*ta)*a)*((1+x*tb)*b):=by
          rw [key];ring
    _=_:=by rw [ha,hb,hc];ring
lemma z132 {A:Type*} [CommRing A] {ta tb tc x a b c:A}
    (ha:(1+x*ta)*a=1) (hb:(1+x*tb)*b=1) (hc:(1+x*tc)*c=1) :
    (ta-tb)*(ta-tc)*(tb-tc)*(x^2*a*b*c) =
      -ta*(tb-tc)*(x*a)+tb*(ta-tc)*(x*b)-tc*(ta-tb)*(x*c):=by
  have key:(ta-tb)*(ta-tc)*(tb-tc)*x =
      -ta*(tb-tc)*(1+x*tb)*(1+x*tc)
     +tb*(ta-tc)*(1+x*ta)*(1+x*tc)
      - tc*(ta-tb)*(1+x*ta)*(1+x*tb):=by ring
  calc (ta-tb)*(ta-tc)*(tb-tc)*(x^2*a*b*c)
     =((ta-tb)*(ta-tc)*(tb-tc)*x)*(x*a*b*c):=by ring
    _=-ta*(tb-tc)*(x*a)*((1+x*tb)*b)*((1+x*tc)*c)
       +tb*(ta-tc)*(x*b)*((1+x*ta)*a)*((1+x*tc)*c)
        - tc*(ta-tb)*(x*c)*((1+x*ta)*a)*((1+x*tb)*b):=by
          rw [key];ring
    _=_:=by rw [ha,hb,hc];ring
lemma z127 {A:Type*} [CommRing A] {ta tb tc x a b c:A}
    (ha:(1+x*ta)*a=1) (hb:(1+x*tb)*b=1) (hc:(1+x*tc)*c=1) :
    (ta-tb)^2*(ta-tc)^2*(tb-tc)*(x^2*a^2*b*c) =
      ta^2*(ta-tb)*(ta-tc)*(tb-tc)*(x^2*a^2)
     +ta*(tb-tc)*(ta*tb+ta*tc-2*tb*tc)*(x*a)
      - tb^2*(ta-tc)^2*(x*b)
     +tc^2*(ta-tb)^2*(x*c):=by
  have key:(ta-tb)^2*(ta-tc)^2*(tb-tc)*x =
      ta^2*(ta-tb)*(ta-tc)*(tb-tc)*x*(1+x*tb)*(1+x*tc)
     +ta*(tb-tc)*(ta*tb+ta*tc-2*tb*tc)*(1+x*ta)*(1+x*tb)*(1+x*tc)
      - tb^2*(ta-tc)^2*(1+x*ta)^2*(1+x*tc)
     +tc^2*(ta-tb)^2*(1+x*ta)^2*(1+x*tb):=by ring
  calc (ta-tb)^2*(ta-tc)^2*(tb-tc)*(x^2*a^2*b*c)
     =((ta-tb)^2*(ta-tc)^2*(tb-tc)*x)*(x*a^2*b*c):=by ring
    _=ta^2*(ta-tb)*(ta-tc)*(tb-tc)*(x^2*a^2)*((1+x*tb)*b)*((1+x*tc)*c)
       +ta*(tb-tc)*(ta*tb+ta*tc-2*tb*tc)*(x*a)*((1+x*ta)*a)*((1+x*tb)*b)*((1+x*tc)*c)
        - tb^2*(ta-tc)^2*(x*b)*((1+x*ta)*a)^2*((1+x*tc)*c)
       +tc^2*(ta-tb)^2*(x*c)*((1+x*ta)*a)^2*((1+x*tb)*b):=by
          rw [key];ring
    _=_:=by rw [ha,hb,hc];ring
lemma z131 {A:Type*} [CommRing A] {ta tb tc x a b c:A}
    (ha:(1+x*ta)*a=1) (hb:(1+x*tb)*b=1) (hc:(1+x*tc)*c=1) :
    (ta-tb)^3*(ta-tc)^2*(tb-tc)^2*(x^2*a^2*b^2*c) =
      ta^3*(ta-tb)*(ta-tc)*(tb-tc)^2*(x^2*a^2)
     +ta^2*(tb-tc)^2*(2*ta*tb+ta*tc-3*tb*tc)*(x*a)
     +tb^3*(ta-tb)*(ta-tc)^2*(tb-tc)*(x^2*b^2)
      - tb^2*(ta-tc)^2*(2*ta*tb-3*ta*tc+tb*tc)*(x*b)
      - tc^3*(ta-tb)^3*(x*c):=by
  have key:(ta-tb)^3*(ta-tc)^2*(tb-tc)^2*x =
      ta^3*(ta-tb)*(ta-tc)*(tb-tc)^2*x*(1+x*tb)^2*(1+x*tc)
     +ta^2*(tb-tc)^2*(2*ta*tb+ta*tc-3*tb*tc)*(1+x*ta)*(1+x*tb)^2*(1+x*tc)
     +tb^3*(ta-tb)*(ta-tc)^2*(tb-tc)*x*(1+x*ta)^2*(1+x*tc)
      - tb^2*(ta-tc)^2*(2*ta*tb-3*ta*tc+tb*tc)*(1+x*ta)^2*(1+x*tb)*(1+x*tc)
      - tc^3*(ta-tb)^3*(1+x*ta)^2*(1+x*tb)^2:=by ring
  calc (ta-tb)^3*(ta-tc)^2*(tb-tc)^2*(x^2*a^2*b^2*c)
     =((ta-tb)^3*(ta-tc)^2*(tb-tc)^2*x)*(x*a^2*b^2*c):=by ring
    _=ta^3*(ta-tb)*(ta-tc)*(tb-tc)^2*(x^2*a^2)*((1+x*tb)*b)^2*((1+x*tc)*c)
       +ta^2*(tb-tc)^2*(2*ta*tb+ta*tc-3*tb*tc)*(x*a)*((1+x*ta)*a)*((1+x*tb)*b)^2*((1+x*tc)*c)
       +tb^3*(ta-tb)*(ta-tc)^2*(tb-tc)*(x^2*b^2)*((1+x*ta)*a)^2*((1+x*tc)*c)
        - tb^2*(ta-tc)^2*(2*ta*tb-3*ta*tc+tb*tc)*(x*b)*((1+x*ta)*a)^2*((1+x*tb)*b)*((1+x*tc)*c)
        - tc^3*(ta-tb)^3*(x*c)*((1+x*ta)*a)^2*((1+x*tb)*b)^2:=by
          rw [key];ring
    _=_:=by rw [ha,hb,hc];ring
def V3 (N:ℕ):PS3 N :=
 (t1 N-t2 N)*(t1 N-t3 N)*(t2 N-t3 N)
def z151 (N:ℕ):PS3 N :=
 φ1 N (E N)*φ2 N (E N)*φ3 N (E N) *
  φ1 N (D N)*φ2 N (D N)*φ3 N (D N)*V3 N^3
lemma z34 {A:Type*} [CommRing A]
  (ta tb tc Ea Eb Ec Epa Epb Epc Eppa Eppb La Lb Lc Ma Mb U:A)
  (hsum:(ta-tb)^3*(ta-tc)^2*(tb-tc)^2*U =
   ta^3*(ta-tb)*(ta-tc)*(tb-tc)^2*Ma
  +ta^2*(tb-tc)^2*(2*ta*tb+ta*tc-3*tb*tc)*La
  +tb^3*(ta-tb)*(ta-tc)^2*(tb-tc)*Mb
   - tb^2*(ta-tc)^2*(2*ta*tb-3*ta*tc+tb*tc)*Lb
   - tc^3*(ta-tb)^3*Lc)
  (hELa:Ea*La=Epa) (hELb:Eb*Lb=Epb) (hELc:Ec*Lc=Epc)
  (hEMa:Ea^2*Ma=Epa^2-Ea*Eppa) (hEMb:Eb^2*Mb=Epb^2-Eb*Eppb) :
  Ea^2*Eb^2*Ec*(ta-tb)^3*(ta-tc)^2*(tb-tc)^2*U =
   z134 ta tb tc Ea Eb Ec Epa Epb Epc Eppa Eppb:=by
 rw [z134]
 linear_combination Ea^2*Eb^2*Ec*hsum
 +ta^3*(ta-tb)*(ta-tc)*(tb-tc)^2*Eb^2*Ec*hEMa
 +ta^2*(tb-tc)^2*(2*ta*tb+ta*tc-3*tb*tc)*Ea*Eb^2*Ec*hELa
 +tb^3*(ta-tb)*(ta-tc)^2*(tb-tc)*Ea^2*Ec*hEMb
  - tb^2*(ta-tc)^2*(2*ta*tb-3*ta*tc+tb*tc)*Ea^2*Eb*Ec*hELb
  - tc^3*(ta-tb)^3*Ea^2*Eb^2*hELc
lemma z43 {A:Type*} [CommRing A]
  (ta tb tc Ea Eb Ec Epa Epb Epc Eppa La Lb Lc Ma U:A)
  (hsum:(ta-tb)^2*(ta-tc)^2*(tb-tc)*U =
   ta^2*(ta-tb)*(ta-tc)*(tb-tc)*Ma
  +ta*(tb-tc)*(ta*tb+ta*tc-2*tb*tc)*La
   - tb^2*(ta-tc)^2*Lb
  +tc^2*(ta-tb)^2*Lc)
  (hELa:Ea*La=Epa) (hELb:Eb*Lb=Epb) (hELc:Ec*Lc=Epc)
  (hEMa:Ea^2*Ma=Epa^2-Ea*Eppa) :
  Ea^2*Eb*Ec*(ta-tb)^2*(ta-tc)^2*(tb-tc)*U =
   z125 ta tb tc Ea Eb Ec Epa Epb Epc Eppa:=by
 rw [z125]
 linear_combination Ea^2*Eb*Ec*hsum
 +ta^2*(ta-tb)*(ta-tc)*(tb-tc)*Eb*Ec*hEMa
 +ta*(tb-tc)*(ta*tb+ta*tc-2*tb*tc)*Ea*Eb*Ec*hELa
  - tb^2*(ta-tc)^2*Ea^2*Ec*hELb
 +tc^2*(ta-tb)^2*Ea^2*Eb*hELc
lemma z100 {N:ℕ} (ψa ψb ψc:PS1 N →+* PS3 N)
  (hCa:∀ r,ψa (PowerSeries.C r)=C3 N r)
  (hCb:∀ r,ψb (PowerSeries.C r)=C3 N r)
  (hCc:∀ r,ψc (PowerSeries.C r)=C3 N r) :
  ψa (E N)^2*ψb (E N)^2*ψc (E N) *
   (ψa (T N) - ψb (T N))^3*(ψa (T N) - ψc (T N))^2*(ψb (T N) - ψc (T N))^2 *
   (∑ u:Fin N,C3 N (xVar u^2)*ψa (z139 u)^2*ψb (z139 u)^2*ψc (z139 u)) =
   z134 (ψa (T N)) (ψb (T N)) (ψc (T N)) (ψa (E N)) (ψb (E N)) (ψc (E N))
    (ψa (E' N)) (ψb (E' N)) (ψc (E' N)) (ψa (E'' N)) (ψb (E'' N)):=by
 have hL:∀ (ψ:PS1 N →+* PS3 N),(∀ r,ψ (PowerSeries.C r)=C3 N r) →
   (∑ u:Fin N,C3 N (xVar u)*ψ (z139 u))=ψ (z156 N):=by
  intro ψ hC
  rw [z156,map_sum]
  refine fSC rfl fun u _=>by rw [map_mul,hC]
 have hM:∀ (ψ:PS1 N →+* PS3 N),(∀ r,ψ (PowerSeries.C r)=C3 N r) →
   (∑ u:Fin N,C3 N (xVar u)^2*ψ (z139 u)^2)=ψ (z154 N):=by
  intro ψ hC
  rw [z154,map_sum]
  refine fSC rfl fun u _=>by rw [map_mul,hC,map_pow,map_pow]
 have hfac:∀ (ψ:PS1 N →+* PS3 N),(∀ r,ψ (PowerSeries.C r)=C3 N r) →
   ∀ u:Fin N,(1+C3 N (xVar u)*ψ (T N))*ψ (z139 u)=1:=by
  intro ψ hC u
  have h:=congrArg ψ (z45 u)
  simpa [map_mul,map_add,map_one,hC] using h
 have hsum :
   (ψa (T N) - ψb (T N))^3*(ψa (T N) - ψc (T N))^2*(ψb (T N) - ψc (T N))^2 *
    (∑ u:Fin N,C3 N (xVar u^2)*ψa (z139 u)^2*ψb (z139 u)^2*ψc (z139 u)) =
   ψa (T N)^3*(ψa (T N) - ψb (T N))*(ψa (T N) - ψc (T N))*(ψb (T N) - ψc (T N))^2*ψa (z154 N)
  +ψa (T N)^2*(ψb (T N) - ψc (T N))^2 *
     (2*ψa (T N)*ψb (T N)+ψa (T N)*ψc (T N)-3*ψb (T N)*ψc (T N))*ψa (z156 N)
  +ψb (T N)^3*(ψa (T N) - ψb (T N))*(ψa (T N) - ψc (T N))^2*(ψb (T N) - ψc (T N))*ψb (z154 N)
   - ψb (T N)^2*(ψa (T N) - ψc (T N))^2 *
     (2*ψa (T N)*ψb (T N)-3*ψa (T N)*ψc (T N)+ψb (T N)*ψc (T N))*ψb (z156 N)
   - ψc (T N)^3*(ψa (T N) - ψb (T N))^3*ψc (z156 N):=by
  rw [fMS]
  have hpt:∀ u:Fin N,
    (ψa (T N) - ψb (T N))^3*(ψa (T N) - ψc (T N))^2*(ψb (T N) - ψc (T N))^2 *
     (C3 N (xVar u^2)*ψa (z139 u)^2*ψb (z139 u)^2*ψc (z139 u)) =
    ψa (T N)^3*(ψa (T N) - ψb (T N))*(ψa (T N) - ψc (T N))*(ψb (T N) - ψc (T N))^2 *
      (C3 N (xVar u)^2*ψa (z139 u)^2)
   +ψa (T N)^2*(ψb (T N) - ψc (T N))^2 *
      (2*ψa (T N)*ψb (T N)+ψa (T N)*ψc (T N)-3*ψb (T N)*ψc (T N)) *
      (C3 N (xVar u)*ψa (z139 u))
   +ψb (T N)^3*(ψa (T N) - ψb (T N))*(ψa (T N) - ψc (T N))^2*(ψb (T N) - ψc (T N)) *
      (C3 N (xVar u)^2*ψb (z139 u)^2)
    - ψb (T N)^2*(ψa (T N) - ψc (T N))^2 *
      (2*ψa (T N)*ψb (T N)-3*ψa (T N)*ψc (T N)+ψb (T N)*ψc (T N)) *
      (C3 N (xVar u)*ψb (z139 u))
    - ψc (T N)^3*(ψa (T N) - ψb (T N))^3*(C3 N (xVar u)*ψc (z139 u)):=by
   intro u
   rw [map_pow]
   exact z131 (hfac ψa hCa u) (hfac ψb hCb u) (hfac ψc hCc u)
  simp_rw [hpt,fSS,fSA,<-fMS,
   hL ψa hCa,hL ψb hCb,hL ψc hCc,hM ψa hCa,hM ψb hCb]
 exact z34 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsum
  (by rw [← map_mul,z124]) (by rw [← map_mul,z124]) (by rw [← map_mul,z124])
  (by have:=congrArg ψa (z93 N);simpa [map_mul,map_pow,map_sub] using this)
  (by have:=congrArg ψb (z93 N);simpa [map_mul,map_pow,map_sub] using this)
lemma z94 {N:ℕ} (ψa ψb ψc:PS1 N →+* PS3 N)
  (hCa:∀ r,ψa (PowerSeries.C r)=C3 N r)
  (hCb:∀ r,ψb (PowerSeries.C r)=C3 N r)
  (hCc:∀ r,ψc (PowerSeries.C r)=C3 N r) :
  ψa (E N)^2*ψb (E N)*ψc (E N) *
   (ψa (T N) - ψb (T N))^2*(ψa (T N) - ψc (T N))^2*(ψb (T N) - ψc (T N)) *
   (∑ u:Fin N,C3 N (xVar u^2)*ψa (z139 u)^2*ψb (z139 u)*ψc (z139 u)) =
   z125 (ψa (T N)) (ψb (T N)) (ψc (T N)) (ψa (E N)) (ψb (E N)) (ψc (E N))
    (ψa (E' N)) (ψb (E' N)) (ψc (E' N)) (ψa (E'' N)):=by
 have hL:∀ (ψ:PS1 N →+* PS3 N),(∀ r,ψ (PowerSeries.C r)=C3 N r) →
   (∑ u:Fin N,C3 N (xVar u)*ψ (z139 u))=ψ (z156 N):=by
  intro ψ hC
  rw [z156,map_sum]
  refine fSC rfl fun u _=>by rw [map_mul,hC]
 have hM:∀ (ψ:PS1 N →+* PS3 N),(∀ r,ψ (PowerSeries.C r)=C3 N r) →
   (∑ u:Fin N,C3 N (xVar u)^2*ψ (z139 u)^2)=ψ (z154 N):=by
  intro ψ hC
  rw [z154,map_sum]
  refine fSC rfl fun u _=>by rw [map_mul,hC,map_pow,map_pow]
 have hfac:∀ (ψ:PS1 N →+* PS3 N),(∀ r,ψ (PowerSeries.C r)=C3 N r) →
   ∀ u:Fin N,(1+C3 N (xVar u)*ψ (T N))*ψ (z139 u)=1:=by
  intro ψ hC u
  have h:=congrArg ψ (z45 u)
  simpa [map_mul,map_add,map_one,hC] using h
 have hsum :
   (ψa (T N) - ψb (T N))^2*(ψa (T N) - ψc (T N))^2*(ψb (T N) - ψc (T N)) *
    (∑ u:Fin N,C3 N (xVar u^2)*ψa (z139 u)^2*ψb (z139 u)*ψc (z139 u)) =
   ψa (T N)^2*(ψa (T N) - ψb (T N))*(ψa (T N) - ψc (T N))*(ψb (T N) - ψc (T N))*ψa (z154 N)
  +ψa (T N)*(ψb (T N) - ψc (T N)) *
     (ψa (T N)*ψb (T N)+ψa (T N)*ψc (T N)-2*ψb (T N)*ψc (T N))*ψa (z156 N)
   - ψb (T N)^2*(ψa (T N) - ψc (T N))^2*ψb (z156 N)
  +ψc (T N)^2*(ψa (T N) - ψb (T N))^2*ψc (z156 N):=by
  rw [fMS]
  have hpt:∀ u:Fin N,
    (ψa (T N) - ψb (T N))^2*(ψa (T N) - ψc (T N))^2*(ψb (T N) - ψc (T N)) *
     (C3 N (xVar u^2)*ψa (z139 u)^2*ψb (z139 u)*ψc (z139 u)) =
    ψa (T N)^2*(ψa (T N) - ψb (T N))*(ψa (T N) - ψc (T N))*(ψb (T N) - ψc (T N)) *
      (C3 N (xVar u)^2*ψa (z139 u)^2)
   +ψa (T N)*(ψb (T N) - ψc (T N)) *
      (ψa (T N)*ψb (T N)+ψa (T N)*ψc (T N)-2*ψb (T N)*ψc (T N)) *
      (C3 N (xVar u)*ψa (z139 u))
    - ψb (T N)^2*(ψa (T N) - ψc (T N))^2*(C3 N (xVar u)*ψb (z139 u))
   +ψc (T N)^2*(ψa (T N) - ψb (T N))^2*(C3 N (xVar u)*ψc (z139 u)):=by
   intro u
   rw [map_pow]
   exact z127 (hfac ψa hCa u) (hfac ψb hCb u) (hfac ψc hCc u)
  simp_rw [hpt,fSA,fSS,fSA,
  <-fMS,hL ψa hCa,hL ψb hCb,hL ψc hCc,hM ψa hCa]
 exact z43 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsum
  (by rw [← map_mul,z124]) (by rw [← map_mul,z124]) (by rw [← map_mul,z124])
  (by have:=congrArg ψa (z93 N);simpa [map_mul,map_pow,map_sub] using this)
lemma z31 {A:Type*} [CommRing A]
  (t1 t2 t3 E1 E2 E3 Ep1 Ep2 Ep3 Epp1 Epp2 Epp3 D1 D2 D3 H1 H2 H3
   S0 U1_12 U1_13 U1_23 U2_1 U2_2 U2_3 U3:A)
  (hD1:D1=E1-t1*Ep1) (hD2:D2=E2-t2*Ep2) (hD3:D3=E3-t3*Ep3)
  (hDH1:D1*H1=E1) (hDH2:D2*H2=E2) (hDH3:D3*H3=E3)
  (hS0:E1*E2*E3*((t1-t2)*(t1-t3)*(t2-t3))*S0 =
   t1^2*(t2-t3)*Ep1*E2*E3
   - t2^2*(t1-t3)*E1*Ep2*E3
  +t3^2*(t1-t2)*E1*E2*Ep3)
  (hU3:E1*E2*E3*((t1-t2)*(t1-t3)*(t2-t3))*U3 =
   -t1*(t2-t3)*Ep1*E2*E3
  +t2*(t1-t3)*E1*Ep2*E3
   - t3*(t1-t2)*E1*E2*Ep3)
  (hU1_12:E1^2*E2^2*E3*(t1-t2)^3*(t1-t3)^2*(t2-t3)^2*U1_12 =
   z134 t1 t2 t3 E1 E2 E3 Ep1 Ep2 Ep3 Epp1 Epp2)
  (hU1_13:E1^2*E3^2*E2*(t1-t3)^3*(t1-t2)^2*(t3-t2)^2*U1_13 =
   z134 t1 t3 t2 E1 E3 E2 Ep1 Ep3 Ep2 Epp1 Epp3)
  (hU1_23:E2^2*E3^2*E1*(t2-t3)^3*(t2-t1)^2*(t3-t1)^2*U1_23 =
   z134 t2 t3 t1 E2 E3 E1 Ep2 Ep3 Ep1 Epp2 Epp3)
  (hU2_1:E1^2*E2*E3*(t1-t2)^2*(t1-t3)^2*(t2-t3)*U2_1 =
   z125 t1 t2 t3 E1 E2 E3 Ep1 Ep2 Ep3 Epp1)
  (hU2_2:E2^2*E1*E3*(t2-t1)^2*(t2-t3)^2*(t1-t3)*U2_2 =
   z125 t2 t1 t3 E2 E1 E3 Ep2 Ep1 Ep3 Epp2)
  (hU2_3:E3^2*E1*E2*(t3-t1)^2*(t3-t2)^2*(t1-t2)*U2_3 =
   z125 t3 t1 t2 E3 E1 E2 Ep3 Ep1 Ep2 Epp3) :
  t1*t2*t3 *
   (H1*H2*H3*S0^2-H1*H2*U1_12-H1*H3*U1_13-H2*H3*U1_23
   +H1*U2_1+H2*U2_2+H3*U2_3-U3) *
   (E1*E2*E3*D1*D2*D3*((t1-t2)*(t1-t3)*(t2-t3))^3) =
  t1*t2*t3*z113 t1 t2 t3 E1 E2 E3 Ep1 Ep2 Ep3 Epp1 Epp2 Epp3:=by
 let V:=(t1-t2)*(t1-t3)*(t2-t3)
 have h1 :
   t1*t2*t3 *
    (H1*H2*H3*S0^2-H1*H2*U1_12-H1*H3*U1_13-H2*H3*U1_23
    +H1*U2_1+H2*U2_2+H3*U2_3-U3) *
    (E1*E2*E3*D1*D2*D3*V^3) =
   t1*t2*t3 *
    (V*((D1*H1)*(D2*H2)*(D3*H3)*(E1*E2*E3*V^2*S0^2))
    - D3*(t1-t3)*(t2-t3)*((D1*H1)*(D2*H2) *
      (E1*E2*E3*(t1-t2)^3*(t1-t3)^2*(t2-t3)^2*U1_12))
    - D2*(t1-t2)*(t2-t3)*((D1*H1)*(D3*H3) *
      (E1*E3*E2*(t1-t3)^3*(t1-t2)^2*(t3-t2)^2*U1_13))
    - D1*(t1-t2)*(t1-t3)*((D2*H2)*(D3*H3) *
      (E2*E3*E1*(t2-t3)^3*(t2-t1)^2*(t3-t1)^2*U1_23))
   +D2*D3*V*(t2-t3)*((D1*H1) *
      (E1*E2*E3*(t1-t2)^2*(t1-t3)^2*(t2-t3)*U2_1))
   +D1*D3*V*(t1-t3)*((D2*H2) *
      (E2*E1*E3*(t2-t1)^2*(t2-t3)^2*(t1-t3)*U2_2))
   +D1*D2*V*(t1-t2)*((D3*H3) *
      (E3*E1*E2*(t3-t1)^2*(t3-t2)^2*(t1-t2)*U2_3))
    - D1*D2*D3*V^2*(E1*E2*E3*V*U3)):=by
  dsimp only [V];ring
 rw [h1,hDH1,hDH2,hDH3]
 have hS0':E1*E2*E3*(E1*E2*E3*V^2*S0^2)=(E1*E2*E3*V*S0)^2:=by ring
 have h12':E1*E2*(E1*E2*E3*(t1-t2)^3*(t1-t3)^2*(t2-t3)^2*U1_12) =
   E1^2*E2^2*E3*(t1-t2)^3*(t1-t3)^2*(t2-t3)^2*U1_12:=by ring
 have h13':E1*E3*(E1*E3*E2*(t1-t3)^3*(t1-t2)^2*(t3-t2)^2*U1_13) =
   E1^2*E3^2*E2*(t1-t3)^3*(t1-t2)^2*(t3-t2)^2*U1_13:=by ring
 have h23':E2*E3*(E2*E3*E1*(t2-t3)^3*(t2-t1)^2*(t3-t1)^2*U1_23) =
   E2^2*E3^2*E1*(t2-t3)^3*(t2-t1)^2*(t3-t1)^2*U1_23:=by ring
 have h21':E1*(E1*E2*E3*(t1-t2)^2*(t1-t3)^2*(t2-t3)*U2_1) =
   E1^2*E2*E3*(t1-t2)^2*(t1-t3)^2*(t2-t3)*U2_1:=by ring
 have h22':E2*(E2*E1*E3*(t2-t1)^2*(t2-t3)^2*(t1-t3)*U2_2) =
   E2^2*E1*E3*(t2-t1)^2*(t2-t3)^2*(t1-t3)*U2_2:=by ring
 have h23_2':E3*(E3*E1*E2*(t3-t1)^2*(t3-t2)^2*(t1-t2)*U2_3) =
   E3^2*E1*E2*(t3-t1)^2*(t3-t2)^2*(t1-t2)*U2_3:=by ring
 rw [hS0',hS0,h12',hU1_12,h13',hU1_13,h23',hU1_23,h21',hU2_1,h22',hU2_2,h23_2',hU2_3,
  hU3,z113,hD1,hD2,hD3]
 dsimp only [V]
 ring
lemma z27 (N:ℕ) :
    z137 N*z151 N =
      t1 N*t2 N*t3 N *
        z113 (t1 N) (t2 N) (t3 N)
          (φ1 N (E N)) (φ2 N (E N)) (φ3 N (E N))
          (φ1 N (E' N)) (φ2 N (E' N)) (φ3 N (E' N))
          (φ1 N (E'' N)) (φ2 N (E'' N)) (φ3 N (E'' N)):=by
  let H1:=φ1 N (E N*z155 N)
  let H2:=φ2 N (E N*z155 N)
  let H3:=φ3 N (E N*z155 N)
  let q1:=fun u:Fin N=>φ1 N (z139 u)
  let q2:=fun u:Fin N=>φ2 N (z139 u)
  let q3:=fun u:Fin N=>φ3 N (z139 u)
  let S0:=∑ u:Fin N,C3 N (xVar u)*q1 u*q2 u*q3 u
  let U1_12:=∑ u:Fin N,C3 N (xVar u^2)*q1 u^2*q2 u^2*q3 u
  let U1_13:=∑ u:Fin N,C3 N (xVar u^2)*q1 u^2*q3 u^2*q2 u
  let U1_23:=∑ u:Fin N,C3 N (xVar u^2)*q2 u^2*q3 u^2*q1 u
  let U2_1:=∑ u:Fin N,C3 N (xVar u^2)*q1 u^2*q2 u*q3 u
  let U2_2:=∑ u:Fin N,C3 N (xVar u^2)*q2 u^2*q1 u*q3 u
  let U2_3:=∑ u:Fin N,C3 N (xVar u^2)*q3 u^2*q1 u*q2 u
  let U3:=∑ u:Fin N,C3 N (xVar u^2)*q1 u*q2 u*q3 u
  have hLHS_exp:z137 N =
      t1 N*t2 N*t3 N *
        (H1*H2*H3*S0^2
        - H1*H2*U1_12-H1*H3*U1_13-H2*H3*U1_23
       +H1*U2_1+H2*U2_2+H3*U2_3-U3):=by
    have hpt:∀ u v:Fin N,
        C3 N (xVar u*xVar v)*φ1 N (z152 u v)*φ2 N (z152 u v)*φ3 N (z152 u v) =
        t1 N*t2 N*t3 N*H1*H2*H3 *
            ((C3 N (xVar u)*q1 u*q2 u*q3 u)*(C3 N (xVar v)*q1 v*q2 v*q3 v))
       +if u=v then
            t1 N*t2 N*t3 N *
              (-H1*H2*(C3 N (xVar u^2)*q1 u^2*q2 u^2*q3 u)
              - H1*H3*(C3 N (xVar u^2)*q1 u^2*q3 u^2*q2 u)
              - H2*H3*(C3 N (xVar u^2)*q2 u^2*q3 u^2*q1 u)
             +H1*(C3 N (xVar u^2)*q1 u^2*q2 u*q3 u)
             +H2*(C3 N (xVar u^2)*q2 u^2*q1 u*q3 u)
             +H3*(C3 N (xVar u^2)*q3 u^2*q1 u*q2 u)
              - (C3 N (xVar u^2)*q1 u*q2 u*q3 u))
          else 0:=by
      intro u v
      rw [z122 u v,map_sub,map_sub,map_sub]
      by_cases huv:u=v
      . subst huv
        simp only [↓reduceIte,map_mul,map_pow]
        have alg:∀ {A:Type} [CommRing A] (x t1 t2 t3 h1 h2 h3 a b c:A),
            x*x*(t1*h1*a*a-t1*a)*(t2*h2*b*b-t2*b)*(t3*h3*c*c-t3*c) =
            t1*t2*t3*h1*h2*h3*((x*a*b*c)*(x*a*b*c)) +
            t1*t2*t3 *
              (-h1*h2*(x^2*a^2*b^2*c)
              - h1*h3*(x^2*a^2*c^2*b)
              - h2*h3*(x^2*b^2*c^2*a)
             +h1*(x^2*a^2*b*c)
             +h2*(x^2*b^2*a*c)
             +h3*(x^2*c^2*a*b)
              - (x^2*a*b*c)):=fun _ _ _ _ _ _ _ _ _ _=>by ring
        have h1':φ1 N (E N)*φ1 N (z155 N)=H1:=(map_mul (φ1 N) _ _).symm
        have h2':φ2 N (E N)*φ2 N (z155 N)=H2:=(map_mul (φ2 N) _ _).symm
        have h3':φ3 N (E N)*φ3 N (z155 N)=H3:=(map_mul (φ3 N) _ _).symm
        rw [h1',h2',h3']
        exact alg (C3 N (xVar u)) (t1 N) (t2 N) (t3 N) H1 H2 H3 (q1 u) (q2 u) (q3 u)
      . simp only [if_neg huv,map_zero,sub_zero,add_zero,map_mul]
        have h1':φ1 N (E N)*φ1 N (z155 N)=H1:=(map_mul (φ1 N) _ _).symm
        have h2':φ2 N (E N)*φ2 N (z155 N)=H2:=(map_mul (φ2 N) _ _).symm
        have h3':φ3 N (E N)*φ3 N (z155 N)=H3:=(map_mul (φ3 N) _ _).symm
        rw [h1',h2',h3']
        have alg:∀ {A:Type} [CommRing A] (xu xv t1 t2 t3 h1 h2 h3 a1 a2 a3 b1 b2 b3:A),
            xu*xv*(t1*h1*a1*b1)*(t2*h2*a2*b2)*(t3*h3*a3*b3) =
            t1*t2*t3*h1*h2*h3*((xu*a1*a2*a3)*(xv*b1*b2*b3)) :=
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _=>by ring
        exact alg (C3 N (xVar u)) (C3 N (xVar v)) (t1 N) (t2 N) (t3 N) H1 H2 H3
          (q1 u) (q2 u) (q3 u) (q1 v) (q2 v) (q3 v)
    rw [z137]
    simp_rw [hpt,fSA,Finset.sum_ite_eq,if_pos (Finset.mem_univ _),
     <-fMS,<-fSM,fSS,fSA,
      fSS,<-fMS]
    have alg:∀ {A:Type} [CommRing A] (p h1 h2 h3 s u12 u13 u23 u1 u2 u3 u0:A),
        p*h1*h2*h3*(s*s) +
        p*(-h1*h2*u12-h1*h3*u13-h2*h3*u23+h1*u1+h2*u2+h3*u3-u0) =
        p*(h1*h2*h3*s^2-h1*h2*u12-h1*h3*u13-h2*h3*u23 +
          h1*u1+h2*u2+h3*u3-u0):=fun _ _ _ _ _ _ _ _ _ _ _ _=>by ring
    exact alg (t1 N*t2 N*t3 N) H1 H2 H3 S0 U1_12 U1_13 U1_23 U2_1 U2_2 U2_3 U3
  have hfac1:∀ u:Fin N,(1+C3 N (xVar u)*t1 N)*q1 u=1:=fun u=>by
    have:=congrArg (φ1 N) (z45 u);simpa [map_mul,map_add,map_one,φ1_C] using this
  have hfac2:∀ u:Fin N,(1+C3 N (xVar u)*t2 N)*q2 u=1:=fun u=>by
    have:=congrArg (φ2 N) (z45 u);simpa [map_mul,map_add,map_one,φ2_C] using this
  have hfac3:∀ u:Fin N,(1+C3 N (xVar u)*t3 N)*q3 u=1:=fun u=>by
    have:=congrArg (φ3 N) (z45 u);simpa [map_mul,map_add,map_one,φ3_C] using this
  have hL1:(∑ u:Fin N,C3 N (xVar u)*q1 u)=φ1 N (z156 N):=by
    rw [z156,map_sum];refine fSC rfl fun u _=>by rw [map_mul,φ1_C]
  have hL2:(∑ u:Fin N,C3 N (xVar u)*q2 u)=φ2 N (z156 N):=by
    rw [z156,map_sum];refine fSC rfl fun u _=>by rw [map_mul,φ2_C]
  have hL3:(∑ u:Fin N,C3 N (xVar u)*q3 u)=φ3 N (z156 N):=by
    rw [z156,map_sum];refine fSC rfl fun u _=>by rw [map_mul,φ3_C]
  have hEL1:φ1 N (E N)*φ1 N (z156 N)=φ1 N (E' N):=by rw [← map_mul,z124]
  have hEL2:φ2 N (E N)*φ2 N (z156 N)=φ2 N (E' N):=by rw [← map_mul,z124]
  have hEL3:φ3 N (E N)*φ3 N (z156 N)=φ3 N (E' N):=by rw [← map_mul,z124]
  have hDH1:φ1 N (D N)*H1=φ1 N (E N):=by
    dsimp only [H1];rw [← map_mul];congr 1
    rw [mul_left_comm,z129,mul_one]
  have hDH2:φ2 N (D N)*H2=φ2 N (E N):=by
    dsimp only [H2];rw [← map_mul];congr 1
    rw [mul_left_comm,z129,mul_one]
  have hDH3:φ3 N (D N)*H3=φ3 N (E N):=by
    dsimp only [H3];rw [← map_mul];congr 1
    rw [mul_left_comm,z129,mul_one]
  have hS0:φ1 N (E N)*φ2 N (E N)*φ3 N (E N)*V3 N*S0 =
      t1 N^2*(t2 N-t3 N)*φ1 N (E' N)*φ2 N (E N)*φ3 N (E N)
      - t2 N^2*(t1 N-t3 N)*φ1 N (E N)*φ2 N (E' N)*φ3 N (E N)
     +t3 N^2*(t1 N-t2 N)*φ1 N (E N)*φ2 N (E N)*φ3 N (E' N):=by
    have hVS0:V3 N*S0 =
        t1 N^2*(t2 N-t3 N)*φ1 N (z156 N)
        - t2 N^2*(t1 N-t3 N)*φ2 N (z156 N)
       +t3 N^2*(t1 N-t2 N)*φ3 N (z156 N):=by
      rw [V3,fMS]
      simp_rw [z126 (hfac1 _) (hfac2 _) (hfac3 _),fSA,
        fSS,<-fMS,hL1,hL2,hL3]
    have alg:∀ {A:Type} [CommRing A] (s1 s2 s3 e1 e2 e3 ep1 ep2 ep3 l1 l2 l3 v s:A),
        v*s=s1^2*(s2-s3)*l1-s2^2*(s1-s3)*l2+s3^2*(s1-s2)*l3 →
        e1*l1=ep1->e2*l2=ep2->e3*l3=ep3 →
        e1*e2*e3*v*s=s1^2*(s2-s3)*ep1*e2*e3 -
          s2^2*(s1-s3)*e1*ep2*e3+s3^2*(s1-s2)*e1*e2*ep3 :=
      fun s1 s2 s3 e1 e2 e3 ep1 ep2 ep3 l1 l2 l3 v s h1 h2 h3 h4=>by
        linear_combination e1*e2*e3*h1+s1^2*(s2-s3)*e2*e3*h2
          - s2^2*(s1-s3)*e1*e3*h3+s3^2*(s1-s2)*e1*e2*h4
    exact alg (t1 N) (t2 N) (t3 N) (φ1 N (E N)) (φ2 N (E N)) (φ3 N (E N))
      (φ1 N (E' N)) (φ2 N (E' N)) (φ3 N (E' N))
      (φ1 N (z156 N)) (φ2 N (z156 N)) (φ3 N (z156 N)) (V3 N) S0 hVS0 hEL1 hEL2 hEL3
  have hU3:φ1 N (E N)*φ2 N (E N)*φ3 N (E N)*V3 N*U3 =
      -t1 N*(t2 N-t3 N)*φ1 N (E' N)*φ2 N (E N)*φ3 N (E N)
     +t2 N*(t1 N-t3 N)*φ1 N (E N)*φ2 N (E' N)*φ3 N (E N)
      - t3 N*(t1 N-t2 N)*φ1 N (E N)*φ2 N (E N)*φ3 N (E' N):=by
    have hVU3:V3 N*U3 =
        -t1 N*(t2 N-t3 N)*φ1 N (z156 N)
       +t2 N*(t1 N-t3 N)*φ2 N (z156 N)
        - t3 N*(t1 N-t2 N)*φ3 N (z156 N):=by
      rw [V3,fMS]
      have hpt:∀ u:Fin N,
          (t1 N-t2 N)*(t1 N-t3 N)*(t2 N-t3 N) *
            (C3 N (xVar u^2)*q1 u*q2 u*q3 u) =
          -t1 N*(t2 N-t3 N)*(C3 N (xVar u)*q1 u)
         +t2 N*(t1 N-t3 N)*(C3 N (xVar u)*q2 u)
          - t3 N*(t1 N-t2 N)*(C3 N (xVar u)*q3 u):=fun u=>by
        rw [map_pow];exact z132 (hfac1 u) (hfac2 u) (hfac3 u)
      simp_rw [hpt,fSS,fSA,<-fMS,hL1,hL2,hL3]
    have alg:∀ {A:Type} [CommRing A] (s1 s2 s3 e1 e2 e3 ep1 ep2 ep3 l1 l2 l3 v u:A),
        v*u=-s1*(s2-s3)*l1+s2*(s1-s3)*l2-s3*(s1-s2)*l3 →
        e1*l1=ep1->e2*l2=ep2->e3*l3=ep3 →
        e1*e2*e3*v*u=-s1*(s2-s3)*ep1*e2*e3 +
          s2*(s1-s3)*e1*ep2*e3-s3*(s1-s2)*e1*e2*ep3 :=
      fun s1 s2 s3 e1 e2 e3 ep1 ep2 ep3 l1 l2 l3 v u h1 h2 h3 h4=>by
        linear_combination e1*e2*e3*h1-s1*(s2-s3)*e2*e3*h2
         +s2*(s1-s3)*e1*e3*h3-s3*(s1-s2)*e1*e2*h4
    exact alg (t1 N) (t2 N) (t3 N) (φ1 N (E N)) (φ2 N (E N)) (φ3 N (E N))
      (φ1 N (E' N)) (φ2 N (E' N)) (φ3 N (E' N))
      (φ1 N (z156 N)) (φ2 N (z156 N)) (φ3 N (z156 N)) (V3 N) U3 hVU3 hEL1 hEL2 hEL3
  rw [hLHS_exp,z151]
  exact z31 (t1 N) (t2 N) (t3 N)
    (φ1 N (E N)) (φ2 N (E N)) (φ3 N (E N))
    (φ1 N (E' N)) (φ2 N (E' N)) (φ3 N (E' N))
    (φ1 N (E'' N)) (φ2 N (E'' N)) (φ3 N (E'' N))
    (φ1 N (D N)) (φ2 N (D N)) (φ3 N (D N))
    H1 H2 H3 S0 U1_12 U1_13 U1_23 U2_1 U2_2 U2_3 U3
    (by simp [D]) (by simp [D]) (by simp [D])
    hDH1 hDH2 hDH3 hS0 hU3
    (z100 (φ1 N) (φ2 N) (φ3 N) φ1_C φ2_C φ3_C)
    (z100 (φ1 N) (φ3 N) (φ2 N) φ1_C φ3_C φ2_C)
    (z100 (φ2 N) (φ3 N) (φ1 N) φ2_C φ3_C φ1_C)
    (z94 (φ1 N) (φ2 N) (φ3 N) φ1_C φ2_C φ3_C)
    (z94 (φ2 N) (φ1 N) (φ3 N) φ2_C φ1_C φ3_C)
    (z94 (φ3 N) (φ1 N) (φ2 N) φ3_C φ1_C φ2_C)
def z118:ℕ->Finset (List ℕ)
  | 0=>{[]}
  | n+1=>(fRg (n+1)).biUnion fun u=>(z118 (n-u)).image ((u+1) :: ·)
lemma z73 (n:ℕ) (p:List ℕ) :
    p ∈ z118 n<->p.sum=n∧∀ x ∈ p,1<=x:=by
  revert p
  refine Nat.strongRecOn (motive:=fun n=>∀ p,p ∈ z118 n<->p.sum=n∧∀ x ∈ p,1<=x)
    n (fun n ih p=>?_)
  match n with
  | 0 =>
    simp only [z118,Finset.mem_singleton]
    cases p with
    | nil=>simp
    | cons u r =>
      simp only [reduceCtorEq,List.sum_cons,List.mem_cons,forall_eq_or_imp,false_iff,not_and]
      intro hsum hu
      omega
  | m+1 =>
    rw [z118,Finset.mem_biUnion]
    constructor
    . rintro ⟨u,hu,hp⟩
      rw [Finset.mem_image] at hp
      rcases hp with ⟨r,hr,rfl⟩
      have hrec:=(ih (m-u) (by omega) r).mp hr
      rw [fMR] at hu
      refine ⟨by simp [hrec.1];omega,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      . omega
      . exact hrec.2 x hx'
    . rintro ⟨hsum,hge⟩
      cases p with
      | nil=>simp at hsum
      | cons g r =>
        have hg:1<=g:=hge g (List.mem_cons_self ..)
        simp only [List.sum_cons] at hsum
        refine ⟨g-1,fMR.mpr (by omega),Finset.mem_image.mpr ⟨r,?_,?_⟩⟩
        . exact (ih (m-(g-1)) (by omega) r).mpr
            ⟨by omega,fun x hx=>hge x (List.mem_cons_of_mem g hx)⟩
        . congr 1;omega
lemma z25 (n:ℕ) {M:Type*} [AddCommMonoid M] (f:List ℕ->M) :
    (∑ p ∈ z118 (n+1),f p) =
      ∑ u ∈ fRg (n+1),∑ r ∈ z118 (n-u),f ((u+1) :: r):=by
  rw [z118,Finset.sum_biUnion]
  . refine fSC rfl fun u _=>?_
    rw [Finset.sum_image]
    intro r₁ _ r₂ _ h
    exact (List.cons.inj h).2
  . intro u₁ _ u₂ _ hne s h1 h2 w hw
    rcases Finset.mem_image.mp (h1 hw) with ⟨r₁,_,hr₁⟩
    rcases Finset.mem_image.mp (h2 hw) with ⟨r₂,_,hr₂⟩
    have hcons:(u₁+1) :: r₁=(u₂+1) :: r₂:=hr₁.trans hr₂.symm
    have heq:=(List.cons.inj hcons).1
    omega
lemma z0 (N n:ℕ) (g:List ℕ->ℚ) :
    (∑ l:Nat.Partition n,(∑ p ∈ l.parts.toList.permutations.toFinset,g p) • eProd N l) =
      ∑ p ∈ z118 n,g p • (p.map (e N)).prod:=by
  have hterm:∀ l:Nat.Partition n,
      (∑ p ∈ l.parts.toList.permutations.toFinset,g p) • eProd N l =
        ∑ p ∈ l.parts.toList.permutations.toFinset,g p • (p.map (e N)).prod:=by
    intro l
    rw [Finset.sum_smul]
    refine fSC rfl fun p hp=>?_
    rw [List.mem_toFinset,List.mem_permutations] at hp
    have hcoe:(p:Multiset ℕ)=l.parts:=by
      rw [Multiset.coe_eq_coe.mpr hp,Multiset.coe_toList]
    have he:eProd N l=(p.map (e N)).prod:=by
      rw [eProd,<-hcoe,Multiset.map_coe,Multiset.prod_coe]
    rw [he]
  simp_rw [hterm]
  rw [← Finset.sum_sigma (s:=(Finset.univ:Finset (Nat.Partition n)))
    (t:=fun l=>l.parts.toList.permutations.toFinset)
    (f:=fun x:(Σ _:Nat.Partition n,List ℕ)=>g x.2 • (x.2.map (e N)).prod)]
  let partOf:∀ (p:List ℕ),p ∈ z118 n->Nat.Partition n:=fun p hp =>
    { parts:=(p:Multiset ℕ)
      parts_pos:=fun hi=>by
        have hmem:_ ∈ p:=Multiset.mem_coe.mp hi
        have:=((z73 n p).mp hp).2 _ hmem
        omega
      parts_sum:=by
        rw [Multiset.sum_coe]
        exact ((z73 n p).mp hp).1 }
  let dummy:Nat.Partition n :=
    { parts:=Multiset.replicate n 1
      parts_pos:=fun hi=>by rw [Multiset.eq_of_mem_replicate hi];omega
      parts_sum:=by simp }
  refine Finset.sum_nbij'
    (fun x:(Σ _:Nat.Partition n,List ℕ)=>x.2)
    (fun p=>if hp:p ∈ z118 n then ⟨partOf p hp,p⟩ else ⟨dummy,[]⟩)
    ?_ ?_ ?_ ?_ (fun _ _=>rfl)
  . rintro ⟨l,p⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_univ,true_and,List.mem_toFinset,
      List.mem_permutations] at hx
    have hcoe:(p:Multiset ℕ)=l.parts:=by
      rw [Multiset.coe_eq_coe.mpr hx,Multiset.coe_toList]
    refine (z73 n p).mpr ⟨?_,?_⟩
    . rw [← Multiset.sum_coe,hcoe,l.parts_sum]
    . intro x hx'
      have hx'':x ∈ l.parts:=hcoe ▸ Multiset.mem_coe.mpr hx'
      have:=l.parts_pos hx''
      omega
  . intro p hp
    rw [dif_pos hp]
    simp only [Finset.mem_sigma,Finset.mem_univ,true_and,List.mem_toFinset,
      List.mem_permutations]
    exact Multiset.coe_eq_coe.mp (Multiset.coe_toList (p:Multiset ℕ)).symm
  . rintro ⟨l,p⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_univ,true_and,List.mem_toFinset,
      List.mem_permutations] at hx
    have hcoe:(p:Multiset ℕ)=l.parts:=by
      rw [Multiset.coe_eq_coe.mpr hx,Multiset.coe_toList]
    have hp:p ∈ z118 n:=(z73 n p).mpr
      ⟨by rw [← Multiset.sum_coe,hcoe,l.parts_sum],
       fun x hx'=>by have:=l.parts_pos (hcoe ▸ Multiset.mem_coe.mpr hx');omega⟩
    rw [dif_pos hp]
    refine Sigma.ext ?_ (heq_of_eq rfl)
    ext1
    exact hcoe
  . intro p hp
    rw [dif_pos hp]
lemma z4 (m:ℕ) {M:Type*} [AddCommMonoid M]
    (f:List ℕ->M) (h1:∀ w,1 ∈ w->f w=0) :
    (∑ w ∈ z118 m,f w)=∑ w ∈ z140 m,f w:=by
  symm
  refine Finset.sum_subset ?_ ?_
  . intro w hw
    have ⟨hsum,hge⟩:=(z95 m w).mp hw
    exact (z73 m w).mpr ⟨hsum,fun x hx=>by have:=hge x hx;omega⟩
  . intro w hw hnot
    have ⟨hsum,hge⟩:=(z73 m w).mp hw
    by_contra hne
    have hall2:∀ x ∈ w,2<=x:=by
      intro x hx
      have hx1:1<=x:=hge x hx
      by_cases hxEq:x=1
      . subst hxEq;exact absurd (h1 w hx) hne
      . omega
    exact hnot ((z95 m w).mpr ⟨hsum,hall2⟩)
def wtE (N:ℕ) (p:List ℕ):R N :=
 chwWeight p • (p.map (e N)).prod
lemma z130 (N:ℕ):wtE N []=0:=by
 simp [wtE,chwWeight]
lemma z119 (N g:ℕ) (w:List ℕ) :
  wtE N (g :: w)=((g:ℚ) • e N g)*z143 N w:=by
 have hmap:∀ l:List ℕ,
   (l.map (fun i=>((i:ℚ)-1)))=l.map (fun i:ℕ=>((i:ℚ)-1)):=by
  intro l
  induction l with
  | nil=>rfl
  | cons a r ih =>
   change ((a:ℚ)-1) :: (r.map (fun i=>((i:ℚ)-1))) =
    ((a:ℚ)-1) :: r.map (fun i:ℕ=>((i:ℚ)-1))
   rw [ih]
 rw [wtE,chwWeight,List.headD_cons,List.drop_succ_cons,List.drop_zero,hmap w,z143,
  List.map_cons,List.prod_cons,smul_mul_smul_comm]
lemma z42 (g:ℕ) (hg:1<=g) (w:List ℕ) :
  F_comp (g :: w) 1=(g:ℚ)-1:=by
 rw [F_comp,List.length_cons,Finset.sum_range_succ']
 have htail :
   (∑ r ∈ fRg w.length,∑ j ∈ fRg ((g :: w)[r+1]?.getD 0),
    if ((g :: w).take (r+1)).sum+j+1<=1 then
     (((g :: w)[r+1]?.getD 0-(j+1):ℕ):ℚ)
    else 0)=0:=by
  refine fSZ fun r _=>fSZ fun j _=>?_
  rw [List.take_succ_cons,List.sum_cons,if_neg (by omega)]
 rw [htail,zero_add]
 simp only [List.getElem?_cons_zero,Option.getD_some,List.take_zero,List.sum_nil,zero_add]
 have hg':g=(g-1)+1:=by omega
 conv_lhs=>rw [hg']
 rw [Finset.sum_range_succ']
 have hrest :
   (∑ j ∈ fRg (g-1),
    if j+1+1<=1 then (((g-1+1-(j+1+1):ℕ)):ℚ) else 0)=0 :=
  fSZ fun j _=>if_neg (by omega)
 rw [hrest,zero_add,if_pos (by omega)]
 have hsub:g-1+1-(0+1)=g-1:=by omega
 rw [hsub,Nat.cast_sub hg]
 push_cast
 ring
lemma z29 (N n:ℕ) :
    PowerSeries.coeff n (T N^2*E'' N*z155 N) =
      ∑ p ∈ z118 n,F_comp p 1 • wtE N p:=by
  rw [pCA]
  cases n with
  | zero =>
    simp [z118,z130,z49]
  | succ m =>
    rw [z25]
    have hinner:∀ u ∈ fRg (m+1),
        (∑ r ∈ z118 (m-u),F_comp ((u+1) :: r) 1 • wtE N ((u+1) :: r)) =
        ((((u+1:ℕ):ℚ)*(((u+1:ℕ):ℚ)-1)) • e N (u+1)) *
          ∑ r ∈ z140 (m-u),z143 N r:=by
      intro u _
      rw [z4 (m-u) _ (fun r hr=>by
        rw [z119,z5 hr,mul_zero,smul_zero])]
      rw [fMS]
      refine fSC rfl fun r _=>?_
      rw [z42 (u+1) (by omega),z119,<-smul_mul_assoc,smul_smul,
        mul_comm (((u+1:ℕ):ℚ)-1)]
    rw [fSC rfl hinner]
    have hflt :
        (∑ x ∈ antidiagonal (m+1),
            PowerSeries.coeff x.1 (T N^2*E'' N)*PowerSeries.coeff x.2 (z155 N)) =
        ∑ x ∈ (antidiagonal (m+1)).filter (fun x=>1<=x.1),
          PowerSeries.coeff x.1 (T N^2*E'' N)*PowerSeries.coeff x.2 (z155 N):=by
      rw [← Finset.sum_filter_add_sum_filter_not
        (antidiagonal (m+1)) (fun x=>1<=x.1)]
      have h0 :
          (∑ x ∈ (antidiagonal (m+1)).filter (fun x=>¬ 1<=x.1),
            PowerSeries.coeff x.1 (T N^2*E'' N)*PowerSeries.coeff x.2 (z155 N))=0:=by
        refine fSZ fun x hx=>?_
        have hx0:x.1=0:=by have:=(fMF.mp hx).2;omega
        rw [hx0,z49,zero_mul]
      rw [h0,add_zero]
    rw [hflt]
    refine Finset.sum_nbij'
      (fun x:ℕ × ℕ=>x.1-1)
      (fun u:ℕ=>(u+1,m-u))
      ?_ ?_ ?_ ?_ ?_
    . intro x hx
      simp only [fMF,mem_antidiagonal] at hx
      exact fMR.mpr (by omega)
    . intro u hu
      rw [fMR] at hu
      simp only [fMF,mem_antidiagonal]
      omega
    . intro x hx
      simp only [fMF,mem_antidiagonal] at hx
      exact Prod.ext (by omega) (by omega)
    . intro u _
      simp
    . intro x hx
      simp only [fMF,mem_antidiagonal] at hx
      have hx1:x.1=(x.1-1)+1:=by omega
      have hx2:x.2=m-(x.1-1):=by omega
      rw [hx1,hx2,z155,pCM]
      congr 1
      cases h:x.1-1 with
      | zero =>
        rw [z49]
        norm_num
      | succ k =>
        rw [z49]
        dsimp only
        rw [z109]
        have hsub:k+1+1-1+1=k+2:=by omega
        rw [hsub]
        congr 1
        push_cast
        ring
lemma z28 (m:ℕ) {M:Type*} [AddCommMonoid M]
    (F:List ℕ->ℕ->List ℕ->M) :
    (∑ w ∈ z140 m,∑ r ∈ fRg w.length,
        F (w.take r) (w[r]?.getD 0) (w.drop (r+1))) =
      ∑ a ∈ antidiagonal m,
        ∑ b ∈ antidiagonal a.2,
          if 2<=b.1 then ∑ w1 ∈ z140 a.1,∑ w2 ∈ z140 b.2,F w1 b.1 w2 else 0:=by
  revert F
  refine Nat.strongRecOn (motive:=fun m=>∀ F:List ℕ->ℕ->List ℕ->M,
    (∑ w ∈ z140 m,∑ r ∈ fRg w.length,
        F (w.take r) (w[r]?.getD 0) (w.drop (r+1))) =
      ∑ a ∈ antidiagonal m,
        ∑ b ∈ antidiagonal a.2,
          if 2<=b.1 then ∑ w1 ∈ z140 a.1,∑ w2 ∈ z140 b.2,F w1 b.1 w2 else 0)
    m (fun m ih F=>?_)
  match m with
  | 0 =>
    simp [z140]
  | 1 =>
    have h1:antidiagonal (1:ℕ)={(0,1),(1,0)}:=by decide
    simp [z140,h1]
  | k+2 =>
    rw [z17]
    have hsplit_head:∀ u ∈ fRg (k+1),
        (∑ r ∈ z140 (k-u),∑ idx ∈ fRg ((u+2) :: r).length,
          F (((u+2) :: r).take idx) (((u+2) :: r)[idx]?.getD 0) (((u+2) :: r).drop (idx+1))) =
        (∑ r ∈ z140 (k-u),F [] (u+2) r) +
        (∑ r ∈ z140 (k-u),∑ idx ∈ fRg r.length,
          F ((u+2) :: r.take idx) (r[idx]?.getD 0) (r.drop (idx+1))):=by
      intro u _
      rw [← fSA]
      refine fSC rfl fun r _=>?_
      rw [List.length_cons,Finset.sum_range_succ',add_comm]
      simp
    rw [fSC rfl hsplit_head,fSA]
    have hfirst :
        (∑ u ∈ fRg (k+1),∑ r ∈ z140 (k-u),F [] (u+2) r) =
        ∑ b ∈ antidiagonal (k+2),
          if 2<=b.1 then ∑ w1 ∈ z140 0,∑ w2 ∈ z140 b.2,F w1 b.1 w2 else 0:=by
      simp only [z140,Finset.sum_singleton]
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_nbij' (fun b:ℕ × ℕ=>b.1-2) (fun u:ℕ=>(u+2,k-u))
        ?_ ?_ ?_ ?_ ?_
      . intro b hb
        simp only [fMF,mem_antidiagonal] at hb
        exact fMR.mpr (by omega)
      . intro u hu
        rw [fMR] at hu
        simp only [fMF,mem_antidiagonal]
        omega
      . intro b hb
        simp only [fMF,mem_antidiagonal] at hb
        exact Prod.ext (by omega) (by omega)
      . intro u _;simp
      . intro b hb
        simp only [fMF,mem_antidiagonal] at hb
        have hb1:b.1=b.1-2+2:=by omega
        have hb2:b.2=k-(b.1-2):=by omega
        rw [hb1,hb2]
        simp only [Nat.add_sub_cancel]
    have hrec:∀ u ∈ fRg (k+1),
        (∑ r ∈ z140 (k-u),∑ idx ∈ fRg r.length,
          F ((u+2) :: r.take idx) (r[idx]?.getD 0) (r.drop (idx+1))) =
        ∑ a ∈ antidiagonal (k-u),
          ∑ b ∈ antidiagonal a.2,
            if 2<=b.1 then ∑ w1 ∈ z140 a.1,∑ w2 ∈ z140 b.2,F ((u+2) :: w1) b.1 w2 else 0 :=
      fun u _=>ih (k-u) (by omega) (fun w1 g w2=>F ((u+2) :: w1) g w2)
    rw [hfirst,fSC rfl hrec]
    conv_rhs=>rw [← Finset.sum_filter_add_sum_filter_not
      (antidiagonal (k+2)) (fun a=>a.1=0)]
    have ha0 :
        (∑ a ∈ (antidiagonal (k+2)).filter (fun a=>a.1=0),
          ∑ b ∈ antidiagonal a.2,
            if 2<=b.1 then ∑ w1 ∈ z140 a.1,∑ w2 ∈ z140 b.2,F w1 b.1 w2 else 0) =
        ∑ b ∈ antidiagonal (k+2),
          if 2<=b.1 then ∑ w1 ∈ z140 0,∑ w2 ∈ z140 b.2,F w1 b.1 w2 else 0:=by
      have hf:(antidiagonal (k+2)).filter (fun a=>a.1=0)={(0,k+2)}:=by
        ext x
        simp only [fMF,mem_antidiagonal,Finset.mem_singleton,
          Prod.ext_iff]
        omega
      rw [hf,Finset.sum_singleton]
    rw [ha0]
    congr 1
    have hge2 :
        (∑ a ∈ (antidiagonal (k+2)).filter (fun a=>¬ a.1=0),
          ∑ b ∈ antidiagonal a.2,
            if 2<=b.1 then ∑ w1 ∈ z140 a.1,∑ w2 ∈ z140 b.2,F w1 b.1 w2 else 0) =
        ∑ a ∈ (antidiagonal (k+2)).filter (fun a=>2<=a.1),
          ∑ b ∈ antidiagonal a.2,
            if 2<=b.1 then ∑ w1 ∈ z140 a.1,∑ w2 ∈ z140 b.2,F w1 b.1 w2 else 0:=by
      symm
      refine Finset.sum_subset ?_ ?_
      . intro a ha
        simp only [fMF] at ha ⊢
        exact ⟨ha.1,by omega⟩
      . intro a ha hnot
        simp only [fMF] at ha hnot
        have hlt2:¬ 2<=a.1:=fun h2=>hnot ⟨ha.1,h2⟩
        have ha1:a.1=1:=by omega
        rw [ha1]
        refine fSZ fun b _=>?_
        split_ifs <;> simp [z140]
    rw [hge2]
    have hexp:∀ a ∈ (antidiagonal (k+2)).filter (fun a=>2<=a.1),
        (∑ b ∈ antidiagonal a.2,
          if 2<=b.1 then ∑ w1 ∈ z140 a.1,∑ w2 ∈ z140 b.2,F w1 b.1 w2 else 0) =
        ∑ u ∈ fRg (a.1-1),
          ∑ b ∈ antidiagonal a.2,
            if 2<=b.1 then ∑ w1 ∈ z140 (a.1-2-u),∑ w2 ∈ z140 b.2,F ((u+2) :: w1) b.1 w2
            else 0:=by
      intro a ha
      have ha2:2<=a.1:=(fMF.mp ha).2
      have haeq:a.1=(a.1-2)+2:=by omega
      have hsub:a.1-1=(a.1-2)+1:=by omega
      rw [hsub,Finset.sum_comm]
      refine fSC rfl fun b _=>?_
      split_ifs
      . conv_lhs=>rw [haeq]
        rw [z17]
      . simp
    rw [fSC rfl hexp]
    conv_lhs=>rw [Finset.sum_sigma']
    conv_rhs=>rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x:(Σ _:ℕ,ℕ × ℕ)=>(⟨(x.1+2+x.2.1,x.2.2),x.1⟩:Σ _:ℕ × ℕ,ℕ))
      (fun y:(Σ _:ℕ × ℕ,ℕ)=>(⟨y.2,(y.1.1-2-y.2,y.1.2)⟩:Σ _:ℕ,ℕ × ℕ))
      ?_ ?_ ?_ ?_ ?_
    . rintro ⟨u,a1,a2⟩ hx
      simp only [Finset.mem_sigma,fMR,mem_antidiagonal,
        fMF] at hx ⊢
      omega
    . rintro ⟨⟨a1,a2⟩,u⟩ hy
      simp only [Finset.mem_sigma,fMF,mem_antidiagonal,
        fMR] at hy ⊢
      omega
    . rintro ⟨u,a1,a2⟩ hx
      simp only [Finset.mem_sigma,fMR,mem_antidiagonal] at hx
      refine Sigma.ext rfl (heq_of_eq (Prod.ext (by dsimp only;omega) rfl))
    . rintro ⟨⟨a1,a2⟩,u⟩ hy
      simp only [Finset.mem_sigma,fMF,mem_antidiagonal,
        fMR] at hy
      refine Sigma.ext (Prod.ext (by dsimp only;omega) rfl) (heq_of_eq rfl)
    . rintro ⟨u,a1,a2⟩ hx
      simp only [Finset.mem_sigma,fMR,mem_antidiagonal] at hx
      dsimp only
      have heq:u+2+a1-2-u=a1:=by omega
      simp only [heq]
def z153 (N:ℕ):PS1 N →+* PS2 N :=
 PowerSeries.map (PowerSeries.C:R N →+* PS1 N)
def z158 (N:ℕ):PS1 N →+* PS2 N :=
 PowerSeries.C
abbrev u2 (N:ℕ):PS2 N:=z153 N (T N)
abbrev v2 (N:ℕ):PS2 N:=z158 N (T N)
lemma z149 {N:ℕ}:u2 N=PowerSeries.X:=by
 simp [u2,z153,T]
lemma z76 {N:ℕ} (p q:ℕ) (f:PS1 N) :
  PowerSeries.coeff q (PowerSeries.coeff p (z153 N f)) =
   if q=0 then PowerSeries.coeff p f else 0:=by
 simp [z153,PowerSeries.coeff_map,pCC]
lemma z81 {N:ℕ} (p q:ℕ) (f:PS1 N) :
  PowerSeries.coeff q (PowerSeries.coeff p (z158 N f)) =
   if p=0 then PowerSeries.coeff q f else 0:=by
 by_cases hp:p=0 <;> simp [z158,pCC,hp]
lemma z35 {N:ℕ} (p q:ℕ) (F:PS2 N) (g:PS1 N) :
  PowerSeries.coeff q (PowerSeries.coeff p (F*z158 N g)) =
   ∑ s ∈ antidiagonal q,
    PowerSeries.coeff s.1 (PowerSeries.coeff p F)*PowerSeries.coeff s.2 g:=by
 rw [z158,PowerSeries.coeff_mul_C,pCA]
lemma z40 {N:ℕ} (p q:ℕ) (f:PS1 N) (H:PS2 N) :
  PowerSeries.coeff q (PowerSeries.coeff p (z153 N f*H)) =
   ∑ r ∈ antidiagonal p,
    PowerSeries.coeff r.1 f*PowerSeries.coeff q (PowerSeries.coeff r.2 H):=by
 rw [pCA,map_sum]
 refine fSC rfl fun r _=>?_
 rw [z153,PowerSeries.coeff_map,PowerSeries.coeff_C_mul]
def z150 (N:ℕ):PS2 N :=
 PowerSeries.mk fun p=>PowerSeries.mk fun q =>
  if 2<=q then ((((p+q:ℕ):ℚ)*((q:ℚ)-1)) • e N (p+q)) else 0
def z159 (N:ℕ):PS2 N :=
 PowerSeries.mk fun p=>PowerSeries.mk fun q =>
  if 2<=q then (((((p+q:ℕ):ℚ)-1)*((q:ℚ)-1)) • e N (p+q)) else 0
def z148 (N:ℕ):PS2 N :=
 z150 N*z158 N (z155 N) +
  z153 N (T N*E' N*z155 N)*z159 N*z158 N (z155 N)
lemma z63 (N n:ℕ) :
    PowerSeries.coeff n (T N*E' N*z155 N) =
      match n with
      | 0=>0
      | m+1=>∑ u ∈ fRg (m+1),
          (((u+1:ℕ):ℚ) • e N (u+1))*∑ w ∈ z140 (m-u),z143 N w:=by
  rw [pCA]
  cases n with
  | zero =>
    simp [z77]
  | succ m =>
    dsimp only
    rw [← Finset.sum_filter_add_sum_filter_not
      (antidiagonal (m+1)) (fun x=>1<=x.1)]
    have h0 :
        (∑ x ∈ (antidiagonal (m+1)).filter (fun x=>¬ 1<=x.1),
          PowerSeries.coeff x.1 (T N*E' N)*PowerSeries.coeff x.2 (z155 N))=0:=by
      refine fSZ fun x hx=>?_
      have hx0:x.1=0:=by have:=(fMF.mp hx).2;omega
      rw [hx0,z77,zero_mul]
    rw [h0,add_zero]
    refine Finset.sum_nbij' (fun x:ℕ × ℕ=>x.1-1) (fun u:ℕ=>(u+1,m-u))
      ?_ ?_ ?_ ?_ ?_
    . intro x hx
      simp only [fMF,mem_antidiagonal] at hx
      exact fMR.mpr (by omega)
    . intro u hu
      rw [fMR] at hu
      simp only [fMF,mem_antidiagonal]
      omega
    . intro x hx
      simp only [fMF,mem_antidiagonal] at hx
      exact Prod.ext (by omega) (by omega)
    . intro u _;simp
    . intro x hx
      simp only [fMF,mem_antidiagonal] at hx
      have hx1:x.1=(x.1-1)+1:=by omega
      have hx2:x.2=m-(x.1-1):=by omega
      rw [hx1,hx2,z77]
      dsimp only
      rw [z123,z155,pCM]
      have hsub:x.1-1+1-1=x.1-1:=by omega
      rw [hsub]
      simp only [Nat.cast_add,Nat.cast_one]
lemma z80 (N p_idx q_idx:ℕ) :
    PowerSeries.coeff q_idx (PowerSeries.coeff p_idx (z148 N)) =
      ∑ p ∈ z118 (p_idx+q_idx),∑ r ∈ fRg p.length,
        ∑ j ∈ fRg (p[r]?.getD 0),
          if (p.take r).sum+j=p_idx then (((p[r]?.getD 0-(j+1):ℕ):ℚ) • wtE N p)
          else 0:=by
  rw [z148,map_add,map_add,z35,z35]
  cases htot:p_idx+q_idx with
  | zero =>
    have hp0:p_idx=0:=by omega
    have hq0:q_idx=0:=by omega
    subst hp0;subst hq0
    simp [z118,z150,z159]
  | succ m =>
    rw [z25]
    have hcomp2:∀ u ∈ fRg (m+1),
        (∑ w ∈ z118 (m-u),∑ r ∈ fRg ((u+1) :: w).length,
          ∑ j ∈ fRg (((u+1) :: w)[r]?.getD 0),
            if (((u+1) :: w).take r).sum+j=p_idx then
              (((((u+1) :: w)[r]?.getD 0-(j+1):ℕ):ℚ) • wtE N ((u+1) :: w))
            else 0) =
        (∑ w ∈ z140 (m-u),∑ j ∈ fRg (u+1),
          if j=p_idx then ((((u+1)-(j+1):ℕ):ℚ) • wtE N ((u+1) :: w)) else 0) +
        (∑ w ∈ z140 (m-u),∑ r ∈ fRg w.length,∑ j ∈ fRg (w[r]?.getD 0),
          if (u+1)+(w.take r).sum+j=p_idx then
            (((w[r]?.getD 0-(j+1):ℕ):ℚ) • wtE N ((u+1) :: w))
          else 0):=by
      intro u _
      rw [z4 (m-u) _ (fun w hw=>by
        refine fSZ fun r _=>fSZ fun j _=>?_
        split_ifs
        . rw [z119,z5 hw,mul_zero,smul_zero]
        . rfl)]
      rw [← fSA]
      refine fSC rfl fun w _=>?_
      rw [List.length_cons,Finset.sum_range_succ',add_comm]
      simp only [List.getElem?_cons_zero,Option.getD_some,List.take_zero,List.sum_nil,zero_add,
        List.getElem?_cons_succ,List.take_succ_cons,List.sum_cons]
      rfl
    rw [fSC rfl hcomp2,fSA]
    congr 1
    ·
      have hterm0:∀ u ∈ fRg (m+1),
          (∑ w ∈ z140 (m-u),∑ j ∈ fRg (u+1),
            if j=p_idx then ((((u+1)-(j+1):ℕ):ℚ) • wtE N ((u+1) :: w)) else 0) =
          if p_idx+2<=u+1 then
            ((((u+1:ℕ):ℚ)*(((u+1-p_idx:ℕ):ℚ)-1)) • e N (u+1)) *
              ∑ w ∈ z140 (m-u),z143 N w
          else 0:=by
        intro u _
        have hinner:∀ w ∈ z140 (m-u),
            (∑ j ∈ fRg (u+1),
              if j=p_idx then ((((u+1)-(j+1):ℕ):ℚ) • wtE N ((u+1) :: w)) else 0) =
            if p_idx+2<=u+1 then
              ((((u+1:ℕ):ℚ)*(((u+1-p_idx:ℕ):ℚ)-1)) • e N (u+1))*z143 N w
            else 0:=by
          intro w _
          rw [Finset.sum_ite_eq']
          by_cases hlt:p_idx < u+1
          . rw [if_pos (fMR.mpr hlt)]
            by_cases h2:p_idx+2<=u+1
            . rw [if_pos h2,z119,<-smul_mul_assoc,smul_smul]
              congr 2
              have hsub:u+1-(p_idx+1)=(u+1-p_idx)-1:=by omega
              rw [hsub,Nat.cast_sub (by omega)]
              push_cast
              ring
            . rw [if_neg h2]
              have h0:u+1-(p_idx+1)=0:=by omega
              simp [h0]
          . rw [if_neg (by simp;omega),if_neg (by omega)]
        rw [fSC rfl hinner]
        split_ifs
        . rw [← fMS]
        . simp
      rw [fSC rfl hterm0,<-Finset.sum_filter]
      rw [← Finset.sum_filter_add_sum_filter_not
        (antidiagonal q_idx) (fun s=>2<=s.1)]
      have hz :
          (∑ s ∈ (antidiagonal q_idx).filter (fun s=>¬ 2<=s.1),
            PowerSeries.coeff s.1 (PowerSeries.coeff p_idx (z150 N)) *
              PowerSeries.coeff s.2 (z155 N))=0:=by
        refine fSZ fun s hs=>?_
        simp only [z150,pCM,if_neg (fMF.mp hs).2,zero_mul]
      rw [hz,add_zero]
      refine Finset.sum_nbij' (fun s:ℕ × ℕ=>p_idx+s.1-1)
        (fun u:ℕ=>(u+1-p_idx,m-u)) ?_ ?_ ?_ ?_ ?_
      . intro s hs
        simp only [fMF,mem_antidiagonal,fMR] at hs ⊢
        omega
      . intro u hu
        simp only [fMF,fMR,mem_antidiagonal] at hu ⊢
        omega
      . intro s hs
        simp only [fMF,mem_antidiagonal] at hs
        exact Prod.ext (by omega) (by omega)
      . intro u hu
        simp only [fMF,fMR] at hu
        omega
      . intro s hs
        simp only [fMF,mem_antidiagonal] at hs
        have h1:p_idx+s.1-1+1=p_idx+s.1:=by omega
        have h2:p_idx+s.1-p_idx=s.1:=Nat.add_sub_cancel_left p_idx s.1
        have h3:m-(p_idx+s.1-1)=s.2:=by omega
        rw [h1,h2,h3,z150,pCM,pCM,if_pos hs.2,
          z155,pCM]
    ·
      have hsplit_u:∀ u ∈ fRg (m+1),
          (∑ w ∈ z140 (m-u),∑ r ∈ fRg w.length,∑ j ∈ fRg (w[r]?.getD 0),
            if (u+1)+(w.take r).sum+j=p_idx then
              (((w[r]?.getD 0-(j+1):ℕ):ℚ) • wtE N ((u+1) :: w))
            else 0) =
          ∑ a ∈ antidiagonal (m-u),
            ∑ b ∈ antidiagonal a.2,
              if 2<=b.1 then
                ∑ w1 ∈ z140 a.1,∑ w2 ∈ z140 b.2,
                  ∑ j ∈ fRg b.1,
                    if (u+1)+a.1+j=p_idx then
                      (((b.1-(j+1):ℕ):ℚ) •
                        ((((u+1:ℕ):ℚ) • e N (u+1))*z143 N w1 *
                          (((b.1:ℚ)-1) • e N b.1)*z143 N w2))
                    else 0
              else 0:=by
        intro u _
        have hrew:∀ w ∈ z140 (m-u),
            (∑ r ∈ fRg w.length,∑ j ∈ fRg (w[r]?.getD 0),
              if (u+1)+(w.take r).sum+j=p_idx then
                (((w[r]?.getD 0-(j+1):ℕ):ℚ) • wtE N ((u+1) :: w))
              else 0) =
            ∑ r ∈ fRg w.length,∑ j ∈ fRg (w[r]?.getD 0),
              if (u+1)+(w.take r).sum+j=p_idx then
                (((w[r]?.getD 0-(j+1):ℕ):ℚ) •
                  ((((u+1:ℕ):ℚ) • e N (u+1))*z143 N (w.take r) *
                    (((w[r]?.getD 0:ℚ)-1) • e N (w[r]?.getD 0))*z143 N (w.drop (r+1))))
              else 0:=by
          intro w _
          refine fSC rfl fun r hr=>fSC rfl fun j _=>?_
          rw [fMR] at hr
          have hdecomp:w=w.take r ++ (w[r]?.getD 0) :: w.drop (r+1):=by
            have hget:w[r]?.getD 0=w[r]:=by simp [hr]
            rw [hget]
            exact (List.take_append_drop r w).symm.trans (by rw [List.drop_eq_getElem_cons hr])
          have hwt:wtE N ((u+1) :: w) =
              (((u+1:ℕ):ℚ) • e N (u+1))*z143 N (w.take r) *
                (((w[r]?.getD 0:ℚ)-1) • e N (w[r]?.getD 0))*z143 N (w.drop (r+1)):=by
            conv_lhs=>rw [hdecomp]
            rw [z119,z58,z78]
            ring
          rw [hwt]
        rw [fSC rfl hrew,
          z28 (m-u) (fun w1 g w2 =>
            ∑ j ∈ fRg g,
              if (u+1)+w1.sum+j=p_idx then
                (((g-(j+1):ℕ):ℚ) •
                  ((((u+1:ℕ):ℚ) • e N (u+1))*z143 N w1 *
                    (((g:ℚ)-1) • e N g)*z143 N w2))
              else 0)]
        refine fSC rfl fun a _=>fSC rfl fun b _=>?_
        split_ifs
        . refine fSC rfl fun w1 hw1=>fSC rfl fun w2 _=>?_
          rw [((z95 a.1 w1).mp hw1).1]
        . rfl
      rw [fSC rfl hsplit_u]
      have hclean:∀ u ∈ fRg (m+1),
          (∑ a ∈ antidiagonal (m-u),
            ∑ b ∈ antidiagonal a.2,
              if 2<=b.1 then
                ∑ w1 ∈ z140 a.1,∑ w2 ∈ z140 b.2,
                  ∑ j ∈ fRg b.1,
                    if (u+1)+a.1+j=p_idx then
                      (((b.1-(j+1):ℕ):ℚ) •
                        ((((u+1:ℕ):ℚ) • e N (u+1))*z143 N w1 *
                          (((b.1:ℚ)-1) • e N b.1)*z143 N w2))
                    else 0
              else 0) =
          ∑ a ∈ antidiagonal (m-u),
            ∑ b ∈ antidiagonal a.2,
              if (u+1)+a.1<=p_idx∧p_idx+2<=(u+1)+a.1+b.1 then
                ((((u+1:ℕ):ℚ) • e N (u+1))*∑ w1 ∈ z140 a.1,z143 N w1) *
                  (((((b.1:ℚ)-1)*(((b.1-(p_idx-((u+1)+a.1)):ℕ):ℚ)-1)) • e N b.1) *
                    ∑ w2 ∈ z140 b.2,z143 N w2)
              else 0:=by
        intro u _
        refine fSC rfl fun a _=>fSC rfl fun b _=>?_
        have hinner:∀ w1 ∈ z140 a.1,∀ w2 ∈ z140 b.2,
            (∑ j ∈ fRg b.1,
              if (u+1)+a.1+j=p_idx then
                (((b.1-(j+1):ℕ):ℚ) •
                  ((((u+1:ℕ):ℚ) • e N (u+1))*z143 N w1 *
                    (((b.1:ℚ)-1) • e N b.1)*z143 N w2))
              else 0) =
            if (u+1)+a.1<=p_idx∧p_idx+2<=(u+1)+a.1+b.1 then
              ((((u+1:ℕ):ℚ) • e N (u+1))*z143 N w1) *
                (((((b.1:ℚ)-1)*(((b.1-(p_idx-((u+1)+a.1)):ℕ):ℚ)-1)) • e N b.1) *
                  z143 N w2)
            else 0:=by
          intro w1 _ w2 _
          by_cases hle:(u+1)+a.1<=p_idx
          . have hiff:∀ j:ℕ,((u+1)+a.1+j=p_idx)<->j=p_idx-((u+1)+a.1) :=
              fun j=>by omega
            simp_rw [hiff,Finset.sum_ite_eq']
            by_cases hlt:p_idx-((u+1)+a.1) < b.1
            . rw [if_pos (fMR.mpr hlt)]
              by_cases h2:p_idx+2<=(u+1)+a.1+b.1
              . rw [if_pos ⟨hle,h2⟩]
                have hsub:b.1-(p_idx-(u+1+a.1)+1)=(b.1-(p_idx-(u+1+a.1)))-1:=by omega
                rw [hsub,Nat.cast_sub (by omega),Nat.cast_one]
                have hsmul:∀ (c1 c2 c3:ℚ) (x1 x2 x3 x4:R N),
                    c1 • ((c2 • x1)*x2*(c3 • x3)*x4) =
                      ((c2 • x1)*x2)*(((c3*c1) • x3)*x4):=by
                  intro c1 c2 c3 x1 x2 x3 x4
                  rw [mul_assoc ((c2 • x1)*x2),<-mul_smul_comm,<-smul_mul_assoc,smul_smul,
                    mul_comm c1 c3]
                exact hsmul _ _ _ _ _ _ _
              . rw [if_neg (fun h=>h2 h.2)]
                have hz:b.1-(p_idx-(u+1+a.1)+1)=0:=by omega
                simp [hz]
            . rw [if_neg (by simp;omega),if_neg (by omega)]
          . rw [if_neg (fun h=>hle h.1)]
            refine fSZ fun j _=>if_neg (by omega)
        by_cases hb2:2<=b.1
        . rw [if_pos hb2]
          rw [fSC rfl fun w1 hw1=>fSC rfl fun w2 hw2=>hinner w1 hw1 w2 hw2]
          by_cases hcond:(u+1)+a.1<=p_idx∧p_idx+2<=(u+1)+a.1+b.1
          . simp_rw [if_pos hcond,<-fMS,<-fSM,<-fMS]
          . simp_rw [if_neg hcond,Finset.sum_const_zero]
        . rw [if_neg hb2,if_neg (by omega)]
      rw [fSC rfl hclean]
      simp_rw [z40,fSM]
      rw [Finset.sum_comm]
      have hLHS_r :
          (∑ r ∈ antidiagonal p_idx,
            ∑ s ∈ antidiagonal q_idx,
              PowerSeries.coeff r.1 (T N*E' N*z155 N) *
                PowerSeries.coeff s.1 (PowerSeries.coeff r.2 (z159 N)) *
                PowerSeries.coeff s.2 (z155 N)) =
          ∑ r ∈ (antidiagonal p_idx).filter (fun r=>1<=r.1),
            ∑ u ∈ fRg r.1,
              ∑ s ∈ (antidiagonal q_idx).filter (fun s=>2<=s.1),
                ((((u+1:ℕ):ℚ) • e N (u+1))*∑ w1 ∈ z140 (r.1-1-u),z143 N w1) *
                  ((((((r.2+s.1:ℕ):ℚ)-1)*((s.1:ℚ)-1)) • e N (r.2+s.1)) *
                    ∑ w2 ∈ z140 s.2,z143 N w2):=by
        rw [← Finset.sum_filter_add_sum_filter_not
          (antidiagonal p_idx) (fun r=>1<=r.1)]
        have hr0 :
            (∑ r ∈ (antidiagonal p_idx).filter (fun r=>¬ 1<=r.1),
              ∑ s ∈ antidiagonal q_idx,
                PowerSeries.coeff r.1 (T N*E' N*z155 N) *
                  PowerSeries.coeff s.1 (PowerSeries.coeff r.2 (z159 N)) *
                  PowerSeries.coeff s.2 (z155 N))=0:=by
          refine fSZ fun r hr=>fSZ fun s _=>?_
          have h0:r.1=0:=by have:=(fMF.mp hr).2;omega
          rw [h0,z63,zero_mul,zero_mul]
        rw [hr0,add_zero]
        refine fSC rfl fun r hr=>?_
        have hr1:1<=r.1:=(fMF.mp hr).2
        have hr1':r.1=(r.1-1)+1:=by omega
        rw [← Finset.sum_filter_add_sum_filter_not
          (antidiagonal q_idx) (fun s=>2<=s.1)]
        have hs0 :
            (∑ s ∈ (antidiagonal q_idx).filter (fun s=>¬ 2<=s.1),
              PowerSeries.coeff r.1 (T N*E' N*z155 N) *
                PowerSeries.coeff s.1 (PowerSeries.coeff r.2 (z159 N)) *
                PowerSeries.coeff s.2 (z155 N))=0:=by
          refine fSZ fun s hs=>?_
          simp only [z159,pCM,if_neg (fMF.mp hs).2,mul_zero,zero_mul]
        rw [hs0,add_zero]
        have hrew_s:∀ s ∈ (antidiagonal q_idx).filter (fun s=>2<=s.1),
            PowerSeries.coeff r.1 (T N*E' N*z155 N) *
              PowerSeries.coeff s.1 (PowerSeries.coeff r.2 (z159 N)) *
              PowerSeries.coeff s.2 (z155 N) =
            ∑ u ∈ fRg r.1,
              ((((u+1:ℕ):ℚ) • e N (u+1))*∑ w1 ∈ z140 (r.1-1-u),z143 N w1) *
                ((((((r.2+s.1:ℕ):ℚ)-1)*((s.1:ℚ)-1)) • e N (r.2+s.1)) *
                  ∑ w2 ∈ z140 s.2,z143 N w2):=by
          intro s hs
          have hs2:2<=s.1:=(fMF.mp hs).2
          have hcoeff_r:PowerSeries.coeff r.1 (T N*E' N*z155 N) =
              ∑ u ∈ fRg r.1,
                (((u+1:ℕ):ℚ) • e N (u+1))*∑ w1 ∈ z140 (r.1-1-u),z143 N w1:=by
            conv_lhs=>rw [hr1']
            rw [z63]
            dsimp only
            rw [← hr1']
          rw [hcoeff_r,z159,pCM,pCM,if_pos hs2,
            z155,pCM,mul_assoc,fSM]
        rw [fSC rfl hrew_s,Finset.sum_comm]
      rw [hLHS_r]
      have hRHS_filt :
          (∑ u ∈ fRg (m+1),
            ∑ a ∈ antidiagonal (m-u),
              ∑ b ∈ antidiagonal a.2,
                if (u+1)+a.1<=p_idx∧p_idx+2<=(u+1)+a.1+b.1 then
                  ((((u+1:ℕ):ℚ) • e N (u+1))*∑ w1 ∈ z140 a.1,z143 N w1) *
                    (((((b.1:ℚ)-1)*(((b.1-(p_idx-((u+1)+a.1)):ℕ):ℚ)-1)) • e N b.1) *
                      ∑ w2 ∈ z140 b.2,z143 N w2)
                else 0) =
          ∑ u ∈ fRg (m+1),
            ∑ a ∈ antidiagonal (m-u),
              ∑ b ∈ (antidiagonal a.2).filter
                  (fun b=>(u+1)+a.1<=p_idx∧p_idx+2<=(u+1)+a.1+b.1),
                ((((u+1:ℕ):ℚ) • e N (u+1))*∑ w1 ∈ z140 a.1,z143 N w1) *
                  (((((b.1:ℚ)-1)*(((b.1-(p_idx-((u+1)+a.1)):ℕ):ℚ)-1)) • e N b.1) *
                    ∑ w2 ∈ z140 b.2,z143 N w2):=by
        refine fSC rfl fun u _=>fSC rfl fun a _=>?_
        rw [Finset.sum_filter]
      rw [hRHS_filt]
      simp_rw [Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun x:(Σ _:ℕ × ℕ,Σ _:ℕ,ℕ × ℕ) =>
          (⟨x.2.1,⟨(x.1.1-1-x.2.1,x.1.2+x.2.2.1+x.2.2.2),
            (x.1.2+x.2.2.1,x.2.2.2)⟩⟩:Σ _:ℕ,Σ _:ℕ × ℕ,ℕ × ℕ))
        (fun y:(Σ _:ℕ,Σ _:ℕ × ℕ,ℕ × ℕ) =>
          (⟨(y.1+1+y.2.1.1,p_idx-(y.1+1+y.2.1.1)),
            ⟨y.1,(y.2.2.1-(p_idx-(y.1+1+y.2.1.1)),y.2.2.2)⟩⟩ :
            Σ _:ℕ × ℕ,Σ _:ℕ,ℕ × ℕ))
        ?_ ?_ ?_ ?_ ?_
      . rintro ⟨⟨r1,r2⟩,⟨u,⟨s1,s2⟩⟩⟩ hx
        simp only [Finset.mem_sigma,fMF,mem_antidiagonal,
          fMR] at hx ⊢
        refine ⟨by omega,by omega,trivial,by omega,by omega⟩
      . rintro ⟨u,⟨⟨a1,a2⟩,⟨b1,b2⟩⟩⟩ hy
        simp only [Finset.mem_sigma,fMF,mem_antidiagonal,
          fMR] at hy ⊢
        omega
      . rintro ⟨⟨r1,r2⟩,⟨u,⟨s1,s2⟩⟩⟩ hx
        simp only [Finset.mem_sigma,fMF,mem_antidiagonal,
          fMR] at hx
        dsimp only at hx ⊢
        refine Sigma.ext (Prod.ext (by dsimp only;omega) (by dsimp only;omega))
          (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext (by dsimp only;omega) rfl))))
      . rintro ⟨u,⟨⟨a1,a2⟩,⟨b1,b2⟩⟩⟩ hy
        simp only [Finset.mem_sigma,fMF,mem_antidiagonal,
          fMR] at hy
        dsimp only at hy ⊢
        refine Sigma.ext rfl
          (heq_of_eq (Sigma.ext (Prod.ext (by dsimp only;omega) (by dsimp only;omega))
            (heq_of_eq (Prod.ext (by dsimp only;omega) rfl))))
      . rintro ⟨⟨r1,r2⟩,⟨u,⟨s1,s2⟩⟩⟩ hx
        simp only [Finset.mem_sigma,fMF,mem_antidiagonal,
          fMR] at hx
        dsimp only at hx ⊢
        have hsub:r2+s1-(p_idx-(u+1+(r1-1-u)))=s1:=by omega
        rw [hsub]
lemma z7 {N:ℕ} (F:PS2 N) (p q:ℕ) :
  PowerSeries.coeff q (PowerSeries.coeff p (F*(v2 N-u2 N)^2)) =
   (if 2<=q then PowerSeries.coeff (q-2) (PowerSeries.coeff p F) else 0)
   - (if 1<=p∧1<=q then (2:ℚ) • PowerSeries.coeff (q-1) (PowerSeries.coeff (p-1) F) else 0)
  +(if 2<=p then PowerSeries.coeff q (PowerSeries.coeff (p-2) F) else 0):=by
 have hexp:F*(v2 N-u2 N)^2 =
   F*z158 N (T N^2)-(2:PS2 N)*(u2 N*(F*z158 N (T N)))+u2 N^2*F:=by
  have h1:v2 N^2=z158 N (T N^2):=(map_pow (z158 N) (T N) 2).symm
  rw [← h1]
  have alg:∀ {A:Type} [CommRing A] (f u v:A),
    f*(v-u)^2=f*v^2-2*(u*(f*v))+u^2*f:=fun _ _ _=>by ring
  exact alg F (u2 N) (v2 N)
 rw [hexp,map_add,map_sub,map_add,map_sub]
 have h1:PowerSeries.coeff q (PowerSeries.coeff p (F*z158 N (T N^2))) =
   if 2<=q then PowerSeries.coeff (q-2) (PowerSeries.coeff p F) else 0:=by
  rw [z158,PowerSeries.coeff_mul_C,mul_comm,z49]
  match q with
  | 0=>simp
  | 1=>simp
  | q'+2=>simp
 have h2:PowerSeries.coeff q (PowerSeries.coeff p ((2:PS2 N)*(u2 N*(F*z158 N (T N))))) =
   if 1<=p∧1<=q then (2:ℚ) • PowerSeries.coeff (q-1) (PowerSeries.coeff (p-1) F) else 0:=by
  rw [two_mul,map_add,map_add,z149]
  cases p with
  | zero =>
   simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ p' =>
   rw [PowerSeries.coeff_succ_X_mul,z158,PowerSeries.coeff_mul_C,mul_comm _ (T N),
    z77]
   cases q with
   | zero=>simp
   | succ q' =>
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.le_add_left,and_self,↓reduceIte]
    rw [← two_smul ℚ]
 have h3:PowerSeries.coeff q (PowerSeries.coeff p (u2 N^2*F)) =
   if 2<=p then PowerSeries.coeff q (PowerSeries.coeff (p-2) F) else 0:=by
  rw [z149,z49]
  match p with
  | 0=>simp
  | 1=>simp
  | p'+2=>simp
 rw [h1,h2,h3]
lemma z72 (N:ℕ) :
    z150 N*(v2 N-u2 N)^2 =
      v2 N^2*(v2 N^2*z158 N (E'' N)-u2 N*(z158 N (E' N)+v2 N*z158 N (E'' N))
       +u2 N*z153 N (E' N)):=by
  refine PowerSeries.ext fun p=>PowerSeries.ext fun q=>?_
  rw [z7]
  have hR_exp :
      v2 N^2*(v2 N^2*z158 N (E'' N)-u2 N*(z158 N (E' N)+v2 N*z158 N (E'' N))
       +u2 N*z153 N (E' N)) =
      z158 N (T N^4*E'' N)-u2 N*z158 N (T N^2*E' N+T N^3*E'' N)
     +z153 N (T N*E' N)*z158 N (T N^2):=by
    simp only [v2,u2,map_pow,map_mul,map_add]
    have alg2:∀ {A:Type} [CommRing A] (u v epv eppv epu:A),
        v^2*(v^2*eppv-u*(epv+v*eppv)+u*epu) =
        v^4*eppv-u*(v^2*epv+v^3*eppv)+u*epu*v^2 :=
      fun _ _ _ _ _=>by ring
    exact alg2 (z153 N (T N)) (z158 N (T N)) (z158 N (E' N)) (z158 N (E'' N)) (z153 N (E' N))
  rw [hR_exp,map_add,map_sub,map_add,map_sub]
  have hR1:PowerSeries.coeff q (PowerSeries.coeff p (z158 N (T N^4*E'' N))) =
      if p=0∧4<=q then (((q:ℚ)-3)*((q:ℚ)-2)) • e N (q-2) else 0:=by
    rw [z81]
    by_cases hp:p=0
    . rw [if_pos hp]
      by_cases hq:4<=q
      . rw [if_pos ⟨hp,hq⟩]
        have hq':q=(q-4)+4:=by omega
        conv_lhs=>rw [hq']
        rw [z41,z109]
        have heq:q-4+2=q-2:=by omega
        rw [heq]
        congr 1
        rw [Nat.cast_sub (by omega)]
        push_cast;ring
      . rw [if_neg (fun h=>hq h.2)]
        exact z16 (by omega) (E'' N)
    . rw [if_neg hp,if_neg (fun h=>hp h.1)]
  have hR2:PowerSeries.coeff q (PowerSeries.coeff p (u2 N*z158 N (T N^2*E' N+T N^3*E'' N))) =
      if p=1∧2<=q then
        (((q:ℚ)-1)^2) • e N (q-1)
      else 0:=by
    rw [z149,z77]
    cases p with
    | zero=>simp
    | succ p' =>
      dsimp only
      rw [z81]
      by_cases hp':p'=0
      . subst hp'
        rw [if_pos rfl,map_add]
        by_cases hq:2<=q
        . rw [if_pos ⟨rfl,hq⟩]
          have hq2:q=(q-2)+2:=by omega
          have ht2:PowerSeries.coeff q (T N^2*E' N)=((q:ℚ)-1) • e N (q-1):=by
            conv_lhs=>rw [hq2]
            rw [z41,z123]
            have heq:q-2+1=q-1:=by omega
            rw [heq];congr 1;rw [Nat.cast_sub (by omega)];push_cast;ring
          have ht3:PowerSeries.coeff q (T N^3*E'' N) =
              (((q:ℚ)-2)*((q:ℚ)-1)) • e N (q-1):=by
            by_cases hq3:3<=q
            . have hq3':q=(q-3)+3:=by omega
              conv_lhs=>rw [hq3']
              rw [z41,z109]
              have heq:q-3+2=q-1:=by omega
              rw [heq];congr 1;rw [Nat.cast_sub (by omega)];push_cast;ring
            . have hqEq:q=2:=by omega
              subst hqEq
              rw [z16 (by omega)]
              norm_num
          rw [ht2,ht3,<-add_smul]
          congr 1;ring
        . rw [if_neg (fun h=>hq h.2)]
          rw [z16 (by omega),z16 (by omega),add_zero]
      . rw [if_neg hp',if_neg (by omega)]
  have hR3:PowerSeries.coeff q (PowerSeries.coeff p (z153 N (T N*E' N)*z158 N (T N^2))) =
      if 1<=p∧q=2 then (p:ℚ) • e N p else 0:=by
    rw [z158,PowerSeries.coeff_mul_C,z153,PowerSeries.coeff_map,z20]
    by_cases hq:q=2
    . rw [if_pos hq]
      cases p with
      | zero=>simp [z77]
      | succ p' =>
        rw [if_pos ⟨by omega,hq⟩,z77]
        dsimp only
        rw [z123]
        push_cast;rfl
    . rw [if_neg hq,if_neg (fun h=>hq h.2)]
  rw [hR1,hR2,hR3]
  simp only [z150,pCM]
  by_cases hq2:2<=q
  . by_cases hq3:3<=q
    . by_cases hq4:4<=q
      ·
        by_cases hp0:p=0
        . subst hp0
          simp only [show ¬(1<=0) by omega,show ¬(2<=0) by omega,false_and,↓reduceIte,
            show 2<=q-2 by omega,show (0:ℕ)≠1 by omega,show q≠2 by omega,
            and_false,sub_zero,add_zero,true_and,hq2,hq4,zero_add]
          congr 1;rw [Nat.cast_sub (by omega)];push_cast;ring
        . by_cases hp1:p=1
          . subst hp1
            simp only [show 1<=1 by omega,show ¬(2<=1) by omega,show 2<=q-2 by omega,
              show 2<=q-1 by omega,show 1<=q by omega,show (1:ℕ)≠0 by omega,
              show q≠2 by omega,↓reduceIte,and_self,false_and,and_false,hq2,
              zero_sub,add_zero,Nat.sub_self,zero_add]
            have h1:1+(q-2)=q-1:=by omega
            rw [h1,smul_smul,<-sub_smul,<-neg_smul]
            congr 1;rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];push_cast;ring
          . have hp2:2<=p:=by omega
            simp only [show 1<=p by omega,hp2,show 2<=q-2 by omega,show 2<=q-1 by omega,
              show 1<=q by omega,hq2,show p≠0 by omega,show p≠1 by omega,
              show q≠2 by omega,↓reduceIte,and_self,false_and,and_false,sub_zero,add_zero]
            have h1:p+(q-2)=p+q-2:=by omega
            have h2:p-1+(q-1)=p+q-2:=by omega
            have h3:p-2+q=p+q-2:=by omega
            rw [h1,h2,h3,smul_smul,<-sub_smul,<-add_smul]
            convert zero_smul ℚ (e N (p+q-2))
            rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
            push_cast;ring
      ·
        have hqEq:q=3:=by omega
        subst hqEq
        by_cases hp0:p=0
        . subst hp0;simp
        . by_cases hp1:p=1
          . subst hp1
            simp only [Nat.reduceSub,show ¬(2<=1) by omega,show 1<=1 by omega,
              show 1<=3 by omega,show 2<=2 by omega,show (1:ℕ)≠0 by omega,
              show (3:ℕ)≠2 by omega,show 2<=3 by omega,↓reduceIte,and_self,false_and,
              and_false,zero_sub,add_zero,Nat.sub_self,zero_add]
            rw [smul_smul,<-neg_smul];norm_num
          . have hp2:2<=p:=by omega
            simp only [Nat.reduceSub,show ¬(2<=1) by omega,show 1<=p by omega,
              show 1<=3 by omega,show 2<=2 by omega,hp2,show 2<=3 by omega,
              show p≠0 by omega,show p≠1 by omega,show (3:ℕ)≠2 by omega,
              ↓reduceIte,and_self,false_and,and_false,zero_sub,sub_zero,add_zero]
            have h1:p-1+2=p+1:=by omega
            have h2:p-2+3=p+1:=by omega
            rw [h1,h2,smul_smul,<-neg_smul,<-add_smul]
            convert zero_smul ℚ (e N (p+1))
            push_cast;ring
    ·
      have hqEq:q=2:=by omega
      subst hqEq
      by_cases hp0:p=0
      . subst hp0;simp
      . by_cases hp1:p=1
        . subst hp1
          simp only [Nat.sub_self,Nat.reduceSub,show ¬(2<=0) by omega,show ¬(2<=1) by omega,
            show 1<=1 by omega,show 1<=2 by omega,show (1:ℕ)≠0 by omega,
            show 2<=2 by omega,↓reduceIte,and_self,false_and,smul_zero,sub_zero,zero_add,
            zero_sub,<-neg_smul,<-add_smul]
          symm
          convert zero_smul ℚ (e N 1)
          norm_num
        . have hp2:2<=p:=by omega
          simp only [Nat.sub_self,Nat.reduceSub,show ¬(2<=0) by omega,show ¬(2<=1) by omega,
            show 1<=p by omega,show 1<=2 by omega,hp2,show 2<=2 by omega,
            show p≠0 by omega,show p≠1 by omega,↓reduceIte,and_self,false_and,
            smul_zero,sub_zero,zero_add]
          have h1:p-2+2=p:=by omega
          rw [h1];congr 1;norm_num
  ·
    have hqlt:q=0∨q=1:=by omega
    rcases hqlt with rfl | rfl <;> simp
lemma z71 (N:ℕ) :
    z159 N*(v2 N-u2 N)^2 =
      v2 N^2*(v2 N*(v2 N-u2 N)*z158 N (E'' N)+z158 N (D N)-z153 N (D N)):=by
  refine PowerSeries.ext fun p=>PowerSeries.ext fun q=>?_
  rw [z7]
  have hR_exp :
      v2 N^2*(v2 N*(v2 N-u2 N)*z158 N (E'' N)+z158 N (D N)-z153 N (D N)) =
      z158 N (T N^4*E'' N+T N^2*D N)
      - u2 N*z158 N (T N^3*E'' N)
      - z153 N (D N)*z158 N (T N^2):=by
    simp only [v2,u2,map_add,map_mul,map_pow]
    have alg:∀ {A:Type} [CommRing A] (u v epp dv du:A),
        v^2*(v*(v-u)*epp+dv-du) =
        (v^4*epp+v^2*dv)-u*(v^3*epp)-du*v^2:=fun _ _ _ _ _=>by ring
    exact alg (z153 N (T N)) (z158 N (T N)) (z158 N (E'' N)) (z158 N (D N)) (z153 N (D N))
  rw [hR_exp,map_sub,map_sub,map_sub,map_sub]
  have hR1:PowerSeries.coeff q (PowerSeries.coeff p (z158 N (T N^4*E'' N+T N^2*D N))) =
      if p=0∧4<=q then (((q:ℚ)-3)^2) • e N (q-2)
      else if p=0∧q=2 then e N 0
      else 0:=by
    rw [z81]
    by_cases hp:p=0
    . rw [if_pos hp,map_add]
      by_cases hq4:4<=q
      . rw [if_pos ⟨hp,hq4⟩]
        have hq4':q=(q-4)+4:=by omega
        have hq2':q=(q-2)+2:=by omega
        have ht4:PowerSeries.coeff q (T N^4*E'' N) =
            (((q:ℚ)-3)*((q:ℚ)-2)) • e N (q-2):=by
          conv_lhs=>rw [hq4']
          rw [z41,z109]
          have heq:q-4+2=q-2:=by omega
          rw [heq];congr 1;rw [Nat.cast_sub (by omega)];push_cast;ring
        have ht2:PowerSeries.coeff q (T N^2*D N)=(1-((q:ℚ)-2)) • e N (q-2):=by
          conv_lhs=>rw [hq2']
          rw [z41,z133]
          congr 1;rw [Nat.cast_sub (by omega)];push_cast;ring
        rw [ht4,ht2,<-add_smul]
        congr 1;ring
      . rw [if_neg (fun h=>hq4 h.2),z16 (by omega),zero_add]
        have hqcases:q=0∨q=1∨q=2∨q=3:=by omega
        rcases hqcases with rfl | rfl | rfl | rfl
        . simp [z49]
        . simp [z49]
        . simp [z49,z133,hp]
        . simp [z49,z133]
    . rw [if_neg hp,if_neg (fun h=>hp h.1),if_neg (fun h=>hp h.1)]
  have hR2:PowerSeries.coeff q (PowerSeries.coeff p (u2 N*z158 N (T N^3*E'' N))) =
      if p=1∧3<=q then (((q:ℚ)-2)*((q:ℚ)-1)) • e N (q-1) else 0:=by
    rw [z149,z77]
    cases p with
    | zero=>simp
    | succ p' =>
      dsimp only
      rw [z81]
      by_cases hp':p'=0
      . subst hp'
        rw [if_pos rfl]
        by_cases hq3:3<=q
        . rw [if_pos ⟨rfl,hq3⟩]
          have hq3':q=(q-3)+3:=by omega
          conv_lhs=>rw [hq3']
          rw [z41,z109]
          have heq:q-3+2=q-1:=by omega
          rw [heq];congr 1;rw [Nat.cast_sub (by omega)];push_cast;ring
        . rw [if_neg (fun h=>hq3 h.2),z16 (by omega)]
      . rw [if_neg hp',if_neg (by omega)]
  have hR3:PowerSeries.coeff q (PowerSeries.coeff p (z153 N (D N)*z158 N (T N^2))) =
      if q=2 then (1-(p:ℚ)) • e N p else 0:=by
    rw [z158,PowerSeries.coeff_mul_C,z153,PowerSeries.coeff_map,z20,z133]
  rw [hR1,hR2,hR3]
  simp only [z159,pCM]
  by_cases hq2:2<=q
  . by_cases hq3:3<=q
    . by_cases hq4:4<=q
      . by_cases hp0:p=0
        . subst hp0
          simp only [show ¬(1<=0) by omega,show ¬(2<=0) by omega,false_and,↓reduceIte,
            show 2<=q-2 by omega,show (0:ℕ)≠1 by omega,show q≠2 by omega,
            sub_zero,add_zero,true_and,hq2,hq4,zero_add]
          congr 1;rw [Nat.cast_sub (by omega)];push_cast;ring
        . by_cases hp1:p=1
          . subst hp1
            simp only [show 1<=1 by omega,show ¬(2<=1) by omega,show 2<=q-2 by omega,
              show 2<=q-1 by omega,show 1<=q by omega,show (1:ℕ)≠0 by omega,
              show q≠2 by omega,↓reduceIte,and_self,false_and,hq2,hq3,
              zero_sub,sub_zero,add_zero,Nat.sub_self,zero_add]
            have h1:1+(q-2)=q-1:=by omega
            rw [h1,smul_smul,<-sub_smul,<-neg_smul]
            congr 1;rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];push_cast;ring
          . have hp2:2<=p:=by omega
            simp only [show 1<=p by omega,hp2,show 2<=q-2 by omega,show 2<=q-1 by omega,
              show 1<=q by omega,hq2,show p≠0 by omega,show p≠1 by omega,
              show q≠2 by omega,↓reduceIte,and_self,false_and,sub_zero]
            have h1:p+(q-2)=p+q-2:=by omega
            have h2:p-1+(q-1)=p+q-2:=by omega
            have h3:p-2+q=p+q-2:=by omega
            rw [h1,h2,h3,smul_smul,<-sub_smul,<-add_smul]
            convert zero_smul ℚ (e N (p+q-2))
            rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
            push_cast;ring
      . have hqEq:q=3:=by omega
        subst hqEq
        by_cases hp0:p=0
        . subst hp0;simp
        . by_cases hp1:p=1
          . subst hp1
            simp only [Nat.reduceSub,show ¬(2<=1) by omega,show 1<=1 by omega,
              show 1<=3 by omega,show 2<=2 by omega,show (1:ℕ)≠0 by omega,
              show (3:ℕ)≠2 by omega,show 3<=3 by omega,↓reduceIte,and_self,false_and,
              zero_sub,sub_zero,add_zero,Nat.sub_self,zero_add]
            rw [smul_smul,<-neg_smul];norm_num
          . have hp2:2<=p:=by omega
            simp only [Nat.reduceSub,show ¬(2<=1) by omega,show 1<=p by omega,
              show 1<=3 by omega,show 2<=2 by omega,hp2,show 2<=3 by omega,
              show p≠0 by omega,show p≠1 by omega,show (3:ℕ)≠2 by omega,
              ↓reduceIte,and_self,false_and,zero_sub,sub_zero]
            have h1:p-1+2=p+1:=by omega
            have h2:p-2+3=p+1:=by omega
            rw [h1,h2,smul_smul,<-neg_smul,<-add_smul]
            convert zero_smul ℚ (e N (p+1))
            push_cast;ring
    . have hqEq:q=2:=by omega
      subst hqEq
      by_cases hp0:p=0
      . subst hp0;simp
      . by_cases hp1:p=1
        . subst hp1;simp
        . have hp2:2<=p:=by omega
          simp only [Nat.sub_self,Nat.reduceSub,show ¬(2<=0) by omega,show ¬(2<=1) by omega,
            show 1<=p by omega,show 1<=2 by omega,hp2,show 2<=2 by omega,
            show p≠0 by omega,show p≠1 by omega,↓reduceIte,and_self,false_and,
            smul_zero,sub_zero,zero_add,zero_sub]
          have h1:p-2+2=p:=by omega
          rw [h1,<-neg_smul];congr 1;ring
  . have hqlt:q=0∨q=1:=by omega
    rcases hqlt with rfl | rfl <;> simp
lemma z57 (N:ℕ) :
    z148 N*z153 N (D N)*z158 N (D N)*(v2 N-u2 N)^2 =
      z120 (u2 N) (v2 N) (z153 N (E N)) (z158 N (E N))
        (z153 N (E' N)) (z158 N (E' N)) (z158 N (E'' N)):=by
  have hDG_u:z153 N (D N)*z153 N (z155 N)=1:=by rw [← map_mul,z129,map_one]
  have hDG_v:z158 N (D N)*z158 N (z155 N)=1:=by rw [← map_mul,z129,map_one]
  have hDu:z153 N (D N)=z153 N (E N)-u2 N*z153 N (E' N):=by simp [D,u2]
  have hDv:z158 N (D N)=z158 N (E N)-v2 N*z158 N (E' N):=by simp [D,v2]
  have hM:z148 N=z150 N*z158 N (z155 N) +
      u2 N*z153 N (E' N)*z153 N (z155 N)*z159 N*z158 N (z155 N):=by
    simp only [z148,u2,map_mul]
  have alg:∀ {A:Type} [CommRing A] (u v Eu Ev Epu Epv Eppv Du Dv Gu Gv Ab Bb Mb:A),
      Mb=Ab*Gv+u*Epu*Gu*Bb*Gv →
      Du*Gu=1->Dv*Gv=1->Du=Eu-u*Epu->Dv=Ev-v*Epv →
      Ab*(v-u)^2=v^2*(v^2*Eppv-u*(Epv+v*Eppv)+u*Epu) →
      Bb*(v-u)^2=v^2*(v*(v-u)*Eppv+Dv-Du) →
      Mb*Du*Dv*(v-u)^2=z120 u v Eu Ev Epu Epv Eppv:=by
    intro A _ u v Eu Ev Epu Epv Eppv Du Dv Gu Gv Ab Bb Mb hMb hgu hgv hdu hdv hA hB
    rw [z120]
    calc Mb*Du*Dv*(v-u)^2
       =Du*(Dv*Gv)*(Ab*(v-u)^2)
         +u*Epu*(Du*Gu)*(Dv*Gv)*(Bb*(v-u)^2):=by rw [hMb];ring
      _=Du*(v^2*(v^2*Eppv-u*(Epv+v*Eppv)+u*Epu))
         +u*Epu*(v^2*(v*(v-u)*Eppv+Dv-Du)):=by
            rw [hgu,hgv,hA,hB];ring
      _=_:=by rw [hdu,hdv]
  exact alg (u2 N) (v2 N) (z153 N (E N)) (z158 N (E N)) (z153 N (E' N)) (z158 N (E' N))
    (z158 N (E'' N)) (z153 N (D N)) (z158 N (D N)) (z153 N (z155 N)) (z158 N (z155 N))
    (z150 N) (z159 N) (z148 N) hM hDG_u hDG_v hDu hDv (z72 N) (z71 N)
def z157 {N:ℕ} (f:PS1 N):PS3 N :=
 mk3 fun a b c=>if 1<=a∧1<=b∧1<=c then PowerSeries.coeff (a+b+c-1) f else 0
lemma z70 {N:ℕ} (a b c:ℕ) (f:PS1 N) :
  z138 a b c (z157 f) =
   if 1<=a∧1<=b∧1<=c then PowerSeries.coeff (a+b+c-1) f else 0 :=
 z99 _ a b c
lemma z65 {N:ℕ} (f:PS1 N):z142 N (z157 f)=z157 f:=by
  refine ext3 fun a b c=>?_
  rw [z53,z70,z70]
  by_cases h:1<=a∧1<=b∧1<=c
  . rw [if_pos ⟨h.2.1,h.1,h.2.2⟩,if_pos h,show b+a+c-1=a+b+c-1 by omega]
  . rw [if_neg (by tauto),if_neg h]
lemma z64 {N:ℕ} (f:PS1 N):z145 N (z157 f)=z157 f:=by
  refine ext3 fun a b c=>?_
  rw [z54,z70,z70]
  by_cases h:1<=a∧1<=b∧1<=c
  . rw [if_pos ⟨h.1,h.2.2,h.2.1⟩,if_pos h,show a+c+b-1=a+b+c-1 by omega]
  . rw [if_neg (by tauto),if_neg h]
lemma z13 {N:ℕ} (a b c:ℕ) (F:PS3 N) :
  z138 a b c (t1 N*(t2 N*(t3 N*F))) =
   if 1<=a∧1<=b∧1<=c then z138 (a-1) (b-1) (c-1) F else 0:=by
 rw [z52]
 cases a with
 | zero=>simp
 | succ a' =>
  dsimp only;rw [z59]
  cases b with
  | zero=>simp
  | succ b' =>
   dsimp only;rw [z55]
   cases c with
   | zero=>simp
   | succ c'=>simp
lemma z75 {N:ℕ} (f:PS1 N) :
    z157 f*V3 N =
      t1 N*t2 N*t3 N*((t2 N-t3 N)*φ1 N f-(t1 N-t3 N)*φ2 N f+(t1 N-t2 N)*φ3 N f):=by
  have hL_exp:z157 f*V3 N =
      t1 N*(t1 N*(t2 N*z157 f))-t1 N*(t1 N*(t3 N*z157 f))
      - t1 N*(t2 N*(t2 N*z157 f))+t1 N*(t3 N*(t3 N*z157 f))
     +t2 N*(t2 N*(t3 N*z157 f))-t2 N*(t3 N*(t3 N*z157 f)):=by
    rw [V3]
    have alg:∀ {A:Type} [CommRing A] (d s1 s2 s3:A),
        d*((s1-s2)*(s1-s3)*(s2-s3)) =
        s1*(s1*(s2*d))-s1*(s1*(s3*d))-s1*(s2*(s2*d))
       +s1*(s3*(s3*d))+s2*(s2*(s3*d))-s2*(s3*(s3*d)) :=
      fun _ _ _ _=>by ring
    exact alg (z157 f) (t1 N) (t2 N) (t3 N)
  have hR_exp :
      t1 N*t2 N*t3 N*((t2 N-t3 N)*φ1 N f-(t1 N-t3 N)*φ2 N f+(t1 N-t2 N)*φ3 N f) =
      t1 N*(t2 N*(t3 N*(t2 N*φ1 N f-t3 N*φ1 N f
        - t1 N*φ2 N f+t3 N*φ2 N f+t1 N*φ3 N f-t2 N*φ3 N f))):=by
    have alg:∀ {A:Type} [CommRing A] (s1 s2 s3 f1 f2 f3:A),
        s1*s2*s3*((s2-s3)*f1-(s1-s3)*f2+(s1-s2)*f3) =
        s1*(s2*(s3*(s2*f1-s3*f1-s1*f2+s3*f2+s1*f3-s2*f3))) :=
      fun _ _ _ _ _ _=>by ring
    exact alg (t1 N) (t2 N) (t3 N) (φ1 N f) (φ2 N f) (φ3 N f)
  rw [hL_exp,hR_exp]
  refine ext3 fun a b c=>?_
  rw [z85,z91,z91,z85,z85,z13]
  have hshift:∀ (a' b' c':ℕ),
      z138 a' b' c' (t1 N*(t1 N*(t2 N*z157 f))) =
        if 3<=a'∧2<=b'∧1<=c' then PowerSeries.coeff (a'+b'+c' - 4) f else 0:=by
    intro a' b' c'
    rw [z52];cases a' with
    | zero=>simp
    | succ a1 =>
      dsimp only;rw [z52];cases a1 with
      | zero=>simp
      | succ a2 =>
        dsimp only;rw [z59];cases b' with
        | zero=>simp
        | succ b1 =>
          dsimp only;rw [z70]
          by_cases h:1<=a2∧1<=b1∧1<=c'
          . rw [if_pos h,if_pos (by omega),
              show a2+b1+c' - 1=a2+1+1+(b1+1)+c' - 4 by omega]
          . rw [if_neg h,if_neg (by omega)]
  have hswap_mul:∀ {A:Type} [CommRing A] (x y d:A),x*(y*(y*d))=y*(y*(x*d)) :=
    fun _ _ _=>by ring
  have ht112:z138 a b c (t1 N*(t1 N*(t2 N*z157 f))) =
      if 3<=a∧2<=b∧1<=c then PowerSeries.coeff (a+b+c-4) f else 0:=hshift a b c
  have ht113:z138 a b c (t1 N*(t1 N*(t3 N*z157 f))) =
      if 3<=a∧1<=b∧2<=c then PowerSeries.coeff (a+b+c-4) f else 0:=by
    have h1:z145 N (t1 N*(t1 N*(t2 N*z157 f)))=t1 N*(t1 N*(t3 N*z157 f)):=by
      simp only [map_mul,z114,z110,z64]
    rw [← h1,z54,hshift a c b]
    by_cases h:3<=a∧1<=b∧2<=c
    . rw [if_pos ⟨h.1,h.2.2,h.2.1⟩,if_pos h,show a+c+b-4=a+b+c-4 by omega]
    . rw [if_neg (by omega),if_neg h]
  have ht122:z138 a b c (t1 N*(t2 N*(t2 N*z157 f))) =
      if 2<=a∧3<=b∧1<=c then PowerSeries.coeff (a+b+c-4) f else 0:=by
    have h1:z142 N (t1 N*(t1 N*(t2 N*z157 f)))=t2 N*(t2 N*(t1 N*z157 f)):=by
      simp only [map_mul,z112,z111,z65]
    rw [hswap_mul (t1 N) (t2 N) (z157 f),<-h1,z53,hshift b a c]
    by_cases h:2<=a∧3<=b∧1<=c
    . rw [if_pos ⟨h.2.1,h.1,h.2.2⟩,if_pos h,show b+a+c-4=a+b+c-4 by omega]
    . rw [if_neg (by omega),if_neg h]
  have ht133:z138 a b c (t1 N*(t3 N*(t3 N*z157 f))) =
      if 2<=a∧1<=b∧3<=c then PowerSeries.coeff (a+b+c-4) f else 0:=by
    have h1:z145 N (t1 N*(t2 N*(t2 N*z157 f)))=t1 N*(t3 N*(t3 N*z157 f)):=by
      simp only [map_mul,z114,z110,z64]
    rw [← h1,z54]
    have h1':z142 N (t1 N*(t1 N*(t2 N*z157 f)))=t2 N*(t2 N*(t1 N*z157 f)):=by
      simp only [map_mul,z112,z111,z65]
    rw [hswap_mul (t1 N) (t2 N) (z157 f),<-h1',z53,hshift c a b]
    by_cases h:2<=a∧1<=b∧3<=c
    . rw [if_pos ⟨h.2.2,h.1,h.2.1⟩,if_pos h,show c+a+b-4=a+b+c-4 by omega]
    . rw [if_neg (by omega),if_neg h]
  have ht223:z138 a b c (t2 N*(t2 N*(t3 N*z157 f))) =
      if 1<=a∧3<=b∧2<=c then PowerSeries.coeff (a+b+c-4) f else 0:=by
    have h1:z142 N (t1 N*(t1 N*(t3 N*z157 f)))=t2 N*(t2 N*(t3 N*z157 f)):=by
      simp only [map_mul,z112,z106,z65]
    rw [← h1,z53]
    have h2:z145 N (t1 N*(t1 N*(t2 N*z157 f)))=t1 N*(t1 N*(t3 N*z157 f)):=by
      simp only [map_mul,z114,z110,z64]
    rw [← h2,z54,hshift b c a]
    by_cases h:1<=a∧3<=b∧2<=c
    . rw [if_pos ⟨h.2.1,h.2.2,h.1⟩,if_pos h,show b+c+a-4=a+b+c-4 by omega]
    . rw [if_neg (by omega),if_neg h]
  have ht233:z138 a b c (t2 N*(t3 N*(t3 N*z157 f))) =
      if 1<=a∧2<=b∧3<=c then PowerSeries.coeff (a+b+c-4) f else 0:=by
    have h1:z145 N (t2 N*(t2 N*(t3 N*z157 f)))=t3 N*(t3 N*(t2 N*z157 f)):=by
      simp only [map_mul,z110,z108,z64]
    rw [hswap_mul (t2 N) (t3 N) (z157 f),<-h1,z54]
    have h3:z142 N (t1 N*(t1 N*(t3 N*z157 f)))=t2 N*(t2 N*(t3 N*z157 f)):=by
      simp only [map_mul,z112,z106,z65]
    rw [← h3,z53]
    have h4:z145 N (t1 N*(t1 N*(t2 N*z157 f)))=t1 N*(t1 N*(t3 N*z157 f)):=by
      simp only [map_mul,z114,z110,z64]
    rw [← h4,z54,hshift c b a]
    by_cases h:1<=a∧2<=b∧3<=c
    . rw [if_pos ⟨h.2.2,h.2.1,h.1⟩,if_pos h,show c+b+a-4=a+b+c-4 by omega]
    . rw [if_neg (by omega),if_neg h]
  rw [ht112,ht113,ht122,ht133,ht223,ht233]
  by_cases h111:1<=a∧1<=b∧1<=c
  . rw [if_pos h111]
    simp only [z85,z91]
    have ha:a=(a-1)+1:=by omega
    have hb:b=(b-1)+1:=by omega
    have hc:c=(c-1)+1:=by omega
    obtain ⟨a',rfl⟩:∃ a',a=a'+1:=⟨a-1,ha⟩
    obtain ⟨b',rfl⟩:∃ b',b=b'+1:=⟨b-1,hb⟩
    obtain ⟨c',rfl⟩:∃ c',c=c'+1:=⟨c-1,hc⟩
    simp only [Nat.add_sub_cancel]
    have hr1:∀ x y z,z138 x y z (t2 N*φ1 N f) =
        if y=1∧z=0 then PowerSeries.coeff x f else 0:=fun x y z=>by
      rw [z59];cases y with | zero=>simp | succ y'=>dsimp only;rw [z115];simp
    have hr2:∀ x y z,z138 x y z (t3 N*φ1 N f) =
        if y=0∧z=1 then PowerSeries.coeff x f else 0:=fun x y z=>by
      rw [z55];cases z with | zero=>simp | succ z'=>dsimp only;rw [z115];simp
    have hr3:∀ x y z,z138 x y z (t1 N*φ2 N f) =
        if x=1∧z=0 then PowerSeries.coeff y f else 0:=fun x y z=>by
      rw [z52];cases x with | zero=>simp | succ x'=>dsimp only;rw [z105];simp
    have hr4:∀ x y z,z138 x y z (t3 N*φ2 N f) =
        if x=0∧z=1 then PowerSeries.coeff y f else 0:=fun x y z=>by
      rw [z55];cases z with | zero=>simp | succ z'=>dsimp only;rw [z105];simp
    have hr5:∀ x y z,z138 x y z (t1 N*φ3 N f) =
        if x=1∧y=0 then PowerSeries.coeff z f else 0:=fun x y z=>by
      rw [z52];cases x with | zero=>simp | succ x'=>dsimp only;rw [z107];simp
    have hr6:∀ x y z,z138 x y z (t2 N*φ3 N f) =
        if x=0∧y=1 then PowerSeries.coeff z f else 0:=fun x y z=>by
      rw [z59];cases y with | zero=>simp | succ y'=>dsimp only;rw [z107];simp
    rw [hr1,hr2,hr3,hr4,hr5,hr6]
    have hcases:∀ {G:Type} [AddCommGroup G] (g:ℕ->G) (x y z:ℕ),
        (if 3<=x+1∧2<=y+1∧1<=z+1 then g (x+1+(y+1)+(z+1)-4) else 0)
        - (if 3<=x+1∧1<=y+1∧2<=z+1 then g (x+1+(y+1)+(z+1)-4) else 0)
        - (if 2<=x+1∧3<=y+1∧1<=z+1 then g (x+1+(y+1)+(z+1)-4) else 0)
       +(if 2<=x+1∧1<=y+1∧3<=z+1 then g (x+1+(y+1)+(z+1)-4) else 0)
       +(if 1<=x+1∧3<=y+1∧2<=z+1 then g (x+1+(y+1)+(z+1)-4) else 0)
        - (if 1<=x+1∧2<=y+1∧3<=z+1 then g (x+1+(y+1)+(z+1)-4) else 0) =
        (if y=1∧z=0 then g x else 0)
        - (if y=0∧z=1 then g x else 0)
        - (if x=1∧z=0 then g y else 0)
       +(if x=0∧z=1 then g y else 0)
       +(if x=1∧y=0 then g z else 0)
        - (if x=0∧y=1 then g z else 0):=by
      intro G _ g x y z
      rcases x with _ | _ | x' <;> rcases y with _ | _ | y' <;> rcases z with _ | _ | z' <;>
        simp only [Nat.reduceAdd,Nat.reduceLeDiff,Nat.reduceEqDiff,
          Nat.le_add_left,Nat.add_eq_zero_iff,one_ne_zero,and_false,and_self,
          and_true,↓reduceIte,sub_zero,add_zero,zero_sub,zero_add,sub_self,
          neg_add_cancel] <;>
        first
        | rfl
        | (congr 1;omega)
        | (congr 2;omega)
    exact hcases (fun k=>PowerSeries.coeff k f) a' b' c'
  . rw [if_neg h111]
    have h0:¬(3<=a∧2<=b∧1<=c)∧¬(3<=a∧1<=b∧2<=c)∧¬(2<=a∧3<=b∧1<=c) ∧
        ¬(2<=a∧1<=b∧3<=c)∧¬(1<=a∧3<=b∧2<=c)∧¬(1<=a∧2<=b∧3<=c):=by omega
    simp [h0]
def z136 {N:ℕ} (M:PS2 N):PS1 N :=
 PowerSeries.mk fun n =>
  ∑ p ∈ antidiagonal n,PowerSeries.coeff p.2 (PowerSeries.coeff p.1 M)
def z97 {N:ℕ} (M:PS2 N):PS3 N :=
 mk3 fun a b c =>
  if 1<=a∧1<=b∧1<=c then
   ∑ p ∈ fRg a,PowerSeries.coeff (a-p+b+c-1) (PowerSeries.coeff p M)
  else 0
def z141 (N:ℕ):PS2 N →+* PS3 N :=
 PowerSeries.map (PowerSeries.map (PowerSeries.C:R N →+* PS1 N))
lemma z50 {N:ℕ} (a b c:ℕ) (M:PS2 N) :
  z138 a b c (z141 N M) =
   if c=0 then PowerSeries.coeff b (PowerSeries.coeff a M) else 0:=by
 simp [z138,z141,PowerSeries.coeff_map,pCC]
lemma z62 {N:ℕ} (f:PS1 N):z141 N (z153 N f)=φ1 N f:=by
 refine ext3 fun a b c=>?_
 rw [z50,z76,z115]
 by_cases hb:b=0 <;> by_cases hc:c=0 <;> simp [hb,hc]
lemma z66 {N:ℕ} (f:PS1 N):z141 N (z158 N f)=φ2 N f:=by
 refine ext3 fun a b c=>?_
 rw [z50,z81,z105]
 by_cases ha:a=0 <;> by_cases hc:c=0 <;> simp [ha,hc]
lemma z82 {N:ℕ} (M₁ M₂:PS2 N) :
  z136 (M₁+M₂)=z136 M₁+z136 M₂:=by
 refine PowerSeries.ext fun n=>?_
 simp [z136,fSA]
lemma z74 {N:ℕ}:z136 (0:PS2 N)=0:=by
 refine PowerSeries.ext fun n=>by simp [z136]
lemma z48 {N:ℕ} (M₁ M₂:PS2 N) :
  z97 (M₁+M₂)=z97 M₁+z97 M₂:=by
 refine ext3 fun a b c=>?_
 simp only [z97,z91,z99,map_add,fSA]
 split_ifs <;> simp
lemma z37 {N:ℕ}:z97 (0:PS2 N)=0:=by
 refine ext3 fun a b c=>by simp [z97,z99,z84]
lemma z9 {N:ℕ} (p:ℕ) (f:PS1 N) :
    z97 ((PowerSeries.X:PS2 N)^p*PowerSeries.C f)=t1 N^p*z157 f:=by
  refine ext3 fun a b c=>?_
  rw [z97,z99,z19,z70]
  have hcoeff:∀ k:ℕ,PowerSeries.coeff k ((PowerSeries.X:PS2 N)^p*PowerSeries.C f) =
      if k=p then f else 0:=fun k=>by rw [mul_comm,z20]
  simp_rw [hcoeff]
  by_cases h1:1<=a∧1<=b∧1<=c
  . rw [if_pos h1]
    have hite:∀ k ∈ fRg a,
        PowerSeries.coeff (a-k+b+c-1) (if k=p then f else 0) =
          if k=p then PowerSeries.coeff (a-k+b+c-1) f else 0:=fun k _=>by
      split_ifs <;> simp
    rw [fSC rfl hite,Finset.sum_ite_eq']
    by_cases hpa:p < a
    . rw [if_pos (fMR.mpr hpa),if_pos (by omega),if_pos (by omega)]
    . rw [if_neg (by simp;omega)]
      by_cases hle:p<=a
      . rw [if_pos hle,if_neg (by omega)]
      . rw [if_neg hle]
  . rw [if_neg h1]
    by_cases hle:p<=a
    . rw [if_pos hle,if_neg (by omega)]
    . rw [if_neg hle]
lemma z30 {N:ℕ} (p:ℕ) (f:PS1 N) :
    z136 ((PowerSeries.X:PS2 N)^p*PowerSeries.C f)=T N^p*f:=by
  refine PowerSeries.ext fun n=>?_
  rw [z136,pCM]
  have hcoeff:∀ k:ℕ,PowerSeries.coeff k ((PowerSeries.X:PS2 N)^p*PowerSeries.C f) =
      if k=p then f else 0:=fun k=>by rw [mul_comm,z20]
  simp_rw [hcoeff]
  by_cases hpn:p<=n
  . have hnp:n=(n-p)+p:=by omega
    conv_rhs=>rw [hnp]
    rw [z41]
    rw [← Finset.sum_filter_add_sum_filter_not
      (antidiagonal n) (fun x=>x.1=p)]
    have hz :
        (∑ x ∈ (antidiagonal n).filter (fun x=>¬ x.1=p),
          PowerSeries.coeff x.2 (if x.1=p then f else 0))=0:=by
      refine fSZ fun x hx=>?_
      rw [if_neg (fMF.mp hx).2,map_zero]
    rw [hz,add_zero]
    have hsing:(antidiagonal n).filter (fun x=>x.1=p)={(p,n-p)}:=by
      ext x
      simp only [fMF,mem_antidiagonal,Finset.mem_singleton,
        Prod.ext_iff]
      omega
    rw [hsing,Finset.sum_singleton,if_pos rfl]
  . rw [z16 (by omega)]
    refine fSZ fun x hx=>?_
    have:=mem_antidiagonal.mp hx
    rw [if_neg (by omega),map_zero]
lemma z33 {N:ℕ} (M:PS2 N) :
    z97 M*V3 N =
      t1 N*t2 N*t3 N *
        ((t2 N-t3 N)*φ1 N (z136 M)
        - (t1 N-t3 N)*z141 N M
       +(t1 N-t2 N)*z145 N (z141 N M)):=by
  refine ext3 fun a b c=>?_
  let M':PS2 N:=∑ p ∈ fRg (a+1),(PowerSeries.X:PS2 N)^p*PowerSeries.C (PowerSeries.coeff p M)
  have hM'_coeff:∀ p≤ a,PowerSeries.coeff p M'=PowerSeries.coeff p M:=by
    intro p hp
    simp only [M',map_sum]
    have hterm:∀ k ∈ fRg (a+1),
        PowerSeries.coeff p ((PowerSeries.X:PS2 N)^k*PowerSeries.C (PowerSeries.coeff k M)) =
          if p=k then PowerSeries.coeff k M else 0:=fun k _=>by
      rw [mul_comm,z20]
    rw [fSC rfl hterm,Finset.sum_ite_eq,if_pos (fMR.mpr (by omega))]
  have hSD_eq:∀ a'≤ a,∀ b' c',z138 a' b' c' (z97 M)=z138 a' b' c' (z97 M'):=by
    intro a' ha' b' c'
    simp only [z97,z99]
    split_ifs
    . refine fSC rfl fun p hp=>?_
      rw [fMR] at hp
      rw [hM'_coeff p (by omega)]
    . rfl
  have hdiag_eq:∀ a'≤ a,PowerSeries.coeff a' (z136 M)=PowerSeries.coeff a' (z136 M'):=by
    intro a' ha'
    simp only [z136,pCM]
    refine fSC rfl fun x hx=>?_
    have:=mem_antidiagonal.mp hx
    rw [hM'_coeff x.1 (by omega)]
  have hev_eq:∀ a'≤ a,∀ b' c',z138 a' b' c' (z141 N M)=z138 a' b' c' (z141 N M'):=by
    intro a' ha' b' c'
    simp only [z50]
    split_ifs
    . rw [hM'_coeff a' ha']
    . rfl
  have hL_trunc:z138 a b c (z97 M*V3 N)=z138 a b c (z97 M'*V3 N) :=
    z12 hSD_eq
  have hR_trunc :
      z138 a b c (t1 N*t2 N*t3 N *
        ((t2 N-t3 N)*φ1 N (z136 M)-(t1 N-t3 N)*z141 N M +
          (t1 N-t2 N)*z145 N (z141 N M))) =
      z138 a b c (t1 N*t2 N*t3 N *
        ((t2 N-t3 N)*φ1 N (z136 M')-(t1 N-t3 N)*z141 N M' +
          (t1 N-t2 N)*z145 N (z141 N M'))):=by
    rw [mul_comm (t1 N*t2 N*t3 N),mul_comm (t1 N*t2 N*t3 N)]
    refine z12 fun a' ha' b' c'=>?_
    rw [z91,z85,z91,z85]
    refine congrArg₂ (·+·) (congrArg₂ (. - ·) ?_ ?_) ?_
    . rw [mul_comm (t2 N-t3 N),mul_comm (t2 N-t3 N)]
      exact z12 fun a'' ha'' b'' c''=>by
        simp only [z115];split_ifs;exact hdiag_eq a'' (by omega);rfl
    . rw [mul_comm (t1 N-t3 N),mul_comm (t1 N-t3 N)]
      exact z12 fun a'' ha'' b'' c''=>hev_eq a'' (by omega) b'' c''
    . rw [mul_comm (t1 N-t2 N),mul_comm (t1 N-t2 N)]
      exact z12 fun a'' ha'' b'' c''=>by
        rw [z54,z54];exact hev_eq a'' (by omega) c'' b''
  rw [hL_trunc,hR_trunc]
  suffices hglob:∀ (s:Finset ℕ) (g:ℕ->PS1 N),
      z97 (∑ p ∈ s,(PowerSeries.X:PS2 N)^p*PowerSeries.C (g p))*V3 N =
      t1 N*t2 N*t3 N *
        ((t2 N-t3 N)*φ1 N (z136 (∑ p ∈ s,(PowerSeries.X:PS2 N)^p*PowerSeries.C (g p)))
        - (t1 N-t3 N)*z141 N (∑ p ∈ s,(PowerSeries.X:PS2 N)^p*PowerSeries.C (g p))
       +(t1 N-t2 N)*z145 N (z141 N (∑ p ∈ s,(PowerSeries.X:PS2 N)^p*PowerSeries.C (g p)))) by
    exact congrArg (z138 a b c) (hglob (fRg (a+1)) (fun p=>PowerSeries.coeff p M))
  intro s g
  induction s using Finset.induction_on with
  | empty =>
    simp [z37,z74]
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp,z48,add_mul,z82,map_add,map_add,map_add,ih]
    have hmono :
        z97 ((PowerSeries.X:PS2 N)^p*PowerSeries.C (g p))*V3 N =
        t1 N*t2 N*t3 N *
          ((t2 N-t3 N)*φ1 N (z136 ((PowerSeries.X:PS2 N)^p*PowerSeries.C (g p)))
          - (t1 N-t3 N)*z141 N ((PowerSeries.X:PS2 N)^p*PowerSeries.C (g p))
         +(t1 N-t2 N)*z145 N (z141 N ((PowerSeries.X:PS2 N)^p*PowerSeries.C (g p)))):=by
      rw [z9,z30,mul_assoc,z75]
      have hev1:z141 N ((PowerSeries.X:PS2 N)^p*PowerSeries.C (g p)) =
          t1 N^p*φ2 N (g p):=by
        rw [← z149,<-z158,map_mul,map_pow,z62,z66]
      have hev2:z145 N (z141 N ((PowerSeries.X:PS2 N)^p*PowerSeries.C (g p))) =
          t1 N^p*φ3 N (g p):=by
        rw [hev1,map_mul,map_pow,z114,z110]
      rw [hev2,hev1,map_mul,map_pow]
      have alg:∀ {A:Type} [CommRing A] (tp s1 s2 s3 f1 f2 f3:A),
          tp*(s1*s2*s3*((s2-s3)*f1-(s1-s3)*f2+(s1-s2)*f3)) =
          s1*s2*s3*((s2-s3)*(tp*f1)-(s1-s3)*(tp*f2)+(s1-s2)*(tp*f3)) :=
        fun _ _ _ _ _ _ _=>by ring
      exact alg (t1 N^p) (t1 N) (t2 N) (t3 N) (φ1 N (g p)) (φ2 N (g p)) (φ3 N (g p))
    rw [hmono]
    have alg:∀ {A:Type} [CommRing A] (pp a b c x1 x2 y1 y2 z1 z2:A),
        pp*(a*x1-b*y1+c*z1)+pp*(a*x2-b*y2+c*z2) =
        pp*(a*(x1+x2)-b*(y1+y2)+c*(z1+z2)) :=
      fun _ _ _ _ _ _ _ _ _ _=>by ring
    exact alg (t1 N*t2 N*t3 N) (t2 N-t3 N) (t1 N-t3 N) (t1 N-t2 N) _ _ _ _ _ _
def z90 {N:ℕ} (M:PS2 N):PS3 N :=
 z142 N (z97 M)
def z103 {N:ℕ} (M:PS2 N):PS3 N :=
 z145 N (z90 M)
def z128 (N:ℕ):PS3 N :=
 z97 (z148 N)+z90 (z148 N)+z103 (z148 N)
  - z157 (z136 (z148 N))-z157 (T N^2*E'' N*z155 N)
lemma z6 (N a b c:ℕ) (ha:1<=a) (hb:1<=b) (hc:1<=c) :
    z138 a b c (z97 (z148 N)) =
      ∑ p ∈ z118 (a+b+c-1),F_comp p a • wtE N p:=by
  rw [z97,z99,if_pos ⟨ha,hb,hc⟩]
  have hterm:∀ k ∈ fRg a,
      PowerSeries.coeff (a-k+b+c-1) (PowerSeries.coeff k (z148 N)) =
      ∑ p ∈ z118 (a+b+c-1),∑ r ∈ fRg p.length,
        ∑ j ∈ fRg (p[r]?.getD 0),
          if (p.take r).sum+j=k then (((p[r]?.getD 0-(j+1):ℕ):ℚ) • wtE N p) else 0:=by
    intro k hk
    rw [fMR] at hk
    rw [z80]
    have hsum:k+(a-k+b+c-1)=a+b+c-1:=by omega
    rw [hsum]
  rw [fSC rfl hterm,Finset.sum_comm]
  refine fSC rfl fun p _=>?_
  rw [F_comp,Finset.sum_smul,Finset.sum_comm]
  refine fSC rfl fun r _=>?_
  rw [Finset.sum_smul,Finset.sum_comm]
  refine fSC rfl fun j _=>?_
  rw [Finset.sum_ite_eq]
  by_cases hlt:(p.take r).sum+j < a
  . rw [if_pos (fMR.mpr hlt),if_pos (by omega)]
  . rw [if_neg (by simp;omega),if_neg (by omega),zero_smul]
lemma z3 (N a b c:ℕ) (ha:1<=a) (hb:1<=b) (hc:1<=c) :
  z138 a b c (z157 (z136 (z148 N))) =
   ∑ p ∈ z118 (a+b+c-1),F_comp p p.sum • wtE N p:=by
 rw [z70,if_pos ⟨ha,hb,hc⟩,z136,pCM]
 let n:=a+b+c-1
 have hterm:∀ x ∈ antidiagonal n,
   PowerSeries.coeff x.2 (PowerSeries.coeff x.1 (z148 N)) =
   ∑ p ∈ z118 n,∑ r ∈ fRg p.length,∑ j ∈ fRg (p[r]?.getD 0),
    if (p.take r).sum+j=x.1 then (((p[r]?.getD 0-(j+1):ℕ):ℚ) • wtE N p) else 0:=by
  intro x hx
  rw [z80,mem_antidiagonal.mp hx]
 rw [fSC rfl hterm,Finset.sum_comm]
 refine fSC rfl fun p hp=>?_
 have hpsum:p.sum=n:=((z73 n p).mp hp).1
 rw [F_comp,Finset.sum_smul,Finset.sum_comm]
 refine fSC rfl fun r hr=>?_
 rw [Finset.sum_smul,Finset.sum_comm]
 refine fSC rfl fun j hj=>?_
 rw [fMR] at hr hj
 have hbound:(p.take r).sum+j+1<=p.sum:=by
  have hsplit:p=p.take r ++ (p[r]?.getD 0) :: p.drop (r+1):=by
   have hget:p[r]?.getD 0=p[r]:=by simp [hr]
   rw [hget]
   exact (List.take_append_drop r p).symm.trans (by rw [List.drop_eq_getElem_cons hr])
  have hs:=congrArg List.sum hsplit
  simp only [List.sum_append,List.sum_cons] at hs
  omega
 rw [if_pos hbound]
 rw [← Finset.sum_filter_add_sum_filter_not (antidiagonal n)
  (fun x=>(p.take r).sum+j=x.1)]
 have hz :
   (∑ x ∈ (antidiagonal n).filter (fun x=>¬ (p.take r).sum+j=x.1),
    if (p.take r).sum+j=x.1 then (((p[r]?.getD 0-(j+1):ℕ):ℚ) • wtE N p) else 0)=0:=by
  refine fSZ fun x hx=>if_neg (fMF.mp hx).2
 rw [hz,add_zero]
 have hsing:(antidiagonal n).filter (fun x=>(p.take r).sum+j=x.1) =
   {((p.take r).sum+j,n-((p.take r).sum+j))}:=by
  ext x
  simp only [fMF,mem_antidiagonal,Finset.mem_singleton,
   Prod.ext_iff]
  omega
 rw [hsing,Finset.sum_singleton,if_pos rfl]
lemma z46 (N a b c:ℕ) (ha:1<=a) (hb:1<=b) (hc:1<=c) :
  z138 a b c (z128 N) =
   ∑ p ∈ z118 (a+b+c-1),
    (chwWeight p*(F_comp p a+F_comp p b+F_comp p c-F_comp p p.sum-F_comp p 1)) •
     (p.map (e N)).prod:=by
 rw [z128,z85,z85,z91,z91,
  z103,z90,z54,z53,z53]
 rw [z6 N a b c ha hb hc,
  z6 N b a c hb ha hc,
  z6 N c a b hc ha hb,
  z3 N a b c ha hb hc,
  z70,if_pos ⟨ha,hb,hc⟩,z29]
 have hab:b+a+c-1=a+b+c-1:=by omega
 have hac:c+a+b-1=a+b+c-1:=by omega
 rw [hab,hac,<-fSA,<-fSA,
 <-fSS,<-fSS]
 refine fSC rfl fun p _=>?_
 rw [← add_smul,<-add_smul,<-sub_smul,<-sub_smul,wtE,smul_smul,mul_comm]
lemma z32 {A:Type*} [CommRing A]
  (t1 t2 t3 E1 E2 E3 Ep1 Ep2 Ep3 Epp1 Epp2 Epp3 D1 D2 D3 G1 G2 G3
   M12 M21 M13 M31 M23 M32 R:A)
  (hD1:D1=E1-t1*Ep1) (hD2:D2=E2-t2*Ep2) (hD3:D3=E3-t3*Ep3)
  (hDG1:D1*G1=1) (hDG2:D2*G2=1) (hDG3:D3*G3=1)
  (hRV:R*((t1-t2)*(t1-t3)*(t2-t3)) =
   t1*t2*t3 *
    ((t2-t3)*(M21+M31-t1^2*Epp1*G1)
    - (t1-t3)*(M12+M32-t2^2*Epp2*G2)
   +(t1-t2)*(M13+M23-t3^2*Epp3*G3)))
  (hM12:M12*D1*D2*(t2-t1)^2=z120 t1 t2 E1 E2 Ep1 Ep2 Epp2)
  (hM21:M21*D2*D1*(t1-t2)^2=z120 t2 t1 E2 E1 Ep2 Ep1 Epp1)
  (hM13:M13*D1*D3*(t3-t1)^2=z120 t1 t3 E1 E3 Ep1 Ep3 Epp3)
  (hM31:M31*D3*D1*(t1-t3)^2=z120 t3 t1 E3 E1 Ep3 Ep1 Epp1)
  (hM23:M23*D2*D3*(t3-t2)^2=z120 t2 t3 E2 E3 Ep2 Ep3 Epp3)
  (hM32:M32*D3*D2*(t2-t3)^2=z120 t3 t2 E3 E2 Ep3 Ep2 Epp2) :
  R*(E1*E2*E3*D1*D2*D3*((t1-t2)*(t1-t3)*(t2-t3))^3) =
   t1*t2*t3*z116 t1 t2 t3 E1 E2 E3 Ep1 Ep2 Ep3 Epp1 Epp2 Epp3:=by
 let V:=(t1-t2)*(t1-t3)*(t2-t3)
 have h1 :
   R*(E1*E2*E3*D1*D2*D3*V^3) =
   E1*E2*E3*D1*D2*D3*V^2*(R*V):=by ring
 rw [h1,hRV]
 have h2 :
   E1*E2*E3*D1*D2*D3*V^2 *
    (t1*t2*t3 *
     ((t2-t3)*(M21+M31-t1^2*Epp1*G1)
     - (t1-t3)*(M12+M32-t2^2*Epp2*G2)
    +(t1-t2)*(M13+M23-t3^2*Epp3*G3))) =
   t1*t2*t3*(E1*E2*E3 *
    ((t2-t3) *
     (D3*(t1-t3)^2*(t2-t3)^2*(M21*D2*D1*(t1-t2)^2)
    +D2*(t1-t2)^2*(t2-t3)^2*(M31*D3*D1*(t1-t3)^2)
     - D2*D3*V^2*t1^2*Epp1*(D1*G1))
    - (t1-t3) *
     (D3*(t1-t3)^2*(t2-t3)^2*(M12*D1*D2*(t2-t1)^2)
    +D1*(t1-t2)^2*(t1-t3)^2*(M32*D3*D2*(t2-t3)^2)
     - D1*D3*V^2*t2^2*Epp2*(D2*G2))
   +(t1-t2) *
     (D2*(t1-t2)^2*(t2-t3)^2*(M13*D1*D3*(t3-t1)^2)
    +D1*(t1-t2)^2*(t1-t3)^2*(M23*D2*D3*(t3-t2)^2)
     - D1*D2*V^2*t3^2*Epp3*(D3*G3)))):=by
  dsimp only [V];ring
 rw [h2,hM12,hM21,hM13,hM31,hM23,hM32,hDG1,hDG2,hDG3,z116,hD1,hD2,hD3]
 dsimp only [V];ring
lemma z18 (N:ℕ) :
  z128 N*z151 N =
   t1 N*t2 N*t3 N *
    z116 (t1 N) (t2 N) (t3 N)
     (φ1 N (E N)) (φ2 N (E N)) (φ3 N (E N))
     (φ1 N (E' N)) (φ2 N (E' N)) (φ3 N (E' N))
     (φ1 N (E'' N)) (φ2 N (E'' N)) (φ3 N (E'' N)):=by
 let M12:=z141 N (z148 N)
 let M21:=z142 N M12
 let M13:=z145 N M12
 let M23:=z142 N M13
 let M31:=z145 N M21
 let M32:=z145 N M23
 have hp12_V:z142 N (V3 N)=-V3 N:=by
  rw [V3,map_mul,map_mul,map_sub,map_sub,map_sub,z112,z111,z106]
  have alg:∀ {A:Type} [CommRing A] (a b c:A),
    (b-a)*(b-c)*(a-c)=-((a-b)*(a-c)*(b-c)):=fun _ _ _=>by ring
  exact alg (t1 N) (t2 N) (t3 N)
 have hp23_V:z145 N (V3 N)=-V3 N:=by
  rw [V3,map_mul,map_mul,map_sub,map_sub,map_sub,z114,z110,z108]
  have alg:∀ {A:Type} [CommRing A] (a b c:A),
    (a-c)*(a-b)*(c-b)=-((a-b)*(a-c)*(b-c)):=fun _ _ _=>by ring
  exact alg (t1 N) (t2 N) (t3 N)
 have hS1:z97 (z148 N)*V3 N =
   t1 N*t2 N*t3 N *
    ((t2 N-t3 N)*φ1 N (z136 (z148 N))-(t1 N-t3 N)*M12+(t1 N-t2 N)*M13) :=
  z33 (z148 N)
 have hS2:z90 (z148 N)*V3 N =
   t1 N*t2 N*t3 N *
    ((t2 N-t3 N)*M21-(t1 N-t3 N)*φ2 N (z136 (z148 N))+(t1 N-t2 N)*M23):=by
  have h:=congrArg (z142 N) hS1
  simp only [map_mul,map_add,map_sub,z112,z111,z106,hp12_V] at h
  have alg:∀ {A:Type} [CommRing A] (S V s1 s2 s3 d m21 m23:A),
    S*-V=s2*s1*s3*((s1-s3)*d-(s2-s3)*m21+(s2-s1)*m23) →
    S*V=s1*s2*s3*((s2-s3)*m21-(s1-s3)*d+(s1-s2)*m23) :=
   fun _ _ _ _ _ _ _ _ hh=>by linear_combination -hh
  exact alg (z90 (z148 N)) (V3 N) (t1 N) (t2 N) (t3 N)
   (φ2 N (z136 (z148 N))) M21 M23 h
 have hS3:z103 (z148 N)*V3 N =
   t1 N*t2 N*t3 N *
    ((t2 N-t3 N)*M31-(t1 N-t3 N)*M32+(t1 N-t2 N)*φ3 N (z136 (z148 N))):=by
  have h:=congrArg (z145 N) hS2
  simp only [map_mul,map_add,map_sub,z114,z110,z108,hp23_V] at h
  have alg:∀ {A:Type} [CommRing A] (S V s1 s2 s3 d m31 m32:A),
    S*-V=s1*s3*s2*((s3-s2)*m31-(s1-s2)*d+(s1-s3)*m32) →
    S*V=s1*s2*s3*((s2-s3)*m31-(s1-s3)*m32+(s1-s2)*d) :=
   fun _ _ _ _ _ _ _ _ hh=>by linear_combination -hh
  exact alg (z103 (z148 N)) (V3 N) (t1 N) (t2 N) (t3 N)
   (φ3 N (z136 (z148 N))) M31 M32 h
 have hDdiag:=z75 (z136 (z148 N))
 have hDF1:=z75 (T N^2*E'' N*z155 N)
 simp only [map_mul,map_pow] at hDF1
 have hRV:z128 N*V3 N =
   t1 N*t2 N*t3 N *
    ((t2 N-t3 N)*(M21+M31-t1 N^2*φ1 N (E'' N)*φ1 N (z155 N))
    - (t1 N-t3 N)*(M12+M32-t2 N^2*φ2 N (E'' N)*φ2 N (z155 N))
   +(t1 N-t2 N)*(M13+M23-t3 N^2*φ3 N (E'' N)*φ3 N (z155 N))):=by
  rw [z128]
  have alg:∀ {A:Type} [CommRing A]
    (S1 S2 S3 Dd Df V s1 s2 s3 d1 d2 d3 f1 f2 f3 m12 m21 m13 m31 m23 m32:A),
    S1*V=s1*s2*s3*((s2-s3)*d1-(s1-s3)*m12+(s1-s2)*m13) →
    S2*V=s1*s2*s3*((s2-s3)*m21-(s1-s3)*d2+(s1-s2)*m23) →
    S3*V=s1*s2*s3*((s2-s3)*m31-(s1-s3)*m32+(s1-s2)*d3) →
    Dd*V=s1*s2*s3*((s2-s3)*d1-(s1-s3)*d2+(s1-s2)*d3) →
    Df*V=s1*s2*s3*((s2-s3)*f1-(s1-s3)*f2+(s1-s2)*f3) →
    (S1+S2+S3-Dd-Df)*V =
    s1*s2*s3 *
     ((s2-s3)*(m21+m31-f1)-(s1-s3)*(m12+m32-f2)+(s1-s2)*(m13+m23-f3)) :=
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5=>by
    linear_combination h1+h2+h3-h4-h5
  exact alg (z97 (z148 N)) (z90 (z148 N)) (z103 (z148 N))
   (z157 (z136 (z148 N))) (z157 (T N^2*E'' N*z155 N)) (V3 N)
   (t1 N) (t2 N) (t3 N)
   (φ1 N (z136 (z148 N))) (φ2 N (z136 (z148 N))) (φ3 N (z136 (z148 N)))
   (t1 N^2*φ1 N (E'' N)*φ1 N (z155 N))
   (t2 N^2*φ2 N (E'' N)*φ2 N (z155 N))
   (t3 N^2*φ3 N (E'' N)*φ3 N (z155 N))
   M12 M21 M13 M31 M23 M32 hS1 hS2 hS3 hDdiag hDF1
 have hM12:M12*φ1 N (D N)*φ2 N (D N)*(t2 N-t1 N)^2 =
   z120 (t1 N) (t2 N) (φ1 N (E N)) (φ2 N (E N)) (φ1 N (E' N)) (φ2 N (E' N)) (φ2 N (E'' N)):=by
  have h:=congrArg (z141 N) (z57 N)
  simp only [z120,map_mul,map_add,map_sub,map_pow,z62,z66] at h ⊢
  exact h
 have hM21:M21*φ2 N (D N)*φ1 N (D N)*(t1 N-t2 N)^2 =
   z120 (t2 N) (t1 N) (φ2 N (E N)) (φ1 N (E N)) (φ2 N (E' N)) (φ1 N (E' N)) (φ1 N (E'' N)):=by
  have h:=congrArg (z142 N) hM12
  simp only [z120,map_mul,map_add,map_sub,map_pow,z112,z111] at h ⊢
  exact h
 have hM13:M13*φ1 N (D N)*φ3 N (D N)*(t3 N-t1 N)^2 =
   z120 (t1 N) (t3 N) (φ1 N (E N)) (φ3 N (E N)) (φ1 N (E' N)) (φ3 N (E' N)) (φ3 N (E'' N)):=by
  have h:=congrArg (z145 N) hM12
  simp only [z120,map_mul,map_add,map_sub,map_pow,z114,z110] at h ⊢
  exact h
 have hM31:M31*φ3 N (D N)*φ1 N (D N)*(t1 N-t3 N)^2 =
   z120 (t3 N) (t1 N) (φ3 N (E N)) (φ1 N (E N)) (φ3 N (E' N)) (φ1 N (E' N)) (φ1 N (E'' N)):=by
  have h:=congrArg (z145 N) hM21
  simp only [z120,map_mul,map_add,map_sub,map_pow,z114,z110] at h ⊢
  exact h
 have hM23:M23*φ2 N (D N)*φ3 N (D N)*(t3 N-t2 N)^2 =
   z120 (t2 N) (t3 N) (φ2 N (E N)) (φ3 N (E N)) (φ2 N (E' N)) (φ3 N (E' N)) (φ3 N (E'' N)):=by
  have h:=congrArg (z142 N) hM13
  simp only [z120,map_mul,map_add,map_sub,map_pow,z112,z106] at h ⊢
  exact h
 have hM32:M32*φ3 N (D N)*φ2 N (D N)*(t2 N-t3 N)^2 =
   z120 (t3 N) (t2 N) (φ3 N (E N)) (φ2 N (E N)) (φ3 N (E' N)) (φ2 N (E' N)) (φ2 N (E'' N)):=by
  have h:=congrArg (z145 N) hM23
  simp only [z120,map_mul,map_add,map_sub,map_pow,z110,z108] at h ⊢
  exact h
 rw [z151]
 exact z32 (t1 N) (t2 N) (t3 N)
  (φ1 N (E N)) (φ2 N (E N)) (φ3 N (E N))
  (φ1 N (E' N)) (φ2 N (E' N)) (φ3 N (E' N))
  (φ1 N (E'' N)) (φ2 N (E'' N)) (φ3 N (E'' N))
  (φ1 N (D N)) (φ2 N (D N)) (φ3 N (D N))
  (φ1 N (z155 N)) (φ2 N (z155 N)) (φ3 N (z155 N))
  M12 M21 M13 M31 M23 M32 (z128 N)
  (by simp [D]) (by simp [D]) (by simp [D])
  (by rw [← map_mul,z129,map_one])
  (by rw [← map_mul,z129,map_one])
  (by rw [← map_mul,z129,map_one])
  hRV hM12 hM21 hM13 hM31 hM23 hM32
lemma z61 (N:ℕ):z151 N≠0:=by
 have hE1:φ1 N (E N)≠0:=((z117 N).map (φ1 N)).ne_zero
 have hE2:φ2 N (E N)≠0:=((z117 N).map (φ2 N)).ne_zero
 have hE3:φ3 N (E N)≠0:=((z117 N).map (φ3 N)).ne_zero
 have hD1:φ1 N (D N)≠0:=((z121 N).map (φ1 N)).ne_zero
 have hD2:φ2 N (D N)≠0:=((z121 N).map (φ2 N)).ne_zero
 have hD3:φ3 N (D N)≠0:=((z121 N).map (φ3 N)).ne_zero
 have hV:V3 N≠0:=by
  rw [V3]
  exact mul_ne_zero (mul_ne_zero (z23 N) (z21 N)) (z26 N)
 rw [z151]
 exact mul_ne_zero
  (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hE1 hE2) hE3) hD1) hD2) hD3)
  (pow_ne_zero 3 hV)
lemma z14 (N:ℕ):z137 N=z128 N:=by
 have hmul:z137 N*z151 N=z128 N*z151 N:=by
  rw [z27,z18,z22]
 exact mul_right_cancel₀ (z61 N) hmul
theorem chw_comp_expansion (a b c:ℕ) (hba:b<=a) (hcb:c<=b) (hb:2<=b) (hc:1<=c) :
  OMA.S_arxiv_2405_01166.chromSymm (OMA.S_arxiv_2405_01166.theta a b c) (a+b+c-1) =
   ∑ l:Nat.Partition (a+b+c-1),
    chwCoeff a b c l • OMA.S_arxiv_2405_01166.eProd (a+b+c-1) l:=by
 have _:=hcb
 have ha:1<=a:=by omega
 have hb1:1<=b:=by omega
 have hcoeff:=congrArg (z138 a b c) (z14 (a+b+c-1))
 rw [z47 _ a b c ha hb1 hc,z46 _ a b c ha hb1 hc] at hcoeff
 rw [z15 (a+b+c-1) a b c hba hb hc,hcoeff]
 symm
 exact z0 (a+b+c-1) (a+b+c-1)
  (fun p=>chwWeight p*(F_comp p a+F_comp p b+F_comp p c-F_comp p p.sum-F_comp p 1))
end
end OMA.P_arxiv_2405_01166.H1

namespace OMA.P_arxiv_2405_01166.H2Core
open Finset
abbrev R:=ℚ
abbrev Fi:=Fin
abbrev Fs:=Finset
abbrev E(m:ℕ):=Equiv.Perm (Fi m)
abbrev G(m:ℕ):Fs (Fi m):=univ
lemma J{α β:Type*}[AddCommMonoid β]{s:Fs α}{f g:α->β}(h:∀x∈s,f x=g x):∑x∈s,f x=∑x∈s,g x:=sum_congr rfl h
abbrev Mf{α}{s:Fs α}{p:α->Prop}[DecidablePred p]{a}(h:a∈s.filter p):=mem_filter.mp h
abbrev Mg{n a}(h:a∈range n):=mem_range.mp h
abbrev Mp{α}{s t:Fs α}(h:t∈s.powerset):=mem_powerset.mp h
alias Aa:=Finset.sum_add_distrib
alias Ab:=Finset.sum_sub_distrib
alias Ac:=Finset.mul_sum
alias Ad:=smul_eq_mul
alias Ae:=mul_le_mul_of_nonneg_left
alias Af:=Nat.cast_sub
alias Ag:=Nat.cast_add
alias Ah:=Nat.cast_one
alias Ai:=Nat.cast_sum
alias Aj:=Nat.factorial_succ
alias Ak:=Nat.add_sub_cancel
alias Al:=Nat.sub_add_cancel
alias Am:=Nat.zero_le
alias An:=Nat.lt_succ_of_le
alias Ao:=Function.comp_apply
alias Ap:=Equiv.sum_comp
alias Aq:=Equiv.apply_symm_apply
alias Ar:=Finset.mem_univ
alias Au:=Finset.subset_univ
alias Av:=Finset.sum_eq_zero
alias Aw:=Finset.sum_nonneg
alias Ax:=Finset.sum_le_sum
alias Ay:=Finset.sum_range_succ
alias Az:=Finset.sum_range_add
alias Ba:=Finset.sum_fiberwise_of_maps_to
alias Bb:=Finset.powersetCard_eq_filter
alias Bc:=Finset.card_powersetCard
alias Bd:=Finset.card_univ
alias Be:=Fintype.card_fin
alias Bf:=Fintype.card_perm
alias Bg:=Finset.card_range
alias Bh:=mul_nonneg
alias Bi:=sq_nonneg
alias Bj:=le_of_lt
alias Bk:=le_trans
alias Bl:=le_of_eq
alias Bm:=ne_of_gt
alias Bn:=mul_div_cancel_left₀
alias Bo:=List.headD_cons
alias Bp:=List.sum_cons
alias Bq:=List.length_ofFn
alias Br:=List.drop_succ_cons
alias Bs:=List.drop_zero
alias Bt:=max_eq_left
alias Bu:=max_eq_right
alias Bv:=Nat.choose_mul_factorial_mul_factorial
alias Bw:=Finset.sum_nbij'
alias Bx:=Finset.sum_sigma'
alias Bz:=Finset.sum_filter
alias Ca:=Finset.sum_comm
alias Cb:=Finset.mem_sigma
alias Cc:=Finset.mem_product
alias Cd:=Fin.sum_univ_succ
alias Ce:=Fin.cases_zero
alias Cf:=Fin.succ_injective
alias Cg:=add_zero
alias Ch:=zero_add
alias Ci:=mul_zero
alias Cj:=zero_mul
alias Ck:=sub_zero
alias Cl:=mul_assoc
alias Cm:=mul_comm
alias Cn:=if_pos
alias Co:=if_neg
alias Cp:=Finset.sum_const
alias Cq:=nsmul_eq_mul
def ae {m:ℕ} (d:Fi m->ℕ) (S:Fs (Fi m)) (t:ℤ):ℕ:=∑T∈S.powerset,if (∑i∈T,(d i:ℤ))<t then T.card.factorial*(S.card-T.card).factorial else 0
lemma e3 {m:ℕ} (d:Fi m->ℕ) (S:Fs (Fi m)) (t:ℤ) (ht:0<t):S.card.factorial+∑i∈S,ae d (S.erase i) (t-d i)=ae d S t:=by
 let H (T:Fs (Fi m)):=if (∑i∈T,(d i:ℤ))<t then (T.card-1).factorial*(S.card-T.card).factorial else 0
 have eq:∑i∈S,ae d (S.erase i) (t-d i)=∑T∈S.powerset,∑_i∈T,H T:=by
  unfold ae;rw[Bx,Bx]
  refine Bw (fun p=>⟨insert p.1 p.2,p.1⟩) (fun p=>⟨p.2,p.1.erase p.2⟩) ?_ ?_ ?_ ?_ ?_
  . rintro ⟨i,T⟩ h;simp only[Cb,mem_powerset,subset_erase] at h
    exact mem_sigma.mpr ⟨mem_powerset.mpr (insert_subset h.1 h.2.1),mem_insert_self ..⟩
  . rintro ⟨T,i⟩ h;simp only[Cb,mem_powerset] at h
    exact mem_sigma.mpr ⟨h.1 h.2,mem_powerset.mpr (erase_subset_erase _ h.1)⟩
  . rintro ⟨i,T⟩ h;simp only[Cb,mem_powerset,subset_erase] at h;dsimp;rw[erase_insert h.2.2]
  . rintro ⟨T,i⟩ h;simp only[Cb,mem_powerset] at h;dsimp;rw[insert_erase h.2]
  . rintro ⟨i,T⟩ h;simp only[Cb,mem_powerset,subset_erase] at h;dsimp[H]
    rw[sum_insert h.2.2,card_erase_of_mem h.1,card_insert_of_notMem h.2.2,Ak,show S.card-1-T.card=S.card-(T.card+1) by omega]
    split_ifs <;> first | rfl | omega
 rw[eq,show S.card.factorial=∑T∈S.powerset,if T=∅ then S.card.factorial else 0 by simp,<- Aa]
 unfold ae;refine J fun T _=>?_
 by_cases h:T=∅
 . subst T;simp[ht]
 . have v0:0<T.card:=card_pos.mpr (nonempty_iff_ne_empty.mpr h)
   have hf:T.card.factorial=T.card*(T.card-1).factorial:=by
    simpa [Al v0] using Aj (T.card-1)
   simp only[Co h,Ch,Cp,Ad,H,hf];split <;> simp[Cl]
lemma dl {m:ℕ} (d:Fi m->ℕ) (S:Fs (Fi m)) (t:ℤ):∑i∈S,ae d (S.erase i) t<=ae d S t:=by
 let H (T:Fs (Fi m)):=if (∑i∈T,(d i:ℤ))<t then T.card.factorial*(S.card-T.card-1).factorial else 0
 have eq:∑i∈S,ae d (S.erase i) t=∑T∈S.powerset,∑_i∈S \ T,H T:=by
  unfold ae;rw[Bx,Bx]
  refine Bw (fun p=>⟨p.2,p.1⟩) (fun p=>⟨p.2,p.1⟩) ?_ ?_ (fun _ _=>rfl) (fun _ _=>rfl) ?_
  . rintro ⟨i,T⟩ h;simp only[Cb,mem_powerset,subset_erase] at h
    exact mem_sigma.mpr ⟨mem_powerset.mpr h.2.1,mem_sdiff.mpr ⟨h.1,h.2.2⟩⟩
  . rintro ⟨T,i⟩ h;simp only[Cb,mem_powerset,mem_sdiff] at h
    exact mem_sigma.mpr ⟨h.2.1,mem_powerset.mpr (subset_erase.mpr ⟨h.1,h.2.2⟩)⟩
  . rintro ⟨i,T⟩ h;simp only[Cb] at h;dsimp[H]
    rw[card_erase_of_mem h.1,show S.card-1-T.card=S.card-T.card-1 by omega]
 rw[eq];unfold ae;refine Ax fun T hT=>?_
 rw[Cp,Ad,card_sdiff_of_subset (Mp hT)];dsimp[H];split
 . by_cases h:0<S.card-T.card
   . have hf:(S.card-T.card).factorial=(S.card-T.card)*(S.card-T.card-1).factorial:=by
      simpa [Al h] using Aj (S.card-T.card-1)
     rw[hf];exact Bl (by ac_rfl)
   . simp[show S.card-T.card=0 by omega]
 . simp
lemma d0 {m:ℕ} (d:Fi m->ℕ) (S:Fs (Fi m)) (x y z:ℤ) (hs:(∑i∈S,(d i:ℤ))<x+y+z):(S.card+1).factorial<=ae d S x+ae d S y+ae d S z:=by
 induction S using Finset.strongInductionOn generalizing x y z with
 | _ S ih =>
  have step (u v w:ℤ) (hu:0<u) (hsum:(∑i∈S,(d i:ℤ))<u+v+w):(S.card+1).factorial<=ae d S u+ae d S v+ae d S w:=by
   have h:∑_i∈S,S.card.factorial<=∑i∈S,(ae d (S.erase i) (u-d i)+ae d (S.erase i) v+ae d (S.erase i) w):=Ax fun i hi=>by
    have he:(S.erase i).card+1=S.card:=by
     rw[card_erase_of_mem hi,Al (card_pos.mpr ⟨i,hi⟩)]
    have hh:=ih (S.erase i) (erase_ssubset hi) (u-d i) v w (by rw[sum_erase_eq_sub hi];omega);rwa [he] at hh
   rw[Cp,Ad,Aa,Aa] at h;rw[Aj,add_mul,one_mul];have h1:=e3 d S u hu;have h2:=dl d S v;have h3:=dl d S w;omega
  have hn:0<=∑i∈S,(d i:ℤ):=Aw fun _ _=>by positivity
  by_cases hx:0<x
  . exact step x y z hx hs
  by_cases hy:0<y
  . have:=step y x z hy (by omega);omega
  . have:=step z x y (by omega) (by omega);omega
lemma cw {m:ℕ} (i:Fi m) (T:Fs (Fi m)) (hT:T⊆univ.erase i):(univ.filter (fun s:E m=>univ.filter (fun j=>s.symm j<s.symm i)=T)).card=T.card.factorial*(m-1-T.card).factorial:=by
  classical
  have ve:i ∉ T:=fun h=>(mem_erase.mp (hT h)).1 rfl;let U:Fs (Fi m):=(univ.erase i) \ T;have vd:i ∉ U:=fun h=>(mem_erase.mp (mem_sdiff.mp h).1).1 rfl
  have vg:T.card < m:=by
    have h1:=card_le_card hT;rw[card_erase_of_mem (Ar i),Bd,Be] at h1;have:=Fin.pos i;omega
  have v7:U.card=m-1-T.card:=by
    rw[card_sdiff_of_subset hT,card_erase_of_mem (Ar i),Bd,Be]
  let pos:Fi m:=⟨T.card,vg⟩;let A:Fs (Fi m):=univ.filter (fun k:Fi m=>k<pos);let B:Fs (Fi m):=univ.filter (fun k:Fi m=>pos<k);let v9:=univ.filter (fun s:E m=>univ.filter (fun j=>s.symm j<s.symm i)=T)
  have v6:∀s∈v9,s.symm i=pos:=fun s hσ=>by
    have v5:univ.filter (fun j=>s.symm j<s.symm i)=T:=(Mf hσ).2
    have h1:univ.filter (fun j=>s.symm j<s.symm i)=(Iio (s.symm i)).map s.toEmbedding:=by
      ext j;simp only[mem_filter,Ar,true_and,mem_map,mem_Iio,Equiv.coe_toEmbedding];exact ⟨fun h=>⟨s.symm j,h,by simp⟩,fun ⟨k,hk,h⟩=>h ▸ by simpa using hk⟩
    have hc:T.card=(s.symm i).val:=(by rw[<- v5,h1,card_map,Fin.card_Iio]);exact Fin.ext hc.symm
  have vf:Nonempty ({s:E m // s∈v9}≃((A≃T) × (B≃U))):=by
    refine ⟨{
      toFun:=fun ⟨s,hσ⟩=>by
        have v5:univ.filter (fun j=>s.symm j<s.symm i)=T:=(Mf hσ).2;have v3:=v6 s hσ;have hA:∀k∈A,s k∈T:=fun k hk=>by rw[<- v5,mem_filter];exact ⟨Ar _,by simpa [A,v3] using (Mf hk).2⟩
        have vl:∀j∈T,s.symm j∈A:=fun j hj=>by rw[<- v5,mem_filter] at hj;exact mem_filter.mpr ⟨Ar _,by rw[<- v3];exact hj.2⟩
        have hB:∀k∈B,s k∈U:=fun k hk=>by
          have vb:pos<k:=(Mf hk).2;refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h=>Bm vb (by rw[<- v3,<- h];simp),Ar _⟩,fun v2=>?_⟩;rw[<- v5,mem_filter,Equiv.symm_apply_apply,v3] at v2;exact not_lt.mpr (Bj vb) v2.2
        have vm:∀j∈U,s.symm j∈B:=fun j hj=>by
          obtain ⟨hje,hjnotT⟩:=mem_sdiff.mp hj;rw[<- v5,mem_filter] at hjnotT
          have v0:pos<s.symm j:=by
            rw[<- v3];exact lt_of_le_of_ne (not_lt.mp fun h=>hjnotT ⟨Ar _,h⟩) (Ne.symm fun h=>(mem_erase.mp hje).1 (s.symm.injective h))
          exact mem_filter.mpr ⟨Ar _,v0⟩
        exact (⟨fun k=>⟨s k.1,hA k.1 k.2⟩,fun j=>⟨s.symm j.1,vl j.1 j.2⟩,fun k=>Subtype.ext (s.symm_apply_apply k.1),fun j=>Subtype.ext (s.apply_symm_apply j.1)⟩,⟨fun k=>⟨s k.1,hB k.1 k.2⟩,fun j=>⟨s.symm j.1,vm j.1 j.2⟩,fun k=>Subtype.ext (s.symm_apply_apply k.1),fun j=>Subtype.ext (s.apply_symm_apply j.1)⟩)
      invFun:=fun ⟨eA,eB⟩=>by
        let f:Fi m->Fi m:=fun k =>
          if v0:k<pos then (eA ⟨k,mem_filter.mpr ⟨Ar _,v0⟩⟩).1
          else if v1:pos<k then (eB ⟨k,mem_filter.mpr ⟨Ar _,v1⟩⟩).1 else i
        let g:Fi m->Fi m:=fun j =>
          if v2:j∈T then (eA.symm ⟨j,v2⟩).1 else if v4:j∈U then (eB.symm ⟨j,v4⟩).1 else pos
        have vk:Function.LeftInverse g f:=fun k=>by
          by_cases v0:k<pos
          . rw[show f k=(eA ⟨k,mem_filter.mpr ⟨Ar _,v0⟩⟩).1 by simp[f,v0]]
            simp only[g,dif_pos (eA _).2];exact congrArg Subtype.val (eA.symm_apply_apply _)
          . by_cases v1:pos<k
            . rw[show f k=(eB ⟨k,mem_filter.mpr ⟨Ar _,v1⟩⟩).1 by simp[f,v0,v1]]
              have hm:=(eB ⟨k,mem_filter.mpr ⟨Ar _,v1⟩⟩).2;simp only[g,dif_neg (mem_sdiff.mp hm).2,dif_pos hm];exact congrArg Subtype.val (eB.symm_apply_apply _)
            . rw[show f k=i by simp[f,v0,v1]];simp only[g,dif_neg ve,dif_neg vd]
              exact le_antisymm (not_lt.mp v0) (not_lt.mp v1)
        have vh:Function.RightInverse g f:=fun j=>by
          by_cases v2:j∈T
          . rw[show g j=(eA.symm ⟨j,v2⟩).1 by simp[g,v2]]
            simp only[f,dif_pos (Mf (eA.symm ⟨j,v2⟩).2).2];exact congrArg Subtype.val (eA.apply_symm_apply _)
          . by_cases v4:j∈U
            . rw[show g j=(eB.symm ⟨j,v4⟩).1 by simp[g,v2,v4]]
              have v1:=(Mf (eB.symm ⟨j,v4⟩).2).2;simp only[f,dif_neg (not_lt.mpr (Bj v1)),dif_pos v1];exact congrArg Subtype.val (eB.apply_symm_apply _)
            . rw[show g j=pos by simp[g,v2,v4]];simp only[f,dif_neg (lt_irrefl pos)]
              by_contra hne;exact v4 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm hne,Ar _⟩,v2⟩)
        let s:E m:=⟨f,g,vk,vh⟩;refine ⟨s,mem_filter.mpr ⟨Ar _,?_⟩⟩;have hσi:s.symm i=pos:=(by show g i=pos;simp[g,ve,vd]);ext j;simp only[mem_filter,Ar,true_and,hσi];refine ⟨fun v0=>by_contra fun hjnotT=>?_,fun v2=>?_⟩
        . change g j<pos at v0
          by_cases v4:j∈U
          . rw[show g j=(eB.symm ⟨j,v4⟩).1 by simp[g,hjnotT,v4]] at v0
            exact lt_asymm v0 (Mf (eB.symm ⟨j,v4⟩).2).2
          . rw[show g j=pos by simp[g,hjnotT,v4]] at v0;exact lt_irrefl _ v0
        . change g j<pos;rw[show g j=(eA.symm ⟨j,v2⟩).1 by simp[g,v2]]
          exact (Mf (eA.symm ⟨j,v2⟩).2).2
      left_inv:=fun ⟨s,hσ⟩=>by
        apply Subtype.ext;ext k;have v3:=v6 s hσ;dsimp
        by_cases v0:k<pos
        . simp[v0]
        . by_cases v1:pos<k
          . simp[v0,v1]
          . simp[le_antisymm (not_lt.mp v1) (not_lt.mp v0),<- v3]
      right_inv:=fun ⟨eA,eB⟩=>by
        ext k
        . dsimp;simp[(Mf k.2).2]
        . dsimp;have v1:=(Mf k.2).2;simp[not_lt.mpr (Bj v1),v1] }⟩
  have v8:=Fintype.card_congr vf.some;rw[Fintype.card_coe,Fintype.card_prod] at v8;have vc:A.card=T.card:=(by rw[show A=Iio pos by ext k;simp[A],Fin.card_Iio]);have va:B.card=m-1-T.card:=(by rw[show B=Ioi pos by ext k;simp[B],Fin.card_Ioi])
  have vj:Fintype.card (A≃T)=T.card.factorial:=by
    rw[Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq (by simp[vc]:Fintype.card A=Fintype.card T)) (Equiv.refl T)),Bf,Fintype.card_coe]
  have vi:Fintype.card (B≃U)=(m-1-T.card).factorial:=by
    rw[Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq (by simp[va,v7]:Fintype.card B=Fintype.card U)) (Equiv.refl U)),Bf,Fintype.card_coe,v7]
  rw[v8,vj,vi]
lemma b6 {m:ℕ} (i:Fi m) (F:Fs (Fi m)->R):(∑p:E m,F (univ.filter (fun j:Fi m=>p.symm j<p.symm i)))=∑T∈(univ.erase i).powerset,((T.card.factorial*(m-1-T.card).factorial:ℕ):R)*F T:=by
 classical
 rw[<- Ba (s:=(univ:Fs (E m))) (t:=(univ.erase i).powerset) (g:=fun p=>univ.filter (fun j=>p.symm j<p.symm i)) (fun p _=>mem_powerset.mpr fun j hj=>mem_erase.mpr ⟨fun h=>by subst h;exact lt_irrefl _ (Mf hj).2,Ar _⟩)]
 refine J fun T hT=>?_
 rw[J fun p hσ=>by rw[(Mf hσ).2],Cp,Cq,cw i T (Mp hT)]
lemma az {m:ℕ} (d:Fi m->ℕ) (i:Fi m) (f:ℕ->R):(∑s:E m,f (∑k∈univ.filter (fun k:Fi m=>k<s.symm i),d (s k)))=∑T∈(univ.erase i).powerset,((T.card.factorial*(m-1-T.card).factorial:ℕ):R)*f (∑j∈T,d j):=by
 rw[<- b6 i (fun T=>f (∑j∈T,d j))]
 refine J fun s _=>congrArg f ?_
 exact Bw (fun k=>s k) (fun j=>s.symm j) (fun k hk=>by simp only[mem_filter,Ar,true_and] at hk ⊢;simpa using hk) (fun j hj=>by simp only[mem_filter,Ar,true_and] at hj ⊢;exact hj) (fun _ _=>by simp) (fun _ _=>by simp) (fun _ _=>rfl)
lemma ds (s:List ℕ) (p:E s.length):(List.ofFn (s.get∘p)).Perm s:=by
 classical
 rw[List.perm_iff_count];intro x
 have hc:∀{m:ℕ} (g:Fi m->ℕ),(List.ofFn g).count x=(univ.filter (fun i:Fi m=>g i=x)).card:=by
  intro m g;rw[List.count_eq_length_filter]
  induction m with
  | zero=>simp
  | succ m ih =>
   rw[List.ofFn_succ,List.filter_cons,show (univ.filter (fun i:Fi (m+1)=>g i=x)).card=(if g 0=x then 1 else 0)+(univ.filter (fun i:Fi m=>g i.succ=x)).card by
    simp only[Finset.card_filter,Cd],<- ih (fun i=>g i.succ)]
   by_cases h0:g 0=x <;> simp[h0,add_comm]
 conv_rhs=>rw[(List.ofFn_get s).symm]
 rw[hc,hc];exact card_bij (fun i _=>p i) (fun i hi=>by simp only[mem_filter,Ar,true_and,Ao] at hi ⊢;exact hi) (fun _ _ _ _ h=>p.injective h) (fun j hj=>⟨p.symm j,mem_filter.mpr ⟨Ar _,by simpa using (Mf hj).2⟩,by simp⟩)
lemma c5 {p s:List ℕ} (h:p.Perm s):∃ t:E s.length,List.ofFn (s.get∘t)=p:=by
 induction h with
 | nil=>exact ⟨1,rfl⟩
 | @cons x l₁ l₂ _ ih =>
  obtain ⟨t,hτ⟩:=ih;refine ⟨⟨Fin.cases 0 (fun i=>(t i).succ),Fin.cases 0 (fun i=>(t.symm i).succ),fun i=>Fin.cases (by simp) (fun _=>by simp) i,fun i=>Fin.cases (by simp) (fun _=>by simp) i⟩,?_⟩
  show List.ofFn ((x :: l₂).get∘_)=x :: l₁;rw[List.ofFn_succ];congr 1
 | @swap x y l =>
  let t:Equiv.Perm (Fi (y :: x :: l).length):=Equiv.swap ⟨0,by simp⟩ ⟨1,by simp⟩;refine ⟨t,List.ext_getElem (by simp) fun i h1 h2=>?_⟩;simp only[List.getElem_ofFn,Ao,List.get_eq_getElem]
  rcases i with _ | _ | k
  . simp[t]
  . simp[t]
  . have v1:k+2<(y :: x :: l).length:=by simpa using h2
    have v9:(⟨k+2,v1⟩:Fi (y :: x :: l).length)≠⟨0,by simp⟩:=fun h=>by have:=congrArg Fin.val h;simp at this
    have v8:(⟨k+2,v1⟩:Fi (y :: x :: l).length)≠⟨1,by simp⟩:=fun h=>by have:=congrArg Fin.val h;simp at this
    change (y :: x :: l)[(t ⟨k+2,v1⟩).val]'(t ⟨k+2,v1⟩).isLt=(x :: y :: l)[k+2];rw[Equiv.swap_apply_of_ne_of_ne v9 v8];rfl
 | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁₂ ih₂₃ =>
  obtain ⟨t₁,hτ₁⟩:=ih₁₂;obtain ⟨t₂,hτ₂⟩:=ih₂₃;have v4:=h₁₂.length_eq;have v0:=h₂₃.length_eq;let t₁':Equiv.Perm (Fi l₃.length):=(finCongr v0).symm.trans (t₁.trans (finCongr v0));refine ⟨t₂*t₁',List.ext_getElem (by simp[v4,v0]) fun i h1 h2=>?_⟩;have v7:i<l₃.length:=(by omega);have v2:i<l₂.length:=(by omega);simp only[List.getElem_ofFn,Ao,Equiv.Perm.mul_apply];have v6:(t₁' ⟨i,v7⟩).val=(t₁ ⟨i,v2⟩).val:=(by simp[t₁'])
  have v3:l₃.get (t₂ (t₁' ⟨i,v7⟩))=l₂.get (t₁ ⟨i,v2⟩):=by
   have hq:=congrArg (fun l=>l[(t₁' ⟨i,v7⟩).val]?) hτ₂;simp only[List.getElem?_ofFn,Ao,Fin.is_lt,dite_true,Fin.eta] at hq;rw[List.getElem?_eq_getElem (by rw[v6];exact (t₁ ⟨i,v2⟩).isLt)] at hq;simpa [List.get_eq_getElem,v6] using Option.some.inj hq
  have v5:l₂.get (t₁ ⟨i,v2⟩)=l₁[i]:=by
   have hq:=congrArg (fun l=>l[i]?) hτ₁;simp only[List.getElem?_ofFn,Ao,v2,dite_true] at hq;rw[List.getElem?_eq_getElem h2] at hq;exact Option.some.inj hq
  rw[v3,v5]
lemma ai (s:List ℕ) (f:List ℕ->R):∃ c:ℕ,0<c/\(∑w:E s.length,f (List.ofFn (s.get∘w)))=(c:R)*∑p∈s.permutations.toFinset,f p:=by
 classical
 let v2 (p:List ℕ):=univ.filter (fun w:E s.length=>List.ofFn (s.get∘w)=p);refine ⟨(v2 s).card,card_pos.mpr ⟨1,mem_filter.mpr ⟨Ar _,by simp[List.ofFn_get]⟩⟩,?_⟩;rw[<- Ba (s:=(univ:Fs (E s.length))) (t:=s.permutations.toFinset) (g:=fun w=>List.ofFn (s.get∘w)) (fun w _=>List.mem_toFinset.mpr (List.mem_permutations.mpr (ds s w))),Ac]
 refine J fun p hp=>?_
 rw[J fun w hσ=>by rw[(Mf hσ).2],Cp,Cq]
 have v0:=List.mem_permutations.mp (List.mem_toFinset.mp hp);obtain ⟨q,hτ⟩:=c5 v0;congr 1;norm_cast
 refine card_bij (fun w _=>w*q⁻¹) ?_ (fun _ _ _ _ h=>mul_right_cancel h) ?_
 . intro w hσ;rw[mem_filter] at hσ ⊢
   refine ⟨Ar _,List.ext_getElem (by simp) fun i h1 h2=>?_⟩;have hl:(q⁻¹ ⟨i,by omega⟩).val<p.length:=(by rw[v0.length_eq];exact (q⁻¹ ⟨i,by omega⟩).isLt);have hσi:=congrArg (fun l=>l[(q⁻¹ ⟨i,by omega⟩).val]?) hσ.2;have hτi:=congrArg (fun l=>l[(q⁻¹ ⟨i,by omega⟩).val]?) hτ;simp only[List.getElem?_ofFn,Ao,Fin.is_lt,dite_true,Fin.eta] at hσi hτi;rw[List.getElem?_eq_getElem hl] at hσi hτi;simp only[List.getElem_ofFn,Ao,Equiv.Perm.mul_apply];rw[Option.some.inj hσi,<- Option.some.inj hτi];simp[List.get_eq_getElem]
 . intro ρ hρ;refine ⟨ρ*q,?_,by simp⟩;rw[mem_filter] at hρ ⊢
   refine ⟨Ar _,List.ext_getElem (by simp[v0.length_eq]) fun i h1 h2=>?_⟩;have v1:i<s.length:=(by rw[<- v0.length_eq];exact h2);have hρi:=congrArg (fun l=>l[(q ⟨i,v1⟩).val]?) hρ.2;have hτi:=congrArg (fun l=>l[i]?) hτ;simp only[List.getElem?_ofFn,Ao,Fin.is_lt,dite_true,Fin.eta,v1] at hρi hτi;rw[List.getElem?_eq_getElem (q ⟨i,v1⟩).isLt] at hρi;rw[List.getElem?_eq_getElem h2] at hτi;simp only[List.getElem_ofFn,Ao,Equiv.Perm.mul_apply];rw[show s.get (ρ (q ⟨i,v1⟩))=s.get (q ⟨i,v1⟩) by simpa [List.get_eq_getElem] using Option.some.inj hρi,Option.some.inj hτi]
lemma dv {m:ℕ} (f:Fi m->ℕ) (p:Fi m):(List.ofFn f).take p.val=List.ofFn (fun k:Fi p.val=>f ⟨k.val,lt_trans k.isLt p.isLt⟩):=by apply List.ext_getElem <;> simp
lemma bt {m:ℕ} (f:Fi m->ℕ) (p:Fi m):((List.ofFn f).take p.val).sum=∑k∈univ.filter (fun k:Fi m=>k<p),f k:=by rw[dv,List.sum_ofFn];exact sum_bij (fun (k:Fi p.val) _=>(⟨k.val,lt_trans k.isLt p.isLt⟩:Fi m)) (fun k _=>mem_filter.mpr ⟨Ar _,k.isLt⟩) (fun _ _ _ _ h=>Fin.ext (Fin.mk.inj h)) (fun k hk=>⟨⟨k.val,(Mf hk).2⟩,Ar _,Fin.ext rfl⟩) (fun _ _=>rfl)
lemma e4 {m:ℕ} (f:Fi m->ℕ) (t:ℕ):F_comp (List.ofFn f) t=∑r:Fi m,∑j∈range (f r),if (∑k∈univ.filter (fun k:Fi m=>k<r),f k)+j+1<=t then ((f r-(j+1):ℕ):R) else 0:=by
 unfold F_comp;rw[Bq,<- Fin.sum_univ_eq_sum_range]
 refine J fun r _=>?_
 rw[show (List.ofFn f)[r.val]?.getD 0=f r by rw[List.getElem?_ofFn];simp[r.isLt],bt]
lemma ab (x:ℕ) (q:List ℕ) (t:ℕ):F_comp (x :: q) t=(∑j∈range x,if j+1<=t then ((x-(j+1):ℕ):R) else 0)+(if x<=t then F_comp q (t-x) else 0):=by
 unfold F_comp;rw[List.length_cons,sum_range_succ'];simp only[List.getElem?_cons_zero,Option.getD_some,List.take_zero,List.sum_nil,Ch];rw[add_comm];congr 1;simp only[List.getElem?_cons_succ,List.take_succ_cons,Bp];split_ifs with hxt
 . refine J fun r _=>J fun j _=>?_
   by_cases h:x+(q.take r).sum+j+1<=t <;> simp[h,show ((q.take r).sum+j+1<=t-x)↔(x+(q.take r).sum+j+1<=t) by omega]
 . exact Av fun r _=>Av fun j _=>by simp[show ¬ x+(q.take r).sum+j+1<=t by omega]
lemma b0 (q:List ℕ) (t:ℕ) (ht:1<=t):F_comp (1 :: q) t=F_comp q (t-1):=by rw[ab,Cn ht];simp
lemma aj (s:List ℕ):F_comp s 0=0:=by unfold F_comp;exact Av fun _ _=>Av fun _ _=>by simp
lemma aa {x:ℕ} {q:List ℕ} (hx:1<=x):F_comp (x :: q) 1=((x-1:ℕ):R):=by
 rw[ab]
 have h1:(∑j∈range x,if j+1<=1 then ((x-(j+1):ℕ):R) else 0)=((x-1:ℕ):R):=by
  cases x with
  | zero=>omega
  | succ n=>rw[sum_range_succ',Av fun k _=>by simp,Ch];simp
 rw[h1];by_cases v0:x<=1
 . rw[show x=1 by omega];simp[aj]
 . simp[v0]
lemma cf (s:List ℕ) {r j:ℕ} (hr:r<s.length) (hj:j<s[r]?.getD 0):(s.take r).sum+j+1<=s.sum:=by have v1:s[r]?.getD 0=s[r]:=(by simp[List.getElem?_eq_getElem hr]);have v0:=congrArg List.sum (List.take_append_drop (r+1) s);rw[List.sum_append,List.take_succ_eq_append_getElem hr,List.sum_append,List.sum_singleton] at v0;omega
lemma bu (s:List ℕ):F_comp s s.sum=∑r∈range s.length,∑j∈range (s[r]?.getD 0),((s[r]?.getD 0-(j+1):ℕ):R):=by
 unfold F_comp;exact J fun r hr=>J fun j hj=>by
  simp[cf s (Mg hr) (Mg hj)]
lemma c6 (s:List ℕ) {t:ℕ} (ht:s.sum<=t):F_comp s t=F_comp s s.sum:=by
 rw[bu];unfold F_comp
 exact J fun r hr=>J fun j hj=>by
  simp[Bk (cf s (Mg hr) (Mg hj)) ht]
lemma c7 (p:List ℕ):chwWeight p=(p.headD 0:R)*((p.drop 1).map (fun i:ℕ=>((i:R)-1))).prod:=by
 unfold chwWeight;congr 2
 induction (p.drop 1) with
 | nil=>rfl
 | cons x xs ih=>show List.map (fun i:R=>i-1) ((x:R) :: (do let a<-xs;pure ↑a))=_;rw[List.map_cons,List.map_cons,ih]
lemma an {p:List ℕ} (h:1∈p.drop 1):chwWeight p=0:=by rw[c7,List.prod_eq_zero (List.mem_map.mpr ⟨1,h,by norm_num⟩),Ci]
lemma bq (g:ℕ) (f:ℕ->R):(∑r∈((range g)×ˢ(range g)×ˢ(range g)).filter (fun r=>r.1+r.2.1+r.2.2+2=g),f r.1)=∑j∈range g,((g-(j+1):ℕ):R)*f j:=by
 let tri:=((range g)×ˢ(range g)×ˢ(range g)).filter (fun r=>r.1+r.2.1+r.2.2+2=g);rw[<- Ba (fun r hr=>(mem_product.mp (Mf hr).1).1)];refine J fun j hj=>?_;have v2:=Mg hj;rw[J fun r hr=>by rw[(Mf hr).2],Cp,Cq];congr 1;norm_cast
 rw[<- Bg (g-(j+1))]
 refine card_bij (fun r _=>r.2.1) (fun r hr=>mem_range.mpr (by have:=(Mf hr).2;have:=(Mf (Mf hr).1).2;omega)) ?_ ?_
 . rintro ⟨a1,b1,c1⟩ hr₁ ⟨a2,b2,c2⟩ hr₂ hEq;rw[mem_filter] at hr₁ hr₂
   have v0:=(Mf hr₁.1).2;have v1:=(Mf hr₂.1).2;dsimp at hr₁ hr₂ v0 v1 hEq;have hc:c1=c2:=(by omega);subst hc;subst hEq;rw[hr₁.2,hr₂.2]
 . intro v hv;rw[mem_range] at hv
   exact ⟨(j,v,g-(j+1)-1-v),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr v2,mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩⟩,by dsimp;omega⟩,rfl⟩,rfl⟩
lemma e5 (g:ℕ) (f:ℕ->R):(∑r∈((range g)×ˢ(range g)×ˢ(range g)).filter (fun r=>r.1+r.2.1+r.2.2+2=g),f r.2.1)=∑j∈range g,((g-(j+1):ℕ):R)*f j:=by rw[<- bq g f];exact Bw (fun r=>(r.2.1,r.1,r.2.2)) (fun r=>(r.2.1,r.1,r.2.2)) (fun ⟨_,_,_⟩ h=>by simp only[mem_filter,Cc,mem_range] at h ⊢;exact ⟨⟨h.1.2.1,h.1.1,h.1.2.2⟩,by omega⟩) (fun ⟨_,_,_⟩ h=>by simp only[mem_filter,Cc,mem_range] at h ⊢;exact ⟨⟨h.1.2.1,h.1.1,h.1.2.2⟩,by omega⟩) (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
lemma e6 (g:ℕ) (f:ℕ->R):(∑r∈((range g)×ˢ(range g)×ˢ(range g)).filter (fun r=>r.1+r.2.1+r.2.2+2=g),f r.2.2)=∑j∈range g,((g-(j+1):ℕ):R)*f j:=by rw[<- bq g f];exact Bw (fun r=>(r.2.2,r.2.1,r.1)) (fun r=>(r.2.2,r.2.1,r.1)) (fun ⟨_,_,_⟩ h=>by simp only[mem_filter,Cc,mem_range] at h ⊢;exact ⟨⟨h.1.2.2,h.1.2.1,h.1.1⟩,by omega⟩) (fun ⟨_,_,_⟩ h=>by simp only[mem_filter,Cc,mem_range] at h ⊢;exact ⟨⟨h.1.2.2,h.1.2.1,h.1.1⟩,by omega⟩) (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
lemma bf {m:ℕ} (d:Fi m->ℕ) (t:ℕ):(∑s:E m,F_comp (List.ofFn (d∘s)) t)=∑i:Fi m,∑j∈range (d i),((d i-(j+1):ℕ):R)*(ae d (univ.erase i) ((t:ℤ)-j):R):=by
 simp_rw[show ∀s:E m,F_comp (List.ofFn (d∘s)) t=∑i:Fi m,∑j∈range (d i),if (∑k∈univ.filter (fun k:Fi m=>k<s.symm i),d (s k))+j+1<=t then ((d i-(j+1):ℕ):R) else 0 from fun s=>by
  rw[e4];exact (Ap s.symm _).symm.trans (J fun _ _=>by simp)]
 rw[Ca];refine J fun i _=>?_;rw[Ca];refine J fun j _=>?_
 rw[az d i (fun x=>if x+j+1<=t then ((d i-(j+1):ℕ):R) else 0)]
 unfold ae;rw[Ai,Ac];refine J fun T _=>?_
 rw[card_erase_of_mem (Ar i),Bd,Be]
 have v0:(∑k∈T,d k)+j+1<=t↔(∑k∈T,(d k:ℤ))<(t:ℤ)-j:=by
  rw[show (∑k∈T,(d k:ℤ))=((∑k∈T,d k:ℕ):ℤ) by push_cast;rfl];omega
 by_cases hc:(∑k∈T,d k)+j+1<=t
 . rw[Cn hc,Cn (v0.mp hc)];push_cast;ring
 . rw[Co hc,Co (fun h=>hc (v0.mpr h))];simp
lemma bv (a b c:ℕ) (hba:b<=a) (_hcb:c<=b) (hb:2<=b) (hc:1<=c) (l:Nat.Partition (a+b+c-1)) (h1:1∈l.parts):0<=chwCoeff a b c l:=by
 classical
 by_cases v6:2<=l.parts.count 1
 . unfold chwCoeff;refine Aw fun p hp=>?_
   have v2:p.count 1=l.parts.count 1:=by
    rw[(List.mem_permutations.mp (List.mem_toFinset.mp hp)).count_eq,<- Multiset.coe_count,Multiset.coe_toList]
   have v3:1∈p.drop 1:=by
    cases p with
    | nil=>simp at v2;omega
    | cons x xs =>
     simp only[Br,Bs];rw[List.count_cons] at v2;exact List.count_pos_iff.mp (by by_cases hx:x=1 <;> simp[hx] at v2 <;> omega)
   rw[an v3,Cj]
 . have vc:l.parts.count 1=1:=by have:=Multiset.count_pos.mpr h1;omega
   let s:List ℕ:=(l.parts.erase 1).toList
   have v0:(1 :: s).Perm l.parts.toList:=by
    rw[<- Multiset.coe_eq_coe];change (1 ::ₘ ((l.parts.erase 1).toList:Multiset ℕ))=(l.parts.toList:Multiset ℕ);rw[Multiset.coe_toList,Multiset.coe_toList,Multiset.cons_erase h1]
   have v8:∀x∈s,2<=x:=fun x hx=>by
    have vd:=Multiset.mem_toList.mp hx;have:=l.parts_pos (Multiset.mem_of_mem_erase vd)
    have vg:x≠1:=fun h=>by
     subst h;have:=Multiset.count_erase_self 1 l.parts;have:=Multiset.count_pos.mpr vd;omega
    omega
   have ve:s.sum+2=a+b+c:=by
    have vb:=v0.sum_eq;rw[Bp,Multiset.sum_toList,Multiset.sum_toList,l.parts_sum] at vb
    have:s.sum=(l.parts.erase 1).sum:=Multiset.sum_toList _;omega
   have v5:chwCoeff a b c l=(s.map (fun i:ℕ=>((i:R)-1))).prod*∑q∈s.permutations.toFinset,(F_comp q (a-1)+F_comp q (b-1)+F_comp q (c-1)-F_comp q q.sum):=by
    unfold chwCoeff;rw[Ac];trans ∑p∈l.parts.toList.permutations.toFinset.filter (fun p=>p.head?=some 1),chwWeight p*(F_comp p a+F_comp p b+F_comp p c-F_comp p p.sum-F_comp p 1)
    . rw[<- sum_filter_add_sum_filter_not _ (fun p=>p.head?=some 1)]
      have hz:∑p∈l.parts.toList.permutations.toFinset.filter (fun p=>¬ p.head?=some 1),chwWeight p*(F_comp p a+F_comp p b+F_comp p c-F_comp p p.sum-F_comp p 1)=0:=Av fun p hp=>by
       rw[mem_filter] at hp;have v2:p.count 1=1:=(by rw[(List.mem_permutations.mp (List.mem_toFinset.mp hp.1)).count_eq,<- Multiset.coe_count,Multiset.coe_toList,vc])
       have v3:1∈p.drop 1:=by
        cases p with
        | nil=>simp at v2
        | cons x xs =>
         simp only[List.head?_cons,Option.some.injEq] at hp;simp only[Br,Bs];rw[List.count_cons] at v2;simp[hp.2] at v2;exact List.count_pos_iff.mp (by omega)
       rw[an v3,Cj]
      rw[hz,Cg]
    . refine sum_bij (fun p _=>p.drop 1) ?_ ?_ ?_ ?_
      . intro p hp;rw[mem_filter] at hp;rw[List.mem_toFinset,List.mem_permutations]
        have v1:=(List.mem_permutations.mp (List.mem_toFinset.mp hp.1)).trans v0.symm
        cases p with
        | nil=>simp at hp
        | cons x xs=>simp only[List.head?_cons,Option.some.injEq] at hp;rcases hp with ⟨_,rfl⟩;simpa using (List.perm_cons 1).mp v1
      . intro p₁ hp₁ p₂ hp₂ hEq;rw[mem_filter] at hp₁ hp₂
        cases p₁ with
        | nil=>simp at hp₁
        | cons x₁ xs₁=>cases p₂ with
         | nil=>simp at hp₂
         | cons x₂ xs₂=>simp only[List.head?_cons,Option.some.injEq] at hp₁ hp₂;simp only[Br,Bs] at hEq;rw[hp₁.2,hp₂.2,hEq]
      . intro q hq;rw[List.mem_toFinset,List.mem_permutations] at hq
        exact ⟨1 :: q,mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr ((hq.cons 1).trans v0)),rfl⟩,rfl⟩
      . intro p hp;rw[mem_filter] at hp
        cases p with
        | nil=>simp at hp
        | cons x xs =>
         simp only[List.head?_cons,Option.some.injEq] at hp;rcases hp with ⟨hp1,rfl⟩;simp only[Br,Bs];have va:=(List.perm_cons 1).mp ((List.mem_permutations.mp (List.mem_toFinset.mp hp1)).trans v0.symm)
         have vf:chwWeight (1 :: xs)=(s.map (fun i:ℕ=>((i:R)-1))).prod:=by
          rw[c7];simp only[Bo,Ah,one_mul,Br,Bs];exact (va.map (fun i:ℕ=>((i:R)-1))).prod_eq
         rw[vf,b0 xs a (by omega),b0 xs b (by omega),b0 xs c (by omega),aa (le_refl 1),b0 xs (1 :: xs).sum (by simp)];simp
   rw[v5]
   refine Bh (List.prod_nonneg fun y hy=>by
    rcases List.mem_map.mp hy with ⟨x,hx,rfl⟩
    have:(2:R)<=x:=by exact_mod_cast v8 x hx
    linarith) ?_
   obtain ⟨K,hKpos,hKeq⟩:=ai s (fun q=>F_comp q (a-1)+F_comp q (b-1)+F_comp q (c-1)-F_comp q q.sum)
   suffices hperm_nn:0<=∑w:E s.length,(F_comp (List.ofFn (s.get∘w)) (a-1)+F_comp (List.ofFn (s.get∘w)) (b-1)+F_comp (List.ofFn (s.get∘w)) (c-1)-F_comp (List.ofFn (s.get∘w)) (List.ofFn (s.get∘w)).sum) by
    rw[hKeq] at hperm_nn;exact nonneg_of_mul_nonneg_right hperm_nn (by exact_mod_cast hKpos)
   let d:Fi s.length->ℕ:=s.get
   have v4:∀w:E s.length,F_comp (List.ofFn (d∘w)) (List.ofFn (d∘w)).sum=∑i:Fi s.length,∑j∈range (d i),((d i-(j+1):ℕ):R):=fun w=>by
    rw[bu,Bq,<- Fin.sum_univ_eq_sum_range];exact (Ap w.symm _).symm.trans (J fun _ _=>by simp)
   simp_rw[Ab,Aa]
   rw[show ∑w:E s.length,F_comp (List.ofFn (s.get∘w)) (List.ofFn (s.get∘w)).sum=(s.length.factorial:R)*∑i:Fi s.length,∑j∈range (d i),((d i-(j+1):ℕ):R) by
    rw[J fun w _=>v4 w,Cp,Bd,Bf,Be,Cq],
    bf,bf,bf,Ac,<- Aa,<- Aa,<- Ab]
   refine Aw fun i _=>?_
   trans ∑r∈((range (d i))×ˢ(range (d i))×ˢ(range (d i))).filter (fun r=>r.1+r.2.1+r.2.2+2=d i),(((ae d (univ.erase i) (((a-1:ℕ):ℤ)-r.1)+ae d (univ.erase i) (((b-1:ℕ):ℤ)-r.2.1)+ae d (univ.erase i) (((c-1:ℕ):ℤ)-r.2.2):ℕ):R)-(s.length.factorial:R))
   . refine Aw fun r hr=>sub_nonneg.mpr ?_
     have v9:=(Mf hr).2;have hd:∑j:Fi s.length,(d j:ℤ)=s.sum:=(by rw[<- Ai,<- List.sum_ofFn,List.ofFn_get]);have v7:=d0 d (univ.erase i) (((a-1:ℕ):ℤ)-r.1) (((b-1:ℕ):ℤ)-r.2.1) (((c-1:ℕ):ℤ)-r.2.2) (by rw[sum_erase_eq_sub (Ar i),hd];omega);rw[show (univ.erase i).card+1=s.length by rw[card_erase_of_mem (Ar i),Bd,Be];have:=i.isLt;omega] at v7;exact_mod_cast v7
   . apply Bl;simp only[Ag,Ab,Aa]
     rw[bq (d i) (fun j=>(ae d (univ.erase i) (((a-1:ℕ):ℤ)-j):R)),e5 (d i) (fun j=>(ae d (univ.erase i) (((b-1:ℕ):ℤ)-j):R)),e6 (d i) (fun j=>(ae d (univ.erase i) (((c-1:ℕ):ℤ)-j):R)),bq (d i) (fun _=>(s.length.factorial:R))];congr 1;rw[Ac];exact J fun _ _=>Cm _ _
def a5 {m:ℕ} (S T:Fs (Fi m)):R:=((T.card.factorial*(S.card-T.card).factorial:ℕ):R)/(((S.card+1).factorial:ℕ):R)
def a0 {m:ℕ} (h:Fi m->ℕ) (T:Fs (Fi m)):ℕ:=∑i∈T,h i
def a3 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (t:ℤ):R:=(ae h S t:R)/(((S.card+1).factorial:ℕ):R)
def a7 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (d:ℕ):R:=∑j∈range d,a3 h S ((j:ℤ)+1)
def a9 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (d:ℕ):R:=∑j∈range d,((d-1-j:ℕ):R)*a3 h S ((j:ℤ)+1)
def a6 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (d:ℕ):R:=a7 h S d-(d:R)^2/(2*a0 h S)
def a4 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (d:ℕ):R:=a9 h S d+a7 h S d/2-(d:R)^3/(6*a0 h S)
def ag {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (g:R) (d:ℕ):R:=∑j∈range d,(g-d+2*j+1)*a3 h S ((j:ℤ)+1)
lemma c8 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hge2:∀i∈S,2<=h i):2*S.card<=a0 h S :=
  calc 2*S.card=∑_i∈S,2:=by simp[Cm]
    _<=∑i∈S,h i:=Ax fun i hi=>hge2 i hi
lemma b8 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hk:1<=S.card) (hge2:∀i∈S,2<=h i):0<a0 h S:=by have:=c8 h S hge2;omega
lemma br {m:ℕ} (S T:Fs (Fi m)):0<=a5 S T:=by unfold a5;positivity
lemma cn {m:ℕ} {S T:Fs (Fi m)} (hTS:T⊆S):a5 S (S \ T)=a5 S T:=by unfold a5;have v0:=card_le_card hTS;rw[card_sdiff_of_subset hTS,show S.card-(S.card-T.card)=T.card by omega,Cm]
lemma bn {m:ℕ} (h:Fi m->ℕ) {S T:Fs (Fi m)} (hTS:T⊆S):a0 h (S \ T)+a0 h T=a0 h S:=sum_sdiff hTS
lemma c0 {m:ℕ} (S:Fs (Fi m)) {c:ℕ} (hcle:c<=S.card) {T:Fs (Fi m)} (hT:T∈S.powersetCard c):a5 S T=1/(((S.card:R)+1)*S.card.choose c):=by
 unfold a5;rw[(mem_powersetCard.mp hT).2]
 have v1:(S.card.choose c:R)*((c.factorial*(S.card-c).factorial:ℕ):R)=S.card.factorial:=by
  exact_mod_cast (by rw[<- Cl];exact Bv hcle)
 rw[show (((S.card+1).factorial:ℕ):R)=((S.card:R)+1)*S.card.factorial by rw[Aj];push_cast;ring];have v0:(S.card.choose c:R)≠0:=(by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hcle));field_simp[show (S.card.factorial:R)≠0 by positivity,v0,show (S.card:R)+1≠0 by positivity];linarith
lemma bo {m:ℕ} (S:Fs (Fi m)):∑T∈S.powerset,a5 S T=1:=by
 unfold a5;rw[<- sum_div]
 have v1:∑T∈S.powerset,((T.card.factorial*(S.card-T.card).factorial:ℕ):R)=(((S.card+1).factorial:ℕ):R):=by
  norm_cast;rw[<- Ba (fun T hT=>mem_range.mpr (An (card_le_card (Mp hT))))]
  have v0:∀c∈range (S.card+1),(∑T∈S.powerset.filter (fun T=>T.card=c),T.card.factorial*(S.card-T.card).factorial)=S.card.factorial:=fun c hc=>by
   have v2:=Nat.lt_succ_iff.mp (Mg hc)
   rw[show ∑T∈S.powerset.filter (fun T=>T.card=c),T.card.factorial*(S.card-T.card).factorial=∑_T∈S.powersetCard c,c.factorial*(S.card-c).factorial by
    rw[Bb];exact J fun T hT=>by rw[(Mf hT).2],
    Cp,Bc,Ad,<- Cl]
   exact Bv v2
  rw[sum_congr rfl v0,Cp,Bg,Ad,Aj]
 rw[v1,div_self (by positivity)]
lemma ah {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (t:ℤ):a3 h S t=∑T∈S.powerset,if (a0 h T:ℤ)<t then a5 S T else 0:=by
 unfold a3 ae a5 a0;rw[Ai,sum_div]
 refine J fun T _=>?_
 rw[show (∑i∈T,(h i:ℤ))=((∑i∈T,h i:ℕ):ℤ) by push_cast;rfl];split_ifs <;> simp
lemma co {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (t:ℤ):a3 h S ((a0 h S:ℤ)+1-t)=1-a3 h S t:=by
 rw[ah,ah,<- bo S,<- Ab]
 refine Bw (fun T=>S \ T) (fun T=>S \ T) (fun _ _=>mem_powerset.mpr sdiff_subset) (fun _ _=>mem_powerset.mpr sdiff_subset) (fun _ hT=>Finset.sdiff_sdiff_eq_self (Mp hT)) (fun _ hT=>Finset.sdiff_sdiff_eq_self (Mp hT)) fun T hT=>?_
 have hP:=bn h (Mp hT);rw[cn (Mp hT)]
 by_cases v0:(a0 h (S \ T):ℤ)<t
 . rw[Co (by omega),Cn v0];ring
 . rw[Cn (by omega),Co v0];ring
lemma dz {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) {t₁ t₂:ℤ} (hle:t₁<=t₂):a3 h S t₁<=a3 h S t₂:=by rw[ah,ah];exact Ax fun T _=>by split_ifs;exact le_rfl;omega;exact br S T;exact le_rfl
lemma cj {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) {t:ℤ} (ht:t<=0):a3 h S t=0:=by rw[ah];exact Av fun T _=>by simp[show ¬ (a0 h T:ℤ)<t by omega]
lemma e7 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) {t:ℤ} (ht:2*t<=(a0 h S:ℤ)+1):a3 h S t<=1/2:=by have h1:=dz h S (show t<=(a0 h S:ℤ)+1-t by omega);rw[co] at h1;linarith
lemma aq {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) {x y z:ℤ} (hsum:(a0 h S:ℤ)<x+y+z):1<=a3 h S x+a3 h S y+a3 h S z:=by unfold a3;rw[<- add_div,<- add_div,one_le_div (by positivity)];have v0:(∑i∈S,(h i:ℤ))=a0 h S:=(by unfold a0;push_cast;rfl);exact_mod_cast d0 h S x y z (by rw[v0];exact hsum)
lemma cp {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (x y:ℤ):a3 h S (x+y)<=a3 h S x+a3 h S y:=by have h1:=aq h S (x:=x) (y:=y) (z:=(a0 h S:ℤ)+1-(x+y)) (by omega);rw[co] at h1;linarith
lemma au {m:ℕ} (S:Fs (Fi m)) {i:Fi m} (hi:i∈S):(∑T∈S.powerset,if i∈T then a5 S T else 0)=1/2:=by
 have h2:(∑T∈S.powerset,if i∈T then a5 S T else 0)=∑T∈S.powerset,if i ∉ T then a5 S T else 0:=Bw (fun T=>S \ T) (fun T=>S \ T) (fun _ _=>mem_powerset.mpr sdiff_subset) (fun _ _=>mem_powerset.mpr sdiff_subset) (fun _ hT=>Finset.sdiff_sdiff_eq_self (Mp hT)) (fun _ hT=>Finset.sdiff_sdiff_eq_self (Mp hT)) fun T hT=>by
  rw[cn (Mp hT)];by_cases hm:i∈T <;> simp[hm,hi]
 have v0:(∑T∈S.powerset,if i∈T then a5 S T else 0)+(∑T∈S.powerset,if i ∉ T then a5 S T else 0)=1:=by
  rw[<- Aa,<- bo S];exact J fun T _=>by by_cases h:i∈T <;> simp[h]
 linarith
lemma b7 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)):∑T∈S.powerset,a5 S T*(a0 h T:R)=(a0 h S:R)/2:=by
 trans ∑T∈S.powerset,∑i∈S,if i∈T then a5 S T*h i else 0
 . refine J fun T hT=>?_;unfold a0;rw[Ai,Ac,<- Bz]
   exact sum_congr (by ext i;simp only[mem_filter];exact ⟨fun hi=>⟨Mp hT hi,hi⟩,fun h=>h.2⟩) fun _ _=>rfl
 . rw[Ca,J fun i hi=>by
    trans (∑T∈S.powerset,if i∈T then a5 S T else 0)*h i
    . rw[sum_mul];exact J fun _ _=>by split_ifs <;> ring
    . rw[au S hi],<- Ac]
   unfold a0;push_cast;ring
lemma dt (n:ℕ):3*(∑c∈range (n+1),(c+1)*(c+2))=(n+1)*(n+2)*(n+3):=by induction n with | zero=>simp | succ k ih=>rw[Ay,mul_add,ih];ring
lemma bw {m:ℕ} (S:Fs (Fi m)) {i j:Fi m} (hi:i∈S) (hj:j∈S) (hne:i≠j):(∑T∈S.powerset,if i∈T/\j∈T then a5 S T else 0)=1/3:=by
  classical
  let S':Fs (Fi m):=(S.erase i).erase j;have v2:j∈S.erase i:=mem_erase.mpr ⟨hne.symm,hj⟩
  have v0:S'.card+2=S.card:=by
    have:=card_erase_of_mem hi;have:=card_erase_of_mem v2;have:=card_pos.mpr ⟨i,hi⟩;have:=card_pos.mpr ⟨j,v2⟩;dsimp[S'];omega
  have v7:(∑T∈S.powerset,if i∈T/\j∈T then a5 S T else 0)=∑U∈S'.powerset,a5 S (insert i (insert j U)):=by
    rw[<- Bz]
    refine Bw (fun T=>(T.erase i).erase j) (fun U=>insert i (insert j U)) ?_ ?_ ?_ ?_ ?_
    . intro T hT;rw[mem_filter,mem_powerset] at hT;exact mem_powerset.mpr (erase_subset_erase j (erase_subset_erase i hT.1))
    . intro U hU;rw[mem_filter,mem_powerset]
      exact ⟨insert_subset hi (insert_subset hj ((Mp hU).trans ((erase_subset j _).trans (erase_subset i _)))),mem_insert_self i _,mem_insert_of_mem (mem_insert_self j _)⟩
    . intro T hT;rw[mem_filter] at hT;rw[insert_erase (mem_erase.mpr ⟨hne.symm,hT.2.2⟩),insert_erase hT.2.1]
    . intro U hU;rw[mem_powerset] at hU
      have v1:i ∉ U:=fun h=>(mem_erase.mp (erase_subset j _ (hU h))).1 rfl;have v3:j ∉ U:=fun h=>(mem_erase.mp (hU h)).1 rfl;rw[erase_insert (by simp[hne,v1]),erase_insert v3]
    . intro T hT;rw[mem_filter] at hT;rw[insert_erase (mem_erase.mpr ⟨hne.symm,hT.2.2⟩),insert_erase hT.2.1]
  rw[v7];unfold a5;rw[<- sum_div]
  have v9:3*∑U∈S'.powerset,(insert i (insert j U)).card.factorial*(S.card-(insert i (insert j U)).card).factorial=(S.card+1).factorial:=by
    have v8:∑U∈S'.powerset,(insert i (insert j U)).card.factorial*(S.card-(insert i (insert j U)).card).factorial=∑U∈S'.powerset,(U.card+2).factorial*(S'.card-U.card).factorial:=J fun U hU=>by
        rw[mem_powerset] at hU;have v1:i ∉ U:=fun h=>(mem_erase.mp (erase_subset j _ (hU h))).1 rfl;have v3:j ∉ U:=fun h=>(mem_erase.mp (hU h)).1 rfl;rw[card_insert_of_notMem (by simp[hne,v1]),card_insert_of_notMem v3,show S.card-(U.card+2)=S'.card-U.card by omega]
    rw[v8,<- Ba (fun U hU=>mem_range.mpr (An (card_le_card (Mp hU))))]
    have v4:∀c∈range (S'.card+1),(∑U∈S'.powerset.filter (fun U=>U.card=c),(U.card+2).factorial*(S'.card-U.card).factorial)=S'.card.factorial*((c+1)*(c+2)):=fun c hc=>by
      have v5:=Nat.lt_succ_iff.mp (Mg hc)
      rw[show ∑U∈S'.powerset.filter (fun U=>U.card=c),(U.card+2).factorial*(S'.card-U.card).factorial=∑_U∈S'.powersetCard c,(c+2).factorial*(S'.card-c).factorial by
            rw[Bb];exact J fun U hU=>by rw[(Mf hU).2],
        Cp,Bc,Ad,Aj,Aj]
      have va:=Bv v5
      calc S'.card.choose c*((c+2)*((c+1)*c.factorial)*(S'.card-c).factorial)=(S'.card.choose c*c.factorial*(S'.card-c).factorial)*((c+1)*(c+2)):=by ring
        _=S'.card.factorial*((c+1)*(c+2)):=by rw[va]
    rw[sum_congr rfl v4,<- Ac,mul_left_comm,dt,<- v0,Aj,Aj,Aj];ring
  have hq:(3:R)*∑U∈S'.powerset,(((insert i (insert j U)).card.factorial*(S.card-(insert i (insert j U)).card).factorial:ℕ):R)=(((S.card+1).factorial:ℕ):R):=(by exact_mod_cast v9);have v6:∑U∈S'.powerset,(((insert i (insert j U)).card.factorial*(S.card-(insert i (insert j U)).card).factorial:ℕ):R)=(((S.card+1).factorial:ℕ):R)/3:=(by linarith);rw[v6];field_simp[show (((S.card+1).factorial:ℕ):R)≠0 by positivity]
lemma c9 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)):∑T∈S.powerset,a5 S T*(a0 h T:R)^2=(2*(a0 h S:R)^2+∑i∈S,(h i:R)^2)/6:=by
 classical
 trans ∑T∈S.powerset,∑i∈S,∑j∈S,if i∈T/\j∈T then a5 S T*h i*h j else 0
 . refine J fun T hT=>?_
   have hP:(a0 h T:R)=∑i∈S,if i∈T then (h i:R) else 0:=by
    unfold a0;rw[Ai,<- Bz];exact sum_congr (by ext i;simp only[mem_filter];exact ⟨fun hi=>⟨Mp hT hi,hi⟩,fun h=>h.2⟩) fun _ _=>rfl
   rw[hP,sq,sum_mul_sum,Ac];refine J fun i _=>?_;rw[Ac];exact J fun j _=>by by_cases hi:i∈T <;> by_cases hj:j∈T <;> simp[hi,hj,Cl]
 . rw[Ca]
   have v1:∀i∈S,(∑T∈S.powerset,∑j∈S,if i∈T/\j∈T then a5 S T*h i*h j else 0)=(1/3:R)*(a0 h S:R)*h i+(1/6)*(h i:R)^2:=fun i hi=>by
    rw[Ca];trans ∑j∈S,(if i=j then (1/2:R) else 1/3)*((h i:R)*h j)
    . refine J fun j hj=>?_
      trans (∑T∈S.powerset,if i∈T/\j∈T then a5 S T else 0)*((h i:R)*h j)
      . rw[sum_mul];exact J fun _ _=>by split_ifs <;> ring
      . by_cases v0:i=j
        . subst v0;simp only[and_self,↓reduceIte,au S hi]
        . rw[Co v0,bw S hi hj v0]
    . trans ∑j∈S,((1/3:R)*((h i:R)*h j)+if i=j then (1/6:R)*((h i:R)*h j) else 0)
      . exact J fun _ _=>by split_ifs <;> ring
      . rw[Aa,<- Ac,<- Ac,sum_ite_eq S i,Cn hi];unfold a0;rw[Ai];ring
   rw[sum_congr rfl v1];trans (1/3)*(a0 h S:R)*(∑i∈S,(h i:R))+(1/6)*∑i∈S,(h i:R)^2
   . rw[Ac,Ac,<- Aa]
   . rw[show (∑i∈S,(h i:R))=a0 h S by unfold a0;push_cast;rfl];ring
lemma d7 (g:R) (x d:ℕ) (hxd:x<=d):(∑j∈range d,if x<=j then (g-d+2*j+1) else 0)=((d:R)-x)*(g+x):=by
 induction d with
 | zero=>rw[show x=0 by omega];simp
 | succ k ih =>
  by_cases v0:x<=k
  . rw[Ay,Cn v0]
    have v1:(∑j∈range k,if x<=j then (g-((k+1:ℕ):R)+2*j+1) else 0)=(∑j∈range k,if x<=j then (g-k+2*j+1) else 0)-(∑j∈range k,if x<=j then (1:R) else 0):=by
     rw[<- Ab];exact J fun _ _=>by split_ifs <;> push_cast <;> ring
    have v2:(∑j∈range k,if x<=j then (1:R) else 0)=(k:R)-x:=by
     rw[<- Bz,Cp,Cq,mul_one,show (range k).filter (fun j=>x<=j)=Ico x k by ext j;simp[mem_Ico];omega,Nat.card_Ico,Af v0]
    rw[v1,ih v0,v2];push_cast;ring
  . have hx:x=k+1:=by omega
    subst hx;rw[Av fun j hj=>by rw[mem_range] at hj;simp[show ¬ k+1<=j by omega]];ring
lemma bg {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (g:R) (d:ℕ):ag h S g d=∑T∈S.powerset,a5 S T*(if a0 h T<=d then ((d:R)-a0 h T)*(g+a0 h T) else 0):=by
 unfold ag;simp_rw[ah,Ac];rw[Ca];refine J fun T _=>?_
 trans a5 S T*∑j∈range d,if a0 h T<=j then (g-d+2*j+1) else 0
 . rw[Ac];refine J fun j _=>?_
   by_cases hc:a0 h T<=j
   . rw[Cn (by omega),Cn hc];ring
   . rw[Co (by omega),Co hc];ring
 . congr 1;by_cases v0:a0 h T<=d
   . rw[Cn v0,d7 g (a0 h T) d v0]
   . rw[Co v0];exact Av fun j hj=>by rw[mem_range] at hj;simp[show ¬ a0 h T<=j by omega]
lemma ci {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (g:R) {d:ℕ} (hd:a0 h S<=d):ag h S g d=W_ex (a0 h S:R) g d (∑i∈S,(h i:R)^2):=by
 rw[bg];trans (g*d)*(∑T∈S.powerset,a5 S T)+((d:R)-g)*(∑T∈S.powerset,a5 S T*a0 h T)-(∑T∈S.powerset,a5 S T*(a0 h T:R)^2)
 . rw[Ac,Ac,<- Aa,<- Ab]
   exact J fun T hT=>by
    have v0:a0 h T<=d:=Bk (sum_le_sum_of_subset (Mp hT)) hd;rw[Cn v0];ring
 . rw[bo,b7,c9];unfold W_ex;ring
lemma e8 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (g:R) (d:ℕ):ag h S g d=(g+d-1)*a7 h S d-2*a9 h S d:=by unfold ag a7 a9;rw[Ac,Ac,<- Ab];refine J fun j hj=>?_;have:=Mg hj;rw[Af (by omega:j<=d-1),Af (by omega:1<=d),Ah];ring
lemma c3 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (g:R) (d:ℕ) (hL:0<a0 h S):ag h S g d=(3*g*(d:R)^2+(d:R)^3)/(6*a0 h S)+(g+d)*a6 h S d-2*a4 h S d:=by rw[e8];unfold a6 a4;field_simp[show (a0 h S:R)≠0 by positivity];ring
lemma eg {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)):a7 h S (a0 h S)=(a0 h S:R)/2:=by
  unfold a7;set L:=a0 h S
  have v0:∑j∈range L,a3 h S ((j:ℤ)+1)=∑j∈range L,(1-a3 h S ((j:ℤ)+1)):=Bw (fun j=>L-1-j) (fun j=>L-1-j) (fun j hj=>mem_range.mpr (by have:=Mg hj;omega)) (fun j hj=>mem_range.mpr (by have:=Mg hj;omega)) (fun j hj=>by have:=Mg hj;omega) (fun j hj=>by have:=Mg hj;omega) fun j hj=>by
        have:=Mg hj;rw[show (((L-1-j:ℕ):ℤ)+1)=(L:ℤ)+1-((j:ℤ)+1) by omega,co];ring
  have h2:2*(∑j∈range L,a3 h S ((j:ℤ)+1))=L:=by
    calc 2*(∑j∈range L,a3 h S ((j:ℤ)+1))=(∑j∈range L,a3 h S ((j:ℤ)+1))+(∑j∈range L,(1-a3 h S ((j:ℤ)+1))):=by linarith
      _=∑_j∈range L,(1:R):=by rw[<- Aa];exact J fun _ _=>by ring
      _=L:=by simp
  linarith
lemma ee {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) {d:ℕ} (hd:d<=a0 h S):a7 h S (a0 h S-d)=a7 h S d+(a0 h S:R)/2-d:=by
 set L:=a0 h S
 have v0:a7 h S L=a7 h S (L-d)+∑j∈range d,a3 h S (((L-d+j:ℕ):ℤ)+1):=by
  unfold a7;conv_lhs=>rw[<- Al hd,Az]
 have v1:(∑j∈range d,a3 h S (((L-d+j:ℕ):ℤ)+1))=(d:R)-a7 h S d:=by
  unfold a7;trans ∑j∈range d,(1-a3 h S ((j:ℤ)+1))
  . exact Bw (fun j=>d-1-j) (fun j=>d-1-j) (fun j hj=>mem_range.mpr (by have:=Mg hj;omega)) (fun j hj=>mem_range.mpr (by have:=Mg hj;omega)) (fun j hj=>by have:=Mg hj;omega) (fun j hj=>by have:=Mg hj;omega) fun j hj=>by
     have:=Mg hj;rw[show (((L-d+j:ℕ):ℤ)+1)=(L:ℤ)+1-(((d-1-j:ℕ):ℤ)+1) by omega,co]
  . rw[Ab,Cp,Bg,Cq,mul_one]
 rw[eg,v1] at v0;linarith
lemma b9 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) {d:ℕ} (hd:d<=a0 h S) (hL:0<a0 h S):a6 h S (a0 h S-d)=a6 h S d:=by unfold a6;rw[ee h S hd,Af hd];field_simp[show (a0 h S:R)≠0 by positivity];ring
lemma e0 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)):a6 h S 0=0:=by simp[a6,a7]
lemma eh {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hL:0<a0 h S):a6 h S (a0 h S)=0:=by have h0:(a0 h S:R)≠0:=(by exact_mod_cast hL.ne');unfold a6;rw[eg];field_simp[h0];ring
lemma cq {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)):a4 h S 0=0:=by simp[a4,a9,a7]
lemma ec {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hL:0<a0 h S):a4 h S (a0 h S)=(∑i∈S,(h i:R)^2)/12:=by
 have h1:=ci h S 0 (le_refl (a0 h S));have h2:=c3 h S 0 (a0 h S) hL;rw[eh h S hL,h1] at h2;unfold W_ex at h2
 have h4:(a0 h S:R)^3/(6*a0 h S)=(a0 h S:R)^2/6:=by
  field_simp[show (a0 h S:R)≠0 by exact_mod_cast hL.ne']
 simp only[Ci,Cj,Ch,Cg,Ck] at h2;rw[h4] at h2;ring_nf at h2 ⊢;linarith
lemma e1 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (k:ℕ):a7 h S (k+1)=a7 h S k+a3 h S ((k:ℤ)+1):=by unfold a7;rw[Ay]
lemma dw {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (k:ℕ):a9 h S (k+1)=a9 h S k+a7 h S k:=by unfold a9 a7;rw[Ay];simp only[Ak,Nat.sub_self,Nat.cast_zero,Cj,Cg];rw[<- Aa];refine J fun j hj=>?_;have:=Mg hj;rw[show ((k-j:ℕ):R)=((k-1-j:ℕ):R)+1 by rw[show k-j=(k-1-j)+1 by omega];push_cast;rfl];ring
lemma ca {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (k:ℕ) (hL:0<a0 h S):a4 h S (k+1)-a4 h S k=(a6 h S k+a6 h S (k+1))/2+1/(12*a0 h S):=by unfold a4 a6;rw[dw,e1];push_cast;field_simp[show (a0 h S:R)≠0 by positivity];ring
lemma cb {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) {d:ℕ} (hd:d<=a0 h S) (hL:0<a0 h S):a4 h S (a0 h S-d)+a4 h S d=a4 h S (a0 h S):=by
 induction d with
 | zero=>simp[cq]
 | succ k ih =>
  have v1:=ca h S k hL;have v0:=ca h S (a0 h S-(k+1)) hL;rw[show a0 h S-(k+1)+1=a0 h S-k by omega,b9 h S hd hL,b9 h S (by omega) hL] at v0
  linarith[ih (by omega)]
lemma cx {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (d:ℕ):a7 h S d=∑T∈S.powerset,a5 S T*max 0 ((d:R)-a0 h T):=by
 unfold a7;simp_rw[ah];rw[Ca];refine J fun T _=>?_
 trans a5 S T*∑j∈range d,if a0 h T<=j then (1:R) else 0
 . rw[Ac];refine J fun j _=>?_
   by_cases hc:a0 h T<=j
   . rw[Cn (by omega),Cn hc,mul_one]
   . rw[Co (by omega),Co hc,Ci]
 . congr 1;by_cases v0:a0 h T<=d
   . have h':(a0 h T:R)<=d:=by exact_mod_cast v0
     rw[Bu (by linarith),<- Bz,Cp,Cq,mul_one,show (range d).filter (fun j=>a0 h T<=j)=Ico (a0 h T) d by ext j;simp[mem_Ico];omega,Nat.card_Ico,Af v0]
   . have h':(d:R)<=a0 h T:=by exact_mod_cast (le_of_not_ge v0)
     rw[Bt (by linarith)];exact Av fun j hj=>by rw[mem_range] at hj;simp[show ¬ a0 h T<=j by omega]
lemma be {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) {c:ℕ} (hc:c<=S.card):(S.card:R)*(∑T∈S.powersetCard c,(a0 h T:R))=(c:R)*S.card.choose c*a0 h S:=by
 classical
 norm_cast
 have h1:∑T∈S.powersetCard c,a0 h T=∑i∈S,((S.powersetCard c).filter (fun T=>i∈T)).card*h i:=by
  trans ∑T∈S.powersetCard c,∑i∈S,if i∈T then h i else 0
  . refine J fun T hT=>?_;unfold a0;rw[<- Bz]
    exact sum_congr (by ext i;simp only[mem_filter];exact ⟨fun hi=>⟨(mem_powersetCard.mp hT).1 hi,hi⟩,fun h=>h.2⟩) fun _ _=>rfl
  . rw[Ca];exact J fun _ _=>by rw[<- Bz,Cp,Ad]
 rw[h1,Ac,J fun i hi=>show S.card*(((S.powersetCard c).filter (fun T=>i∈T)).card*h i)=c*S.card.choose c*h i by
  rcases c with _ | c'
  . rw[show (S.powersetCard 0).filter (fun T=>i∈T)=∅ by ext T;simp;rintro rfl;simp];simp
  . have v1:((S.powersetCard (c'+1)).filter (fun T=>i∈T)).card=((S.erase i).powersetCard c').card:=card_bij (fun T _=>T.erase i) (fun T hT=>by rw[mem_filter,mem_powersetCard] at hT;exact mem_powersetCard.mpr ⟨erase_subset_erase i hT.1.1,by rw[card_erase_of_mem hT.2,hT.1.2];omega⟩) (fun T₁ hT₁ T₂ hT₂ hEq=>by rw[<- insert_erase (Mf hT₁).2,<- insert_erase (Mf hT₂).2,hEq]) (fun U hU=>by
     rw[mem_powersetCard] at hU;have v0:i ∉ U:=fun h=>(mem_erase.mp (hU.1 h)).1 rfl
     exact ⟨insert i U,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (hU.1.trans (erase_subset i S)),by rw[card_insert_of_notMem v0,hU.2]⟩,mem_insert_self i U⟩,erase_insert v0⟩)
    rw[v1,Bc,card_erase_of_mem hi,<- Cl];congr 1;have v2:=Nat.add_one_mul_choose_eq (S.card-1) c'
    rw[Al (card_pos.mpr ⟨i,hi⟩)] at v2;linarith,<- Ac];rfl
lemma dc (k:ℕ) (hk:1<=k) (L d:R) (hL:0<L) (hd0:0<=d) (hdL:d<=L):d^2/(2*L)+d*(L-d)/(2*L*((k:R)+1))<=(1/((k:R)+1))*∑c∈range (k+1),max 0 (d-c*L/k):=by
 have v2:(0:R)<k:=(by exact_mod_cast hk);have v5:(0:R)<(k:R)+1:=(by positivity);let qZ:ℤ:=⌊(k:R)*d/L⌋;let q:ℕ:=qZ.toNat;have v0:(q:R)=qZ:=(by exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity)));have v1:(q:R)*L<=k*d:=(le_div_iff₀ hL).mp (v0 ▸ Int.floor_le _);have va:(k:R)*d<((q:R)+1)*L:=(div_lt_iff₀ hL).mp (v0 ▸ Int.lt_floor_add_one _);have v3:q<=k:=(by exact_mod_cast le_of_mul_le_mul_right (Bk v1 (Ae hdL (Bj v2))) hL);have v8:∑c∈range (q+1),(d-c*L/k)<=∑c∈range (k+1),max 0 (d-c*L/k):=Bk (Ax fun _ _=>le_max_right _ _) (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ v3)) fun _ _ _=>le_max_left _ _)
 have v4:∑c∈range (q+1),(c:R)=(q:R)*(q+1)/2:=by
  have v9:=congrArg (Nat.cast:ℕ->R) (show 2*∑c∈range (q+1),c=q*(q+1) by
   simpa [Cm] using Finset.sum_range_id_mul_two (q+1))
  push_cast at v9;linarith
 have vb:∑c∈range (q+1),(d-c*L/k)=((q:R)+1)*d-((q:R)*(q+1)/2)*(L/k):=by
  rw[Ab,Cp,Bg,Cq];simp_rw[mul_div_assoc];rw[<- sum_mul,v4];push_cast;ring
 have v7:2*(k:R)*L*((((q:R)+1)*d-((q:R)*(q+1)/2)*(L/k))-((k:R)+1)*(d^2/(2*L)+d*(L-d)/(2*L*((k:R)+1))))=((k:R)*d-q*L)*(((q:R)+1)*L-k*d):=by
  field_simp[Bm hL,Bm v2,Bm v5];ring
 have vc:((k:R)+1)*(d^2/(2*L)+d*(L-d)/(2*L*((k:R)+1)))<=((q:R)+1)*d-((q:R)*(q+1)/2)*(L/k):=by
  have v6:0<=((k:R)*d-q*L)*(((q:R)+1)*L-k*d):=Bh (by linarith) (by linarith);nlinarith only[v7,v6,show (0:R)<2*k*L by positivity]
 rw[one_div,<- div_eq_inv_mul,le_div_iff₀ v5];linarith
lemma e9 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hk:1<=S.card) (hL:0<a0 h S) {d:ℕ} (hd:d<=a0 h S):(d:R)*((a0 h S:R)-d)/(2*a0 h S*((S.card:R)+1))<=a6 h S d:=by
 unfold a6;rw[cx];set k:=S.card;set L:R:=(a0 h S:R);have v8:0<L:=(by change (0:R)<(a0 h S:R);exact_mod_cast hL);have v7:(0:R)<k:=(by exact_mod_cast hk);rw[<- Ba (fun T hT=>mem_range.mpr (An (card_le_card (Mp hT))))]
 have v3:∀c∈range (k+1),(1/((k:R)+1))*max 0 ((d:R)-c*L/k)<=∑T∈S.powerset.filter (fun T=>T.card=c),a5 S T*max 0 ((d:R)-a0 h T):=fun c hc=>by
  have v2:=Nat.lt_succ_iff.mp (Mg hc);rw[<- Bb];have v0:0<k.choose c:=Nat.choose_pos v2;have v6:(k.choose c:R)≠0:=(by exact_mod_cast Nat.ne_of_gt v0);have v4:(k:R)+1≠0:=(by positivity)
  rw[show ∑T∈S.powersetCard c,a5 S T*max 0 ((d:R)-a0 h T)=(1/(((k:R)+1)*k.choose c))*∑T∈S.powersetCard c,max 0 ((d:R)-a0 h T) by
   rw[Ac];exact J fun T hT=>by rw[c0 S v2 hT]]
  have vb:(k.choose c:R)*((d:R)-c*L/k)<=∑T∈S.powersetCard c,max 0 ((d:R)-a0 h T):=by
   refine Bk (Bl ?_) (Ax fun _ _=>le_max_right _ _)
   rw[Ab,Cp,Bc,Cq,show (∑T∈S.powersetCard c,(a0 h T:R))=c*k.choose c*L/k by
    rw[eq_div_iff (Bm v7),Cm];exact be h S v2];ring
  have va:(k.choose c:R)*max 0 ((d:R)-c*L/k)<=∑T∈S.powersetCard c,max 0 ((d:R)-a0 h T):=by
   rw[mul_max_of_nonneg _ _ (by positivity),Ci];exact max_le (Aw fun _ _=>le_max_left _ _) vb
  have v1:(0:R)<((k:R)+1)*k.choose c:=by
   have:(0:R)<k.choose c:=by exact_mod_cast v0
   positivity
  have v9:=Ae va (Bj (one_div_pos.mpr v1));rwa [show 1/(((k:R)+1)*k.choose c)*(k.choose c*max 0 ((d:R)-c*L/k))=1/((k:R)+1)*max 0 ((d:R)-c*L/k) by field_simp[v6,v4]] at v9
 have v5:=Ax v3;rw[<- Ac] at v5;have vc:=dc k hk L d v8 (by positivity) (by change (d:R)<=(a0 h S:R);exact_mod_cast hd);linarith
lemma bs {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hk:1<=S.card) (hge2:∀i∈S,2<=h i)
 {d:ℕ} (hd:d<=a0 h S):v1_exact (a0 h S:R) d<=a6 h S d:=by
 have v0:=c8 h S hge2;refine Bk ?_ (e9 h S hk (by omega) hd);unfold v1_exact;have hL:=b8 h S hk hge2;have v2:(d:R)<=a0 h S:=(by exact_mod_cast hd);have v1:2*(S.card:R)<=a0 h S:=(by exact_mod_cast v0);exact div_le_div_of_nonneg_left (Bh (by positivity) (by linarith)) (by positivity) (by nlinarith only[v1,show (0:R)<=a0 h S by positivity])
lemma cr {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hk:1<=S.card) (hge2:∀i∈S,2<=h i)
 {d:ℕ} (hd:d<=a0 h S):0<=a6 h S d:=by
 have v0:=bs h S hk hge2 hd;unfold v1_exact at v0;have v1:(d:R)<=a0 h S:=(by exact_mod_cast hd);have:=b8 h S hk hge2;exact Bk (div_nonneg (Bh (by positivity) (by linarith)) (by positivity)) v0
lemma ef {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hk:1<=S.card) (hge2:∀i∈S,2<=h i)
 {d₁ d₂:ℕ} (h12:d₁<=d₂) (hd₂:d₂<=a0 h S):a4 h S d₁<=a4 h S d₂:=by
 have hL:=b8 h S hk hge2
 induction d₂ with
 | zero=>rw[show d₁=0 by omega]
 | succ k ih =>
  by_cases v0:d₁=k+1
  . subst v0;exact le_rfl
  . have v1:=ca h S k hL
    have v4:=cr h S hk hge2 (by omega:k<=a0 h S);have v3:=cr h S hk hge2 hd₂;have v2:(0:R)<=1/(12*a0 h S):=(by positivity);linarith[ih (by omega) (by omega)]
lemma ea {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hk:1<=S.card) (hge2:∀i∈S,2<=h i) (g:R) (hg:0<=g) {d:ℕ} (hd:d<=a0 h S):W_s3 (a0 h S:R) g d (∑i∈S,(h i:R)^2) (v1_exact (a0 h S:R) d)<=ag h S g d:=by have hL:=b8 h S hk hge2;rw[c3 h S g d hL];unfold W_s3;have hI:a4 h S d<=(∑i∈S,(h i:R)^2)/12:=(by rw[<- ec h S hL];exact ef h S hk hge2 hd (le_refl _));have hV:=bs h S hk hge2 hd;have:=Ae hV (show 0<=g+d by positivity);linarith
lemma cg {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hL:0<a0 h S)
 {a b:ℕ} (hab:a<=b) (hb:2*b<=a0 h S+1) :
 a6 h S b-a6 h S a<=((b:R)-a)*((a0 h S:R)-a-b)/(2*a0 h S):=by
 have v0:(a0 h S:R)≠0:=(by positivity)
 induction b with
 | zero=>rw[show a=0 by omega];simp
 | succ k ih =>
  by_cases v1:a=k+1
  . subst v1;simp
  . have ih':=ih (by omega) (by omega)
    have hc:=e7 h S (show 2*((k:ℤ)+1)<=(a0 h S:ℤ)+1 by omega)
    have v2:a6 h S (k+1)-a6 h S k<=((a0 h S:R)-2*k-1)/(2*a0 h S):=by
     unfold a6;rw[e1]
     have hd:((k+1:ℕ):R)^2/(2*a0 h S)-(k:R)^2/(2*a0 h S)=(2*k+1)/(2*a0 h S):=by
      push_cast;field_simp[v0];ring
     have hh:(1/2:R)-(2*k+1)/(2*a0 h S)=((a0 h S:R)-2*k-1)/(2*a0 h S):=(by field_simp[v0];ring);linarith
    have v3:((k:R)-a)*((a0 h S:R)-a-k)/(2*a0 h S)+((a0 h S:R)-2*k-1)/(2*a0 h S)=(((k+1:ℕ):R)-a)*((a0 h S:R)-a-((k+1:ℕ):R))/(2*a0 h S):=by
     push_cast;field_simp[v0];ring
    linarith
lemma dm {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hL:0<a0 h S)
 {e s:ℕ} (hes:e<=s) (hs:s<=a0 h S-e) (he:2*e<=a0 h S) :
 a6 h S s-a6 h S e<=((s:R)-e)*((a0 h S:R)-e-s)/(2*a0 h S):=by
 by_cases v1:2*s<=a0 h S+1
 . exact cg h S hL hes v1
 . have v0:s<=a0 h S:=by omega
   have hb:=cg h S hL (by omega:e<=a0 h S-s) (by omega);rw[b9 h S v0 hL,Af v0] at hb;linarith[show ((a0 h S:R)-s-e)*((a0 h S:R)-e-((a0 h S:R)-s))/(2*a0 h S)=((s:R)-e)*((a0 h S:R)-e-s)/(2*a0 h S) by ring]
lemma c4 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hL:0<a0 h S)
 {e u:ℕ} (heu:e<=u) (hu:u<=a0 h S-e) (he:2*e<=a0 h S) :
 a4 h S u-a4 h S e<=((u:R)-e)*a6 h S e+((u:R)-e)^2*(3*a0 h S-4*e-2*u)/(12*a0 h S):=by
 have v1:(a0 h S:R)≠0:=(by positivity)
 induction u with
 | zero=>rw[show e=0 by omega];simp
 | succ k ih =>
  by_cases v0:e=k+1
  . subst v0;simp
  . have ih':=ih (by omega) (by omega)
    have v3:=ca h S k hL;have v6:=dm h S hL (by omega:e<=k) (by omega) he;have v5:=dm h S hL (by omega:e<=k+1) hu he
    have v4:((k:R)-e)^2*(3*a0 h S-4*e-2*k)/(12*a0 h S)+(((k:R)-e)*((a0 h S:R)-e-k)/(2*a0 h S)+(((k+1:ℕ):R)-e)*((a0 h S:R)-e-((k+1:ℕ):R))/(2*a0 h S))/2+1/(12*a0 h S)=(((k+1:ℕ):R)-e)^2*(3*a0 h S-4*e-2*((k+1:ℕ):R))/(12*a0 h S):=by
     push_cast;field_simp[v1];ring
    have v2:(((k+1:ℕ):R)-e)*a6 h S e=((k:R)-e)*a6 h S e+a6 h S e:=(by push_cast;ring);linarith
lemma de {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hL:0<a0 h S) (g:R) {d:ℕ} (hd:d<=a0 h S) (h2d:a0 h S<2*d):W_s2 (a0 h S:R) g d (∑i∈S,(h i:R)^2) (a6 h S d)<=ag h S g d:=by set L:=a0 h S;set e:=L-d;have v1:=c4 h S hL (by omega:e<=d) (by omega:d<=L-e) (by omega);have v0:=cb h S hd hL;rw[ec h S hL] at v0;rw[b9 h S hd hL,Af hd] at v1;have v2:((d:R)-((L:R)-d))^2*(3*L-4*((L:R)-d)-2*d)/(12*L)=(2*d-L)^3/(12*L):=(by ring);rw[c3 h S g d hL];unfold W_s2;linarith
lemma d1 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (p q:ℕ):(∑y∈range q,(a7 h S (p+y)+a7 h S (p+y+1)))=2*((a9 h S (p+q)+a7 h S (p+q)/2)-(a9 h S p+a7 h S p/2)):=by
 induction q with
 | zero=>simp
 | succ k ih =>
  rw[Ay,ih,show p+(k+1)=(p+k)+1 by omega,dw];ring
lemma bh {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (p q:ℕ) (hL:0<a0 h S):(∑x∈range p,∑y∈range q,(a3 h S ((x:ℤ)+q-y)+a3 h S ((x:ℤ)+q-y+1)))=2*(a4 h S (p+q)-a4 h S p-a4 h S q)+(p:R)*q*(p+q)/a0 h S:=by
 rw[Ca];trans ∑y∈range q,∑x∈range p,(a3 h S ((x:ℤ)+y+1)+a3 h S ((x:ℤ)+y+2))
 . exact Bw (fun y=>q-1-y) (fun y=>q-1-y) (fun y hy=>mem_range.mpr (by have:=Mg hy;omega)) (fun y hy=>mem_range.mpr (by have:=Mg hy;omega)) (fun y hy=>by have:=Mg hy;omega) (fun y hy=>by have:=Mg hy;omega) fun y hy=>by
    have:=Mg hy
    exact J fun x _=>by
     rw[show (x:ℤ)+q-y+1=(x:ℤ)+((q-1-y:ℕ):ℤ)+2 by omega,show (x:ℤ)+q-y=(x:ℤ)+((q-1-y:ℕ):ℤ)+1 by omega]
 . have v1:∀y∈range q,(∑x∈range p,(a3 h S ((x:ℤ)+y+1)+a3 h S ((x:ℤ)+y+2)))=(a7 h S (p+y)+a7 h S (p+y+1))-(a7 h S y+a7 h S (y+1)):=fun y _=>by
    rw[Aa]
    have ha:∑x∈range p,a3 h S ((x:ℤ)+y+1)=a7 h S (p+y)-a7 h S y:=by
     unfold a7;rw[add_comm p y,Az];have v0:∑x∈range p,a3 h S ((x:ℤ)+y+1)=∑x∈range p,a3 h S (((y+x:ℕ):ℤ)+1):=J fun x _=>by congr 1;push_cast;ring
     rw[v0];ring
    have hb:∑x∈range p,a3 h S ((x:ℤ)+y+2)=a7 h S (p+y+1)-a7 h S (y+1):=by
     unfold a7;rw[show p+y+1=(y+1)+p by omega,Az]
     have v0:∑x∈range p,a3 h S ((x:ℤ)+y+2)=∑x∈range p,a3 h S (((y+1+x:ℕ):ℤ)+1):=J fun x _=>by congr 1;push_cast;ring
     rw[v0];ring
    rw[ha,hb];ring
   rw[sum_congr rfl v1,Ab,d1];have hz:=d1 h S 0 q;simp only[Ch] at hz;rw[show a9 h S 0=0 by simp[a9],show a7 h S 0=0 by simp[a7],zero_div,Cg,Ck] at hz
   rw[hz];unfold a4;push_cast;field_simp[show (a0 h S:R)≠0 by exact_mod_cast hL.ne'];ring
lemma d2 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hL:0<a0 h S) {a b:ℕ} (hab:a+b<=a0 h S):a4 h S a+a4 h S b<=a4 h S (a+b):=by
 set L:=a0 h S;set c:=L-(a+b)
 have hK:a4 h S (a+b)-a4 h S a-a4 h S b=a4 h S L-a4 h S a-a4 h S b-a4 h S c:=by
  have:=cb h S (by omega:c<=L) hL;rw[show L-c=a+b by omega] at this;linarith
 have v6:a4 h S (b+c)-a4 h S b-a4 h S c=a4 h S L-a4 h S a-a4 h S b-a4 h S c:=by
  have:=cb h S (by omega:a<=L) hL;rw[show L-a=b+c by omega] at this;linarith
 have v5:a4 h S (c+a)-a4 h S c-a4 h S a=a4 h S L-a4 h S a-a4 h S b-a4 h S c:=by
  have:=cb h S (by omega:b<=L) hL;rw[show L-b=c+a by omega] at this;linarith
 have v0:(∑_x∈range a,∑_y∈range b,∑_z∈range c,(2:R))<=∑x∈range a,∑y∈range b,∑z∈range c,((a3 h S ((x:ℤ)+b-y)+a3 h S ((x:ℤ)+b-y+1))+(a3 h S ((y:ℤ)+c-z)+a3 h S ((y:ℤ)+c-z+1))+(a3 h S ((z:ℤ)+a-x)+a3 h S ((z:ℤ)+a-x+1))):=Ax fun x _=>Ax fun y _=>Ax fun z _=>by
  have h1:=aq h S (x:=(x:ℤ)+b-y+1) (y:=(y:ℤ)+c-z) (z:=(z:ℤ)+a-x) (by omega);have h2:=aq h S (x:=(x:ℤ)+b-y) (y:=(y:ℤ)+c-z+1) (z:=(z:ℤ)+a-x) (by omega);have h3:=aq h S (x:=(x:ℤ)+b-y) (y:=(y:ℤ)+c-z) (z:=(z:ℤ)+a-x+1) (by omega);have h4:=aq h S (x:=(x:ℤ)+b-y+1) (y:=(y:ℤ)+c-z+1) (z:=(z:ℤ)+a-x) (by omega);have h5:=aq h S (x:=(x:ℤ)+b-y+1) (y:=(y:ℤ)+c-z) (z:=(z:ℤ)+a-x+1) (by omega);have h6:=aq h S (x:=(x:ℤ)+b-y) (y:=(y:ℤ)+c-z+1) (z:=(z:ℤ)+a-x+1) (by omega);linarith
 have v1:(∑_x∈range a,∑_y∈range b,∑_z∈range c,(2:R))<=(∑x∈range a,∑y∈range b,∑_z∈range c,(a3 h S ((x:ℤ)+b-y)+a3 h S ((x:ℤ)+b-y+1)))+(∑_x∈range a,∑y∈range b,∑z∈range c,(a3 h S ((y:ℤ)+c-z)+a3 h S ((y:ℤ)+c-z+1)))+(∑x∈range a,∑_y∈range b,∑z∈range c,(a3 h S ((z:ℤ)+a-x)+a3 h S ((z:ℤ)+a-x+1))):=by
  refine Bk v0 (Bl ?_);simp_rw[<- Aa]
 rw[show (∑_x∈range a,∑_y∈range b,∑_z∈range c,(2:R))=2*a*b*c by simp[sum_const,nsmul_eq_mul];ring,show (∑x∈range a,∑y∈range b,∑_z∈range c,(a3 h S ((x:ℤ)+b-y)+a3 h S ((x:ℤ)+b-y+1)))=(c:R)*(2*(a4 h S (a+b)-a4 h S a-a4 h S b)+(a:R)*b*(a+b)/L) by
  simp_rw[Cp,Bg,Cq,<- Ac];rw[bh h S a b hL],
  show (∑_x∈range a,∑y∈range b,∑z∈range c,(a3 h S ((y:ℤ)+c-z)+a3 h S ((y:ℤ)+c-z+1)))=(a:R)*(2*(a4 h S (b+c)-a4 h S b-a4 h S c)+(b:R)*c*(b+c)/L) by
   rw[Cp,Bg,Cq,bh h S b c hL],
  show (∑x∈range a,∑_y∈range b,∑z∈range c,(a3 h S ((z:ℤ)+a-x)+a3 h S ((z:ℤ)+a-x+1)))=(b:R)*(2*(a4 h S (c+a)-a4 h S c-a4 h S a)+(c:R)*a*(c+a)/L) by
   simp_rw[Cp,Bg,Cq,<- Ac];rw[Ca,bh h S c a hL],
  hK,v6,v5] at v1
 have v2:(0:R)<L:=(by exact_mod_cast hL);have v3:(a:R)+b+c=L:=(by exact_mod_cast (by omega:a+b+c=L))
 have v4:(c:R)*(2*(a4 h S L-a4 h S a-a4 h S b-a4 h S c)+(a:R)*b*(a+b)/L)+(a:R)*(2*(a4 h S L-a4 h S a-a4 h S b-a4 h S c)+(b:R)*c*(b+c)/L)+(b:R)*(2*(a4 h S L-a4 h S a-a4 h S b-a4 h S c)+(c:R)*a*(c+a)/L)=2*L*(a4 h S L-a4 h S a-a4 h S b-a4 h S c)+2*a*b*c:=by
  field_simp[Bm v2];rw[<- v3];ring
 rw[v4] at v1;nlinarith only[v1,v2,hK]
lemma df (v m:ℕ) (hm1:v<=m+1) (hm2:m+1<2*v):(((range v)×ˢ(range v)).filter (fun p=>p.1+p.2=m)).card=2*v-1-m:=by rw[<- Bg (2*v-1-m)];refine card_bij (fun p _=>p.1-(m+1-v)) (fun p hp=>by rw[mem_filter,Cc,mem_range,mem_range] at hp;rw[mem_range];omega) (fun p₁ hp₁ p₂ hp₂ hEq=>by rw[mem_filter,Cc,mem_range,mem_range] at hp₁ hp₂;ext <;> omega) (fun k hk=>⟨(k+(m+1-v),v-1-k),by rw[mem_range] at hk;rw[mem_filter,Cc,mem_range,mem_range];exact ⟨⟨by omega,by omega⟩,by dsimp;omega⟩,by dsimp;omega⟩)
lemma dn (v:ℕ) (hv:1<=v) (f:ℕ->R):∑p∈((range v)×ˢ(range v)).filter (fun p=>v-1<=p.1+p.2),f (p.1+p.2)=∑k∈range v,((v-k:ℕ):R)*f (v-1+k):=by
 let P:=((range v)×ˢ(range v)).filter (fun p=>v-1<=p.1+p.2);rw[<- Ba (s:=P) (t:=Ico (v-1) (2*v-1)) (g:=fun p=>p.1+p.2) (fun p hp=>by rw[mem_filter,Cc,mem_range,mem_range] at hp;rw[mem_Ico];omega)]
 trans ∑s∈Ico (v-1) (2*v-1),((2*v-1-s:ℕ):R)*f s
 . refine J fun s hs=>?_;rw[mem_Ico] at hs
   rw[J fun p hp=>by rw[(Mf hp).2],Cp,Cq,show P.filter (fun p=>p.1+p.2=s)=((range v)×ˢ(range v)).filter (fun p=>p.1+p.2=s) by
    ext p;simp only[P,mem_filter];exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,by omega⟩,h.2⟩⟩,
    df v s (by omega) (by omega)]
 . exact sum_bij (fun s _=>s-(v-1)) (fun s hs=>by rw[mem_Ico] at hs;rw[mem_range];omega) (fun s₁ hs₁ s₂ hs₂ hEq=>by rw[mem_Ico] at hs₁ hs₂;omega) (fun k hk=>⟨v-1+k,mem_Ico.mpr ⟨by omega,by rw[mem_range] at hk;omega⟩,by omega⟩) (fun s hs=>by rw[mem_Ico] at hs;rw[show 2*v-1-s=v-(s-(v-1)) by omega,show v-1+(s-(v-1))=s by omega])
lemma cc {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (v:ℕ):(∑k∈range v,((v-k:ℕ):R)*a3 h S ((v:ℤ)+k+1))=a9 h S (2*v)+a7 h S (2*v)-((v:R)+1)*a7 h S v-a9 h S v:=by
 have v1:a9 h S (2*v)+a7 h S (2*v)=∑j∈range (2*v),((2*v-j:ℕ):R)*a3 h S ((j:ℤ)+1):=by
  unfold a9 a7;rw[<- Aa];refine J fun j hj=>?_;have:=Mg hj;rw[show ((2*v-j:ℕ):R)=((2*v-1-j:ℕ):R)+1 by rw[show 2*v-j=(2*v-1-j)+1 by omega];push_cast;rfl];ring
 have v0:((v:R)+1)*a7 h S v+a9 h S v=∑j∈range v,((2*v-j:ℕ):R)*a3 h S ((j:ℤ)+1):=by
  unfold a9 a7;rw[Ac,<- Aa];refine J fun j hj=>?_;have:=Mg hj;rw[show ((2*v-j:ℕ):R)=(v:R)+1+((v-1-j:ℕ):R) by rw[show 2*v-j=v+1+(v-1-j) by omega];push_cast;rfl];ring
 rw[sub_sub,v1,v0];conv_rhs=>rw[show 2*v=v+v by omega,Az]
 have v2:∑k∈range v,((v+v-(v+k):ℕ):R)*a3 h S (((v+k:ℕ):ℤ)+1)=∑k∈range v,((v-k:ℕ):R)*a3 h S ((v:ℤ)+k+1):=J fun k _=>by rw[show v+v-(v+k)=v-k by omega];push_cast;rfl
 rw[v2];ring
lemma d8 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (v:ℕ):(∑k∈range v,((v-1-k:ℕ):R)*a3 h S ((v:ℤ)+k+1))=a9 h S (2*v)-v*a7 h S v-a9 h S v:=by
 have v1:a9 h S (2*v)=(∑j∈range v,((2*v-1-j:ℕ):R)*a3 h S ((j:ℤ)+1))+(∑k∈range v,((v-1-k:ℕ):R)*a3 h S ((v:ℤ)+k+1)):=by
  unfold a9;conv_lhs=>rw[show 2*v=v+v by omega,Az]
  congr 1
  . exact J fun _ _=>by rw[<- show 2*v=v+v by omega]
  . exact J fun k _=>by rw[show v+v-1-(v+k)=v-1-k by omega];push_cast;rfl
 have v0:(∑j∈range v,((2*v-1-j:ℕ):R)*a3 h S ((j:ℤ)+1))=v*a7 h S v+a9 h S v:=by
  unfold a9 a7;rw[Ac,<- Aa];refine J fun j hj=>?_;have:=Mg hj;rw[show ((2*v-1-j:ℕ):R)=(v:R)+((v-1-j:ℕ):R) by rw[show 2*v-1-j=v+(v-1-j) by omega];push_cast;rfl];ring
 linarith
lemma cs {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hL:0<a0 h S) (v:ℕ):a4 h S v+a4 h S (2*v)<=3*v*a6 h S v:=by
 rcases v with _ | v'
 . simp[cq,e0]
 set v:=v'+1;let P:=((range v)×ˢ(range v)).filter (fun p=>v-1<=p.1+p.2)
 have v6:∑p∈P,(if p.1+p.2=v-1 then a3 h S ((v:ℤ)+1) else a3 h S ((p.1:ℤ)+p.2+1)+a3 h S ((p.1:ℤ)+p.2+2))<=∑p∈P,(if p.1+p.2=v-1 then (1:R) else 2)*(a3 h S ((p.1:ℤ)+1)+a3 h S ((p.2:ℤ)+1)):=Ax fun p _=>by
  by_cases v0:p.1+p.2=v-1
  . rw[Cn v0,Cn v0,one_mul,show (v:ℤ)+1=((p.1:ℤ)+1)+((p.2:ℤ)+1) by omega];exact cp h S _ _
  . rw[Co v0,Co v0]
    have h1:=cp h S ((p.1:ℤ)+1) ((p.2:ℤ)+1);rw[show ((p.1:ℤ)+1)+((p.2:ℤ)+1)=(p.1:ℤ)+p.2+2 by omega] at h1
    have h2:=dz h S (show (p.1:ℤ)+p.2+1<=(p.1:ℤ)+p.2+2 by omega);linarith
 have v3:(∑p∈P,(if p.1+p.2=v-1 then a3 h S ((v:ℤ)+1) else a3 h S ((p.1:ℤ)+p.2+1)+a3 h S ((p.1:ℤ)+p.2+2)))=(∑k∈range v,((v-1-k:ℕ):R)*a3 h S ((v:ℤ)+k+1))+(∑k∈range v,((v-k:ℕ):R)*a3 h S ((v:ℤ)+k+1)):=by
  have v1:=dn v (by omega) (fun s=>if s=v-1 then a3 h S ((v:ℤ)+1) else a3 h S ((s:ℤ)+1)+a3 h S ((s:ℤ)+2))
  have v4:∑p∈P,(if p.1+p.2=v-1 then a3 h S ((v:ℤ)+1) else a3 h S ((p.1:ℤ)+p.2+1)+a3 h S ((p.1:ℤ)+p.2+2))=∑k∈range v,((v-k:ℕ):R)*(if k=0 then a3 h S ((v:ℤ)+1) else a3 h S ((v:ℤ)+k)+a3 h S ((v:ℤ)+k+1)):=by
   trans ∑p∈P,(if p.1+p.2=v-1 then a3 h S ((v:ℤ)+1) else a3 h S (((p.1+p.2:ℕ):ℤ)+1)+a3 h S (((p.1+p.2:ℕ):ℤ)+2))
   . exact J fun _ _=>by push_cast;rfl
   . rw[v1];refine J fun k _=>?_;by_cases hk:k=0
     . subst hk;simp
     . rw[Co (by omega),Co hk,show ((v-1+k:ℕ):ℤ)+1=(v:ℤ)+k by omega,show ((v-1+k:ℕ):ℤ)+2=(v:ℤ)+k+1 by omega]
  rw[v4];trans (∑k∈range v,if k=0 then (0:R) else ((v-k:ℕ):R)*a3 h S ((v:ℤ)+k))+(∑k∈range v,((v-k:ℕ):R)*a3 h S ((v:ℤ)+k+1))
  . rw[<- Aa];refine J fun k _=>?_
    by_cases hk:k=0
    . simp[hk]
    . simp[hk];ring
  . congr 1;rw[show v=v'+1 from rfl,sum_range_succ',Ay]
    simp only[↓reduceIte,Cg,Ak,Nat.sub_self,Nat.cast_zero,Cj]
    exact J fun j _=>by
     rw[Co (Nat.succ_ne_zero j),show v'+1-(j+1)=v'-j by omega,show (((v'+1:ℕ):ℤ)+((j+1:ℕ):ℤ))=((v'+1:ℕ):ℤ)+j+1 by omega]
 have v2:(∑p∈P,(if p.1+p.2=v-1 then (1:R) else 2)*(a3 h S ((p.1:ℤ)+1)+a3 h S ((p.2:ℤ)+1)))=2*((2*v-1)*a7 h S v-2*a9 h S v):=by
  have v5:(∑p∈P,(if p.1+p.2=v-1 then (1:R) else 2)*a3 h S ((p.2:ℤ)+1))=∑p∈P,(if p.1+p.2=v-1 then (1:R) else 2)*a3 h S ((p.1:ℤ)+1):=Bw (fun p=>(p.2,p.1)) (fun p=>(p.2,p.1)) (fun p hp=>by simp only[P,mem_filter,Cc,mem_range] at hp ⊢;exact ⟨⟨hp.1.2,hp.1.1⟩,by omega⟩) (fun p hp=>by simp only[P,mem_filter,Cc,mem_range] at hp ⊢;exact ⟨⟨hp.1.2,hp.1.1⟩,by omega⟩) (fun _ _=>rfl) (fun _ _=>rfl) fun p _=>by dsimp;rw[add_comm p.2 p.1]
  rw[J fun _ _=>mul_add _ _ _,Aa,v5,<- two_mul];congr 1;trans ∑i∈range v,(2*(i:R)+1)*a3 h S ((i:ℤ)+1)
  . simp only[P];rw[Bz,sum_product];refine J fun i hi=>?_;have:=Mg hi
    dsimp only;rw[J fun j _=>show (if v-1<=i+j then (if i+j=v-1 then (1:R) else 2)*a3 h S ((i:ℤ)+1) else 0)=(if v-1<=i+j then (if i+j=v-1 then (1:R) else 2) else 0)*a3 h S ((i:ℤ)+1) by split_ifs <;> ring,<- sum_mul];congr 1;trans (∑j∈range v,if j=v-1-i then (1:R) else 0)+(∑j∈range v,if v-i<=j then (2:R) else 0)
    . rw[<- Aa];refine J fun j _=>?_
      by_cases h1:j=v-1-i
      . rw[Cn (by omega),Cn (by omega),Cn h1,Co (by omega)];ring
      . by_cases h2:v-i<=j
        . rw[Cn (by omega),Co (by omega),Co h1,Cn h2];ring
        . rw[Co (by omega),Co h1,Co h2];ring
    . rw[sum_ite_eq' (range v) (v-1-i),Cn (mem_range.mpr (by omega)),<- Bz,Cp,Cq,show (range v).filter (fun j=>v-i<=j)=Ico (v-i) v by ext j;simp[mem_Ico];omega,Nat.card_Ico,show v-(v-i)=i by omega];ring
  . unfold a7 a9;rw[Ac,Ac,<- Ab];refine J fun i hi=>?_
    have:=Mg hi;rw[Af (by omega:i<=v-1),Af (by omega:1<=v),Ah];ring
 rw[v3,d8,cc,v2] at v6;unfold a4 a6 at *;rw[show ((2*v:ℕ):R)=2*v by push_cast;ring]
 have v7:2*(3*v*(a7 h S v-(v:R)^2/(2*a0 h S))-((a9 h S v+a7 h S v/2-(v:R)^3/(6*a0 h S))+(a9 h S (2*v)+a7 h S (2*v)/2-(2*(v:R))^3/(6*a0 h S))))=2*((2*v-1)*a7 h S v-2*a9 h S v)-((a9 h S (2*v)-v*a7 h S v-a9 h S v)+(a9 h S (2*v)+a7 h S (2*v)-((v:R)+1)*a7 h S v-a9 h S v)):=by
  field_simp[show (a0 h S:R)≠0 by positivity];ring
 linarith
lemma av {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hL:0<a0 h S) {v:ℕ} (hv:2*v<=a0 h S):a4 h S v<=v*a6 h S v:=by have h3:=cs h S hL v;have v0:=d2 h S hL (a:=v) (b:=v) (by omega);rw[show v+v=2*v by omega] at v0;linarith
lemma d9 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hL:0<a0 h S)
 {v:ℕ} (hv1:1<=v) (hv2:2*(v+1)<=a0 h S):((v+1:ℕ):R)*a4 h S v<=v*a4 h S (v+1):=by
 have h1:=av h S hL (by omega:2*v<=a0 h S);have h2:=av h S hL hv2;have v0:=ca h S v hL;have v1:(1:R)<=v:=by exact_mod_cast hv1
 have v2:(0:R)<1/(12*a0 h S):=(by positivity);push_cast at h2 ⊢;by_cases hV:a6 h S v<=a6 h S (v+1) <;> nlinarith only[h1,h2,v0,v1,v2,hV]
lemma ct {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hL:0<a0 h S)
    {u e:ℕ} (hue:u<=e) (he:2*e<=a0 h S):a4 h S u<=u*a6 h S e:=by
  rcases u with _ | u'
  . simp[cq]
  set u:=u'+1;have v1:(0:R)<e:=by exact_mod_cast (by omega:1<=e)
  have v2:(e:R)*a4 h S u<=u*a4 h S e:=by
    induction e with
    | zero=>omega
    | succ k ih =>
      by_cases v5:u=k+1
      . rw[v5]
      . have v0:(0:R)<k:=by exact_mod_cast (by omega:1<=k)
        have v4:=ih (by omega) (by omega) v0;have v3:=d9 h S hL (by omega) he
        exact le_of_mul_le_mul_left (calc (k:R)*(((k+1:ℕ):R)*a4 h S u)=((k+1:ℕ):R)*(k*a4 h S u):=by ring
          _<=((k+1:ℕ):R)*(u*a4 h S k):=Ae v4 (by positivity)
          _=(u:R)*(((k+1:ℕ):R)*a4 h S k):=by ring
          _<=(u:R)*(k*a4 h S (k+1)):=Ae v3 (by positivity)
          _=(k:R)*(u*a4 h S (k+1)):=by ring) v0
  exact le_of_mul_le_mul_left (calc (e:R)*a4 h S u<=u*a4 h S e:=v2
    _<=u*(e*a6 h S e):=Ae (av h S hL he) (by positivity)
    _=(e:R)*(u*a6 h S e):=by ring) v1
lemma ed {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hL:0<a0 h S) {d:ℕ} (hd:d<=a0 h S):v2_bound (a0 h S:R) d (∑i∈S,(h i:R)^2)<=a6 h S d:=by
 set L:=a0 h S;set e:=min d (L-d);have he:2*e<=L:=(by omega);have v5:e<=L:=(by omega)
 have v8:a6 h S e=a6 h S d:=by
  by_cases v1:d<=L-d
  . simp[e,min_eq_left v1]
  . simp only[e,min_eq_right (le_of_not_ge v1)];exact b9 h S hd hL
 have v9:=av h S hL he;have v3:=c4 h S hL (u:=L-e) (by omega) (le_refl _) he;have v4:=cb h S v5 hL;rw[ec h S hL] at v4;have v0:(0:R)<L:=(by exact_mod_cast hL)
 have v2:((L-e:ℕ):R)-e=|(L:R)-2*d|:=by
  rw[Af v5];by_cases v1:d<=L-d
  . have:2*(d:R)<=L:=by exact_mod_cast (by omega:2*d<=L)
    rw[show e=d from min_eq_left v1,abs_of_nonneg (by linarith)];ring
  . have:(L:R)<=2*d:=by exact_mod_cast (by omega:L<=2*d)
    rw[show e=L-d from min_eq_right (le_of_not_ge v1),Af hd,abs_of_nonpos (by linarith)];ring
 have v6:3*(L:R)-4*e-2*((L-e:ℕ):R)=|(L:R)-2*d|:=(by rw[<- v2,Af v5];ring);rw[v2,v6,v8] at v3;rw[v8] at v9
 have v7:(∑i∈S,(h i:R)^2)/12<=L*a6 h S d+|(L:R)-2*d|^3/(12*L):=by
  have vb:|(L:R)-2*d|^2*|(L:R)-2*d|/(12*L)=|(L:R)-2*d|^3/(12*L):=(by ring);have va:(L:R)*a6 h S d=2*e*a6 h S d+|(L:R)-2*d| * a6 h S d:=(by rw[<- v2,Af v5];ring);change a4 h S (L-e)-a4 h S e<=_ at v3;change a4 h S (L-e)+a4 h S e=_ at v4;linarith
 unfold v2_bound;have vc:=div_le_div_of_nonneg_right v7 (Bj v0)
 have vd:((L:R)*a6 h S d+|(L:R)-2*d|^3/(12*L))/L=a6 h S d+|(L:R)-2*d|^3/(12*L^2):=by
  field_simp[Bm v0]
 have ve:(∑i∈S,(h i:R)^2)/12/L=(∑i∈S,(h i:R)^2)/(12*L):=(by field_simp[Bm v0]);linarith
lemma bl {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hk:1<=S.card) (hge2:∀i∈S,2<=h i) {v:ℕ} (hv:2*v<=a0 h S):2*a4 h S v<=(2*v+1)*a6 h S v-(v:R)^2/(6*a0 h S):=by
 have hL:=b8 h S hk hge2
 rcases v with _ | v'
 . simp[cq,e0]
 set v:=v'+1;let P:=((range v)×ˢ(range v)).filter (fun p=>v-1<=p.1+p.2);have v3:∑p∈P,a3 h S ((p.1:ℤ)+p.2+2)<=∑p∈P,(a3 h S ((p.1:ℤ)+1)+a3 h S ((p.2:ℤ)+1)):=Ax fun p _=>by rw[show (p.1:ℤ)+p.2+2=((p.1:ℤ)+1)+((p.2:ℤ)+1) by omega];exact cp h S _ _
 have v2:(∑p∈P,a3 h S ((p.1:ℤ)+p.2+2))=∑k∈range v,((v-k:ℕ):R)*a3 h S ((v:ℤ)+k+1):=by
  trans ∑p∈P,a3 h S (((p.1+p.2:ℕ):ℤ)+2)
  . exact J fun _ _=>by push_cast;rfl
  . rw[dn v (by omega) (fun s=>a3 h S ((s:ℤ)+2))]
    exact J fun k _=>by rw[show ((v-1+k:ℕ):ℤ)+2=(v:ℤ)+k+1 by omega]
 have v1:(∑p∈P,(a3 h S ((p.1:ℤ)+1)+a3 h S ((p.2:ℤ)+1)))=2*(v*a7 h S v-a9 h S v):=by
  rw[Aa,show (∑p∈P,a3 h S ((p.2:ℤ)+1))=∑p∈P,a3 h S ((p.1:ℤ)+1) from Bw (fun p=>(p.2,p.1)) (fun p=>(p.2,p.1)) (fun p hp=>by simp only[P,mem_filter,Cc,mem_range] at hp ⊢;exact ⟨⟨hp.1.2,hp.1.1⟩,by omega⟩) (fun p hp=>by simp only[P,mem_filter,Cc,mem_range] at hp ⊢;exact ⟨⟨hp.1.2,hp.1.1⟩,by omega⟩) (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl),<- two_mul];congr 1
  trans ∑i∈range v,((i+1:ℕ):R)*a3 h S ((i:ℤ)+1)
  . simp only[P];rw[Bz,sum_product];refine J fun i hi=>?_;have:=Mg hi
    dsimp only;rw[<- Bz,Cp,Cq,show (range v).filter (fun j=>v-1<=i+j)=Ico (v-1-i) v by ext j;simp[mem_Ico];omega,Nat.card_Ico,show v-(v-1-i)=i+1 by omega]
  . unfold a7 a9;rw[Ac,<- Ab];refine J fun i hi=>?_;have:=Mg hi
    rw[show ((v-1-i:ℕ):R)=(v:R)-((i+1:ℕ):R) by rw[show v-1-i=v-(i+1) by omega,Af (by omega)]];ring
 rw[v2,cc,v1] at v3;have v0:=d2 h S hL (a:=v) (b:=v) (by omega);rw[show v+v=2*v by omega] at v0
 have v5:=cr h S hk hge2 hv
 have v4:(3*(v:R)+3/2)*a6 h S v-(a4 h S v+a4 h S (2*v)+a6 h S (2*v)/2+(v:R)^2/(4*a0 h S))=2*(v*a7 h S v-a9 h S v)-(a9 h S (2*v)+a7 h S (2*v)-((v:R)+1)*a7 h S v-a9 h S v):=by
  unfold a4 a6;rw[show ((2*v:ℕ):R)=2*v by push_cast;ring];field_simp[show (a0 h S:R)≠0 by positivity];ring
 linarith[show (2*(v:R)+1)*a6 h S v=(2/3)*((3*v+3/2)*a6 h S v) by ring,show (v:R)^2/(6*a0 h S)=(2/3)*((v:R)^2/(4*a0 h S)) by ring]
lemma dg {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hk:1<=S.card) (hge2:∀i∈S,2<=h i) (g:R) {d:ℕ} (hd:d<=a0 h S):W_s0 (a0 h S:R) g d (a6 h S d)<=ag h S g d:=by
 have hL:=b8 h S hk hge2;set L:=a0 h S;have v4:(L:R)≠0:=by positivity
 rw[c3 h S g d hL];unfold W_s0
 by_cases v2:2*d<=L
 . have v6:2*(d:R)<=L:=by exact_mod_cast v2
   rw[min_eq_left (by linarith),Bt (by linarith)];have v1:=bl h S hk hge2 v2;have v5:(3*g*(d:R)^2+(d:R)^3+(d:R)^2-0^3)/(6*L)=(3*g*(d:R)^2+(d:R)^3)/(6*L)+(d:R)^2/(6*L):=(by field_simp[v4];ring);linarith
 . set e:=L-d;have he:2*e<=L:=by omega
   have v6:(L:R)<=2*d:=(by exact_mod_cast (by omega:L<=2*d));have v0:(e:R)=(L:R)-d:=Af hd;rw[min_eq_right (by linarith),Bu (by linarith),<- v0];have v1:=bl h S hk hge2 he;have v3:=c4 h S hL (u:=d) (by omega) (by omega) he;rw[b9 h S hd hL] at v1 v3;have v7:2*(((d:R)-e)*a6 h S d+((d:R)-e)^2*(3*L-4*e-2*d)/(12*L))=2*(2*d-L)*a6 h S d+(2*d-L)^3/(6*L):=(by rw[v0];field_simp[v4];ring);have v8:(2*(e:R)+1)*a6 h S d+2*(2*d-L)*a6 h S d=(2*d+1)*a6 h S d:=(by rw[v0];ring);have v5:(3*g*(d:R)^2+(d:R)^3+(e:R)^2-(2*d-L)^3)/(6*L)=(3*g*(d:R)^2+(d:R)^3)/(6*L)+(e:R)^2/(6*L)-(2*d-L)^3/(6*L):=(by field_simp[v4]);change 2*a4 h S e<=_ at v1;change a4 h S d-a4 h S e<=_ at v3;linarith
lemma bi (K:ℕ) (f:ℕ->R):(∑p∈((range (K+1))×ˢ(range (K+1))×ˢ(range (K+1))).filter (fun p=>p.1+p.2.1+p.2.2=K),f p.1)=∑i∈range (K+1),((K+1-i:ℕ):R)*f i:=by
 let T:=((range (K+1))×ˢ(range (K+1))×ˢ(range (K+1))).filter (fun p=>p.1+p.2.1+p.2.2=K);rw[<- Ba (fun p hp=>(mem_product.mp (Mf hp).1).1)];refine J fun i hi=>?_;have v0:=Mg hi;rw[J fun p hp=>by rw[(Mf hp).2],Cp,Cq];congr 1;norm_cast
 rw[<- Bg (K+1-i)]
 refine card_bij (fun p _=>p.2.1) (fun p hp=>mem_range.mpr (by have:=(Mf hp).2;have:=(Mf (Mf hp).1).2;omega)) ?_ ?_
 . rintro ⟨a1,b1,c1⟩ hp₁ ⟨a2,b2,c2⟩ hp₂ hEq;rw[mem_filter] at hp₁ hp₂
   have v1:=(Mf hp₁.1).2;have v2:=(Mf hp₂.1).2;dsimp at hp₁ hp₂ v1 v2 hEq;have hc:c1=c2:=(by omega);subst hc;subst hEq;rw[hp₁.2,hp₂.2]
 . intro v hv;rw[mem_range] at hv
   exact ⟨(i,v,K-i-v),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr v0,mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩⟩,by dsimp;omega⟩,rfl⟩,rfl⟩
lemma dh (K:ℕ) (f:ℕ->R):(∑p∈((range (K+1))×ˢ(range (K+1))×ˢ(range (K+1))).filter (fun p=>p.1+p.2.1+p.2.2=K),f p.2.1)=∑i∈range (K+1),((K+1-i:ℕ):R)*f i:=by rw[<- bi K f];exact Bw (fun p=>(p.2.1,p.1,p.2.2)) (fun p=>(p.2.1,p.1,p.2.2)) (fun ⟨_,_,_⟩ h=>by simp only[mem_filter,Cc,mem_range] at h ⊢;exact ⟨⟨h.1.2.1,h.1.1,h.1.2.2⟩,by omega⟩) (fun ⟨_,_,_⟩ h=>by simp only[mem_filter,Cc,mem_range] at h ⊢;exact ⟨⟨h.1.2.1,h.1.1,h.1.2.2⟩,by omega⟩) (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
lemma di (K:ℕ) (f:ℕ->R):(∑p∈((range (K+1))×ˢ(range (K+1))×ˢ(range (K+1))).filter (fun p=>p.1+p.2.1+p.2.2=K),f p.2.2)=∑i∈range (K+1),((K+1-i:ℕ):R)*f i:=by rw[<- bi K f];exact Bw (fun p=>(p.2.2,p.2.1,p.1)) (fun p=>(p.2.2,p.2.1,p.1)) (fun ⟨_,_,_⟩ h=>by simp only[mem_filter,Cc,mem_range] at h ⊢;exact ⟨⟨h.1.2.2,h.1.2.1,h.1.1⟩,by omega⟩) (fun ⟨_,_,_⟩ h=>by simp only[mem_filter,Cc,mem_range] at h ⊢;exact ⟨⟨h.1.2.2,h.1.2.1,h.1.1⟩,by omega⟩) (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
lemma b4 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (M g hh t:ℕ) (hgM:g<M) (htg:t<g) (hh2:2<=hh):ag h S g (M-t)-2*(∑i∈range (M-g-1+hh),(((M-g-1+hh)-i:ℕ):R)*a3 h S (((M-t:ℕ):ℤ)-i))=((2*(g:R)+2-M)+((g:R)+1-t)-2-2*hh)*a7 h S (M-t)-2*a9 h S (g+1-t-hh):=by
 set d:=M-t;set K1:=M-g-1+hh;set u:=g+1-t;set uu:=u-hh
 have v2:∀j∈range d,(if d-1-j<K1 then ((K1-(d-1-j):ℕ):R) else 0)=((j:R)+1-((u:R)-hh))+(if j<uu then ((uu-1-j:ℕ):R) else 0):=fun j hj=>by
  rw[mem_range] at hj;by_cases v3:j<uu
  . rw[Co (by omega),Cn v3]
    have hq:=congrArg (Nat.cast:ℕ->R) (show uu-1-j+j+1+hh=u by omega)
    push_cast at hq;linarith
  . rw[Cn (by omega),Co v3]
    have hq:=congrArg (Nat.cast:ℕ->R) (show K1-(d-1-j)+u=j+1+hh by omega)
    push_cast at hq;linarith
 have v0:(∑i∈range K1,((K1-i:ℕ):R)*a3 h S ((d:ℤ)-i))=∑j∈range d,(if d-1-j<K1 then ((K1-(d-1-j):ℕ):R) else 0)*a3 h S ((j:ℤ)+1):=by
  trans ∑i∈(range K1).filter (fun i=>i<d),((K1-i:ℕ):R)*a3 h S ((d:ℤ)-i)
  . rw[<- sum_filter_add_sum_filter_not (range K1) (fun i=>i<d)]
    have hz:∑i∈(range K1).filter (fun i=>¬ i<d),((K1-i:ℕ):R)*a3 h S ((d:ℤ)-i)=0:=Av fun i hi=>by rw[cj h S (by have:=(Mf hi).2;omega),Ci]
    rw[hz,Cg]
  . trans ∑j∈(range d).filter (fun j=>d-1-j<K1),((K1-(d-1-j):ℕ):R)*a3 h S ((j:ℤ)+1)
    . exact Bw (fun i=>d-1-i) (fun j=>d-1-j) (fun i hi=>by rw[mem_filter,mem_range] at hi ⊢;exact ⟨by omega,by omega⟩) (fun j hj=>by rw[mem_filter,mem_range] at hj ⊢;exact ⟨by omega,by omega⟩) (fun i hi=>by rw[mem_filter,mem_range] at hi;omega) (fun j hj=>by rw[mem_filter,mem_range] at hj;omega) fun i hi=>by
       rw[mem_filter,mem_range] at hi;rw[show d-1-(d-1-i)=i by omega,show ((d-1-i:ℕ):ℤ)+1=(d:ℤ)-i by omega]
    . symm;rw[<- sum_filter_add_sum_filter_not (range d) (fun j=>d-1-j<K1)]
      have hz:∑j∈(range d).filter (fun j=>¬ d-1-j<K1),(if d-1-j<K1 then ((K1-(d-1-j):ℕ):R) else 0)*a3 h S ((j:ℤ)+1)=0:=Av fun j hj=>by rw[Co (Mf hj).2,Cj]
      rw[hz,Cg];exact J fun j hj=>by rw[Cn (Mf hj).2]
 have v1:a9 h S uu=∑j∈range d,(if j<uu then ((uu-1-j:ℕ):R) else 0)*a3 h S ((j:ℤ)+1):=by
  symm;unfold a9;rw[<- sum_filter_add_sum_filter_not (range d) (fun j=>j<uu)];have hz:∑j∈(range d).filter (fun j=>¬ j<uu),(if j<uu then ((uu-1-j:ℕ):R) else 0)*a3 h S ((j:ℤ)+1)=0:=Av fun j hj=>by rw[Co (Mf hj).2,Cj]
  rw[hz,Cg,J fun j hj=>by rw[Cn (Mf hj).2],show (range d).filter (fun j=>j<uu)=range uu by ext j;simp only[mem_filter,mem_range];omega]
 rw[v0,v1];unfold ag a7;rw[Ac,Ac,Ac,<- Ab,<- Ab]
 refine J fun j hj=>?_
 rw[v2 j hj,Af (by omega:t<=M),show (u:R)=(g:R)+1-t by rw[Af (by omega)];push_cast;rfl];ring
lemma ba {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hk:1<=S.card) (hge2:∀i∈S,2<=h i) (M g hh t:ℕ) (hL_eq:a0 h S=M-hh) (hgM:g<M) (htg:t<g) (hh2:2<=hh) (hdt:M-t<=M-hh) (hcU:0<=(2*(g:R)+2-M)+((g:R)+1-t)-2-2*hh) (hwu:(g:R)+1-t+2<=2*(g:R)+2-M):W_triple_term ((M:R)-hh) (2*(g:R)+2-M) hh ((M:R)-t) ((g:R)+1-t)<=((2*(g:R)+2-M)+((g:R)+1-t)-2-2*hh)*a7 h S (M-t)-2*a9 h S (g+1-t-hh):=by
 have hL:=b8 h S hk hge2;have v3:(a0 h S:R)=(M:R)-hh:=(by rw[hL_eq,Af (by omega:hh<=M)]);set d:=M-t;have v9:d<=a0 h S:=by omega
 have v2:(d:R)=(M:R)-t:=Af (by omega);set uu:=g+1-t-hh;have ve:=bs h S hk hge2 v9;have vd:a7 h S d=(d:R)^2/(2*a0 h S)+a6 h S d:=(by unfold a6;ring);unfold W_triple_term;dsimp only
 by_cases vm:g+1-t<=hh
 . have v4:max (0:R) ((g:R)+1-t-hh)=0:=by
    have:(g:R)+1<=(hh:R)+t:=by exact_mod_cast (by omega:g+1<=hh+t)
    exact Bt (by linarith)
   rw[Cn v4,show uu=0 by omega];simp only[a9,range_zero,sum_empty,Ci,Ck];rw[vd,<- v3,<- v2];nlinarith only[ve,hcU]
 . have v7:(uu:R)=(g:R)+1-t-hh:=by rw[Af (by omega),Af (by omega)];push_cast;ring
   have v4:max (0:R) ((g:R)+1-t-hh)=uu:=by
    rw[<- v7];exact Bu (by positivity)
   rw[Co (by rw[v4];exact_mod_cast Nat.ne_of_gt (by omega:0<uu)),v4];have vl:=bs h S hk hge2 (by omega:uu<=a0 h S)
   have vc:2*a9 h S uu=(uu:R)^3/(3*a0 h S)-(uu:R)^2/(2*a0 h S)+2*a4 h S uu-a6 h S uu:=by
    unfold a4 a6;field_simp[show (a0 h S:R)≠0 by positivity];ring
   set e:=min d (a0 h S-d);have va:2*e<=a0 h S:=by omega
   have vf:a6 h S e=a6 h S d:=by
    by_cases v0:d<=a0 h S-d
    . simp[e,min_eq_left v0]
    . simp only[e,min_eq_right (le_of_not_ge v0)];exact b9 h S v9 hL
   have v8:(e:R)=min ((M:R)-t) (((M:R)-hh)-((M:R)-t)):=by
    rw[<- v2,<- v3];by_cases v0:d<=a0 h S-d
    . have:2*(d:R)<=a0 h S:=by exact_mod_cast (by omega:2*d<=a0 h S)
      rw[show e=d from min_eq_left v0,min_eq_left (by linarith)]
    . have:(a0 h S:R)<=2*d:=by exact_mod_cast (by omega:a0 h S<=2*d)
      rw[show e=a0 h S-d from min_eq_right (le_of_not_ge v0),Af v9,min_eq_right (by linarith)]
   have vj:2*a4 h S uu<=2*uu*a6 h S d+(if (uu:R)<=e then 0 else ((uu:R)-e)^2*(3*a0 h S-4*e-2*uu)/(6*a0 h S)):=by
    by_cases v1:uu<=e
    . have v6:(uu:R)<=e:=by exact_mod_cast v1
      rw[Cn v6,Cg];have h1:=ct h S hL v1 va;rw[vf] at h1;linarith
    . have v6:¬ (uu:R)<=e:=fun hq=>v1 (by exact_mod_cast hq)
      rw[Co v6]
      have v5:uu<=a0 h S-e:=by
       by_cases v0:d<=a0 h S-d
       . have:e=d:=min_eq_left v0;omega
       . have:e=a0 h S-d:=min_eq_right (le_of_not_ge v0);omega
      have vg:=av h S hL va;have vb:=c4 h S hL (by omega) v5 va;rw[vf] at vg vb;have vh:2*(((uu:R)-e)^2*(3*a0 h S-4*e-2*uu)/(12*a0 h S))=((uu:R)-e)^2*(3*a0 h S-4*e-2*uu)/(6*a0 h S):=(by ring);linarith
   rw[<- v8,<- v3,<- v2,vd,vc];have vk:=Ae ve (show 0<=(2*(g:R)+2-M)+((g:R)+1-t)-2-2*hh-2*uu by linarith)
   have vi:((2*(g:R)+2-M)+((g:R)+1-t)-2-2*hh)*((d:R)^2/(2*a0 h S)+a6 h S d)-2*uu*a6 h S d=((2*(g:R)+2-M)+((g:R)+1-t)-2-2*hh)*(d:R)^2/(2*a0 h S)+((2*(g:R)+2-M)+((g:R)+1-t)-2-2*hh-2*uu)*a6 h S d:=(by ring);linarith
lemma dj {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (hk:1<=S.card) (hge2:∀i∈S,2<=h i) (M g hh a b c:ℕ) (hL_eq:a0 h S=M-hh) (hgM:g<M) (hag:a<g) (hcb:c<=b) (hba:b<=a) (hsum:a+b+c=M+g+1) (hh2:2<=hh) (hdc:M-c<=M-hh) (h2h:2*hh<=(2*g+2-M)+(g+1-a)-2):W_triple_h M g hh a b c<=ag h S g (M-a)+ag h S g (M-b)+ag h S g (M-c):=by
 set K:=M-g-1+hh-1;have v5:K+1=M-g-1+hh:=by omega
 let T:=((range (K+1))×ˢ(range (K+1))×ˢ(range (K+1))).filter (fun p=>p.1+p.2.1+p.2.2=K);have v2:∑_p∈T,(1:R)<=∑p∈T,(a3 h S (((M-a:ℕ):ℤ)-p.1)+a3 h S (((M-b:ℕ):ℤ)-p.2.1)+a3 h S (((M-c:ℕ):ℤ)-p.2.2)):=Ax fun p hp=>aq h S (by have:=(Mf hp).2;omega)
 have v4:∑_p∈T,(1:R)=((K+1:R)*((K+1:R)+1))/2:=by
  have h1:=bi K (fun _=>(1:R));simp only[mul_one] at h1;change ∑p∈T,(1:R)=_;rw[h1]
  have v9:2*(∑i∈range (K+1),(K+1-i))=(K+1)*(K+2):=by
   rw[show ∑i∈range (K+1),(K+1-i)=∑j∈range (K+1),(j+1) from Bw (fun i=>K-i) (fun j=>K-j) (fun i hi=>mem_range.mpr (by have:=Mg hi;omega)) (fun j hj=>mem_range.mpr (by have:=Mg hj;omega)) (fun i hi=>by have:=Mg hi;omega) (fun j hj=>by have:=Mg hj;omega) (fun i hi=>by have:=Mg hi;omega)]
   have v6:=Finset.sum_range_id_mul_two (K+2);rw[sum_range_succ'] at v6;simp only[Cg] at v6;rw[show (K+2)*(K+2-1)=(K+1)*(K+2) by rw[show K+2-1=K+1 by omega,Cm]] at v6;linarith
  have hq:=congrArg (Nat.cast:ℕ->R) v9;push_cast at hq;linarith
 rw[Aa,Aa,v4,bi K (fun i=>a3 h S (((M-a:ℕ):ℤ)-i)),dh K (fun i=>a3 h S (((M-b:ℕ):ℤ)-i)),di K (fun i=>a3 h S (((M-c:ℕ):ℤ)-i))] at v2
 have v3:(K+1:R)=((M:R)-g-1)+hh:=by
  have hq:=congrArg (Nat.cast:ℕ->R) (show K+1+g+1=M+hh by omega);push_cast at hq;linarith
 have va:=b4 h S M g hh a hgM hag hh2;have vb:=b4 h S M g hh b hgM (by omega) hh2;have vc:=b4 h S M g hh c hgM (by omega) hh2;rw[<- v5] at va vb vc
 have v8:0<=(2*(g:R)+2-M)+((g:R)+1-a)-2-2*hh:=by
  have v7:2*(hh:R)+2<=((2*g+2-M:ℕ):R)+((g+1-a:ℕ):R):=by
   exact_mod_cast (by omega:2*hh+2<=(2*g+2-M)+(g+1-a))
  rw[Af (by omega:M<=2*g+2),Af (by omega:a<=g+1)] at v7;push_cast at v7;linarith
 have v1:∀t:ℕ,t<=a->0<=(2*(g:R)+2-M)+((g:R)+1-t)-2-2*hh:=fun t ht=>by
  have:(t:R)<=a:=by exact_mod_cast ht
  linarith
 have v0:∀t:ℕ,M+1<=g+t->(g:R)+1-t+2<=2*(g:R)+2-M:=fun t ht=>by
  have:(M:R)+1<=(g:R)+t:=by exact_mod_cast ht
  linarith
 have vf:=ba h S hk hge2 M g hh a hL_eq hgM hag hh2 (by omega) v8 (v0 a (by omega));have vd:=ba h S hk hge2 M g hh b hL_eq hgM (by omega) hh2 (by omega) (v1 b hba) (v0 b (by omega));have ve:=ba h S hk hge2 M g hh c hL_eq hgM (by omega) hh2 hdc (v1 c (Bk hcb hba)) (v0 c (by omega));unfold W_triple_h;dsimp only;rw[<- v3];linarith
def ac (x:ℕ):R:=(x:R)/((x:R)-1)
def cd (p:List ℕ) (a b c:ℕ):R:=F_comp p a+F_comp p b+F_comp p c-F_comp p p.sum-F_comp p 1
def ad {m:ℕ} (d:Fi m->ℕ) (a b c:ℕ):R:=∑s:E m,ac ((List.ofFn (d∘s)).headD 0)*cd (List.ofFn (d∘s)) a b c
def ao (s:List ℕ) (t:ℕ):R:=∑r∈range s.length,∑j∈range (s[r]?.getD 0),if (s.take r).sum+j+1=t then ((s[r]?.getD 0-(j+1):ℕ):R) else 0
def af {k:ℕ} (h:Fi (k+1)->ℕ) (i:Fi (k+1)) (t:ℕ):R:=∑T∈(G k).powerset,a5 univ T*max 0 ((t:R)-(h i:R)-(a0 (h∘i.succAbove) T:R))
lemma bj {x:ℕ} (hx:2<=x):0<ac x:=by
 unfold ac;have:(2:R)<=x:=by exact_mod_cast hx
 exact div_pos (by linarith) (by linarith)
lemma cu {x:ℕ} (hx:2<=x):(x:R)-1≠0:=by
 have:(2:R)<=x:=by exact_mod_cast hx
 linarith
lemma bm {k:ℕ} (F:Fs (Fi (k+1))->R):∑T'∈(univ.erase (0:Fi (k+1))).powerset,F T'=∑T∈(G k).powerset,F (T.image Fin.succ):=by
 symm;refine sum_bij (fun (T:Fs (Fi k)) _=>T.image Fin.succ) ?_ ?_ ?_ (fun _ _=>rfl)
 . intro T _;rw[mem_powerset];intro y hy
   rcases mem_image.mp hy with ⟨j,_,rfl⟩;exact mem_erase.mpr ⟨Fin.succ_ne_zero j,Ar _⟩
 . intro T₁ _ T₂ _ hEq;ext j
   have:j.succ∈T₁.image Fin.succ↔j.succ∈T₂.image Fin.succ:=by rw[hEq]
   simpa [mem_image,Fin.succ_inj] using this
 . intro T' hT'
   refine ⟨univ.filter (fun j:Fi k=>j.succ∈T'),mem_powerset.mpr (Au _),?_⟩;ext y;simp only[mem_image,mem_filter,Ar,true_and];refine ⟨fun ⟨j,hj,h⟩=>h ▸ hj,fun hy=>?_⟩;have v0:y≠0:=(mem_erase.mp (Mp hT' hy)).1;exact ⟨y.pred v0,by simpa [Fin.succ_pred] using hy,Fin.succ_pred y v0⟩
lemma bk (s:List ℕ) (t:ℕ):F_comp s (t+1)-F_comp s t=ao s (t+1):=by
 unfold F_comp ao;rw[<- Ab];refine J fun r _=>?_;rw[<- Ab]
 refine J fun j _=>?_
 by_cases h1:(s.take r).sum+j+1<=t
 . rw[Cn (by omega),Cn h1,Co (by omega)];ring
 . by_cases h2:(s.take r).sum+j+1=t+1
   . rw[Cn (by omega),Co h1,Cn h2];ring
   . rw[Co (by omega),Co h1,Co h2];ring
lemma eb {m:ℕ} (f:Fi m->ℕ) (t:ℕ):ao (List.ofFn f) t=∑r:Fi m,∑j∈range (f r),if (∑k∈univ.filter (fun k:Fi m=>k<r),f k)+j+1=t then ((f r-(j+1):ℕ):R) else 0:=by
 unfold ao;rw[Bq,<- Fin.sum_univ_eq_sum_range]
 refine J fun r _=>?_
 rw[show (List.ofFn f)[r.val]?.getD 0=f r by rw[List.getElem?_ofFn];simp[r.isLt],bt]
lemma bb (x P t:ℕ):(∑j∈range x,if P+j+1=t then ((x-(j+1):ℕ):R) else 0)=if P<t/\t<=P+x then ((P+x-t:ℕ):R) else 0:=by
 by_cases h:P<t/\t<=P+x
 . rw[Cn h,Finset.sum_eq_single (t-1-P)]
   . rw[Cn (by omega),show x-(t-1-P+1)=P+x-t by omega]
   . intro j _ hne;rw[Co (by omega)]
   . intro habs;exact absurd (mem_range.mpr (by omega)) habs
 . rw[Co h];exact Av fun j hj=>by rw[mem_range] at hj;rw[Co (by omega)]
lemma dd (x:ℕ) (q:List ℕ) (t:ℕ) (ht:1<=t):ao (x :: q) t=if t<=x then ((x-t:ℕ):R) else ao q (t-x):=by
 have h1:=bk (x :: q) (t-1);rw[show t-1+1=t by omega] at h1
 rw[<- h1,ab,ab]
 have v1:(∑j∈range x,if j+1<=t then ((x-(j+1):ℕ):R) else 0)-(∑j∈range x,if j+1<=t-1 then ((x-(j+1):ℕ):R) else 0)=if t<=x then ((x-t:ℕ):R) else 0:=by
  rw[<- Ab]
  have:∑j∈range x,((if j+1<=t then ((x-(j+1):ℕ):R) else 0)-(if j+1<=t-1 then ((x-(j+1):ℕ):R) else 0))=∑j∈range x,if 0+j+1=t then ((x-(j+1):ℕ):R) else 0:=J fun j _=>by
   by_cases ha:j+1<=t-1
   . rw[Cn (by omega),Cn ha,Co (by omega)];ring
   . by_cases hb:0+j+1=t
     . rw[Cn (by omega),Co ha,Cn hb];ring
     . rw[Co (by omega),Co ha,Co hb];ring
  rw[this,bb];by_cases v0:t<=x <;> simp[v0,show 0<t by omega]
 by_cases v0:t<=x
 . rw[Cn v0] at v1 ⊢
   have v3:(if x<=t then F_comp q (t-x) else 0)-(if x<=t-1 then F_comp q (t-1-x) else 0)=0:=by
    by_cases v2:x=t
    . subst v2;simp[show ¬ x<=x-1 by omega,aj]
    . simp[show ¬ x<=t by omega,show ¬ x<=t-1 by omega]
   linarith
 . rw[Co v0] at v1 ⊢
   rw[Cn (by omega),Cn (by omega),show t-x=(t-1-x)+1 by omega]
   linarith[bk q (t-1-x)]
lemma e2 {m:ℕ} (h:Fi m->ℕ) (S:Fs (Fi m)) (g:R) (d:ℕ):ag h S g (d+1)-ag h S g d=∑T∈S.powerset,if a0 h T<=d then a5 S T*(g+(a0 h T:R)) else 0:=by
 rw[bg,bg,<- Ab]
 refine J fun T _=>?_
 by_cases v0:a0 h T<=d
 . rw[Cn (by omega),Cn v0,Cn v0];push_cast;ring
 . by_cases v1:a0 h T=d+1
   . rw[Cn (Bl v1),Co v0,Co v0,v1];push_cast;ring
   . rw[Co (by omega),Co v0,Co v0];ring
lemma d3 {k:ℕ} (h':Fi k->ℕ) (hh':∀j,1<=h' j) {u:ℕ} (hu:1<=u):(∑x:Fi k,∑T∈(univ.erase x).powerset,((T.card.factorial*(k-T.card).factorial:ℕ):R)*(if a0 h' T<u/\u<=a0 h' T+h' x then ((a0 h' T:R)+h' x-u) else 0))=(∑T∈(G k).powerset,((T.card.factorial*(k-T.card).factorial:ℕ):R)*(if a0 h' T<u then ((a0 h' univ:R)+u-2*a0 h' T) else 0))-(((k+1).factorial:ℕ):R)*u:=by
 classical
 have vb:(∑x:Fi k,∑T∈(univ.erase x).powerset,((T.card.factorial*(k-T.card).factorial:ℕ):R)*(if a0 h' T<u/\u<=a0 h' T+h' x then ((a0 h' T:R)+h' x-u) else 0))=(∑x:Fi k,∑T∈(univ.erase x).powerset,((T.card.factorial*(k-T.card).factorial:ℕ):R)*(if a0 h' T<u then ((a0 h' T:R)+h' x-u) else 0))-(∑x:Fi k,∑T∈(univ.erase x).powerset,((T.card.factorial*(k-T.card).factorial:ℕ):R)*(if a0 h' (insert x T)<u then ((a0 h' (insert x T):R)-u) else 0)):=by
  rw[<- Ab];refine J fun x _=>?_;rw[<- Ab]
  refine J fun T hT=>?_
  have v5:x ∉ T:=fun h=>(mem_erase.mp (Mp hT h)).1 rfl;have v2:a0 h' (insert x T)=h' x+a0 h' T:=(by unfold a0;rw[sum_insert v5]);rw[v2];have:=hh' x
  by_cases h1:a0 h' T<u
  . by_cases h2:h' x+a0 h' T<u
    . rw[Co (fun h=>by omega),Cn h1,Cn h2];push_cast;ring
    . rw[Cn ⟨h1,by omega⟩,Cn h1,Co h2];ring
  . rw[Co (fun h=>h1 h.1),Co h1,Co (by omega)];ring
 rw[vb]
 have v3:(∑x:Fi k,∑T∈(univ.erase x).powerset,((T.card.factorial*(k-T.card).factorial:ℕ):R)*(if a0 h' T<u then ((a0 h' T:R)+h' x-u) else 0))=∑T∈(G k).powerset,((T.card.factorial*(k-T.card).factorial:ℕ):R)*(if a0 h' T<u then ((k-T.card:ℕ):R)*((a0 h' T:R)-u)+((a0 h' univ:R)-a0 h' T) else 0):=by
  trans ∑T∈(G k).powerset,∑x∈univ \ T,((T.card.factorial*(k-T.card).factorial:ℕ):R)*(if a0 h' T<u then ((a0 h' T:R)+h' x-u) else 0)
  . rw[Bx,Bx]
    refine Bw (fun p=>⟨p.2,p.1⟩) (fun p=>⟨p.2,p.1⟩) ?_ ?_ (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    . rintro ⟨x,T⟩ hp;simp only[Cb,Ar,true_and,mem_powerset,subset_erase] at hp
      exact mem_sigma.mpr ⟨mem_powerset.mpr (Au _),mem_sdiff.mpr ⟨Ar _,hp.2⟩⟩
    . rintro ⟨T,x⟩ hp;simp only[Cb,mem_powerset,mem_sdiff,Ar,true_and] at hp
      exact mem_sigma.mpr ⟨Ar _,mem_powerset.mpr (subset_erase.mpr ⟨Au _,hp.2⟩)⟩
  . refine J fun T _=>?_;rw[<- Ac];congr 1
    by_cases v0:a0 h' T<u
    . simp only[Cn v0]
      have v4:(univ \ T).card=k-T.card:=by
       rw[card_sdiff_of_subset (Au T),Bd,Be]
      have v1:(∑x∈univ \ T,(h' x:R))=(a0 h' univ:R)-a0 h' T:=by
       have hq:=congrArg (Nat.cast:ℕ->R) (bn h' (Au T));unfold a0 at hq ⊢;push_cast at hq ⊢;linarith
      have:∑x∈univ \ T,((a0 h' T:R)+h' x-u)=(∑_x∈univ \ T,((a0 h' T:R)-u))+∑x∈univ \ T,(h' x:R):=by
       rw[<- Aa];exact J fun _ _=>by ring
      rw[this,Cp,v4,Cq,v1]
    . simp[v0]
 have v7:(∑x:Fi k,∑T∈(univ.erase x).powerset,((T.card.factorial*(k-T.card).factorial:ℕ):R)*(if a0 h' (insert x T)<u then ((a0 h' (insert x T):R)-u) else 0))=∑U∈(G k).powerset,if U=∅ then 0 else ((U.card.factorial*(k-U.card).factorial:ℕ):R)*(if a0 h' U<u then ((k-U.card+1:ℕ):R)*((a0 h' U:R)-u) else 0):=by
  trans ∑U∈(G k).powerset,∑_x∈U,(((U.card-1).factorial*(k-(U.card-1)).factorial:ℕ):R)*(if a0 h' U<u then ((a0 h' U:R)-u) else 0)
  . rw[Bx,Bx]
    refine Bw (fun p=>⟨insert p.1 p.2,p.1⟩) (fun p=>⟨p.2,p.1.erase p.2⟩) ?_ ?_ ?_ ?_ ?_
    . rintro ⟨x,T⟩ _;exact mem_sigma.mpr ⟨mem_powerset.mpr (Au _),mem_insert_self _ _⟩
    . rintro ⟨U,x⟩ hp;simp only[Cb,mem_powerset] at hp
      exact mem_sigma.mpr ⟨Ar _,mem_powerset.mpr (erase_subset_erase x (Au U))⟩
    . rintro ⟨x,T⟩ hp;simp only[Cb,Ar,true_and,mem_powerset,subset_erase] at hp
      dsimp;rw[erase_insert hp.2]
    . rintro ⟨U,x⟩ hp;simp only[Cb,mem_powerset] at hp;dsimp;rw[insert_erase hp.2]
    . rintro ⟨x,T⟩ hp;simp only[Cb,Ar,true_and,mem_powerset,subset_erase] at hp
      dsimp;rw[card_insert_of_notMem hp.2,Ak]
  . refine J fun U _=>?_
    by_cases hU:U=∅
    . subst hU;simp
    . rw[Co hU,Cp,Cq]
      have va:0<U.card:=card_pos.mpr (nonempty_iff_ne_empty.mpr hU);have vc:U.card<=k:=(by simpa using card_le_univ U)
      have v6:U.card*(U.card-1).factorial=U.card.factorial:=by
       simpa [Al va] using (Aj (U.card-1)).symm
      have v8:(k-(U.card-1)).factorial=(k-U.card+1)*(k-U.card).factorial:=by
       rw[show k-(U.card-1)=(k-U.card)+1 by omega,Aj]
      have v9:(U.card:R)*(((U.card-1).factorial*(k-(U.card-1)).factorial:ℕ):R)=((U.card.factorial*(k-U.card).factorial:ℕ):R)*((k-U.card+1:ℕ):R):=by
       exact_mod_cast (show U.card*((U.card-1).factorial*(k-(U.card-1)).factorial)=U.card.factorial*(k-U.card).factorial*(k-U.card+1) by rw[v8,<- Cl,v6];ring)
      by_cases v0:a0 h' U<u
      . rw[Cn v0,Cn v0,<- Cl,v9];ring
      . rw[Co v0,Co v0];ring
 rw[v3,v7,<- Ab,show (((k+1).factorial:ℕ):R)*u=∑T∈(G k).powerset,if T=∅ then (((k+1).factorial:ℕ):R)*u else 0 by simp,<- Ab]
 refine J fun T _=>?_
 by_cases hT:T=∅
 . subst hT
   simp only[show a0 h' ∅=0 by simp[a0],Cn (by omega:0<u),↓reduceIte,card_empty,Nat.factorial_zero,Nat.sub_zero,one_mul,Nat.cast_zero,Ck,zero_sub,Ci]
   rw[Aj];push_cast;ring
 . rw[Co hT,Co hT,Ck]
   by_cases v0:a0 h' T<u
   . rw[Cn v0,Cn v0,Cn v0];push_cast;ring
   . rw[Co v0,Co v0,Co v0];ring
lemma ck {k:ℕ} (g:ℕ) (h':Fi k->ℕ) (hh':∀j,1<=h' j) {u:ℕ} (hu1:1<=u) (hug:u<=g):(∑t:E (k+1),ao (List.ofFn (Fin.cases g h'∘t)) u)/(((k+1).factorial:ℕ):R)=(∑T∈(G k).powerset,if a0 h' T<u then a5 univ T*((g:R)+a0 h' univ-a0 h' T) else 0)-u:=by
 classical
 let d:Fi (k+1)->ℕ:=Fin.cases g h'
 have v8:∑t:E (k+1),ao (List.ofFn (d∘t)) u=∑i:Fi (k+1),∑t:E (k+1),
  let P:=∑j∈univ.filter (fun j:Fi (k+1)=>j<t.symm i),d (t j)
  if P<u/\u<=P+d i then ((P+d i-u:ℕ):R) else 0:=by
  have h1:∀t:E (k+1),ao (List.ofFn (d∘t)) u=∑i:Fi (k+1),
   let P:=∑j∈univ.filter (fun j:Fi (k+1)=>j<t.symm i),d (t j)
   if P<u/\u<=P+d i then ((P+d i-u:ℕ):R) else 0:=fun t=>by
   rw[eb];refine (Ap t.symm _).symm.trans (J fun i _=>?_);simp only[Ao,Aq];exact bb _ _ _
  simp_rw[h1];rw[Ca]
 rw[v8,Cd]
 have v3:(∑t:E (k+1),
  let P:=∑j∈univ.filter (fun j:Fi (k+1)=>j<t.symm 0),d (t j)
  if P<u/\u<=P+d 0 then ((P+d 0-u:ℕ):R) else 0)=∑T∈(G k).powerset,((T.card.factorial*(k-T.card).factorial:ℕ):R)*(if a0 h' T<u then ((a0 h' T:R)+g-u) else 0):=by
  rw[az d 0 (fun P=>if P<u/\u<=P+d 0 then ((P+d 0-u:ℕ):R) else 0),bm]
  refine J fun T _=>?_
  rw[card_image_of_injective T (Cf k),show ∑y∈T.image Fin.succ,d y=a0 h' T by rw[sum_image (fun _ _ _ _ h=>Cf _ h)];rfl];simp only[Ak];have v6:d 0=g:=rfl
  by_cases v0:a0 h' T<u
  . have v7:u<=a0 h' T+d 0:=by rw[v6];omega
    rw[Cn v0,Cn ⟨v0,v7⟩,Af v7,Ag,v6]
  . rw[Co v0,Co (fun h=>v0 h.1)]
 have v1:(∑x:Fi k,∑t:E (k+1),
  let P:=∑j∈univ.filter (fun j:Fi (k+1)=>j<t.symm x.succ),d (t j)
  if P<u/\u<=P+d x.succ then ((P+d x.succ-u:ℕ):R) else 0)=∑x:Fi k,∑T∈(univ.erase x).powerset,((T.card.factorial*(k-T.card).factorial:ℕ):R)*(if a0 h' T<u/\u<=a0 h' T+h' x then ((a0 h' T:R)+h' x-u) else 0):=by
  refine J fun x _=>?_
  rw[az d x.succ (fun P=>if P<u/\u<=P+d x.succ then ((P+d x.succ-u:ℕ):R) else 0),<- sum_filter_add_sum_filter_not _ (fun T'=>(0:Fi (k+1)) ∉ T')]
  have hz:∑T'∈(univ.erase x.succ).powerset.filter (fun T'=>¬ (0:Fi (k+1)) ∉ T'),((T'.card.factorial*(k+1-1-T'.card).factorial:ℕ):R)*(if (∑j∈T',d j)<u/\u<=(∑j∈T',d j)+d x.succ then (((∑j∈T',d j)+d x.succ-u:ℕ):R) else 0)=0:=Av fun T' hT'=>by
   have v9:g<=∑j∈T',d j:=by
    simpa [d] using single_le_sum (f:=d) (fun _ _=>Am _) (of_not_not (Mf hT').2)
   rw[Co (by omega),Ci]
  rw[hz,Cg];symm
  refine sum_bij (fun (T:Fs (Fi k)) _=>T.image Fin.succ) ?_ ?_ ?_ ?_
  . intro T hT;rw[mem_powerset] at hT;rw[mem_filter,mem_powerset]
    refine ⟨fun y hy=>?_,fun h0=>?_⟩
    . rcases mem_image.mp hy with ⟨j,hj,rfl⟩
      exact mem_erase.mpr ⟨fun h=>(mem_erase.mp (hT hj)).1 (Cf _ h),Ar _⟩
    . rcases mem_image.mp h0 with ⟨j,_,hj⟩;exact Fin.succ_ne_zero j hj
  . intro T₁ _ T₂ _ hEq;ext j
    have:j.succ∈T₁.image Fin.succ↔j.succ∈T₂.image Fin.succ:=by rw[hEq]
    simpa [mem_image,Fin.succ_inj] using this
  . intro T' hT';rw[mem_filter,mem_powerset] at hT'
    refine ⟨univ.filter (fun j:Fi k=>j.succ∈T'),mem_powerset.mpr fun j hj=>?_,?_⟩
    . exact mem_erase.mpr ⟨fun h=>by subst h;exact (mem_erase.mp (hT'.1 (Mf hj).2)).1 rfl,Ar _⟩
    . ext y;simp only[mem_image,mem_filter,Ar,true_and]
      refine ⟨fun ⟨j,hj,h⟩=>h ▸ hj,fun hy=>?_⟩;have v2:y≠0:=fun h=>hT'.2 (h ▸ hy);exact ⟨y.pred v2,by simpa [Fin.succ_pred] using hy,Fin.succ_pred y v2⟩
  . intro T _
    rw[card_image_of_injective T (Cf k),show ∑j∈T.image Fin.succ,d j=a0 h' T by rw[sum_image (fun _ _ _ _ h=>Cf _ h)];rfl];simp only[Ak];have v4:d x.succ=h' x:=rfl
    by_cases hc:a0 h' T<u/\u<=a0 h' T+h' x
    . have v5:a0 h' T<u/\u<=a0 h' T+d x.succ:=by rwa [v4]
      rw[Cn hc,Cn v5,Af v5.2,Ag,v4]
    . rw[Co hc,Co (by rwa [v4])]
 rw[v3,v1,d3 h' hh' hu1,<- add_sub_assoc,<- Aa,sub_div,sum_div,Bn _ (by positivity:(((k+1).factorial:ℕ):R)≠0)]
 congr 1;refine J fun T _=>?_
 unfold a5;rw[Bd,Be]
 by_cases v0:a0 h' T<u
 . simp[v0];ring
 . simp[v0]
lemma bx {k:ℕ} (g hh:ℕ) (h':Fi k->ℕ) (hh':∀j,1<=h' j) {t:ℕ} (ht1:1<=t) (htg:t<=g) (htM:t<=hh+a0 h' univ):(∑q:E (k+1),ao (hh :: List.ofFn (Fin.cases g h'∘q)) t)/(((k+1).factorial:ℕ):R)=(g:R)+((hh:R)+a0 h' univ+hh)/2-t-(ag h' univ g (hh+a0 h' univ-t+1)-ag h' univ g (hh+a0 h' univ-t)):=by
 have v0:(∑q:E (k+1),ao (hh :: List.ofFn (Fin.cases g h'∘q)) t)/(((k+1).factorial:ℕ):R)=(∑T∈(G k).powerset,if hh+a0 h' T<t then a5 univ T*((g:R)+a0 h' univ-a0 h' T) else 0)+hh-t:=by
  by_cases v2:t<=hh
  . simp_rw[show ∀q:E (k+1),ao (hh :: List.ofFn (Fin.cases g h'∘q)) t=((hh-t:ℕ):R) from fun q=>by rw[dd hh _ t ht1,Cn v2]]
    rw[Cp,Bd,Bf,Be,Cq,Bn _ (by positivity:(((k+1).factorial:ℕ):R)≠0),Af v2,Av fun T _=>by rw[Co (by omega)]];ring
  . simp_rw[show ∀q:E (k+1),ao (hh :: List.ofFn (Fin.cases g h'∘q)) t=ao (List.ofFn (Fin.cases g h'∘q)) (t-hh) from fun q=>by rw[dd hh _ t ht1,Co v2]]
    rw[ck g h' hh' (by omega) (by omega),Af (by omega:hh<=t)];simp_rw[show ∀T:Fs (Fi k),a0 h' T<t-hh↔hh+a0 h' T<t from fun _=>by omega];ring
 rw[v0,e2]
 have v3:(∑T∈(G k).powerset,if hh+a0 h' T<t then a5 univ T*((g:R)+a0 h' univ-a0 h' T) else 0)=∑T∈(G k).powerset,if ¬ a0 h' T<=hh+a0 h' univ-t then a5 univ T*((g:R)+a0 h' T) else 0:=by
  refine Bw (fun T=>univ \ T) (fun T=>univ \ T) (fun _ _=>mem_powerset.mpr (Au _)) (fun _ _=>mem_powerset.mpr (Au _)) (fun T _=>Finset.sdiff_sdiff_eq_self (Au T)) (fun T _=>Finset.sdiff_sdiff_eq_self (Au T)) fun T _=>?_
  have hP:=bn h' (Au T);rw[cn (Au T)];have v1:hh+a0 h' T<t↔¬ a0 h' (univ \ T)<=hh+a0 h' univ-t:=(by omega)
  have v4:(a0 h' univ:R)-a0 h' T=a0 h' (univ \ T):=by
   have hq:=congrArg (Nat.cast:ℕ->R) hP;push_cast at hq;linarith
  by_cases hc:hh+a0 h' T<t
  . rw[Cn hc,Cn (v1.mp hc),add_sub_assoc,v4]
  . rw[Co hc,Co (fun h'=>hc (v1.mpr h'))]
 rw[v3]
 have v5:(∑T∈(G k).powerset,if ¬ a0 h' T<=hh+a0 h' univ-t then a5 univ T*((g:R)+a0 h' T) else 0)+(∑T∈(G k).powerset,if a0 h' T<=hh+a0 h' univ-t then a5 univ T*((g:R)+a0 h' T) else 0)=(g:R)+(a0 h' univ:R)/2:=by
  rw[<- Aa];trans (g:R)*(∑T∈(G k).powerset,a5 univ T)+(∑T∈(G k).powerset,a5 univ T*(a0 h' T:R))
  . rw[Ac,<- Aa]
    exact J fun T _=>by by_cases hc:a0 h' T<=hh+a0 h' univ-t <;> simp[hc] <;> ring
  . rw[bo,b7];ring
 linarith
lemma al {k:ℕ} (g hh:ℕ) (h':Fi k->ℕ) (hh':∀j,1<=h' j) {t₀:ℕ} (htg:t₀<=g) (htM:t₀<=hh+a0 h' univ):2*((∑q:E (k+1),F_comp (hh :: List.ofFn (Fin.cases g h'∘q)) t₀)/(((k+1).factorial:ℕ):R))=2*ag h' univ g (hh+a0 h' univ-t₀)-2*ag h' univ g (hh+a0 h' univ)+(t₀:R)*(2*g+((hh+a0 h' univ:ℕ):R)+hh-1-t₀):=by
 induction t₀ with
 | zero=>simp[aj]
 | succ t ih =>
  have hR:=bx g hh h' hh' (t:=t+1) (by omega) htg htM;rw[show hh+a0 h' univ-(t+1)+1=hh+a0 h' univ-t by omega] at hR
  have v0:=ih (by omega) (by omega)
  have v1:((∑q:E (k+1),F_comp (hh :: List.ofFn (Fin.cases g h'∘q)) (t+1))/(((k+1).factorial:ℕ):R))-((∑q:E (k+1),F_comp (hh :: List.ofFn (Fin.cases g h'∘q)) t)/(((k+1).factorial:ℕ):R))=(∑q:E (k+1),ao (hh :: List.ofFn (Fin.cases g h'∘q)) (t+1))/(((k+1).factorial:ℕ):R):=by
   rw[<- sub_div,<- Ab];congr 1;exact J fun q _=>bk _ _
  push_cast at hR v0 ⊢;linarith
def ay {r:ℕ} (j y:Fi (r+1)) (h:y≠j):Fi r:=if hlt:y.val<j.val then ⟨y.val,by omega⟩ else ⟨y.val-1,by
 have:y.val≠j.val:=fun hv=>h (Fin.ext hv);omega⟩
lemma ak {r:ℕ} (j y:Fi (r+1)) (h:y≠j):j.succAbove (ay j y h)=y:=by
 unfold ay;split_ifs with hlt
 . rw[Fin.succAbove_of_castSucc_lt _ _ hlt];exact Fin.ext rfl
 . have:y.val≠j.val:=fun hv=>h (Fin.ext hv)
   rw[Fin.succAbove_of_le_castSucc _ _ (show j.val<=y.val-1 by omega)]
   exact Fin.ext (by dsimp;omega)
lemma aw {r:ℕ} (j:Fi (r+1)) (k:Fi r):ay j (j.succAbove k) (Fin.succAbove_ne j k)=k:=by
 unfold ay
 by_cases v0:k.castSucc<j
 . have h1:=Fin.succAbove_of_castSucc_lt j k v0
   rw[dif_pos (by rw[h1];exact v0)];exact Fin.ext (by dsimp;rw[h1];rfl)
 . have v1:j<=k.castSucc:=le_of_not_gt v0
   have h1:=Fin.succAbove_of_le_castSucc j k v1;rw[dif_neg (by rw[h1];show ¬ k.val+1<j.val;have:j.val<=k.val:=v1;omega)];exact Fin.ext (by dsimp;rw[h1];exact Ak k.val 1)
lemma am {r:ℕ} (d:Fi (r+1)->ℕ) (f:List ℕ->R):(∑s:E (r+1),f (List.ofFn (d∘s)))=∑j:Fi (r+1),∑t:E r,f (d j :: List.ofFn ((d∘j.succAbove)∘t)):=by
  classical
  rw[Bx]
  refine Bw (fun s=>⟨s 0,{
      toFun:=fun k=>ay (s 0) (s k.succ) (fun h=>Fin.succ_ne_zero k (s.injective h))
      invFun:=fun k=>Fin.pred (s.symm ((s 0).succAbove k)) (fun h=>by have:=congrArg s h;simp at this)
      left_inv:=fun k=>by simp[ak]
      right_inv:=fun k=>by
        have v0:s.symm ((s 0).succAbove k)≠0:=fun h=>by have:=congrArg s h;simp at this
        have h1:s (Fin.succ (Fin.pred (s.symm ((s 0).succAbove k)) v0))=(s 0).succAbove k:=by
          rw[Fin.succ_pred,Aq]
        simp only[h1];exact aw (s 0) k }⟩) (fun p=>{
      toFun:=Fin.cases p.1 (fun k=>p.1.succAbove (p.2 k))
      invFun:=fun y=>if h:y=p.1 then 0 else (p.2.symm (ay p.1 y h)).succ
      left_inv:=fun x=>Fin.cases (by simp) (fun k=>by simp[Fin.cases_succ,Fin.succAbove_ne,aw]) x
      right_inv:=fun y=>by
        by_cases h:y=p.1
        . subst h;simp
        . dsimp only;rw[dif_neg h];simp only[Fin.cases_succ,Aq];exact ak p.1 y h }) (fun _ _=>Ar _) (fun _ _=>Ar _) ?_ ?_ ?_
  . intro s _;ext x
    refine Fin.cases (by simp) (fun k=>?_) x;dsimp only[Equiv.coe_fn_mk,Fin.cases_succ];rw[ak]
  . rintro ⟨j,t⟩ _;ext
    . simp
    . apply heq_of_eq;ext k;dsimp only[Equiv.coe_fn_mk,Ce,Fin.cases_succ]
      exact congrArg Fin.val (aw j (t k))
  . intro s _;dsimp only;congr 1;rw[List.ofFn_succ];congr 1
    apply List.ext_getElem (by simp);intro i h1 _;simp only[List.getElem_ofFn,Ao,Equiv.coe_fn_mk];rw[ak]
lemma ar (x:ℕ):2*(∑j∈range x,((x-(j+1):ℕ):R))=(x:R)*(x-1):=by
 induction x with
 | zero=>simp
 | succ k ih=>rw[sum_range_succ'];simp only[Ch,Ak,Nat.add_sub_add_right];push_cast;linarith
lemma a8 (g:ℕ) (q:List ℕ) {t:ℕ} (htg:t<=g):2*F_comp (g :: q) t=(t:R)*(2*g-1-t):=by
 rw[ab]
 have v0:(if g<=t then F_comp q (t-g) else 0)=0:=by
  by_cases v1:g<=t
  . rw[Cn v1,show t-g=0 by omega,aj]
  . rw[Co v1]
 rw[v0,Cg];clear v0
 induction t with
 | zero=>simp
 | succ k ih =>
  have v2:(∑j∈range g,if j+1<=k+1 then ((g-(j+1):ℕ):R) else 0)-(∑j∈range g,if j+1<=k then ((g-(j+1):ℕ):R) else 0)=((g-(k+1):ℕ):R):=by
   rw[<- Ab];trans ∑j∈range g,if 0+j+1=k+1 then ((g-(j+1):ℕ):R) else 0
   . exact J fun j _=>by
      by_cases ha:j+1<=k
      . rw[Cn (by omega),Cn ha,Co (by omega)];ring
      . by_cases hb:0+j+1=k+1
        . rw[Cn (by omega),Co ha,Cn hb];ring
        . rw[Co (by omega),Co ha,Co hb];ring
   . rw[bb,Cn ⟨by omega,by omega⟩,Ch]
  have v4:=ih (by omega);have v3:((g-(k+1):ℕ):R)=(g:R)-(k+1):=(by rw[Af htg];push_cast;ring);rw[Ag,Ah];linarith
lemma d4 (s:List ℕ):2*F_comp s s.sum=∑r∈range s.length,((s[r]?.getD 0:R)^2-s[r]?.getD 0):=by rw[bu,Ac];exact J fun r _=>by rw[ar];ring
lemma ap {m:ℕ} (f:Fi m->ℕ):2*F_comp (List.ofFn f) (List.ofFn f).sum=∑i:Fi m,((f i:R)^2-f i):=by rw[d4,Bq,<- Fin.sum_univ_eq_sum_range];exact J fun _ _=>by simp
lemma d5 {k:ℕ} (x g:ℕ) (h':Fi k->ℕ) (t:E (k+1)):2*F_comp (x :: List.ofFn (Fin.cases g h'∘t)) (x :: List.ofFn (Fin.cases g h'∘t)).sum=((x:R)^2-x)+((g:R)^2-g)+(∑j:Fi k,(h' j:R)^2)-a0 h' univ:=by let fτ:Fi (k+1)->ℕ:=Fin.cases g h'∘t;change 2*F_comp (x :: List.ofFn fτ) (x :: List.ofFn fτ).sum=_;rw[show x :: List.ofFn fτ=List.ofFn (Fin.cases x fτ) by symm;exact List.ofFn_succ,ap,Cd];simp only[Ce,Fin.cases_succ,fτ,Ao];rw[Ap t (fun y=>(((Fin.cases g h':Fi (k+1)->ℕ) y:R)^2-((Fin.cases g h':Fi (k+1)->ℕ) y:R))),Cd];simp only[Ce,Fin.cases_succ,Ab];have hP:(∑j:Fi k,(h' j:R))=a0 h' univ:=(by unfold a0;push_cast;rfl);linarith
lemma b3 {k:ℕ} (g:ℕ) (h:Fi (k+1)->ℕ) (i:Fi (k+1)):(Fin.cases g h:Fi (k+2)->ℕ)∘i.succ.succAbove=Fin.cases g (h∘i.succAbove):=by ext x;exact Fin.cases (by simp) (fun j=>by simp[Fin.succ_succAbove_succ]) x
lemma ch {r:ℕ} (g:ℕ) (h:Fi r->ℕ) (hg1:1<=g) (a b c:ℕ) (hag:a<=g) (hbg:b<=g) (hcg:c<=g) (hsum:a+b+c=(∑i,h i)+g+1):2*((∑t:E r,ac ((g :: List.ofFn (h∘t)).headD 0)*cd (g :: List.ofFn (h∘t)) a b c)/((r.factorial:ℕ):R))=ac g*((g:R)^2+2*g*((∑i,h i:ℕ):R)+1-((a:R)^2+b^2+c^2)-(∑i:Fi r,(h i:R)^2)):=by
 set M:=∑i:Fi r,h i;set Y:R:=∑i:Fi r,(h i:R)^2
 have v0:∀t:E r,2*(ac ((g :: List.ofFn (h∘t)).headD 0)*cd (g :: List.ofFn (h∘t)) a b c)=ac g*((g:R)^2+2*g*M+1-((a:R)^2+b^2+c^2)-Y):=fun t=>by
  simp only[Bo,cd];have v4:=a8 g (List.ofFn (h∘t)) hag;have v5:=a8 g (List.ofFn (h∘t)) hbg;have v8:=a8 g (List.ofFn (h∘t)) hcg;have v9:=aa (x:=g) (q:=List.ofFn (h∘t)) hg1
  have v6:2*F_comp (g :: List.ofFn (h∘t)) (g :: List.ofFn (h∘t)).sum=((g:R)^2-g)+(Y-M):=by
   rw[show g :: List.ofFn (h∘t)=List.ofFn (Fin.cases g (h∘t)) by symm;exact List.ofFn_succ,ap,Cd];simp only[Ce,Fin.cases_succ,Ao,Ab];rw[Ap t (fun i=>(h i:R)^2),Ap t (fun i=>(h i:R))];have v7:(∑i:Fi r,(h i:R))=M:=(by unfold M;push_cast;rfl);rw[v7]
  have v3:((g-1:ℕ):R)=(g:R)-1:=Af hg1;have v2:(a:R)+b+c=(M:R)+g+1:=(by exact_mod_cast hsum)
  have v1:2*(F_comp (g :: List.ofFn (h∘t)) a+F_comp (g :: List.ofFn (h∘t)) b+F_comp (g :: List.ofFn (h∘t)) c-F_comp (g :: List.ofFn (h∘t)) (g :: List.ofFn (h∘t)).sum-F_comp (g :: List.ofFn (h∘t)) 1)=(g:R)^2+2*g*M+1-((a:R)^2+b^2+c^2)-Y:=by
   rw[v9,v3];nlinarith only[v4,v5,v8,v6,v2]
  rw[mul_left_comm,v1]
 rw[mul_div_assoc',Ac,J fun t _=>v0 t,Cp,Bd,Bf,Be,Cq,Bn _ (by positivity)]
lemma dp {k:ℕ} (g:ℕ) (h:Fi (k+1)->ℕ) (hge2:∀i,2<=h i) (a b c:ℕ) (hgM:g<∑i,h i) (hag:a<g) (hba:b<=a) (hcb:c<=b) (hsum:a+b+c=(∑i,h i)+g+1) (i:Fi (k+1)):2*((∑q:E (k+1),ac ((h i :: List.ofFn (Fin.cases g (h∘i.succAbove)∘q)).headD 0)*cd (h i :: List.ofFn (Fin.cases g (h∘i.succAbove)∘q)) a b c)/(((k+1).factorial:ℕ):R))=ac (h i)*(2*(ag (h∘i.succAbove) univ g ((∑j,h j)-a)+ag (h∘i.succAbove) univ g ((∑j,h j)-b)+ag (h∘i.succAbove) univ g ((∑j,h j)-c))-((a:R)^2+b^2+c^2-g^2-((∑j,h j:ℕ):R)-1)-((h i:R)-1)*(2*g-h i)):=by
 set M:=∑j:Fi (k+1),h j;set Y:R:=∑j:Fi (k+1),(h j:R)^2;set B0:R:=(a:R)^2+b^2+c^2-g^2-M-1;let h':Fi k->ℕ:=h∘i.succAbove;have v3:∀j,1<=h' j:=fun j=>Bk (by decide) (hge2 (i.succAbove j));have v0:h i+a0 h' univ=M:=(Fin.sum_univ_succAbove h i).symm;have vc:(h i:R)^2+∑j:Fi k,(h' j:R)^2=Y:=(Fin.sum_univ_succAbove (fun x=>(h x:R)^2) i).symm;simp only[Bo,cd];rw[<- Ac,mul_div_assoc,mul_left_comm];congr 1;simp_rw[Ab,Aa,sub_div,add_div];have v9:=al g (h i) h' v3 (t₀:=a) (Bj hag) (by omega);have va:=al g (h i) h' v3 (t₀:=b) (by omega) (by omega);have vb:=al g (h i) h' v3 (t₀:=c) (by omega) (by omega);rw[v0] at v9 va vb;have v6:=ci h' univ g (d:=M) (by omega);unfold W_ex at v6
 have v2:(a0 h' univ:R)=(M:R)-h i:=by
  have:(h i:R)+a0 h' univ=M:=by exact_mod_cast v0
  linarith
 have v1:(∑j:Fi k,(h' j:R)^2)=Y-(h i:R)^2:=(by linarith);rw[v2,v1] at v6
 have v4:2*((∑q:E (k+1),F_comp (h i :: List.ofFn (Fin.cases g h'∘q)) (h i :: List.ofFn (Fin.cases g h'∘q)).sum)/(((k+1).factorial:ℕ):R))=((g:R)^2-g)+(Y-M):=by
  rw[mul_div_assoc',Ac,J fun q _=>d5 (h i) g h' q,Cp,Bd,Bf,Be,Cq,Bn _ (by positivity),v2,v1];ring
 have v5:2*((∑q:E (k+1),F_comp (h i :: List.ofFn (Fin.cases g h'∘q)) 1)/(((k+1).factorial:ℕ):R))=2*((h i:R)-1):=by
  rw[J fun q _=>by rw[aa (Bk (by decide) (hge2 i)),Af (Bk (by decide) (hge2 i)),Ah],Cp,Bd,Bf,Be,Cq,Bn _ (by positivity)]
 have v8:(a:R)+b+c=(M:R)+g+1:=(by exact_mod_cast hsum)
 have v7:(a:R)*(2*g+M+h i-1-a)+b*(2*g+M+h i-1-b)+c*(2*g+M+h i-1-c)-6*((6*g*M+3*(M-g)*(M-h i)-2*(M-h i)^2-(Y-(h i:R)^2))/6)-(((g:R)^2-g)+(Y-M))-2*((h i:R)-1)=-B0-((h i:R)-1)*(2*g-h i):=by
  unfold B0;nlinarith only[v8]
 linarith[v9,va,vb,v6,v4,v5,v7]
lemma cl (h_single:SingleHIneqProp)
    {r:ℕ} (g:ℕ) (h:Fi r->ℕ) (hge2:∀i,2<=h i) (hleg:∀i,h i<=g)
    (a b c:ℕ) (hgM:g<∑i,h i) (hag:a<g) (hba:b<=a) (hcb:c<=b)
    (hsum:a+b+c=(∑i,h i)+g+1):0<=ad (Fin.cases g h) a b c:=by
  set M:=∑i:Fi r,h i
  have vr:2<=r:=by
    by_contra hlt;rcases (by omega:r=0 ∨ r=1) with rfl | rfl
    . simp[M] at hgM
    . have:M=h 0:=by simp[M]
      have:=hleg 0;omega
  obtain ⟨k,rfl⟩:∃ k,r=k+1:=⟨r-1,by omega⟩;have vq:1<=k:=(by omega);have vp:2<=g:=(by have:=hge2 0;have:=hleg 0;omega);set Y:R:=∑i:Fi (k+1),(h i:R)^2;set B0:R:=(a:R)^2+b^2+c^2-g^2-M-1;have vg:(0:R)<(((k+1).factorial:ℕ):R):=(by positivity)
  suffices hscaled:0<=2*(ad (Fin.cases g h) a b c/(((k+1).factorial:ℕ):R)) by
    exact (div_nonneg_iff.mp (by linarith)).elim (fun h1=>h1.1) (fun h2=>absurd h2.2 (not_le_of_gt vg))
  let v8:Fi (k+2)->ℕ:=Fin.cases g h;change 0<=2*(ad v8 a b c/(((k+1).factorial:ℕ):R));unfold ad;rw[am v8 (fun p=>ac (p.headD 0)*cd p a b c),Cd];simp_rw[show v8 0=g from rfl,show v8∘(0:Fi (k+2)).succAbove=h by ext j;simp[v8,Fin.succAbove_zero],show ∀i:Fi (k+1),v8 i.succ=h i from fun _=>rfl,show ∀i:Fi (k+1),v8∘i.succ.succAbove=Fin.cases g (h∘i.succAbove) from b3 g h];rw[add_div,mul_add,ch g h (by omega) a b c (Bj hag) (by omega) (by omega) hsum,sum_div,Ac,J fun i _=>dp g h hge2 a b c hgM hag hba hcb hsum i];have vl:(∑i:Fi (k+1),(h i:R))=M:=(by unfold M;push_cast;rfl);have vi:(0:R)<M:=(by exact_mod_cast (by omega:0<M))
  have vc:(0:R)<(g:R)-1:=by
    have:(2:R)<=g:=by exact_mod_cast vp
    linarith
  have vb:ac g*((g:R)^2+2*g*M+1-((a:R)^2+b^2+c^2)-Y)-∑i:Fi (k+1),ac (h i)*(((h i:R)-1)*(2*g-h i))=∑i:Fi (k+1),ac (h i)*(-((g:R)*((h i:R)-1)/(M*(g-1)))*B0+((h i:R)-1)*(g-h i)/(g-1)):=by
    have vh:∑i:Fi (k+1),ac (h i)*(((h i:R)-1)*(2*g-h i))=2*g*M-Y:=by
      rw[J fun i _=>show ac (h i)*(((h i:R)-1)*(2*g-h i))=2*g*h i-(h i:R)^2 by unfold ac;field_simp[cu (hge2 i)],Ab,<- Ac,vl]
    rw[vh,J fun i _=>show ac (h i)*(-((g:R)*((h i:R)-1)/(M*(g-1)))*B0+((h i:R)-1)*(g-h i)/(g-1))=-((g:R)*B0/(M*(g-1)))*h i+((g:R)/(g-1))*h i-(1/((g:R)-1))*(h i:R)^2 by
          unfold ac;field_simp[cu (hge2 i),Bm vi,Bm vc];ring,
      Ab,Aa,<- Ac,<- Ac,<- Ac,vl]
    change _=-((g:R)*B0/(M*(g-1)))*M+((g:R)/(g-1))*M-(1/((g:R)-1))*Y;unfold ac B0;field_simp[Bm vi,Bm vc];ring
  have vf:ac g*((g:R)^2+2*g*M+1-((a:R)^2+b^2+c^2)-Y)+∑i:Fi (k+1),ac (h i)*(2*(ag (h∘i.succAbove) univ g (M-a)+ag (h∘i.succAbove) univ g (M-b)+ag (h∘i.succAbove) univ g (M-c))-B0-((h i:R)-1)*(2*g-h i))=∑i:Fi (k+1),ac (h i)*(2*(ag (h∘i.succAbove) univ g (M-a)+ag (h∘i.succAbove) univ g (M-b)+ag (h∘i.succAbove) univ g (M-c))-single_h_rhs M g (h i) a b c):=by
    have vn:∑i:Fi (k+1),ac (h i)*(2*(ag (h∘i.succAbove) univ g (M-a)+ag (h∘i.succAbove) univ g (M-b)+ag (h∘i.succAbove) univ g (M-c))-B0-((h i:R)-1)*(2*g-h i))=(∑i:Fi (k+1),ac (h i)*(2*(ag (h∘i.succAbove) univ g (M-a)+ag (h∘i.succAbove) univ g (M-b)+ag (h∘i.succAbove) univ g (M-c))-B0))-(∑i:Fi (k+1),ac (h i)*(((h i:R)-1)*(2*g-h i))):=by
      rw[<- Ab];exact J fun _ _=>by ring
    rw[vn,show ∀x y z:R,x+(y-z)=(x-z)+y from fun _ _ _=>by ring,vb,<- Aa]
    refine J fun i _=>?_;unfold single_h_rhs;dsimp only;change _=ac (h i)*(_-((1+(g:R)*((h i:R)-1)/(M*(g-1)))*B0-((h i:R)-1)*(g-h i)/(g-1)));ring
  rw[vf];refine Aw fun i _=>Bh (Bj (bj (hge2 i))) (sub_nonneg.mpr ?_);let h':Fi k->ℕ:=h∘i.succAbove
  have v7:a0 h' univ=M-h i:=by
    have vs:h i+a0 h' univ=M:=(Fin.sum_univ_succAbove h i).symm;omega
  have v5:∀j∈(G k),2<=h' j:=fun j _=>hge2 (i.succAbove j);have v6:1<=(G k).card:=(by simpa using vq)
  have vo:2<=M-h i:=by
    rw[<- v7]
    have:2*(G k).card<=a0 h' univ :=
      calc 2*(G k).card=∑_j∈(G k),2:=by simp[Cm]
        _<=∑j∈(G k),h' j:=Ax fun j hj=>v5 j hj
    omega
  have ve:0<a0 h' univ:=(by omega);have v2:(a0 h' univ:R)=(M:R)-h i:=(by rw[v7,Af (by omega:h i<=M)]);have v1:∀t:ℕ,t<=M->((M-t:ℕ):R)=(M:R)-t:=fun t ht=>Af ht;set YL:R:=∑j∈(G k),(h' j:R)^2
  have vj:YL<=min (g:R) ((M:R)-h i)*((M-h i:ℕ):R):=by
    rw[<- v2,<- v7]
    calc YL<=∑j∈(G k),min (g:R) (a0 h' univ:R)*h' j:=Ax fun j hj=>by
            have h1:(h' j:R)<=g:=(by exact_mod_cast hleg (i.succAbove j))
            have h2:(h' j:R)<=a0 h' univ:=by
              exact_mod_cast single_le_sum (f:=h') (fun _ _=>Am _) hj
            have vm:=le_min h1 h2;nlinarith only[vm,show (0:R)<=h' j by positivity]
      _=min (g:R) (a0 h' univ:R)*a0 h' univ:=by rw[<- Ac];unfold a0;push_cast;rfl
  have v0:∀t:ℕ,M-g+1<=t->0<=(g:R)-((M:R)-t)-1:=fun t ht=>by
    have:(M:R)+1<=(g:R)+t:=by exact_mod_cast (by omega:M+1<=g+t)
    linarith
  have v3:∀(t:ℕ) (v:R),t<g->0<=(g:R)-((M:R)-t)-1->M-t<=M-h i->v<=a6 h' univ (M-t)->W_s0 ((M:R)-h i) g ((M:R)-t) v<=ag h' univ g (M-t):=by
    intro t v ht hgt hdt hv;have h1:=dg h' univ v6 v5 g (d:=M-t) (by omega);rw[v2,v1 t (by omega)] at h1;have:=Ae hv hgt;unfold W_s0 at h1 ⊢;linarith
  have vd:∀(v:R),M-c<=M-h i->M-h i<2*(M-c)->v<=a6 h' univ (M-c)->W_s2 ((M:R)-h i) g ((M:R)-c) YL v<=ag h' univ g (M-c):=by
    intro v hdc h2dc hv;have h1:=de h' univ ve g (d:=M-c) (by omega) (by omega);rw[v2,v1 c (by omega)] at h1
    have vk:0<=(g:R)+((M:R)-h i)-((M:R)-c):=by
      have:(h i:R)<=g:=by exact_mod_cast hleg i
      have:(0:R)<=c:=by positivity
      linarith
    have:=Ae hv vk;unfold W_s2 at h1 ⊢;linarith
  have v9:∀t:ℕ,t<g->M-h i<=M-t->W_ex ((M:R)-h i) g ((M:R)-t) YL<=ag h' univ g (M-t):=fun t ht hdt=>by
    have h1:=ci h' univ g (d:=M-t) (by omega);rw[v2,v1 t (by omega)] at h1;linarith
  have v4:∀t:ℕ,t<g->M-t<=M-h i->v1_exact ((M:R)-h i) ((M:R)-t)<=a6 h' univ (M-t):=fun t ht hdt=>by
    have h1:=bs h' univ v6 v5 (d:=M-t) (by omega);rwa [v2,v1 t (by omega)] at h1
  have va:∀t:ℕ,t<g->M-t<=M-h i->v2_bound ((M:R)-h i) ((M:R)-t) YL<=a6 h' univ (M-t):=fun t ht hdt=>by
    have h1:=ed h' univ ve (d:=M-t) (by omega);rwa [v2,v1 t (by omega)] at h1
  refine h_single M g (h i) a b c YL (ag h' univ g (M-a)) (ag h' univ g (M-b)) (ag h' univ g (M-c)) hgM hag hcb hba hsum (hge2 i) (hleg i) vo (Aw fun _ _=>Bi _) vj (v9 a hag) (v9 b (by omega)) (v9 c (by omega)) (fun h=>v3 a _ hag (v0 a (by omega)) h (v4 a hag h)) (fun h=>v3 b _ (by omega) (v0 b (by omega)) h (v4 b (by omega) h)) (fun h=>v3 c _ (by omega) (v0 c (by omega)) h (v4 c (by omega) h)) (fun h=>v3 a _ hag (v0 a (by omega)) h (va a hag h)) (fun h=>v3 b _ (by omega) (v0 b (by omega)) h (va b (by omega) h)) (fun hdc h2dc=>vd _ hdc h2dc (v4 c (by omega) hdc)) (fun hdc h2dc=>vd _ hdc h2dc (va c (by omega) hdc)) (fun hdc _=>by
      have h1:=ea h' univ v6 v5 g (by positivity) (d:=M-c) (by omega)
      rwa [v2,v1 c (by omega)] at h1) (fun hdc h2h=>dj h' univ v6 v5 M g (h i) a b c v7 hgM hag hcb hba hsum (hge2 i) hdc h2h)
lemma bz (A B:List ℕ) (t:ℕ):F_comp (A ++ B) t=F_comp A t+if A.sum<=t then F_comp B (t-A.sum) else 0:=by
 induction A generalizing t with
 | nil =>
  have:F_comp [] t=0:=by unfold F_comp;simp
  simp[this]
 | cons x xs ih =>
  rw[List.cons_append,ab,ab,Bp]
  by_cases v0:x<=t
  . rw[Cn v0,Cn v0,ih (t-x)]
    by_cases v1:xs.sum<=t-x
    . rw[Cn v1,Cn (by omega),show t-x-xs.sum=t-(x+xs.sum) by omega];ring
    . rw[Co v1,Co (by omega)];ring
  . rw[Co v0,Co v0,Co (by omega)];ring
lemma cv (s:List ℕ) (t:ℕ):0<=F_comp s t:=by unfold F_comp;exact Aw fun _ _=>Aw fun _ _=>by split_ifs <;> positivity
lemma cy (V:List ℕ) {t:ℕ} (ht:t<=V.sum):2*(F_comp V V.sum-F_comp V t)<=((V.sum-t:ℕ):R)*(((V.sum-t:ℕ):R)-1):=by
 induction V generalizing t with
 | nil =>
  have:F_comp [] t=0:=by unfold F_comp;simp
  simp[this,aj]
 | cons x xs ih =>
  rw[Bp] at ht ⊢
  by_cases v4:x<=t
  . rw[ab,ab,Cn (by omega:x<=x+xs.sum),Cn v4,Nat.add_sub_cancel_left,show x+xs.sum-t=xs.sum-(t-x) by omega]
    have v0:=ih (t:=t-x) (by omega);have v5:(∑j∈range x,if j+1<=x+xs.sum then ((x-(j+1):ℕ):R) else 0)=(∑j∈range x,if j+1<=t then ((x-(j+1):ℕ):R) else 0):=J fun j hj=>by have:=Mg hj;rw[Cn (by omega),Cn (by omega)]
    linarith
  . have v2:2*F_comp (x :: xs) (x+xs.sum)=(x:R)*(x-1)+2*F_comp xs xs.sum:=by
     rw[ab,Cn (by omega),Nat.add_sub_cancel_left,mul_add];rw[show (∑j∈range x,if j+1<=x+xs.sum then ((x-(j+1):ℕ):R) else 0)=∑j∈range x,((x-(j+1):ℕ):R) from J fun j hj=>by rw[Cn (by have:=Mg hj;omega)],ar]
    have v3:=a8 x xs (by omega:t<=x);have v1:=ih (t:=0) (Am _);simp only[aj,Ck,Nat.sub_zero] at v1;rw[show ((x+xs.sum-t:ℕ):R)=((x:R)-t)+xs.sum by rw[Af ht,Ag];ring]
    have:(0:R)<=(x:R)-t:=by
     have:(t:R)<=x:=by exact_mod_cast (by omega:t<=x)
     linarith
    nlinarith only[v2,v3,v1,this,show (0:R)<=xs.sum by positivity]
lemma bc (V B:List ℕ) (g t:ℕ) (htg:t<=g):2*F_comp V V.sum-((V.sum:R)-t)*((V.sum:R)-t-1)+2*g*max 0 ((t:R)-V.sum)<=2*F_comp (V ++ g :: B) t:=by
 rw[bz]
 by_cases v0:V.sum<=t
 . rw[Cn v0,c6 V v0,mul_add,a8 g B (by omega)]
   have:(V.sum:R)<=t:=by exact_mod_cast v0
   rw[Bu (by linarith),Af v0];ring_nf;exact le_rfl
 . rw[Co v0,Cg]
   have v1:t<=V.sum:=(by omega)
   have:(t:R)<=V.sum:=by exact_mod_cast v1
   rw[Bt (by linarith),Ci,Cg];have v2:=cy V v1;rw[Af v1] at v2;linarith
lemma d6 {m:ℕ} (f:Fi m->ℕ) (p:Fi m):List.ofFn f=(List.ofFn f).take p.val ++ f p :: (List.ofFn f).drop (p.val+1):=by have hp:p.val<(List.ofFn f).length:=(by simp[p.isLt]);rw[<- show (List.ofFn f)[p.val]'hp=f p by simp,<- List.drop_eq_getElem_cons hp,List.take_append_drop]
lemma bp {m:ℕ} (f:Fi m->ℕ) (p:Fi m):2*F_comp ((List.ofFn f).take p.val) ((List.ofFn f).take p.val).sum=∑k∈univ.filter (fun k:Fi m=>k<p),((f k:R)^2-f k):=by rw[dv,ap];exact sum_bij (fun (k:Fi p.val) _=>(⟨k.val,lt_trans k.isLt p.isLt⟩:Fi m)) (fun k _=>mem_filter.mpr ⟨Ar _,k.isLt⟩) (fun _ _ _ _ h=>Fin.ext (Fin.mk.inj h)) (fun k hk=>⟨⟨k.val,(Mf hk).2⟩,Ar _,Fin.ext rfl⟩) (fun _ _=>rfl)
lemma dq {k:ℕ} (g:ℕ) (h:Fi (k+1)->ℕ) (hge2:∀i,2<=h i) (a b c:ℕ) (hag:a<=g) (hbg:b<=g) (hcg:c<=g) (hsum:a+b+c=(∑i,h i)+g+1) (i:Fi (k+1)):(((∑j,h j:ℕ):R)-g)*g+((∑j,h j:ℕ):R)+1-((a:R)^2+b^2+c^2)+(h i:R)*((h i:R)+g-1)+2*g*(af h i a+af h i b+af h i c)<=2*((∑t:E (k+1),cd (h i :: List.ofFn (Fin.cases g (h∘i.succAbove)∘t)) a b c)/(((k+1).factorial:ℕ):R)):=by
 classical
 set M:=∑j:Fi (k+1),h j;set Y:R:=∑j:Fi (k+1),(h j:R)^2;set S:R:=(a:R)^2+b^2+c^2;let h':Fi k->ℕ:=h∘i.succAbove;let d:Fi (k+1)->ℕ:=Fin.cases g h';have v6:h i+a0 h' univ=M:=(Fin.sum_univ_succAbove h i).symm;have vh:(h i:R)^2+∑j:Fi k,(h' j:R)^2=Y:=(Fin.sum_univ_succAbove (fun x=>(h x:R)^2) i).symm
 have v5:(a0 h' univ:R)=(M:R)-h i:=by
  have:(h i:R)+a0 h' univ=M:=by exact_mod_cast v6
  linarith
 have v4:(∑j:Fi k,(h' j:R)^2)=Y-(h i:R)^2:=(by linarith);let v0 (t:E (k+1)):Fs (Fi (k+1)):=univ.filter (fun y:Fi (k+1)=>t.symm y<t.symm 0);let Φ (sV v1:R):R:=3*v1-3*sV^2+(2*M+2*g+5)*sV-S-M-g-1-(((g:R)^2-g)+(Y-M))-2*((h i:R)-1)+2*g*(max 0 ((a:R)-sV)+max 0 ((b:R)-sV)+max 0 ((c:R)-sV))
 have vk:∀t:E (k+1),Φ ((h i:R)+∑y∈v0 t,(d y:R)) (((h i:R)^2-h i)+∑y∈v0 t,((d y:R)^2-d y))<=2*cd (h i :: List.ofFn (d∘t)) a b c:=fun t=>by
  let pos:Fi (k+1):=t.symm 0;let V:List ℕ:=h i :: (List.ofFn (d∘t)).take pos.val;let B:List ℕ:=(List.ofFn (d∘t)).drop (pos.val+1)
  have v7:h i :: List.ofFn (d∘t)=V ++ g :: B:=by
   have h1:=d6 (d∘t) pos;rw[show (d∘t) pos=g by simp[pos,d]] at h1;rw[List.cons_append,<- h1]
  have v8:∀f:ℕ->R,(∑j∈univ.filter (fun j=>j<pos),f (d (t j)))=∑y∈v0 t,f (d y):=fun f =>
   Bw (fun j=>t j) (fun y=>t.symm y) (fun j hj=>by simp only[v0,pos,mem_filter,Ar,true_and] at hj ⊢;simpa using hj) (fun y hy=>by simp only[v0,pos,mem_filter,Ar,true_and] at hy ⊢;exact hy) (fun _ _=>by simp) (fun _ _=>by simp) (fun _ _=>rfl)
  have vd:(V.sum:R)=(h i:R)+∑y∈v0 t,(d y:R):=by
   dsimp only[V];rw[Bp,bt];push_cast;rw[<- v8 (fun x=>(x:R))];rfl
  have vi:2*F_comp V V.sum=((h i:R)^2-h i)+∑y∈v0 t,((d y:R)^2-d y):=by
   dsimp only[V]
   rw[Bp,ab,Cn (Nat.le_add_right _ _),Nat.add_sub_cancel_left,mul_add,show 2*(∑j∈range (h i),if j+1<=h i+((List.ofFn (d∘t)).take pos.val).sum then ((h i-(j+1):ℕ):R) else 0)=(h i:R)^2-h i by
    rw[J fun j hj=>by rw[Cn (by have:=Mg hj;omega)],ar];ring,
    bp,<- v8 (fun x=>(x:R)^2-x)];rfl
  have vf:=bc V B g a hag;have vg:=bc V B g b hbg;have ve:=bc V B g c hcg;rw[<- v7,vd,vi] at vf vg ve;have va:=d5 (h i) g h' t;change 2*F_comp (h i :: List.ofFn (d∘t)) (h i :: List.ofFn (d∘t)).sum=_ at va;rw[v5,v4] at va
  have vl:F_comp (h i :: List.ofFn (d∘t)) 1=(h i:R)-1:=by
   rw[aa (Bk (by decide) (hge2 i)),Af (Bk (by decide) (hge2 i)),Ah]
  have vb:(a:R)+b+c=(M:R)+g+1:=(by exact_mod_cast hsum);set sV:R:=(h i:R)+∑y∈v0 t,(d y:R);set v1:R:=((h i:R)^2-h i)+∑y∈v0 t,((d y:R)^2-d y)
  have vc:(v1-(sV-a)*(sV-a-1))+(v1-(sV-b)*(sV-b-1))+(v1-(sV-c)*(sV-c-1))=3*v1-3*sV^2+(2*M+2*g+5)*sV-S-M-g-1:=by
   unfold S;linear_combination (2*sV-1)*vb
  unfold cd;dsimp only[Φ];linarith[vf,vg,ve,va,vl,vc]
 have v3:=div_le_div_of_nonneg_right (Ax (s:=(univ:Fs (E (k+1)))) fun t _=>vk t) (by positivity:(0:R)<=(((k+1).factorial:ℕ):R));rw[<- Ac,mul_div_assoc] at v3;refine Bk ?_ v3
 have v9:(∑t:E (k+1),Φ ((h i:R)+∑y∈v0 t,(d y:R)) (((h i:R)^2-h i)+∑y∈v0 t,((d y:R)^2-d y)))/(((k+1).factorial:ℕ):R)=∑T∈(G k).powerset,a5 univ T*Φ ((h i:R)+a0 h' T) (((h i:R)^2-h i)+∑j∈T,((h' j:R)^2-h' j)):=by
  rw[b6 (0:Fi (k+1)) (fun T'=>Φ ((h i:R)+∑y∈T',(d y:R)) (((h i:R)^2-h i)+∑y∈T',((d y:R)^2-d y))),sum_div,bm]
  refine J fun T _=>?_
  rw[card_image_of_injective T (Cf k),show ∑y∈T.image Fin.succ,(d y:R)=a0 h' T by
   rw[sum_image (fun _ _ _ _ h=>Cf _ h)];unfold a0;push_cast;rfl,
   show ∑y∈T.image Fin.succ,((d y:R)^2-d y)=∑j∈T,((h' j:R)^2-h' j) by
    rw[sum_image (fun _ _ _ _ h=>Cf _ h)];rfl]
  unfold a5;rw[Bd,Be,Ak,mul_div_right_comm]
 rw[v9]
 have vj:∑T∈(G k).powerset,a5 univ T*(∑j∈T,((h' j:R)^2-h' j))=((∑j:Fi k,(h' j:R)^2)-a0 h' univ)/2:=by
  trans ∑T∈(G k).powerset,∑j:Fi k,if j∈T then a5 univ T*((h' j:R)^2-h' j) else 0
  . exact J fun T _=>by rw[Ac,<- Bz];exact sum_congr (by ext j;simp) fun _ _=>rfl
  . rw[Ca,J fun j _=>by
     trans (∑T∈(G k).powerset,if j∈T then a5 univ T else 0)*((h' j:R)^2-h' j)
     . rw[sum_mul];exact J fun _ _=>by split_ifs <;> ring
     . rw[au univ (Ar j)],<- Ac,Ab,show (∑j:Fi k,(h' j:R))=a0 h' univ by unfold a0;push_cast;rfl]
    ring
 have v2:∑T∈(G k).powerset,a5 univ T*Φ ((h i:R)+a0 h' T) (((h i:R)^2-h i)+∑j∈T,((h' j:R)^2-h' j))=3*(∑T∈(G k).powerset,a5 univ T*∑j∈T,((h' j:R)^2-h' j))-3*(∑T∈(G k).powerset,a5 univ T*(a0 h' T:R)^2)+(2*M+2*g+5-6*h i)*(∑T∈(G k).powerset,a5 univ T*a0 h' T)+(3*((h i:R)^2-h i)-3*(h i:R)^2+(2*M+2*g+5)*h i-S-M-g-1-(((g:R)^2-g)+(Y-M))-2*((h i:R)-1))*(∑T∈(G k).powerset,a5 univ T)+2*g*(af h i a+af h i b+af h i c):=by
  unfold af;symm;trans ∑T∈(G k).powerset,(3*(a5 univ T*∑j∈T,((h' j:R)^2-h' j))-3*(a5 univ T*(a0 h' T:R)^2)+(2*M+2*g+5-6*h i)*(a5 univ T*a0 h' T)+(3*((h i:R)^2-h i)-3*(h i:R)^2+(2*M+2*g+5)*h i-S-M-g-1-(((g:R)^2-g)+(Y-M))-2*((h i:R)-1))*a5 univ T+2*g*(a5 univ T*max 0 ((a:R)-h i-a0 h' T)+a5 univ T*max 0 ((b:R)-h i-a0 h' T)+a5 univ T*max 0 ((c:R)-h i-a0 h' T)))
  . symm;rw[Aa,Aa,Aa,Ab,<- Ac,<- Ac,<- Ac,<- Ac,<- Ac,Aa,Aa]
  . refine J fun T _=>?_;dsimp only[Φ]
    rw[show (a:R)-((h i:R)+a0 h' T)=(a:R)-h i-a0 h' T by ring,show (b:R)-((h i:R)+a0 h' T)=(b:R)-h i-a0 h' T by ring,show (c:R)-((h i:R)+a0 h' T)=(c:R)-h i-a0 h' T by ring];ring
 rw[v2,vj,c9,b7,bo,v5,v4];apply Bl;ring
lemma du {r:ℕ} (x:Fi r->R) (hx:∀i,0<x i):(r:R)^2<=(∑i:Fi r,x i)*(∑i:Fi r,1/x i):=by
 have h0:(0:R)<=∑i:Fi r,∑j:Fi r,(x i-x j)^2/(x i*x j):=Aw fun i _=>Aw fun j _=>div_nonneg (Bi _) (Bh (Bj (hx i)) (Bj (hx j)))
 have v0:∑i:Fi r,∑j:Fi r,(x i-x j)^2/(x i*x j)=2*((∑i:Fi r,x i)*(∑i:Fi r,1/x i)-(r:R)^2):=by
  simp_rw[show ∀i j:Fi r,(x i-x j)^2/(x i*x j)=x i*(1/x j)+(1/x i)*x j-2 from fun i j=>by field_simp[Bm (hx i),Bm (hx j)];ring,Ab,Aa]
  rw[<- sum_mul_sum,<- sum_mul_sum,show (∑_i:Fi r,∑_j:Fi r,(2:R))=2*(r:R)^2 by
   simp[sum_const,nsmul_eq_mul];ring];ring
 linarith
lemma bd {k:ℕ} (h:Fi (k+1)->ℕ) (hge2:∀i,2<=h i) (t:ℕ) :
    let M:ℕ:=∑i:Fi (k+1),h i;let Q:R:=∑i:Fi (k+1),ac (h i);let H:R:=1+(M:R)/Q;let u:R:=max 0 ((t:R)-M)
    Q*((t:R)*((t:R)-H)/M)+Q*(u-u^2)/M+u<=2*∑i:Fi (k+1),ac (h i)*af h i t:=by
  dsimp only;set M:ℕ:=∑i:Fi (k+1),h i;set Q:R:=∑i:Fi (k+1),ac (h i);set H:R:=1+(M:R)/Q;set u:R:=max 0 ((t:R)-M);have v0:0<Q:=sum_pos (fun i _=>bj (hge2 i)) univ_nonempty
  have v7:(0:R)<M:=by
    have:2<=M:=Bk (hge2 0) (single_le_sum (f:=h) (fun _ _=>Am _) (Ar 0));exact_mod_cast (by omega:0<M)
  have vl:(∑i:Fi (k+1),(h i:R))=M:=(by unfold M;push_cast;rfl)
  have v4:∑i:Fi (k+1),ac (h i)*h i=Q*H:=by
    rw[J fun i _=>show ac (h i)*h i=(h i:R)+ac (h i) by unfold ac;field_simp[cu (hge2 i)];ring,Aa,vl];dsimp only[H];field_simp[Bm v0];ring
  have v2:((k+1:ℕ):R)*H<=M:=by
    have vm:=du (fun i:Fi (k+1)=>(h i:R)-1) (fun i=>by
      have:(2:R)<=h i:=by exact_mod_cast hge2 i
      linarith)
    have vr:Q=((k+1:ℕ):R)+∑i:Fi (k+1),1/((h i:R)-1):=by
      unfold Q;rw[J fun i _=>show ac (h i)=1+1/((h i:R)-1) by unfold ac;field_simp[cu (hge2 i)];ring,Aa,Cp,Bd,Be,Cq,mul_one]
    have vg:∑i:Fi (k+1),((h i:R)-1)=(M:R)-((k+1:ℕ):R):=by
      rw[Ab,vl,Cp,Bd,Be,Cq,mul_one]
    have vc:0<(M:R)-((k+1:ℕ):R):=by
      have vv:2*(k+1)<=M :=
        calc 2*(k+1)=∑_i:Fi (k+1),2:=by simp[Cm]
          _<=∑i:Fi (k+1),h i:=Ax fun i _=>hge2 i
      have:2*((k+1:ℕ):R)<=M:=by exact_mod_cast vv
      have:(0:R)<((k+1:ℕ):R):=by positivity
      linarith
    rw[vg] at vm
    have vx:(M:R)*((k+1:ℕ):R)<=Q*((M:R)-((k+1:ℕ):R)):=by
      rw[vr];nlinarith only[vm,vc]
    dsimp only[H];rw[show ((k+1:ℕ):R)*(1+(M:R)/Q)=((k+1:ℕ):R)+((k+1:ℕ):R)*M/Q by ring]
    have:((k+1:ℕ):R)*M/Q<=(M:R)-((k+1:ℕ):R):=by rw[div_le_iff₀ v0];linarith
    linarith
  by_cases vo:M<=t
  . have w6:(M:R)<=t:=by exact_mod_cast vo
    have v1:∀i:Fi (k+1),af h i t=(t:R)-((M:R)+h i)/2:=fun i=>by
      unfold af
      have vp:∀T∈(G k).powerset,max 0 ((t:R)-h i-a0 (h∘i.succAbove) T)=(t:R)-h i-a0 (h∘i.succAbove) T:=fun T _=>by
        apply Bu;have h1:a0 (h∘i.succAbove) T<=a0 (h∘i.succAbove) univ:=sum_le_sum_of_subset (Au T);have h2:h i+a0 (h∘i.succAbove) univ=M:=(Fin.sum_univ_succAbove h i).symm
        have:(h i:R)+a0 (h∘i.succAbove) T<=M:=by exact_mod_cast (by omega:h i+a0 (h∘i.succAbove) T<=M)
        linarith
      trans ((t:R)-h i)*(∑T∈(G k).powerset,a5 univ T)-(∑T∈(G k).powerset,a5 univ T*a0 (h∘i.succAbove) T)
      . rw[Ac,<- Ab];exact J fun T hT=>by rw[vp T hT];ring
      . rw[bo,b7]
        have:(h i:R)+a0 (h∘i.succAbove) univ=M:=by exact_mod_cast (Fin.sum_univ_succAbove h i).symm
        linarith
    rw[J fun i _=>by rw[v1 i],show ∑i:Fi (k+1),ac (h i)*((t:R)-((M:R)+h i)/2)=((t:R)-(M:R)/2)*Q-(1/2)*∑i:Fi (k+1),ac (h i)*h i by
          rw[Ac,Ac,<- Ab];exact J fun _ _=>by ring,
      v4,show u=(t:R)-M from Bu (by linarith)]
    apply Bl;dsimp only[H];field_simp[Bm v7,Bm v0];ring
  . have vz:(t:R)<M:=by exact_mod_cast (by omega:t<M)
    rw[show u=0 from Bt (by linarith)];simp only[sq,Ci,Ck,zero_div,Cg]
    by_cases w7:(t:R)<=H
    . have w1:Q*((t:R)*((t:R)-H)/M)<=0:=mul_nonpos_of_nonneg_of_nonpos (Bj v0) (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (Bj v7))
      have w0:0<=2*∑i:Fi (k+1),ac (h i)*af h i t:=Bh (by norm_num) (Aw fun i _=>Bh (Bj (bj (hge2 i))) (Aw fun _ _=>Bh (br _ _) (le_max_left _ _)));linarith
    . have vn:1<=k:=by
        rcases k with _ | k'
        . have vt:M=h 0:=by simp[M]
          have vu:Q=ac (h 0):=(by simp[Q])
          have w8:H=M:=by
            dsimp only[H];rw[vu,vt];unfold ac
            have vs:(h 0:R)≠0:=by
              have:(2:R)<=h 0:=by exact_mod_cast hge2 0
              linarith
            field_simp[cu (hge2 0),vs];ring
          linarith
        . omega
      have vk:∀T∈(G k).powerset,T.card∈range (k+1):=fun T _ =>
        mem_range.mpr (An (by simpa using card_le_univ T))
      let v8 (c:ℕ):R:=∑i:Fi (k+1),ac (h i)*∑T∈(G k).powersetCard c,a5 univ T*max 0 ((t:R)-h i-a0 (h∘i.succAbove) T)
      have vi:(∑i:Fi (k+1),ac (h i)*af h i t)=∑c∈range (k+1),v8 c:=by
        unfold af;dsimp only[v8];trans ∑i:Fi (k+1),∑c∈range (k+1),ac (h i)*∑T∈(G k).powersetCard c,a5 univ T*max 0 ((t:R)-h i-a0 (h∘i.succAbove) T)
        . refine J fun i _=>?_
          rw[<- Ba vk,Ac];exact J fun c _=>by rw[Bb]
        . exact Ca
      rw[vi]
      have vj:∀c∈range (k+1),(Q/((k:R)+1))*max 0 (((t:R)-H)-c*((M:R)-H)/k)<=v8 c:=fun c hc=>by
        have v9:c<=k:=Nat.lt_succ_iff.mp (Mg hc);have ve:(k.choose c:R)≠0:=(by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos v9));have v3:(k:R)+1≠0:=(by positivity);have v6:(0:R)<k:=(by exact_mod_cast vn)
        have va:∀T∈(G k).powersetCard c,a5 univ T=1/(((k:R)+1)*k.choose c):=fun T hT=>by
          simpa [Bd,Be] using c0 (G k) (by simpa using v9) hT
        have vq:0<=v8 c:=Aw fun i _=>Bh (Bj (bj (hge2 i))) (Aw fun _ _=>Bh (br _ _) (le_max_left _ _))
        have vb:(Q/((k:R)+1))*(((t:R)-H)-c*((M:R)-H)/k)<=v8 c:=by
          refine Bk ?_ (Ax fun i _=>Ae (Ax fun T _=>Ae (le_max_right _ _) (br _ _)) (Bj (bj (hge2 i))));apply Bl
          have v1:∀i:Fi (k+1),(∑T∈(G k).powersetCard c,a5 univ T*((t:R)-h i-a0 (h∘i.succAbove) T))=(1/((k:R)+1))*((t:R)-h i-c*((M:R)-h i)/k):=fun i=>by
            trans (1/(((k:R)+1)*k.choose c))*∑T∈(G k).powersetCard c,((t:R)-h i-a0 (h∘i.succAbove) T)
            . rw[Ac];exact J fun T hT=>by rw[va T hT]
            . rw[Ab,Cp,Bc,Bd,Be,Cq]
              have vd:=be (h∘i.succAbove) (G k) (c:=c) (by rw[Bd,Be];exact v9);rw[Bd,Be] at vd
              have vf:(∑T∈(G k).powersetCard c,(a0 (h∘i.succAbove) T:R))=(c:R)*k.choose c*((M:R)-h i)/k:=by
                have w5:(h i:R)+a0 (h∘i.succAbove) univ=M:=(by exact_mod_cast (Fin.sum_univ_succAbove h i).symm);rw[eq_div_iff (Bm v6),Cm,show (M:R)-h i=a0 (h∘i.succAbove) univ by linarith]
                exact vd
              rw[vf];field_simp[ve,v3,Bm v6]
          rw[J fun i _=>by rw[v1 i],show ∑i:Fi (k+1),ac (h i)*((1/((k:R)+1))*((t:R)-h i-c*((M:R)-h i)/k))=(1/((k:R)+1))*(((t:R)-c*M/k)*Q+((c:R)/k-1)*∑i:Fi (k+1),ac (h i)*h i) by
                rw[Ac,Ac,<- Aa,Ac];exact J fun _ _=>by ring,
            v4];field_simp[v3,Bm v6];ring
        rw[mul_max_of_nonneg _ _ (by positivity),Ci];exact max_le vq vb
      have vh:=Ax vj;rw[<- Ac] at vh;have v5:0<(M:R)-H:=(by linarith);have vy:=Ae (dc k vn ((M:R)-H) ((t:R)-H) v5 (by linarith) (by linarith)) (show 0<=2*Q by positivity)
      have w4:2*(Q*(1/((k:R)+1)*∑c∈range (k+1),max 0 ((t:R)-H-c*((M:R)-H)/k)))=2*(Q/((k:R)+1)*∑c∈range (k+1),max 0 ((t:R)-H-c*((M:R)-H)/k)):=(by ring)
      have vw:2*(Q*(((t:R)-H)^2/(2*((M:R)-H))+((t:R)-H)*(((M:R)-H)-((t:R)-H))/(2*((M:R)-H)*((k:R)+1))))-Q*((t:R)*((t:R)-H)/M)=Q*((t:R)-H)*((M:R)-t)*((M:R)-((k:R)+1)*H)/(M*((M:R)-H)*((k:R)+1)):=by
        field_simp[Bm v7,Bm v5,show (k:R)+1≠0 by positivity];ring
      have w2:((k:R)+1)*H<=M:=(by push_cast at v2;exact v2);have w3:0<=Q*((t:R)-H)*((M:R)-t)*((M:R)-((k:R)+1)*H)/(M*((M:R)-H)*((k:R)+1)):=div_nonneg (Bh (Bh (Bh (Bj v0) (by linarith)) (by linarith)) (by linarith)) (by positivity);linarith
lemma dk (M g a b c:ℕ) (hM2:2<=M) (hMg:M<=g) (hag:a<g) (hba:b<=a) (hcb:c<=b) (hsum:a+b+c=M+g+1) :
 let S:R:=(a:R)^2+b^2+c^2;let A:R:=max 0 ((a:R)-M)+max 0 ((b:R)-M)+max 0 ((c:R)-M)
 0<=(g:R)*(2*g*M+2-S+(g-1)*A)-(M:R)^2:=by
 dsimp only;have vc:(a:R)+b+c=(M:R)+g+1:=(by exact_mod_cast hsum);have v2:(2:R)<=M:=(by exact_mod_cast hM2);have vi:(M:R)<=g:=(by exact_mod_cast hMg)
 have vg:(a:R)<=(g:R)-1:=by
  have:(a:R)+1<=g:=by exact_mod_cast (show a+1<=g from hag)
  linarith
 have vj:(b:R)<=a:=(by exact_mod_cast hba);have vl:(c:R)<=b:=(by exact_mod_cast hcb)
 by_cases v3:M+2<=g
 . have v0:∀t:R,0<=t->t<=(g:R)-1->t^2-((g:R)-1)*max 0 (t-M)<=M*t:=fun t ht0 htg=>by
    by_cases ve:t<=M
    . rw[Bt (by linarith)];nlinarith only[ht0,ve]
    . rw[Bu (by linarith)];nlinarith only[ve,htg]
   have ha:=v0 a (by positivity) vg;have hb:=v0 b (by positivity) (by linarith);have hc:=v0 c (by positivity) (by linarith);have v5:(M:R)+2<=g:=(by exact_mod_cast v3);have vh:(M:R)*a+M*b+M*c=M*(M+g+1):=(by rw[<- mul_add,<- mul_add,vc]);have vk:(M:R)<=M*((g:R)-M-1):=(by nlinarith only[v2,v5]);have vm:2*(g:R)*M-M*(M+g+1)=M*((g:R)-M-1):=(by ring);have v1:(M:R)+2<=2*g*M+2-((a:R)^2+b^2+c^2)+((g:R)-1)*(max 0 ((a:R)-M)+max 0 ((b:R)-M)+max 0 ((c:R)-M)):=(by linarith);have va:=Ae v1 (show (0:R)<=g by positivity)
   have vd:(M:R)^2<=g*(M+2):=(by nlinarith only[v2,v5]);linarith
 . by_cases v4:g=M+1
   . have v6:(g:R)=M+1:=by exact_mod_cast v4
     rw[Bt (by linarith),Bt (by linarith),Bt (by linarith)];simp only[Cg,Ci];set x:R:=(M:R)-a;set y:R:=(M:R)-b;have v7:0<=x:=(by linarith);have v9:0<=y:=(by linarith);have vb:x+2*y<=(M:R)-2:=(by linarith)
     have hS:(a:R)^2+b^2+c^2<=2*(M:R)^2+4:=by
      rw[show (a:R)=M-x by linarith,show (b:R)=M-y by linarith,show (c:R)=2+x+y by linarith]
      nlinarith only[v7,v9,vb]
     have v1:2*(M:R)-2<=2*g*M+2-((a:R)^2+b^2+c^2):=by
      rw[v6];nlinarith only[hS]
     have va:=Ae v1 (show (0:R)<=g by positivity)
     have vd:(M:R)^2<=g*(2*M-2):=(by rw[v6];nlinarith only[v2]);linarith
   . have v8:(g:R)=M:=by exact_mod_cast (by omega:g=M)
     have vf:(4:R)<=M:=(by exact_mod_cast (by omega:4<=M));rw[Bt (by linarith),Bt (by linarith),Bt (by linarith)];simp only[Cg,Ci];set x:R:=(M:R)-1-a;set y:R:=(M:R)-1-b;have v7:0<=x:=(by linarith);have v9:0<=y:=(by linarith);have vb:x+2*y<=(M:R)-4:=(by linarith)
     have hS:(a:R)^2+b^2+c^2<=2*((M:R)-1)^2+9:=by
      rw[show (a:R)=M-1-x by linarith,show (b:R)=M-1-y by linarith,show (c:R)=3+x+y by linarith]
      nlinarith only[v7,v9,vb]
     have v1:4*(M:R)-9<=2*g*M+2-((a:R)^2+b^2+c^2):=by
      rw[v8];nlinarith only[hS]
     have va:=Ae v1 (show (0:R)<=g by positivity)
     have vd:(M:R)^2<=g*(4*M-9):=(by rw[v8];nlinarith only[vf]);linarith
lemma dr (M g a b c:ℕ) (hM2:2<=M) (hMg:M<=g) (hag:a<g) (hba:b<=a) (hcb:c<=b) (hsum:a+b+c=M+g+1) :
 let S:R:=(a:R)^2+b^2+c^2;let X:R:=(M:R)+g+1;let A:R:=max 0 ((a:R)-M)+max 0 ((b:R)-M)+max 0 ((c:R)-M);let B:R:=max 0 ((a:R)-M)^2+max 0 ((b:R)-M)^2+max 0 ((c:R)-M)^2
 0<=((g:R)-M)*(S-g*M-X)+g*(A-B):=by
 dsimp only;have vh:(a:R)+b+c=(M:R)+g+1:=(by exact_mod_cast hsum);have v0:(2:R)<=M:=(by exact_mod_cast hM2);have w2:(M:R)<=g:=(by exact_mod_cast hMg)
 have w8:(a:R)<=(g:R)-1:=by
  have:(a:R)+1<=g:=by exact_mod_cast (show a+1<=g from hag)
  linarith
 have w4:(b:R)<=a:=(by exact_mod_cast hba);have w5:(c:R)<=b:=(by exact_mod_cast hcb);set d:R:=(g:R)-M;have vk:0<=d:=(by linarith);have v3:(g:R)=M+d:=(by ring)
 by_cases vd:a<=M
 . have w6:(a:R)<=M:=by exact_mod_cast vd
   rw[Bt (by linarith),Bt (by linarith),Bt (by linarith)];simp only[Cg,zero_pow (by norm_num:2≠0),sub_self,Ci]
   by_cases vl:M=g
   . have:(M:R)=g:=by exact_mod_cast vl
     rw[show d=0 by linarith,Cj]
   . have vv:1<=d:=by
      have:(M:R)+1<=g:=by exact_mod_cast (by omega:M+1<=g)
      linarith
     have vz:((M:R)+g+1)^2<=3*((a:R)^2+b^2+c^2):=by
      rw[<- vh];nlinarith only[Bi ((a:R)-b),Bi ((b:R)-c),Bi ((c:R)-a)]
     exact Bh vk (by nlinarith only[vz,v3,v0,vv])
 . have vs:(M:R)+1<=a:=by exact_mod_cast (by omega:M+1<=a)
   by_cases ve:b<=M
   . have w3:(b:R)<=M:=by exact_mod_cast ve
     rw[Bu (by linarith),Bt (by linarith),Bt (by linarith)];set u:R:=(a:R)-M;set v:R:=d-u;have v6:1<=v:=(by linarith);have vb:(b:R)+c=M+v+1:=(by linarith)
     have vp:((M:R)+v+1)^2<=2*((b:R)^2+c^2):=by
      rw[<- vb];nlinarith only[Bi ((b:R)-c)]
     have v4:2*(d*((a:R)^2+b^2+c^2-g*M-(M+g+1))+g*(u+0+0-(u^2+0^2+0^2)))=d*(2*((b:R)^2+c^2)-2*(M+v+1))-2*M*v*(v+1):=by
      rw[v3,show (a:R)=M+u by ring,show u=d-v by ring];ring
     have v2:2*(M:R)*v<=2*((b:R)^2+c^2)-2*(M+v+1):=(by nlinarith only[vp,v0,v6]);have vg:=Ae v2 vk;have vj:=mul_le_mul_of_nonneg_right (show v+1<=d by linarith) (show (0:R)<=2*M*v by positivity)
     linarith[v4,vg,vj,show d*(2*(M:R)*v)-2*M*v*(v+1)=(d-(v+1))*(2*M*v) by ring]
   . have vt:(M:R)+1<=b:=by exact_mod_cast (by omega:M+1<=b)
     by_cases va:c<=M
     . have vo:(c:R)<=M:=by exact_mod_cast va
       rw[Bu (by linarith),Bu (by linarith),Bt (by linarith)];set u:R:=(a:R)-M;set v:R:=(b:R)-M;have v9:1<=u:=(by linarith);have v6:1<=v:=(by linarith);have vw:u<=d-1:=(by linarith);have vu:v<=d-1:=(by linarith);have v1:u+v=d+1-c:=(by linarith)
       have v4:d*((a:R)^2+b^2+c^2-g*M-(M+g+1))+g*(u+v+0-(u^2+v^2+0^2))=M*(d*(M-d-2)+(2*d+1)*(u+v)-(u^2+v^2))+d*c*(c-1):=by
        have v5:d*((a:R)^2+b^2+c^2-g*M-(M+g+1))+g*(u+v+0-(u^2+v^2+0^2))-(M*(d*(M-d-2)+(2*d+1)*(u+v)-(u^2+v^2))+d*c*(c-1))=d*(u+v-(d+1-c)):=by
         rw[v3,show (a:R)=M+u by ring,show (b:R)=M+v by ring];ring
        rw[show u+v-(d+1-c)=0 by linarith,Ci] at v5;linarith
       rw[v4]
       by_cases vf:c=0
       . have vm:(c:R)=0:=by exact_mod_cast vf
         rw[vm,Ci,Cj,Cg];have vn:u+v=d+1:=(by linarith);refine Bh (by positivity) (by nlinarith only[vn,vw,vu,v9,v0])
       . have vc:(1:R)<=c:=by exact_mod_cast (by omega:1<=c)
         have w7:u^2+v^2<=(u+v)^2-2*(u+v)+2:=(by nlinarith only[v9,v6])
         have v8:d*M+d-(c:R)^2-c<=d*(M-d-2)+(2*d+1)*(u+v)-(u^2+v^2):=by
          have h1:d*M+d-(c:R)^2-c=d*(M-d-2)+(2*d+1)*(d+1-c)-((d+1-c)^2-2*(d+1-c)+2):=(by ring);rw[<- v1] at h1;linarith
         have v2:=Ae v8 (by positivity:(0:R)<=M);have w1:=mul_le_mul_of_nonneg_right (show (c:R)+1<=d by linarith) (show (0:R)<=(M:R)^2+M+c^2-c by nlinarith only[v0,vc])
         have vq:((c:R)+1)*((M:R)^2+M+c^2-c)-M*c*(c+1)=((c:R)+1)*(M*(M-c)+M+c*(c-1)):=(by ring);have vr:0<=((c:R)+1)*(M*(M-c)+M+c*(c-1)):=Bh (by positivity) (by nlinarith only[v0,vc,vo]);have vy:(M:R)*(d*M+d-c^2-c)+d*c*(c-1)=d*(M^2+M+c^2-c)-M*c*(c+1):=(by ring);linarith
     . have w0:(M:R)+1<=c:=by exact_mod_cast (by omega:M+1<=c)
       rw[Bu (by linarith),Bu (by linarith),Bu (by linarith)];set u:R:=(a:R)-M;set v:R:=(b:R)-M;set w:R:=(c:R)-M;have v9:1<=u:=(by linarith);have v6:1<=v:=(by linarith);have vx:1<=w:=(by linarith);have v7:u+v+w=d+1-M:=(by linarith);have vi:u^2+v^2+w^2<=(u+v+w)^2-4*(u+v+w)+6:=(by nlinarith only[v9,v6,vx])
       have v4:d*((a:R)^2+b^2+c^2-g*M-(M+g+1))+g*(u+v+w-(u^2+v^2+w^2))=M*(3*d*(M-1)-d*(M+d)+(2*d+1)*(u+v+w)-(u^2+v^2+w^2)):=by
        have v5:d*((a:R)^2+b^2+c^2-g*M-(M+g+1))+g*(u+v+w-(u^2+v^2+w^2))-M*(3*d*(M-1)-d*(M+d)+(2*d+1)*(u+v+w)-(u^2+v^2+w^2))=d*(u+v+w-(d+1-M)):=by
         rw[v3,show (a:R)=M+u by ring,show (b:R)=M+v by ring,show (c:R)=M+w by ring];ring
        rw[show u+v+w-(d+1-M)=0 by linarith,Ci] at v5;linarith
       rw[v4];exact Bh (by positivity) (by nlinarith only[v7,vi,show (M:R)+2<=d by linarith,v0])
lemma cm {r:ℕ} (hr:1<=r) (g:ℕ) (h:Fi r->ℕ) (hge2:∀i,2<=h i) (_hleg:∀i,h i<=g) (a b c:ℕ) (hMg:∑i,h i<=g) (hag:a<g) (hba:b<=a) (hcb:c<=b) (hsum:a+b+c=(∑i,h i)+g+1):0<=ad (Fin.cases g h) a b c:=by
 obtain ⟨k,rfl⟩:∃ k,r=k+1:=⟨r-1,by omega⟩;set M:=∑i:Fi (k+1),h i;set Y:R:=∑i:Fi (k+1),(h i:R)^2;set S:R:=(a:R)^2+b^2+c^2;set Q:R:=∑i:Fi (k+1),ac (h i);have vb:2<=M:=Bk (hge2 0) (single_le_sum (f:=h) (fun _ _=>Am _) (Ar 0));have vk:2<=g:=Bk vb hMg;have v7:(0:R)<(((k+1).factorial:ℕ):R):=(by positivity)
 suffices hscaled:0<=2*(ad (Fin.cases g h) a b c/(((k+1).factorial:ℕ):R)) by
  exact (div_nonneg_iff.mp (by linarith)).elim (fun h1=>h1.1) (fun h2=>absurd h2.2 (not_le_of_gt v7))
 let v0:Fi (k+2)->ℕ:=Fin.cases g h;change 0<=2*(ad v0 a b c/(((k+1).factorial:ℕ):R));unfold ad;rw[am v0 (fun p=>ac (p.headD 0)*cd p a b c),Cd];simp_rw[show v0 0=g from rfl,show v0∘(0:Fi (k+2)).succAbove=h by ext j;simp[v0,Fin.succAbove_zero],show ∀i:Fi (k+1),v0 i.succ=h i from fun _=>rfl,show ∀i:Fi (k+1),v0∘i.succ.succAbove=Fin.cases g (h∘i.succAbove) from b3 g h];rw[add_div,mul_add,ch g h (by omega) a b c (Bj hag) (by omega) (by omega) hsum,sum_div,Ac]
 have v3:∀i:Fi (k+1),ac (h i)*(((M:R)-g)*g+M+1-S+(h i:R)*((h i:R)+g-1)+2*g*(af h i a+af h i b+af h i c))<=2*((∑t:E (k+1),ac ((h i :: List.ofFn (Fin.cases g (h∘i.succAbove)∘t)).headD 0)*cd (h i :: List.ofFn (Fin.cases g (h∘i.succAbove)∘t)) a b c)/(((k+1).factorial:ℕ):R)):=fun i=>by
  simp only[Bo];rw[<- Ac,mul_div_assoc,mul_left_comm];exact Ae (dq g h hge2 a b c (Bj hag) (by omega) (by omega) hsum i) (Bj (bj (hge2 i)))
 have v9:=Ax (s:=(G (k+1))) fun i _=>v3 i;have vf:(∑i:Fi (k+1),(h i:R))=M:=(by unfold M;push_cast;rfl)
 have v5:∑i:Fi (k+1),ac (h i)*((h i:R)*((h i:R)+g-1))=Y+g*(M+Q):=by
  rw[J fun i _=>show ac (h i)*((h i:R)*((h i:R)+g-1))=(h i:R)^2+g*((h i:R)+ac (h i)) by unfold ac;field_simp[cu (hge2 i)];ring,Aa,<- Ac,Aa,vf]
 set A:R:=max 0 ((a:R)-M)+max 0 ((b:R)-M)+max 0 ((c:R)-M);set B:R:=max 0 ((a:R)-M)^2+max 0 ((b:R)-M)^2+max 0 ((c:R)-M)^2;set H:R:=1+(M:R)/Q;have v8:0<Q:=sum_pos (fun i _=>bj (hge2 i)) univ_nonempty;have v4:(0:R)<M:=(by exact_mod_cast (by omega:0<M))
 have v1:(0:R)<(g:R)-1:=by
  have:(2:R)<=g:=by exact_mod_cast vk
  linarith
 have va:(g:R)*(Q*(S-H*((M:R)+g+1))/M+Q*(A-B)/M+A)<=∑i:Fi (k+1),ac (h i)*(2*g*(af h i a+af h i b+af h i c)):=by
  have vi:∑i:Fi (k+1),ac (h i)*(2*g*(af h i a+af h i b+af h i c))=(g:R)*((2*∑i,ac (h i)*af h i a)+(2*∑i,ac (h i)*af h i b)+(2*∑i,ac (h i)*af h i c)):=by
   rw[mul_add,mul_add,<- Cl,<- Cl,<- Cl,Ac,Ac,Ac,<- Aa,<- Aa];exact J fun _ _=>by ring
  rw[vi];refine Ae ?_ (by positivity);have ve:(a:R)+b+c=(M:R)+g+1:=(by exact_mod_cast hsum)
  have vj:(Q*((a:R)*((a:R)-H)/M)+Q*(max 0 ((a:R)-M)-max 0 ((a:R)-M)^2)/M+max 0 ((a:R)-M))+(Q*((b:R)*((b:R)-H)/M)+Q*(max 0 ((b:R)-M)-max 0 ((b:R)-M)^2)/M+max 0 ((b:R)-M))+(Q*((c:R)*((c:R)-H)/M)+Q*(max 0 ((c:R)-M)-max 0 ((c:R)-M)^2)/M+max 0 ((c:R)-M))=Q*(S-H*((M:R)+g+1))/M+Q*(A-B)/M+A:=by
   dsimp only[S,A,B];rw[<- ve];field_simp[Bm v4];ring
  linarith[bd h hge2 a,bd h hge2 b,bd h hge2 c,vj]
 have vh:Y<=(M:R)^2:=by
  rw[<- vf,sq,sum_mul_sum,show Y=∑i:Fi (k+1),∑j:Fi (k+1),if i=j then (h i:R)*h j else 0 by
   unfold Y;exact J fun i _=>by rw[sum_ite_eq univ i,Cn (Ar i),sq]]
  exact Ax fun _ _=>Ax fun _ _=>by split_ifs;exact le_rfl;positivity
 have vl:=dk M g a b c vb hMg hag hba hcb hsum;have vg:=dr M g a b c vb hMg hag hba hcb hsum
 have v6:ac g*((g:R)^2+2*g*M+1-S-Y)+Q*(((M:R)-g)*g+M+1-S)+(Y+g*(M+Q))+g*(Q*(S-H*((M:R)+g+1))/M+Q*(A-B)/M+A)=((g:R)*(2*g*M+2-S+(g-1)*A)-Y)/(g-1)+Q*(((g:R)-M)*(S-g*M-(M+g+1))+g*(A-B))/M:=by
  unfold ac;dsimp only[H];field_simp[Bm v1,Bm v4,Bm v8];ring
 have v2:∑i:Fi (k+1),ac (h i)*(((M:R)-g)*g+M+1-S+(h i:R)*((h i:R)+g-1)+2*g*(af h i a+af h i b+af h i c))=Q*(((M:R)-g)*g+M+1-S)+(Y+g*(M+Q))+∑i:Fi (k+1),ac (h i)*(2*g*(af h i a+af h i b+af h i c)):=by
  rw[<- v5,show Q*(((M:R)-g)*g+M+1-S)=∑i:Fi (k+1),ac (h i)*(((M:R)-g)*g+M+1-S) by rw[<- sum_mul],<- Aa,<- Aa];exact J fun _ _=>by ring
 have vc:0<=((g:R)*(2*g*M+2-S+(g-1)*A)-Y)/(g-1):=div_nonneg (by linarith) (Bj v1);have vd:0<=Q*(((g:R)-M)*(S-g*M-(M+g+1))+g*(A-B))/M:=div_nonneg (Bh (Bj v8) vg) (Bj v4);linarith[v9,v2,va,v6,vc,vd]
lemma ax {m:ℕ} (d:Fi m->ℕ) (a b c:ℕ):ad d a b c=ad d b a c:=J fun _ _=>by unfold cd;ring
lemma b5 {m:ℕ} (d:Fi m->ℕ) (a b c:ℕ):ad d a b c=ad d a c b:=J fun _ _=>by unfold cd;ring
lemma da {m:ℕ} (d:Fi m->ℕ) (e:E m) (a b c:ℕ):ad (d∘e) a b c=ad d a b c:=Ap (Equiv.mulLeft e) (fun s=>ac ((List.ofFn (d∘s)).headD 0)*cd (List.ofFn (d∘s)) a b c)
lemma db (d:Fi 1->ℕ) (hge2:∀i,2<=d i) (a b c:ℕ) (ha:a<=d 0) (hb:b<=d 0) (hc:c<=d 0) (hsum:a+b+c=d 0+1):0<=ad d a b c:=by
 have v7:2<=d 0:=hge2 0
 have hZ:ad d a b c=ac (d 0)*cd [d 0] a b c:=by
  unfold ad;rw[Fintype.sum_unique,show (default:E 1)=1 from Subsingleton.elim _ _,show List.ofFn (d∘(1:E 1))=[d 0] by simp[List.ofFn_succ]];simp
 rw[hZ];refine Bh (Bj (bj v7)) ?_;unfold cd;have v6:=a8 (d 0) [] ha;have v8:=a8 (d 0) [] hb;have vb:=a8 (d 0) [] hc;have v9:=a8 (d 0) [] (le_refl (d 0));have ve:=aa (x:=d 0) (q:=[]) (by omega);have v3:((d 0-1:ℕ):R)=(d 0:R)-1:=Af (by omega);have v4:(a:R)+b+c=(d 0:R)+1:=(by exact_mod_cast hsum);simp only[Bp,List.sum_nil,Cg]
 have vf:2*(F_comp [d 0] a+F_comp [d 0] b+F_comp [d 0] c-F_comp [d 0] (d 0)-F_comp [d 0] 1)=(d 0:R)^2+1-((a:R)^2+b^2+c^2):=by
  rw[ve,v3];nlinarith only[v6,v8,vb,v9,v4]
 have v0:∀x y z:ℕ,x<=d 0->y<=d 0->z<=d 0->x+y+z=d 0+1->y<=x->z<=y->(x:R)^2+y^2+z^2<=(d 0:R)^2+1:=fun x y z hx hy hz hs hyx hzy=>by
  have va:(x:R)+y+z=(d 0:R)+1:=(by exact_mod_cast hs);have vc:(1:R)<=x:=(by exact_mod_cast (by omega:1<=x));have vd:(1:R)<=y:=(by exact_mod_cast (by omega:1<=y));nlinarith only[va,vc,vd,show (0:R)<=z by positivity]
 have vg:(a:R)^2+b^2+c^2<=(d 0:R)^2+1:=by
  by_cases v5:b<=a
  . by_cases v1:c<=b
    . exact v0 a b c ha hb hc hsum v5 v1
    . by_cases v2:c<=a
      . linarith[v0 a c b ha hc hb (by omega) v2 (by omega)]
      . linarith[v0 c a b hc ha hb (by omega) (by omega) v5]
  . by_cases v2:c<=a
    . linarith[v0 b a c hb ha hc (by omega) (by omega) v2]
    . by_cases v1:c<=b
      . linarith[v0 b c a hb hc ha (by omega) v1 (by omega)]
      . linarith[v0 c b a hc hb ha (by omega) (by omega) (by omega)]
 linarith
lemma dx (x y a:ℕ) (rest:List ℕ) (hxa:x<=a) (hya:y<=a):F_comp (x :: y :: rest) a-F_comp (x :: y :: rest) (x :: y :: rest).sum=F_comp (y :: x :: rest) a-F_comp (y :: x :: rest) (y :: x :: rest).sum:=by
 have v1:∀u v:ℕ,u<=a->v<=a->2*(F_comp (u :: v :: rest) a-F_comp (u :: v :: rest) (u :: v :: rest).sum)=if u+v<=a then 2*(F_comp rest (a-(u+v))-F_comp rest rest.sum) else -((u+v-a:ℕ):R)*(((u+v-a:ℕ):R)-1)-2*F_comp rest rest.sum:=fun u v hua hva=>by
  rw[Bp,Bp]
  have v0:∀(w:ℕ) (l:List ℕ) (t:ℕ),w<=t->2*F_comp (w :: l) t=(w:R)*(w-1)+2*F_comp l (t-w):=fun w l t hwt=>by
   rw[ab,Cn hwt,mul_add,show (∑j∈range w,if j+1<=t then ((w-(j+1):ℕ):R) else 0)=∑j∈range w,((w-(j+1):ℕ):R) from J fun j hj=>by rw[Cn (by have:=Mg hj;omega)],ar]
  rw[mul_sub,v0 u (v :: rest) a hua,v0 u (v :: rest) (u+(v+rest.sum)) (Nat.le_add_right _ _),Nat.add_sub_cancel_left,v0 v rest (v+rest.sum) (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  by_cases v2:u+v<=a
  . rw[Cn v2,v0 v rest (a-u) (by omega),show a-u-v=a-(u+v) by omega];ring
  . rw[Co v2]
    have v3:=a8 v rest (t:=a-u) (by omega);rw[Af hua] at v3;rw[Af (by omega:a<=u+v),Ag];linarith
 have h1:=v1 x y hxa hya;have h2:=v1 y x hya hxa;rw[add_comm y x] at h2;linarith
lemma cz {r:ℕ} (d:Fi (r+1)->ℕ) (f:List ℕ->R):(∑s:E (r+1),f (List.ofFn (d∘s)))=∑j:Fi (r+1),∑t:E r,f (List.ofFn ((d∘j.succAbove)∘t) ++ [d j]):=by
  let v1:E (r+1) :=
    { toFun:=Fin.cases (Fin.last r) Fin.castSucc
      invFun:=fun x=>if h:x=Fin.last r then 0 else (x.castPred h).succ
      left_inv:=fun x=>Fin.cases (by simp) (fun k=>by simp[Fin.castSucc_ne_last k]) x
      right_inv:=fun x=>by by_cases h:x=Fin.last r;subst h;simp;simp[h] }
  have v0:(∑s:E (r+1),f (List.ofFn (d∘s)))=∑s:E (r+1),f ((List.ofFn (d∘s)).drop 1 ++ [(List.ofFn (d∘s)).headD 0]):=by
    refine (J fun s _=>?_).trans (Ap (Equiv.mulRight v1) (fun s=>f ((List.ofFn (d∘s)).drop 1 ++ [(List.ofFn (d∘s)).headD 0])));change f (List.ofFn (d∘s))=f ((List.ofFn (d∘(s*v1))).drop 1 ++ [(List.ofFn (d∘(s*v1))).headD 0]);congr 1
    rw[show List.ofFn (d∘(s*v1))=d (s (Fin.last r)) :: List.ofFn (fun k:Fi r=>d (s k.castSucc)) by
        rw[List.ofFn_succ];congr 1,
      show List.ofFn (d∘s)=List.ofFn (fun k:Fi r=>d (s k.castSucc)) ++ [d (s (Fin.last r))] by
        rw[List.ofFn_succ',List.concat_eq_append];rfl];simp
  rw[v0,am d (fun l=>f (l.drop 1 ++ [l.headD 0]))];exact J fun _ _=>J fun _ _=>by simp
lemma ce {r:ℕ} (hr:1<=r) (d:Fi (r+1)->ℕ) (hge2:∀i,2<=d i) (a b c:ℕ) (haN:a<=∑i,d i) (hbN:b<=∑i,d i) (hcN:c<=∑i,d i) (hsum:a+b+c=(∑i,d i)+1) (_hba:b<=a) (hcb:c<=b) (hmax:∀i,d i<=a) (ih:∀(d':Fi r->ℕ),(∀j,2<=d' j)->∀a' b' c':ℕ,a'<=∑j,d' j->b'<=∑j,d' j->c'<=∑j,d' j->a'+b'+c'=(∑j,d' j)+1->0<=ad d' a' b' c'):0<=ad d a b c:=by
 set N:=∑i:Fi (r+1),d i
 have v4:ad d a b c=(∑s:E (r+1),ac ((List.ofFn (d∘s)).headD 0)*(F_comp (List.ofFn (d∘s)) a-F_comp (List.ofFn (d∘s)) (List.ofFn (d∘s)).sum))+(∑s:E (r+1),ac ((List.ofFn (d∘s)).headD 0)*(F_comp (List.ofFn (d∘s)) b+F_comp (List.ofFn (d∘s)) c-F_comp (List.ofFn (d∘s)) 1)):=by
  unfold ad cd;rw[<- Aa];exact J fun _ _=>by ring
 let i0:Fi (r+1):=⟨0,by omega⟩;let i1:Fi (r+1):=⟨1,by omega⟩;let sw:E (r+1):=Equiv.swap i0 i1
 have v8:(∑s:E (r+1),ac ((List.ofFn (d∘s)).headD 0)*(F_comp (List.ofFn (d∘s)) a-F_comp (List.ofFn (d∘s)) (List.ofFn (d∘s)).sum))=∑j:Fi (r+1),∑z:E r,
  let q:=List.ofFn ((d∘j.succAbove)∘z)
  ac (q.headD 0)*(F_comp q (a-d j)-F_comp q q.sum):=by
  trans ∑s:E (r+1),ac (((List.ofFn (d∘s)).drop 1).headD 0)*(F_comp (List.ofFn (d∘s)) a-F_comp (List.ofFn (d∘s)) (List.ofFn (d∘s)).sum)
  . refine (Ap (Equiv.mulRight sw) _).symm.trans (J fun s _=>?_)
    change ac ((List.ofFn (d∘(s*sw))).headD 0)*(F_comp (List.ofFn (d∘(s*sw))) a-F_comp (List.ofFn (d∘(s*sw))) (List.ofFn (d∘(s*sw))).sum)=_;obtain ⟨r',rfl⟩:∃ r',r=r'+1:=⟨r-1,by omega⟩;let v0:List ℕ:=List.ofFn (fun k:Fi r'=>d (s k.succ.succ));have vk:List.ofFn (d∘s)=d (s 0) :: d (s (Fin.succ 0)) :: v0:=(by rw[List.ofFn_succ,List.ofFn_succ];rfl)
    have vl:List.ofFn (d∘(s*sw))=d (s (Fin.succ 0)) :: d (s 0) :: v0:=by
     rw[List.ofFn_succ,List.ofFn_succ];have h0:(s*sw) 0=s (Fin.succ 0):=(by change s (sw i0)=s i1;rw[Equiv.swap_apply_left]);have h1:(s*sw) (Fin.succ 0)=s 0:=(by change s (sw i1)=s i0;rw[Equiv.swap_apply_right])
     have vc:List.ofFn (fun k:Fi r'=>d ((s*sw) k.succ.succ))=v0:=by
      apply congrArg List.ofFn;funext k;have vh:k.succ.succ≠i0:=fun h=>by have:=congrArg Fin.val h;simp[i0] at this
      have vg:k.succ.succ≠i1:=fun h=>by have:=congrArg Fin.val h;simp[i1] at this
      change d (s (sw k.succ.succ))=d (s k.succ.succ);rw[Equiv.swap_apply_of_ne_of_ne vh vg]
     simp only[Ao,h0,h1,vc]
    rw[vk,vl];simp only[Bo,Br,Bs];rw[dx (d (s (Fin.succ 0))) (d (s 0)) a v0 (hmax _) (hmax _)]
  . rw[am d (fun p=>ac ((p.drop 1).headD 0)*(F_comp p a-F_comp p p.sum))]
    refine J fun j _=>J fun z _=>?_
    simp only[Br,Bs];congr 1;set q:=List.ofFn ((d∘j.succAbove)∘z);rw[Bp,ab,ab,Cn (hmax j),Cn (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    have:(∑k∈range (d j),if k+1<=a then ((d j-(k+1):ℕ):R) else 0)=∑k∈range (d j),if k+1<=d j+q.sum then ((d j-(k+1):ℕ):R) else 0:=J fun k hk=>by have:=Mg hk;have:=hmax j;rw[Cn (by omega),Cn (by omega)]
    linarith
 have v3:(∑s:E (r+1),ac ((List.ofFn (d∘s)).headD 0)*(F_comp (List.ofFn (d∘s)) b+F_comp (List.ofFn (d∘s)) c-F_comp (List.ofFn (d∘s)) 1))=∑j:Fi (r+1),∑z:E r,
  let q:=List.ofFn ((d∘j.succAbove)∘z)
  ac (q.headD 0)*(F_comp q b+(if q.sum<=b then F_comp [d j] (b-q.sum) else 0)+F_comp q c+(if q.sum<=c then F_comp [d j] (c-q.sum) else 0)-F_comp q 1):=by
  rw[cz d (fun p=>ac (p.headD 0)*(F_comp p b+F_comp p c-F_comp p 1))]
  refine J fun j _=>J fun z _=>?_
  set q:=List.ofFn ((d∘j.succAbove)∘z);obtain ⟨r',hr'⟩:∃ r',r=r'+1:=⟨r-1,by omega⟩
  have v7:∃ x xs,q=x :: xs/\2<=x:=by
   subst hr';exact ⟨(d∘j.succAbove) (z 0),List.ofFn (fun k:Fi r'=>(d∘j.succAbove) (z k.succ)),List.ofFn_succ,hge2 _⟩
  rcases v7 with ⟨x,xs,hqx,hx2⟩
  rw[show (q ++ [d j]).headD 0=q.headD 0 by rw[hqx];rfl,show F_comp (q ++ [d j]) 1=F_comp q 1 by
   rw[hqx,List.cons_append,aa (by omega),aa (by omega)],
   bz q [d j] b,bz q [d j] c];ring
 rw[v4,v8,v3,<- Aa];refine Aw fun j _=>?_;rw[<- Aa];let d':Fi r->ℕ:=d∘j.succAbove;have vp:d j+∑x:Fi r,d' x=N:=(Fin.sum_univ_succAbove d j).symm
 have vb:∀z:E r,(List.ofFn (d'∘z)).sum=∑x:Fi r,d' x:=fun z=>by
  rw[List.sum_ofFn];exact Ap z d'
 have v1:∀x:Fi r,2<=d' x:=fun x=>hge2 (j.succAbove x)
 have v2:∀z:E r,0<=ac ((List.ofFn (d'∘z)).headD 0):=fun z=>by
  obtain ⟨r',rfl⟩:∃ r',r=r'+1:=⟨r-1,by omega⟩;rw[List.ofFn_succ,Bo];simp only[Ao];exact Bj (bj (v1 (z 0)))
 by_cases vf:b<=∑x:Fi r,d' x
 . refine Bk (ih d' v1 (a-d j) b c (by have:=hmax j;omega) vf (by omega) (by have:=hmax j;omega)) ?_
   unfold ad cd;refine Ax fun z _=>?_
   have vi:0<=(if (List.ofFn (d'∘z)).sum<=b then F_comp [d j] (b-(List.ofFn (d'∘z)).sum) else 0):=by
    split_ifs;exact cv _ _;exact le_rfl
   have vj:0<=(if (List.ofFn (d'∘z)).sum<=c then F_comp [d j] (c-(List.ofFn (d'∘z)).sum) else 0):=by
    split_ifs;exact cv _ _;exact le_rfl
   nlinarith only[v2 z,vi,vj]
 . have vo:a=d j:=by have:=hmax j;omega
   have vn:b=(∑x:Fi r,d' x)+1:=(by omega);have ve:c=0:=(by omega);refine Aw fun z _=>?_;dsimp only;set q:=List.ofFn (d'∘z);have vd:q.sum=∑x:Fi r,d' x:=vb z
   have v9:(if q.sum<=b then F_comp [d j] (b-q.sum) else 0)=(d j:R)-1:=by
    rw[Cn (by omega),show b-q.sum=1 by omega,aa (Bk (by decide) (hge2 j)),Af (Bk (by decide) (hge2 j)),Ah]
   have v6:(if q.sum<=c then F_comp [d j] (c-q.sum) else 0)=0:=by
    split_ifs;rw[ve,Nat.zero_sub,aj];rfl
   have v5:F_comp q 1=(q.headD 0:R)-1/\q.headD 0<=d j:=by
    obtain ⟨r',rfl⟩:∃ r',r=r'+1:=⟨r-1,by omega⟩;have vm:q=d' (z 0) :: List.ofFn (fun k:Fi r'=>d' (z k.succ)):=List.ofFn_succ;rw[vm,aa (Bk (by decide) (v1 (z 0))),Bo,Af (Bk (by decide) (v1 (z 0))),Ah];exact ⟨rfl,by change d (j.succAbove (z 0))<=d j;have:=hmax (j.succAbove (z 0));omega⟩
   rw[show a-d j=0 by omega,aj,c6 q (t:=b) (by omega),v9,v6,ve,aj,v5.1]
   have va:(q.headD 0:R)<=d j:=(by exact_mod_cast v5.2);nlinarith only[v2 z,va]
lemma dy (h_single:SingleHIneqProp):∀{m:ℕ} (_hm:1<=m) (d:Fi m->ℕ),(∀i,2<=d i)->∀a b c:ℕ,a<=∑i,d i->b<=∑i,d i->c<=∑i,d i->a+b+c=(∑i,d i)+1->0<=ad d a b c:=by
 intro m;induction m with
 | zero=>intro hm;omega
 | succ r ih =>
  intro _ d hge2 a b c haN hbN hcN hsum
  rcases r with _ | r'
  . have v8:∑i:Fi 1,d i=d 0:=by simp
    rw[v8] at haN hbN hcN hsum;exact db d hge2 a b c haN hbN hcN hsum
  . suffices hsorted:∀x y z:ℕ,x<=∑i,d i->y<=∑i,d i->z<=∑i,d i->x+y+z=(∑i,d i)+1->y<=x->z<=y->0<=ad d x y z by
     by_cases va:b<=a
     . by_cases v6:c<=b
       . exact hsorted a b c haN hbN hcN hsum va v6
       . by_cases v7:c<=a
         . rw[b5];exact hsorted a c b haN hcN hbN (by omega) v7 (by omega)
         . rw[b5,ax];exact hsorted c a b hcN haN hbN (by omega) (by omega) va
     . by_cases v7:c<=a
       . rw[ax];exact hsorted b a c hbN haN hcN (by omega) (by omega) v7
       . by_cases v6:c<=b
         . rw[ax,b5];exact hsorted b c a hbN hcN haN (by omega) v6 (by omega)
         . rw[ax,b5,ax];exact hsorted c b a hcN hbN haN (by omega) (by omega) (by omega)
    intro x y z hxN hyN hzN hxyz hyx hzy;obtain ⟨i_max,_,himax⟩:=exists_max_image (G (r'+2)) d univ_nonempty
    by_cases v2:d i_max<=x
    . exact ce (by omega) d hge2 x y z hxN hyN hzN hxyz hyx hzy (fun i=>Bk (himax i (Ar i)) v2) (ih (by omega))
    . let e:E (r'+2):=Equiv.swap 0 i_max
      rw[<- da d e];let g:ℕ:=d i_max;let h:Fi (r'+1)->ℕ:=fun i=>(d∘e) i.succ;have v0:d∘e=Fin.cases g h:=(by ext i;exact Fin.cases (by simp[e,g]) (fun _=>rfl) i);rw[v0];have v3:∀i,2<=h i:=fun i=>hge2 (e i.succ);have v1:∀i,h i<=g:=fun i=>himax (e i.succ) (Ar _)
      have v5:∑i:Fi (r'+2),d i=g+∑i:Fi (r'+1),h i:=by
       rw[<- Ap e d];change ∑i,(d∘e) i=_;rw[v0,Cd];rfl
      have v9:x<g:=Nat.lt_of_not_ge v2;have v4:x+y+z=(∑i:Fi (r'+1),h i)+g+1:=(by rw[hxyz,v5];omega)
      by_cases vb:∑i:Fi (r'+1),h i<=g
      . exact cm (by omega) g h v3 v1 x y z vb v9 hyx hzy v4
      . exact cl h_single g h v3 v1 x y z (by omega) v9 hyx hzy v4
theorem chwCoeff_nonneg_of_single_h (h_single : SingleHIneqProp)
    (a b c : ℕ) (hba : b ≤ a) (hcb : c ≤ b) (hb : 2 ≤ b) (hc : 1 ≤ c)
    (l : Nat.Partition (a + b + c - 1)) : 0 ≤ chwCoeff a b c l := by
 by_cases h1:1∈l.parts
 . exact bv a b c hba hcb hb hc l h1
 . let s:List ℕ:=l.parts.toList
   have v3:∀x∈s,2<=x:=fun x hx=>by
    have v6:=Multiset.mem_toList.mp hx;have:=l.parts_pos v6;have:x≠1:=fun h=>h1 (h ▸ v6);omega
   have v1:s.sum=a+b+c-1:=(by dsimp only[s];rw[Multiset.sum_toList,l.parts_sum])
   have v4:1<=s.length:=by
    by_contra h0;have:s=[]:=List.eq_nil_of_length_eq_zero (by omega);rw[this] at v1;simp at v1;omega
   have v7:∀p∈s.permutations.toFinset,chwWeight p=(s.map (fun i:ℕ=>((i:R)-1))).prod*ac (p.headD 0):=by
    intro p hp;have v0:=List.mem_permutations.mp (List.mem_toFinset.mp hp)
    cases p with
    | nil=>have:=v0.length_eq;simp at this;omega
    | cons x xs =>
     have v2:(s.map (fun i:ℕ=>((i:R)-1))).prod=((x:R)-1)*(xs.map (fun i:ℕ=>((i:R)-1))).prod:=by
      rw[<- (v0.map (fun i:ℕ=>((i:R)-1))).prod_eq,List.map_cons,List.prod_cons]
     rw[c7,v2];simp only[Bo,Br,Bs];unfold ac;field_simp[cu (v3 x (v0.subset (by simp)))]
   have v5:chwCoeff a b c l=(s.map (fun i:ℕ=>((i:R)-1))).prod*∑p∈s.permutations.toFinset,ac (p.headD 0)*cd p a b c:=by
    unfold chwCoeff cd;change ∑p∈s.permutations.toFinset,_=_;rw[Ac];exact J fun p hp=>by rw[v7 p hp,Cl]
   rw[v5]
   refine Bh (List.prod_nonneg fun y hy=>by
    rcases List.mem_map.mp hy with ⟨x,hx,rfl⟩
    have:(2:R)<=x:=by exact_mod_cast v3 x hx
    linarith) ?_
   obtain ⟨K,hKpos,hKeq⟩:=ai s (fun p=>ac (p.headD 0)*cd p a b c)
   have hZ:0<=ad s.get a b c:=by
    have:∑i:Fi s.length,s.get i=s.sum:=by rw[<- List.sum_ofFn,List.ofFn_get]
    exact dy h_single v4 s.get (fun i=>v3 (s.get i) (List.get_mem s i)) a b c (by omega) (by omega) (by omega) (by omega)
   unfold ad at hZ;rw[hKeq] at hZ;exact nonneg_of_mul_nonneg_right hZ (by exact_mod_cast hKpos)
end OMA.P_arxiv_2405_01166.H2Core

namespace OMA.P_arxiv_2405_01166.Kronecker
inductive PExpr (k:ℕ)
 | const (c:ℤ)
 | var (i:Fin k)
 | add (a b:PExpr k)
 | sub (a b:PExpr k)
 | mul (a b:PExpr k)
 | sq (a:PExpr k)
 | cb (a:PExpr k)
namespace PExpr
instance {k:ℕ}:Add (PExpr k):=⟨PExpr.add⟩
instance {k:ℕ}:Sub (PExpr k):=⟨PExpr.sub⟩
instance {k:ℕ}:Mul (PExpr k):=⟨PExpr.mul⟩
instance {k:ℕ}:Neg (PExpr k):=⟨fun a=>PExpr.sub (PExpr.const 0) a⟩
instance {k:ℕ}:OfNat (PExpr k) n:=⟨PExpr.const n⟩
def evalR {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R):PExpr k->R
 | .const c=>(c:R)
 | .var i=>env i
 | .add a b=>evalR env a+evalR env b
 | .sub a b=>evalR env a-evalR env b
 | .mul a b=>evalR env a*evalR env b
 | .sq a=>let x:=evalR env a;x*x
 | .cb a=>let x:=evalR env a;x*x*x
def y316 {k:ℕ} (env:Fin k->ℤ):PExpr k->ℤ
 | .const c=>c
 | .var i=>env i
 | .add a b=>y316 env a+y316 env b
 | .sub a b=>y316 env a-y316 env b
 | .mul a b=>y316 env a*y316 env b
 | .sq a=>let x:=y316 env a;x*x
 | .cb a=>let x:=y316 env a;x*x*x
noncomputable def toMvPoly {k:ℕ}:PExpr k->MvPolynomial (Fin k) ℤ
 | .const c=>MvPolynomial.C c
 | .var i=>MvPolynomial.X i
 | .add a b=>toMvPoly a+toMvPoly b
 | .sub a b=>toMvPoly a-toMvPoly b
 | .mul a b=>toMvPoly a*toMvPoly b
 | .sq a=>toMvPoly a*toMvPoly a
 | .cb a=>toMvPoly a*toMvPoly a*toMvPoly a
def y254 {k:ℕ} (i:Fin k):PExpr k->ℕ
 | .const _=>0
 | .var j=>if j=i then 1 else 0
 | .add a b=>max (y254 i a) (y254 i b)
 | .sub a b=>max (y254 i a) (y254 i b)
 | .mul a b=>y254 i a+y254 i b
 | .sq a=>y254 i a+y254 i a
 | .cb a=>y254 i a+y254 i a+y254 i a
def y313 {k:ℕ} (e:PExpr k):ℕ :=
 (List.finRange k).foldl (fun acc i=>max acc (y254 i e)) 0
def y282 {k:ℕ}:PExpr k->ℕ
 | .const c=>c.natAbs
 | .var _=>1
 | .add a b=>y282 a+y282 b
 | .sub a b=>y282 a+y282 b
 | .mul a b=>y282 a*y282 b
 | .sq a=>y282 a*y282 a
 | .cb a=>y282 a*y282 a*y282 a
def y99 (k r b:ℕ) (i:Fin k):ℤ :=
 Int.ofNat (Nat.shiftLeft 1 (b*r^i.val))
def y2 (K:ℤ) (b S:ℕ):Bool :=
 match K with
 | Int.negSucc _=>false
 | Int.ofNat n =>
  let totalBits:=S*b
  let limit:=Nat.shiftLeft 1 totalBits
  if n >= limit then false
  else
   let base:=Nat.shiftLeft 1 b
   let ones:=(limit-1)/(base-1)
   let signMask:=Nat.shiftLeft ones (b-1)
   (Nat.land n signMask) == 0
def certPoly {k:ℕ} (e:PExpr k) (r b:ℕ):Bool :=
 decide (1<=b) &&
 decide (y313 e < r) &&
 decide (2*y282 e < Nat.shiftLeft 1 b) &&
 y2 (y316 (y99 k r b) e) b (r^k)
lemma y21 {k:ℕ} (env:Fin k->ℤ) (e:PExpr k) :
  y316 env e=MvPolynomial.eval env (toMvPoly e):=by
 induction e with
 | const c=>simp [y316,toMvPoly]
 | var i=>simp [y316,toMvPoly]
 | add a b iha ihb=>simp [y316,toMvPoly,iha,ihb]
 | sub a b iha ihb=>simp [y316,toMvPoly,iha,ihb]
 | mul a b iha ihb=>simp [y316,toMvPoly,iha,ihb]
 | sq a iha=>simp [y316,toMvPoly,iha]
 | cb a iha=>simp [y316,toMvPoly,iha]
lemma y14 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) (e:PExpr k) :
  evalR env e=MvPolynomial.eval₂ (Int.castRingHom R) env (toMvPoly e):=by
 induction e with
 | const c=>rw [evalR,toMvPoly,MvPolynomial.eval₂_C];rfl
 | var i=>simp [evalR,toMvPoly]
 | add a b iha ihb=>simp [evalR,toMvPoly,iha,ihb]
 | sub a b iha ihb=>simp [evalR,toMvPoly,iha,ihb]
 | mul a b iha ihb=>simp [evalR,toMvPoly,iha,ihb]
 | sq a iha=>simp [evalR,toMvPoly,iha]
 | cb a iha=>simp [evalR,toMvPoly,iha]
lemma y32 {k:ℕ} (e:PExpr k) :
    ∀ m ∈ (toMvPoly e).support,∀ i:Fin k,m i<=y254 i e:=by
  induction e with
  | const c =>
    intro m hm i
    rw [toMvPoly,MvPolynomial.mem_support_iff,MvPolynomial.coeff_C] at hm
    have hm0:m=0:=by
      by_contra hne
      exact hm (if_neg (Ne.symm hne))
    simp [hm0,y254]
  | var j =>
    intro m hm i
    have hmj:m=Finsupp.single j 1:=by
      rw [toMvPoly,MvPolynomial.support_X] at hm
      simpa using hm
    subst hmj
    simp [y254,Finsupp.single_apply]
  | add a b iha ihb =>
    intro m hm i
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    . exact le_trans (iha m h i) (le_max_left _ _)
    . exact le_trans (ihb m h i) (le_max_right _ _)
  | sub a b iha ihb =>
    intro m hm i
    have hsub:(toMvPoly a-toMvPoly b).support ⊆ (toMvPoly a).support ∪ (toMvPoly b).support:=by
      intro x hx
      rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_sub] at hx
      by_contra hnot
      simp only [Finset.mem_union,MvPolynomial.mem_support_iff,not_or,not_not] at hnot
      exact hx (by simp [hnot.1,hnot.2])
    rcases Finset.mem_union.mp (hsub hm) with h | h
    . exact le_trans (iha m h i) (le_max_left _ _)
    . exact le_trans (ihb m h i) (le_max_right _ _)
  | mul a b iha ihb =>
    intro m hm i
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m1,hm1,m2,hm2,rfl⟩
    exact add_le_add (iha m1 hm1 i) (ihb m2 hm2 i)
  | sq a iha =>
    intro m hm i
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m1,hm1,m2,hm2,rfl⟩
    exact add_le_add (iha m1 hm1 i) (iha m2 hm2 i)
  | cb a iha =>
    intro m hm i
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m12,hm12,m3,hm3,rfl⟩
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm12) with ⟨m1,hm1,m2,hm2,rfl⟩
    have h1:=iha m1 hm1 i
    have h2:=iha m2 hm2 i
    have h3:=iha m3 hm3 i
    simpa [y254,Finsupp.coe_add,Pi.add_apply] using add_le_add (add_le_add h1 h2) h3
lemma y9 {k:ℕ} (e:PExpr k) (i:Fin k) :
    y254 i e<=y313 e:=by
  have hfold:∀ (l:List (Fin k)) (acc:ℕ),
      acc<=l.foldl (fun a j=>max a (y254 j e)) acc ∧
      ∀ j ∈ l,y254 j e<=l.foldl (fun a x=>max a (y254 x e)) acc:=by
    intro l
    induction l with
    | nil=>intro acc;exact ⟨le_rfl,fun _ h=>absurd h (List.not_mem_nil)⟩
    | cons x xs ih =>
      intro acc
      obtain ⟨h1,h2⟩:=ih (max acc (y254 x e))
      refine ⟨le_trans (le_max_left _ _) h1,fun j hj=>?_⟩
      rcases List.mem_cons.mp hj with rfl | hmem
      . exact le_trans (le_max_right _ _) h1
      . exact h2 j hmem
  exact (hfold (List.finRange k) 0).2 i (List.mem_finRange i)
noncomputable def l1Norm {k:ℕ} (p:MvPolynomial (Fin k) ℤ):ℕ :=
  ∑ m ∈ p.support,(p.coeff m).natAbs
lemma y176 {k:ℕ} (p q:MvPolynomial (Fin k) ℤ) :
    l1Norm (p+q)<=l1Norm p+l1Norm q:=by
  unfold l1Norm
  calc ∑ m ∈ (p+q).support,((p+q).coeff m).natAbs
     <=∑ m ∈ p.support ∪ q.support,((p+q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _<=∑ m ∈ p.support ∪ q.support,((p.coeff m).natAbs+(q.coeff m).natAbs):=by
        refine Finset.sum_le_sum fun m _=>?_
        rw [MvPolynomial.coeff_add];exact Int.natAbs_add_le _ _
    _=(∑ m ∈ p.support ∪ q.support,(p.coeff m).natAbs) +
        (∑ m ∈ p.support ∪ q.support,(q.coeff m).natAbs):=Finset.sum_add_distrib
    _=(∑ m ∈ p.support,(p.coeff m).natAbs)+(∑ m ∈ q.support,(q.coeff m).natAbs):=by
        congr 1
        . exact (Finset.sum_subset Finset.subset_union_left (fun m _ hm=>by
            simp [MvPolynomial.notMem_support_iff.mp hm])).symm
        . exact (Finset.sum_subset Finset.subset_union_right (fun m _ hm=>by
            simp [MvPolynomial.notMem_support_iff.mp hm])).symm
lemma y168 {k:ℕ} (p:MvPolynomial (Fin k) ℤ) :
  l1Norm (-p)=l1Norm p:=by
 unfold l1Norm
 have hs:(-p).support=p.support:=by ext m;simp [MvPolynomial.mem_support_iff]
 rw [hs]
 refine Finset.sum_congr rfl fun m _=>by simp [MvPolynomial.coeff_neg]
lemma y5 {k:ℕ} (s:Fin k →₀ ℕ) (a:ℤ) (q:MvPolynomial (Fin k) ℤ) :
    l1Norm (MvPolynomial.monomial s a*q)<=a.natAbs*l1Norm q:=by
  unfold l1Norm
  rw [Finset.mul_sum]
  have hsub:(MvPolynomial.monomial s a*q).support ⊆ q.support.image (s+·):=by
    intro m hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m1,hm1,m2,hm2,rfl⟩
    have hm1s:m1=s:=by
      rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_monomial] at hm1
      by_contra hne;exact hm1 (if_neg (Ne.symm hne))
    subst hm1s
    exact Finset.mem_image.mpr ⟨m2,hm2,rfl⟩
  calc ∑ m ∈ (MvPolynomial.monomial s a*q).support,((MvPolynomial.monomial s a*q).coeff m).natAbs
     <=∑ m ∈ q.support.image (s+·),((MvPolynomial.monomial s a*q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _=∑ m ∈ q.support,((MvPolynomial.monomial s a*q).coeff (s+m)).natAbs:=by
        rw [Finset.sum_image (fun x _ y _ h=>add_left_cancel h)]
    _=∑ m ∈ q.support,a.natAbs*(q.coeff m).natAbs:=by
        refine Finset.sum_congr rfl fun m _=>?_
        rw [MvPolynomial.coeff_monomial_mul,Int.natAbs_mul]
lemma y11 {k:ℕ} (p q:MvPolynomial (Fin k) ℤ) :
    l1Norm (p*q)<=l1Norm p*l1Norm q:=by
  have hp:p=∑ s ∈ p.support,MvPolynomial.monomial s (p.coeff s):=p.as_sum
  have hmul:p*q=∑ s ∈ p.support,MvPolynomial.monomial s (p.coeff s)*q:=by
    conv_lhs=>rw [hp]
    rw [Finset.sum_mul]
  have hsum_le:∀ (S:Finset (Fin k →₀ ℕ)) (f:(Fin k →₀ ℕ)->MvPolynomial (Fin k) ℤ),
      l1Norm (∑ s ∈ S,f s)<=∑ s ∈ S,l1Norm (f s):=by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty=>simp [l1Norm]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      exact le_trans (y176 _ _) (Nat.add_le_add_left ih _)
  rw [hmul]
  calc l1Norm (∑ s ∈ p.support,MvPolynomial.monomial s (p.coeff s)*q)
     <=∑ s ∈ p.support,l1Norm (MvPolynomial.monomial s (p.coeff s)*q):=hsum_le _ _
    _<=∑ s ∈ p.support,(p.coeff s).natAbs*l1Norm q :=
        Finset.sum_le_sum fun s _=>y5 s (p.coeff s) q
    _=l1Norm p*l1Norm q:=by rw [← Finset.sum_mul];rfl
lemma y161 {k:ℕ} (e:PExpr k) :
    l1Norm (toMvPoly e)<=y282 e:=by
  induction e with
  | const c =>
    unfold l1Norm y282 toMvPoly
    by_cases hc:c=0
    . simp [hc]
    . have hs:(MvPolynomial.C (σ:=Fin k) c).support={0}:=by
        ext m;rw [Finset.mem_singleton,MvPolynomial.mem_support_iff,MvPolynomial.coeff_C]
        by_cases hm:m=0
        . simp [hm,hc]
        . simp [hm,Ne.symm hm]
      rw [hs,Finset.sum_singleton,MvPolynomial.coeff_C];simp
  | var i =>
    unfold l1Norm y282
    simp [toMvPoly,MvPolynomial.support_X]
  | add a b iha ihb =>
    exact le_trans (y176 _ _) (add_le_add iha ihb)
  | sub a b iha ihb =>
    rw [toMvPoly,sub_eq_add_neg]
    exact le_trans (y176 _ _) (by rw [y168];exact add_le_add iha ihb)
  | mul a b iha ihb =>
    exact le_trans (y11 _ _) (Nat.mul_le_mul iha ihb)
  | sq a iha =>
    exact le_trans (y11 _ _) (Nat.mul_le_mul iha iha)
  | cb a iha =>
    exact le_trans (y11 _ _) (Nat.mul_le_mul (le_trans (y11 _ _) (Nat.mul_le_mul iha iha)) iha)
lemma y8 {k:ℕ} (e:PExpr k) (m:Fin k →₀ ℕ) :
    ((toMvPoly e).coeff m).natAbs<=y282 e:=by
  by_cases hm:m ∈ (toMvPoly e).support
  . exact le_trans (Finset.single_le_sum (f:=fun x=>((toMvPoly e).coeff x).natAbs)
      (fun _ _=>Nat.zero_le _) hm) (y161 e)
  . simp [MvPolynomial.notMem_support_iff.mp hm]
lemma y3 {B:ℕ} (hB:1<=B) :
    ∀ (N:ℕ) (a:ℕ->ℤ),
      (∀ j < N,|a j| < (B:ℤ)) →
      (∑ j ∈ Finset.range N,a j*((B:ℤ)^j))=0 →
      ∀ j < N,a j=0:=by
  intro N
  induction N with
  | zero=>intro _ _ _ _ hj;omega
  | succ N ih =>
    intro a hlt hsum
    rw [Finset.sum_range_succ'] at hsum
    have hfac:∑ x ∈ Finset.range N,a (x+1)*(B:ℤ)^(x+1) =
        (B:ℤ)*∑ x ∈ Finset.range N,a (x+1)*(B:ℤ)^x:=by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _=>by rw [pow_succ'];ring
    simp only [pow_zero,mul_one] at hsum
    rw [hfac] at hsum
    have hBpos:(0:ℤ) < (B:ℤ):=by exact_mod_cast hB
    have ha0_dvd:(B:ℤ) ∣ a 0:=by
      refine ⟨-(∑ x ∈ Finset.range N,a (x+1)*(B:ℤ)^x),?_⟩
      linarith
    have ha0:a 0=0:=by
      rcases ha0_dvd with ⟨q,hq⟩
      have hlt0:=hlt 0 (Nat.zero_lt_succ N)
      rw [hq,abs_mul,abs_of_pos hBpos] at hlt0
      have hq0:|q|=0:=by nlinarith [abs_nonneg q]
      simp [abs_eq_zero.mp hq0] at hq
      exact hq
    rw [ha0,add_zero] at hsum
    have hrest:∑ x ∈ Finset.range N,a (x+1)*(B:ℤ)^x=0:=by
      rcases mul_eq_zero.mp hsum with hB0 | h0
      . omega
      . exact h0
    have hih:=ih (fun j=>a (j+1)) (fun j hj=>hlt (j+1) (Nat.succ_lt_succ hj)) hrest
    intro j hj
    cases j with
    | zero=>exact ha0
    | succ j'=>exact hih j' (Nat.lt_of_succ_lt_succ hj)
lemma y6 {B:ℕ} (hB:2<=B) :
  ∀ (S n:ℕ),n < B^S →
   ∑ j ∈ Finset.range S,((n/B^j) % B)*B^j=n:=by
 intro S
 induction S with
 | zero=>intro n hn;simp at hn ⊢;omega
 | succ S ih =>
  intro n hn
  rw [Finset.sum_range_succ']
  simp only [pow_zero,Nat.div_one,mul_one]
  have hdiv_lt:n/B < B^S:=by
   rw [Nat.div_lt_iff_lt_mul (by omega)]
   simpa [pow_succ] using hn
  have hstep:∑ k ∈ Finset.range S,((n/B^(k+1)) % B)*B^(k+1) =
    B*∑ k ∈ Finset.range S,(((n/B)/B^k) % B)*B^k:=by
   rw [Finset.mul_sum]
   refine Finset.sum_congr rfl fun k _=>?_
   rw [pow_succ',Nat.div_div_eq_div_mul]
   ring
  rw [hstep,ih (n/B) hdiv_lt]
  have hdm:=Nat.div_add_mod n B
  linarith
lemma y138 (b S:ℕ) :
  (∑ i ∈ Finset.range S,2^(i*b))*(2^b-1)=2^(S*b)-1:=by
 induction S with
 | zero=>simp
 | succ S ih =>
  rw [Finset.sum_range_succ,add_mul,ih]
  have h1:1<=2^(S*b):=Nat.one_le_pow _ _ (by omega)
  have h2:1<=2^b:=Nat.one_le_pow _ _ (by omega)
  have hmul:2^(S*b)*2^b=2^((S+1)*b):=by
   rw [← pow_add];congr 1;ring
  zify [h1,h2,Nat.one_le_pow ((S+1)*b) 2 (by omega)]
  have hmulz:((2:ℤ)^(S*b))*((2:ℤ)^b)=(2:ℤ)^((S+1)*b):=by
   exact_mod_cast hmul
  linarith
lemma y4 (b S j:ℕ) (hb:1<=b) (hj:j < S) :
    (((2^(S*b)-1)/(2^b-1))*2^(b-1)).testBit (j*b+(b-1))=true:=by
  have hBpos:0 < 2^b-1:=by
    have:2<=2^b:=by calc 2=2^1:=by norm_num
      _<=2^b:=Nat.pow_le_pow_right (by omega) hb
    omega
  have hones:(2^(S*b)-1)/(2^b-1)=∑ i ∈ Finset.range S,2^(i*b):=by
    rw [← y138 b S,Nat.mul_div_cancel _ hBpos]
  rw [hones]
  have hdiv:((∑ i ∈ Finset.range S,2^(i*b))*2^(b-1))/2^(j*b+(b-1)) =
      (∑ i ∈ Finset.range S,2^(i*b))/2^(j*b):=by
    rw [pow_add,Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  rw [Nat.testBit_eq_decide_div_mod_eq,hdiv]
  have hsplit:∑ i ∈ Finset.range S,2^(i*b) =
      (∑ i ∈ Finset.range j,2^(i*b))+2^(j*b) +
      (∑ i ∈ Finset.Ico (j+1) S,2^(i*b)):=by
    have h1:Finset.range S=Finset.range (j+1) ∪ Finset.Ico (j+1) S:=by
      ext x;simp only [Finset.mem_range,Finset.mem_union,Finset.mem_Ico];omega
    have hd:Disjoint (Finset.range (j+1)) (Finset.Ico (j+1) S):=by
      rw [Finset.disjoint_left];intro x hx1 hx2
      simp only [Finset.mem_range,Finset.mem_Ico] at hx1 hx2;omega
    rw [h1,Finset.sum_union hd,Finset.sum_range_succ]
  have hlt_lo:∑ i ∈ Finset.range j,2^(i*b) < 2^(j*b):=by
    have h:=y138 b j
    have hB1:1<=2^b-1:=by omega
    have hle:∑ i ∈ Finset.range j,2^(i*b)<=(∑ i ∈ Finset.range j,2^(i*b))*(2^b-1) :=
      Nat.le_mul_of_pos_right _ hB1
    have hpow:1<=2^(j*b):=Nat.one_le_pow _ _ (by omega)
    omega
  have hdvd_hi:2^((j+1)*b) ∣ ∑ i ∈ Finset.Ico (j+1) S,2^(i*b):=by
    refine Finset.dvd_sum fun i hi=>?_
    have hi':j+1<=i:=(Finset.mem_Ico.mp hi).1
    exact Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right b hi')
  rcases hdvd_hi with ⟨q,hq⟩
  rw [hsplit,hq]
  have hhi_eq:2^((j+1)*b)*q=(2^b*q)*2^(j*b):=by
    have:(j+1)*b=j*b+b:=by ring
    rw [this,pow_add];ring
  rw [hhi_eq]
  have hre:(∑ i ∈ Finset.range j,2^(i*b))+2^(j*b)+(2^b*q)*2^(j*b) =
      (∑ i ∈ Finset.range j,2^(i*b))+(1+2^b*q)*2^(j*b):=by ring
  rw [hre,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hlt_lo,zero_add]
  have h2dvd:2 ∣ 2^b:=dvd_pow_self 2 (by omega)
  rcases h2dvd with ⟨t,ht⟩
  rw [ht]
  have hmod:(1+2*t*q) % 2=1:=by
    have:1+2*t*q=1+2*(t*q):=by ring
    omega
  simp [hmod]
lemma y0 {n b S j:ℕ} (hb:1<=b) (hj:j < S)
  (hland:Nat.land n (Nat.shiftLeft ((Nat.shiftLeft 1 (S*b)-1)/(Nat.shiftLeft 1 b-1)) (b-1))=0) :
  (n/(2^b)^j) % (2^b) < 2^(b-1):=by
 have hmask:Nat.shiftLeft ((Nat.shiftLeft 1 (S*b)-1)/(Nat.shiftLeft 1 b-1)) (b-1) =
   ((2^(S*b)-1)/(2^b-1))*2^(b-1):=by
  simp [Nat.shiftLeft_eq]
 rw [hmask] at hland
 have hbit0:n.testBit (j*b+(b-1))=false:=by
  have hland':(n &&& ((2^(S*b)-1)/(2^b-1)*2^(b-1)))=0:=hland
  have h0:=congrArg (fun x=>x.testBit (j*b+(b-1))) hland'
  rw [Nat.testBit_and,y4 b S j hb hj,Bool.and_true,Nat.zero_testBit] at h0
  exact h0
 set d:=(n/(2^b)^j) % (2^b)
 have hd_lt:d < 2^b:=Nat.mod_lt _ (Nat.two_pow_pos b)
 have hd_bit:d.testBit (b-1)=false:=by
  have h1:d.testBit (b-1)=(n/2^(j*b)).testBit (b-1):=by
   dsimp [d]
   rw [← pow_mul,mul_comm b j,Nat.testBit_mod_two_pow]
   have:b-1 < b:=by omega
   simp [this]
  rw [h1,Nat.testBit_div_two_pow,add_comm (b-1) (j*b),hbit0]
 have hpow:2^b=2*2^(b-1):=by
  conv_lhs=>rw [show b=(b-1)+1 by omega,pow_succ']
 have hd_div:d/2^(b-1) < 2:=by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  omega
 have hd_div_mod:(d/2^(b-1)) % 2=0:=by
  rw [Nat.testBit_eq_decide_div_mod_eq] at hd_bit
  simp only [decide_eq_false_iff_not] at hd_bit
  omega
 have hd_div0:d/2^(b-1)=0:=by
  generalize d/2^(b-1)=q at hd_div hd_div_mod
  omega
 by_contra hge
 push Not at hge
 have:1<=d/2^(b-1):=(Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hge)
 omega
def mix {k:ℕ} (r:ℕ) (m:Fin k →₀ ℕ):ℕ :=
 ∑ i:Fin k,m i*r^i.val
lemma y17 {k:ℕ} {M:Type*} [AddCommMonoid M] (f:Fin k->M) :
  ∑ i:Fin k,f i=∑ j ∈ Finset.range k,if h:j < k then f ⟨j,h⟩ else 0:=by
 refine Finset.sum_bij (fun i _=>i.val) (fun i _=>Finset.mem_range.mpr i.isLt)
  (fun i _ j _ h=>Fin.ext h) (fun j hj=>⟨⟨j,Finset.mem_range.mp hj⟩,Finset.mem_univ _,rfl⟩)
  (fun i _=>by simp [i.isLt])
lemma y307 {k r:ℕ} (hr:1<=r) (m:Fin k →₀ ℕ) (hm:∀ i,m i < r) :
    mix r m < r^k:=by
  have hgen:∀ (n:ℕ) (f:ℕ->ℕ),(∀ i < n,f i < r) →
      ∑ i ∈ Finset.range n,f i*r^i < r^n:=by
    intro n
    induction n with
    | zero=>intro _ _;simp
    | succ n ih =>
      intro f hf
      rw [Finset.sum_range_succ,pow_succ']
      have h1:=ih f (fun i hi=>hf i (Nat.lt_succ_of_lt hi))
      have h2:f n<=r-1:=Nat.le_sub_one_of_lt (hf n (Nat.lt_succ_self n))
      calc (∑ i ∈ Finset.range n,f i*r^i)+f n*r^n
          < r^n+(r-1)*r^n:=by nlinarith [Nat.one_le_pow n r hr]
        _=r*r^n:=by
            have:1+(r-1)=r:=by omega
            calc r^n+(r-1)*r^n=(1+(r-1))*r^n:=by ring
              _=r*r^n:=by rw [this]
  unfold mix
  rw [y17]
  have hrew:∑ j ∈ Finset.range k,(if h:j < k then m ⟨j,h⟩*r^j else 0) =
      ∑ j ∈ Finset.range k,(if h:j < k then m ⟨j,h⟩ else 0)*r^j:=by
    refine Finset.sum_congr rfl fun j hj=>?_
    have hj':=Finset.mem_range.mp hj;simp [hj']
  rw [hrew]
  exact hgen k (fun i=>if h:i < k then m ⟨i,h⟩ else 0) (fun i hi=>by simp [hi,hm ⟨i,hi⟩])
lemma y291 {k r:ℕ} (hr:1<=r) {m1 m2:Fin k →₀ ℕ}
  (h1:∀ i,m1 i < r) (h2:∀ i,m2 i < r) (heq:mix r m1=mix r m2) :
  m1=m2:=by
 have hs:∀ m:Fin k →₀ ℕ,(mix r m:ℤ) =
   ∑ j ∈ Finset.range k,(if h:j < k then (m ⟨j,h⟩:ℤ) else 0)*(r:ℤ)^j:=by
  intro m
  unfold mix
  rw [Nat.cast_sum,y17]
  refine Finset.sum_congr rfl fun j hj=>?_
  have hj':=Finset.mem_range.mp hj
  simp [hj']
 have hsum:∑ j ∈ Finset.range k,
   ((if h:j < k then (m1 ⟨j,h⟩:ℤ)-(m2 ⟨j,h⟩:ℤ) else 0)*(r:ℤ)^j)=0:=by
  have hdiff:(mix r m1:ℤ)-(mix r m2:ℤ)=0:=sub_eq_zero.mpr (by exact_mod_cast heq)
  rw [hs m1,hs m2,<-Finset.sum_sub_distrib] at hdiff
  rw [← hdiff]
  refine Finset.sum_congr rfl fun j hj=>?_
  have hj':=Finset.mem_range.mp hj
  simp [hj',sub_mul]
 have hzero:=y3 hr k
  (fun j=>if h:j < k then (m1 ⟨j,h⟩:ℤ)-(m2 ⟨j,h⟩:ℤ) else 0)
  (fun j hj=>by
   simp only [hj,↓reduceDIte]
   have a1:=h1 ⟨j,hj⟩;have a2:=h2 ⟨j,hj⟩
   rw [abs_lt];omega)
  hsum
 ext i
 have hi:=hzero i.val i.isLt
 simp only [i.isLt,↓reduceDIte,Fin.eta] at hi
 omega
theorem y7 {k:ℕ} {R:Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (e:PExpr k) (r b:ℕ) (hcert:certPoly e r b=true) :
    ∀ env:Fin k->R,(∀ i,0<=env i)->0<=evalR env e:=by
  simp only [certPoly,Bool.and_eq_true,decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨hb,hr_deg⟩,hL1⟩,hK⟩:=hcert
  have hr1:1<=r:=by omega
  have hB2:2<=2^b:=by
    calc 2=2^1:=by norm_num
      _<=2^b:=Nat.pow_le_pow_right (by omega) hb
  have hL1':2*y282 e < 2^b:=by
    simpa [Nat.shiftLeft_eq] using hL1
  set K:=y316 (y99 k r b) e with hKdef
  cases hKmatch:K with
  | negSucc _ =>
    simp [y2,hKmatch] at hK
  | ofNat n =>
    simp only [y2,hKmatch,ge_iff_le] at hK
    split_ifs at hK with hge
    have hn_lt:n < (2^b)^(r^k):=by
      rw [← pow_mul,mul_comm b (r^k)]
      simpa [Nat.shiftLeft_eq] using Nat.lt_of_not_le hge
    have hK_land:Nat.land n (Nat.shiftLeft ((Nat.shiftLeft 1 (r^k*b)-1)/(Nat.shiftLeft 1 b-1)) (b-1))=0 :=
      beq_iff_eq.mp hK
    set P:=toMvPoly e
    have hsupp_deg:∀ m ∈ P.support,∀ i,m i < r:=fun m hm i =>
      lt_of_le_of_lt (le_trans (y32 e m hm i) (y9 e i)) hr_deg
    let q:ℕ->ℤ:=fun j=>∑ m ∈ P.support,if mix r m=j then P.coeff m else 0
    have hq_unique:∀ m ∈ P.support,q (mix r m)=P.coeff m:=by
      intro m hm
      dsimp only [q]
      rw [Finset.sum_eq_single m]
      . simp
      . intro m' hm' hne
        rw [if_neg]
        intro heq
        exact hne (y291 hr1 (hsupp_deg m' hm') (hsupp_deg m hm) heq)
      . intro hnot;exact absurd hm hnot
    have hq_abs:∀ j < r^k,|q j| < (2^(b-1):ℤ):=by
      intro j _
      have hpow:2*2^(b-1)=2^b:=by
        conv_rhs=>rw [show b=(b-1)+1 by omega,pow_succ']
      by_cases hex:∃ m ∈ P.support,mix r m=j
      . rcases hex with ⟨m,hm,rfl⟩
        rw [hq_unique m hm]
        have hab:(P.coeff m).natAbs<=y282 e:=y8 e m
        have hlt:(P.coeff m).natAbs < 2^(b-1):=by omega
        rw [← Int.natCast_natAbs]
        exact_mod_cast hlt
      . push Not at hex
        have hq0:q j=0:=Finset.sum_eq_zero fun m hm=>if_neg (hex m hm)
        rw [hq0,abs_zero]
        exact_mod_cast Nat.two_pow_pos (b-1)
    have hK_sum:(n:ℤ)=∑ j ∈ Finset.range (r^k),q j*((2^b:ℕ):ℤ)^j:=by
      have h1:(n:ℤ)=MvPolynomial.eval (y99 k r b) P:=by
        rw [← y21,<-hKdef,hKmatch];rfl
      rw [h1,MvPolynomial.eval_eq']
      have hterm:∀ m ∈ P.support,
          P.coeff m*∏ i:Fin k,(y99 k r b i)^(m i) =
          P.coeff m*((2^b:ℕ):ℤ)^(mix r m):=by
        intro m _
        congr 1
        have hprod:∏ i:Fin k,(y99 k r b i)^(m i) =
            ∏ i:Fin k,((2:ℤ)^(b*r^i.val))^(m i):=by
          refine Finset.prod_congr rfl fun i _=>?_
          simp [y99,Nat.shiftLeft_eq]
        rw [hprod]
        simp only [← pow_mul]
        rw [Finset.prod_pow_eq_pow_sum]
        push_cast
        rw [← pow_mul]
        congr 1
        unfold mix
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _=>by ring
      rw [Finset.sum_congr rfl hterm]
      have hreg:∑ j ∈ Finset.range (r^k),q j*((2^b:ℕ):ℤ)^j =
          ∑ m ∈ P.support,∑ j ∈ Finset.range (r^k),
            if mix r m=j then P.coeff m*((2^b:ℕ):ℤ)^j else 0:=by
        dsimp only [q]
        simp_rw [Finset.sum_mul,ite_mul,zero_mul]
        exact Finset.sum_comm
      rw [hreg]
      refine Finset.sum_congr rfl fun m hm=>?_
      rw [Finset.sum_ite_eq,if_pos (Finset.mem_range.mpr (y307 hr1 m (hsupp_deg m hm)))]
    let rdig:ℕ->ℤ:=fun j=>(((n/(2^b)^j) % (2^b):ℕ):ℤ)
    have hn_digits:(n:ℤ)=∑ j ∈ Finset.range (r^k),rdig j*((2^b:ℕ):ℤ)^j:=by
      have h:=y6 hB2 (r^k) n hn_lt
      dsimp only [rdig]
      exact_mod_cast h.symm
    have hdiff_sum:∑ j ∈ Finset.range (r^k),(q j-rdig j)*((2^b:ℕ):ℤ)^j=0:=by
      simp_rw [sub_mul,Finset.sum_sub_distrib,<-hK_sum,<-hn_digits,sub_self]
    have hdiff_lt:∀ j < r^k,|q j-rdig j| < ((2^b:ℕ):ℤ):=by
      intro j hj
      have h1:|q j| < ((2^(b-1):ℕ):ℤ):=by
        have:=hq_abs j hj;exact_mod_cast this
      have h2:(n/(2^b)^j) % (2^b) < 2^(b-1):=y0 hb hj hK_land
      have hpow:(2:ℤ)*((2^(b-1):ℕ):ℤ)=((2^b:ℕ):ℤ):=by
        have:2*2^(b-1)=2^b:=by
          conv_rhs=>rw [show b=(b-1)+1 by omega,pow_succ']
        exact_mod_cast this
      have h2z:0<=rdig j∧rdig j < ((2^(b-1):ℕ):ℤ):=by
        dsimp only [rdig];exact ⟨Nat.cast_nonneg _,by exact_mod_cast h2⟩
      rw [abs_lt] at h1 ⊢
      omega
    have hq_eq_r:=y3 (by omega:1<=2^b) (r^k) (fun j=>q j-rdig j) hdiff_lt hdiff_sum
    have hcoeff_nonneg:∀ m ∈ P.support,0<=P.coeff m:=by
      intro m hm
      have hjm:=y307 hr1 m (hsupp_deg m hm)
      have heq:=sub_eq_zero.mp (hq_eq_r (mix r m) hjm)
      rw [hq_unique m hm] at heq
      rw [heq]
      exact Nat.cast_nonneg _
    intro env henv
    rw [y14,MvPolynomial.eval₂_eq']
    refine Finset.sum_nonneg fun m hm=>?_
    refine mul_nonneg ?_ (Finset.prod_nonneg fun i _=>pow_nonneg (henv i) _)
    change 0<=((P.coeff m:ℤ):R)
    exact Int.cast_nonneg (hcoeff_nonneg m hm)
lemma y46 {A B x:ℝ} (hAx:A<=x) (hxB:x<=B)
    (P:ℝ->ℝ) (hP:Continuous P)
    (hpos:∀ t:ℝ,0<=t->0<=P ((A+t*B)/(1+t))) :
    0<=P x:=by
  by_cases hlt:x < B
  . set t:=(x-A)/(B-x)
    have ht:0<=t:=div_nonneg (by linarith) (by linarith)
    have hden:B-x≠0:=by linarith
    have hBA:B-A≠0:=by linarith
    have hx:x=(A+t*B)/(1+t):=by
      dsimp [t];field_simp [hden,hBA];ring
    rw [hx];exact hpos t ht
  . have hxeq:x=B:=le_antisymm hxB (not_lt.mp hlt)
    rw [hxeq]
    have htend:Filter.Tendsto (fun n:ℕ=>(A+(n:ℝ)*B)/(1+(n:ℝ))) Filter.atTop (nhds B):=by
      have heq:(fun n:ℕ=>(A+(n:ℝ)*B)/(1+(n:ℝ))) =
          fun n:ℕ=>B+(A-B)*((1:ℝ)/((n:ℝ)+1)):=by
        ext n;field_simp [show (n:ℝ)+1≠0 by positivity];ring
      rw [heq]
      simpa using (tendsto_const_nhds (x:=B)).add
        ((tendsto_const_nhds (x:=A-B)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    exact ge_of_tendsto (hP.continuousAt.tendsto.comp htend)
      (Filter.Eventually.of_forall fun n=>hpos (n:ℝ) (Nat.cast_nonneg n))
lemma y10 {S x y:ℝ} (hS:0 < S) (hx:0<=x) (hy:0<=y) (hxy:x+y<=S)
    (P:ℝ->ℝ->ℝ) (hP:Continuous (fun p:ℝ × ℝ=>P p.1 p.2))
    (hpos:∀ w1 w2:ℝ,0<=w1->0<=w2 →
      0<=P (w1*S/(1+w1+w2)) (w2*S/(1+w1+w2))) :
    0<=P x y:=by
  by_cases hlt:x+y < S
  . set w1:=x/(S-x-y)
    set w2:=y/(S-x-y)
    have hden:S-x-y≠0:=by linarith
    have hS0:S≠0:=ne_of_gt hS
    have hw1:0<=w1:=div_nonneg hx (by linarith)
    have hw2:0<=w2:=div_nonneg hy (by linarith)
    have hden1:1+w1+w2=S/(S-x-y):=by dsimp [w1,w2];field_simp [hden];ring
    have h1:x=w1*S/(1+w1+w2):=by rw [hden1];dsimp [w1];field_simp [hden,hS0]
    have h2:y=w2*S/(1+w1+w2):=by rw [hden1];dsimp [w2];field_simp [hden,hS0]
    rw [h1,h2];exact hpos w1 w2 hw1 hw2
  . have hsum:x+y=S:=le_antisymm hxy (not_lt.mp hlt)
    have hS0:S≠0:=ne_of_gt hS
    have hstep:∀ n:ℕ,
        (((n:ℝ)*x/S)*S/(1+(n:ℝ)*x/S+(n:ℝ)*y/S),
         ((n:ℝ)*y/S)*S/(1+(n:ℝ)*x/S+(n:ℝ)*y/S)) =
        (x-x*((1:ℝ)/((n:ℝ)+1)),y-y*((1:ℝ)/((n:ℝ)+1))):=by
      intro n
      have hden:1+(n:ℝ)*x/S+(n:ℝ)*y/S=(n:ℝ)+1:=by
        field_simp [hS0];nlinarith [hsum]
      rw [hden]
      ext <;> (field_simp [hS0,show (n:ℝ)+1≠0 by positivity];ring)
    have htend:Filter.Tendsto
        (fun n:ℕ=>(((n:ℝ)*x/S)*S/(1+(n:ℝ)*x/S+(n:ℝ)*y/S),
                       ((n:ℝ)*y/S)*S/(1+(n:ℝ)*x/S+(n:ℝ)*y/S)))
        Filter.atTop (nhds (x,y)):=by
      simp_rw [hstep]
      rw [nhds_prod_eq]
      refine Filter.Tendsto.prodMk ?_ ?_
      . simpa using (tendsto_const_nhds (x:=x)).sub
          ((tendsto_const_nhds (x:=x)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
      . simpa using (tendsto_const_nhds (x:=y)).sub
          ((tendsto_const_nhds (x:=y)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    exact ge_of_tendsto (hP.continuousAt.tendsto.comp htend)
      (Filter.Eventually.of_forall fun n =>
        hpos ((n:ℝ)*x/S) ((n:ℝ)*y/S) (by positivity) (by positivity))
end PExpr
end OMA.P_arxiv_2405_01166.Kronecker
namespace OMA.P_arxiv_2405_01166.H2Poly
alias nCS:=Nat.cast_sub
alias nCN:=Nat.cast_nonneg
alias rCN:=Rat.cast_natCast
alias rCA:=Rat.cast_add
alias rCS:=Rat.cast_sub
alias rCM:=Rat.cast_mul
alias rCD:=Rat.cast_div
alias rCP:=Rat.cast_pow
alias rCMx:=Rat.cast_max
alias rCMn:=Rat.cast_min
alias rCO:=Rat.cast_ofNat
alias rCZ:=Rat.cast_zero
alias rC1:=Rat.cast_one
alias bFT:=Bool.false_eq_true
alias cA:=Continuous.add
alias cS:=Continuous.sub
alias cM:=Continuous.mul
open OMA.P_arxiv_2405_01166.Kronecker
open OMA.P_arxiv_2405_01166.Kronecker.PExpr
def y308 {k:ℕ} (W L g d:PExpr k) (leH:Bool):PExpr k :=
 if leH then (3*g*sq d+cb d+W*sq d)*(L+2*W)+6*W*(g-d-W)*d*(L-d)
 else (3*g*sq d+cb d+W*sq (L-d)-cb (2*d-L))*(L+2*W)+6*W*(g-d-W)*d*(L-d)
def y285 {k:ℕ} (W L g d:PExpr k) (leH:Bool):PExpr k :=
 if leH then L*(3*g*sq d+cb d+W*sq d)+3*W*(g-d-W)*d*(L-d)
 else L*(3*g*sq d+cb d+W*sq (L-d)-cb (2*d-L))+3*W*(g-d-W)*d*(L-d)
def y281 {k:ℕ} (W L g d:PExpr k) (leH:Bool):PExpr k :=
 if leH then 2*L*(3*g*sq d+cb d+W*sq d)-(g-d-W)*cb (L-2*d)
 else 2*L*(3*g*sq d+cb d+W*sq (L-d)-cb (2*d-L))-(g-d-W)*cb (2*d-L)
def y257 {k:ℕ} (W L g d:PExpr k):PExpr k :=
 L*(2*(3*g*sq d+cb d)-cb (2*d-L))+6*W*(g+L-d)*d*(L-d)
def y233 {k:ℕ} (W L g d:PExpr k):PExpr k :=
 L*(3*g*sq d+cb d)+3*W*(g+d)*d*(L-d)
def y318 {k:ℕ} (L g d:PExpr k):PExpr k:=6*g*d+3*(d-g)*L-2*sq L
def y314 {k:ℕ} (L g d:PExpr k):PExpr k:=6*g*d+3*(d-g)*L-3*sq L
def y287 {k:ℕ} (W R al be ga h:PExpr k):PExpr k :=
 let M:=6*W+3*al+2*be+ga+2*R
 let g:=5*W+3*al+2*be+ga+R
 let a:=4*W+2*al+2*be+ga+R
 let b:=4*W+2*al+be+ga+R
 let c:=4*W+2*al+be+R
 let da:=M-a;let db:=M-b;let dc:=M-c;let L:=M-h
 let B0:=sq a+sq b+sq c-sq g-W*M-sq W
 let rhs:=(M*(g-W)+g*(h-W))*B0-W*M*(h-W)*(g-h)
 M*(g-W)*(y314 L g da+y314 L g db+y314 L g dc)-3*rhs
def y298 {k:ℕ} (W R al be ga h:PExpr k):PExpr k :=
 let M:=6*W+3*al+2*be+ga+2*R
 let g:=5*W+3*al+2*be+ga+R
 let a:=4*W+2*al+2*be+ga+R
 let b:=4*W+2*al+be+ga+R
 let c:=4*W+2*al+be+R
 let da:=M-a;let db:=M-b;let dc:=M-c;let L:=M-h
 let B0:=sq a+sq b+sq c-sq g-W*M-sq W
 let rhs:=(M*(g-W)+g*(h-W))*B0-W*M*(h-W)*(g-h)
 M*(g-W)*(y308 W L g da true+y308 W L g db true+y308 W L g dc true)-3*L*(L+2*W)*rhs
def y259 {k:ℕ} (daLe:Bool) (W R al be ga h:PExpr k):PExpr k :=
 let M:=6*W+3*al+2*be+ga+2*R
 let g:=5*W+3*al+2*be+ga+R
 let a:=4*W+2*al+2*be+ga+R
 let b:=4*W+2*al+be+ga+R
 let c:=4*W+2*al+be+R
 let da:=M-a;let db:=M-b;let dc:=M-c;let L:=M-h
 let B0:=sq a+sq b+sq c-sq g-W*M-sq W
 let rhs:=(M*(g-W)+g*(h-W))*B0-W*M*(h-W)*(g-h)
 M*(g-W)*(y285 W L g da daLe+sq L*(y314 L g db+y314 L g dc))-3*sq L*rhs
def y283 {k:ℕ} (daLe dbLe yL2:Bool) (W R al be ga h:PExpr k):PExpr k :=
 let M:=6*W+3*al+2*be+ga+2*R
 let g:=5*W+3*al+2*be+ga+R
 let a:=4*W+2*al+2*be+ga+R
 let b:=4*W+2*al+be+ga+R
 let c:=4*W+2*al+be+R
 let da:=M-a;let db:=M-b;let dc:=M-c;let L:=M-h
 let B0:=sq a+sq b+sq c-sq g-W*M-sq W
 let rhs:=(M*(g-W)+g*(h-W))*B0-W*M*(h-W)*(g-h)
 let core:=y281 W L g da daLe+y281 W L g db dbLe+2*sq L*y318 L g dc
 let core2:=if yL2 then core+cb L*(2*g-da-db-2*W-2*L) else core
 M*(g-W)*core2-6*sq L*rhs
def y325 {k:ℕ} (daLe dbLe:Bool) (W R al be ga h:PExpr k):PExpr k :=
 let M:=6*W+3*al+2*be+ga+2*R
 let g:=5*W+3*al+2*be+ga+R
 let a:=4*W+2*al+2*be+ga+R
 let b:=4*W+2*al+be+ga+R
 let c:=4*W+2*al+be+R
 let da:=M-a;let db:=M-b;let dc:=M-c;let L:=M-h
 let B0:=sq a+sq b+sq c-sq g-W*M-sq W
 let rhs:=(M*(g-W)+g*(h-W))*B0-W*M*(h-W)*(g-h)
 M*(g-W)*(y285 W L g da daLe+y285 W L g db dbLe+y285 W L g dc false)-3*sq L*rhs
def y311 {k:ℕ} (daLe dbLe:Bool) (W R al be ga h:PExpr k):PExpr k :=
 let M:=6*W+3*al+2*be+ga+2*R
 let g:=5*W+3*al+2*be+ga+R
 let a:=4*W+2*al+2*be+ga+R
 let b:=4*W+2*al+be+ga+R
 let c:=4*W+2*al+be+R
 let da:=M-a;let db:=M-b;let dc:=M-c;let L:=M-h
 let B0:=sq a+sq b+sq c-sq g-W*M-sq W
 let rhs:=(M*(g-W)+g*(h-W))*B0-W*M*(h-W)*(g-h)
 let sK:=2*g-da-db-L-2*W
 let PcB:=M*(g-W)*(y285 W L g da daLe+y285 W L g db dbLe+y233 W L g dc)-3*sq L*rhs
 let PcK:=M*(g-W)*(y281 W L g da daLe+y281 W L g db dbLe+y257 W L g dc)-6*sq L*rhs
 sK*PcB+L*PcK
def y255 {k:ℕ} (daLe dbLe:Bool) (W R al be ga h:PExpr k):PExpr k :=
 let M:=6*W+3*al+2*be+ga+2*R
 let g:=5*W+3*al+2*be+ga+R
 let a:=4*W+2*al+2*be+ga+R
 let b:=4*W+2*al+be+ga+R
 let c:=4*W+2*al+be+R
 let da:=M-a;let db:=M-b;let dc:=M-c;let L:=M-h
 let B0:=sq a+sq b+sq c-sq g-W*M-sq W
 let rhs:=(M*(g-W)+g*(h-W))*B0-W*M*(h-W)*(g-h)
 let sK:=2*g-da-db-L-2*W
 let ex:=2*dc-L
 M*(g-W)*(y281 W L g da daLe+y281 W L g db dbLe
 +L*(2*(3*g*sq dc+cb dc)-cb ex)
 +6*W*(g+L-dc)*dc*(L-dc)
 +sK*(6*W*dc*(L-dc)+cb ex))-6*sq L*rhs
def y76 {k:ℕ} (W L w h d ur:PExpr k) (upos cerr:Bool):PExpr k :=
 let cU:=w+ur-2*W-2*h
 if !upos then cU*(3*sq d*(L+2*W)+6*W*d*(L-d))
 else
  let uu:=ur-h
  let base:=(3*cU*sq d-2*cb uu+3*W*sq uu)*(L+2*W)+6*sq W*uu*(L-uu)+6*W*(cU-2*uu)*d*(L-d)
  if cerr then base-sq (uu-(L-d))*(3*L-4*(L-d)-2*uu)*(L+2*W) else base
def y264 {k:ℕ} (pa pb pc cerr:Bool) (W R al be ga h:PExpr k):PExpr k :=
 let M:=6*W+3*al+2*be+ga+2*R
 let g:=5*W+3*al+2*be+ga+R
 let a:=4*W+2*al+2*be+ga+R
 let b:=4*W+2*al+be+ga+R
 let c:=4*W+2*al+be+R
 let da:=M-a;let db:=M-b;let dc:=M-c;let L:=M-h
 let B0:=sq a+sq b+sq c-sq g-W*M-sq W
 let rhs:=(M*(g-W)+g*(h-W))*B0-W*M*(h-W)*(g-h)
 let w:=2*g+2*W-M
 let ua:=2*W+al;let ub:=2*W+al+be;let uc:=2*W+al+be+ga
 let W6:=6*L*(L+2*W)*(R+h)*(R+h+W)
 +y76 W L w h da ua pa false
 +y76 W L w h db ub pb false
 +y76 W L w h dc uc pc cerr
 M*(g-W)*W6-3*L*(L+2*W)*rhs
abbrev v0 {k:ℕ} [NeZero k]:PExpr k:=var ⟨0,Nat.pos_of_ne_zero (NeZero.ne k)⟩
abbrev x50:PExpr 5:=var 0
abbrev x51:PExpr 5:=var 1
abbrev x52:PExpr 5:=var 2
abbrev x53:PExpr 5:=var 3
abbrev x54:PExpr 5:=var 4
abbrev x40:PExpr 4:=var 0
abbrev x41:PExpr 4:=var 1
abbrev x42:PExpr 4:=var 2
abbrev x43:PExpr 4:=var 3
def y279:PExpr 5 :=
 y287 1 x50 (x51+x52) x53 x54 (5+3*x51+2*x52+2*x53+x54+x50)
lemma y244:certPoly y279 5 32=true:=by decide
def y276:PExpr 5 :=
 y298 1 x50 (x51+x53+x54) x52 x51 (2+x53)
lemma y241:certPoly y276 7 40=true:=by decide
def y188:PExpr 5 :=
 let W:=1+x54;let be:=x51+x50+3+x52
 let b1:=5+2*x51+be+x53+x50;let m2da:=2+x51+2*be+x53
 y259 true W (W*x50) (W*x51) (W*be) (W*x53) (b1+x54*m2da)
lemma y122:certPoly y188 7 48=true:=by decide
def y153:PExpr 5 :=
 let W:=1+x54;let be:=x51+x50+3+x52
 let m2da:=2+x51+2*be+x53;let a:=4+2*x51+2*be+x53+x50
 y259 false W (W*x50) (W*x51) (W*be) (W*x53) (m2da+x54*a)
lemma y83:certPoly y153 7 48=true:=by decide
def y135:PExpr 5 :=
 let W1:=1+x54;let W:=(1+x53)*W1;let beN:=1+x54*(x51+x50+3)
 let b1N:=(5+2*x51+x52+x50)*W1+beN;let aN:=(4+2*x51+x52+x50)*W1+2*beN
 y259 false W (W*x50) (W*x51) ((1+x53)*beN) (W*x52) (b1N+x53*aN)
lemma y106:certPoly y135 7 48=true:=by decide
def y184 (yL2:Bool):PExpr 5 :=
 let W:=1+x54;let ga:=x51+x52+x50+3+x53
 let c1:=5+2*x51+x52+x50;let m2db:=2+x51+ga
 y283 true true yL2 W (W*x50) (W*x51) (W*x52) (W*ga) (c1+x54*m2db)
lemma y57 :certPoly (y184 false) 7 48=true:=by decide
lemma y37:certPoly (y184 true)  7 48=true:=by decide
def y140 (yL2:Bool):PExpr 5 :=
 let W2:=1+x54;let W:=(1+x53)*W2
 let beN:=x54*(x51+x50+2);let gaN:=(x51+x50+3+x52)*W2+beN
 let m2dbN:=(2+x51)*W2+gaN;let m2daN:=m2dbN+2*beN
 y283 true false yL2 W (W*x50) (W*x51) ((1+x53)*beN) ((1+x53)*gaN) (m2dbN+x53*m2daN)
lemma y41 :certPoly (y140 false) 7 56=true:=by decide
lemma y29:certPoly (y140 true)  7 56=true:=by decide
def y136 (yL2:Bool):PExpr 5 :=
 let W:=1+x54;let be:=x51+x50+2+x52;let ga:=x51+be+x50+3+x53
 let m2db:=2+x51+ga;let b:=4+2*x51+be+ga+x50
 y283 true false yL2 W (W*x50) (W*x51) (W*be) (W*ga) (m2db+x54*b)
lemma y39 :certPoly (y136 false) 7 56=true:=by decide
lemma y22:certPoly (y136 true)  7 56=true:=by decide
def y120 (yL2:Bool):PExpr 5 :=
 let W3:=1+x54;let W23:=(1+x53)*W3;let W:=(1+x52)*W23
 let beN3:=x54*(x51+x50+2)
 let gaN23:=((x51+x50+3)*W3-beN3)+x53*((x51+x50+3)*W3+beN3)
 let c1N23:=(5+2*x51+x50)*W23+(1+x53)*beN3
 let m2daN23:=(2+x51)*W23+2*(1+x53)*beN3+gaN23
 y283 true false yL2 W (W*x50) (W*x51) ((1+x52)*(1+x53)*beN3) ((1+x52)*gaN23) (c1N23+x52*m2daN23)
lemma y33 :certPoly (y120 false) 7 64=true:=by decide
lemma y27:certPoly (y120 true)  7 64=true:=by decide
def y121 (yL2:Bool):PExpr 5 :=
 let W2:=1+x54;let W:=(1+x53)*W2;let be:=x51+x50+2+x52
 let gaN:=1+x54*(x51+be+x50+3)
 let c1N:=(5+2*x51+be+x50)*W2;let bN:=(4+2*x51+be+x50)*W2+gaN
 y283 true false yL2 W (W*x50) (W*x51) (W*be) ((1+x53)*gaN) (c1N+x53*bN)
lemma y31 :certPoly (y121 false) 7 56=true:=by decide
lemma y26:certPoly (y121 true)  7 56=true:=by decide
def y129 (yL2:Bool):PExpr 5 :=
 let W2:=1+x54;let W:=(1+x53)*W2;let beN:=x54*(x51+x50+2)
 let gaN:=(x51+x50+3+x52)*W2-beN
 let m2daN:=(2+x51)*W2+2*beN+gaN;let bN:=(4+2*x51+x50)*W2+beN+gaN
 y283 false false yL2 W (W*x50) (W*x51) ((1+x53)*beN) ((1+x53)*gaN) (m2daN+x53*bN)
lemma y36 :certPoly (y129 false) 7 56=true:=by decide
lemma y25:certPoly (y129 true)  7 56=true:=by decide
def y149 (yL2:Bool):PExpr 5 :=
 let W3:=1+x54;let W23:=(1+x53)*W3;let W:=(1+x52)*W23
 let beN3:=x54*(x51+x50+2)
 let gaN23:=W3+x53*((x51+x50+3)*W3-beN3)
 let c1N23:=(5+2*x51+x50)*W23+(1+x53)*beN3
 let bN23:=(4+2*x51+x50)*W23+(1+x53)*beN3+gaN23
 y283 false false yL2 W (W*x50) (W*x51) ((1+x52)*(1+x53)*beN3) ((1+x52)*gaN23) (c1N23+x52*bN23)
lemma y38 :certPoly (y149 false) 7 64=true:=by decide
lemma y23:certPoly (y149 true)  7 64=true:=by decide
def y330:PExpr 5 :=
 let W:=1+x54;let ga:=2*x50+2*x51+3*x52+7+x53
 y311 true true W (W*x50) (W*x51) (W*x52) (W*ga) (2+x54*(4+2*x51+x52+x50))
lemma y326:certPoly y330 8 56=true:=by decide
def y271:PExpr 5 :=
 let ga:=3+2*x50+2*x51+2*x52+2*x53
 y325 true true 4 (7+6*x50+6*x51+11*ga+10*x52+4*x54) (4*x50) (4*x51) (4*ga) (2*(7+4*x50+2*x51+ga+2*x52))
lemma y251:certPoly y271 7 64=true:=by decide
def y242:PExpr 5 :=
 let ga:=3+2*x50+2*x51+2*x52;let be:=x52+x53
 y325 true false 4 (7+6*x50+6*be+11*ga+10*x51+4*x54) (4*x50) (4*be) (4*ga) (2*(7+4*x50+2*be+ga+2*x51))
lemma y212:certPoly y242 7 64=true:=by decide
def y237:PExpr 5 :=
 let W1:=1+x54;let W:=4*W1;let S:=3+2*x50+2*x51
 let ga1:=x54*S;let be2:=S+2*W1*x52
 let h4:=2*W1*(7+4*x50+2*x51)+2*be2+2*ga1
 let R4:=W1*(7+6*x50+10*x51+4*x53)+3*be2+11*ga1
 y325 true false W R4 (W*x50) (2*be2) (4*ga1) h4
lemma y195:certPoly y237 7 64=true:=by decide
def y300:PExpr 5 :=
 let W1:=1+x53+x54;let W:=4*W1;let S:=3+2*x50+2*x51
 let be2:=x53*S;let ga1:=x54*S
 let h4:=2*W1*(7+4*x50+2*x51)+2*be2+2*ga1
 let R4:=W1*(7+6*x50+10*x51+4*x52)+3*be2+11*ga1
 y325 false false W R4 (W*x50) (2*be2) (4*ga1) h4
lemma y262:certPoly y300 7 64=true:=by decide
def y306 {k:ℕ} (daLe dbLe:Bool) (W0 al0 be0 ga0 t10 vv:PExpr k):PExpr k :=
 let W:=4*(1+vv)*W0
 let R_:=(3*W0+6*al0+4*be0+3*ga0+2*t10)+vv*(7*W0+6*al0+6*be0+11*ga0+10*t10)
 let h_:=2*(1+vv)*(7*W0+4*al0+2*be0+ga0+2*t10)
 y255 daLe dbLe W R_ (4*(1+vv)*al0) (4*(1+vv)*be0) (4*(1+vv)*ga0) h_
def y296:PExpr 5 :=
 let W:=2*(1+x54)
 let R_:=(4+6*x50+4*x51+2*x52+2*x53)+x54*(16+18*x50+13*x51+8*x52+5*x53)
 let h_:=W*(6+5*x50+3*x51+x52+x53)
 y255 false false W R_ (W*x50) (W*x51) (W*x52) h_
lemma y239:certPoly y296 7 64=true:=by decide
def y249:PExpr 5:=y306 true true 1 x50 x51 (3+2*x50+2*x51+2*x52+2*x53) x52 x54
lemma y192:certPoly y249 7 72=true:=by decide
def y228:PExpr 5:=y306 true false 1 x50 (x52+x53) (3+2*x50+2*x51+2*x52) x51 x54
lemma y155:certPoly y228 7 72=true:=by decide
def y200:PExpr 5 :=
 let W0:=2*(1+x54);let S:=3+2*x50+2*x51
 y306 true false W0 (W0*x50) (S+W0*x52) (2*x54*S) (W0*x51) x53
lemma y187:certPoly y200 7 80=true:=by decide
def y163:PExpr 5 :=
 let W0:=2*(1+x54)
 y306 false false W0 (W0*x50) ((1+x54)*(3+2*x50+2*x51)) (W0*x52) ((2*x51+x52)+x54*(11+10*x50+4*x51+x52)) x53
lemma y123:certPoly y163 7 80=true:=by decide
def y180:PExpr 5 :=
 let W3:=2*(1+x54);let W0:=(1+x53)*W3
 let S:=3+2*x50;let be3:=x54*S;let ga3:=2*S+2*W3*x51
 let t1hi3:=(1+x54)*(5+6*x50)+2*be3+S+2*(1+x54)*x51
 y306 false false W0 (W0*x50) ((1+x53)*be3) ((1+x53)*ga3) (W3*x51+x53*t1hi3) x52
lemma y152:certPoly y180 7 88=true:=by decide
def y211:PExpr 5 :=
 let W3:=2*(1+x53+x54);let W0:=(1+x52)*W3
 let S:=3+2*x50;let be3:=x53*S;let ga3:=2*x54*S
 let t1hi3:=(1+x53+x54)*(5+6*x50)+(2*x53+x54)*S
 y306 false false W0 (W0*x50) ((1+x52)*be3) ((1+x52)*ga3) (x52*t1hi3) x51
lemma y156:certPoly y211 7 88=true:=by decide
def y309 {k:ℕ} (daLe dbLe:Bool) (W0 al0 be0 t10 vv:PExpr k):PExpr k :=
 let W:=2*(1+vv)*W0
 let R_:=2*t10+vv*(2*W0+3*al0+2*be0+t10)
 let h_:=2*(1+vv)*(4*W0+2*al0+be0+t10)
 y311 daLe dbLe W R_ (2*(1+vv)*al0) (2*(1+vv)*be0) 0 h_
def y172:PExpr 4:=y309 true false 1 x40 (2+x40+x41+x42) x41 x43
lemma y154:certPoly y172 8 64=true:=by decide
def y130:PExpr 4 :=
 let W2:=1+x42;let W0:=(1+x43)*W2;let be2:=x42*(2+x40);let t1max2:=(2+3*x40)*W2+2*be2
 y309 false false W0 (W0*x40) ((1+x43)*be2) (x43*t1max2) x41
lemma y96:certPoly y130 8 80=true:=by decide
def y112:PExpr 4 :=
 let W0:=1+x43;let be:=2+x40+x41
 y309 false false W0 (W0*x40) (W0*be) (x41+x43*(2+3*x40+2*be)) x42
lemma y94:certPoly y112 8 72=true:=by decide
def y303 {k:ℕ} (daLe dbLe:Bool) (W0 al0 be0 gp0 t10 vv:PExpr k):PExpr k :=
 let W:=4*(1+vv)*W0
 let R_:=(2*gp0+4*t10)+vv*(6*W0+6*al0+4*be0+3*gp0+2*t10)
 let h_:=2*(1+vv)*(8*W0+4*al0+2*be0+gp0+2*t10)
 let ga_:=4*(1+vv)*(W0+gp0)
 y311 daLe dbLe W R_ (4*(1+vv)*al0) (4*(1+vv)*be0) ga_ h_
def y174:PExpr 5:=y303 true true 1 x50 x51 (2+2*x50+2*x51+2*x52+2*x53) x52 x54
lemma y115:certPoly y174 8 72=true:=by decide
def y150:PExpr 5:=y303 true false 1 x50 (x52+x53) (2+2*x50+2*x51+2*x52) x51 x54
lemma y97:certPoly y150 8 72=true:=by decide
def y133:PExpr 5 :=
 let W0:=1+x54;let S:=1+x50+x51
 y303 true false W0 (W0*x50) (S+W0*x52) (2*x54*S) (W0*x51) x53
lemma y88:certPoly y133 8 80=true:=by decide
def y142:PExpr 5 :=
 let W3:=1+x53+x54;let W0:=(1+x52)*W3;let S:=1+x50
 let be3:=x53*S;let gp3:=2*x54*S;let t1max3:=(3+3*x50)*W3+(2*x53+x54)*S
 y303 false false W0 (W0*x50) ((1+x52)*be3) ((1+x52)*gp3) (x52*t1max3) x51
lemma y93:certPoly y142 8 88=true:=by decide
def y71:PExpr 5 :=
 let W0:=2*(1+x54);let be:=1+x50+x51
 y303 false false W0 (W0*x50) (W0*be) (W0*x52) ((2*x51+x52)+x54*(6+6*x50+4*be+x52)) x53
lemma y56:certPoly y71 8 88=true:=by decide
def y92:PExpr 5 :=
 let W3:=1+x54;let W0:=(1+x53)*W3;let S:=1+x50
 let be3:=x54*S;let gp3:=2*S+2*W3*x51
 let t1hi3:=(3+3*x50)*W3+2*be3+S+W3*x51
 y303 false false W0 (W0*x50) ((1+x53)*be3) ((1+x53)*gp3) (W3*x51+x53*t1hi3) x52
lemma y48:certPoly y92 8 88=true:=by decide
def y329 {k:ℕ} (pa pb pc cerr:Bool) (R0 al0 be0 gaLo gaHi vg vh hScale:PExpr k)
  (hLo hHi:PExpr k->PExpr k->PExpr k):PExpr k :=
 let Wg:=1+vg;let gag:=gaLo+vg*gaHi;let W:=hScale*(1+vh)*Wg
 y264 pa pb pc cerr W (W*R0) (W*al0) (W*be0) (hScale*(1+vh)*gag) (hLo Wg gag+vh*hHi Wg gag)
def y294:PExpr 5 :=
 let al:=x50+x51
 y329 false false false false x50 al x52 (2+2*x50) (2+al+x50) x53 x54 1
  (fun Wg gag=>(2+al+x52)*Wg+gag) (fun Wg _=>(4+2*al+x52+x50)*Wg)
lemma y252:certPoly y294 7 48=true:=by decide
def y263:PExpr 5 :=
 let al:=x50+x51
 y329 false false false false x50 al x52 0 (2+2*x50) x53 x54 2
  (fun Wg gag=>2*((2+al+x52)*Wg+gag)) (fun Wg gag=>(6+4*al+2*x52)*Wg+gag)
lemma y191:certPoly y263 7 56=true:=by decide
def y270:PExpr 5 :=
 let R:=x50+x51
 y329 false false false false R x50 x52 0 (2+2*x50) x53 x54 2
  (fun Wg gag=>2*((2+x50+x52)*Wg+gag)) (fun Wg gag=>(6+4*x50+2*x52)*Wg+gag)
lemma y207:certPoly y270 7 56=true:=by decide
def y250:PExpr 5 :=
 let al:=x50+x51
 y329 false false true false x50 al x52 1 (2+al+x50) x53 x54 1
  (fun Wg _=>(2+al+x52)*Wg) (fun Wg gag=>(2+al+x52)*Wg+gag)
lemma y222:certPoly y250 7 48=true:=by decide
def y265:PExpr 5 :=
 let R:=x50+x51
 y329 false false true false R x50 x52 1 (2+2*x50) x53 x54 1
  (fun Wg _=>(2+x50+x52)*Wg) (fun Wg gag=>(2+x50+x52)*Wg+gag)
lemma y214:certPoly y265 7 48=true:=by decide
def y293:PExpr 5 :=
 let R:=x50+x51
 y329 false false true false R x50 x52 (2+2*x50) (2+x50+R) x53 x54 2
  (fun Wg _=>2*(2+x50+x52)*Wg) (fun Wg gag=>(6+4*x50+2*x52)*Wg+gag)
lemma y232:certPoly y293 7 56=true:=by decide
def y277:PExpr 5 :=
 let R:=x50+x51
 y329 false false true true R x50 x52 (2+x50+R) (2+2*R) x53 x54 2
  (fun Wg _=>2*(2+x50+x52)*Wg) (fun Wg gag=>(6+4*x50+2*x52)*Wg+gag)
lemma y236:certPoly y277 7 56=true:=by decide
def y267:PExpr 5 :=
 let al:=x50+x51
 y329 false false true true x50 al x52 (2+al+x50) (2*x50+2*al+3*x52+6) x53 x54 1
  (fun Wg _=>(2+al+x52)*Wg) (fun Wg _=>(4+2*al+x52+x50)*Wg)
lemma y199:certPoly y267 7 56=true:=by decide
def y269:PExpr 5 :=
 let R:=x50+x51
 y329 false false true true R x50 x52 (2+2*R) (2*R+2*x50+3*x52+6) x53 x54 1
  (fun Wg _=>(2+x50+x52)*Wg) (fun Wg _=>(4+2*x50+x52+R)*Wg)
lemma y225:certPoly y269 7 56=true:=by decide
def y284:PExpr 4 :=
 let W:=1+x43;let be:=1+x42
 y264 false true true false W (W*x40) (W*x41) (W*be) 0 ((3+x41)+x43*(2+x41+be))
lemma y268:certPoly y284 7 40=true:=by decide
def y295:PExpr 5 :=
 y329 false true true false x50 x51 x52 1 (2+x51+x50) x53 x54 1
  (fun Wg _=>(2+x51)*Wg) (fun Wg _=>(2+x51+x52)*Wg)
lemma y245:certPoly y295 7 48=true:=by decide
def y292:PExpr 5 :=
 y329 false true true true x50 x51 x52 (2+x51+x50) (2*x50+2*x51+3*x52+6) x53 x54 1
  (fun Wg _=>(2+x51)*Wg) (fun Wg _=>(2+x51+x52)*Wg)
lemma y247:certPoly y292 7 56=true:=by decide
def y272:PExpr 5 :=
 y329 true true true false x50 x51 x52 1 (1+x51) x53 x54 1
  (fun Wg gag=>(3+x51)*Wg-gag) (fun Wg _=>(2+x51)*Wg)
lemma y235:certPoly y272 7 48=true:=by decide
def y301:PExpr 5 :=
 y329 true true true false x50 x51 x52 (1+x51) (2+x51+x50) x53 x54 1
  (fun Wg _=>2*Wg) (fun Wg _=>(2+x51)*Wg)
lemma y240:certPoly y301 7 48=true:=by decide
def y297:PExpr 5 :=
 y329 true true true true x50 x51 x52 (2+x51+x50) (2*x50+2*x51+3*x52+6) x53 x54 1
  (fun Wg _=>2*Wg) (fun Wg _=>(2+x51)*Wg)
lemma y238:certPoly y297 7 56=true:=by decide
end OMA.P_arxiv_2405_01166.H2Poly
namespace OMA.P_arxiv_2405_01166.H2Poly
open OMA.P_arxiv_2405_01166.Kronecker
open OMA.P_arxiv_2405_01166.Kronecker.PExpr
@[simp] private lemma evalR_const {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) (c:ℤ) :
  evalR env (.const c)=(c:R):=rfl
@[simp] private lemma evalR_var {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) (i:Fin k) :
  evalR env (.var i)=env i:=rfl
@[simp] private lemma evalR_0 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (0:PExpr k)=0:=by change ((0:ℤ):R)=0;simp
@[simp] private lemma evalR_1 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (1:PExpr k)=1:=by change ((1:ℤ):R)=1;simp
@[simp] private lemma evalR_2 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (2:PExpr k)=2:=by change ((2:ℤ):R)=2;norm_num
@[simp] private lemma evalR_3 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (3:PExpr k)=3:=by change ((3:ℤ):R)=3;norm_num
@[simp] private lemma evalR_4 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (4:PExpr k)=4:=by change ((4:ℤ):R)=4;norm_num
@[simp] private lemma evalR_5 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (5:PExpr k)=5:=by change ((5:ℤ):R)=5;norm_num
@[simp] private lemma evalR_6 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (6:PExpr k)=6:=by change ((6:ℤ):R)=6;norm_num
@[simp] private lemma evalR_7 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (7:PExpr k)=7:=by change ((7:ℤ):R)=7;norm_num
@[simp] private lemma evalR_8 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (8:PExpr k)=8:=by change ((8:ℤ):R)=8;norm_num
@[simp] private lemma evalR_10 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (10:PExpr k)=10:=by change ((10:ℤ):R)=10;norm_num
@[simp] private lemma evalR_11 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (11:PExpr k)=11:=by change ((11:ℤ):R)=11;norm_num
@[simp] private lemma evalR_13 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (13:PExpr k)=13:=by change ((13:ℤ):R)=13;norm_num
@[simp] private lemma evalR_16 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (16:PExpr k)=16:=by change ((16:ℤ):R)=16;norm_num
@[simp] private lemma evalR_18 {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) :
  evalR env (18:PExpr k)=18:=by change ((18:ℤ):R)=18;norm_num
@[simp] private lemma evalR_add {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) (a b:PExpr k) :
  evalR env (a+b)=evalR env a+evalR env b:=rfl
@[simp] private lemma evalR_sub {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) (a b:PExpr k) :
  evalR env (a-b)=evalR env a-evalR env b:=rfl
@[simp] private lemma evalR_mul {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) (a b:PExpr k) :
  evalR env (a*b)=evalR env a*evalR env b:=rfl
@[simp] private lemma evalR_neg {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) (a:PExpr k) :
  evalR env (-a)=-evalR env a:=by
 change ((0:ℤ):R)-evalR env a=-evalR env a;simp
@[simp] private lemma evalR_sq {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) (a:PExpr k) :
  evalR env a.sq=evalR env a*evalR env a:=rfl
@[simp] private lemma evalR_cb {k:ℕ} {R:Type*} [CommRing R] (env:Fin k->R) (a:PExpr k) :
  evalR env a.cb=evalR env a*evalR env a*evalR env a:=rfl
def rsq (x:ℝ):ℝ:=x*x
def rcb (x:ℝ):ℝ:=x*x*x
def y304 (W L g d:ℝ) (leH:Bool):ℝ :=
 if leH then (3*g*rsq d+rcb d+W*rsq d)*(L+2*W)+6*W*(g-d-W)*d*(L-d)
 else (3*g*rsq d+rcb d+W*rsq (L-d)-rcb (2*d-L))*(L+2*W)+6*W*(g-d-W)*d*(L-d)
def y280 (W L g d:ℝ) (leH:Bool):ℝ :=
 if leH then L*(3*g*rsq d+rcb d+W*rsq d)+3*W*(g-d-W)*d*(L-d)
 else L*(3*g*rsq d+rcb d+W*rsq (L-d)-rcb (2*d-L))+3*W*(g-d-W)*d*(L-d)
def y286 (W L g d:ℝ) (leH:Bool):ℝ :=
 if leH then 2*L*(3*g*rsq d+rcb d+W*rsq d)-(g-d-W)*rcb (L-2*d)
 else 2*L*(3*g*rsq d+rcb d+W*rsq (L-d)-rcb (2*d-L))-(g-d-W)*rcb (2*d-L)
def y234 (W L g d:ℝ):ℝ :=
 L*(2*(3*g*rsq d+rcb d)-rcb (2*d-L))+6*W*(g+L-d)*d*(L-d)
def y230 (W L g d:ℝ):ℝ :=
 L*(3*g*rsq d+rcb d)+3*W*(g+d)*d*(L-d)
def y317 (L g d:ℝ):ℝ:=6*g*d+3*(d-g)*L-2*rsq L
def y310 (L g d:ℝ):ℝ:=6*g*d+3*(d-g)*L-3*rsq L
def y102 (W L w h d ur:ℝ) (upos cerr:Bool):ℝ :=
 let cU:=w+ur-2*W-2*h
 if !upos then cU*(3*rsq d*(L+2*W)+6*W*d*(L-d))
 else
  let uu:=ur-h
  let base:=(3*cU*rsq d-2*rcb uu+3*W*rsq uu)*(L+2*W)+6*rsq W*uu*(L-uu)+6*W*(cU-2*uu)*d*(L-d)
  if cerr then base-rsq (uu-(L-d))*(3*L-4*(L-d)-2*uu)*(L+2*W) else base
def hB0 (W M g a b c:ℝ):ℝ:=rsq a+rsq b+rsq c-rsq g-W*M-rsq W
def y331 (W M g a b c h:ℝ):ℝ :=
 (M*(g-W)+g*(h-W))*hB0 W M g a b c-W*M*(h-W)*(g-h)
def y114 (W M g a b c h:ℝ):ℝ :=
 M*(g-W)*(y310 (M-h) g (M-a)+y310 (M-h) g (M-b)+y310 (M-h) g (M-c))-3*y331 W M g a b c h
def y128 (W M g a b c h:ℝ):ℝ :=
 let L:=M-h
 M*(g-W)*(y304 W L g (M-a) true+y304 W L g (M-b) true+y304 W L g (M-c) true)-3*L*(L+2*W)*y331 W M g a b c h
def y80 (daLe:Bool) (W M g a b c h:ℝ):ℝ :=
 let L:=M-h
 M*(g-W)*(y280 W L g (M-a) daLe+rsq L*(y310 L g (M-b)+y310 L g (M-c)))-3*rsq L*y331 W M g a b c h
def y137 (daLe dbLe yL2:Bool) (W M g a b c h:ℝ):ℝ :=
 let L:=M-h
 let core:=y286 W L g (M-a) daLe+y286 W L g (M-b) dbLe+2*rsq L*y317 L g (M-c)
 let core2:=if yL2 then core+rcb L*(2*g-(M-a)-(M-b)-2*W-2*L) else core
 M*(g-W)*core2-6*rsq L*y331 W M g a b c h
def y216 (daLe dbLe:Bool) (W M g a b c h:ℝ):ℝ :=
 let L:=M-h
 M*(g-W)*(y280 W L g (M-a) daLe+y280 W L g (M-b) dbLe+y280 W L g (M-c) false)-3*rsq L*y331 W M g a b c h
def y183 (daLe dbLe:Bool) (W M g a b c h:ℝ):ℝ :=
 let L:=M-h;let da:=M-a;let db:=M-b;let dc:=M-c
 let sK:=2*g-da-db-L-2*W
 let PcB:=M*(g-W)*(y280 W L g da daLe+y280 W L g db dbLe+y230 W L g dc)-3*rsq L*y331 W M g a b c h
 let PcK:=M*(g-W)*(y286 W L g da daLe+y286 W L g db dbLe+y234 W L g dc)-6*rsq L*y331 W M g a b c h
 sK*PcB+L*PcK
def y81 (daLe dbLe:Bool) (W M g a b c h:ℝ):ℝ :=
 let L:=M-h;let da:=M-a;let db:=M-b;let dc:=M-c
 let sK:=2*g-da-db-L-2*W
 let ex:=2*dc-L
 M*(g-W)*(y286 W L g da daLe+y286 W L g db dbLe
 +L*(2*(3*g*rsq dc+rcb dc)-rcb ex)
 +6*W*(g+L-dc)*dc*(L-dc)
 +sK*(6*W*dc*(L-dc)+rcb ex))-6*rsq L*y331 W M g a b c h
def y84 (pa pb pc cerr:Bool) (W M g a b c h R ua ub uc:ℝ):ℝ :=
 let L:=M-h;let w:=2*g+2*W-M
 let W6:=6*L*(L+2*W)*(R+h)*(R+h+W)
 +y102 W L w h (M-a) ua pa false
 +y102 W L w h (M-b) ub pb false
 +y102 W L w h (M-c) uc pc cerr
 M*(g-W)*W6-3*L*(L+2*W)*y331 W M g a b c h
def y288 (W R al be ga h:ℝ):ℝ :=
 y114 W (6*W+3*al+2*be+ga+2*R) (5*W+3*al+2*be+ga+R)
  (4*W+2*al+2*be+ga+R) (4*W+2*al+be+ga+R) (4*W+2*al+be+R) h
def y274 (W R al be ga h:ℝ):ℝ :=
 y128 W (6*W+3*al+2*be+ga+2*R) (5*W+3*al+2*be+ga+R)
  (4*W+2*al+2*be+ga+R) (4*W+2*al+be+ga+R) (4*W+2*al+be+R) h
def y248 (daLe:Bool) (W R al be ga h:ℝ):ℝ :=
 y80 daLe W (6*W+3*al+2*be+ga+2*R) (5*W+3*al+2*be+ga+R)
  (4*W+2*al+2*be+ga+R) (4*W+2*al+be+ga+R) (4*W+2*al+be+R) h
def y289 (daLe dbLe yL2:Bool) (W R al be ga h:ℝ):ℝ :=
 y137 daLe dbLe yL2 W (6*W+3*al+2*be+ga+2*R) (5*W+3*al+2*be+ga+R)
  (4*W+2*al+2*be+ga+R) (4*W+2*al+be+ga+R) (4*W+2*al+be+R) h
def y319 (daLe dbLe:Bool) (W R al be ga h:ℝ):ℝ :=
 y216 daLe dbLe W (6*W+3*al+2*be+ga+2*R) (5*W+3*al+2*be+ga+R)
  (4*W+2*al+2*be+ga+R) (4*W+2*al+be+ga+R) (4*W+2*al+be+R) h
def y305 (daLe dbLe:Bool) (W R al be ga h:ℝ):ℝ :=
 y183 daLe dbLe W (6*W+3*al+2*be+ga+2*R) (5*W+3*al+2*be+ga+R)
  (4*W+2*al+2*be+ga+R) (4*W+2*al+be+ga+R) (4*W+2*al+be+R) h
def y231 (daLe dbLe:Bool) (W R al be ga h:ℝ):ℝ :=
 y81 daLe dbLe W (6*W+3*al+2*be+ga+2*R) (5*W+3*al+2*be+ga+R)
  (4*W+2*al+2*be+ga+R) (4*W+2*al+be+ga+R) (4*W+2*al+be+R) h
def y258 (pa pb pc cerr:Bool) (W R al be ga h:ℝ):ℝ :=
 y84 pa pb pc cerr W (6*W+3*al+2*be+ga+2*R) (5*W+3*al+2*be+ga+R)
  (4*W+2*al+2*be+ga+R) (4*W+2*al+be+ga+R) (4*W+2*al+be+R) h
  R (2*W+al) (2*W+al+be) (2*W+al+be+ga)
abbrev y273 (R al be ga h:ℝ):ℝ:=y288 1 R al be ga h
abbrev y275 (R al be ga h:ℝ):ℝ:=y274 1 R al be ga h
abbrev y256 (daLe:Bool) (R al be ga h:ℝ):ℝ:=y248 daLe 1 R al be ga h
abbrev y290 (daLe dbLe yL2:Bool) (R al be ga h:ℝ):ℝ:=y289 daLe dbLe yL2 1 R al be ga h
abbrev y324 (daLe dbLe:Bool) (R al be ga h:ℝ):ℝ:=y319 daLe dbLe 1 R al be ga h
abbrev y315 (daLe dbLe:Bool) (R al be ga h:ℝ):ℝ:=y305 daLe dbLe 1 R al be ga h
abbrev y253 (daLe dbLe:Bool) (R al be ga h:ℝ):ℝ:=y231 daLe dbLe 1 R al be ga h
abbrev y229 (pa pb pc cerr:Bool) (R al be ga h:ℝ):ℝ:=y258 pa pb pc cerr 1 R al be ga h
lemma y203 {k:ℕ} (env:Fin k->ℝ) (L g d:PExpr k) :
  evalR env (y318 L g d)=y317 (evalR env L) (evalR env g) (evalR env d):=by
 simp only [y318,y317,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_2,evalR_3,evalR_6,rsq]
lemma y173 {k:ℕ} (env:Fin k->ℝ) (L g d:PExpr k) :
  evalR env (y314 L g d)=y310 (evalR env L) (evalR env g) (evalR env d):=by
 simp only [y314,y310,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_3,evalR_6,rsq]
lemma y69 {k:ℕ} (env:Fin k->ℝ) (W L g d:PExpr k) :
  evalR env (y257 W L g d)=y234 (evalR env W) (evalR env L) (evalR env g) (evalR env d):=by
 simp only [y257,y234,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_cb,evalR_2,evalR_3,evalR_6,rsq,rcb]
lemma y70 {k:ℕ} (env:Fin k->ℝ) (W L g d:PExpr k) :
  evalR env (y233 W L g d)=y230 (evalR env W) (evalR env L) (evalR env g) (evalR env d):=by
 simp only [y233,y230,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_cb,evalR_3,rsq,rcb]
lemma y162 {k:ℕ} (env:Fin k->ℝ) (W L g d:PExpr k) (leH:Bool) :
  evalR env (y308 W L g d leH)=y304 (evalR env W) (evalR env L) (evalR env g) (evalR env d) leH:=by
 cases leH <;> simp only [y308,y304,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_cb,evalR_2,evalR_3,evalR_6,rsq,rcb,↓reduceIte,bFT]
lemma y127 {k:ℕ} (env:Fin k->ℝ) (W L g d:PExpr k) (leH:Bool) :
  evalR env (y285 W L g d leH)=y280 (evalR env W) (evalR env L) (evalR env g) (evalR env d) leH:=by
 cases leH <;> simp only [y285,y280,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_cb,evalR_2,evalR_3,rsq,rcb,↓reduceIte,bFT]
lemma y139 {k:ℕ} (env:Fin k->ℝ) (W L g d:PExpr k) (leH:Bool) :
  evalR env (y281 W L g d leH)=y286 (evalR env W) (evalR env L) (evalR env g) (evalR env d) leH:=by
 cases leH <;> simp only [y281,y286,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_cb,evalR_2,evalR_3,rsq,rcb,↓reduceIte,bFT]
lemma y13 {k:ℕ} (env:Fin k->ℝ) (W L w h d ur:PExpr k) (upos cerr:Bool) :
  evalR env (y76 W L w h d ur upos cerr) =
  y102 (evalR env W) (evalR env L) (evalR env w) (evalR env h) (evalR env d) (evalR env ur) upos cerr:=by
 cases upos <;> cases cerr <;> simp only [y76,y102,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_cb,evalR_2,evalR_3,evalR_4,evalR_6,rsq,rcb,Bool.not_true,Bool.not_false,↓reduceIte,bFT]
lemma y148 {k:ℕ} (env:Fin k->ℝ) (W R al be ga h:PExpr k) :
  evalR env (y287 W R al be ga h)=y288 (evalR env W) (evalR env R) (evalR env al) (evalR env be) (evalR env ga) (evalR env h):=by
 simp only [y287,y288,y114,y331,hB0,y173,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_2,evalR_3,evalR_4,evalR_5,evalR_6,rsq]
lemma y132 {k:ℕ} (env:Fin k->ℝ) (W R al be ga h:PExpr k) :
  evalR env (y298 W R al be ga h)=y274 (evalR env W) (evalR env R) (evalR env al) (evalR env be) (evalR env ga) (evalR env h):=by
 simp only [y298,y274,y128,y331,hB0,y162,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_2,evalR_3,evalR_4,evalR_5,evalR_6,rsq]
lemma y108 {k:ℕ} (env:Fin k->ℝ) (daLe:Bool) (W R al be ga h:PExpr k) :
  evalR env (y259 daLe W R al be ga h)=y248 daLe (evalR env W) (evalR env R) (evalR env al) (evalR env be) (evalR env ga) (evalR env h):=by
 simp only [y259,y248,y80,y331,hB0,y127,y173,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_2,evalR_3,evalR_4,evalR_5,evalR_6,rsq]
lemma y126 {k:ℕ} (env:Fin k->ℝ) (daLe dbLe yL2:Bool) (W R al be ga h:PExpr k) :
  evalR env (y283 daLe dbLe yL2 W R al be ga h)=y289 daLe dbLe yL2 (evalR env W) (evalR env R) (evalR env al) (evalR env be) (evalR env ga) (evalR env h):=by
 cases yL2 <;> simp only [y283,y289,y137,y331,hB0,y139,y203,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_cb,evalR_2,evalR_3,evalR_4,evalR_5,evalR_6,rsq,rcb,↓reduceIte,bFT]
lemma y197 {k:ℕ} (env:Fin k->ℝ) (daLe dbLe:Bool) (W R al be ga h:PExpr k) :
  evalR env (y325 daLe dbLe W R al be ga h)=y319 daLe dbLe (evalR env W) (evalR env R) (evalR env al) (evalR env be) (evalR env ga) (evalR env h):=by
 simp only [y325,y319,y216,y331,hB0,y127,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_2,evalR_3,evalR_4,evalR_5,evalR_6,rsq]
lemma y165 {k:ℕ} (env:Fin k->ℝ) (daLe dbLe:Bool) (W R al be ga h:PExpr k) :
  evalR env (y311 daLe dbLe W R al be ga h)=y305 daLe dbLe (evalR env W) (evalR env R) (evalR env al) (evalR env be) (evalR env ga) (evalR env h):=by
 simp only [y311,y305,y183,y331,hB0,y127,y139,y69,y70,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_2,evalR_3,evalR_4,evalR_5,evalR_6,rsq]
lemma y100 {k:ℕ} (env:Fin k->ℝ) (daLe dbLe:Bool) (W R al be ga h:PExpr k) :
  evalR env (y255 daLe dbLe W R al be ga h)=y231 daLe dbLe (evalR env W) (evalR env R) (evalR env al) (evalR env be) (evalR env ga) (evalR env h):=by
 simp only [y255,y231,y81,y331,hB0,y139,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_cb,evalR_2,evalR_3,evalR_4,evalR_5,evalR_6,rsq,rcb]
lemma y90 {k:ℕ} (env:Fin k->ℝ) (pa pb pc cerr:Bool) (W R al be ga h:PExpr k) :
  evalR env (y264 pa pb pc cerr W R al be ga h)=y258 pa pb pc cerr (evalR env W) (evalR env R) (evalR env al) (evalR env be) (evalR env ga) (evalR env h):=by
 simp only [y264,y258,y84,y331,hB0,y13,evalR_add,evalR_sub,evalR_mul,evalR_sq,evalR_2,evalR_3,evalR_4,evalR_5,evalR_6,rsq]
lemma y220 (W L g d:ℝ):y317 (W*L) (W*g) (W*d)=W^2*y317 L g d:=by unfold y317 rsq;ring
lemma y171 (W L g d:ℝ):y310 (W*L) (W*g) (W*d)=W^2*y310 L g d:=by unfold y310 rsq;ring
lemma y167 (W L g d:ℝ) (b:Bool):y304 W (W*L) (W*g) (W*d) b=W^4*y304 1 L g d b:=by
 cases b <;> (unfold y304 rsq rcb;simp only [↓reduceIte,bFT];ring)
lemma y111 (W L g d:ℝ) (b:Bool):y280 W (W*L) (W*g) (W*d) b=W^4*y280 1 L g d b:=by
 cases b <;> (unfold y280 rsq rcb;simp only [↓reduceIte,bFT];ring)
lemma y141 (W L g d:ℝ) (b:Bool):y286 W (W*L) (W*g) (W*d) b=W^4*y286 1 L g d b:=by
 cases b <;> (unfold y286 rsq rcb;simp only [↓reduceIte,bFT];ring)
lemma y101 (W L g d:ℝ):y234 W (W*L) (W*g) (W*d)=W^4*y234 1 L g d:=by unfold y234 rsq rcb;ring
lemma y87 (W L g d:ℝ):y230 W (W*L) (W*g) (W*d)=W^4*y230 1 L g d:=by unfold y230 rsq rcb;ring
lemma y18 (W L w h d ur:ℝ) (upos cerr:Bool) :
  y102 W (W*L) (W*w) (W*h) (W*d) (W*ur) upos cerr=W^4*y102 1 L w h d ur upos cerr:=by
 cases upos <;> cases cerr <;> (unfold y102 rsq rcb;simp only [Bool.not_true,Bool.not_false,↓reduceIte,bFT];ring)
lemma y299 (W M g a b c:ℝ):hB0 W (W*M) (W*g) (W*a) (W*b) (W*c)=W^2*hB0 1 M g a b c:=by unfold hB0 rsq;ring
lemma y246 (W M g a b c h:ℝ):y331 W (W*M) (W*g) (W*a) (W*b) (W*c) (W*h)=W^4*y331 1 M g a b c h:=by
 unfold y331;rw [y299];ring
lemma y30 (W M g a b c h:ℝ) :
    y114 W (W*M) (W*g) (W*a) (W*b) (W*c) (W*h)=W^4*y114 1 M g a b c h:=by
  dsimp only [y114]
  rw [show W*M-W*h=W*(M-h) by ring,show W*M-W*a=W*(M-a) by ring,
      show W*M-W*b=W*(M-b) by ring,show W*M-W*c=W*(M-c) by ring,
      y171,y171,y171,y246];ring
lemma y28 (W M g a b c h:ℝ) :
    y128 W (W*M) (W*g) (W*a) (W*b) (W*c) (W*h)=W^6*y128 1 M g a b c h:=by
  dsimp only [y128]
  rw [show W*M-W*h=W*(M-h) by ring,show W*M-W*a=W*(M-a) by ring,
      show W*M-W*b=W*(M-b) by ring,show W*M-W*c=W*(M-c) by ring,
      y167,y167,y167,y246];ring
lemma y19 (daLe:Bool) (W M g a b c h:ℝ) :
    y80 daLe W (W*M) (W*g) (W*a) (W*b) (W*c) (W*h)=W^6*y80 daLe 1 M g a b c h:=by
  dsimp only [y80]
  rw [show W*M-W*h=W*(M-h) by ring,show W*M-W*a=W*(M-a) by ring,
      show W*M-W*b=W*(M-b) by ring,show W*M-W*c=W*(M-c) by ring,
      y111,y171,y171,y246]
  unfold rsq;ring
lemma y24 (daLe dbLe yL2:Bool) (W M g a b c h:ℝ) :
    y137 daLe dbLe yL2 W (W*M) (W*g) (W*a) (W*b) (W*c) (W*h)=W^6*y137 daLe dbLe yL2 1 M g a b c h:=by
  dsimp only [y137]
  rw [show W*M-W*h=W*(M-h) by ring,show W*M-W*a=W*(M-a) by ring,
      show W*M-W*b=W*(M-b) by ring,show W*M-W*c=W*(M-c) by ring,
      y141,y141,y220,y246]
  cases yL2 <;> (simp only [↓reduceIte,bFT];dsimp only [rsq,rcb];ring)
lemma y44 (daLe dbLe:Bool) (W M g a b c h:ℝ) :
    y216 daLe dbLe W (W*M) (W*g) (W*a) (W*b) (W*c) (W*h)=W^6*y216 daLe dbLe 1 M g a b c h:=by
  dsimp only [y216]
  rw [show W*M-W*h=W*(M-h) by ring,show W*M-W*a=W*(M-a) by ring,
      show W*M-W*b=W*(M-b) by ring,show W*M-W*c=W*(M-c) by ring,
      y111,y111,y111,y246]
  unfold rsq;ring
lemma y34 (daLe dbLe:Bool) (W M g a b c h:ℝ) :
    y183 daLe dbLe W (W*M) (W*g) (W*a) (W*b) (W*c) (W*h)=W^7*y183 daLe dbLe 1 M g a b c h:=by
  dsimp only [y183]
  rw [show W*M-W*h=W*(M-h) by ring,show W*M-W*a=W*(M-a) by ring,
      show W*M-W*b=W*(M-b) by ring,show W*M-W*c=W*(M-c) by ring,
      y111,y111,y87,y141,y141,y101,y246]
  unfold rsq;ring
lemma y16 (daLe dbLe:Bool) (W M g a b c h:ℝ) :
    y81 daLe dbLe W (W*M) (W*g) (W*a) (W*b) (W*c) (W*h)=W^6*y81 daLe dbLe 1 M g a b c h:=by
  dsimp only [y81]
  rw [show W*M-W*h=W*(M-h) by ring,show W*M-W*a=W*(M-a) by ring,
      show W*M-W*b=W*(M-b) by ring,show W*M-W*c=W*(M-c) by ring,
      y141,y141,y246]
  unfold rsq rcb;ring
lemma y15 (pa pb pc cerr:Bool) (W M g a b c h R ua ub uc:ℝ) :
    y84 pa pb pc cerr W (W*M) (W*g) (W*a) (W*b) (W*c) (W*h) (W*R) (W*ua) (W*ub) (W*uc) =
    W^6*y84 pa pb pc cerr 1 M g a b c h R ua ub uc:=by
  dsimp only [y84]
  rw [show W*M-W*h=W*(M-h) by ring,show 2*(W*g)+2*W-W*M=W*(2*g+2*1-M) by ring,
      show W*M-W*a=W*(M-a) by ring,show W*M-W*b=W*(M-b) by ring,show W*M-W*c=W*(M-c) by ring,
      y18,y18,y18,y246];ring
lemma y322 (W R al be ga:ℝ):6*W+3*(W*al)+2*(W*be)+W*ga+2*(W*R)=W*(6*1+3*al+2*be+ga+2*R):=by ring
lemma y321 (W R al be ga:ℝ):5*W+3*(W*al)+2*(W*be)+W*ga+W*R=W*(5*1+3*al+2*be+ga+R):=by ring
lemma y320 (W R al be ga:ℝ):4*W+2*(W*al)+2*(W*be)+W*ga+W*R=W*(4*1+2*al+2*be+ga+R):=by ring
lemma y328 (W R al be ga:ℝ):4*W+2*(W*al)+W*be+W*ga+W*R=W*(4*1+2*al+be+ga+R):=by ring
lemma y327 (W R al be:ℝ):4*W+2*(W*al)+W*be+W*R=W*(4*1+2*al+be+R):=by ring
lemma y146 (W R al be ga h:ℝ) :
  y288 W (W*R) (W*al) (W*be) (W*ga) (W*h)=W^4*y273 R al be ga h:=by
 unfold y273 y288;rw [y322,y321,y320,y328,y327,y30]
lemma y144 (W R al be ga h:ℝ) :
  y274 W (W*R) (W*al) (W*be) (W*ga) (W*h)=W^6*y275 R al be ga h:=by
 unfold y275 y274;rw [y322,y321,y320,y328,y327,y28]
lemma y85 (daLe:Bool) (W R al be ga h:ℝ) :
  y248 daLe W (W*R) (W*al) (W*be) (W*ga) (W*h)=W^6*y256 daLe R al be ga h:=by
 unfold y256 y248;rw [y322,y321,y320,y328,y327,y19]
lemma y116 (daLe dbLe yL2:Bool) (W R al be ga h:ℝ) :
  y289 daLe dbLe yL2 W (W*R) (W*al) (W*be) (W*ga) (W*h)=W^6*y290 daLe dbLe yL2 R al be ga h:=by
 unfold y290 y289;rw [y322,y321,y320,y328,y327,y24]
lemma y221 (daLe dbLe:Bool) (W R al be ga h:ℝ) :
  y319 daLe dbLe W (W*R) (W*al) (W*be) (W*ga) (W*h)=W^6*y324 daLe dbLe R al be ga h:=by
 unfold y324 y319;rw [y322,y321,y320,y328,y327,y44]
lemma y177 (daLe dbLe:Bool) (W R al be ga h:ℝ) :
  y305 daLe dbLe W (W*R) (W*al) (W*be) (W*ga) (W*h)=W^7*y315 daLe dbLe R al be ga h:=by
 unfold y315 y305;rw [y322,y321,y320,y328,y327,y34]
lemma y77 (daLe dbLe:Bool) (W R al be ga h:ℝ) :
  y231 daLe dbLe W (W*R) (W*al) (W*be) (W*ga) (W*h)=W^6*y253 daLe dbLe R al be ga h:=by
 unfold y253 y231;rw [y322,y321,y320,y328,y327,y16]
lemma y74 (pa pb pc cerr:Bool) (W R al be ga h:ℝ) :
  y258 pa pb pc cerr W (W*R) (W*al) (W*be) (W*ga) (W*h)=W^6*y229 pa pb pc cerr R al be ga h:=by
 unfold y229 y258
 rw [y322,y321,y320,y328,y327,
   show 2*W+W*al+W*be+W*ga=W*(2*1+al+be+ga) by ring,
   show 2*W+W*al+W*be=W*(2*1+al+be) by ring,
   show 2*W+W*al=W*(2*1+al) by ring,
   y15]
lemma y98 {W R al be ga h W' R' al' be' ga' h':ℝ}
  (hW:0 < W) (h1:W'=W) (h2:R'=W*R) (h3:al'=W*al) (h4:be'=W*be) (h5:ga'=W*ga) (h6:h'=W*h)
  (hH:0<=y288 W' R' al' be' ga' h'):0<=y273 R al be ga h:=by
 rw [h1,h2,h3,h4,h5,h6,y146] at hH;exact nonneg_of_mul_nonneg_right hH (pow_pos hW 4)
lemma y107 {W R al be ga h W' R' al' be' ga' h':ℝ}
  (hW:0 < W) (h1:W'=W) (h2:R'=W*R) (h3:al'=W*al) (h4:be'=W*be) (h5:ga'=W*ga) (h6:h'=W*h)
  (hH:0<=y274 W' R' al' be' ga' h'):0<=y275 R al be ga h:=by
 rw [h1,h2,h3,h4,h5,h6,y144] at hH;exact nonneg_of_mul_nonneg_right hH (pow_pos hW 6)
lemma y64 {daLe:Bool} {W R al be ga h W' R' al' be' ga' h':ℝ}
  (hW:0 < W) (h1:W'=W) (h2:R'=W*R) (h3:al'=W*al) (h4:be'=W*be) (h5:ga'=W*ga) (h6:h'=W*h)
  (hH:0<=y248 daLe W' R' al' be' ga' h'):0<=y256 daLe R al be ga h:=by
 rw [h1,h2,h3,h4,h5,h6,y85] at hH;exact nonneg_of_mul_nonneg_right hH (pow_pos hW 6)
lemma y91 {daLe dbLe yL2:Bool} {W R al be ga h W' R' al' be' ga' h':ℝ}
  (hW:0 < W) (h1:W'=W) (h2:R'=W*R) (h3:al'=W*al) (h4:be'=W*be) (h5:ga'=W*ga) (h6:h'=W*h)
  (hH:0<=y289 daLe dbLe yL2 W' R' al' be' ga' h'):0<=y290 daLe dbLe yL2 R al be ga h:=by
 rw [h1,h2,h3,h4,h5,h6,y116] at hH;exact nonneg_of_mul_nonneg_right hH (pow_pos hW 6)
lemma y178 {daLe dbLe:Bool} {W R al be ga h W' R' al' be' ga' h':ℝ}
  (hW:0 < W) (h1:W'=W) (h2:R'=W*R) (h3:al'=W*al) (h4:be'=W*be) (h5:ga'=W*ga) (h6:h'=W*h)
  (hH:0<=y319 daLe dbLe W' R' al' be' ga' h'):0<=y324 daLe dbLe R al be ga h:=by
 rw [h1,h2,h3,h4,h5,h6,y221] at hH;exact nonneg_of_mul_nonneg_right hH (pow_pos hW 6)
lemma y117 {daLe dbLe:Bool} {W R al be ga h W' R' al' be' ga' h':ℝ}
  (hW:0 < W) (h1:W'=W) (h2:R'=W*R) (h3:al'=W*al) (h4:be'=W*be) (h5:ga'=W*ga) (h6:h'=W*h)
  (hH:0<=y305 daLe dbLe W' R' al' be' ga' h'):0<=y315 daLe dbLe R al be ga h:=by
 rw [h1,h2,h3,h4,h5,h6,y177] at hH;exact nonneg_of_mul_nonneg_right hH (pow_pos hW 7)
lemma y43 {daLe dbLe:Bool} {W R al be ga h W' R' al' be' ga' h':ℝ}
  (hW:0 < W) (h1:W'=W) (h2:R'=W*R) (h3:al'=W*al) (h4:be'=W*be) (h5:ga'=W*ga) (h6:h'=W*h)
  (hH:0<=y231 daLe dbLe W' R' al' be' ga' h'):0<=y253 daLe dbLe R al be ga h:=by
 rw [h1,h2,h3,h4,h5,h6,y77] at hH;exact nonneg_of_mul_nonneg_right hH (pow_pos hW 6)
lemma y54 {pa pb pc cerr:Bool} {W R al be ga h W' R' al' be' ga' h':ℝ}
  (hW:0 < W) (h1:W'=W) (h2:R'=W*R) (h3:al'=W*al) (h4:be'=W*be) (h5:ga'=W*ga) (h6:h'=W*h)
  (hH:0<=y258 pa pb pc cerr W' R' al' be' ga' h'):0<=y229 pa pb pc cerr R al be ga h:=by
 rw [h1,h2,h3,h4,h5,h6,y74] at hH;exact nonneg_of_mul_nonneg_right hH (pow_pos hW 6)
end OMA.P_arxiv_2405_01166.H2Poly
namespace OMA.P_arxiv_2405_01166.H2Poly
open OMA.P_arxiv_2405_01166.Kronecker
open OMA.P_arxiv_2405_01166.Kronecker.PExpr
lemma y95 {X:Type*} [TopologicalSpace X] (b:Bool) {fW fL fg fd:X->ℝ}
  (hW:Continuous fW) (hL:Continuous fL) (hg:Continuous fg) (hd:Continuous fd) :
  Continuous (fun x=>y280 (fW x) (fL x) (fg x) (fd x) b):=by
 cases b <;> (unfold y280 rsq rcb;simp only [↓reduceIte,bFT];fun_prop)
lemma y73 {X:Type*} [TopologicalSpace X] (b:Bool) {fW fL fg fd:X->ℝ}
  (hW:Continuous fW) (hL:Continuous fL) (hg:Continuous fg) (hd:Continuous fd) :
  Continuous (fun x=>y286 (fW x) (fL x) (fg x) (fd x) b):=by
 cases b <;> (unfold y286 rsq rcb;simp only [↓reduceIte,bFT];fun_prop)
lemma y12 {X:Type*} [TopologicalSpace X] (upos cerr:Bool)
  {fW fL fw fh fd fur:X->ℝ}
  (hW:Continuous fW) (hL:Continuous fL) (hw:Continuous fw) (hh:Continuous fh) (hd:Continuous fd) (hur:Continuous fur) :
  Continuous (fun x=>y102 (fW x) (fL x) (fw x) (fh x) (fd x) (fur x) upos cerr):=by
 cases upos <;> cases cerr <;> (unfold y102 rsq rcb;simp only [Bool.not_true,Bool.not_false,↓reduceIte,bFT];fun_prop)
lemma y201 {X:Type*} [TopologicalSpace X] {fW fM fg fa fb fc fh:X->ℝ}
  (hW:Continuous fW) (hM:Continuous fM) (hg:Continuous fg) (ha:Continuous fa) (hb:Continuous fb) (hc:Continuous fc) (hh:Continuous fh) :
  Continuous (fun x=>y331 (fW x) (fM x) (fg x) (fa x) (fb x) (fc x) (fh x)):=by
 unfold y331 hB0 rsq;fun_prop
lemma y158 {X:Type*} [TopologicalSpace X] {fL fg fd:X->ℝ}
  (hL:Continuous fL) (hg:Continuous fg) (hd:Continuous fd) :
  Continuous (fun x=>y317 (fL x) (fg x) (fd x)):=by unfold y317 rsq;fun_prop
lemma y151 {X:Type*} [TopologicalSpace X] {fL fg fd:X->ℝ}
  (hL:Continuous fL) (hg:Continuous fg) (hd:Continuous fd) :
  Continuous (fun x=>y310 (fL x) (fg x) (fd x)):=by unfold y310 rsq;fun_prop
lemma y65 {X:Type*} [TopologicalSpace X] {fW fL fg fd:X->ℝ}
  (hW:Continuous fW) (hL:Continuous fL) (hg:Continuous fg) (hd:Continuous fd) :
  Continuous (fun x=>y234 (fW x) (fL x) (fg x) (fd x)):=by unfold y234 rsq rcb;fun_prop
lemma y62 {X:Type*} [TopologicalSpace X] {fW fL fg fd:X->ℝ}
  (hW:Continuous fW) (hL:Continuous fL) (hg:Continuous fg) (hd:Continuous fd) :
  Continuous (fun x=>y230 (fW x) (fL x) (fg x) (fd x)):=by unfold y230 rsq rcb;fun_prop
lemma y47 {X:Type*} [TopologicalSpace X] (daLe:Bool)
    {f1 f2 f3 f4 f5:X->ℝ} (h1:Continuous f1) (h2:Continuous f2) (h3:Continuous f3) (h4:Continuous f4) (h5:Continuous f5) :
    Continuous (fun x=>y256 daLe (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)):=by
  unfold y256 y248 y80 rsq
  refine cS (cM (cM (by fun_prop) (by fun_prop))
    (cA (y95 daLe (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
      (cM (by fun_prop) (cA (y151 (by fun_prop) (by fun_prop) (by fun_prop))
        (y151 (by fun_prop) (by fun_prop) (by fun_prop))))))
    (cM (by fun_prop) (y201 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
lemma y86 {X:Type*} [TopologicalSpace X] (daLe dbLe yL2:Bool)
    {f1 f2 f3 f4 f5:X->ℝ} (h1:Continuous f1) (h2:Continuous f2) (h3:Continuous f3) (h4:Continuous f4) (h5:Continuous f5) :
    Continuous (fun x=>y290 daLe dbLe yL2 (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)):=by
  cases yL2
  . unfold y290 y289 y137 rsq
    simp only [bFT,↓reduceIte]
    refine cS (cM (cM (by fun_prop) (by fun_prop))
      (cA (cA (y73 daLe (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
        (y73 dbLe (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
        (cM (by fun_prop) (y158 (by fun_prop) (by fun_prop) (by fun_prop)))))
      (cM (by fun_prop) (y201 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
  . unfold y290 y289 y137 rsq rcb
    simp only [↓reduceIte]
    refine cS (cM (cM (by fun_prop) (by fun_prop))
      (cA (cA (cA (y73 daLe (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
        (y73 dbLe (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
        (cM (by fun_prop) (y158 (by fun_prop) (by fun_prop) (by fun_prop))))
        (cM (by fun_prop) (by fun_prop))))
      (cM (by fun_prop) (y201 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
lemma y179 {X:Type*} [TopologicalSpace X] (daLe dbLe:Bool)
    {f1 f2 f3 f4 f5:X->ℝ} (h1:Continuous f1) (h2:Continuous f2) (h3:Continuous f3) (h4:Continuous f4) (h5:Continuous f5) :
    Continuous (fun x=>y324 daLe dbLe (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)):=by
  unfold y324 y319 y216 rsq
  refine cS (cM (cM (by fun_prop) (by fun_prop))
    (cA (cA (y95 daLe (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
      (y95 dbLe (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
      (y95 false (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))))
    (cM (by fun_prop) (y201 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
lemma y125 {X:Type*} [TopologicalSpace X] (daLe dbLe:Bool)
    {f1 f2 f3 f4 f5:X->ℝ} (h1:Continuous f1) (h2:Continuous f2) (h3:Continuous f3) (h4:Continuous f4) (h5:Continuous f5) :
    Continuous (fun x=>y315 daLe dbLe (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)):=by
  unfold y315 y305 y183 rsq
  refine cA
    (cM (by fun_prop) (cS (cM (cM (by fun_prop) (by fun_prop))
      (cA (cA (y95 daLe (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
        (y95 dbLe (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
        (y62 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))))
      (cM (by fun_prop) (y201 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))))
    (cM (by fun_prop) (cS (cM (cM (by fun_prop) (by fun_prop))
      (cA (cA (y73 daLe (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
        (y73 dbLe (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
        (y65 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))))
      (cM (by fun_prop) (y201 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))))
lemma y53 {X:Type*} [TopologicalSpace X] (daLe dbLe:Bool)
    {f1 f2 f3 f4 f5:X->ℝ} (h1:Continuous f1) (h2:Continuous f2) (h3:Continuous f3) (h4:Continuous f4) (h5:Continuous f5) :
    Continuous (fun x=>y253 daLe dbLe (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)):=by
  unfold y253 y231 y81 rsq rcb
  refine cS (cM (cM (by fun_prop) (by fun_prop))
    (cA (cA (cA (cA
      (y73 daLe (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
      (y73 dbLe (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
      (by fun_prop)) (by fun_prop)) (by fun_prop)))
    (cM (by fun_prop) (y201 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
lemma y68 {X:Type*} [TopologicalSpace X] (pa pb pc cerr:Bool)
    {f1 f2 f3 f4 f5:X->ℝ} (h1:Continuous f1) (h2:Continuous f2) (h3:Continuous f3) (h4:Continuous f4) (h5:Continuous f5) :
    Continuous (fun x=>y229 pa pb pc cerr (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)):=by
  unfold y229 y258 y84
  refine cS (cM (cM (by fun_prop) (by fun_prop))
    (cA (cA (cA (by fun_prop)
      (y12 pa false (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
      (y12 pb false (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
      (y12 pc cerr (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))))
    (cM (by fun_prop) (y201 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
lemma y20 {L d:ℚ} (hL:2<=L) (hd0:0<=d) (hdL:d<=L) :
  d*(L-d)/(2*L^2)<=v1_exact L d:=by
 unfold v1_exact
 have hLpos:0 < L:=by linarith
 have h1:0 < 2*L^2:=by positivity
 have h2:0 < L*(L+2):=by positivity
 rw [div_le_div_iff₀ h1 h2]
 have hprod:0<=d*(L-d):=mul_nonneg hd0 (by linarith)
 have hle:L*(L+2)<=2*L^2:=by nlinarith
 nlinarith
lemma y198 {L g d v1 v2:ℚ} (hg:d+1<=g) (hv:v1<=v2) :
  W_s0 L g d v1<=W_s0 L g d v2:=by
 unfold W_s0
 have hgd:0<=g-d-1:=by linarith
 nlinarith
lemma y208 {L g d YL v1 v2:ℚ} (hg:d<=g+L) (hv:v1<=v2) :
  W_s2 L g d YL v1<=W_s2 L g d YL v2:=by
 unfold W_s2
 have hgd:0<=g+L-d:=by linarith
 nlinarith
lemma y206 {L g d YL v1 v2:ℚ} (hg:0<=g+d) (hv:v1<=v2) :
  W_s3 L g d YL v1<=W_s3 L g d YL v2:=by
 unfold W_s3;nlinarith
lemma y105 {L g d Y1 Y2:ℚ} (hY:Y1<=Y2) :
  W_ex L g d Y2<=W_ex L g d Y1:=by
 unfold W_ex;linarith
noncomputable def r_s0v1h (L g d:ℝ) (leH:Bool):ℝ:=y280 1 L g d leH/(6*L^2)
noncomputable def r_s0v2 (L g d YL:ℝ) (leH:Bool):ℝ:=(y286 1 L g d leH+(g-d-1)*L*YL)/(12*L^2)
noncomputable def r_s2v1h (L g d YL:ℝ):ℝ:=(y234 1 L g d-L^2*YL)/(12*L^2)
noncomputable def r_s2v2 (L g d YL:ℝ):ℝ :=
 (2*L*(3*g*rsq d+rcb d)-L*rcb (2*d-L)-(g+L-d)*rcb (2*d-L)+(g-d)*L*YL)/(12*L^2)
noncomputable def r_s3v1h (L g d YL:ℝ):ℝ:=(y230 1 L g d-L^2*YL)/(6*L^2)
noncomputable def r_ex (L g d YL:ℝ):ℝ:=(6*g*d+3*(d-g)*L-2*L^2-YL)/6
noncomputable def r_rhs_raw (M g a b c h:ℝ):ℝ :=
 (1+g*(h-1)/(M*(g-1)))*hB0 1 M g a b c-(h-1)*(g-h)/(g-1)
noncomputable def r_rhs (R al be ga h:ℝ):ℝ :=
 let M:=6+3*al+2*be+ga+2*R
 let g:=5+3*al+2*be+ga+R
 let a:=4+2*al+2*be+ga+R
 let b:=4+2*al+be+ga+R
 let c:=4+2*al+be+R
 let B0:=a^2+b^2+c^2-g^2-M-1
 (1+g*(h-1)/(M*(g-1)))*B0-(h-1)*(g-h)/(g-1)
lemma y89 (R al be ga h:ℝ) :
  r_rhs R al be ga h=r_rhs_raw (6+3*al+2*be+ga+2*R) (5+3*al+2*be+ga+R)
   (4+2*al+2*be+ga+R) (4+2*al+be+ga+R) (4+2*al+be+R) h:=by
 unfold r_rhs r_rhs_raw hB0 rsq;ring
lemma y261 (M g da db dc L h B0:ℝ) (hM:M≠0) (hg1:g-1≠0) :
  (M*(g-1)*((6*g*da+3*(da-g)*L-3*(L*L))+(6*g*db+3*(db-g)*L-3*(L*L))+(6*g*dc+3*(dc-g)*L-3*(L*L)))
   - 3*((M*(g-1)+g*(h-1))*B0-1*M*(h-1)*(g-h)))/(3*M*(g-1)) =
  2*((6*g*da+3*(da-g)*L-3*L^2)/6+(6*g*db+3*(db-g)*L-3*L^2)/6+(6*g*dc+3*(dc-g)*L-3*L^2)/6)
   - ((1+g*(h-1)/(M*(g-1)))*B0-(h-1)*(g-h)/(g-1)):=by
 field_simp [hM,hg1];ring
lemma y243 (M g L h B0 Sa Sb Sc:ℝ) (hM:M≠0) (hg1:g-1≠0) (hL:L≠0) (hL2:L+2≠0) :
  (M*(g-1)*(Sa+Sb+Sc)-3*L*(L+2*1)*((M*(g-1)+g*(h-1))*B0-1*M*(h-1)*(g-h)))/(3*M*(g-1)*L*(L+2)) =
  2*(Sa/(6*L*(L+2))+Sb/(6*L*(L+2))+Sc/(6*L*(L+2)))
   - ((1+g*(h-1)/(M*(g-1)))*B0-(h-1)*(g-h)/(g-1)):=by
 field_simp [hM,hg1,hL,hL2];ring
lemma y224 (M g db dc L h B0 Sa:ℝ) (hM:M≠0) (hg1:g-1≠0) (hL:L≠0) :
  (M*(g-1)*(Sa+(L*L)*((6*g*db+3*(db-g)*L-3*(L*L))+(6*g*dc+3*(dc-g)*L-3*(L*L))))
   - 3*(L*L)*((M*(g-1)+g*(h-1))*B0-1*M*(h-1)*(g-h)))/(3*M*(g-1)*L^2) =
  2*(Sa/(6*L^2)+(6*g*db+3*(db-g)*L-2*L^2-L^2)/6+(6*g*dc+3*(dc-g)*L-2*L^2-L^2)/6)
   - ((1+g*(h-1)/(M*(g-1)))*B0-(h-1)*(g-h)/(g-1)):=by
 field_simp [hM,hg1,hL];ring
lemma y266 (M g da db dc L h B0 Sa Sb YL:ℝ) (hM:M≠0) (hg1:g-1≠0) (hL:L≠0) :
  let core:=Sa+Sb+2*(L*L)*(6*g*dc+3*(dc-g)*L-2*(L*L))
  let rhs:=(M*(g-1)+g*(h-1))*B0-1*M*(h-1)*(g-h)
  ((L^2-YL)*(M*(g-1)*core-6*(L*L)*rhs)
  +YL*(M*(g-1)*(core+(L*L*L)*(2*g-da-db-2*1-2*L))-6*(L*L)*rhs))/(6*M*(g-1)*L^4) =
  2*((Sa+(g-da-1)*L*YL)/(12*L^2)+(Sb+(g-db-1)*L*YL)/(12*L^2)+(6*g*dc+3*(dc-g)*L-2*L^2-YL)/6)
   - ((1+g*(h-1)/(M*(g-1)))*B0-(h-1)*(g-h)/(g-1)):=by
 dsimp only;field_simp [hM,hg1,hL];ring
lemma y302 (M g L h B0 Sa Sb Sc:ℝ) (hM:M≠0) (hg1:g-1≠0) (hL:L≠0) :
  (M*(g-1)*(Sa+Sb+Sc)-3*(L*L)*((M*(g-1)+g*(h-1))*B0-1*M*(h-1)*(g-h)))/(3*M*(g-1)*L^2) =
  2*(Sa/(6*L^2)+Sb/(6*L^2)+Sc/(6*L^2))
   - ((1+g*(h-1)/(M*(g-1)))*B0-(h-1)*(g-h)/(g-1)):=by
 field_simp [hM,hg1,hL];ring
lemma y278 (M g da db L h B0 Sa1 Sb1 Sc3 Sa2 Sb2 Sc2 YL:ℝ) (hM:M≠0) (hg1:g-1≠0) (hL:L≠0) :
  let rhs:=(M*(g-1)+g*(h-1))*B0-1*M*(h-1)*(g-h)
  let rrhs:=(1+g*(h-1)/(M*(g-1)))*B0-(h-1)*(g-h)/(g-1)
  let fB:=2*(Sa1/(6*L^2)+Sb1/(6*L^2)+(Sc3-L^2*YL)/(6*L^2))-rrhs
  let fK:=2*((Sa2+(g-da-1)*L*YL)/(12*L^2)+(Sb2+(g-db-1)*L*YL)/(12*L^2)+(Sc2-L^2*YL)/(12*L^2))-rrhs
  (2*g-da-db-L-2*1)*(3*M*(g-1)*L^2*fB)+L*(6*M*(g-1)*L^2*fK) =
  (2*g-da-db-L-2*1)*(M*(g-1)*(Sa1+Sb1+Sc3)-3*(L*L)*rhs) +
  L*(M*(g-1)*(Sa2+Sb2+Sc2)-6*(L*L)*rhs):=by
 dsimp only;field_simp [hM,hg1,hL];ring
lemma y204 (M g da db dc L h B0 Sa2 Sb2 YL:ℝ) (hM:M≠0) (hg1:g-1≠0) (hL:L≠0) :
    let ex:=2*dc-L
    let sK:=2*g-da-db-L-2*1
    let rhs:=(M*(g-1)+g*(h-1))*B0-1*M*(h-1)*(g-h)
    let Q:=M*(g-1)*(Sa2+Sb2+L*(2*(3*g*(dc*dc)+dc*dc*dc)-ex*ex*ex)+6*1*(g+L-dc)*dc*(L-dc)+sK*(6*1*dc*(L-dc)+ex*ex*ex))-6*(L*L)*rhs
    let Yh:=(6*dc*(L-dc)+ex^3)/L
    2*((Sa2+(g-da-1)*L*YL)/(12*L^2)+(Sb2+(g-db-1)*L*YL)/(12*L^2)
      +(L*(2*(3*g*(dc*dc)+dc*dc*dc)-ex*ex*ex)+6*1*(g+L-dc)*dc*(L-dc)-L^2*YL)/(12*L^2))
      - ((1+g*(h-1)/(M*(g-1)))*B0-(h-1)*(g-h)/(g-1)) =
    Q/(6*M*(g-1)*L^2)+(sK/(6*L))*(YL-Yh):=by
  dsimp only;field_simp [hM,hg1,hL];ring
lemma y190 (M g da db dc L h B0 Sa2 Sb2 YL:ℝ) (hM:M≠0) (hg1:g-1≠0) (hL:L≠0) :
    let ex:=2*dc-L
    let sK:=2*g-da-db-L-2*1
    let rhs:=(M*(g-1)+g*(h-1))*B0-1*M*(h-1)*(g-h)
    let Q:=M*(g-1)*(Sa2+Sb2+L*(2*(3*g*(dc*dc)+dc*dc*dc)-ex*ex*ex)+6*1*(g+L-dc)*dc*(L-dc)+sK*(6*1*dc*(L-dc)+ex*ex*ex))-6*(L*L)*rhs
    let Yh:=(6*dc*(L-dc)+ex^3)/L
    2*((Sa2+(g-da-1)*L*YL)/(12*L^2)+(Sb2+(g-db-1)*L*YL)/(12*L^2)
      +(2*L*(3*g*(dc*dc)+dc*dc*dc)-L*(ex*ex*ex)-(g+L-dc)*(ex*ex*ex)+(g-dc)*L*YL)/(12*L^2))
      - ((1+g*(h-1)/(M*(g-1)))*B0-(h-1)*(g-h)/(g-1)) =
    Q/(6*M*(g-1)*L^2)+((3*g-da-db-dc-2)/(6*L))*(YL-Yh):=by
  dsimp only;field_simp [hM,hg1,hL];ring
lemma y323 (M g L h R B0 Ta Tb Tc:ℝ) (hM:M≠0) (hg1:g-1≠0) (hL:L≠0) (hL2:L+2≠0) :
  (M*(g-1)*(6*L*(L+2*1)*(R+h)*(R+h+1)+Ta+Tb+Tc)
   - 3*L*(L+2*1)*((M*(g-1)+g*(h-1))*B0-1*M*(h-1)*(g-h)))/(3*M*(g-1)*L*(L+2)) =
  2*((R+h)*(R+h+1)+Ta/(6*L*(L+2))+Tb/(6*L*(L+2))+Tc/(6*L*(L+2)))
   - ((1+g*(h-1)/(M*(g-1)))*B0-(h-1)*(g-h)/(g-1)):=by
 field_simp [hM,hg1,hL,hL2];ring
lemma y82 (R al be ga h YL Wa Wb Wc:ℝ)
  (hR:0<=R) (hal:0<=al) (hbe:0<=be) (hga:0<=ga) (_hL:2<=6+3*al+2*be+ga+2*R-h)
  (hYL:YL<=(6+3*al+2*be+ga+2*R-h)^2)
  (hWa:(6*(5+3*al+2*be+ga+R)*(2+al+R)+3*((2+al+R)-(5+3*al+2*be+ga+R))*(6+3*al+2*be+ga+2*R-h)-2*(6+3*al+2*be+ga+2*R-h)^2-YL)/6<=Wa)
  (hWb:(6*(5+3*al+2*be+ga+R)*(2+al+be+R)+3*((2+al+be+R)-(5+3*al+2*be+ga+R))*(6+3*al+2*be+ga+2*R-h)-2*(6+3*al+2*be+ga+2*R-h)^2-YL)/6<=Wb)
  (hWc:(6*(5+3*al+2*be+ga+R)*(2+al+be+ga+R)+3*((2+al+be+ga+R)-(5+3*al+2*be+ga+R))*(6+3*al+2*be+ga+2*R-h)-2*(6+3*al+2*be+ga+2*R-h)^2-YL)/6<=Wc)
  (hQ:0<=y273 R al be ga h) :
  let M:=6+3*al+2*be+ga+2*R
  let g:=5+3*al+2*be+ga+R
  let a:=4+2*al+2*be+ga+R
  let b:=4+2*al+be+ga+R
  let c:=4+2*al+be+R
  let B0:=a^2+b^2+c^2-g^2-M-1
  (1+g*(h-1)/(M*(g-1)))*B0-(h-1)*(g-h)/(g-1)<=2*(Wa+Wb+Wc):=by
 change r_rhs R al be ga h<=2*(Wa+Wb+Wc)
 rw [y89]
 set M:=6+3*al+2*be+ga+2*R with hMd
 set g:=5+3*al+2*be+ga+R with hgd
 set a:=4+2*al+2*be+ga+R with had
 set b:=4+2*al+be+ga+R with hbd
 set c:=4+2*al+be+R with hcd
 set L:=M-h with hLd
 have hM:0 < M:=by linarith
 have hg1:0 < g-1:=by linarith
 have hda:2+al+R=M-a:=by linarith
 have hdb:2+al+be+R=M-b:=by linarith
 have hdc:2+al+be+ga+R=M-c:=by linarith
 have hQ':0<=y114 1 M g a b c h:=by
  unfold y273 y288 at hQ;simpa [hMd,hgd,had,hbd,hcd] using hQ
 have hWa':(6*g*(M-a)+3*((M-a)-g)*L-3*L^2)/6<=Wa:=by rw [← hda];linarith
 have hWb':(6*g*(M-b)+3*((M-b)-g)*L-3*L^2)/6<=Wb:=by rw [← hdb];linarith
 have hWc':(6*g*(M-c)+3*((M-c)-g)*L-3*L^2)/6<=Wc:=by rw [← hdc];linarith
 have hdiv:0<=y114 1 M g a b c h/(3*M*(g-1)):=div_nonneg hQ' (by positivity)
 have heq:=y261 M g (M-a) (M-b) (M-c) L h (hB0 1 M g a b c) (ne_of_gt hM) (ne_of_gt hg1)
 change y114 1 M g a b c h/(3*M*(g-1))=_-r_rhs_raw M g a b c h at heq
 linarith
lemma y104 (R al be ga h Wa Wb Wc:ℝ)
    (hR:0<=R) (hal:0<=al) (hbe:0<=be) (hga:0<=ga) (hL:2<=6+3*al+2*be+ga+2*R-h)
    (hWa:(3*(5+3*al+2*be+ga+R)*(2+al+R)^2+(2+al+R)^3+(2+al+R)^2)/(6*(6+3*al+2*be+ga+2*R-h))
          +((5+3*al+2*be+ga+R)-(2+al+R)-1)*((2+al+R)*((6+3*al+2*be+ga+2*R-h)-(2+al+R))/((6+3*al+2*be+ga+2*R-h)*((6+3*al+2*be+ga+2*R-h)+2)))<=Wa)
    (hWb:(3*(5+3*al+2*be+ga+R)*(2+al+be+R)^2+(2+al+be+R)^3+(2+al+be+R)^2)/(6*(6+3*al+2*be+ga+2*R-h))
          +((5+3*al+2*be+ga+R)-(2+al+be+R)-1)*((2+al+be+R)*((6+3*al+2*be+ga+2*R-h)-(2+al+be+R))/((6+3*al+2*be+ga+2*R-h)*((6+3*al+2*be+ga+2*R-h)+2)))<=Wb)
    (hWc:(3*(5+3*al+2*be+ga+R)*(2+al+be+ga+R)^2+(2+al+be+ga+R)^3+(2+al+be+ga+R)^2)/(6*(6+3*al+2*be+ga+2*R-h))
          +((5+3*al+2*be+ga+R)-(2+al+be+ga+R)-1)*((2+al+be+ga+R)*((6+3*al+2*be+ga+2*R-h)-(2+al+be+ga+R))/((6+3*al+2*be+ga+2*R-h)*((6+3*al+2*be+ga+2*R-h)+2)))<=Wc)
    (hQ:0<=y275 R al be ga h) :
    let M:=6+3*al+2*be+ga+2*R
    let g:=5+3*al+2*be+ga+R
    let a:=4+2*al+2*be+ga+R
    let b:=4+2*al+be+ga+R
    let c:=4+2*al+be+R
    let B0:=a^2+b^2+c^2-g^2-M-1
    (1+g*(h-1)/(M*(g-1)))*B0-(h-1)*(g-h)/(g-1)<=2*(Wa+Wb+Wc):=by
  change r_rhs R al be ga h<=2*(Wa+Wb+Wc)
  rw [y89]
  set M:=6+3*al+2*be+ga+2*R with hMd
  set g:=5+3*al+2*be+ga+R with hgd
  set a:=4+2*al+2*be+ga+R with had
  set b:=4+2*al+be+ga+R with hbd
  set c:=4+2*al+be+R with hcd
  set L:=M-h with hLd
  have hM:0 < M:=by linarith
  have hg1:0 < g-1:=by linarith
  have hLpos:0 < L:=by linarith
  have hL2:0 < L+2:=by linarith
  have hda:2+al+R=M-a:=by linarith
  have hdb:2+al+be+R=M-b:=by linarith
  have hdc:2+al+be+ga+R=M-c:=by linarith
  have hQ':0<=y128 1 M g a b c h:=by
    unfold y275 y274 at hQ;simpa [hMd,hgd,had,hbd,hcd] using hQ
  have hWa':y304 1 L g (M-a) true/(6*L*(L+2))<=Wa:=by
    have h1:=hWa;rw [hda] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold y304 rsq rcb;simp only [↓reduceIte];field_simp [ne_of_gt hLpos,ne_of_gt (by linarith:0 < L+2)]
  have hWb':y304 1 L g (M-b) true/(6*L*(L+2))<=Wb:=by
    have h1:=hWb;rw [hdb] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold y304 rsq rcb;simp only [↓reduceIte];field_simp [ne_of_gt hLpos,ne_of_gt (by linarith:0 < L+2)]
  have hWc':y304 1 L g (M-c) true/(6*L*(L+2))<=Wc:=by
    have h1:=hWc;rw [hdc] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold y304 rsq rcb;simp only [↓reduceIte];field_simp [ne_of_gt hLpos,ne_of_gt (by linarith:0 < L+2)]
  have hdiv:0<=y128 1 M g a b c h/(3*M*(g-1)*L*(L+2)):=div_nonneg hQ' (by positivity)
  have heq:=y243 M g L h (hB0 1 M g a b c) (y304 1 L g (M-a) true) (y304 1 L g (M-b) true) (y304 1 L g (M-c) true)
    (ne_of_gt hM) (ne_of_gt hg1) (ne_of_gt hLpos) (ne_of_gt (by linarith:0 < L+2))
  change y128 1 M g a b c h/(3*M*(g-1)*L*(L+2))=_-r_rhs_raw M g a b c h at heq
  linarith
lemma y49 (daLe:Bool) (R al be ga h YL Wa Wb Wc:ℝ)
  (hR:0<=R) (hal:0<=al) (hbe:0<=be) (hga:0<=ga) (hL:2<=6+3*al+2*be+ga+2*R-h)
  (hYL:YL<=(6+3*al+2*be+ga+2*R-h)^2)
  (hWa:r_s0v1h (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+R) daLe<=Wa)
  (hWb:r_ex (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+be+R) YL<=Wb)
  (hWc:r_ex (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+be+ga+R) YL<=Wc)
  (hQ:0<=y256 daLe R al be ga h) :
  r_rhs R al be ga h<=2*(Wa+Wb+Wc):=by
 rw [y89]
 set M:=6+3*al+2*be+ga+2*R with hMd
 set g:=5+3*al+2*be+ga+R with hgd
 set a:=4+2*al+2*be+ga+R with had
 set b:=4+2*al+be+ga+R with hbd
 set c:=4+2*al+be+R with hcd
 set L:=M-h with hLd
 have hM:0 < M:=by linarith
 have hg1:0 < g-1:=by linarith
 have hLpos:0 < L:=by linarith
 have hda:2+al+R=M-a:=by linarith
 have hdb:2+al+be+R=M-b:=by linarith
 have hdc:2+al+be+ga+R=M-c:=by linarith
 have hQ':0<=y80 daLe 1 M g a b c h:=by
  unfold y256 y248 at hQ;simpa [hMd,hgd,had,hbd,hcd] using hQ
 have hWa':r_s0v1h L g (M-a) daLe<=Wa:=by rwa [← hda]
 have hWb':r_ex L g (M-b) (L^2)<=Wb:=le_trans (by unfold r_ex;linarith) (by rwa [← hdb]:r_ex L g (M-b) YL<=Wb)
 have hWc':r_ex L g (M-c) (L^2)<=Wc:=le_trans (by unfold r_ex;linarith) (by rwa [← hdc]:r_ex L g (M-c) YL<=Wc)
 have hdiv:0<=y80 daLe 1 M g a b c h/(3*M*(g-1)*L^2):=div_nonneg hQ' (by positivity)
 have heq:=y224 M g (M-b) (M-c) L h (hB0 1 M g a b c) (y280 1 L g (M-a) daLe) (ne_of_gt hM) (ne_of_gt hg1) (ne_of_gt hLpos)
 change y80 daLe 1 M g a b c h/(3*M*(g-1)*L^2) =
  2*(r_s0v1h L g (M-a) daLe+r_ex L g (M-b) (L^2)+r_ex L g (M-c) (L^2))-r_rhs_raw M g a b c h at heq
 linarith
lemma y103 (daLe dbLe:Bool) (R al be ga h YL Wa Wb Wc:ℝ)
  (hR:0<=R) (hal:0<=al) (hbe:0<=be) (hga:0<=ga) (hL:2<=6+3*al+2*be+ga+2*R-h)
  (hYL0:0<=YL) (hYL:YL<=(6+3*al+2*be+ga+2*R-h)^2)
  (hWa:r_s0v2 (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+R) YL daLe<=Wa)
  (hWb:r_s0v2 (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+be+R) YL dbLe<=Wb)
  (hWc:r_ex (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+be+ga+R) YL<=Wc)
  (hQ0:0<=y290 daLe dbLe false R al be ga h)
  (hQL:0<=y290 daLe dbLe true  R al be ga h) :
  r_rhs R al be ga h<=2*(Wa+Wb+Wc):=by
 rw [y89]
 set M:=6+3*al+2*be+ga+2*R with hMd
 set g:=5+3*al+2*be+ga+R with hgd
 set a:=4+2*al+2*be+ga+R with had
 set b:=4+2*al+be+ga+R with hbd
 set c:=4+2*al+be+R with hcd
 set L:=M-h with hLd
 have hM:0 < M:=by linarith
 have hg1:0 < g-1:=by linarith
 have hLpos:0 < L:=by linarith
 have hda:2+al+R=M-a:=by linarith
 have hdb:2+al+be+R=M-b:=by linarith
 have hdc:2+al+be+ga+R=M-c:=by linarith
 have hQ0':0<=y137 daLe dbLe false 1 M g a b c h:=by
  unfold y290 y289 at hQ0;simpa [hMd,hgd,had,hbd,hcd] using hQ0
 have hQL':0<=y137 daLe dbLe true 1 M g a b c h:=by
  unfold y290 y289 at hQL;simpa [hMd,hgd,had,hbd,hcd] using hQL
 have hWa':r_s0v2 L g (M-a) YL daLe<=Wa:=by rwa [← hda]
 have hWb':r_s0v2 L g (M-b) YL dbLe<=Wb:=by rwa [← hdb]
 have hWc':r_ex L g (M-c) YL<=Wc:=by rwa [← hdc]
 have hcomb:0<=((L^2-YL)*y137 daLe dbLe false 1 M g a b c h+YL*y137 daLe dbLe true 1 M g a b c h)/(6*M*(g-1)*L^4):=by
  refine div_nonneg (add_nonneg (mul_nonneg (by linarith) hQ0') (mul_nonneg hYL0 hQL')) (by positivity)
 have heq:=y266 M g (M-a) (M-b) (M-c) L h (hB0 1 M g a b c)
  (y286 1 L g (M-a) daLe) (y286 1 L g (M-b) dbLe) YL (ne_of_gt hM) (ne_of_gt hg1) (ne_of_gt hLpos)
 change ((L^2-YL)*y137 daLe dbLe false 1 M g a b c h+YL*y137 daLe dbLe true 1 M g a b c h)/(6*M*(g-1)*L^4) =
  2*(r_s0v2 L g (M-a) YL daLe+r_s0v2 L g (M-b) YL dbLe+r_ex L g (M-c) YL)-r_rhs_raw M g a b c h at heq
 linarith
lemma y170 (daLe dbLe:Bool) (R al be ga h Wa Wb Wc:ℝ)
  (hR:0<=R) (hal:0<=al) (hbe:0<=be) (hga:0<=ga) (hL:2<=6+3*al+2*be+ga+2*R-h)
  (hWa:r_s0v1h (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+R) daLe<=Wa)
  (hWb:r_s0v1h (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+be+R) dbLe<=Wb)
  (hWc:r_s0v1h (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+be+ga+R) false<=Wc)
  (hQ:0<=y324 daLe dbLe R al be ga h) :
  r_rhs R al be ga h<=2*(Wa+Wb+Wc):=by
 rw [y89]
 set M:=6+3*al+2*be+ga+2*R with hMd
 set g:=5+3*al+2*be+ga+R with hgd
 set a:=4+2*al+2*be+ga+R with had
 set b:=4+2*al+be+ga+R with hbd
 set c:=4+2*al+be+R with hcd
 set L:=M-h with hLd
 have hM:0 < M:=by linarith
 have hg1:0 < g-1:=by linarith
 have hLpos:0 < L:=by linarith
 have hda:2+al+R=M-a:=by linarith
 have hdb:2+al+be+R=M-b:=by linarith
 have hdc:2+al+be+ga+R=M-c:=by linarith
 have hQ':0<=y216 daLe dbLe 1 M g a b c h:=by
  unfold y324 y319 at hQ;simpa [hMd,hgd,had,hbd,hcd] using hQ
 have hWa':r_s0v1h L g (M-a) daLe<=Wa:=by rwa [← hda]
 have hWb':r_s0v1h L g (M-b) dbLe<=Wb:=by rwa [← hdb]
 have hWc':r_s0v1h L g (M-c) false<=Wc:=by rwa [← hdc]
 have hdiv:0<=y216 daLe dbLe 1 M g a b c h/(3*M*(g-1)*L^2):=div_nonneg hQ' (by positivity)
 have heq:=y302 M g L h (hB0 1 M g a b c)
  (y280 1 L g (M-a) daLe) (y280 1 L g (M-b) dbLe) (y280 1 L g (M-c) false)
  (ne_of_gt hM) (ne_of_gt hg1) (ne_of_gt hLpos)
 change y216 daLe dbLe 1 M g a b c h/(3*M*(g-1)*L^2) =
  2*(r_s0v1h L g (M-a) daLe+r_s0v1h L g (M-b) dbLe+r_s0v1h L g (M-c) false)-r_rhs_raw M g a b c h at heq
 linarith
lemma y118 (daLe dbLe:Bool) (R al be ga h YL Wa Wb Wc:ℝ)
  (hR:0<=R) (hal:0<=al) (hbe:0<=be) (hga:0<=ga) (hL:2<=6+3*al+2*be+ga+2*R-h)
  (hsK:0<=al+be+ga+h-2*R-2)
  (hWa1:r_s0v1h (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+R) daLe<=Wa)
  (hWb1:r_s0v1h (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+be+R) dbLe<=Wb)
  (hWc3:r_s3v1h (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+be+ga+R) YL<=Wc)
  (hWa2:r_s0v2 (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+R) YL daLe<=Wa)
  (hWb2:r_s0v2 (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+be+R) YL dbLe<=Wb)
  (hWc2:r_s2v1h (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+be+ga+R) YL<=Wc)
  (hQ:0<=y315 daLe dbLe R al be ga h) :
  r_rhs R al be ga h<=2*(Wa+Wb+Wc):=by
 rw [y89]
 set M:=6+3*al+2*be+ga+2*R with hMd
 set g:=5+3*al+2*be+ga+R with hgd
 set a:=4+2*al+2*be+ga+R with had
 set b:=4+2*al+be+ga+R with hbd
 set c:=4+2*al+be+R with hcd
 set L:=M-h with hLd
 have hM:0 < M:=by linarith
 have hg1:0 < g-1:=by linarith
 have hLpos:0 < L:=by linarith
 have hda:2+al+R=M-a:=by linarith
 have hdb:2+al+be+R=M-b:=by linarith
 have hdc:2+al+be+ga+R=M-c:=by linarith
 have hsK':0<=2*g-(M-a)-(M-b)-L-2*1:=by linarith
 have hQ':0<=y183 daLe dbLe 1 M g a b c h:=by
  unfold y315 y305 at hQ;simpa [hMd,hgd,had,hbd,hcd] using hQ
 have hWa1':r_s0v1h L g (M-a) daLe<=Wa:=by rwa [← hda]
 have hWb1':r_s0v1h L g (M-b) dbLe<=Wb:=by rwa [← hdb]
 have hWc3':r_s3v1h L g (M-c) YL<=Wc:=by rwa [← hdc]
 have hWa2':r_s0v2 L g (M-a) YL daLe<=Wa:=by rwa [← hda]
 have hWb2':r_s0v2 L g (M-b) YL dbLe<=Wb:=by rwa [← hdb]
 have hWc2':r_s2v1h L g (M-c) YL<=Wc:=by rwa [← hdc]
 set fB:=2*(r_s0v1h L g (M-a) daLe+r_s0v1h L g (M-b) dbLe+r_s3v1h L g (M-c) YL)-r_rhs_raw M g a b c h with hfBd
 set fK:=2*(r_s0v2 L g (M-a) YL daLe+r_s0v2 L g (M-b) YL dbLe+r_s2v1h L g (M-c) YL)-r_rhs_raw M g a b c h with hfKd
 have hId0:=y278 M g (M-a) (M-b) L h (hB0 1 M g a b c)
  (y280 1 L g (M-a) daLe) (y280 1 L g (M-b) dbLe) (y230 1 L g (M-c))
  (y286 1 L g (M-a) daLe) (y286 1 L g (M-b) dbLe) (y234 1 L g (M-c))
  YL (ne_of_gt hM) (ne_of_gt hg1) (ne_of_gt hLpos)
 have hId:(2*g-(M-a)-(M-b)-L-2*1)*(3*M*(g-1)*L^2*fB)+L*(6*M*(g-1)*L^2*fK) =
   y183 daLe dbLe 1 M g a b c h:=by
  simpa only [fB,fK,y183,r_s0v1h,r_s0v2,r_s2v1h,r_s3v1h,y331,r_rhs_raw,rsq,<-hLd] using hId0
 have hC:0 < 3*M*(g-1)*L^2:=by positivity
 have hC2:0 < 6*M*(g-1)*L^2:=by positivity
 have hD:0<=2*(Wa+Wb+Wc)-r_rhs_raw M g a b c h:=by
  by_contra hneg
  push Not at hneg
  have hfB:fB < 0:=by linarith
  have hfK:fK < 0:=by linarith
  have h1:(2*g-(M-a)-(M-b)-L-2*1)*(3*M*(g-1)*L^2*fB)<=0 :=
   mul_nonpos_of_nonneg_of_nonpos hsK' (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hC) (le_of_lt hfB))
  have h2:L*(6*M*(g-1)*L^2*fK) < 0 :=
   mul_neg_of_pos_of_neg hLpos (mul_neg_of_pos_of_neg hC2 hfK)
  linarith
 linarith
lemma y181 (daLe dbLe:Bool) (R al be ga h YL Wa Wb Wc:ℝ)
    (hR:0<=R) (hal:0<=al) (hbe:0<=be) (hga:0<=ga) (hL:2<=6+3*al+2*be+ga+2*R-h)
    (hsK:al+be+ga+h-2*R-2<=0)
    (hWa:r_s0v2 (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+R) YL daLe<=Wa)
    (hWb:r_s0v2 (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+be+R) YL dbLe<=Wb)
    (hWc1:r_s2v1h (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+be+ga+R) YL<=Wc)
    (hWc2:r_s2v2  (6+3*al+2*be+ga+2*R-h) (5+3*al+2*be+ga+R) (2+al+be+ga+R) YL<=Wc)
    (hQ:0<=y253 daLe dbLe R al be ga h) :
    r_rhs R al be ga h<=2*(Wa+Wb+Wc):=by
  rw [y89]
  set M:=6+3*al+2*be+ga+2*R with hMd
  set g:=5+3*al+2*be+ga+R with hgd
  set a:=4+2*al+2*be+ga+R with had
  set b:=4+2*al+be+ga+R with hbd
  set c:=4+2*al+be+R with hcd
  set L:=M-h with hLd
  have hM:0 < M:=by linarith
  have hg1:0 < g-1:=by linarith
  have hLpos:0 < L:=by linarith
  have hda:2+al+R=M-a:=by linarith
  have hdb:2+al+be+R=M-b:=by linarith
  have hdc:2+al+be+ga+R=M-c:=by linarith
  have hsK':2*g-(M-a)-(M-b)-L-2*1<=0:=by linarith
  have hsC':0 < 3*g-(M-a)-(M-b)-(M-c)-2:=by linarith
  have hQ':0<=y81 daLe dbLe 1 M g a b c h:=by
    unfold y253 y231 at hQ;simpa [hMd,hgd,had,hbd,hcd] using hQ
  have hWa':r_s0v2 L g (M-a) YL daLe<=Wa:=by rwa [← hda]
  have hWb':r_s0v2 L g (M-b) YL dbLe<=Wb:=by rwa [← hdb]
  have hWc1':r_s2v1h L g (M-c) YL<=Wc:=by rwa [← hdc]
  have hWc2':r_s2v2 L g (M-c) YL<=Wc:=by rwa [← hdc]
  set Yh:=(6*(M-c)*(L-(M-c))+(2*(M-c)-L)^3)/L with hYhd
  have hbase:0<=y81 daLe dbLe 1 M g a b c h/(6*M*(g-1)*L^2):=div_nonneg hQ' (by positivity)
  by_cases hle:YL<=Yh
  . have heq:=y204 M g (M-a) (M-b) (M-c) L h (hB0 1 M g a b c)
      (y286 1 L g (M-a) daLe) (y286 1 L g (M-b) dbLe) YL (ne_of_gt hM) (ne_of_gt hg1) (ne_of_gt hLpos)
    change 2*(r_s0v2 L g (M-a) YL daLe+r_s0v2 L g (M-b) YL dbLe+r_s2v1h L g (M-c) YL)-r_rhs_raw M g a b c h =
      y81 daLe dbLe 1 M g a b c h/(6*M*(g-1)*L^2)+((2*g-(M-a)-(M-b)-L-2*1)/(6*L))*(YL-Yh) at heq
    have hterm:0<=((2*g-(M-a)-(M-b)-L-2*1)/(6*L))*(YL-Yh) :=
      mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hsK' (by positivity)) (by linarith)
    linarith
  . have heq:=y190 M g (M-a) (M-b) (M-c) L h (hB0 1 M g a b c)
      (y286 1 L g (M-a) daLe) (y286 1 L g (M-b) dbLe) YL (ne_of_gt hM) (ne_of_gt hg1) (ne_of_gt hLpos)
    change 2*(r_s0v2 L g (M-a) YL daLe+r_s0v2 L g (M-b) YL dbLe+r_s2v2 L g (M-c) YL)-r_rhs_raw M g a b c h =
      y81 daLe dbLe 1 M g a b c h/(6*M*(g-1)*L^2)+((3*g-(M-a)-(M-b)-(M-c)-2)/(6*L))*(YL-Yh) at heq
    have hterm:0<=((3*g-(M-a)-(M-b)-(M-c)-2)/(6*L))*(YL-Yh) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
lemma y202 (pa pb pc cerr:Bool) (R al be ga h Wa Wb Wc:ℝ)
  (hR:0<=R) (hal:0<=al) (hbe:0<=be) (hga:0<=ga)
  (_hh2:2<=h) (hL:2<=6+3*al+2*be+ga+2*R-h)
  (_hpa:if pa then h<=2+al else 2+al<=h)
  (_hpb:if pb then h<=2+al+be else 2+al+be<=h)
  (_hpc:if pc then h<=2+al+be+ga else 2+al+be+ga<=h)
  (_hce:if cerr then 2+al+R<=ga else ga<=2+al+R)
  (_hdcL:2+al+be+ga+R<=6+3*al+2*be+ga+2*R-h)
  (_h2dc:6+3*al+2*be+ga+2*R-h < 2*(2+al+be+ga+R))
  (hTrip:(R+h)*(R+h+1)
  +y102 1 (6+3*al+2*be+ga+2*R-h) (6+3*al+2*be+ga) h (2+al+R) (2+al) pa false/(6*(6+3*al+2*be+ga+2*R-h)*((6+3*al+2*be+ga+2*R-h)+2))
  +y102 1 (6+3*al+2*be+ga+2*R-h) (6+3*al+2*be+ga) h (2+al+be+R) (2+al+be) pb false/(6*(6+3*al+2*be+ga+2*R-h)*((6+3*al+2*be+ga+2*R-h)+2))
  +y102 1 (6+3*al+2*be+ga+2*R-h) (6+3*al+2*be+ga) h (2+al+be+ga+R) (2+al+be+ga) pc cerr/(6*(6+3*al+2*be+ga+2*R-h)*((6+3*al+2*be+ga+2*R-h)+2))
  <=Wa+Wb+Wc)
  (hQ:0<=y229 pa pb pc cerr R al be ga h) :
  r_rhs R al be ga h<=2*(Wa+Wb+Wc):=by
 rw [y89]
 set M:=6+3*al+2*be+ga+2*R with hMd
 set g:=5+3*al+2*be+ga+R with hgd
 set a:=4+2*al+2*be+ga+R with had
 set b:=4+2*al+be+ga+R with hbd
 set c:=4+2*al+be+R with hcd
 set L:=M-h with hLd
 have hM:0 < M:=by linarith
 have hg1:0 < g-1:=by linarith
 have hLpos:0 < L:=by linarith
 have hL2:0 < L+2:=by linarith
 have hda:2+al+R=M-a:=by linarith
 have hdb:2+al+be+R=M-b:=by linarith
 have hdc:2+al+be+ga+R=M-c:=by linarith
 have hw:6+3*al+2*be+ga=2*g+2*1-M:=by linarith
 have hQ':0<=y84 pa pb pc cerr 1 M g a b c h R (2*1+al) (2*1+al+be) (2*1+al+be+ga):=by
  unfold y229 y258 at hQ;simpa [hMd,hgd,had,hbd,hcd] using hQ
 have hTrip':(R+h)*(R+h+1)
  +y102 1 L (2*g+2*1-M) h (M-a) (2*1+al) pa false/(6*L*(L+2))
  +y102 1 L (2*g+2*1-M) h (M-b) (2*1+al+be) pb false/(6*L*(L+2))
  +y102 1 L (2*g+2*1-M) h (M-c) (2*1+al+be+ga) pc cerr/(6*L*(L+2))<=Wa+Wb+Wc:=by
  simpa [hda,hdb,hdc,hw,hLd] using hTrip
 have hdiv:0<=y84 pa pb pc cerr 1 M g a b c h R (2*1+al) (2*1+al+be) (2*1+al+be+ga)/(3*M*(g-1)*L*(L+2)) :=
  div_nonneg hQ' (by positivity)
 have heq:=y323 M g L h R (hB0 1 M g a b c)
  (y102 1 L (2*g+2*1-M) h (M-a) (2*1+al) pa false)
  (y102 1 L (2*g+2*1-M) h (M-b) (2*1+al+be) pb false)
  (y102 1 L (2*g+2*1-M) h (M-c) (2*1+al+be+ga) pc cerr)
  (ne_of_gt hM) (ne_of_gt hg1) (ne_of_gt hLpos) (ne_of_gt (by linarith:0 < L+2))
 change y84 pa pb pc cerr 1 M g a b c h R (2*1+al) (2*1+al+be) (2*1+al+be+ga)/(3*M*(g-1)*L*(L+2)) =
  _-r_rhs_raw M g a b c h at heq
 linarith
lemma y1 (L w h d ur:ℝ) (upos cerr:Bool)
    (hL:0 < L) (_hL2:0 < L+2) (_hLd:0<=L-d)
    (hup:if upos then h<=ur else ur<=h)
    (hce:upos=true->if cerr then min d (L-d)<=ur-h else ur-h<=min d (L-d))
    (hmin:cerr=true->min d (L-d)=L-d) :
    let uu:=max 0 (ur-h)
    let cU:=w+ur-2-2*h
    let e:=min d (L-d)
    (if uu=0 then cU*(d^2/(2*L)+d*(L-d)/(L*(L+2)))
     else
       cU*d^2/(2*L)-uu^3/(3*L)+uu^2/(2*L)+uu*(L-uu)/(L*(L+2))
        +(cU-2*uu)*(d*(L-d)/(L*(L+2)))
         - (if uu<=e then 0 else (uu-e)^2*(3*L-4*e-2*uu)/(6*L))) =
    y102 1 L w h d ur upos cerr/(6*L*(L+2)):=by
  intro uu cU e
  cases upos
  . simp only [bFT,↓reduceIte] at hup
    have huu:uu=0:=max_eq_left (by linarith)
    rw [if_pos huu]
    dsimp only [y102,cU,rsq,rcb]
    simp only [Bool.not_false,↓reduceIte]
    field_simp [ne_of_gt hL,ne_of_gt (by linarith:0 < L+2)];ring
  . simp only [↓reduceIte] at hup
    have huu:uu=ur-h:=max_eq_right (by linarith)
    have hce':=hce rfl
    by_cases hz:uu=0
    . rw [if_pos hz]
      have hur:ur=h:=by linarith
      cases cerr
      . dsimp only [y102,cU,rsq,rcb]
        simp only [Bool.not_true,bFT,↓reduceIte,hur,sub_self]
        field_simp [ne_of_gt hL,ne_of_gt (by linarith:0 < L+2)];ring
      . simp only [↓reduceIte] at hce'
        have hm:=hmin rfl
        have hLd_eq:L-d=0:=by linarith
        dsimp only [y102,cU,rsq,rcb]
        simp only [Bool.not_true,bFT,↓reduceIte,hur,sub_self,hLd_eq]
        field_simp [ne_of_gt hL,ne_of_gt (by linarith:0 < L+2)];ring
    . rw [if_neg hz]
      cases cerr
      . simp only [bFT,↓reduceIte] at hce'
        rw [if_pos (by dsimp only [e];linarith:uu<=e)]
        rw [huu]
        dsimp only [y102,cU,rsq,rcb]
        simp only [Bool.not_true,bFT,↓reduceIte]
        field_simp [ne_of_gt hL,ne_of_gt (by linarith:0 < L+2)];ring
      . simp only [↓reduceIte] at hce'
        have hm:=hmin rfl
        by_cases heq:uu=e
        . rw [if_pos (le_of_eq heq)]
          have hsub0:ur-h-(L-d)=0:=by dsimp only [e] at heq;linarith
          dsimp only [y102,cU,rsq,rcb]
          simp only [Bool.not_true,bFT,↓reduceIte,hsub0]
          rw [huu]
          field_simp [ne_of_gt hL,ne_of_gt (by linarith:0 < L+2)];ring
        . have hlt:e < uu:=lt_of_le_of_ne (by dsimp only [e];linarith) (Ne.symm heq)
          rw [if_neg (not_le_of_gt hlt)]
          dsimp only [y102,cU,e,rsq,rcb]
          rw [hm,huu]
          simp only [Bool.not_true,bFT,↓reduceIte]
          field_simp [ne_of_gt hL,ne_of_gt (by linarith:0 < L+2)];ring
end OMA.P_arxiv_2405_01166.H2Poly
namespace OMA.P_arxiv_2405_01166.H2Poly
open OMA.P_arxiv_2405_01166.Kronecker
open OMA.P_arxiv_2405_01166.Kronecker.PExpr
lemma y147 {a b c d e:ℝ} (ha:0<=a) (hb:0<=b) (hc:0<=c) (hd:0<=d) (he:0<=e) :
  ∀ i:Fin 5,0<=(![a,b,c,d,e]:Fin 5->ℝ) i:=by
 intro i;fin_cases i <;> assumption
lemma y145 {a b c d:ℝ} (ha:0<=a) (hb:0<=b) (hc:0<=c) (hd:0<=d) :
  ∀ i:Fin 4,0<=(![a,b,c,d]:Fin 4->ℝ) i:=by
 intro i;fin_cases i <;> assumption
lemma y205 {R al be ga h:ℝ} (hR:0<=R) (hbe:0<=be) (hga:0<=ga)
    (hlo:5+2*al+2*be+ga+R<=h) (hhi:h<=5+3*al+2*be+ga+R) :
    0<=y273 R al be ga h:=by
  set t:=h-(5+2*al+2*be+ga+R) with _t
  set ap:=al-t with _ap
  have h0:=y7 y279 5 32 y244 ![R,t,ap,be,ga] (y147 hR (by linarith) (by linarith) hbe hga)
  rw [y279,y148] at h0;simp at h0
  exact y98 (W:=1) (by positivity) (by simp) (by simp)
    (by (dsimp [t,ap];ring)) (by simp) (by simp)
    (by (dsimp [t,ap];ring)) h0
lemma y193 {R al be ga h:ℝ} (hR:0<=R) (hbe:0<=be) (hga:0<=ga)
    (hlo:2<=h) (hhi:h<=2+al-ga) :
    0<=y275 R al be ga h:=by
  set t:=h-2 with _t
  set ap:=al-ga-t with _ap
  have h0:=y7 y276 7 40 y241 ![R,ga,be,t,ap] (y147 hR hga hbe (by linarith) (by linarith))
  rw [y276,y132] at h0;simp at h0
  exact y107 (W:=1) (by positivity) (by simp) (by simp)
    (by (dsimp [t,ap];ring)) (by simp) (by simp)
    (by (dsimp [t,ap];ring)) h0
lemma y72 {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al) (hga:0<=ga)
    (hbe:al+R+3<=be) (hlo:5+2*al+be+ga+R<=h) (hhi:h<=2+al+2*be+ga) :
    0<=y256 true R al be ga h:=by
  apply y46 hlo hhi (fun h=>y256 true R al be ga h) (by apply y47;all_goals fun_prop)
  intro v hv
  set bp:=be-(al+R+3) with _bp
  have h0:=y7 y188 7 48 y122 ![R,al,bp,ga,v] (y147 hR hal (by linarith) hga hv)
  rw [y188,y108] at h0;simp at h0
  exact y64 (W:=1+v) (by linarith) (by simp) (by simp) (by simp)
    (by (dsimp [bp];ring)) (by simp)
    (by (dsimp [bp];field_simp [show (1:ℝ)+v≠0 by linarith];ring)) h0
lemma y61 {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al) (hga:0<=ga)
    (hbe:al+R+3<=be) (hlo:2+al+2*be+ga<=h) (hhi:h<=4+2*al+2*be+ga+R) :
    0<=y256 false R al be ga h:=by
  apply y46 hlo hhi (fun h=>y256 false R al be ga h) (by apply y47;all_goals fun_prop)
  intro v hv
  set bp:=be-(al+R+3) with _bp
  have h0:=y7 y153 7 48 y83 ![R,al,bp,ga,v] (y147 hR hal (by linarith) hga hv)
  rw [y153,y108] at h0;simp at h0
  exact y64 (W:=1+v) (by linarith) (by simp) (by simp) (by simp)
    (by (dsimp [bp];ring)) (by simp)
    (by (dsimp [bp];field_simp [show (1:ℝ)+v≠0 by linarith];ring)) h0
lemma y66 {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al) (hga:0<=ga)
    (hbe1:1<=be) (hbe2:be<=al+R+3)
    (hlo:5+2*al+be+ga+R<=h) (hhi:h<=4+2*al+2*be+ga+R) :
    0<=y256 false R al be ga h:=by
  apply y46 hlo hhi (fun h=>y256 false R al be ga h) (by apply y47;all_goals fun_prop)
  intro v hv
  apply y46 hbe1 hbe2 (fun be=>y256 false R al be ga ((5+2*al+be+ga+R+v*(4+2*al+2*be+ga+R))/(1+v)))
    (by apply y47;all_goals fun_prop)
  intro v2 hv2
  have h0:=y7 y135 7 48 y106 ![R,al,ga,v,v2] (y147 hR hal hga hv hv2)
  rw [y135,y108] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  exact y64 (W:=(1+v)*(1+v2)) (by positivity)
    (by simp) (by simp) (by simp)
    (by field_simp [h2];all_goals ring) (by simp)
    (by (field_simp [h1,h2];ring)) h0
lemma y79 (yL2:Bool) {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al) (hbe:0<=be)
    (hga:al+be+R+3<=ga) (hlo:5+2*al+be+R<=h) (hhi:h<=2+al+ga) :
    0<=y290 true true yL2 R al be ga h:=by
  apply y46 hlo hhi (fun h=>y290 true true yL2 R al be ga h) (by apply y86;all_goals fun_prop)
  intro v hv
  set k:=ga-(al+be+R+3) with _k
  have hok:certPoly (y184 yL2) 7 48=true:=by cases yL2;exact y57;exact y37
  have h0:=y7 (y184 yL2) 7 48 hok ![R,al,be,k,v] (y147 hR hal hbe (by linarith) hv)
  rw [y184,y126] at h0;simp at h0
  exact y91 (W:=1+v) (by linarith) (by simp) (by simp) (by simp)
    (by simp) (by (dsimp [k];ring))
    (by (dsimp [k];field_simp [show (1:ℝ)+v≠0 by linarith];ring)) h0
lemma y42 (yL2:Bool) {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al)
    (hbe0:0<=be) (hbe2:be<=al+R+2) (hga:al+be+R+3<=ga)
    (hlo:2+al+ga<=h) (hhi:h<=2+al+2*be+ga) :
    0<=y290 true false yL2 R al be ga h:=by
  apply y46 hlo hhi (fun h=>y290 true false yL2 R al be ga h) (by apply y86;all_goals fun_prop)
  intro v hv
  set k:=ga-(al+be+R+3) with _k
  have hgaeq:ga=al+be+R+3+k:=by dsimp [k];ring
  rw [hgaeq]
  apply y46 hbe0 hbe2
    (fun be=>y290 true false yL2 R al be (al+be+R+3+k)
      ((2+al+(al+be+R+3+k)+v*(2+al+2*be+(al+be+R+3+k)))/(1+v)))
    (by apply y86;all_goals fun_prop)
  intro v2 hv2
  have hok:certPoly (y140 yL2) 7 56=true:=by cases yL2;exact y41;exact y29
  have h0:=y7 (y140 yL2) 7 56 hok ![R,al,k,v,v2] (y147 hR hal (by linarith) hv hv2)
  rw [y140,y126] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  exact y91 (W:=(1+v)*(1+v2)) (by positivity) (by simp) (by simp) (by simp)
    (by field_simp [h2];all_goals ring) (by (field_simp [h2];ring))
    (by (field_simp [h1,h2];ring)) h0
lemma y50 (yL2:Bool) {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al)
    (hbe:al+R+2<=be) (hga:al+be+R+3<=ga)
    (hlo:2+al+ga<=h) (hhi:h<=4+2*al+be+ga+R) :
    0<=y290 true false yL2 R al be ga h:=by
  apply y46 hlo hhi (fun h=>y290 true false yL2 R al be ga h) (by apply y86;all_goals fun_prop)
  intro v hv
  set bp:=be-(al+R+2) with _bp
  set k:=ga-(al+be+R+3) with _k
  have hok:certPoly (y136 yL2) 7 56=true:=by cases yL2;exact y39;exact y22
  have h0:=y7 (y136 yL2) 7 56 hok ![R,al,bp,k,v] (y147 hR hal (by linarith) (by linarith) hv)
  rw [y136,y126] at h0;simp at h0
  exact y91 (W:=1+v) (by linarith) (by simp) (by simp) (by simp)
    (by (dsimp [bp];ring)) (by (dsimp [bp,k];ring))
    (by (dsimp [bp,k];field_simp [show (1:ℝ)+v≠0 by linarith];ring)) h0
lemma y59 (yL2:Bool) {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al)
    (hbe0:0<=be) (hbe2:be<=al+R+2)
    (hga1:al+R+3-be<=ga) (hga2:ga<=al+be+R+3)
    (hlo:5+2*al+be+R<=h) (hhi:h<=2+al+2*be+ga) :
    0<=y290 true false yL2 R al be ga h:=by
  apply y46 hlo hhi (fun h=>y290 true false yL2 R al be ga h) (by apply y86;all_goals fun_prop)
  intro v hv
  apply y46 hga1 hga2
    (fun ga=>y290 true false yL2 R al be ga ((5+2*al+be+R+v*(2+al+2*be+ga))/(1+v)))
    (by apply y86;all_goals fun_prop)
  intro v2 hv2
  apply y46 hbe0 hbe2
    (fun be=>y290 true false yL2 R al be ((al+R+3-be+v2*(al+be+R+3))/(1+v2))
      ((5+2*al+be+R+v*(2+al+2*be+(al+R+3-be+v2*(al+be+R+3))/(1+v2)))/(1+v)))
    (by apply y86;all_goals fun_prop)
  intro v3 hv3
  have hok:certPoly (y120 yL2) 7 64=true:=by cases yL2;exact y33;exact y27
  have h0:=y7 (y120 yL2) 7 64 hok ![R,al,v,v2,v3] (y147 hR hal hv hv2 hv3)
  rw [y120,y126] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  have h3:(1:ℝ)+v3≠0:=by linarith
  exact y91 (W:=(1+v)*((1+v2)*(1+v3))) (by positivity)
    (by simp) (by simp) (by simp)
    (by field_simp [h3];all_goals ring)
    (by (field_simp [h2,h3];ring))
    (by (field_simp [h1,h2,h3];ring)) h0
lemma y60 (yL2:Bool) {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al)
    (hbe:al+R+2<=be) (hga1:1<=ga) (hga2:ga<=al+be+R+3)
    (hlo:5+2*al+be+R<=h) (hhi:h<=4+2*al+be+ga+R) :
    0<=y290 true false yL2 R al be ga h:=by
  apply y46 hlo hhi (fun h=>y290 true false yL2 R al be ga h) (by apply y86;all_goals fun_prop)
  intro v hv
  apply y46 hga1 hga2
    (fun ga=>y290 true false yL2 R al be ga ((5+2*al+be+R+v*(4+2*al+be+ga+R))/(1+v)))
    (by apply y86;all_goals fun_prop)
  intro v2 hv2
  set bp:=be-(al+R+2) with _bp
  have hok:certPoly (y121 yL2) 7 56=true:=by cases yL2;exact y31;exact y26
  have h0:=y7 (y121 yL2) 7 56 hok ![R,al,bp,v,v2] (y147 hR hal (by linarith) hv hv2)
  rw [y121,y126] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  exact y91 (W:=(1+v)*(1+v2)) (by positivity)
    (by simp) (by simp) (by simp)
    (by (dsimp [bp];ring))
    (by (dsimp [bp];field_simp [h2];ring))
    (by (dsimp [bp];field_simp [h1,h2];ring)) h0
lemma y55 (yL2:Bool) {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al)
    (hbe0:0<=be) (hbe2:be<=al+R+2) (hga:al+R+3-be<=ga)
    (hlo:2+al+2*be+ga<=h) (hhi:h<=4+2*al+be+ga+R) :
    0<=y290 false false yL2 R al be ga h:=by
  apply y46 hlo hhi (fun h=>y290 false false yL2 R al be ga h) (by apply y86;all_goals fun_prop)
  intro v hv
  set k:=ga-(al+R+3-be) with _k
  have hgaeq:ga=al+R+3-be+k:=by dsimp [k];ring
  rw [hgaeq]
  apply y46 hbe0 hbe2
    (fun be=>y290 false false yL2 R al be (al+R+3-be+k)
      ((2+al+2*be+(al+R+3-be+k)+v*(4+2*al+be+(al+R+3-be+k)+R))/(1+v)))
    (by apply y86;all_goals fun_prop)
  intro v2 hv2
  have hok:certPoly (y129 yL2) 7 56=true:=by cases yL2;exact y36;exact y25
  have h0:=y7 (y129 yL2) 7 56 hok ![R,al,k,v,v2] (y147 hR hal (by linarith) hv hv2)
  rw [y129,y126] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  exact y91 (W:=(1+v)*(1+v2)) (by positivity)
    (by simp) (by simp) (by simp)
    (by field_simp [h2];all_goals ring) (by (field_simp [h2];ring))
    (by (field_simp [h1,h2];ring)) h0
lemma y63 (yL2:Bool) {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al)
    (hbe0:0<=be) (hbe2:be<=al+R+2)
    (hga1:1<=ga) (hga2:ga<=al+R+3-be)
    (hlo:5+2*al+be+R<=h) (hhi:h<=4+2*al+be+ga+R) :
    0<=y290 false false yL2 R al be ga h:=by
  apply y46 hlo hhi (fun h=>y290 false false yL2 R al be ga h) (by apply y86;all_goals fun_prop)
  intro v hv
  apply y46 hga1 hga2
    (fun ga=>y290 false false yL2 R al be ga ((5+2*al+be+R+v*(4+2*al+be+ga+R))/(1+v)))
    (by apply y86;all_goals fun_prop)
  intro v2 hv2
  apply y46 hbe0 hbe2
    (fun be=>y290 false false yL2 R al be ((1+v2*(al+R+3-be))/(1+v2))
      ((5+2*al+be+R+v*(4+2*al+be+(1+v2*(al+R+3-be))/(1+v2)+R))/(1+v)))
    (by apply y86;all_goals fun_prop)
  intro v3 hv3
  have hok:certPoly (y149 yL2) 7 64=true:=by cases yL2;exact y38;exact y23
  have h0:=y7 (y149 yL2) 7 64 hok ![R,al,v,v2,v3] (y147 hR hal hv hv2 hv3)
  rw [y149,y126] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  have h3:(1:ℝ)+v3≠0:=by linarith
  exact y91 (W:=(1+v)*((1+v2)*(1+v3))) (by positivity)
    (by simp) (by simp) (by simp)
    (by field_simp [h3];all_goals ring)
    (by field_simp [h2,h3];all_goals ring)
    (by (field_simp [h1,h2,h3];ring)) h0
lemma y312 {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al) (hbe:0<=be)
    (hga:2*R+2*al+3*be+7<=ga) (hlo:2<=h) (hhi:h<=4+2*al+be+R) :
    0<=y315 true true R al be ga h:=by
  apply y46 hlo hhi (fun h=>y315 true true R al be ga h) (by apply y125;all_goals fun_prop)
  intro v hv
  set k:=ga-(2*R+2*al+3*be+7) with _k
  have h0:=y7 y330 8 56 y326 ![R,al,be,k,v] (y147 hR hal hbe (by linarith) hv)
  rw [y330,y165] at h0;simp at h0
  exact y117 (W:=1+v) (by linarith) (by simp) (by simp) (by simp)
    (by simp) (by (dsimp [k];ring))
    (by field_simp [show (1:ℝ)+v≠0 by linarith];all_goals ring) h0
lemma y218 {R al be ga h:ℝ} (hal:0<=al) (hbe:0<=be)
    (ht1:7/2+2*al+be+ga/2<=h)
    (hR:7/4+3/2*al+3/2*be+11/4*ga+5/2*(h-(7/2+2*al+be+ga/2))<=R)
    (hga:3+2*al+2*be+2*(h-(7/2+2*al+be+ga/2))<=ga) :
    0<=y324 true true R al be ga h:=by
  set t1:=h-(7/2+2*al+be+ga/2) with _t1
  set k:=(ga-(3+2*al+2*be+2*t1))/2 with _k
  set rp:=R-(7/4+3/2*al+3/2*be+11/4*ga+5/2*t1) with _rp
  have h0:=y7 y271 7 64 y251 ![al,be,t1,k,rp]
    (y147 hal hbe (by linarith) (by linarith) (by linarith))
  rw [y271,y197] at h0;simp at h0
  exact y178 (W:=4) (by positivity) (by simp)
    (by (dsimp [t1,k,rp];ring)) (by simp) (by simp)
    (by (dsimp [t1,k];ring)) (by (dsimp [t1,k];ring)) h0
lemma y186 {R al be ga h:ℝ} (hal:0<=al)
    (ht1:7/2+2*al+be+ga/2<=h)
    (hR:7/4+3/2*al+3/2*be+11/4*ga+5/2*(h-(7/2+2*al+be+ga/2))<=R)
    (hga:3+2*al+2*(h-(7/2+2*al+be+ga/2))<=ga)
    (hbe:(ga-(3+2*al+2*(h-(7/2+2*al+be+ga/2))))/2<=be) :
    0<=y324 true false R al be ga h:=by
  set t1:=h-(7/2+2*al+be+ga/2) with _t1
  set k:=(ga-(3+2*al+2*t1))/2 with _k
  set bp:=be-k with _bp
  set rp:=R-(7/4+3/2*al+3/2*be+11/4*ga+5/2*t1) with _rp
  have h0:=y7 y242 7 64 y212 ![al,t1,k,bp,rp]
    (y147 hal (by linarith) (by linarith) (by linarith) (by linarith))
  rw [y242,y197] at h0;simp at h0
  exact y178 (W:=4) (by positivity) (by simp)
    (by (dsimp [t1,k,bp,rp];ring)) (by simp)
    (by (dsimp [t1,k,bp];ring)) (by (dsimp [t1,k];ring))
    (by (dsimp [t1,k,bp];ring)) h0
lemma y175 {R al be ga h:ℝ} (hal:0<=al) (hga0:0<=ga)
    (ht1:7/2+2*al+be+ga/2<=h)
    (hR:7/4+3/2*al+3/2*be+11/4*ga+5/2*(h-(7/2+2*al+be+ga/2))<=R)
    (hga:ga<=3+2*al+2*(h-(7/2+2*al+be+ga/2)))
    (hbe:3/2+al+(h-(7/2+2*al+be+ga/2))-ga/2<=be) :
    0<=y324 true false R al be ga h:=by
  set t1:=h-(7/2+2*al+be+ga/2) with _t1
  set bp:=be-(3/2+al+t1-ga/2) with _bp
  set rp:=R-(7/4+3/2*al+3/2*be+11/4*ga+5/2*t1) with _rp
  have hReq:R=7/4+3/2*al+3/2*(3/2+al+t1-ga/2+bp)+11/4*ga+5/2*t1+rp:=by dsimp [t1,bp,rp];ring
  have hbeq:be=3/2+al+t1-ga/2+bp:=by dsimp [t1,bp];ring
  have hheq:h=7/2+2*al+(3/2+al+t1-ga/2+bp)+ga/2+t1:=by dsimp [t1,bp];ring
  rw [hReq,hbeq,hheq]
  apply y46 hga0 (by linarith:ga<=3+2*al+2*t1)
    (fun ga=>y324 true false
      (7/4+3/2*al+3/2*(3/2+al+t1-ga/2+bp)+11/4*ga+5/2*t1+rp)
      al (3/2+al+t1-ga/2+bp) ga (7/2+2*al+(3/2+al+t1-ga/2+bp)+ga/2+t1))
    (by apply y179;all_goals fun_prop)
  intro v hv
  have h0:=y7 y237 7 64 y195 ![al,t1,bp,rp,v]
    (y147 hal (by linarith) (by linarith) (by linarith) hv)
  rw [y237,y197] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  exact y178 (W:=4*(1+v)) (by positivity) (by simp)
    (by (field_simp [h1];ring)) (by simp)
    (by (field_simp [h1];ring)) (by field_simp [h1];all_goals ring)
    (by (field_simp [h1];ring)) h0
lemma y219 {R al be ga h:ℝ} (hal:0<=al) (hbe0:0<=be) (hga0:0<=ga)
    (ht1:7/2+2*al+be+ga/2<=h)
    (hR:7/4+3/2*al+3/2*be+11/4*ga+5/2*(h-(7/2+2*al+be+ga/2))<=R)
    (hsum:be+ga/2<=3/2+al+(h-(7/2+2*al+be+ga/2))) :
    0<=y324 false false R al be ga h:=by
  set t1:=h-(7/2+2*al+be+ga/2) with _t1
  set rp:=R-(7/4+3/2*al+3/2*be+11/4*ga+5/2*t1) with _rp
  have hReq:R=7/4+3/2*al+3/2*be+11/4*ga+5/2*t1+rp:=by dsimp [t1,rp];ring
  have hheq:h=7/2+2*al+be+ga/2+t1:=by dsimp [t1];ring
  rw [hReq,hheq]
  set g2:=ga/2 with _g2
  have hga2:ga=2*g2:=by dsimp [g2];ring
  rw [hga2]
  apply y10 (S:=3/2+al+t1) (by linarith) hbe0 (by linarith:0<=g2) (by linarith:be+g2<=3/2+al+t1)
    (fun be g2=>y324 false false
      (7/4+3/2*al+3/2*be+11/4*(2*g2)+5/2*t1+rp)
      al be (2*g2) (7/2+2*al+be+g2+t1))
    (by apply y179;all_goals fun_prop)
  intro w1 w2 hw1 hw2
  have h0:=y7 y300 7 64 y262 ![al,t1,rp,w1,w2]
    (y147 hal (by linarith) (by linarith) hw1 hw2)
  rw [y300,y197] at h0;simp at h0
  have hw:(1:ℝ)+w1+w2≠0:=by linarith
  exact y178 (W:=4*(1+w1+w2)) (by positivity) (by simp)
    (by (field_simp [hw];ring)) (by simp)
    (by (field_simp [hw];ring)) (by field_simp [hw];all_goals ring)
    (by (field_simp [hw];ring)) h0
lemma y217 {R al be ga h:ℝ} (hal:0<=al) (hbe:0<=be) (hga:0<=ga)
    (ht2:6+5*al+3*be+ga<=h)
    (hR1:h-(4+2*al+be)<=R)
    (hR2:R<=7/4+3/2*al+3/2*be+11/4*ga+5/2*(h-(7/2+2*al+be+ga/2))) :
    0<=y253 false false R al be ga h:=by
  set t2:=h-(6+5*al+3*be+ga) with _t2
  have hR1':2+3*al+2*be+ga+t2<=R:=by dsimp [t2];linarith
  have hR2':R<=8+9*al+13/2*be+4*ga+5/2*t2:=by dsimp [t2];linarith
  apply y46 hR1' hR2' (fun R=>y253 false false R al be ga h) (by apply y53;all_goals fun_prop)
  intro v hv
  have h0:=y7 y296 7 64 y239 ![al,be,ga,t2,v]
    (y147 hal hbe hga (by linarith) hv)
  rw [y296,y100] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  exact y43 (W:=2*(1+v)) (by positivity) (by simp)
    (by (field_simp [h1];ring)) (by simp) (by simp) (by simp)
    (by (dsimp [t2];ring)) h0
lemma y160 {R al be ga h:ℝ} (hal:0<=al) (hbe:0<=be)
    (ht1:7/2+2*al+be+ga/2<=h)
    (hR1:3/4+3/2*al+be+3/4*ga+1/2*(h-(7/2+2*al+be+ga/2))<=R)
    (hR2:R<=7/4+3/2*al+3/2*be+11/4*ga+5/2*(h-(7/2+2*al+be+ga/2)))
    (hga:3+2*al+2*be+2*(h-(7/2+2*al+be+ga/2))<=ga) :
    0<=y253 true true R al be ga h:=by
  set t1:=h-(7/2+2*al+be+ga/2) with _t1
  set k:=(ga-(3+2*al+2*be+2*t1))/2 with _k
  apply y46 hR1 hR2 (fun R=>y253 true true R al be ga h) (by apply y53;all_goals fun_prop)
  intro v hv
  have h0:=y7 y249 7 72 y192 ![al,be,t1,k,v]
    (y147 hal hbe (by linarith) (by linarith) hv)
  rw [y249,y306,y100] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  exact y43 (W:=4*(1+v)) (by positivity) (by simp)
    (by (dsimp [t1,k];field_simp [h1];ring))
    (by simp) (by simp)
    (by (dsimp [t1,k];ring)) (by (dsimp [t1,k];ring)) h0
lemma y113 {R al be ga h:ℝ} (hal:0<=al)
    (ht1:7/2+2*al+be+ga/2<=h)
    (hR1:3/4+3/2*al+be+3/4*ga+1/2*(h-(7/2+2*al+be+ga/2))<=R)
    (hR2:R<=7/4+3/2*al+3/2*be+11/4*ga+5/2*(h-(7/2+2*al+be+ga/2)))
    (hga:3+2*al+2*(h-(7/2+2*al+be+ga/2))<=ga)
    (hbe:(ga-(3+2*al+2*(h-(7/2+2*al+be+ga/2))))/2<=be) :
    0<=y253 true false R al be ga h:=by
  set t1:=h-(7/2+2*al+be+ga/2) with _t1
  set k:=(ga-(3+2*al+2*t1))/2 with _k
  set bp:=be-k with _bp
  apply y46 hR1 hR2 (fun R=>y253 true false R al be ga h) (by apply y53;all_goals fun_prop)
  intro v hv
  have h0:=y7 y228 7 72 y155 ![al,t1,k,bp,v]
    (y147 hal (by linarith) (by linarith) (by linarith) hv)
  rw [y228,y306,y100] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  exact y43 (W:=4*(1+v)) (by positivity) (by simp)
    (by (dsimp [t1,k,bp];field_simp [h1];ring))
    (by simp) (by (dsimp [t1,k,bp];ring))
    (by (dsimp [t1,k];ring)) (by (dsimp [t1,k,bp];ring)) h0
lemma y124 {R al be ga h:ℝ} (hal:0<=al) (hga0:0<=ga)
    (ht1:7/2+2*al+be+ga/2<=h)
    (hR1:3/4+3/2*al+be+3/4*ga+1/2*(h-(7/2+2*al+be+ga/2))<=R)
    (hR2:R<=7/4+3/2*al+3/2*be+11/4*ga+5/2*(h-(7/2+2*al+be+ga/2)))
    (hga:ga<=3+2*al+2*(h-(7/2+2*al+be+ga/2)))
    (hbe:3/2+al+(h-(7/2+2*al+be+ga/2))-ga/2<=be) :
    0<=y253 true false R al be ga h:=by
  set t1:=h-(7/2+2*al+be+ga/2) with _t1
  set bp:=be-(3/2+al+t1-ga/2) with _bp
  apply y46 hR1 hR2 (fun R=>y253 true false R al be ga h) (by apply y53;all_goals fun_prop)
  intro v hv
  have hbeq:be=3/2+al+t1-ga/2+bp:=by dsimp [t1,bp];ring
  have hheq:h=7/2+2*al+(3/2+al+t1-ga/2+bp)+ga/2+t1:=by dsimp [t1,bp];ring
  rw [hbeq,hheq]
  apply y46 hga0 (by linarith:ga<=3+2*al+2*t1)
    (fun ga=>y253 true false
      ((3/4+3/2*al+(3/2+al+t1-ga/2+bp)+3/4*ga+1/2*t1
       +v*(7/4+3/2*al+3/2*(3/2+al+t1-ga/2+bp)+11/4*ga+5/2*t1))/(1+v))
      al (3/2+al+t1-ga/2+bp) ga (7/2+2*al+(3/2+al+t1-ga/2+bp)+ga/2+t1))
    (by apply y53;all_goals fun_prop)
  intro v2 hv2
  have h0:=y7 y200 7 80 y187 ![al,t1,bp,v,v2]
    (y147 hal (by linarith) (by linarith) hv hv2)
  rw [y200,y306,y100] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  exact y43 (W:=4*(1+v)*(2*(1+v2))) (by positivity)
    (by simp) (by (field_simp [h1,h2];ring))
    (by (ring)) (by (field_simp [h2];ring))
    (by field_simp [h2];all_goals ring) (by (field_simp [h2];ring)) h0
lemma y78 {R al be ga h:ℝ} (hal:0<=al) (hga0:0<=ga)
    (hbe:3/2+al<=be)
    (ht1_lo:be+ga/2-3/2-al<=h-(7/2+2*al+be+ga/2))
    (ht1_hi:h-(7/2+2*al+be+ga/2)<=5/2+3*al+2*be+ga/2)
    (hR1:3/4+3/2*al+be+3/4*ga+1/2*(h-(7/2+2*al+be+ga/2))<=R)
    (hR2:R<=7/4+3/2*al+3/2*be+11/4*ga+5/2*(h-(7/2+2*al+be+ga/2))) :
    0<=y253 false false R al be ga h:=by
  set t1:=h-(7/2+2*al+be+ga/2) with _t1
  set bp:=be-(3/2+al) with _bp
  apply y46 hR1 hR2 (fun R=>y253 false false R al be ga h) (by apply y53;all_goals fun_prop)
  intro v hv
  have hheq:h=7/2+2*al+be+ga/2+t1:=by dsimp [t1];ring
  rw [hheq]
  apply y46 ht1_lo ht1_hi
    (fun t1=>y253 false false
      ((3/4+3/2*al+be+3/4*ga+1/2*t1+v*(7/4+3/2*al+3/2*be+11/4*ga+5/2*t1))/(1+v))
      al be ga (7/2+2*al+be+ga/2+t1))
    (by apply y53;all_goals fun_prop)
  intro v2 hv2
  have h0:=y7 y163 7 80 y123 ![al,bp,ga,v,v2]
    (y147 hal (by linarith) hga0 hv hv2)
  rw [y163,y306,y100] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  exact y43 (W:=4*(1+v)*(2*(1+v2))) (by positivity)
    (by simp) (by (dsimp [bp];field_simp [h1,h2];ring))
    (by (ring)) (by (dsimp [bp];ring))
    (by (ring)) (by (dsimp [bp];field_simp [h2];ring)) h0
lemma y75 {R al be ga h:ℝ} (hal:0<=al) (hbe0:0<=be) (hbe2:be<=3/2+al)
    (hga_lo:3/2+al-be<=ga/2)
    (ht1_lo:be+ga/2-3/2-al<=h-(7/2+2*al+be+ga/2))
    (ht1_hi:h-(7/2+2*al+be+ga/2)<=5/2+3*al+2*be+ga/2)
    (hR1:3/4+3/2*al+be+3/4*ga+1/2*(h-(7/2+2*al+be+ga/2))<=R)
    (hR2:R<=7/4+3/2*al+3/2*be+11/4*ga+5/2*(h-(7/2+2*al+be+ga/2))) :
    0<=y253 false false R al be ga h:=by
  set t1:=h-(7/2+2*al+be+ga/2) with _t1
  set gp:=ga/2-(3/2+al-be) with _gp
  apply y46 hR1 hR2 (fun R=>y253 false false R al be ga h) (by apply y53;all_goals fun_prop)
  intro v hv
  have hheq:h=7/2+2*al+be+ga/2+t1:=by dsimp [t1];ring
  rw [hheq]
  apply y46 ht1_lo ht1_hi
    (fun t1=>y253 false false
      ((3/4+3/2*al+be+3/4*ga+1/2*t1+v*(7/4+3/2*al+3/2*be+11/4*ga+5/2*t1))/(1+v))
      al be ga (7/2+2*al+be+ga/2+t1))
    (by apply y53;all_goals fun_prop)
  intro v2 hv2
  have hgaeq:ga=2*(3/2+al-be+gp):=by dsimp [gp];ring
  rw [hgaeq]
  apply y46 hbe0 hbe2
    (fun be=>y253 false false
      ((3/4+3/2*al+be+3/4*(2*(3/2+al-be+gp))
       +1/2*((be+(2*(3/2+al-be+gp))/2-3/2-al+v2*(5/2+3*al+2*be+(2*(3/2+al-be+gp))/2))/(1+v2))
       +v*(7/4+3/2*al+3/2*be+11/4*(2*(3/2+al-be+gp))
         +5/2*((be+(2*(3/2+al-be+gp))/2-3/2-al+v2*(5/2+3*al+2*be+(2*(3/2+al-be+gp))/2))/(1+v2))))/(1+v))
      al be (2*(3/2+al-be+gp))
      (7/2+2*al+be+(2*(3/2+al-be+gp))/2
       +(be+(2*(3/2+al-be+gp))/2-3/2-al+v2*(5/2+3*al+2*be+(2*(3/2+al-be+gp))/2))/(1+v2)))
    (by apply y53;all_goals fun_prop)
  intro v3 hv3
  have h0:=y7 y180 7 88 y152 ![al,gp,v,v2,v3]
    (y147 hal (by linarith) hv hv2 hv3)
  rw [y180,y306,y100] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  have h3:(1:ℝ)+v3≠0:=by linarith
  exact y43 (W:=4*(1+v)*((1+v2)*(2*(1+v3)))) (by positivity)
    (by simp) (by (field_simp [h1,h2,h3];ring))
    (by (ring)) (by field_simp [h3];all_goals ring)
    (by (field_simp [h3];ring)) (by (field_simp [h2,h3];ring)) h0
lemma y119 {R al be ga h:ℝ} (hal:0<=al) (hbe0:0<=be) (hga0:0<=ga)
    (hsum:be+ga/2<=3/2+al)
    (ht1_lo:0<=h-(7/2+2*al+be+ga/2))
    (ht1_hi:h-(7/2+2*al+be+ga/2)<=5/2+3*al+2*be+ga/2)
    (hR1:3/4+3/2*al+be+3/4*ga+1/2*(h-(7/2+2*al+be+ga/2))<=R)
    (hR2:R<=7/4+3/2*al+3/2*be+11/4*ga+5/2*(h-(7/2+2*al+be+ga/2))) :
    0<=y253 false false R al be ga h:=by
  set t1:=h-(7/2+2*al+be+ga/2) with _t1
  apply y46 hR1 hR2 (fun R=>y253 false false R al be ga h) (by apply y53;all_goals fun_prop)
  intro v hv
  have hheq:h=7/2+2*al+be+ga/2+t1:=by dsimp [t1];ring
  rw [hheq]
  apply y46 ht1_lo ht1_hi
    (fun t1=>y253 false false
      ((3/4+3/2*al+be+3/4*ga+1/2*t1+v*(7/4+3/2*al+3/2*be+11/4*ga+5/2*t1))/(1+v))
      al be ga (7/2+2*al+be+ga/2+t1))
    (by apply y53;all_goals fun_prop)
  intro v2 hv2
  set g2:=ga/2 with _g2
  have hga2:ga=2*g2:=by dsimp [g2];ring
  rw [hga2]
  apply y10 (S:=3/2+al) (by linarith) hbe0 (by linarith:0<=g2) (by linarith:be+g2<=3/2+al)
    (fun be g2=>y253 false false
      ((3/4+3/2*al+be+3/4*(2*g2)
       +1/2*((0+v2*(5/2+3*al+2*be+g2))/(1+v2))
       +v*(7/4+3/2*al+3/2*be+11/4*(2*g2)
         +5/2*((0+v2*(5/2+3*al+2*be+g2))/(1+v2))))/(1+v))
      al be (2*g2) (7/2+2*al+be+g2+(0+v2*(5/2+3*al+2*be+g2))/(1+v2)))
    (by apply y53;all_goals fun_prop)
  intro w1 w2 hw1 hw2
  have h0:=y7 y211 7 88 y156 ![al,v,v2,w1,w2]
    (y147 hal hv hv2 hw1 hw2)
  rw [y211,y306,y100] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  have hw:(1:ℝ)+w1+w2≠0:=by linarith
  exact y43 (W:=4*(1+v)*((1+v2)*(2*(1+w1+w2)))) (by positivity)
    (by simp) (by (field_simp [h1,h2,hw];ring))
    (by (ring)) (by field_simp [hw];all_goals ring)
    (by field_simp [hw];all_goals ring) (by (field_simp [h2,hw];ring)) h0
lemma y110 {R al be h:ℝ} (hal:0<=al)
    (ht1:4+2*al+be<=h)
    (hbe:2+al+(h-(4+2*al+be))<=be)
    (hR1:h-(4+2*al+be)<=R)
    (hR2:R<=1+3/2*al+be+1/2*(h-(4+2*al+be))) :
    0<=y315 true false R al be 0 h:=by
  set t1:=h-(4+2*al+be) with _t1
  set bp:=be-(2+al+t1) with _bp
  apply y46 hR1 hR2 (fun R=>y315 true false R al be 0 h) (by apply y125;all_goals fun_prop)
  intro v hv
  have h0:=y7 y172 8 64 y154 ![al,t1,bp,v]
    (y145 hal (by linarith) (by linarith) hv)
  rw [y172,y309,y165] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  exact y117 (W:=2*(1+v)) (by positivity)
    (by simp) (by (dsimp [t1,bp];field_simp [h1];ring))
    (by simp) (by (dsimp [t1,bp];ring))
    (by simp) (by (dsimp [t1,bp];ring)) h0
lemma y67 {R al be h:ℝ} (hal:0<=al) (hbe0:0<=be) (hbe2:be<=2+al)
    (ht1_lo:0<=h-(4+2*al+be)) (ht1_hi:h-(4+2*al+be)<=2+3*al+2*be)
    (hR1:h-(4+2*al+be)<=R) (hR2:R<=1+3/2*al+be+1/2*(h-(4+2*al+be))) :
    0<=y315 false false R al be 0 h:=by
  set t1:=h-(4+2*al+be) with _t1
  apply y46 hR1 hR2 (fun R=>y315 false false R al be 0 h) (by apply y125;all_goals fun_prop)
  intro v hv
  have hheq:h=4+2*al+be+t1:=by dsimp [t1];ring
  rw [hheq]
  apply y46 ht1_lo ht1_hi
    (fun t1=>y315 false false ((t1+v*(1+3/2*al+be+1/2*t1))/(1+v)) al be 0 (4+2*al+be+t1))
    (by apply y125;all_goals fun_prop)
  intro v3 hv3
  apply y46 hbe0 hbe2
    (fun be=>y315 false false
      (((0+v3*(2+3*al+2*be))/(1+v3)+v*(1+3/2*al+be+1/2*((0+v3*(2+3*al+2*be))/(1+v3))))/(1+v))
      al be 0 (4+2*al+be+(0+v3*(2+3*al+2*be))/(1+v3)))
    (by apply y125;all_goals fun_prop)
  intro v2 hv2
  have h0:=y7 y130 8 80 y96 ![al,v,v2,v3]
    (y145 hal hv hv2 hv3)
  rw [y130,y309,y165] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  have h3:(1:ℝ)+v3≠0:=by linarith
  exact y117 (W:=2*(1+v)*((1+v3)*(1+v2))) (by positivity)
    (by simp) (by field_simp [h1,h2,h3];all_goals ring)
    (by (ring)) (by field_simp [h2];all_goals ring)
    (by simp) (by field_simp [h2,h3];all_goals ring) h0
lemma y52 {R al be h:ℝ} (hal:0<=al) (hbe:2+al<=be)
    (ht1_lo:be-2-al<=h-(4+2*al+be)) (ht1_hi:h-(4+2*al+be)<=2+3*al+2*be)
    (hR1:h-(4+2*al+be)<=R) (hR2:R<=1+3/2*al+be+1/2*(h-(4+2*al+be))) :
    0<=y315 false false R al be 0 h:=by
  set t1:=h-(4+2*al+be) with _t1
  set bp:=be-(2+al) with _bp
  apply y46 hR1 hR2 (fun R=>y315 false false R al be 0 h) (by apply y125;all_goals fun_prop)
  intro v hv
  have hheq:h=4+2*al+be+t1:=by dsimp [t1];ring
  rw [hheq]
  apply y46 ht1_lo ht1_hi
    (fun t1=>y315 false false ((t1+v*(1+3/2*al+be+1/2*t1))/(1+v)) al be 0 (4+2*al+be+t1))
    (by apply y125;all_goals fun_prop)
  intro v3 hv3
  have h0:=y7 y112 8 72 y94 ![al,bp,v,v3]
    (y145 hal (by linarith) hv hv3)
  rw [y112,y309,y165] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h3:(1:ℝ)+v3≠0:=by linarith
  exact y117 (W:=2*(1+v)*(1+v3)) (by positivity)
    (by simp) (by (dsimp [bp];field_simp [h1,h3];ring))
    (by (ring)) (by (dsimp [bp];ring))
    (by simp) (by (dsimp [bp];field_simp [h3];ring)) h0
lemma y109 {R al be gp h:ℝ} (hal:0<=al) (hbe:0<=be)
    (ht1:4+2*al+be+gp/2<=h)
    (hgp:2+2*al+2*be+2*(h-(4+2*al+be+gp/2))<=gp)
    (hR1:gp/2+(h-(4+2*al+be+gp/2))<=R)
    (hR2:R<=3/2+3/2*al+be+3/4*gp+1/2*(h-(4+2*al+be+gp/2))) :
    0<=y315 true true R al be (1+gp) h:=by
  set t1:=h-(4+2*al+be+gp/2) with _t1
  set k:=(gp-(2+2*al+2*be+2*t1))/2 with _k
  apply y46 hR1 hR2 (fun R=>y315 true true R al be (1+gp) h) (by apply y125;all_goals fun_prop)
  intro v hv
  have h0:=y7 y174 8 72 y115 ![al,be,t1,k,v]
    (y147 hal hbe (by linarith) (by linarith) hv)
  rw [y174,y303,y165] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  exact y117 (W:=4*(1+v)) (by positivity)
    (by simp) (by (dsimp [t1,k];field_simp [h1];ring))
    (by simp) (by simp)
    (by (dsimp [t1,k];ring)) (by (dsimp [t1,k];ring)) h0
lemma y51 {R al be gp h:ℝ} (hal:0<=al)
    (ht1:4+2*al+be+gp/2<=h)
    (hgp:2+2*al+2*(h-(4+2*al+be+gp/2))<=gp)
    (hbe:(gp-(2+2*al+2*(h-(4+2*al+be+gp/2))))/2<=be)
    (hR1:gp/2+(h-(4+2*al+be+gp/2))<=R)
    (hR2:R<=3/2+3/2*al+be+3/4*gp+1/2*(h-(4+2*al+be+gp/2))) :
    0<=y315 true false R al be (1+gp) h:=by
  set t1:=h-(4+2*al+be+gp/2) with _t1
  set k:=(gp-(2+2*al+2*t1))/2 with _k
  set bp:=be-k with _bp
  apply y46 hR1 hR2 (fun R=>y315 true false R al be (1+gp) h) (by apply y125;all_goals fun_prop)
  intro v hv
  have h0:=y7 y150 8 72 y97 ![al,t1,k,bp,v]
    (y147 hal (by linarith) (by linarith) (by linarith) hv)
  rw [y150,y303,y165] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  exact y117 (W:=4*(1+v)) (by positivity)
    (by simp) (by (dsimp [t1,k,bp];field_simp [h1];ring))
    (by simp) (by (dsimp [t1,k,bp];ring))
    (by (dsimp [t1,k];ring)) (by (dsimp [t1,k,bp];ring)) h0
lemma y45 {R al be gp h:ℝ} (hal:0<=al) (hgp0:0<=gp)
    (ht1:4+2*al+be+gp/2<=h)
    (hgp:gp<=2+2*al+2*(h-(4+2*al+be+gp/2)))
    (hbe:1+al+(h-(4+2*al+be+gp/2))-gp/2<=be)
    (hR1:gp/2+(h-(4+2*al+be+gp/2))<=R)
    (hR2:R<=3/2+3/2*al+be+3/4*gp+1/2*(h-(4+2*al+be+gp/2))) :
    0<=y315 true false R al be (1+gp) h:=by
  set t1:=h-(4+2*al+be+gp/2) with _t1
  set bp:=be-(1+al+t1-gp/2) with _bp
  apply y46 hR1 hR2 (fun R=>y315 true false R al be (1+gp) h) (by apply y125;all_goals fun_prop)
  intro v hv
  have hbeq:be=1+al+t1-gp/2+bp:=by dsimp [t1,bp];ring
  have hheq:h=4+2*al+(1+al+t1-gp/2+bp)+gp/2+t1:=by dsimp [t1,bp];ring
  rw [hbeq,hheq]
  apply y46 hgp0 (by linarith:gp<=2+2*al+2*t1)
    (fun gp=>y315 true false
      ((gp/2+t1+v*(3/2+3/2*al+(1+al+t1-gp/2+bp)+3/4*gp+1/2*t1))/(1+v))
      al (1+al+t1-gp/2+bp) (1+gp) (4+2*al+(1+al+t1-gp/2+bp)+gp/2+t1))
    (by apply y125;all_goals fun_prop)
  intro v2 hv2
  have h0:=y7 y133 8 80 y88 ![al,t1,bp,v,v2]
    (y147 hal (by linarith) (by linarith) hv hv2)
  rw [y133,y303,y165] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  exact y117 (W:=4*(1+v)*(1+v2)) (by positivity)
    (by simp) (by (field_simp [h1,h2];ring))
    (by (ring)) (by (field_simp [h2];ring))
    (by field_simp [h2];all_goals ring) (by (field_simp [h2];ring)) h0
lemma y58 {R al be gp h:ℝ} (hal:0<=al) (hbe0:0<=be) (hgp0:0<=gp)
    (hsum:be+gp/2<=1+al)
    (ht1_lo:0<=h-(4+2*al+be+gp/2))
    (ht1_hi:h-(4+2*al+be+gp/2)<=3+3*al+2*be+gp/2)
    (hR1:gp/2+(h-(4+2*al+be+gp/2))<=R)
    (hR2:R<=3/2+3/2*al+be+3/4*gp+1/2*(h-(4+2*al+be+gp/2))) :
    0<=y315 false false R al be (1+gp) h:=by
  set t1:=h-(4+2*al+be+gp/2) with _t1
  apply y46 hR1 hR2 (fun R=>y315 false false R al be (1+gp) h) (by apply y125;all_goals fun_prop)
  intro v hv
  have hheq:h=4+2*al+be+gp/2+t1:=by dsimp [t1];ring
  rw [hheq]
  apply y46 ht1_lo ht1_hi
    (fun t1=>y315 false false ((gp/2+t1+v*(3/2+3/2*al+be+3/4*gp+1/2*t1))/(1+v)) al be (1+gp) (4+2*al+be+gp/2+t1))
    (by apply y125;all_goals fun_prop)
  intro v2 hv2
  set g2:=gp/2 with _g2
  have hgp2:gp=2*g2:=by dsimp [g2];ring
  rw [hgp2]
  apply y10 (S:=1+al) (by linarith) hbe0 (by linarith:0<=g2) (by linarith:be+g2<=1+al)
    (fun be g2=>y315 false false
      ((g2+(0+v2*(3+3*al+2*be+g2))/(1+v2)
       +v*(3/2+3/2*al+be+3/4*(2*g2)+1/2*((0+v2*(3+3*al+2*be+g2))/(1+v2))))/(1+v))
      al be (1+2*g2) (4+2*al+be+g2+(0+v2*(3+3*al+2*be+g2))/(1+v2)))
    (by apply y125;all_goals fun_prop)
  intro w1 w2 hw1 hw2
  have h0:=y7 y142 8 88 y93 ![al,v,v2,w1,w2]
    (y147 hal hv hv2 hw1 hw2)
  rw [y142,y303,y165] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  have hw:(1:ℝ)+w1+w2≠0:=by linarith
  exact y117 (W:=4*(1+v)*((1+v2)*(1+w1+w2))) (by positivity)
    (by simp) (by (field_simp [h1,h2,hw];ring))
    (by (ring)) (by field_simp [hw];all_goals ring)
    (by field_simp [hw];all_goals ring) (by (field_simp [h2,hw];ring)) h0
lemma y40 {R al be gp h:ℝ} (hal:0<=al) (hgp0:0<=gp) (hbe:1+al<=be)
    (ht1_lo:be+gp/2-1-al<=h-(4+2*al+be+gp/2))
    (ht1_hi:h-(4+2*al+be+gp/2)<=3+3*al+2*be+gp/2)
    (hR1:gp/2+(h-(4+2*al+be+gp/2))<=R)
    (hR2:R<=3/2+3/2*al+be+3/4*gp+1/2*(h-(4+2*al+be+gp/2))) :
    0<=y315 false false R al be (1+gp) h:=by
  set t1:=h-(4+2*al+be+gp/2) with _t1
  set bp:=be-(1+al) with _bp
  apply y46 hR1 hR2 (fun R=>y315 false false R al be (1+gp) h) (by apply y125;all_goals fun_prop)
  intro v hv
  have hheq:h=4+2*al+be+gp/2+t1:=by dsimp [t1];ring
  rw [hheq]
  apply y46 ht1_lo ht1_hi
    (fun t1=>y315 false false ((gp/2+t1+v*(3/2+3/2*al+be+3/4*gp+1/2*t1))/(1+v)) al be (1+gp) (4+2*al+be+gp/2+t1))
    (by apply y125;all_goals fun_prop)
  intro v2 hv2
  have h0:=y7 y71 8 88 y56 ![al,bp,gp,v,v2]
    (y147 hal (by linarith) hgp0 hv hv2)
  rw [y71,y303,y165] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  exact y117 (W:=4*(1+v)*(2*(1+v2))) (by positivity)
    (by simp) (by (dsimp [bp];field_simp [h1,h2];ring))
    (by (ring)) (by (dsimp [bp];ring))
    (by (ring)) (by (dsimp [bp];field_simp [h2];ring)) h0
lemma y35 {R al be gp h:ℝ} (hal:0<=al) (hbe0:0<=be) (hbe2:be<=1+al)
    (hgp_lo:1+al-be<=gp/2)
    (ht1_lo:be+gp/2-1-al<=h-(4+2*al+be+gp/2))
    (ht1_hi:h-(4+2*al+be+gp/2)<=3+3*al+2*be+gp/2)
    (hR1:gp/2+(h-(4+2*al+be+gp/2))<=R)
    (hR2:R<=3/2+3/2*al+be+3/4*gp+1/2*(h-(4+2*al+be+gp/2))) :
    0<=y315 false false R al be (1+gp) h:=by
  set t1:=h-(4+2*al+be+gp/2) with _t1
  set k:=gp/2-(1+al-be) with _k
  apply y46 hR1 hR2 (fun R=>y315 false false R al be (1+gp) h) (by apply y125;all_goals fun_prop)
  intro v hv
  have hheq:h=4+2*al+be+gp/2+t1:=by dsimp [t1];ring
  rw [hheq]
  apply y46 ht1_lo ht1_hi
    (fun t1=>y315 false false ((gp/2+t1+v*(3/2+3/2*al+be+3/4*gp+1/2*t1))/(1+v)) al be (1+gp) (4+2*al+be+gp/2+t1))
    (by apply y125;all_goals fun_prop)
  intro v2 hv2
  have hgpeq:gp=2*(1+al-be+k):=by dsimp [k];ring
  rw [hgpeq]
  apply y46 hbe0 hbe2
    (fun be=>y315 false false
      (((2*(1+al-be+k))/2
       +(be+(2*(1+al-be+k))/2-1-al+v2*(3+3*al+2*be+(2*(1+al-be+k))/2))/(1+v2)
       +v*(3/2+3/2*al+be+3/4*(2*(1+al-be+k))
         +1/2*((be+(2*(1+al-be+k))/2-1-al+v2*(3+3*al+2*be+(2*(1+al-be+k))/2))/(1+v2))))/(1+v))
      al be (1+2*(1+al-be+k))
      (4+2*al+be+(2*(1+al-be+k))/2
       +(be+(2*(1+al-be+k))/2-1-al+v2*(3+3*al+2*be+(2*(1+al-be+k))/2))/(1+v2)))
    (by apply y125;all_goals fun_prop)
  intro v3 hv3
  have h0:=y7 y92 8 88 y48 ![al,k,v,v2,v3]
    (y147 hal (by linarith) hv hv2 hv3)
  rw [y92,y303,y165] at h0;simp at h0
  have h1:(1:ℝ)+v≠0:=by linarith
  have h2:(1:ℝ)+v2≠0:=by linarith
  have h3:(1:ℝ)+v3≠0:=by linarith
  exact y117 (W:=4*(1+v)*((1+v2)*(1+v3))) (by positivity)
    (by simp) (by (field_simp [h1,h2,h3];ring))
    (by (ring)) (by field_simp [h3];all_goals ring)
    (by (field_simp [h3];ring)) (by (field_simp [h2,h3];ring)) h0
lemma y260 {pa pb pc cerr:Bool} {R al be ga h gaLo gaHi:ℝ}
  (hLo hHi:ℝ->ℝ) (hLoC:Continuous hLo) (hHiC:Continuous hHi)
  (hga1:gaLo<=ga) (hga2:ga<=gaHi) (hh1:hLo ga<=h) (hh2:h<=hHi ga)
  (hbody:∀ vg vh:ℝ,0<=vg->0<=vh →
   0<=y229 pa pb pc cerr R al be ((gaLo+vg*gaHi)/(1+vg))
    ((hLo ((gaLo+vg*gaHi)/(1+vg))+vh*hHi ((gaLo+vg*gaHi)/(1+vg)))/(1+vh))) :
  0<=y229 pa pb pc cerr R al be ga h:=by
 apply y46 hh1 hh2 (fun h=>y229 pa pb pc cerr R al be ga h) (by apply y68;all_goals fun_prop)
 intro vh hvh
 apply y46 hga1 hga2
  (fun ga=>y229 pa pb pc cerr R al be ga ((hLo ga+vh*hHi ga)/(1+vh)))
  (by apply y68;all_goals fun_prop)
 intro vg hvg
 exact hbody vg vh hvg hvh
lemma y226 {R al be ga h:ℝ} (hR:0<=R) (hbe:0<=be) (hRa:R<=al)
    (hga1:2+2*R<=ga) (hga2:ga<=2+al+R)
    (hh1:2+al+be+ga<=h) (hh2:h<=4+2*al+be+R) :
    0<=y229 false false false false R al be ga h:=by
  refine y260 (fun ga=>2+al+be+ga) (fun _=>4+2*al+be+R) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  set ap:=al-R with _ap
  have h0:=y7 y294 7 48 y252 ![R,ap,be,vg,vh] (y147 hR (by linarith) hbe hvg hvh)
  rw [y294,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=1*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by simp) (by (dsimp [ap];ring)) (by simp)
    (by (dsimp [ap];field_simp [h1];ring)) (by (dsimp [ap];field_simp [h1,h2];ring)) h0
lemma y157 {R al be ga h:ℝ} (hR:0<=R) (hbe:0<=be) (hRa:R<=al)
    (hga1:0<=ga) (hga2:ga<=2+2*R)
    (hh1:2+al+be+ga<=h) (hh2:h<=3+2*al+be+ga/2) :
    0<=y229 false false false false R al be ga h:=by
  refine y260 (fun ga=>2+al+be+ga) (fun ga=>3+2*al+be+ga/2) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  set ap:=al-R with _ap
  have h0:=y7 y263 7 56 y191 ![R,ap,be,vg,vh] (y147 hR (by linarith) hbe hvg hvh)
  rw [y263,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=2*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by simp) (by (dsimp [ap];ring)) (by simp)
    (by field_simp [h1];all_goals ring) (by (dsimp [ap];field_simp [h1,h2];ring)) h0
lemma y164 {R al be ga h:ℝ} (hal:0<=al) (hbe:0<=be) (haR:al<=R)
    (hga1:0<=ga) (hga2:ga<=2+2*al)
    (hh1:2+al+be+ga<=h) (hh2:h<=3+2*al+be+ga/2) :
    0<=y229 false false false false R al be ga h:=by
  refine y260 (fun ga=>2+al+be+ga) (fun ga=>3+2*al+be+ga/2) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  set rp:=R-al with _rp
  have h0:=y7 y270 7 56 y207 ![al,rp,be,vg,vh] (y147 hal (by linarith) hbe hvg hvh)
  rw [y270,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=2*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by (dsimp [rp];ring)) (by simp) (by simp)
    (by field_simp [h1];all_goals ring) (by (field_simp [h1,h2];ring)) h0
lemma y182 {R al be ga h:ℝ} (hR:0<=R) (hbe:0<=be) (hRa:R<=al)
    (hga1:1<=ga) (hga2:ga<=2+al+R)
    (hh1:2+al+be<=h) (hh2:h<=2+al+be+ga) :
    0<=y229 false false true false R al be ga h:=by
  refine y260 (fun _=>2+al+be) (fun ga=>2+al+be+ga) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  set ap:=al-R with _ap
  have h0:=y7 y250 7 48 y222 ![R,ap,be,vg,vh] (y147 hR (by linarith) hbe hvg hvh)
  rw [y250,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=1*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by simp) (by (dsimp [ap];ring)) (by simp)
    (by (dsimp [ap];field_simp [h1];ring)) (by (dsimp [ap];field_simp [h1,h2];ring)) h0
lemma y169 {R al be ga h:ℝ} (hal:0<=al) (hbe:0<=be) (haR:al<=R)
    (hga1:1<=ga) (hga2:ga<=2+2*al)
    (hh1:2+al+be<=h) (hh2:h<=2+al+be+ga) :
    0<=y229 false false true false R al be ga h:=by
  refine y260 (fun _=>2+al+be) (fun ga=>2+al+be+ga) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  set rp:=R-al with _rp
  have h0:=y7 y265 7 48 y214 ![al,rp,be,vg,vh] (y147 hal (by linarith) hbe hvg hvh)
  rw [y265,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=1*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by (dsimp [rp];ring)) (by simp) (by simp)
    (by field_simp [h1];all_goals ring) (by field_simp [h1,h2];all_goals ring) h0
lemma y213 {R al be ga h:ℝ} (hal:0<=al) (hbe:0<=be) (haR:al<=R)
    (hga1:2+2*al<=ga) (hga2:ga<=2+al+R)
    (hh1:2+al+be<=h) (hh2:h<=3+2*al+be+ga/2) :
    0<=y229 false false true false R al be ga h:=by
  refine y260 (fun _=>2+al+be) (fun ga=>3+2*al+be+ga/2) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  set rp:=R-al with _rp
  have h0:=y7 y293 7 56 y232 ![al,rp,be,vg,vh] (y147 hal (by linarith) hbe hvg hvh)
  rw [y293,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=2*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by (dsimp [rp];ring)) (by simp) (by simp)
    (by (dsimp [rp];field_simp [h1];ring)) (by (dsimp [rp];field_simp [h1,h2];ring)) h0
lemma y223 {R al be ga h:ℝ} (hal:0<=al) (hbe:0<=be) (haR:al<=R)
    (hga1:2+al+R<=ga) (hga2:ga<=2+2*R)
    (hh1:2+al+be<=h) (hh2:h<=3+2*al+be+ga/2) :
    0<=y229 false false true true R al be ga h:=by
  refine y260 (fun _=>2+al+be) (fun ga=>3+2*al+be+ga/2) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  set rp:=R-al with _rp
  have h0:=y7 y277 7 56 y236 ![al,rp,be,vg,vh] (y147 hal (by linarith) hbe hvg hvh)
  rw [y277,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=2*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by (dsimp [rp];ring)) (by simp) (by simp)
    (by (dsimp [rp];field_simp [h1];ring)) (by (dsimp [rp];field_simp [h1,h2];ring)) h0
lemma y185 {R al be ga h:ℝ} (hR:0<=R) (hbe:0<=be) (hRa:R<=al)
    (hga1:2+al+R<=ga) (hga2:ga<=2*R+2*al+3*be+6)
    (hh1:2+al+be<=h) (hh2:h<=4+2*al+be+R) :
    0<=y229 false false true true R al be ga h:=by
  refine y260 (fun _=>2+al+be) (fun _=>4+2*al+be+R) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  set ap:=al-R with _ap
  have h0:=y7 y267 7 56 y199 ![R,ap,be,vg,vh] (y147 hR (by linarith) hbe hvg hvh)
  rw [y267,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=1*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by simp) (by (dsimp [ap];ring)) (by simp)
    (by (dsimp [ap];field_simp [h1];ring)) (by (dsimp [ap];field_simp [h1,h2];ring)) h0
lemma y166 {R al be ga h:ℝ} (hal:0<=al) (hbe:0<=be) (haR:al<=R)
    (hga1:2+2*R<=ga) (hga2:ga<=2*R+2*al+3*be+6)
    (hh1:2+al+be<=h) (hh2:h<=4+2*al+be+R) :
    0<=y229 false false true true R al be ga h:=by
  refine y260 (fun _=>2+al+be) (fun _=>4+2*al+be+R) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  set rp:=R-al with _rp
  have h0:=y7 y269 7 56 y225 ![al,rp,be,vg,vh] (y147 hal (by linarith) hbe hvg hvh)
  rw [y269,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=1*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by (dsimp [rp];ring)) (by simp) (by simp)
    (by (dsimp [rp];field_simp [h1];ring)) (by (dsimp [rp];field_simp [h1,h2];ring)) h0
lemma y215 {R al be h:ℝ} (hR:0<=R) (hal:0<=al) (hbe1:1<=be)
    (hh1:3+al<=h) (hh2:h<=2+al+be) :
    0<=y229 false true true false R al be 0 h:=by
  apply y46 hh1 hh2 (fun h=>y229 false true true false R al be 0 h) (by apply y68;all_goals fun_prop)
  intro vh hvh
  set bp:=be-1 with _bp
  have h0:=y7 y284 7 40 y268 ![R,al,bp,vh] (y145 hR hal (by linarith) hvh)
  rw [y284,y90] at h0;simp at h0
  exact y54 (W:=1+vh) (by linarith)
    (by simp) (by simp) (by simp) (by (dsimp [bp];ring))
    (by simp) (by (dsimp [bp];field_simp [show (1:ℝ)+vh≠0 by linarith];ring)) h0
lemma y194 {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al) (hbe:0<=be)
    (hga1:1<=ga) (hga2:ga<=2+al+R) (hh1:2+al<=h) (hh2:h<=2+al+be) :
    0<=y229 false true true false R al be ga h:=by
  refine y260 (fun _=>2+al) (fun _=>2+al+be) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  have h0:=y7 y295 7 48 y245 ![R,al,be,vg,vh] (y147 hR hal hbe hvg hvh)
  rw [y295,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=1*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by simp) (by simp) (by simp)
    (by field_simp [h1];all_goals ring) (by field_simp [h2];all_goals ring) h0
lemma y210 {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al) (hbe:0<=be)
    (hga1:2+al+R<=ga) (hga2:ga<=2*R+2*al+3*be+6) (hh1:2+al<=h) (hh2:h<=2+al+be) :
    0<=y229 false true true true R al be ga h:=by
  refine y260 (fun _=>2+al) (fun _=>2+al+be) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  have h0:=y7 y292 7 56 y247 ![R,al,be,vg,vh] (y147 hR hal hbe hvg hvh)
  rw [y292,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=1*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by simp) (by simp) (by simp)
    (by field_simp [h1];all_goals ring) (by field_simp [h2];all_goals ring) h0
lemma y227 {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al) (hbe:0<=be)
    (hga1:1<=ga) (hga2:ga<=1+al) (hh1:3+al-ga<=h) (hh2:h<=2+al) :
    0<=y229 true true true false R al be ga h:=by
  refine y260 (fun ga=>3+al-ga) (fun _=>2+al) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  have h0:=y7 y272 7 48 y235 ![R,al,be,vg,vh] (y147 hR hal hbe hvg hvh)
  rw [y272,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=1*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by simp) (by simp) (by simp)
    (by field_simp [h1];all_goals ring) (by field_simp [h1,h2];all_goals ring) h0
lemma y209 {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al) (hbe:0<=be)
    (hga1:1+al<=ga) (hga2:ga<=2+al+R) (hh1:2<=h) (hh2:h<=2+al) :
    0<=y229 true true true false R al be ga h:=by
  refine y260 (fun _=>2) (fun _=>2+al) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  have h0:=y7 y301 7 48 y240 ![R,al,be,vg,vh] (y147 hR hal hbe hvg hvh)
  rw [y301,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=1*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by simp) (by simp) (by simp)
    (by field_simp [h1];all_goals ring) (by field_simp [h2];all_goals ring) h0
lemma y196 {R al be ga h:ℝ} (hR:0<=R) (hal:0<=al) (hbe:0<=be)
    (hga1:2+al+R<=ga) (hga2:ga<=2*R+2*al+3*be+6) (hh1:2<=h) (hh2:h<=2+al) :
    0<=y229 true true true true R al be ga h:=by
  refine y260 (fun _=>2) (fun _=>2+al) (by fun_prop) (by fun_prop) hga1 hga2 hh1 hh2 ?_
  intro vg vh hvg hvh
  have h0:=y7 y297 7 56 y238 ![R,al,be,vg,vh] (y147 hR hal hbe hvg hvh)
  rw [y297,y329,y90] at h0;simp at h0
  have h1:(1:ℝ)+vg≠0:=by linarith
  have h2:(1:ℝ)+vh≠0:=by linarith
  exact y54 (W:=1*(1+vh)*(1+vg)) (by positivity)
    (by simp) (by simp) (by simp) (by simp)
    (by field_simp [h1];all_goals ring) (by field_simp [h2];all_goals ring) h0
lemma y131 {L g d W:ℚ} (hL:2<=L) (hd0:0<=d) (hdL:d<=L) (hg:d+1<=g)
    (hW:W_s0 L g d (v1_exact L d)<=W) (leH:Bool) (hch:if leH then 2*d<=L else L<=2*d) :
    r_s0v1h (L:ℝ) (g:ℝ) (d:ℝ) leH<=(W:ℝ):=by
  have h1:W_s0 L g d (d*(L-d)/(2*L^2))<=W :=
    le_trans (y198 hg (y20 hL hd0 hdL)) hW
  have h1R:((W_s0 L g d (d*(L-d)/(2*L^2)):ℚ):ℝ)<=(W:ℝ):=by exact_mod_cast h1
  have hLpos:(0:ℝ) < (L:ℝ):=by exact_mod_cast (by linarith:(0:ℚ) < L)
  have heq:((W_s0 L g d (d*(L-d)/(2*L^2)):ℚ):ℝ)=r_s0v1h (L:ℝ) (g:ℝ) (d:ℝ) leH:=by
    cases leH
    . simp only [bFT,↓reduceIte] at hch
      have hchR:(L:ℝ)<=2*(d:ℝ):=by exact_mod_cast hch
      unfold W_s0 r_s0v1h y280 rsq rcb
      simp only [bFT,↓reduceIte]
      push_cast
      rw [min_eq_right (by linarith:(L:ℝ)-(d:ℝ)<=(d:ℝ)),
          max_eq_right (by linarith:(0:ℝ)<=2*(d:ℝ)-(L:ℝ))]
      field_simp [ne_of_gt hLpos];ring
    . simp only [↓reduceIte] at hch
      have hchR:2*(d:ℝ)<=(L:ℝ):=by exact_mod_cast hch
      unfold W_s0 r_s0v1h y280 rsq rcb
      simp only [↓reduceIte]
      push_cast
      rw [min_eq_left (by linarith:(d:ℝ)<=(L:ℝ)-(d:ℝ)),
          max_eq_left (by linarith:2*(d:ℝ)-(L:ℝ)<=(0:ℝ))]
      field_simp [ne_of_gt hLpos];ring
  linarith
lemma y159 {L g d YL W:ℚ} (hL:0 < L)
    (hW:W_s0 L g d (v2_bound L d YL)<=W) (leH:Bool) (hch:if leH then 2*d<=L else L<=2*d) :
    r_s0v2 (L:ℝ) (g:ℝ) (d:ℝ) (YL:ℝ) leH<=(W:ℝ):=by
  have h1R:((W_s0 L g d (v2_bound L d YL):ℚ):ℝ)<=(W:ℝ):=by exact_mod_cast hW
  have hLpos:(0:ℝ) < (L:ℝ):=by exact_mod_cast hL
  have heq:((W_s0 L g d (v2_bound L d YL):ℚ):ℝ)=r_s0v2 (L:ℝ) (g:ℝ) (d:ℝ) (YL:ℝ) leH:=by
    cases leH
    . simp only [bFT,↓reduceIte] at hch
      have hchR:(L:ℝ)<=2*(d:ℝ):=by exact_mod_cast hch
      unfold W_s0 v2_bound r_s0v2 y286 rsq rcb
      simp only [bFT,↓reduceIte]
      push_cast
      rw [min_eq_right (by linarith:(L:ℝ)-(d:ℝ)<=(d:ℝ)),
          max_eq_right (by linarith:(0:ℝ)<=2*(d:ℝ)-(L:ℝ)),
          abs_of_nonpos (by linarith:(L:ℝ)-2*(d:ℝ)<=0)]
      field_simp [ne_of_gt hLpos];ring
    . simp only [↓reduceIte] at hch
      have hchR:2*(d:ℝ)<=(L:ℝ):=by exact_mod_cast hch
      unfold W_s0 v2_bound r_s0v2 y286 rsq rcb
      simp only [↓reduceIte]
      push_cast
      rw [min_eq_left (by linarith:(d:ℝ)<=(L:ℝ)-(d:ℝ)),
          max_eq_left (by linarith:2*(d:ℝ)-(L:ℝ)<=(0:ℝ)),
          abs_of_nonneg (by linarith:0<=(L:ℝ)-2*(d:ℝ))]
      field_simp [ne_of_gt hLpos];ring
  linarith
lemma y143 {L g d YL W:ℚ} (hL:2<=L) (hd0:0<=d) (hdL:d<=L) (hg:d<=g+L)
  (hW:W_s2 L g d YL (v1_exact L d)<=W) :
  r_s2v1h (L:ℝ) (g:ℝ) (d:ℝ) (YL:ℝ)<=(W:ℝ):=by
 have h1:W_s2 L g d YL (d*(L-d)/(2*L^2))<=W :=
  le_trans (y208 hg (y20 hL hd0 hdL)) hW
 have h1R:((W_s2 L g d YL (d*(L-d)/(2*L^2)):ℚ):ℝ)<=(W:ℝ):=by exact_mod_cast h1
 have hLpos:(0:ℝ) < (L:ℝ):=by exact_mod_cast (by linarith:(0:ℚ) < L)
 have heq:((W_s2 L g d YL (d*(L-d)/(2*L^2)):ℚ):ℝ)=r_s2v1h (L:ℝ) (g:ℝ) (d:ℝ) (YL:ℝ):=by
  unfold W_s2 r_s2v1h y234 rsq rcb;push_cast;field_simp [ne_of_gt hLpos];ring
 linarith
lemma y189 {L g d YL W:ℚ} (hL:0 < L) (h2d:L<=2*d)
  (hW:W_s2 L g d YL (v2_bound L d YL)<=W) :
  r_s2v2 (L:ℝ) (g:ℝ) (d:ℝ) (YL:ℝ)<=(W:ℝ):=by
 have h1R:((W_s2 L g d YL (v2_bound L d YL):ℚ):ℝ)<=(W:ℝ):=by exact_mod_cast hW
 have hLpos:(0:ℝ) < (L:ℝ):=by exact_mod_cast hL
 have h2dR:(L:ℝ)<=2*(d:ℝ):=by exact_mod_cast h2d
 have heq:((W_s2 L g d YL (v2_bound L d YL):ℚ):ℝ)=r_s2v2 (L:ℝ) (g:ℝ) (d:ℝ) (YL:ℝ):=by
  unfold W_s2 v2_bound r_s2v2 rsq rcb;push_cast
  rw [abs_of_nonpos (by linarith:(L:ℝ)-2*(d:ℝ)<=0)]
  field_simp [ne_of_gt hLpos];ring
 linarith
lemma y134 {L g d YL W:ℚ} (hL:2<=L) (hd0:0<=d) (hdL:d<=L) (hg:0<=g+d)
  (hW:W_s3 L g d YL (v1_exact L d)<=W) :
  r_s3v1h (L:ℝ) (g:ℝ) (d:ℝ) (YL:ℝ)<=(W:ℝ):=by
 have h1:W_s3 L g d YL (d*(L-d)/(2*L^2))<=W :=
  le_trans (y206 hg (y20 hL hd0 hdL)) hW
 have h1R:((W_s3 L g d YL (d*(L-d)/(2*L^2)):ℚ):ℝ)<=(W:ℝ):=by exact_mod_cast h1
 have hLpos:(0:ℝ) < (L:ℝ):=by exact_mod_cast (by linarith:(0:ℚ) < L)
 have heq:((W_s3 L g d YL (d*(L-d)/(2*L^2)):ℚ):ℝ)=r_s3v1h (L:ℝ) (g:ℝ) (d:ℝ) (YL:ℝ):=by
  unfold W_s3 r_s3v1h y230 rsq rcb;push_cast;field_simp [ne_of_gt hLpos];ring
 linarith
set_option maxHeartbeats 2400000 in
theorem single_h_ineq:SingleHIneqProp:=by
  intro M g h a b c YL Wa Wb Wc hgM hag hcb hba hsum hh2 hhg hL2 hYL0 hYLmax
    hWa_ex hWb_ex hWc_ex hWa_s0_v1 hWb_s0_v1 hWc_s0_v1 hWa_s0_v2 hWb_s0_v2
    hWc_s2_v1 hWc_s2_v2 hWc_s3_v1 hTriple
  have h2hM:2+h<=M:=by revert hL2;omega
  have hL2Q:(2:ℚ)<=((M-h:ℕ):ℚ):=by exact_mod_cast hL2
  clear hL2
  obtain ⟨r,hRn⟩:∃ n:ℕ,n=M-g-1:=⟨_,rfl⟩
  obtain ⟨u,haln⟩:∃ n:ℕ,n=g-1-a:=⟨_,rfl⟩
  obtain ⟨v,hben⟩:∃ n:ℕ,n=a-b:=⟨_,rfl⟩
  obtain ⟨w,hgan⟩:∃ n:ℕ,n=b-c:=⟨_,rfl⟩
  have hMn:M=6+3*u+2*v+w+2*r:=by omega
  have hgn:g=5+3*u+2*v+w+r:=by omega
  have han:a=4+2*u+2*v+w+r:=by omega
  have hbn:b=4+2*u+v+w+r:=by omega
  have hcn:c=4+2*u+v+r:=by omega
  clear hRn haln hben hgan
  suffices hGoal:r_rhs (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ)<=2*((Wa:ℝ)+(Wb:ℝ)+(Wc:ℝ)) by
    have hrhs_eq:((single_h_rhs M g h a b c:ℚ):ℝ)=r_rhs (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ):=by
      unfold single_h_rhs r_rhs
      have hM_r:(M:ℝ)=6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ):=by exact_mod_cast hMn
      have hg_r:(g:ℝ)=5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ):=by exact_mod_cast hgn
      have ha_r:(a:ℝ)=4+2*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ):=by exact_mod_cast han
      have hb_r:(b:ℝ)=4+2*(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ):=by exact_mod_cast hbn
      have hc_r:(c:ℝ)=4+2*(u:ℝ)+(v:ℝ)+(r:ℝ):=by exact_mod_cast hcn
      simp only [rCS,rCM,rCA,rCD,rCP,rCN,rC1]
      rw [hM_r,hg_r,ha_r,hb_r,hc_r]
    have hR:((single_h_rhs M g h a b c:ℚ):ℝ)<=((2*(Wa+Wb+Wc):ℚ):ℝ):=by
      rw [hrhs_eq];push_cast;exact hGoal
    exact_mod_cast hR
  have hR0:0<=(r:ℝ):=nCN _
  have hal0:0<=(u:ℝ):=nCN _
  have hbe0:0<=(v:ℝ):=nCN _
  have hga0:0<=(w:ℝ):=nCN _
  have hh2R:2<=(h:ℝ):=by exact_mod_cast hh2
  have hLR:2<=6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ):=by
    have:2+h<=6+3*u+2*v+w+2*r:=by omega
    have h':(2:ℝ)+(h:ℝ)<=6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ):=by exact_mod_cast this
    linarith
  have hLcast:((M-h:ℕ):ℝ)=6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ):=by
    have:M-h+h=6+3*u+2*v+w+2*r:=by omega
    have h':((M-h:ℕ):ℝ)+(h:ℝ)=6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ):=by exact_mod_cast this
    linarith
  have hgcast:(g:ℝ)=5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ):=by exact_mod_cast hgn
  have hdacast:((M-a:ℕ):ℝ)=2+(u:ℝ)+(r:ℝ):=by exact_mod_cast (show M-a=2+u+r by omega)
  have hdbcast:((M-b:ℕ):ℝ)=2+(u:ℝ)+(v:ℝ)+(r:ℝ):=by exact_mod_cast (show M-b=2+u+v+r by omega)
  have hdccast:((M-c:ℕ):ℝ)=2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ):=by exact_mod_cast (show M-c=2+u+v+w+r by omega)
  have hYL_sq:M-h<=g->(YL:ℝ)<=(6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ))^2:=by
    intro hLg
    have hY':YL<=((M-h:ℕ):ℚ)*((M-h:ℕ):ℚ):=by
      have hsub:(M:ℚ)-(h:ℚ)=((M-h:ℕ):ℚ):=(nCS (by omega:h<=M)).symm
      have hleQ:((M-h:ℕ):ℚ)<=(g:ℚ):=by exact_mod_cast hLg
      have hY0:=hYLmax
      rw [hsub,min_eq_right hleQ] at hY0
      exact hY0
    have hYR:(YL:ℝ)<=((M-h:ℕ):ℝ)*((M-h:ℕ):ℝ):=by exact_mod_cast hY'
    rw [hLcast] at hYR;nlinarith
  by_cases h_IV:a+1<=h
  ·
    have hLg:M-h<=g:=by omega
    have hWa':r_ex (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(r:ℝ)) (YL:ℝ)<=(Wa:ℝ):=by
      have:=hWa_ex (by omega);unfold W_ex at this;unfold r_ex
      have h':((6*(g:ℚ)*(M-a:ℕ)+3*((M-a:ℕ)-(g:ℚ))*(M-h:ℕ)-2*(M-h:ℕ)^2-YL)/6:ℚ)<=Wa:=by
        simpa [nCS (by omega:h<=M),nCS (by omega:a<=M)] using this
      have hR':((6*(g:ℝ)*((M-a:ℕ):ℝ)+3*(((M-a:ℕ):ℝ)-(g:ℝ))*((M-h:ℕ):ℝ)-2*((M-h:ℕ):ℝ)^2-(YL:ℝ))/6)<=(Wa:ℝ):=by exact_mod_cast h'
      rwa [hgcast,hdacast,hLcast] at hR'
    have hWb':r_ex (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(r:ℝ)) (YL:ℝ)<=(Wb:ℝ):=by
      have:=hWb_ex (by omega);unfold W_ex at this;unfold r_ex
      have h':((6*(g:ℚ)*(M-b:ℕ)+3*((M-b:ℕ)-(g:ℚ))*(M-h:ℕ)-2*(M-h:ℕ)^2-YL)/6:ℚ)<=Wb:=by
        simpa [nCS (by omega:h<=M),nCS (by omega:b<=M)] using this
      have hR':((6*(g:ℝ)*((M-b:ℕ):ℝ)+3*(((M-b:ℕ):ℝ)-(g:ℝ))*((M-h:ℕ):ℝ)-2*((M-h:ℕ):ℝ)^2-(YL:ℝ))/6)<=(Wb:ℝ):=by exact_mod_cast h'
      rwa [hgcast,hdbcast,hLcast] at hR'
    have hWc':r_ex (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)) (YL:ℝ)<=(Wc:ℝ):=by
      have:=hWc_ex (by omega);unfold W_ex at this;unfold r_ex
      have h':((6*(g:ℚ)*(M-c:ℕ)+3*((M-c:ℕ)-(g:ℚ))*(M-h:ℕ)-2*(M-h:ℕ)^2-YL)/6:ℚ)<=Wc:=by
        simpa [nCS (by omega:h<=M),nCS (by omega:c<=M)] using this
      have hR':((6*(g:ℝ)*((M-c:ℕ):ℝ)+3*(((M-c:ℕ):ℝ)-(g:ℝ))*((M-h:ℕ):ℝ)-2*((M-h:ℕ):ℝ)^2-(YL:ℝ))/6)<=(Wc:ℝ):=by exact_mod_cast h'
      rwa [hgcast,hdccast,hLcast] at hR'
    exact y82 (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR (hYL_sq hLg) hWa' hWb' hWc'
      (y205 hR0 hbe0 hga0 (by exact_mod_cast (show 5+2*u+2*v+w+r<=h by omega))
        (by exact_mod_cast (show h<=5+3*u+2*v+w+r by omega)))
  . by_cases h_III:b+1<=h
    ·
      have hLg:M-h<=g:=by omega
      have hWb':r_ex (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(r:ℝ)) (YL:ℝ)<=(Wb:ℝ):=by
        have:=hWb_ex (by omega);unfold W_ex at this;unfold r_ex
        have h':((6*(g:ℚ)*(M-b:ℕ)+3*((M-b:ℕ)-(g:ℚ))*(M-h:ℕ)-2*(M-h:ℕ)^2-YL)/6:ℚ)<=Wb:=by
          simpa [nCS (by omega:h<=M),nCS (by omega:b<=M)] using this
        have hR':((6*(g:ℝ)*((M-b:ℕ):ℝ)+3*(((M-b:ℕ):ℝ)-(g:ℝ))*((M-h:ℕ):ℝ)-2*((M-h:ℕ):ℝ)^2-(YL:ℝ))/6)<=(Wb:ℝ):=by exact_mod_cast h'
        rwa [hgcast,hdbcast,hLcast] at hR'
      have hWc':r_ex (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)) (YL:ℝ)<=(Wc:ℝ):=by
        have:=hWc_ex (by omega);unfold W_ex at this;unfold r_ex
        have h':((6*(g:ℚ)*(M-c:ℕ)+3*((M-c:ℕ)-(g:ℚ))*(M-h:ℕ)-2*(M-h:ℕ)^2-YL)/6:ℚ)<=Wc:=by
          simpa [nCS (by omega:h<=M),nCS (by omega:c<=M)] using this
        have hR':((6*(g:ℝ)*((M-c:ℕ):ℝ)+3*(((M-c:ℕ):ℝ)-(g:ℝ))*((M-h:ℕ):ℝ)-2*((M-h:ℕ):ℝ)^2-(YL:ℝ))/6)<=(Wc:ℝ):=by exact_mod_cast h'
        rwa [hgcast,hdccast,hLcast] at hR'
      have hWa_fn:∀ daLe:Bool,(if daLe then 2*((M-a:ℕ):ℚ)<=((M-h:ℕ):ℚ) else ((M-h:ℕ):ℚ)<=2*((M-a:ℕ):ℚ)) →
          r_s0v1h (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(r:ℝ)) daLe<=(Wa:ℝ):=by
        intro daLe hch
        have h1:=hWa_s0_v1 (by omega)
        have h1':W_s0 ((M-h:ℕ):ℚ) (g:ℚ) ((M-a:ℕ):ℚ) (v1_exact ((M-h:ℕ):ℚ) ((M-a:ℕ):ℚ))<=Wa:=by
          simpa [nCS (by omega:h<=M),nCS (by omega:a<=M)] using h1
        have h2:=y131 hL2Q (nCN _) (by exact_mod_cast (show M-a<=M-h by omega))
          (by exact_mod_cast (show M-a+1<=g by omega)) h1' daLe hch
        simp only [rCN] at h2;rwa [hLcast,hgcast,hdacast] at h2
      by_cases hbe3:u+r+3<=v
      . by_cases hda:2*(M-a)<=M-h
        . exact y49 true (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR (hYL_sq hLg)
            (hWa_fn true (by simp;exact_mod_cast hda)) hWb' hWc'
            (y72 hR0 hal0 hga0 (by exact_mod_cast hbe3)
              (by exact_mod_cast (show 5+2*u+v+w+r<=h by omega))
              (by exact_mod_cast (show h<=2+u+2*v+w by omega)))
        . exact y49 false (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR (hYL_sq hLg)
            (hWa_fn false (by simp;exact_mod_cast (show M-h<=2*(M-a) by omega))) hWb' hWc'
            (y61 hR0 hal0 hga0 (by exact_mod_cast hbe3)
              (by exact_mod_cast (show 2+u+2*v+w<=h by omega))
              (by exact_mod_cast (show h<=4+2*u+2*v+w+r by omega)))
      . exact y49 false (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR (hYL_sq hLg)
          (hWa_fn false (by simp;exact_mod_cast (show M-h<=2*(M-a) by omega))) hWb' hWc'
          (y66 hR0 hal0 hga0 (by exact_mod_cast (show 1<=v by omega))
            (by exact_mod_cast (show v<=u+r+3 by omega))
            (by exact_mod_cast (show 5+2*u+v+w+r<=h by omega))
            (by exact_mod_cast (show h<=4+2*u+2*v+w+r by omega)))
    . by_cases h_II:c+1<=h
      ·
        have hLg:M-h<=g:=by omega
        have hWc':r_ex (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)) (YL:ℝ)<=(Wc:ℝ):=by
          have:=hWc_ex (by omega);unfold W_ex at this;unfold r_ex
          have h':((6*(g:ℚ)*(M-c:ℕ)+3*((M-c:ℕ)-(g:ℚ))*(M-h:ℕ)-2*(M-h:ℕ)^2-YL)/6:ℚ)<=Wc:=by
            simpa [nCS (by omega:h<=M),nCS (by omega:c<=M)] using this
          have hR':((6*(g:ℝ)*((M-c:ℕ):ℝ)+3*(((M-c:ℕ):ℝ)-(g:ℝ))*((M-h:ℕ):ℝ)-2*((M-h:ℕ):ℝ)^2-(YL:ℝ))/6)<=(Wc:ℝ):=by exact_mod_cast h'
          rwa [hgcast,hdccast,hLcast] at hR'
        have hWa2_fn:∀ daLe:Bool,(if daLe then 2*((M-a:ℕ):ℚ)<=((M-h:ℕ):ℚ) else ((M-h:ℕ):ℚ)<=2*((M-a:ℕ):ℚ)) →
            r_s0v2 (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(r:ℝ)) (YL:ℝ) daLe<=(Wa:ℝ):=by
          intro daLe hch
          have h1':W_s0 ((M-h:ℕ):ℚ) (g:ℚ) ((M-a:ℕ):ℚ) (v2_bound ((M-h:ℕ):ℚ) ((M-a:ℕ):ℚ) YL)<=Wa:=by
            simpa [nCS (by omega:h<=M),nCS (by omega:a<=M)] using hWa_s0_v2 (by omega)
          have h2:=y159 (by exact_mod_cast (by omega:0 < M-h)) h1' daLe hch
          simp only [rCN] at h2;rwa [hLcast,hgcast,hdacast] at h2
        have hWb2_fn:∀ dbLe:Bool,(if dbLe then 2*((M-b:ℕ):ℚ)<=((M-h:ℕ):ℚ) else ((M-h:ℕ):ℚ)<=2*((M-b:ℕ):ℚ)) →
            r_s0v2 (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(r:ℝ)) (YL:ℝ) dbLe<=(Wb:ℝ):=by
          intro dbLe hch
          have h1':W_s0 ((M-h:ℕ):ℚ) (g:ℚ) ((M-b:ℕ):ℚ) (v2_bound ((M-h:ℕ):ℚ) ((M-b:ℕ):ℚ) YL)<=Wb:=by
            simpa [nCS (by omega:h<=M),nCS (by omega:b<=M)] using hWb_s0_v2 (by omega)
          have h2:=y159 (by exact_mod_cast (by omega:0 < M-h)) h1' dbLe hch
          simp only [rCN] at h2;rwa [hLcast,hgcast,hdbcast] at h2
        have hYL0R:(0:ℝ)<=(YL:ℝ):=by exact_mod_cast hYL0
        by_cases hdb:2*(M-b)<=M-h
        . exact y103 true true (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR hYL0R (hYL_sq hLg)
            (hWa2_fn true (by simp;exact_mod_cast (show 2*(M-a)<=M-h by omega)))
            (hWb2_fn true (by simp;exact_mod_cast hdb)) hWc'
            (y79 false hR0 hal0 hbe0 (by exact_mod_cast (show u+v+r+3<=w by omega))
              (by exact_mod_cast (show 5+2*u+v+r<=h by omega))
              (by exact_mod_cast (show h<=2+u+w by omega)))
            (y79 true hR0 hal0 hbe0 (by exact_mod_cast (show u+v+r+3<=w by omega))
              (by exact_mod_cast (show 5+2*u+v+r<=h by omega))
              (by exact_mod_cast (show h<=2+u+w by omega)))
        . by_cases hda:2*(M-a)<=M-h
          ·
            refine y103 true false (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR hYL0R (hYL_sq hLg)
              (hWa2_fn true (by simp;exact_mod_cast hda))
              (hWb2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc' ?_ ?_
            . by_cases hga_hi:u+v+r+3<=w
              . by_cases hbe_lo:v<=u+r+2
                . exact y42 false hR0 hal0 hbe0 (by exact_mod_cast hbe_lo) (by exact_mod_cast hga_hi)
                    (by exact_mod_cast (show 2+u+w<=h by omega)) (by exact_mod_cast (show h<=2+u+2*v+w by omega))
                . exact y50 false hR0 hal0 (by exact_mod_cast (show u+r+2<=v by omega)) (by exact_mod_cast hga_hi)
                    (by exact_mod_cast (show 2+u+w<=h by omega)) (by exact_mod_cast (show h<=4+2*u+v+w+r by omega))
              . by_cases hbe_lo:v<=u+r+2
                . exact y59 false hR0 hal0 hbe0 (by exact_mod_cast hbe_lo)
                    (by have:u+r+3<=w+v:=by omega
                        have h':(u:ℝ)+(r:ℝ)+3<=(w:ℝ)+(v:ℝ):=by exact_mod_cast this
                        linarith)
                    (by exact_mod_cast (show w<=u+v+r+3 by omega))
                    (by exact_mod_cast (show 5+2*u+v+r<=h by omega)) (by exact_mod_cast (show h<=2+u+2*v+w by omega))
                . exact y60 false hR0 hal0 (by exact_mod_cast (show u+r+2<=v by omega))
                    (by exact_mod_cast (show 1<=w by omega)) (by exact_mod_cast (show w<=u+v+r+3 by omega))
                    (by exact_mod_cast (show 5+2*u+v+r<=h by omega)) (by exact_mod_cast (show h<=4+2*u+v+w+r by omega))
            . by_cases hga_hi:u+v+r+3<=w
              . by_cases hbe_lo:v<=u+r+2
                . exact y42 true hR0 hal0 hbe0 (by exact_mod_cast hbe_lo) (by exact_mod_cast hga_hi)
                    (by exact_mod_cast (show 2+u+w<=h by omega)) (by exact_mod_cast (show h<=2+u+2*v+w by omega))
                . exact y50 true hR0 hal0 (by exact_mod_cast (show u+r+2<=v by omega)) (by exact_mod_cast hga_hi)
                    (by exact_mod_cast (show 2+u+w<=h by omega)) (by exact_mod_cast (show h<=4+2*u+v+w+r by omega))
              . by_cases hbe_lo:v<=u+r+2
                . exact y59 true hR0 hal0 hbe0 (by exact_mod_cast hbe_lo)
                    (by have:u+r+3<=w+v:=by omega
                        have h':(u:ℝ)+(r:ℝ)+3<=(w:ℝ)+(v:ℝ):=by exact_mod_cast this
                        linarith)
                    (by exact_mod_cast (show w<=u+v+r+3 by omega))
                    (by exact_mod_cast (show 5+2*u+v+r<=h by omega)) (by exact_mod_cast (show h<=2+u+2*v+w by omega))
                . exact y60 true hR0 hal0 (by exact_mod_cast (show u+r+2<=v by omega))
                    (by exact_mod_cast (show 1<=w by omega)) (by exact_mod_cast (show w<=u+v+r+3 by omega))
                    (by exact_mod_cast (show 5+2*u+v+r<=h by omega)) (by exact_mod_cast (show h<=4+2*u+v+w+r by omega))
          ·
            have hbe_lo:v<=u+r+2:=by omega
            refine y103 false false (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR hYL0R (hYL_sq hLg)
              (hWa2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-a) by omega)))
              (hWb2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc' ?_ ?_
            . by_cases hga_cut:u+r+3<=w+v
              . exact y55 false hR0 hal0 hbe0 (by exact_mod_cast hbe_lo)
                  (by have h':(u:ℝ)+(r:ℝ)+3<=(w:ℝ)+(v:ℝ):=(by exact_mod_cast hga_cut);linarith)
                  (by exact_mod_cast (show 2+u+2*v+w<=h by omega))
                  (by exact_mod_cast (show h<=4+2*u+v+w+r by omega))
              . exact y63 false hR0 hal0 hbe0 (by exact_mod_cast hbe_lo)
                  (by exact_mod_cast (show 1<=w by omega))
                  (by have:w+v<=u+r+3:=by omega
                      have h':(w:ℝ)+(v:ℝ)<=(u:ℝ)+(r:ℝ)+3:=(by exact_mod_cast this);linarith)
                  (by exact_mod_cast (show 5+2*u+v+r<=h by omega))
                  (by exact_mod_cast (show h<=4+2*u+v+w+r by omega))
            . by_cases hga_cut:u+r+3<=w+v
              . exact y55 true hR0 hal0 hbe0 (by exact_mod_cast hbe_lo)
                  (by have h':(u:ℝ)+(r:ℝ)+3<=(w:ℝ)+(v:ℝ):=(by exact_mod_cast hga_cut);linarith)
                  (by exact_mod_cast (show 2+u+2*v+w<=h by omega))
                  (by exact_mod_cast (show h<=4+2*u+v+w+r by omega))
              . exact y63 true hR0 hal0 hbe0 (by exact_mod_cast hbe_lo)
                  (by exact_mod_cast (show 1<=w by omega))
                  (by have:w+v<=u+r+3:=by omega
                      have h':(w:ℝ)+(v:ℝ)<=(u:ℝ)+(r:ℝ)+3:=(by exact_mod_cast this);linarith)
                  (by exact_mod_cast (show 5+2*u+v+r<=h by omega))
                  (by exact_mod_cast (show h<=4+2*u+v+w+r by omega))
      ·
        by_cases h_Ia:2*(M-c)<=M-h
        ·
          have hIa_cast:∀ (t:ℕ) (W:ℚ),t<=M->2*(M-t)<=M-h →
              W_s0 (M-h) g (M-t) (v1_exact (M-h) (M-t))<=W →
              (3*(5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ))*((M-t:ℕ):ℝ)^2+((M-t:ℕ):ℝ)^3+((M-t:ℕ):ℝ)^2)/(6*(6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)))
             +((5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ))-((M-t:ℕ):ℝ)-1)*(((M-t:ℕ):ℝ)*((6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ))-((M-t:ℕ):ℝ))/((6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ))*((6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ))+2)))<=(W:ℝ):=by
            intro t W htM h2t hW
            have h1':W_s0 ((M-h:ℕ):ℚ) (g:ℚ) ((M-t:ℕ):ℚ) (v1_exact ((M-h:ℕ):ℚ) ((M-t:ℕ):ℚ))<=W:=by
              simpa [nCS (by omega:h<=M),nCS htM] using hW
            have hR':((W_s0 ((M-h:ℕ):ℚ) (g:ℚ) ((M-t:ℕ):ℚ) (v1_exact ((M-h:ℕ):ℚ) ((M-t:ℕ):ℚ)):ℚ):ℝ)<=(W:ℝ):=by exact_mod_cast h1'
            unfold W_s0 v1_exact at hR'
            push_cast at hR'
            rw [hgcast,hLcast] at hR'
            have h2tR:2*((M-t:ℕ):ℝ)<=6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ):=by
              rw [← hLcast];exact_mod_cast h2t
            rw [min_eq_left (by linarith),max_eq_left (by linarith)] at hR'
            simpa using hR'
          have hWa':=hIa_cast a Wa (by omega) (by omega) (hWa_s0_v1 (by omega));rw [hdacast] at hWa'
          have hWb':=hIa_cast b Wb (by omega) (by omega) (hWb_s0_v1 (by omega));rw [hdbcast] at hWb'
          have hWc':=hIa_cast c Wc (by omega) h_Ia (hWc_s0_v1 (by omega));rw [hdccast] at hWc'
          exact y104 (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR hWa' hWb' hWc'
            (y193 hR0 hbe0 hga0 hh2R (by
              have:h+w<=2+u:=by omega
              have h':(h:ℝ)+(w:ℝ)<=2+(u:ℝ):=(by exact_mod_cast this);linarith))
        ·
          have hWa1_fn:∀ daLe:Bool,(if daLe then 2*((M-a:ℕ):ℚ)<=((M-h:ℕ):ℚ) else ((M-h:ℕ):ℚ)<=2*((M-a:ℕ):ℚ)) →
              r_s0v1h (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(r:ℝ)) daLe<=(Wa:ℝ):=by
            intro daLe hch
            have h1':W_s0 ((M-h:ℕ):ℚ) (g:ℚ) ((M-a:ℕ):ℚ) (v1_exact ((M-h:ℕ):ℚ) ((M-a:ℕ):ℚ))<=Wa:=by
              simpa [nCS (by omega:h<=M),nCS (by omega:a<=M)] using hWa_s0_v1 (by omega)
            have h2:=y131 hL2Q (nCN _) (by exact_mod_cast (show M-a<=M-h by omega))
              (by exact_mod_cast (show M-a+1<=g by omega)) h1' daLe hch
            simp only [rCN] at h2;rwa [hLcast,hgcast,hdacast] at h2
          have hWb1_fn:∀ dbLe:Bool,(if dbLe then 2*((M-b:ℕ):ℚ)<=((M-h:ℕ):ℚ) else ((M-h:ℕ):ℚ)<=2*((M-b:ℕ):ℚ)) →
              r_s0v1h (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(r:ℝ)) dbLe<=(Wb:ℝ):=by
            intro dbLe hch
            have h1':W_s0 ((M-h:ℕ):ℚ) (g:ℚ) ((M-b:ℕ):ℚ) (v1_exact ((M-h:ℕ):ℚ) ((M-b:ℕ):ℚ))<=Wb:=by
              simpa [nCS (by omega:h<=M),nCS (by omega:b<=M)] using hWb_s0_v1 (by omega)
            have h2:=y131 hL2Q (nCN _) (by exact_mod_cast (show M-b<=M-h by omega))
              (by exact_mod_cast (show M-b+1<=g by omega)) h1' dbLe hch
            simp only [rCN] at h2;rwa [hLcast,hgcast,hdbcast] at h2
          have hWc1_F:r_s0v1h (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)) false<=(Wc:ℝ):=by
            have h1':W_s0 ((M-h:ℕ):ℚ) (g:ℚ) ((M-c:ℕ):ℚ) (v1_exact ((M-h:ℕ):ℚ) ((M-c:ℕ):ℚ))<=Wc:=by
              simpa [nCS (by omega:h<=M),nCS (by omega:c<=M)] using hWc_s0_v1 (by omega)
            have h2:=y131 hL2Q (nCN _) (by exact_mod_cast (show M-c<=M-h by omega))
              (by exact_mod_cast (show M-c+1<=g by omega)) h1' false (by simp;exact_mod_cast (show M-h<=2*(M-c) by omega))
            simp only [rCN] at h2;rwa [hLcast,hgcast,hdccast] at h2
          have hWa2_fn:∀ daLe:Bool,(if daLe then 2*((M-a:ℕ):ℚ)<=((M-h:ℕ):ℚ) else ((M-h:ℕ):ℚ)<=2*((M-a:ℕ):ℚ)) →
              r_s0v2 (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(r:ℝ)) (YL:ℝ) daLe<=(Wa:ℝ):=by
            intro daLe hch
            have h1':W_s0 ((M-h:ℕ):ℚ) (g:ℚ) ((M-a:ℕ):ℚ) (v2_bound ((M-h:ℕ):ℚ) ((M-a:ℕ):ℚ) YL)<=Wa:=by
              simpa [nCS (by omega:h<=M),nCS (by omega:a<=M)] using hWa_s0_v2 (by omega)
            have h2:=y159 (by exact_mod_cast (by omega:0 < M-h)) h1' daLe hch
            simp only [rCN] at h2;rwa [hLcast,hgcast,hdacast] at h2
          have hWb2_fn:∀ dbLe:Bool,(if dbLe then 2*((M-b:ℕ):ℚ)<=((M-h:ℕ):ℚ) else ((M-h:ℕ):ℚ)<=2*((M-b:ℕ):ℚ)) →
              r_s0v2 (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(r:ℝ)) (YL:ℝ) dbLe<=(Wb:ℝ):=by
            intro dbLe hch
            have h1':W_s0 ((M-h:ℕ):ℚ) (g:ℚ) ((M-b:ℕ):ℚ) (v2_bound ((M-h:ℕ):ℚ) ((M-b:ℕ):ℚ) YL)<=Wb:=by
              simpa [nCS (by omega:h<=M),nCS (by omega:b<=M)] using hWb_s0_v2 (by omega)
            have h2:=y159 (by exact_mod_cast (by omega:0 < M-h)) h1' dbLe hch
            simp only [rCN] at h2;rwa [hLcast,hgcast,hdbcast] at h2
          have hWc2_v1h:r_s2v1h (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)) (YL:ℝ)<=(Wc:ℝ):=by
            have h1':W_s2 ((M-h:ℕ):ℚ) (g:ℚ) ((M-c:ℕ):ℚ) YL (v1_exact ((M-h:ℕ):ℚ) ((M-c:ℕ):ℚ))<=Wc:=by
              simpa [nCS (by omega:h<=M),nCS (by omega:c<=M)] using hWc_s2_v1 (by omega) (by omega)
            have h2:=y143 hL2Q (nCN _) (by exact_mod_cast (show M-c<=M-h by omega))
              (by exact_mod_cast (show M-c<=g+(M-h) by omega)) h1'
            simp only [rCN] at h2;rwa [hLcast,hgcast,hdccast] at h2
          have hWc2_v2:r_s2v2 (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)) (YL:ℝ)<=(Wc:ℝ):=by
            have h1':W_s2 ((M-h:ℕ):ℚ) (g:ℚ) ((M-c:ℕ):ℚ) YL (v2_bound ((M-h:ℕ):ℚ) ((M-c:ℕ):ℚ) YL)<=Wc:=by
              simpa [nCS (by omega:h<=M),nCS (by omega:c<=M)] using hWc_s2_v2 (by omega) (by omega)
            have h2:=y189 (by exact_mod_cast (by omega:0 < M-h)) (by exact_mod_cast (show M-h<=2*(M-c) by omega)) h1'
            simp only [rCN] at h2;rwa [hLcast,hgcast,hdccast] at h2
          have hWc3_v1h:r_s3v1h (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ)) (5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)) (YL:ℝ)<=(Wc:ℝ):=by
            have h1':W_s3 ((M-h:ℕ):ℚ) (g:ℚ) ((M-c:ℕ):ℚ) YL (v1_exact ((M-h:ℕ):ℚ) ((M-c:ℕ):ℚ))<=Wc:=by
              simpa [nCS (by omega:h<=M),nCS (by omega:c<=M)] using hWc_s3_v1 (by omega) (by omega)
            have h2:=y134 hL2Q (nCN _) (by exact_mod_cast (show M-c<=M-h by omega))
              (by positivity) h1'
            simp only [rCN] at h2;rwa [hLcast,hgcast,hdccast] at h2
          by_cases h_slim:2*h<=6+4*u+2*v+w
          . by_cases h_P2:2*r+2*u+3*v+7<=w
            ·
              exact y118 true true (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR
                (by have:2*r+2<=u+v+w+h:=by omega
                    have h':2*(r:ℝ)+2<=(u:ℝ)+(v:ℝ)+(w:ℝ)+(h:ℝ):=(by exact_mod_cast this);linarith)
                (hWa1_fn true (by simp;exact_mod_cast (show 2*(M-a)<=M-h by omega)))
                (hWb1_fn true (by simp;exact_mod_cast (show 2*(M-b)<=M-h by omega)))
                hWc3_v1h
                (hWa2_fn true (by simp;exact_mod_cast (show 2*(M-a)<=M-h by omega)))
                (hWb2_fn true (by simp;exact_mod_cast (show 2*(M-b)<=M-h by omega)))
                hWc2_v1h
                (y312 hR0 hal0 hbe0 (by exact_mod_cast h_P2) hh2R (by exact_mod_cast (show h<=4+2*u+v+r by omega)))
            ·
              have hga_P1:w<=2*r+2*u+3*v+6:=by omega
              have hga_P1R:(w:ℝ)<=2*(r:ℝ)+2*(u:ℝ)+3*(v:ℝ)+6:=by exact_mod_cast hga_P1
              have hTrip0:=hTriple (by omega) (by omega)
              have hTripR:((W_triple_h M g h a b c:ℚ):ℝ)<=(Wa:ℝ)+(Wb:ℝ)+(Wc:ℝ):=by exact_mod_cast hTrip0
              have hP1_run:∀ (pa pb pc cerr:Bool),
                  (if pa then (h:ℝ)<=2+(u:ℝ) else 2+(u:ℝ)<=(h:ℝ)) →
                  (if pb then (h:ℝ)<=2+(u:ℝ)+(v:ℝ) else 2+(u:ℝ)+(v:ℝ)<=(h:ℝ)) →
                  (if pc then (h:ℝ)<=2+(u:ℝ)+(v:ℝ)+(w:ℝ) else 2+(u:ℝ)+(v:ℝ)+(w:ℝ)<=(h:ℝ)) →
                  (if cerr then 2+(u:ℝ)+(r:ℝ)<=(w:ℝ) else (w:ℝ)<=2+(u:ℝ)+(r:ℝ)) →
                  0<=y229 pa pb pc cerr (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) →
                  r_rhs (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ)<=2*((Wa:ℝ)+(Wb:ℝ)+(Wc:ℝ)):=by
                intro pa pb pc cerr hpa hpb hpc hce hQ
                set L:=6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(h:ℝ) with _L
                have hLpos:0 < L:=by dsimp [L];linarith
                have hL2pos:0 < L+2:=by linarith
                have hdcL:2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)<=L:=by
                  dsimp [L];have:M-c<=M-h:=by omega
                  have h':((M-c:ℕ):ℝ)<=((M-h:ℕ):ℝ):=by exact_mod_cast this
                  rwa [hdccast,hLcast] at h'
                have h2dc:L < 2*(2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)):=by
                  dsimp [L];have:M-h < 2*(M-c):=by omega
                  have h':((M-h:ℕ):ℝ) < 2*((M-c:ℕ):ℝ):=by exact_mod_cast this
                  rwa [hdccast,hLcast] at h'
                have hTrip_eq:((W_triple_h M g h a b c:ℚ):ℝ) =
                    ((r:ℝ)+(h:ℝ))*((r:ℝ)+(h:ℝ)+1)
                   +y102 1 L (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)) (h:ℝ) (2+(u:ℝ)+(r:ℝ)) (2+(u:ℝ)) pa false/(6*L*(L+2))
                   +y102 1 L (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)) (h:ℝ) (2+(u:ℝ)+(v:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)) pb false/(6*L*(L+2))
                   +y102 1 L (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)) (h:ℝ) (2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(w:ℝ)) pc cerr/(6*L*(L+2)):=by
                  unfold W_triple_h W_triple_term v1_exact
                  have hM_r:(M:ℝ)=6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ):=by exact_mod_cast hMn
                  have ha_r:(a:ℝ)=4+2*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ):=by exact_mod_cast han
                  have hb_r:(b:ℝ)=4+2*(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ):=by exact_mod_cast hbn
                  have hc_r:(c:ℝ)=4+2*(u:ℝ)+(v:ℝ)+(r:ℝ):=by exact_mod_cast hcn
                  simp only [apply_ite (Rat.cast (K:=ℝ)),<-Rat.cast_eq_zero (α:=ℝ),<-Rat.cast_le (K:=ℝ),rCMx,rCMn,
                    rCA,rCS,rCM,rCD,rCP,rCN,rCO,rCZ,rC1]
                  rw [hM_r,hgcast,ha_r,hb_r,hc_r]
                  have hta:=y1 L (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)) (h:ℝ) (2+(u:ℝ)+(r:ℝ)) (2+(u:ℝ)) pa false hLpos hL2pos
                    (by linarith) hpa
                    (by intro _;simp only [bFT,↓reduceIte];exact le_min (by linarith) (by linarith)) (by simp)
                  have htb:=y1 L (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)) (h:ℝ) (2+(u:ℝ)+(v:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)) pb false hLpos hL2pos
                    (by linarith) hpb
                    (by intro _;simp only [bFT,↓reduceIte];exact le_min (by linarith) (by linarith)) (by simp)
                  have htc:=y1 L (6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)) (h:ℝ) (2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)) (2+(u:ℝ)+(v:ℝ)+(w:ℝ)) pc cerr hLpos hL2pos
                    (by linarith) hpc
                    (by intro _
                        have hminc:min (2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)) (L-(2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)))=L-(2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ)):=min_eq_right (by linarith)
                        rw [hminc];cases cerr <;> (simp at hce ⊢;dsimp [L];linarith))
                    (by intro _;exact min_eq_right (by linarith))
                  have s1:6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ))-1=(r:ℝ):=by ring
                  have s2:2*(5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ))+2-(6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ))=6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ):=by ring
                  have s3:6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(4+2*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ))=2+(u:ℝ)+(r:ℝ):=by ring
                  have s4:5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)+1-(4+2*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ))=2+(u:ℝ):=by ring
                  have s5:6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(4+2*(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ))=2+(u:ℝ)+(v:ℝ)+(r:ℝ):=by ring
                  have s6:5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)+1-(4+2*(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ))=2+(u:ℝ)+(v:ℝ):=by ring
                  have s7:6+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+2*(r:ℝ)-(4+2*(u:ℝ)+(v:ℝ)+(r:ℝ))=2+(u:ℝ)+(v:ℝ)+(w:ℝ)+(r:ℝ):=by ring
                  have s8:5+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)+(r:ℝ)+1-(4+2*(u:ℝ)+(v:ℝ)+(r:ℝ))=2+(u:ℝ)+(v:ℝ)+(w:ℝ):=by ring
                  rw [s1,s2,s3,s4,s5,s6,s7,s8]
                  dsimp only [L] at hta htb htc ⊢
                  rw [hta,htb,htc]
                exact y202 pa pb pc cerr (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ)
                  hR0 hal0 hbe0 hga0 hh2R hLR hpa hpb hpc hce hdcL h2dc (by rwa [← hTrip_eq]) hQ
              have hslimR:(h:ℝ)<=3+2*(u:ℝ)+(v:ℝ)+(w:ℝ)/2:=by
                have h':2*(h:ℝ)<=6+4*(u:ℝ)+2*(v:ℝ)+(w:ℝ):=(by exact_mod_cast h_slim);linarith
              have hcR:(h:ℝ)<=4+2*(u:ℝ)+(v:ℝ)+(r:ℝ):=by exact_mod_cast (show h<=4+2*u+v+r by omega)
              have h2dcR:3+(u:ℝ)-(w:ℝ)<=(h:ℝ):=by
                have:3+u<=h+w:=by omega
                have h':3+(u:ℝ)<=(h:ℝ)+(w:ℝ):=(by exact_mod_cast this);linarith
              by_cases h1:2+u+v+w<=h
              ·
                have h1R:2+(u:ℝ)+(v:ℝ)+(w:ℝ)<=(h:ℝ):=by exact_mod_cast h1
                by_cases hcs:2+2*r<=w
                . have hcsR:2+2*(r:ℝ)<=(w:ℝ):=by exact_mod_cast hcs
                  exact hP1_run false false false false (by simp;linarith) (by simp;linarith) (by simp;linarith)
                    (by simp;linarith) (y226 hR0 hbe0 (by linarith) hcsR (by linarith) h1R hcR)
                . have hcsR:(w:ℝ)<=2+2*(r:ℝ):=by exact_mod_cast (show w<=2+2*r by omega)
                  by_cases hRa:r<=u
                  . exact hP1_run false false false false (by simp;linarith) (by simp;linarith) (by simp;linarith)
                      (by simp;linarith) (y157 hR0 hbe0 (by exact_mod_cast hRa) hga0 hcsR h1R hslimR)
                  . exact hP1_run false false false false (by simp;linarith) (by simp;linarith) (by simp;linarith)
                      (by simp;linarith) (y164 hal0 hbe0 (by exact_mod_cast (show u<=r by omega)) hga0 (by linarith) h1R hslimR)
              . by_cases h2:2+u+v<=h
                ·
                  have h2R:2+(u:ℝ)+(v:ℝ)<=(h:ℝ):=by exact_mod_cast h2
                  have hucR:(h:ℝ)<=2+(u:ℝ)+(v:ℝ)+(w:ℝ):=by exact_mod_cast (show h<=2+u+v+w by omega)
                  have hga1R:1<=(w:ℝ):=by exact_mod_cast (show 1<=w by omega)
                  by_cases hce:w<=2+u+r
                  . have hceR:(w:ℝ)<=2+(u:ℝ)+(r:ℝ):=by exact_mod_cast hce
                    by_cases hus:w<=2+2*u
                    . have husR:(w:ℝ)<=2+2*(u:ℝ):=by exact_mod_cast hus
                      by_cases hRa:r<=u
                      . exact hP1_run false false true false (by simp;linarith) (by simp;linarith) (by simp;linarith)
                          (by simp;linarith) (y182 hR0 hbe0 (by exact_mod_cast hRa) hga1R hceR h2R hucR)
                      . exact hP1_run false false true false (by simp;linarith) (by simp;linarith) (by simp;linarith)
                          (by simp;linarith) (y169 hal0 hbe0 (by exact_mod_cast (show u<=r by omega)) hga1R husR h2R hucR)
                    . exact hP1_run false false true false (by simp;linarith) (by simp;linarith) (by simp;linarith)
                        (by simp;linarith) (y213 hal0 hbe0 (by exact_mod_cast (show u<=r by omega))
                          (by exact_mod_cast (show 2+2*u<=w by omega)) hceR h2R hslimR)
                  . have hceR:2+(u:ℝ)+(r:ℝ)<=(w:ℝ):=by exact_mod_cast (show 2+u+r<=w by omega)
                    by_cases hsc:w<=2+2*r
                    . exact hP1_run false false true true (by simp;linarith) (by simp;linarith) (by simp;linarith)
                        (by simp;linarith) (y223 hal0 hbe0 (by exact_mod_cast (show u<=r by omega))
                          hceR (by exact_mod_cast hsc) h2R hslimR)
                    . by_cases hRa:r<=u
                      . exact hP1_run false false true true (by simp;linarith) (by simp;linarith) (by simp;linarith)
                          (by simp;linarith) (y185 hR0 hbe0 (by exact_mod_cast hRa) hceR hga_P1R h2R hcR)
                      . exact hP1_run false false true true (by simp;linarith) (by simp;linarith) (by simp;linarith)
                          (by simp;linarith) (y166 hal0 hbe0 (by exact_mod_cast (show u<=r by omega))
                            (by exact_mod_cast (show 2+2*r<=w by omega)) hga_P1R h2R hcR)
                . by_cases h3:2+u<=h
                  ·
                    have h3R:2+(u:ℝ)<=(h:ℝ):=by exact_mod_cast h3
                    have hubR:(h:ℝ)<=2+(u:ℝ)+(v:ℝ):=by exact_mod_cast (show h<=2+u+v by omega)
                    by_cases hga0n:w=0
                    . have hgaeq:(w:ℝ)=0:=by simp [hga0n]
                      rw [hgaeq] at h2dcR
                      exact hP1_run false true true false (by simp;linarith) (by simp;linarith) (by simp;linarith)
                        (by simp;linarith) (by rw [hgaeq];exact y215 hR0 hal0 (by exact_mod_cast (show 1<=v by omega)) (by linarith) hubR)
                    . have hga1R:1<=(w:ℝ):=by exact_mod_cast (show 1<=w by omega)
                      by_cases hce:w<=2+u+r
                      . exact hP1_run false true true false (by simp;linarith) (by simp;linarith) (by simp;linarith)
                          (by simp;exact_mod_cast hce) (y194 hR0 hal0 hbe0 hga1R (by exact_mod_cast hce) h3R hubR)
                      . exact hP1_run false true true true (by simp;linarith) (by simp;linarith) (by simp;linarith)
                          (by simp;exact_mod_cast (show 2+u+r<=w by omega))
                          (y210 hR0 hal0 hbe0 (by exact_mod_cast (show 2+u+r<=w by omega)) hga_P1R h3R hubR)
                  ·
                    have huaR:(h:ℝ)<=2+(u:ℝ):=by exact_mod_cast (show h<=2+u by omega)
                    by_cases hga_a:w<=1+u
                    . exact hP1_run true true true false (by simp;linarith) (by simp;linarith) (by simp;linarith)
                        (by simp;exact_mod_cast (show w<=2+u+r by omega))
                        (y227 hR0 hal0 hbe0 (by exact_mod_cast (show 1<=w by omega)) (by exact_mod_cast hga_a) h2dcR huaR)
                    . by_cases hce:w<=2+u+r
                      . exact hP1_run true true true false (by simp;linarith) (by simp;linarith) (by simp;linarith)
                          (by simp;exact_mod_cast hce)
                          (y209 hR0 hal0 hbe0 (by exact_mod_cast (show 1+u<=w by omega)) (by exact_mod_cast hce) hh2R huaR)
                      . exact hP1_run true true true true (by simp;linarith) (by simp;linarith) (by simp;linarith)
                          (by simp;exact_mod_cast (show 2+u+r<=w by omega))
                          (y196 hR0 hal0 hbe0 (by exact_mod_cast (show 2+u+r<=w by omega)) hga_P1R hh2R huaR)
          ·
            have ht1_nn:7/2+2*(u:ℝ)+(v:ℝ)+(w:ℝ)/2<=(h:ℝ):=by
              have:7+4*u+2*v+w<=2*h:=by omega
              have h':7+4*(u:ℝ)+2*(v:ℝ)+(w:ℝ)<=2*(h:ℝ):=(by exact_mod_cast this);linarith
            by_cases h_4a:4*(2*(M-c)-(M-h))<=M-h
            ·
              have hR_4a:7/4+3/2*(u:ℝ)+3/2*(v:ℝ)+11/4*(w:ℝ)+5/2*((h:ℝ)-(7/2+2*(u:ℝ)+(v:ℝ)+(w:ℝ)/2))<=(r:ℝ):=by
                have:5*h+3*w<=14+7*u+2*v+2*r:=by omega
                have h':5*(h:ℝ)+3*(w:ℝ)<=14+7*(u:ℝ)+2*(v:ℝ)+2*(r:ℝ):=(by exact_mod_cast this);linarith
              by_cases hdb:2*(M-b)<=M-h
              . exact y170 true true (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR
                  (hWa1_fn true (by simp;exact_mod_cast (show 2*(M-a)<=M-h by omega)))
                  (hWb1_fn true (by simp;exact_mod_cast hdb)) hWc1_F
                  (y218 hal0 hbe0 ht1_nn hR_4a (by
                    have:h<=2+u+w:=by omega
                    have h':(h:ℝ)<=2+(u:ℝ)+(w:ℝ):=(by exact_mod_cast this);linarith))
              . by_cases hda:2*(M-a)<=M-h
                . refine y170 true false (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR
                    (hWa1_fn true (by simp;exact_mod_cast hda))
                    (hWb1_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc1_F ?_
                  by_cases hga_cut:3+2*(u:ℝ)+2*((h:ℝ)-(7/2+2*(u:ℝ)+(v:ℝ)+(w:ℝ)/2))<=(w:ℝ)
                  . exact y186 hal0 ht1_nn hR_4a hga_cut (by
                      have:2+u+w<=h:=by omega
                      have h':2+(u:ℝ)+(w:ℝ)<=(h:ℝ):=(by exact_mod_cast this);linarith)
                  . exact y175 hal0 hga0 ht1_nn hR_4a (by linarith) (by
                      have:h<=2+u+2*v+w:=by omega
                      have h':(h:ℝ)<=2+(u:ℝ)+2*(v:ℝ)+(w:ℝ):=(by exact_mod_cast this);linarith)
                . exact y170 false false (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR
                    (hWa1_fn false (by simp;exact_mod_cast (show M-h<=2*(M-a) by omega)))
                    (hWb1_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc1_F
                    (y219 hal0 hbe0 hga0 ht1_nn hR_4a (by
                      have:2+u+2*v+w<=h:=by omega
                      have h':2+(u:ℝ)+2*(v:ℝ)+(w:ℝ)<=(h:ℝ):=(by exact_mod_cast this);linarith))
            ·
              have hR_hi:(r:ℝ)<=7/4+3/2*(u:ℝ)+3/2*(v:ℝ)+11/4*(w:ℝ)+5/2*((h:ℝ)-(7/2+2*(u:ℝ)+(v:ℝ)+(w:ℝ)/2)):=by
                have:14+7*u+2*v+2*r<=5*h+3*w:=by omega
                have h':14+7*(u:ℝ)+2*(v:ℝ)+2*(r:ℝ)<=5*(h:ℝ)+3*(w:ℝ):=(by exact_mod_cast this);linarith
              by_cases hsK_le:u+v+w+h<=2*r+2
              ·
                have hsKR:(u:ℝ)+(v:ℝ)+(w:ℝ)+(h:ℝ)-2*(r:ℝ)-2<=0:=by
                  have h':(u:ℝ)+(v:ℝ)+(w:ℝ)+(h:ℝ)<=2*(r:ℝ)+2:=(by exact_mod_cast hsK_le);linarith
                have hR_lo:3/4+3/2*(u:ℝ)+(v:ℝ)+3/4*(w:ℝ)+1/2*((h:ℝ)-(7/2+2*(u:ℝ)+(v:ℝ)+(w:ℝ)/2))<=(r:ℝ):=by linarith
                by_cases h_B:6+5*(u:ℝ)+3*(v:ℝ)+(w:ℝ)<=(h:ℝ)
                . exact y181 false false (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR hsKR
                    (hWa2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-a) by
                      have:6+5*u+3*v+w<=h:=(by exact_mod_cast h_B);omega)))
                    (hWb2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by
                      have:6+5*u+3*v+w<=h:=(by exact_mod_cast h_B);omega)))
                    hWc2_v1h hWc2_v2
                    (y217 hal0 hbe0 hga0 h_B (by
                      have:h<=4+2*u+v+r:=by omega
                      have h':(h:ℝ)<=4+2*(u:ℝ)+(v:ℝ)+(r:ℝ):=(by exact_mod_cast this);linarith) hR_hi)
                . have ht1_hi:(h:ℝ)-(7/2+2*(u:ℝ)+(v:ℝ)+(w:ℝ)/2)<=5/2+3*(u:ℝ)+2*(v:ℝ)+(w:ℝ)/2:=by linarith
                  by_cases hdb:2*(M-b)<=M-h
                  . exact y181 true true (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR hsKR
                      (hWa2_fn true (by simp;exact_mod_cast (show 2*(M-a)<=M-h by omega)))
                      (hWb2_fn true (by simp;exact_mod_cast hdb)) hWc2_v1h hWc2_v2
                      (y160 hal0 hbe0 ht1_nn hR_lo hR_hi (by
                        have:h<=2+u+w:=by omega
                        have h':(h:ℝ)<=2+(u:ℝ)+(w:ℝ):=(by exact_mod_cast this);linarith))
                  . by_cases hda:2*(M-a)<=M-h
                    . refine y181 true false (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR hsKR
                        (hWa2_fn true (by simp;exact_mod_cast hda))
                        (hWb2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc2_v1h hWc2_v2 ?_
                      by_cases hga_cut:3+2*(u:ℝ)+2*((h:ℝ)-(7/2+2*(u:ℝ)+(v:ℝ)+(w:ℝ)/2))<=(w:ℝ)
                      . exact y113 hal0 ht1_nn hR_lo hR_hi hga_cut (by
                          have:2+u+w<=h:=by omega
                          have h':2+(u:ℝ)+(w:ℝ)<=(h:ℝ):=(by exact_mod_cast this);linarith)
                      . exact y124 hal0 hga0 ht1_nn hR_lo hR_hi (by linarith) (by
                          have:h<=2+u+2*v+w:=by omega
                          have h':(h:ℝ)<=2+(u:ℝ)+2*(v:ℝ)+(w:ℝ):=(by exact_mod_cast this);linarith)
                    . refine y181 false false (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR hsKR
                        (hWa2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-a) by omega)))
                        (hWb2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc2_v1h hWc2_v2 ?_
                      have ht1_da:(v:ℝ)+(w:ℝ)/2-3/2-(u:ℝ)<=(h:ℝ)-(7/2+2*(u:ℝ)+(v:ℝ)+(w:ℝ)/2):=by
                        have:2+u+2*v+w<=h:=by omega
                        have h':2+(u:ℝ)+2*(v:ℝ)+(w:ℝ)<=(h:ℝ):=(by exact_mod_cast this);linarith
                      by_cases hbe_hi:3/2+(u:ℝ)<=(v:ℝ)
                      . exact y78 hal0 hga0 hbe_hi ht1_da ht1_hi hR_lo hR_hi
                      . by_cases hbg:3/2+(u:ℝ)<=(v:ℝ)+(w:ℝ)/2
                        . exact y75 hal0 hbe0 (by linarith) (by linarith) ht1_da ht1_hi hR_lo hR_hi
                        . exact y119 hal0 hbe0 hga0 (by linarith) (by linarith) ht1_hi hR_lo hR_hi
              ·
                have hsKR:0<=(u:ℝ)+(v:ℝ)+(w:ℝ)+(h:ℝ)-2*(r:ℝ)-2:=by
                  have:2*r+2<=u+v+w+h:=by omega
                  have h':2*(r:ℝ)+2<=(u:ℝ)+(v:ℝ)+(w:ℝ)+(h:ℝ):=(by exact_mod_cast this);linarith
                by_cases hga0n:w=0
                . have hgaeq:(w:ℝ)=0:=by simp [hga0n]
                  have ht1_g0:4+2*(u:ℝ)+(v:ℝ)<=(h:ℝ):=by
                    have:4+2*u+v<=h:=by omega
                    exact_mod_cast this
                  have hR1_g0:(h:ℝ)-(4+2*(u:ℝ)+(v:ℝ))<=(r:ℝ):=by
                    have:h<=4+2*u+v+r:=by omega
                    have h':(h:ℝ)<=4+2*(u:ℝ)+(v:ℝ)+(r:ℝ):=(by exact_mod_cast this);linarith
                  have hR2_g0:(r:ℝ)<=1+3/2*(u:ℝ)+(v:ℝ)+1/2*((h:ℝ)-(4+2*(u:ℝ)+(v:ℝ))):=by linarith
                  by_cases hda:2*(M-a)<=M-h
                  . exact y118 true false (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR hsKR
                      (hWa1_fn true (by simp;exact_mod_cast hda))
                      (hWb1_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc3_v1h
                      (hWa2_fn true (by simp;exact_mod_cast hda))
                      (hWb2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc2_v1h
                      (by rw [hgaeq];exact y110 hal0 ht1_g0 (by
                        have:h<=2+u+2*v:=by omega
                        have h':(h:ℝ)<=2+(u:ℝ)+2*(v:ℝ):=(by exact_mod_cast this);linarith) hR1_g0 hR2_g0)
                  . refine y118 false false (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR hsKR
                      (hWa1_fn false (by simp;exact_mod_cast (show M-h<=2*(M-a) by omega)))
                      (hWb1_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc3_v1h
                      (hWa2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-a) by omega)))
                      (hWb2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc2_v1h ?_
                    rw [hgaeq]
                    have ht1_hi:(h:ℝ)-(4+2*(u:ℝ)+(v:ℝ))<=2+3*(u:ℝ)+2*(v:ℝ):=by linarith
                    by_cases hbe2:(v:ℝ)<=2+(u:ℝ)
                    . exact y67 hal0 hbe0 hbe2 (by linarith) ht1_hi hR1_g0 hR2_g0
                    . exact y52 hal0 (by linarith) (by
                        have:2+u+2*v<=h:=by omega
                        have h':2+(u:ℝ)+2*(v:ℝ)<=(h:ℝ):=(by exact_mod_cast this);linarith) ht1_hi hR1_g0 hR2_g0
                ·
                  obtain ⟨gpn,hgpn⟩:∃ n:ℕ,n=w-1:=⟨_,rfl⟩
                  have hgp0:0<=(gpn:ℝ):=nCN _
                  have hga_gpn:w=1+gpn:=by omega
                  clear hgpn
                  have hgaeq:(w:ℝ)=1+(gpn:ℝ):=by exact_mod_cast hga_gpn
                  have ht1_gp:4+2*(u:ℝ)+(v:ℝ)+(gpn:ℝ)/2<=(h:ℝ):=by linarith
                  have hR1_gp:(gpn:ℝ)/2+((h:ℝ)-(4+2*(u:ℝ)+(v:ℝ)+(gpn:ℝ)/2))<=(r:ℝ):=by
                    have:h<=4+2*u+v+r:=by omega
                    have h':(h:ℝ)<=4+2*(u:ℝ)+(v:ℝ)+(r:ℝ):=(by exact_mod_cast this);linarith
                  have hR2_gp:(r:ℝ)<=3/2+3/2*(u:ℝ)+(v:ℝ)+3/4*(gpn:ℝ)+1/2*((h:ℝ)-(4+2*(u:ℝ)+(v:ℝ)+(gpn:ℝ)/2)):=by linarith
                  by_cases hdb:2*(M-b)<=M-h
                  . exact y118 true true (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR hsKR
                      (hWa1_fn true (by simp;exact_mod_cast (show 2*(M-a)<=M-h by omega)))
                      (hWb1_fn true (by simp;exact_mod_cast hdb)) hWc3_v1h
                      (hWa2_fn true (by simp;exact_mod_cast (show 2*(M-a)<=M-h by omega)))
                      (hWb2_fn true (by simp;exact_mod_cast hdb)) hWc2_v1h
                      (by rw [hgaeq];exact y109 hal0 hbe0 ht1_gp (by
                        have:h<=2+u+w:=by omega
                        have h':(h:ℝ)<=2+(u:ℝ)+(w:ℝ):=(by exact_mod_cast this);linarith) hR1_gp hR2_gp)
                  . by_cases hda:2*(M-a)<=M-h
                    . refine y118 true false (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR hsKR
                        (hWa1_fn true (by simp;exact_mod_cast hda))
                        (hWb1_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc3_v1h
                        (hWa2_fn true (by simp;exact_mod_cast hda))
                        (hWb2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc2_v1h ?_
                      rw [hgaeq]
                      by_cases hgp_cut:2+2*(u:ℝ)+2*((h:ℝ)-(4+2*(u:ℝ)+(v:ℝ)+(gpn:ℝ)/2))<=(gpn:ℝ)
                      . exact y51 hal0 ht1_gp hgp_cut (by
                          have:2+u+w<=h:=by omega
                          have h':2+(u:ℝ)+(w:ℝ)<=(h:ℝ):=(by exact_mod_cast this);linarith) hR1_gp hR2_gp
                      . exact y45 hal0 hgp0 ht1_gp (by linarith) (by
                          have:h<=2+u+2*v+w:=by omega
                          have h':(h:ℝ)<=2+(u:ℝ)+2*(v:ℝ)+(w:ℝ):=(by exact_mod_cast this);linarith) hR1_gp hR2_gp
                    . refine y118 false false (r:ℝ) (u:ℝ) (v:ℝ) (w:ℝ) (h:ℝ) (YL:ℝ) (Wa:ℝ) (Wb:ℝ) (Wc:ℝ) hR0 hal0 hbe0 hga0 hLR hsKR
                        (hWa1_fn false (by simp;exact_mod_cast (show M-h<=2*(M-a) by omega)))
                        (hWb1_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc3_v1h
                        (hWa2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-a) by omega)))
                        (hWb2_fn false (by simp;exact_mod_cast (show M-h<=2*(M-b) by omega))) hWc2_v1h ?_
                      rw [hgaeq]
                      have ht1_hi:(h:ℝ)-(4+2*(u:ℝ)+(v:ℝ)+(gpn:ℝ)/2)<=3+3*(u:ℝ)+2*(v:ℝ)+(gpn:ℝ)/2:=by linarith
                      have ht1_da:(v:ℝ)+(gpn:ℝ)/2-1-(u:ℝ)<=(h:ℝ)-(4+2*(u:ℝ)+(v:ℝ)+(gpn:ℝ)/2):=by
                        have:2+u+2*v+w<=h:=by omega
                        have h':2+(u:ℝ)+2*(v:ℝ)+(w:ℝ)<=(h:ℝ):=(by exact_mod_cast this);linarith
                      by_cases hbe_hi:1+(u:ℝ)<=(v:ℝ)
                      . exact y40 hal0 hgp0 hbe_hi ht1_da ht1_hi hR1_gp hR2_gp
                      . by_cases hbg:1+(u:ℝ)<=(v:ℝ)+(gpn:ℝ)/2
                        . exact y35 hal0 hbe0 (by linarith) (by linarith) ht1_da ht1_hi hR1_gp hR2_gp
                        . exact y58 hal0 hbe0 hgp0 (by linarith) (by linarith) ht1_hi hR1_gp hR2_gp
end OMA.P_arxiv_2405_01166.H2Poly

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_01166.main := by
  intro a b c hba hcb hb hc
  exact ⟨OMA.P_arxiv_2405_01166.chwCoeff a b c,
    fun l => OMA.P_arxiv_2405_01166.H2Core.chwCoeff_nonneg_of_single_h
      OMA.P_arxiv_2405_01166.H2Poly.single_h_ineq a b c hba hcb hb hc l,
    OMA.P_arxiv_2405_01166.H1.chw_comp_expansion a b c hba hcb hb hc⟩
