import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9

-- Reduction Green14.W_3_15.R2.H2.R2.H3.R1.H2.R9.H4.R9 of step Green14.W_3_15.R2.H2.R2.H3.R1.H2.R9.H4
-- Credit: @wqty123

/-!
# Reduction Green14.W_3_15.R2.H2.R2.H3.R1.H2.R9.H4.R9

Splits a conjunction of primitive W(3,15) cube certificates into size-balanced groups.
Generated mechanically.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H4_R9

def H1 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=false→c 126=false→c 116=false→c 110=false→c 112=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=true→c 98=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H2 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=false→c 126=false→c 116=false→c 110=false→c 112=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧ (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=false→c 96=true→c 122=false→c 124=false→c 114=false→c 126=true→c 109=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

theorem main : H1 → H2 → OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9.H4 := by
  intro g1 g2
  exact ⟨g1.1, g2.1, g2.2, g1.2⟩

end OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H4_R9
