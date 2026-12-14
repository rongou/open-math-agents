import OMAStatements.S_arxiv_1909_11247

open OMA.S_arxiv_1909_11247

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_11247.main := by
  intro R _ σ x y c hc hq ha hxy
  have h1 : σ * y = x * σ + c * y := by
    calc
      σ * y = (σ * σ) * x * σ := by rw [ha]; noncomm_ring
      _ = (1 + c * σ) * x * σ := by rw [hq]
      _ = x * σ + c * (σ * x * σ) := by noncomm_ring
      _ = x * σ + c * y := by rw [ha]
  have h2 : y * σ = σ * x + c * y := by
    calc
      y * σ = (σ * x) * (σ * σ) := by rw [ha]; noncomm_ring
      _ = (σ * x) * (1 + c * σ) := by rw [hq]
      _ = σ * x + ((σ * x) * c) * σ := by noncomm_ring
      _ = σ * x + (c * (σ * x)) * σ := by rw [(hc (σ * x)).eq]
      _ = σ * x + c * y := by rw [ha]; noncomm_ring
  constructor
  · change σ * (x + y) = (x + y) * σ
    rw [mul_add, add_mul, h1, h2]
    abel
  · change σ * (x * y) = (x * y) * σ
    calc
      σ * (x * y) = (σ * x * σ) * x * σ := by rw [ha]; noncomm_ring
      _ = y * x * σ := by rw [ha]
      _ = (x * y) * σ := by rw [hxy.eq]
