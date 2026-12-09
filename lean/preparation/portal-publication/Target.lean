import Mathlib

open scoped ComplexOrder MatrixOrder

abbrev HiaiRuskaiMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Positivity of each blockwise amplification, together with trace preservation. -/
def hiaiRuskaiIsChannel {d e : ℕ}
    (Φ : HiaiRuskaiMatrix d →ₗ[ℂ] HiaiRuskaiMatrix e) : Prop :=
  (∀ X, (Φ X).trace = X.trace) ∧
    ∀ (k : ℕ) (X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ),
      X.PosSemidef →
        Matrix.PosSemidef (fun (a b : Fin k × Fin e) =>
          Φ (fun i j => X (a.1, i) (b.1, j)) a.2 b.2)

/-- Relative entropy on positive definite pairs or pairs of common support.
    The spectral logarithm takes the value zero on the kernel via Real.log. -/
noncomputable def hiaiRuskaiEntropy (d : ℕ) (ρ γ : HiaiRuskaiMatrix d) : ℝ :=
  (ρ * (cfc Real.log ρ - cfc Real.log γ)).trace.re

/-- Supremum over distinct full-rank density matrices, with zero for an empty ratio set. -/
noncomputable def hiaiRuskaiContraction {d e : ℕ}
    (D : (n : ℕ) → HiaiRuskaiMatrix n → HiaiRuskaiMatrix n → ℝ)
    (Φ : HiaiRuskaiMatrix d →ₗ[ℂ] HiaiRuskaiMatrix e) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ ρ γ : HiaiRuskaiMatrix d,
    ρ.PosDef ∧ γ.PosDef ∧ ρ.trace = 1 ∧ γ.trace = 1 ∧ ρ ≠ γ ∧
      r = D e (Φ ρ) (Φ γ) / D d ρ γ})

/-- Hiai and Ruskai's equality question in arXiv:1508.03551v1, §7.1. -/
def wishpool_target_prop : Prop :=
  ∀ (d e : ℕ), 0 < d → 0 < e →
    ∀ Φ : HiaiRuskaiMatrix d →ₗ[ℂ] HiaiRuskaiMatrix e,
      hiaiRuskaiIsChannel Φ →
        hiaiRuskaiContraction hiaiRuskaiEntropy Φ =
          hiaiRuskaiContraction
            (fun n ρ γ => hiaiRuskaiEntropy n ρ γ + hiaiRuskaiEntropy n γ ρ) Φ
