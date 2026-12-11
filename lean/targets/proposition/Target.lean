import Mathlib

open scoped BigOperators

/-- Normalized pure input vectors whose conjugate states have orthogonal support. -/
def RealChannelCalibration.PureMaximizer (d : ℕ) :=
  { ψ : Fin d → ℂ // (∑ a : Fin d, Complex.normSq (ψ a)) = 1 ∧
    (∑ a : Fin d, ψ a * ψ a) = 0 }

/-- The real Kraus matrices together define a trace-preserving channel. -/
def RealChannelCalibration.TracePreserving {d e r : ℕ}
    (K : Fin r → Matrix (Fin e) (Fin d) ℝ) : Prop :=
  ∀ a b : Fin d, (∑ i : Fin r, ∑ c : Fin e, K i c a * K i c b) =
    (if a = b then 1 else 0)

noncomputable def RealChannelCalibration.krausImage {d e : ℕ}
    (K : Matrix (Fin e) (Fin d) ℝ) (ψ : Fin d → ℂ) (c : Fin e) : ℂ :=
  ∑ a : Fin d, (K c a : ℂ) * ψ a

/-- The output support is orthogonal to the support of its entrywise conjugate. -/
def RealChannelCalibration.FreezesMaximum {d e r : ℕ}
    (K : Fin r → Matrix (Fin e) (Fin d) ℝ)
    (ψ : RealChannelCalibration.PureMaximizer d) : Prop :=
  ∀ i j : Fin r, (∑ c : Fin e,
    RealChannelCalibration.krausImage (K i) ψ.val c *
      RealChannelCalibration.krausImage (K j) ψ.val c) = 0

def RealChannelCalibration.Certifies {d : ℕ} (e : ℕ) {n : ℕ}
    (probes : Fin n → RealChannelCalibration.PureMaximizer d) : Prop :=
  ∀ (r : ℕ) (K : Fin r → Matrix (Fin e) (Fin d) ℝ),
    RealChannelCalibration.TracePreserving K →
    (∀ p : Fin n, RealChannelCalibration.FreezesMaximum K (probes p)) →
    ∀ ψ : RealChannelCalibration.PureMaximizer d,
      RealChannelCalibration.FreezesMaximum K ψ

/-- The sharp universal calibration count for output dimension at least twice
the input dimension minus two. -/
def wishpool_target_prop : Prop :=
  ∀ d e : ℕ, 2 ≤ d → 2 * d - 2 ≤ e →
    let D := d * (d + 1) / 2 - 1
    IsLeast
      { n : ℕ | ∃ probes : Fin n → RealChannelCalibration.PureMaximizer d,
          RealChannelCalibration.Certifies e probes }
      ((D + 1) / 2)
