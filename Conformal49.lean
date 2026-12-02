import Conformal49.Lower.TargetDimension
import Conformal49.ComplexQuartic
import Conformal49.ConformalBackground
import Conformal49.AnalyticMetricConstraints
import Conformal49.CKNormalForm
import Conformal49.AnalyticTimeStep
import Conformal49.MetricTimeSeries
import Conformal49.InitialTimeMatrix
import Conformal49.AnalyticSliceCK
import Conformal49.CKProlongation
import Conformal49.LongShear
import Conformal49.LongCurveEmbedding
import Conformal49.Reference49
import Conformal49.ReferenceRays
import Conformal49.CoefficientEstimates
import Conformal49.EllipticDerivatives
import Conformal49.WaveOnPatch
import Conformal49.RayAmplitude
import Conformal49.CharacteristicFactor
import Conformal49.SmoothFlow
import Conformal49.CharacteristicAmplitudes
import Conformal49.Eikonal
import Conformal49.PhaseCover
import Conformal49.CofactorAction
import Conformal49.FiniteWaves
import Conformal49.AtlasError
import Conformal49.FrequencySeries
import Conformal49.PeriodicParametrix
import Conformal49.LinearizedGeometry
import Conformal49.FixedInverseBounds
import Conformal49.FixedGraphJets
import Conformal49.UniformReferencePhase
import Conformal49.VolterraEquation
import Conformal49.CommonModeAtlas
import Conformal49.CommonExactCore
import Conformal49.FixedLinearNeighborhood
import Conformal49.FiniteDepthNeighborhood
import Conformal49.GuardedNeighborhood
import Conformal49.GuardedRightInverse
import Conformal49.MetricExactWindow
import Conformal49.NewtonSynthesis
import Conformal49.NewtonDilation
import Conformal49.CKMajorantExpansion
import Conformal49.ScaledMetricJets
import Schlafli.FourDimRankDrop
import Schlafli.FourDimSeed
import Schlafli.FourConformalSymbol
import Schlafli.FourLocalizedInverse
import Schlafli.FourConformalLocal
import Schlafli.FourDimAnalyticSlice
import Schlafli.FourDimAnalysis
import Schlafli.FourDimReconstruction
import Schlafli.FourRemainderJets
import Schlafli.FourFixedBallCorrection
import Schlafli.FourSmoothCorrection
import Schlafli.FourKernelInverse
import Schlafli.FourReducedMetricOperator
import Schlafli.FourMovingPencil
import Schlafli.FourPencilFrame
import Schlafli.FourPencilCoordinates
import Schlafli.FourTransverseSymbol
import Schlafli.FourPrincipalAnnihilator
import Schlafli.FourL2Cutoff
import Schlafli.FourKernelRegularity

/-! The smooth four-dimensional conformal upper bound, lower bound, and auxiliary
small-data implications. The final two theorems have no small-data hypothesis. -/
namespace Conformal49

/-- Every universal Euclidean target for four-dimensional conformal metrics has dimension ≥ 9. -/
theorem nine_le_of_universal {N : ℕ}
    (h : Schlafli.LocalMetricTarget 4 N (fun a => 0 < a)) : 9 ≤ N := by
  by_contra! hN
  obtain ⟨Ω, g, ho, hz, _, analytic, pos, exclusion⟩ := Sharpness.polynomial_germ_lower_bound
  obtain ⟨U, F, a, op, mem, sub, smF, sma, ap, _, eq⟩ :=
    h Ω 0 g ho hz (fun i j => (analytic i j).contDiff.contDiffOn) pos
  exact exclusion N (by omega) ⟨U, F, a, op, mem, sub, smF, sma, ap, eq⟩

/-- The unrestricted coordinate theorem follows from the stated fixed-ball
finite-order openness assertion. Its geometric conclusion uses a smooth embedding. -/
theorem existence_of_small_data (h : Schlafli.FourConformalLocal.SmallData) :
    Schlafli.LocalConformal49 := Schlafli.FourConformalLocal.local_conformal49_of_small_data h

/-- The actual open neighborhood may depend on the input metric. -/
theorem existence_of_germ_small_data (h : Schlafli.FourConformalLocal.GermSmallData) :
    Schlafli.LocalConformal49 := Schlafli.FourConformalLocal.local_conformal49_of_germ_small_data h

theorem least_dimension_of_small_data (h : Schlafli.FourConformalLocal.SmallData) :
    IsLeast {N : ℕ | Schlafli.LocalMetricTarget 4 N (fun a => 0 < a)} 9 :=
  ⟨existence_of_small_data h, fun _ hN => nine_le_of_universal hN⟩

/-- Every smooth positive definite four-metric has a smooth local conformal
embedding into Euclidean nine-space at each prescribed point. -/
theorem verified_local_conformal49 : Schlafli.LocalConformal49 := NewtonDilation.local_conformal49

/-- Nine is the least universal local Euclidean dimension for smooth
four-dimensional Riemannian metrics up to positive conformal scaling. -/
theorem optimal_dimension :
    IsLeast {N : ℕ | Schlafli.LocalMetricTarget 4 N (fun a => 0 < a)} 9 :=
  ⟨verified_local_conformal49, fun _ h => nine_le_of_universal h⟩

end Conformal49
