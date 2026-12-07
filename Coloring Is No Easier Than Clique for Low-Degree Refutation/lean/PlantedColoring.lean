import Lean.Util.CollectAxioms
import PlantedColoring.ActualDiagramRank
import PlantedColoring.BlockBounds
import PlantedColoring.Bridges
import PlantedColoring.Calibration
import PlantedColoring.Catalogue
import PlantedColoring.CatalogueCalibration
import PlantedColoring.CertificateDegree
import PlantedColoring.Clipping
import PlantedColoring.ComponentCatalogue
import PlantedColoring.Components
import PlantedColoring.ConcreteCalibration
import PlantedColoring.Conjecture
import PlantedColoring.CumulantBound
import PlantedColoring.CumulantIndependence
import PlantedColoring.CycleCalibration
import PlantedColoring.CycleCount
import PlantedColoring.DegreeBound
import PlantedColoring.DiagramConnectivity
import PlantedColoring.DiagramMoments
import PlantedColoring.Equivariance
import PlantedColoring.ForcedForest
import PlantedColoring.FourCycle
import PlantedColoring.Fourier
import PlantedColoring.GraphCount
import PlantedColoring.GraphEncoding
import PlantedColoring.GraphLaw
import PlantedColoring.GraphonLaw
import PlantedColoring.GraphonMixture
import PlantedColoring.Hypercontractivity
import PlantedColoring.Incidence
import PlantedColoring.IndependentSets
import PlantedColoring.LeadingPatterns
import PlantedColoring.LowDegrees
import PlantedColoring.MainTheorem
import PlantedColoring.MeasurableFourCycle
import PlantedColoring.MomentExamples
import PlantedColoring.MomentInversion
import PlantedColoring.MomentMap
import PlantedColoring.Paper
import PlantedColoring.PaperInterface
import PlantedColoring.PatternCount
import PlantedColoring.PerGraphMoment
import PlantedColoring.PolynomialBridge
import PlantedColoring.RawExpansion
import PlantedColoring.Refutation
import PlantedColoring.Regime
import PlantedColoring.RootedCopies
import PlantedColoring.RowDecomposition
import PlantedColoring.SignedCopies
import PlantedColoring.Separation
import PlantedColoring.SingleIndependentSet
import PlantedColoring.Switching
import PlantedColoring.TriangleCalibration
import PlantedColoring.TriangleInsertion

/-! Recheck the axioms of every theorem in the imported project modules,
including private and automatically generated theorems. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if (`PlantedColoring).isPrefixOf mod.module then
      for decl in data.constants do
        if decl.isTheorem then
          let dependencies ← collectAxioms decl.name
          for dep in dependencies do
            unless allowed.contains dep do
              throwError "{decl.name} depends on unexpected axiom {dep}"
          checked := checked + 1
  if checked == 0 then throwError "No project theorems found"
  logInfo m!"Checked the axiom dependencies of {checked} project theorems."
