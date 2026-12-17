import DominationUnimodality
import Lean.Util.CollectAxioms

/- Run with lake env lean Audit.lean after lake build. -/
open DominationUnimodality

#print axioms unimodal_hits_of_logarithmicCutoff
#print axioms minimumDegreeThreshold_total_bounds
#print axioms minimumDegreeThreshold_ordinary_bounds
#print axioms exists_totalDomination_lower_witnesses
#print axioms exists_ordinaryDomination_lower_witnesses
#print axioms exists_ordinary_and_prism_witnesses
#print axioms ordinaryAnchor_prism_of_softWindows
#print axioms softSSize_window_mass
#print axioms exists_class_witnesses
#print axioms centralMode_dominationPolynomial
#print axioms centralMode_independentBlowUp
#print axioms totalDominationPolynomial_independentBlowUp
#print axioms totalDominationPolynomial_cliqueBlowUp
#print axioms totalDominationPolynomial_prism
#print axioms prism_twoValleys
#print axioms unimodal_totalDominationPolynomial_completeBipartite
#print axioms GridModel.nonunimodal
#print axioms gridModel_total_split
#print axioms gridModel_total_bipartite
#print axioms gridModel_ordinary_split
#print axioms gridModel_ordinary_bipartite
#print axioms generalCyclicOrdinarySplit_certificate
#print axioms generalCyclicOrdinaryBipartite_certificate
#print axioms generalCyclicSplit_certificate
#print axioms generalCyclicBipartite_certificate

#print axioms GridBall.Family.strictValley
#print axioms GridBall.Family.certify
#print axioms Unpadded.exists_witnesses
#print axioms exists_unpadded_total
#print axioms ExpanderBlowUp.exists_growing

#print axioms edge_double_blowUp
#print axioms exists_prism_twoValleys
#print axioms GridBall.Family.certifyIntervals

/- These results depend on the 30 compiled comparisons. -/
#print axioms degreeThreeSplit_certificate
#print axioms degreeThreeBipartite_certificate
#print axioms degreeThreeOrdinarySplit_certificate
#print axioms degreeThreeOrdinaryBipartite_certificate
#print axioms degreeFiveSplit_certificate
#print axioms degreeFiveBipartite_certificate
#print axioms degreeThreeSplit_blowUp
#print axioms GridBall.Family.originalOrdinarySplit5
#print axioms GridBall.Family.originalOrdinaryBipartite5
#print axioms GridBall.Family.originalTotalSplit10
#print axioms GridBall.Family.originalTotalBipartite10
#print axioms GridBall.Family.originalOrdinarySplit10
#print axioms GridBall.Family.originalOrdinaryBipartite10
#print axioms GridBall.Family.originalTotalSplit12
#print axioms GridBall.Family.originalTotalBipartite12
#print axioms GridBall.Family.originalOrdinarySplit12
#print axioms GridBall.Family.originalOrdinaryBipartite12
#print axioms GridBall.Family.smallerTotalSplit3
#print axioms GridBall.Family.smallerTotalBipartite3
#print axioms GridBall.Family.smallerTotalSplit5
#print axioms GridBall.Family.smallerTotalBipartite5
#print axioms GridBall.Family.smallerTotalSplit10
#print axioms GridBall.Family.smallerTotalBipartite10
#print axioms GridBall.Family.smallerTotalSplit12
#print axioms GridBall.Family.smallerTotalBipartite12
#print axioms GridBall.Family.smallerOrdinarySplit3
#print axioms GridBall.Family.smallerOrdinarySplit5
#print axioms GridBall.Family.smallerOrdinarySplit10
#print axioms GridBall.Family.smallerOrdinarySplit12
#print axioms GridBall.Family.supplementalSplit5
#print axioms GridBall.Family.supplementalSplit10

/- The four local-limit modules: Bernstein, LocalProduct, LocalMoments and
LocalInversion. -/
#print axioms Bernstein.factorial_bound
#print axioms Bernstein.exp_bound
#print axioms Bernstein.single_mgf
#print axioms Bernstein.product_mgf
#print axioms Bernstein.upper_tail
#print axioms Bernstein.rational_tail
#print axioms Bernstein.two_sided
#print axioms LocalLimit.norm_centered_fair_le_exp_neg
#print axioms LocalLimit.norm_prod_sub_prod_le_exp_mul_sum
#print axioms LocalLimit.centered_secondMoment_nonneg
#print axioms LocalLimit.centered_variance_le
#print axioms LocalLimit.centered_thirdMoment_div_six_le
#print axioms LocalLimit.centered_variance_sq_div_eight_le
#print axioms LocalLimit.fairCenteredWeight_nonneg
#print axioms LocalLimit.fairCenteredWeight_sum
#print axioms LocalLimit.fairCentered_mean
#print axioms LocalLimit.fairCenteredValue_bounds
#print axioms LocalLimit.fairCentered_variance
#print axioms LocalLimit.fairCentered_thirdMoment_div_six
#print axioms LocalLimit.fairCentered_thirdMoment_div_six_eq_one_div_48
#print axioms LocalLimit.nonemptyBundle_variance_eq
#print axioms LocalLimit.countVariance_nonemptyBundle_eq
#print axioms LocalLimit.countVariance_nonemptyBundle_le
#print axioms LocalLimit.discrete_fourier_inversion
#print axioms LocalLimit.gaussian_integrable
#print axioms LocalLimit.gaussian_fourier_inversion

/- The remaining local-limit modules (LocalCharacteristic, LocalComparison,
LocalGaussian, LocalGroupedMoments, LocalRounding, LocalSum) and the
end-to-end LocalLimit theorems, plus the CyclicResidual mixed-mass bound. -/
#print axioms LocalLimit.norm_charFun_sub_exp_le
#print axioms LocalLimit.norm_centeredCF_product_sub_exp_le
#print axioms LocalLimit.norm_prod_charFun_sub_exp_le
#print axioms LocalLimit.compare_integrals_centeredCF_gaussian
#print axioms LocalLimit.integral_exp_neg_mul_abs_pow_add_div_sqrt_le
#print axioms LocalLimit.integral_compl_Icc_exp_neg_mul_sq_div_two_div_sqrt_le
#print axioms LocalLimit.total_variance_eq
#print axioms LocalLimit.sum_thirdAbsMoment_div_six_le
#print axioms LocalLimit.sum_variance_sq_div_eight_le
#print axioms LocalLimit.density_interval_scaledSigma
#print axioms LocalLimit.expLow_le_exp_neg
#print axioms LocalLimit.exp_neg_le_expHigh
#print axioms LocalLimit.abs_sqrt_two_pi_mul_pointMass_sub_gaussian_le
#print axioms LocalLimit.sqrt_two_pi_mul_pointMass_mem_density_interval
#print axioms cyclicUp_eq_cyclicDown
#print axioms card_cyclicWords_up_down_le
#print axioms cyclicWordWeight_le_pow_of_entry_le
#print axioms sum_cyclicWordWeight_mixed_le
#print axioms sum_cyclicWordWeight_normalized_pow_mixed_le
#print axioms cyclicNormalizedMatrix_eq_cyclicNorm
#print axioms trace_cyclicNormalizedMatrix_eq_const_add_mixed
#print axioms sum_cyclicWordWeight_cyclicNormalizedMatrix_mixed_le_cyclicNorm
#print axioms cyclicNormalization_residual_le_cyclicNorm
#print axioms cyclicNormalization_trace_sub_pure_le_cyclicNorm

/- Check the transitive dependencies of every theorem in the project,
including auxiliary declarations. Only the published finite comparisons
may introduce native evaluation. The tenfold example uses one of them. -/
open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut total : Nat := 0
  let mut compiled : Nat := 0
  let mut special : NameSet := {}
  let finiteModules : List Name := [
    `DominationUnimodality.DegreeThreeWitness, `DominationUnimodality.DegreeThreeBipartite,
    `DominationUnimodality.CyclicOrdinaryTransfer, `DominationUnimodality.OrdinaryBipartiteFinite,
    `DominationUnimodality.FiniteCertificate, `DominationUnimodality.CentralMode,
    `DominationUnimodality.GridTotal, `DominationUnimodality.GridOrdinary3,
    `DominationUnimodality.GridOrdinary5, `DominationUnimodality.GridOrdinary10,
    `DominationUnimodality.GridOrdinary12, `DominationUnimodality.GridSupplement]
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    unless (`DominationUnimodality).isPrefixOf modName do continue
    modules := modules + 1
    for info in env.header.moduleData[i]!.constants do
      unless info.isTheorem do continue
      total := total + 1
      let mut native := false
      for ax in ← collectAxioms info.name do
        if [``propext, ``Classical.choice, ``Quot.sound].contains ax then continue
        let isComparison := match ax with
          | .str (.str (.str _ "_native") "native_decide") _ => isPrivateName ax
          | _ => false
        unless finiteModules.contains modName && isComparison do
          throwError "Unexpected axiom {ax} in {info.name}"
        special := special.insert ax
        native := true
      if native then compiled := compiled + 1
  unless special.size == 30 do
    throwError "Expected 30 distinct native comparisons, found {special.size}"
  logInfo m!"Checked {total} theorem declarations in {modules} modules. {compiled} depend on {special.size} native comparisons."

/- Coverage guard: every module file on disk under DominationUnimodality/
must be reachable (transitively) from the root import, i.e. present in the
loaded environment. A forgotten file fails here instead of silently
escaping the axiom check above. No module is exempt. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut loaded : List String := []
  for i in [:env.header.moduleNames.size] do
    let n := env.header.moduleNames[i]!
    if (`DominationUnimodality).isPrefixOf n && n != `DominationUnimodality then
      loaded := n.toString :: loaded
  let mut stems : List String := []
  let mut foundDir := false
  for d in ["DominationUnimodality", "mathlib/DominationUnimodality"] do
    try
      for e in ← System.FilePath.readDir d do
        let fn := e.fileName
        if fn.endsWith ".lean" then
          stems := ((fn.take (fn.length - 5)).toString) :: stems
      foundDir := true
    catch _ => pure ()
    if foundDir then break
  unless foundDir do
    throwError "Coverage guard: could not list the DominationUnimodality module directory"
  let missing := stems.filterMap fun s =>
    let full := "DominationUnimodality." ++ s
    if loaded.contains full then none else some full
  unless missing.isEmpty do
    throwError "Coverage guard: {missing.length} module file(s) under DominationUnimodality/ are not imported (transitively) by DominationUnimodality: {String.intercalate ", " missing}"
  logInfo m!"Coverage guard: all {stems.length} module files under DominationUnimodality/ are transitively imported."
