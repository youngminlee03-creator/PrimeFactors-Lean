import PrimeFactors
import Lean.Util.CollectAxioms

/-! Print the statements with their hypotheses, check the dependency path
of the unconditional proof and reject any nonstandard axiom. -/
#check PrimeFactors.theorem11
#print axioms PrimeFactors.theorem11
#print PrimeFactors.largestPrime
#print PrimeFactors.MainStatement
#check PrimeFactors.epsilon_pos
#check PrimeFactors.proportion_pos
#print PrimeFactors.PositiveProportion
#print PrimeFactors.Good
#print PrimeFactors.epsilon
#print PrimeFactors.proportion
#check PrimeFactors.main_unconditional
#print axioms PrimeFactors.main_unconditional
#print PrimeFactors.PairMean
#check PrimeFactors.proposition21
#print axioms PrimeFactors.proposition21
#check PrimeFactors.lemma22
#print axioms PrimeFactors.lemma22
#check PrimeFactors.concrete_boxes
#print PrimeFactors.ConcreteBox
#print PrimeFactors.PrimeSupport
#check PrimeFactors.prime_support
#check PrimeFactors.lemma32
#print axioms PrimeFactors.lemma32
#check PrimeFactors.scalar_second_moment
#check PrimeFactors.proper_fraction_fibres
#check PrimeFactors.scalar_mass_bound
#check PrimeFactors.bad_scalar_count
#check PrimeFactors.bad_cofactor_cover
#check PrimeFactors.bad_moduli
#check PrimeFactors.exceptional_indices
#check PrimeFactors.avg_iterated
#check PrimeFactors.avg_correlation
#check PrimeFactors.actual_row_bound
#check PrimeFactors.concrete_box_bound
#print PrimeFactors.PolynomialFractionWeil
#print PrimeFactors.EichenauerNiederreiterLemma1
#check PrimeFactors.main_of_cited_bound
#check PrimeFactors.lemma33_of_citation
#check PrimeFactors.lemma34_of_citation
#check PrimeFactors.fraction_not_artin_schreier
#print PrimeFactors.PrimeCharacter
#check PrimeFactors.main_of_weil
#print axioms PrimeFactors.main_of_weil
#check PrimeFactors.exponential_sum_of_weil
#check PrimeFactors.single_pole_norm
#check PrimeFactors.simplePoleWeil_of_polynomialFraction
#print PrimeFactors.FirstMoment
#check PrimeFactors.root_firstMoment
#check PrimeFactors.prime_band_asymptotic
#check PrimeFactors.smallMean_irreducible
#print axioms PrimeFactors.root_firstMoment
#print axioms PrimeFactors.smallMean_irreducible
#print PrimeFactors.Lemma22
#print PrimeFactors.boxSum
#print PrimeFactors.IndexInput
#print PrimeFactors.IndexedBox
#print PrimeFactors.PhaseData
#print PrimeFactors.RationalData
#print PrimeFactors.SplitFactor
#check PrimeFactors.actual_index_input
#print axioms PrimeFactors.actual_index_input
#check PrimeFactors.short_parametrization_of_irreducible
#print axioms PrimeFactors.short_parametrization_of_irreducible
#check PrimeFactors.discarded_count
#check PrimeFactors.norm_split
#check PrimeFactors.lemma33_of_weil
#print axioms PrimeFactors.lemma33_of_weil
#check PrimeFactors.correlation_of_complete_bound

#print PrimeFactors.SimplePoleWeil
#print PrimeFactors.FordQian
#print PrimeFactors.rho
#print PrimeFactors.rootWeight
#print PrimeFactors.idealMangoldt
#print PrimeFactors.ZFInput
#print PrimeFactors.PrimeRootEstimate
#print PrimeFactors.SeparationInput
#print PrimeFactors.RectangleError
#check PrimeFactors.ford_qian
#print axioms PrimeFactors.ford_qian
#check PrimeFactors.ford_qian_explicit
#print axioms PrimeFactors.ford_qian_explicit
#check PrimeFactors.prime_ideal_theorem
#print axioms PrimeFactors.prime_ideal_theorem
#check PrimeFactors.idealA_landau
#print axioms PrimeFactors.idealA_landau
#check PrimeFactors.ideal_continuation
#print axioms PrimeFactors.ideal_continuation
#check PrimeFactors.idealMangoldt_mul
#print axioms PrimeFactors.idealMangoldt_mul
#check PrimeFactors.ideal_ZF
#print axioms PrimeFactors.ideal_ZF
#check PrimeFactors.zero_free
#print axioms PrimeFactors.zero_free
#check PrimeFactors.Perron.smooth_identity
#print axioms PrimeFactors.Perron.smooth_identity
#check PrimeFactors.Perron.shift
#print axioms PrimeFactors.Perron.shift
#check PrimeFactors.Perron.quantitative_pnt
#print axioms PrimeFactors.Perron.quantitative_pnt
#check PrimeFactors.idealMangoldt_degreeOne
#print axioms PrimeFactors.idealMangoldt_degreeOne
#check PrimeFactors.idealMangoldt_to_fq
#print axioms PrimeFactors.idealMangoldt_to_fq
#check PrimeFactors.fordQian_of_theta_exp
#print axioms PrimeFactors.fordQian_of_theta_exp
#check PrimeFactors.theorem11_elementary
#print axioms PrimeFactors.theorem11_elementary
#check PrimeFactors.bombieri_weil
#print axioms PrimeFactors.bombieri_weil
#check PrimeFactors.simplePoleWeil
#print axioms PrimeFactors.simplePoleWeil
#check PrimeFactors.BW.trace_bound
#print axioms PrimeFactors.BW.trace_bound
#check PrimeFactors.bw_recurrence
#print axioms PrimeFactors.bw_recurrence
#check PrimeFactors.bw_terminate
#print axioms PrimeFactors.bw_terminate
#check PrimeFactors.power_bound
#print axioms PrimeFactors.power_bound
#check PrimeFactors.sharp_phase_error
#print axioms PrimeFactors.sharp_phase_error
#check PrimeFactors.lemma32_pointwise
#print axioms PrimeFactors.lemma32_pointwise
#check PrimeFactors.lemma33
#print axioms PrimeFactors.lemma33
#check PrimeFactors.lemma34
#print axioms PrimeFactors.lemma34
#check PrimeFactors.lemma22_pointwise
#print axioms PrimeFactors.lemma22_pointwise
#check PrimeFactors.erdos_turan
#print axioms PrimeFactors.erdos_turan
#check PrimeFactors.sharp_discrepancy
#print axioms PrimeFactors.sharp_discrepancy
#check PrimeFactors.prime_duplicate_isBigOWith
#print axioms PrimeFactors.prime_duplicate_isBigOWith
#check PrimeFactors.norm_cube
#print axioms PrimeFactors.norm_cube
#check PrimeFactors.degreePrimeSum_bounded
#print axioms PrimeFactors.degreePrimeSum_bounded
#check PrimeFactors.weighted_prime_roots
#print axioms PrimeFactors.weighted_prime_roots
#check PrimeFactors.unweighted_prime_roots
#print axioms PrimeFactors.unweighted_prime_roots
#check PrimeFactors.small_prime_asymptotic
#print axioms PrimeFactors.small_prime_asymptotic
#check PrimeFactors.indicator_error
#print axioms PrimeFactors.indicator_error
#check PrimeFactors.proposition21_pointwise
#print axioms PrimeFactors.proposition21_pointwise
#check PrimeFactors.main_seven
#print axioms PrimeFactors.main_seven
#check PrimeFactors.main_seven_liminf
#print axioms PrimeFactors.main_seven_liminf
#check PrimeFactors.main_pointwise
#print axioms PrimeFactors.main_pointwise
#check PrimeFactors.root_estimate_of_fq
#print axioms PrimeFactors.root_estimate_of_fq
#check PrimeFactors.weighted_of_fq
#print axioms PrimeFactors.weighted_of_fq
#check PrimeFactors.paper_from_ford_qian
#print axioms PrimeFactors.paper_from_ford_qian
#check PrimeFactors.theorem11_from_ford_qian
#print axioms PrimeFactors.theorem11_from_ford_qian
#check PrimeFactors.theorem11_averaged
#print axioms PrimeFactors.theorem11_averaged

open Lean in
run_cmd do
  let env ← getEnv
  let (_, path) := ((CollectAxioms.collect `PrimeFactors.theorem11).run env).run {}
  for t in #[`PrimeFactors.EichenauerNiederreiterLemma1, `PrimeFactors.main_of_cited_bound,
             `PrimeFactors.avg_iterated, `PrimeFactors.main_unconditional,
             `PrimeFactors.fixed_of_fourier, `PrimeFactors.root_firstMoment,
             `PrimeFactors.main_pointwise, `PrimeFactors.theorem11_elementary,
             `PrimeFactors.theorem11_averaged, `PrimeFactors.weighted_prime_roots,
             `PrimeFactors.norm_cube, `PrimeFactors.main_of_weil,
             `PrimeFactors.main_of_lemma22_only] do
    if path.visited.contains t then
      throwError m!"Unexpected dependency {t}"
  logInfo "PASS. Excluded 13 alternative inputs and proof paths for theorem11."
  for t in #[`PrimeFactors.theorem11_of_proportion, `PrimeFactors.theorem11_from_ford_qian,
             `PrimeFactors.good_iff_largestPrime, `PrimeFactors.FordQian,
             `PrimeFactors.weighted_of_fq, `PrimeFactors.root_estimate_of_fq,
             `PrimeFactors.paper_from_ford_qian, `PrimeFactors.proposition21_from_roots,
             `PrimeFactors.indicator_sharp, `PrimeFactors.indicator_count,
             `PrimeFactors.indicator_pointwise, `PrimeFactors.small_sharp,
             `PrimeFactors.small_linear_error, `PrimeFactors.rho_prime_power_bounded,
             `PrimeFactors.seven_lower_of_means, `PrimeFactors.weight_limit,
             `PrimeFactors.rootMean_of_closed, `PrimeFactors.band_limit,
             `PrimeFactors.localMass_limit_from_duplicates, `PrimeFactors.elementary_limit_from_duplicates,
             `PrimeFactors.prime_duplicate_bound_of_band, `PrimeFactors.prime_duplicate_error,
             `PrimeFactors.duplicate_error, `PrimeFactors.lemma22_pointwise,
             `PrimeFactors.lemma32_pointwise, `PrimeFactors.lemma33,
             `PrimeFactors.lemma34, `PrimeFactors.lemma33_of_weil,
             `PrimeFactors.residue_class_bound, `PrimeFactors.residue_class_saving,
             `PrimeFactors.fourier_from_classes, `PrimeFactors.concrete_boxes,
             `PrimeFactors.prime_support, `PrimeFactors.sharp_phase_error,
             `PrimeFactors.kept_phase_rows, `PrimeFactors.kept_phase_bound,
             `PrimeFactors.phaseData_sharp, `PrimeFactors.sum_slots_of_injection,
             `PrimeFactors.actual_assignment, `PrimeFactors.short_parametrization_of_irreducible,
             `PrimeFactors.short_polynomial, `PrimeFactors.short_polynomial_norm_bound,
             `PrimeFactors.shortCramer_bound, `PrimeFactors.norm_prime_parameter,
             `PrimeFactors.norm_split, `PrimeFactors.norm_aeval_eq_prod,
             `PrimeFactors.Assignment.active_unique, `PrimeFactors.Assignment.assign_inj,
             `PrimeFactors.Assignment.slot_phase, `PrimeFactors.Assignment.unassigned_zero,
             `PrimeFactors.discarded_count, `PrimeFactors.badP_count,
             `PrimeFactors.badQ_count, `PrimeFactors.splitFactor_localV,
             `PrimeFactors.rationalData_rowV, `PrimeFactors.rowV_prod,
             `PrimeFactors.lemma33_numerator, `PrimeFactors.lemma33_pole_count,
             `PrimeFactors.iterDiff_localWave, `PrimeFactors.simple_partial_fractions,
             `PrimeFactors.pole_fraction_descent, `PrimeFactors.simplePoleWeil,
             `PrimeFactors.simplePoleWeil_of_polynomialFraction, `PrimeFactors.single_pole_norm,
             `PrimeFactors.bombieri_weil, `PrimeFactors.BW.trace_bound,
             `PrimeFactors.BW.step_fibre, `PrimeFactors.BW.step_transfer,
             `PrimeFactors.BW.step_aux, `PrimeFactors.BW.trace_local,
             `PrimeFactors.BW.parameters, `PrimeFactors.BW.auxiliary,
             `PrimeFactors.BW.term_sum_ne, `PrimeFactors.BW.ordIdx_inj,
             `PrimeFactors.BW.count_order, `PrimeFactors.power_bound,
             `PrimeFactors.bw_terminate, `PrimeFactors.bw_terminate_of_twist,
             `PrimeFactors.bwWeight_log, `PrimeFactors.bwLogPhase_twist,
             `PrimeFactors.bw_recurrence, `PrimeFactors.bw_growth,
             `PrimeFactors.bw_extend, `PrimeFactors.bw_sum_one,
             `PrimeFactors.bw_initial, `PrimeFactors.correlation_of_complete_bound,
             `PrimeFactors.correlation_decay, `PrimeFactors.iterated_differencing,
             `PrimeFactors.van_der_corput_step, `PrimeFactors.sharp_discrepancy,
             `PrimeFactors.sharp_fixed, `PrimeFactors.sharp_block,
             `PrimeFactors.erdos_turan, `PrimeFactors.erdos_turan_uniform,
             `PrimeFactors.sample_grid, `PrimeFactors.ET.saw_coeff,
             `PrimeFactors.ET.expansion_bound, `PrimeFactors.ET.mass,
             `PrimeFactors.ET.tail, `PrimeFactors.ET.unsmooth,
             `PrimeFactors.ET.saw_dc, `PrimeFactors.ET.harmonic_bound,
             `PrimeFactors.box_card_estimate, `PrimeFactors.rectangle_interval_bound,
             `PrimeFactors.limit_of_discrepancy, `PrimeFactors.count_as_samples,
             `PrimeFactors.mass_as_samples, `PrimeFactors.ford_qian,
             `PrimeFactors.prime_ideal_theorem, `PrimeFactors.idealMangoldt_to_fq,
             `PrimeFactors.fordQian_of_theta_exp, `PrimeFactors.idealMangoldt_degreeOne,
             `PrimeFactors.exists_degreeOne, `PrimeFactors.rho_integralNormalization,
             `PrimeFactors.rho_minpoly_eq_degreeOne, `PrimeFactors.ideal_continuation,
             `PrimeFactors.idealA_power, `PrimeFactors.idealA_landau,
             `PrimeFactors.idealA_limit, `PrimeFactors.Landau.class_estimate,
             `PrimeFactors.Landau.class_count_eq, `PrimeFactors.Landau.cover_region,
             `PrimeFactors.Landau.chart_frontier, `PrimeFactors.Landau.chart_lipschitz,
             `PrimeFactors.face_cover, `PrimeFactors.lattice_bound,
             `PrimeFactors.landau_cells, `PrimeFactors.idealCoeff_sum,
             `PrimeFactors.idealCoeff_summable, `PrimeFactors.ideal_ZF,
             `PrimeFactors.idealMangoldt_summable, `PrimeFactors.idealMangoldt_mul,
             `PrimeFactors.idealMangoldt_convolution_complex, `PrimeFactors.idealMangoldt_convolution,
             `PrimeFactors.log_ideal_powers, `PrimeFactors.zero_free,
             `PrimeFactors.ZF.zero_free_double, `PrimeFactors.ZF.vertical_control,
             `PrimeFactors.ZF.local_control, `PrimeFactors.ZF.extract_zero,
             `PrimeFactors.ZF.regular_bound, `PrimeFactors.ZF.real_to_norm,
             `PrimeFactors.ZF.normalized_log, `PrimeFactors.Perron.quantitative_pnt,
             `PrimeFactors.Perron.choose_parameters, `PrimeFactors.Perron.unsmooth_exp,
             `PrimeFactors.Perron.smooth_identity, `PrimeFactors.Perron.right_majorant,
             `PrimeFactors.Perron.reg_diff, `PrimeFactors.Perron.shift,
             `PrimeFactors.Perron.trunc, `PrimeFactors.Perron.rect,
             `PrimeFactors.Perron.series_formula, `PrimeFactors.Perron.main_value,
             `PrimeFactors.Perron.invert_ramp, `PrimeFactors.Perron.invert,
             `PrimeFactors.Perron.has_ramp, `PrimeFactors.Perron.has_main] do
    unless path.visited.contains t do
      throwError m!"Missing dependency {t}"
    logInfo m!"Used in theorem11: {t}"

open Lean in
run_cmd do
  let env ← getEnv
  let (_, path) := ((CollectAxioms.collect `PrimeFactors.theorem11_elementary).run env).run {}
  for t in #[`PrimeFactors.EichenauerNiederreiterLemma1, `PrimeFactors.main_of_cited_bound,
             `PrimeFactors.avg_iterated, `PrimeFactors.main_unconditional,
             `PrimeFactors.fixed_of_fourier, `PrimeFactors.root_firstMoment,
             `PrimeFactors.FordQian, `PrimeFactors.weighted_of_fq,
             `PrimeFactors.main_of_weil, `PrimeFactors.main_of_lemma22_only] do
    if path.visited.contains t then
      throwError m!"Unexpected dependency {t}"
  logInfo "PASS. Excluded 10 alternative inputs and proof paths for theorem11_elementary."
  for t in #[`PrimeFactors.main_pointwise, `PrimeFactors.main_seven,
             `PrimeFactors.seven_lower_function, `PrimeFactors.seven_lower_of_means,
             `PrimeFactors.good_iff_largestPrime, `PrimeFactors.proposition21_pointwise,
             `PrimeFactors.proposition21_from_roots, `PrimeFactors.indicator_error,
             `PrimeFactors.indicator_sharp, `PrimeFactors.indicator_count,
             `PrimeFactors.indicator_pointwise, `PrimeFactors.weight_limit,
             `PrimeFactors.polynomial_growth, `PrimeFactors.small_sharp,
             `PrimeFactors.small_linear_error, `PrimeFactors.small_sum_eq,
             `PrimeFactors.rho_prime_power_bounded, `PrimeFactors.root_lifting,
             `PrimeFactors.integral_bezout, `PrimeFactors.lemma22_pointwise,
             `PrimeFactors.lemma32_pointwise, `PrimeFactors.lemma33,
             `PrimeFactors.lemma34, `PrimeFactors.lemma33_of_weil,
             `PrimeFactors.residue_class_bound, `PrimeFactors.residue_class_saving,
             `PrimeFactors.fourier_from_classes, `PrimeFactors.concrete_boxes,
             `PrimeFactors.prime_support, `PrimeFactors.sharp_phase_error,
             `PrimeFactors.kept_phase_rows, `PrimeFactors.kept_phase_bound,
             `PrimeFactors.phaseData_sharp, `PrimeFactors.sum_slots_of_injection,
             `PrimeFactors.actual_assignment, `PrimeFactors.short_parametrization_of_irreducible,
             `PrimeFactors.short_polynomial, `PrimeFactors.short_polynomial_norm_bound,
             `PrimeFactors.shortCramer_bound, `PrimeFactors.norm_prime_parameter,
             `PrimeFactors.norm_split, `PrimeFactors.norm_aeval_eq_prod,
             `PrimeFactors.Assignment.active_unique, `PrimeFactors.Assignment.assign_inj,
             `PrimeFactors.Assignment.slot_phase, `PrimeFactors.Assignment.unassigned_zero,
             `PrimeFactors.discarded_count, `PrimeFactors.badP_count,
             `PrimeFactors.badQ_count, `PrimeFactors.splitFactor_localV,
             `PrimeFactors.rationalData_rowV, `PrimeFactors.rowV_prod,
             `PrimeFactors.lemma33_numerator, `PrimeFactors.lemma33_pole_count,
             `PrimeFactors.iterDiff_localWave, `PrimeFactors.simple_partial_fractions,
             `PrimeFactors.pole_fraction_descent, `PrimeFactors.simplePoleWeil,
             `PrimeFactors.simplePoleWeil_of_polynomialFraction, `PrimeFactors.single_pole_norm,
             `PrimeFactors.bombieri_weil, `PrimeFactors.BW.trace_bound,
             `PrimeFactors.BW.step_fibre, `PrimeFactors.BW.step_transfer,
             `PrimeFactors.BW.step_aux, `PrimeFactors.BW.trace_local,
             `PrimeFactors.BW.parameters, `PrimeFactors.BW.auxiliary,
             `PrimeFactors.BW.term_sum_ne, `PrimeFactors.BW.ordIdx_inj,
             `PrimeFactors.BW.count_order, `PrimeFactors.power_bound,
             `PrimeFactors.bw_terminate, `PrimeFactors.bw_terminate_of_twist,
             `PrimeFactors.bwWeight_log, `PrimeFactors.bwLogPhase_twist,
             `PrimeFactors.bw_recurrence, `PrimeFactors.bw_growth,
             `PrimeFactors.bw_extend, `PrimeFactors.bw_sum_one,
             `PrimeFactors.bw_initial, `PrimeFactors.correlation_of_complete_bound,
             `PrimeFactors.correlation_decay, `PrimeFactors.iterated_differencing,
             `PrimeFactors.van_der_corput_step, `PrimeFactors.sharp_discrepancy,
             `PrimeFactors.sharp_fixed, `PrimeFactors.sharp_block,
             `PrimeFactors.erdos_turan, `PrimeFactors.erdos_turan_uniform,
             `PrimeFactors.sample_grid, `PrimeFactors.ET.saw_coeff,
             `PrimeFactors.ET.expansion_bound, `PrimeFactors.ET.mass,
             `PrimeFactors.ET.tail, `PrimeFactors.ET.unsmooth,
             `PrimeFactors.ET.saw_dc, `PrimeFactors.ET.harmonic_bound,
             `PrimeFactors.box_card_estimate, `PrimeFactors.rectangle_interval_bound,
             `PrimeFactors.limit_of_discrepancy, `PrimeFactors.count_as_samples,
             `PrimeFactors.mass_as_samples, `PrimeFactors.localMass_limit_from_duplicates,
             `PrimeFactors.elementary_limit_from_duplicates, `PrimeFactors.prime_duplicate_bound_of_band,
             `PrimeFactors.prime_duplicate_error, `PrimeFactors.duplicate_error,
             `PrimeFactors.rootMean_of_closed, `PrimeFactors.band_limit,
             `PrimeFactors.root_estimate_of_weighted, `PrimeFactors.prime_root_remainder,
             `PrimeFactors.weighted_prime_roots, `PrimeFactors.exists_degreeOne,
             `PrimeFactors.rho_minpoly_eq_degreeOne, `PrimeFactors.rho_integralNormalization,
             `PrimeFactors.degreePrimeSum_bounded, `PrimeFactors.cube_prime_total,
             `PrimeFactors.cube_mass_bound, `PrimeFactors.cube_prime_error,
             `PrimeFactors.cube_prime_sum, `PrimeFactors.cube_convolution,
             `PrimeFactors.cube_log_bound, `PrimeFactors.log_ideal_powers,
             `PrimeFactors.total_inertia, `PrimeFactors.dyadic_interpolate,
             `PrimeFactors.norm_cube, `PrimeFactors.NormCube.count,
             `PrimeFactors.NormCube.translated, `PrimeFactors.NormCube.representatives,
             `PrimeFactors.cube_error] do
    unless path.visited.contains t do
      throwError m!"Missing dependency {t}"
    logInfo m!"Used in theorem11_elementary: {t}"

open Lean in
run_cmd do
  let env ← getEnv
  let (_, path) := ((CollectAxioms.collect `PrimeFactors.theorem11_from_ford_qian).run env).run {}
  for t in #[`PrimeFactors.EichenauerNiederreiterLemma1, `PrimeFactors.main_of_cited_bound,
             `PrimeFactors.avg_iterated, `PrimeFactors.main_unconditional,
             `PrimeFactors.fixed_of_fourier, `PrimeFactors.root_firstMoment,
             `PrimeFactors.weighted_prime_roots] do
    if path.visited.contains t then
      throwError m!"Unexpected dependency {t}"
  logInfo "PASS. Excluded 7 alternative inputs and proof paths for theorem11_from_ford_qian."
  for t in #[`PrimeFactors.FordQian, `PrimeFactors.weighted_of_fq,
             `PrimeFactors.root_estimate_of_fq, `PrimeFactors.paper_from_ford_qian,
             `PrimeFactors.proposition21_from_roots, `PrimeFactors.sharp_discrepancy,
             `PrimeFactors.lemma33, `PrimeFactors.lemma34,
             `PrimeFactors.bombieri_weil, `PrimeFactors.indicator_sharp,
             `PrimeFactors.small_sharp, `PrimeFactors.erdos_turan] do
    unless path.visited.contains t do
      throwError m!"Missing dependency {t}"
    logInfo m!"Used in theorem11_from_ford_qian: {t}"

open Lean in
run_cmd do
  let env ← getEnv
  let (_, path) := ((CollectAxioms.collect `PrimeFactors.theorem11_averaged).run env).run {}
  for t in #[`PrimeFactors.PrimeRootEstimate, `PrimeFactors.RootMean,
             `PrimeFactors.IndexInput, `PrimeFactors.SimplePoleWeil,
             `PrimeFactors.PolynomialFractionWeil, `PrimeFactors.EichenauerNiederreiterLemma1,
             `PrimeFactors.main_of_weil, `PrimeFactors.main_of_cited_bound] do
    if path.visited.contains t then
      throwError m!"Unexpected dependency {t}"
  logInfo "PASS. No RootMean, PrimeRootEstimate, IndexInput or external Weil estimate in theorem11_averaged dependencies."
  for t in #[`PrimeFactors.lemma32, `PrimeFactors.prime_support,
             `PrimeFactors.main_unconditional, `PrimeFactors.proposition21,
             `PrimeFactors.lemma22, `PrimeFactors.concrete_boxes,
             `PrimeFactors.concrete_box_bound, `PrimeFactors.actual_row_bound,
             `PrimeFactors.light_row_bound, `PrimeFactors.lightData_rowV,
             `PrimeFactors.sharp_prime_bounds, `PrimeFactors.exceptional_indices,
             `PrimeFactors.bad_moduli, `PrimeFactors.bad_cofactor_cover,
             `PrimeFactors.localV_scale, `PrimeFactors.bad_scalar_count,
             `PrimeFactors.scalarEstimate_proved, `PrimeFactors.scalar_mass_bound,
             `PrimeFactors.shiftMass_average, `PrimeFactors.scalar_split_first_moment,
             `PrimeFactors.scalar_diff_first_moment, `PrimeFactors.scalar_pole_first_moment,
             `PrimeFactors.proper_fraction_fibres, `PrimeFactors.scalar_first_moment,
             `PrimeFactors.scalar_second_moment, `PrimeFactors.PrimeCharacter.orthogonality,
             `PrimeFactors.avg_correlation, `PrimeFactors.avg_iterated,
             `PrimeFactors.shiftMass_restrict, `PrimeFactors.averaged_differencing,
             `PrimeFactors.residue_class_bound, `PrimeFactors.residue_class_saving,
             `PrimeFactors.good_iff_largestPrime, `PrimeFactors.pole_fraction_descent,
             `PrimeFactors.actual_assignment, `PrimeFactors.short_parametrization_of_irreducible,
             `PrimeFactors.short_polynomial, `PrimeFactors.short_polynomial_norm_bound,
             `PrimeFactors.norm_prime_parameter, `PrimeFactors.shortCramer_bound,
             `PrimeFactors.short_rows_card, `PrimeFactors.index_rows,
             `PrimeFactors.Assignment.active_unique, `PrimeFactors.Assignment.assign_inj,
             `PrimeFactors.Assignment.slot_phase, `PrimeFactors.Assignment.unassigned_zero,
             `PrimeFactors.root_product_cross, `PrimeFactors.discarded_count,
             `PrimeFactors.badP_count, `PrimeFactors.badQ_count,
             `PrimeFactors.row_bounds_eventually, `PrimeFactors.rightSet_counts,
             `PrimeFactors.short_local, `PrimeFactors.norm_split,
             `PrimeFactors.norm_aeval_eq_prod, `PrimeFactors.splitFactor_localV,
             `PrimeFactors.exists_primeCharacter, `PrimeFactors.rowV_prod,
             `PrimeFactors.sum_slots_of_injection, `PrimeFactors.sample_floor,
             `PrimeFactors.phase_split_error, `PrimeFactors.box_card_estimate,
             `PrimeFactors.rho_tuple_le, `PrimeFactors.lemma33_numerator,
             `PrimeFactors.simple_partial_fractions, `PrimeFactors.residueCoeff_frobenius,
             `PrimeFactors.residueCoeff_support, `PrimeFactors.iterDiff_localWave,
             `PrimeFactors.lemma33_pole_count, `PrimeFactors.rectangleError_of_mass,
             `PrimeFactors.relative_error_of_mass, `PrimeFactors.prime_band_asymptotic,
             `PrimeFactors.root_firstMoment, `PrimeFactors.firstMoment_congr,
             `PrimeFactors.exists_degreeOne, `PrimeFactors.rho_integralNormalization,
             `PrimeFactors.rho_minpoly_eq_degreeOne, `PrimeFactors.degreeOne_moment,
             `PrimeFactors.degree_moment, `PrimeFactors.idealA_limit,
             `PrimeFactors.ideal_log_convolution, `PrimeFactors.ideal_log_error,
             `PrimeFactors.total_inertia, `PrimeFactors.degreeOne_log_le,
             `PrimeFactors.band_limit_of_moment, `PrimeFactors.root_lifting,
             `PrimeFactors.integral_bezout, `PrimeFactors.hits_bound,
             `PrimeFactors.small_sum_eq, `PrimeFactors.weighted_through_of_moment,
             `PrimeFactors.sparse_roots_of_moment, `PrimeFactors.smallMean_irreducible,
             `PrimeFactors.rho_mul, `PrimeFactors.count_as_samples,
             `PrimeFactors.mass_as_samples, `PrimeFactors.fixed_of_fourier,
             `PrimeFactors.grid_fourier, `PrimeFactors.grid_sets,
             `PrimeFactors.grid_mass_eq, `PrimeFactors.smoothing_bound,
             `PrimeFactors.bucketPair_card, `PrimeFactors.rectangle_interval_bound,
             `PrimeFactors.completion_bound, `PrimeFactors.fourier_from_classes,
             `PrimeFactors.polynomial_growth, `PrimeFactors.density_of_means] do
    unless path.visited.contains t do
      throwError m!"Missing dependency {t}"
    logInfo m!"Used in theorem11_averaged: {t}"

open Lean in
run_cmd do
  let env ← getEnv
  let mut ds : Array Name := #[]
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`PrimeFactors).isPrefixOf mod then
      ds := ds ++ md.constNames
      logInfo m!"Checked module {mod}"
  if ds.isEmpty then throwError "No project modules found"
  let (_, deps) := ((ds.forM CollectAxioms.collect).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for a in deps.axioms do
    unless allowed.contains a do
      throwError m!"Unexpected axiom {a}"
  logInfo m!"PASS. Axioms used across all project declarations: {deps.axioms}"
