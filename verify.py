#!/usr/bin/env python3
"""One-command standalone verifier for the pure-Mathlib Lean 4.36.0 circle-method toolkit.

Rebuilds all pure-Mathlib modules in `GoldbachCircleToolkit` and `Examples.lean` into a
temporary directory using the repository's pinned Lean + Mathlib cache, checks strict LF
line endings, and audits `#print axioms` on public declarations (strictly standard axioms
only: `propext`, `Classical.choice`, `Quot.sound`).

Usage (from goldbach-proofs repo root):
  python research/grh-circle-toolkit/verify.py

Or from a standalone clone of goldbach-grh-circle-toolkit:
  python verify.py --project /path/to/goldbach-proofs/lean
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

AUDIT_DECLS = [
    "GoldbachCircleToolkit.sum_sqfree_q_div_totient_le",
    "GoldbachCircleToolkit.farey_integral_split",
    "GoldbachCircleToolkit.short_window_sobolev_envelope",
    "GoldbachCircleToolkit.greedy_hitting_set",
    "GoldbachCircleToolkit.simultaneous_phase_recurrence",
    "GoldbachCircleToolkit.unit_sum_pair_deficit",
    "GoldbachCircleToolkit.unit_root_norm_gap",
    "GoldbachCircleToolkit.tiltedDirichletKernel_norm_le",
    "GoldbachCircleToolkit.circleKernelMass_le",
    "GoldbachCircleToolkit.separated_weighted_sum",
    "GoldbachCircleToolkit.vinogradov_reciprocal_sum",
    "GoldbachCircleToolkit.fejer_identity",
    "GoldbachCircleToolkit.fejerKernel_le_inv_sq",
    "GoldbachCircleToolkit.measure_grid_sampling",
    "GoldbachCircleToolkit.circlePoly_measure_sampling",
    "GoldbachCircleToolkit.plancherel_L1_L2",
    "GoldbachCircleToolkit.complex_mellin_exp",
    "GoldbachCircleToolkit.gamma_vertical_energy",
    "GoldbachCircleToolkit.gamma_vertical_energy_sq",
    "GoldbachCircleToolkit.mangoldtConv_le_primePairCount",
    "GoldbachCircleToolkit.exists_prime_pair_of_mangoldtConv_gt",
    "GoldbachCircleToolkit.apGeomSum_norm_le_kernel",
    "GoldbachCircleToolkit.apTypeISum_norm_le_vinogradov",
    "GoldbachCircleToolkit.apMangoldtConv_le_primePairCount",
    "GoldbachCircleToolkit.ap_exists_prime_pair_of_mangoldtConv_gt",
    "GoldbachCircleToolkit.markov_exceptional_moduli_set",
    "GoldbachCircleToolkit.l2_exception_count_le",
    "GoldbachCircleToolkit.collisionCount_ge_sq_div_image",
    "GoldbachCircleToolkit.scaledAP_quadEnergy_lower",
    "GoldbachCircleToolkit.quadratic_moment_barrier_sharp",
    "GoldbachCircleToolkit.universal_quadratic_moment_barrier",
    "GoldbachCircleToolkit.divisor_split_card",
    "GoldbachCircleToolkit.properDivisor_split_card",
    "GoldbachCircleToolkit.dyadic_power_union_bound",
    "GoldbachCircleToolkit.totient_mul_unitFiber_card",
    "GoldbachCircleToolkit.unitFiber_card_le",
    "GoldbachCircleToolkit.fiberGaussSum_sq_sum_eq",
    "GoldbachCircleToolkit.fiberGaussSum_norm_sum_le",
    "GoldbachCircleToolkit.fiberGaussSum_principal_eq_zero_of_not_coprime",
    "GoldbachCircleToolkit.apCharacterExpansion_sq_sum_over_residues",
    "GoldbachCircleToolkit.qScaled_grh_pointwise_balance",
    "GoldbachCircleToolkit.qScaled_grh_cubeRoot_margin",
    "GoldbachCircleToolkit.typeII_single_modulus_barrier",
    "GoldbachCircleToolkit.prod_one_sub_inv_sq",
    "GoldbachCircleToolkit.prescribedSingularSeries_gt_half",
    "GoldbachCircleToolkit.prescribedSingularSeries_odd_gt_one",
    "GoldbachCircleToolkit.prescribedSingularSeries_eq_powerset_sum",
    "GoldbachCircleToolkit.prescribedMainTerm_ge",
    "GoldbachCircleToolkit.vaughan_identity_pointwise",
    "GoldbachCircleToolkit.apMangoldtSum_vaughan_decomp",
    "GoldbachCircleToolkit.apVaughanHead_norm_le",
    "GoldbachCircleToolkit.apInnerSum_norm_le_apGeomSum",
    "GoldbachCircleToolkit.apTypeII_inner_geom_bound",
    "GoldbachCircleToolkit.integral_phase_int",
    "GoldbachCircleToolkit.integral_normSq_expPoly_mul_phase",
    "GoldbachCircleToolkit.integral_normSq_expPoly_mul_re_phase",
    "GoldbachCircleToolkit.dyadicTupleShift_pos",
    "GoldbachCircleToolkit.dyadicTupleShift_even",
    "GoldbachCircleToolkit.dyadicTupleShift_le",
    "GoldbachCircleToolkit.dyadicMonomial_eq_sum",
    "GoldbachCircleToolkit.integral_normSq_expPoly_mul_re_dyadicMonomial",
    "GoldbachCircleToolkit.integral_re_dyadicMonomial_upper_sieve",
    "GoldbachCircleToolkit.minor_arc_pointwise_majorant_bound",
    "GoldbachCircleToolkit.symm_Icc_card_le_pos",
    "GoldbachCircleToolkit.small_quadratic_targets_card_le",
    "GoldbachCircleToolkit.quadratic_cut_reduce_to_dyadic",
    "GoldbachCircleToolkit.heavy_divisor_fiber_peeling",
    "GoldbachCircleToolkit.shiftedInterval_quadSum_inj_linear_and_sq",
    "GoldbachCircleToolkit.shiftedAP_quadSum_inj_of_res_denom",
    "GoldbachCircleToolkit.modOrthogonality_sum",
    "GoldbachCircleToolkit.congruenceSlice_expPolyC",
    "GoldbachCircleToolkit.integral_normSq_congruenceSlice_expPolyC",
    "GoldbachCircleToolkit.qFiber_energy_identity",
    "GoldbachCircleToolkit.principalFiberGaussSum_dft_eq_ramanujanSum",
    "GoldbachCircleToolkit.ramanujanSum_eq_zero_of_not_coprime_shift",
    "GoldbachCircleToolkit.totient_mul_ramanujanSum_mul",
    "GoldbachCircleToolkit.ramanujanSum_coprime_eq_moebius",
    "GoldbachCircleToolkit.ramanujanSum_eq_moebius_mul_totient_div",
    "GoldbachCircleToolkit.ramanujanSum_norm_div_totient_le",
    "GoldbachCircleToolkit.integral_qShift_avg_eq",
    "GoldbachCircleToolkit.qCongruence_minorArc_l2_le_sup_mul_l1",
    "GoldbachCircleToolkit.qCongruence_sixTerm_balance_high",
    "GoldbachCircleToolkit.qCongruence_sixTerm_balance_mid",
    "GoldbachCircleToolkit.core1_congruence_fiber_card_bound",
    "GoldbachCircleToolkit.core1_congruence_fiber_card_bound_mid",
    "GoldbachCircleToolkit.poly_eval_eq_card_le",
    "GoldbachCircleToolkit.poly_equal_pairs_card_le",
    "GoldbachCircleToolkit.poly_diff_shift_natDegree",
    "GoldbachCircleToolkit.poly_diff_kernel_card_le",
    "GoldbachCircleToolkit.polyEnergy_two_le",
    "GoldbachCircleToolkit.polyEnergy_three_le",
    "GoldbachCircleToolkit.EisensteinInt.normSet_card_le_six_mul_divisors",
    "GoldbachCircleToolkit.EisensteinInt.eisenstein_norm_pairs_card_le",
    "GoldbachCircleToolkit.vinogradov2DEnergy_two_le",
    "GoldbachCircleToolkit.triple_fixed_lin_sq_card_le",
    "GoldbachCircleToolkit.vinogradov2DEnergy_three_le",
    "GoldbachCircleToolkit.shiftedInterval_quadEnergy_three_le",
    "GoldbachCircleToolkit.shiftedAP_quadEnergy_three_le",
    "GoldbachCircleToolkit.dualRegime_shiftedAP_fiber_bound_high",
    "GoldbachCircleToolkit.dualRegime_shiftedAP_fiber_bound_mid",
    "GoldbachCircleToolkit.fwdDiff_dvd_C",
    "GoldbachCircleToolkit.fwdDiff_natDegree_and_leadingCoeff",
    "GoldbachCircleToolkit.iterFwdDiff_dvd_prod",
    "GoldbachCircleToolkit.iterFwdDiff_natDegree_and_leadingCoeff",
    "GoldbachCircleToolkit.iterFwdDiff_linear_eval",
    "GoldbachCircleToolkit.weyl_sq_eq_sum_diff",
    "GoldbachCircleToolkit.weyl_differencing_signed",
    "GoldbachCircleToolkit.weyl_differencing_norm",
    "GoldbachCircleToolkit.linear_expSum_Icc_norm_le",
    "GoldbachCircleToolkit.shiftBox_prod_zero_card_le",
    "GoldbachCircleToolkit.shiftBox_prod_natAbs_eq_card_le",
    "GoldbachCircleToolkit.weyl_minor_arc_pow_bound",
    "GoldbachCircleToolkit.weyl_minor_arc_clean_bound",
    "GoldbachCircleToolkit.weyl_quadratic_minor_arc_bound",
    "GoldbachCircleToolkit.integral_norm_polySum_pow_mul_phase",
    "GoldbachCircleToolkit.integral_norm_polySum_pow_eq_polyEnergy",
    "GoldbachCircleToolkit.hua_lemma_all_degrees",
    "GoldbachCircleToolkit.hua_lemma_of_abs_bound",
    "GoldbachCircleToolkit.hua_polyEnergy_all_degrees",
    "GoldbachCircleToolkit.hua_cubic_eighth_moment",
    "GoldbachCircleToolkit.sum_stdAddChar_mul",
    "GoldbachCircleToolkit.stdAddChar_Ico_norm_le",
    "GoldbachCircleToolkit.sum_q_div_two_min_le",
    "GoldbachCircleToolkit.primitiveChar_mul_star_gaussSum",
    "GoldbachCircleToolkit.polya_vinogradov_primitive",
    "GoldbachCircleToolkit.kloostermanSum_comm",
    "GoldbachCircleToolkit.kloostermanSum_star_eq_self",
    "GoldbachCircleToolkit.kloostermanSum_unit_scale",
    "GoldbachCircleToolkit.kloostermanSum_mul_of_coprime",
    "GoldbachCircleToolkit.kloostermanSum_sq_sum_eq",
    "GoldbachCircleToolkit.field_inv_sum_quad_card",
    "GoldbachCircleToolkit.kloostermanSum_fourth_sum_all_prime",
    "GoldbachCircleToolkit.kloostermanSum_fourth_sum_nonzero_prime",
    "GoldbachCircleToolkit.kloostermanSum_norm_le_prime",
    "GoldbachCircleToolkit.kloostermanSum_norm_le_squarefree",
    "GoldbachCircleToolkit.incomplete_inv_sum_eq_kloosterman_dft",
    "GoldbachCircleToolkit.incomplete_kloosterman_inv_bound_prime",
    "GoldbachCircleToolkit.bilinear_dispersion_cauchy_schwarz",
    "GoldbachCircleToolkit.bilinear_congruence_dispersion_prime",
    "GoldbachCircleToolkit.bilinear_dispersion_beyond_sqrt_margin",
    "GoldbachCircleToolkit.sqfree_mult_conv_eq_sum",
    "GoldbachCircleToolkit.selberg_lambda_abs_sum_identity",
    "GoldbachCircleToolkit.card_wheelAdmissible_eq_prod",
    "GoldbachCircleToolkit.squarefree_wheel_residue_bound",
    "GoldbachCircleToolkit.card_orderedPowerReps_le",
    "GoldbachCircleToolkit.card_orderedPowerReps_binary_six",
    "GoldbachCircleToolkit.card_orderedPowerReps_in_finset_le",
    "GoldbachCircleToolkit.exists_exact_k_pow_two_sum",
    "GoldbachCircleToolkit.linnik_short_interval_bridge",
    "GoldbachCircleToolkit.linnik_finite_goldbach_bridge",
    "GoldbachCircleToolkit.chebPsiSum_eq_chebyshev",
    "GoldbachCircleToolkit.chebThetaSum_eq_chebyshev",
    "GoldbachCircleToolkit.chebyshev_psi_sub_theta_bounds",
    "GoldbachCircleToolkit.theta_err_le_of_psi_err",
    "GoldbachCircleToolkit.schoenfeld_theta_transfer",
    "GoldbachCircleToolkit.primeRecipSumIoc_abel_eq",
    "GoldbachCircleToolkit.mertens_relative_error_envelope",
    "GoldbachCircleToolkit.mertens_absolute_limit_closure_of_tendsto",
    "GoldbachCircleToolkit.mertens_absolute_from_div_log_envelope",
    "GoldbachCircleToolkit.mertens_absolute_from_rpow_envelope",
    "GoldbachCircleToolkit.strictSupportSum_bounds_iff_endpoints",
    "GoldbachCircleToolkit.closedSupportSum_bounds_Icc_of_endpoints",
    "GoldbachCircleToolkit.missing_residue_class_weighted_fourier_peak",
    "GoldbachCircleToolkit.missing_zero_class_fourier_peak_nat",
    "GoldbachCircleToolkit.oscIntegral_ibp",
    "GoldbachCircleToolkit.vdc_first_deriv_bound",
    "GoldbachCircleToolkit.vdc_second_deriv_bound",
    "GoldbachCircleToolkit.vdc_second_deriv_abs_bound",
    "GoldbachCircleToolkit.vdc_cos_second_deriv_bound",
    "GoldbachCircleToolkit.integral_triSmoothKernel_eq_one",
    "GoldbachCircleToolkit.triSmoothMellin_eq_closed_form",
    "GoldbachCircleToolkit.triSmoothMellin_norm_le_min",
    "GoldbachCircleToolkit.triSmoothMellin_imag_axis_bound",
    "GoldbachCircleToolkit.card_prodFiber_le_divisors",
    "GoldbachCircleToolkit.card_closePairNeighbors_le_two_mul_D_mul_T",
    "GoldbachCircleToolkit.card_closePairSet_le",
    "GoldbachCircleToolkit.weighted_closePair_mass_le",
    "GoldbachCircleToolkit.bilinear_closePair_mass_le",
    "GoldbachCircleToolkit.bilinear_nearDiag_mass_le",
    "GoldbachCircleToolkit.minorArc_shift_lift",
    "GoldbachCircleToolkit.small_q_minorArc_scale",
    "GoldbachCircleToolkit.phase_sub_norm_le",
    "GoldbachCircleToolkit.expPoly_sub_norm_le",
    "GoldbachCircleToolkit.lipschitz_l4_interval_lower",
    "GoldbachCircleToolkit.expPoly_l4_implies_pointwise_bound",
    "GoldbachCircleToolkit.qResonant_phase_separates",
    "GoldbachCircleToolkit.one_add_q_pow_mod_sq",
    "GoldbachCircleToolkit.qResonant_coset_shift_eval",
    "GoldbachCircleToolkit.twisted_incomplete_inv_sum_eq_dft",
    "GoldbachCircleToolkit.phase_Ico_norm_le_inv_two_dist",
    "GoldbachCircleToolkit.shifted_grid_geom_sum_le",
    "GoldbachCircleToolkit.twisted_incomplete_inv_sum_bound",
    "GoldbachCircleToolkit.twisted_incomplete_inv_sum_bound_prime",
    "GoldbachCircleToolkit.uncentered_crossModulus_cauchy_schwarz",
    "GoldbachCircleToolkit.high_gcd_pairs_card_le",
    "GoldbachCircleToolkit.kloosterman1926_two_sevenths_margin",
    "GoldbachCircleToolkit.weil_one_third_and_two_fifths_margin",
    "GoldbachCircleToolkit.window_correction_le",
    "GoldbachCircleToolkit.window_correction_ico_le",
    "GoldbachCircleToolkitExamples.shortWindowSobolevDemo",
    "GoldbachCircleToolkitExamples.greedyHittingSetDemo",
    "GoldbachCircleToolkitExamples.vinogradovHalfDemo",
    "GoldbachCircleToolkitExamples.fejerQuarterDecayDemo",
    "GoldbachCircleToolkitExamples.primePairBridgeDemo",
    "GoldbachCircleToolkitExamples.apPrescribedResidueBridgeDemo",
    "GoldbachCircleToolkitExamples.quadraticThreeSeventhsBarrierDemo",
    "GoldbachCircleToolkitExamples.universalSixthMomentBarrierDemo",
    "GoldbachCircleToolkitExamples.fiberGaussPrincipalVanishDemo",
    "GoldbachCircleToolkitExamples.qScaledCubeRootDemo",
    "GoldbachCircleToolkitExamples.singleModulusTypeIIBarrierDemo",
    "GoldbachCircleToolkitExamples.prescribedSingularSeriesDemo",
    "GoldbachCircleToolkitExamples.linnikZeroDiagDemo",
    "GoldbachCircleToolkitExamples.heavyFiberPeelingDemo",
    "GoldbachCircleToolkitExamples.shiftedAPNoResonanceDemo",
    "GoldbachCircleToolkitExamples.principalFiberDftRamanujanDemo",
    "GoldbachCircleToolkitExamples.core1CongruenceCompressionDemo",
    "GoldbachCircleToolkitExamples.eisensteinNormSevenDemo",
    "GoldbachCircleToolkitExamples.cubicEnergyBoundDemo",
    "GoldbachCircleToolkitExamples.dualRegimeShiftedAPDemo",
    "GoldbachCircleToolkitExamples.weylQuadraticMinorArcDemo",
    "GoldbachCircleToolkitExamples.huaCubicEighthMomentDemo",
    "GoldbachCircleToolkitExamples.huaQuarticSixteenthEnergyDemo",
    "GoldbachCircleToolkitExamples.polyaVinogradovPrimitiveDemo",
    "GoldbachCircleToolkitExamples.kloostermanSquarefreeSixDemo",
    "GoldbachCircleToolkitExamples.bilinearBeyondSqrtDemo",
    "GoldbachCircleToolkitExamples.selbergLambdaAbsSumDemo",
    "GoldbachCircleToolkitExamples.wheelThirtyAdmissibleDemo",
    "GoldbachCircleToolkitExamples.binarySixPowerMultiplicityDemo",
    "GoldbachCircleToolkitExamples.chebyshevPsiSubThetaDemo",
    "GoldbachCircleToolkitExamples.mertensDivLogLimitClosureDemo",
    "GoldbachCircleToolkitExamples.missingZeroResidueFourierPeakDemo",
    "GoldbachCircleToolkitExamples.vdcQuadraticPhaseDemo",
    "GoldbachCircleToolkitExamples.triSmoothMellinImagDecayDemo",
    "GoldbachCircleToolkitExamples.bilinearClosePairTypeIIDemo",
    "GoldbachCircleToolkitExamples.minorArcShiftLiftDemo",
    "GoldbachCircleToolkitExamples.twistedKloostermanPrimeDemo",
    "GoldbachCircleToolkitExamples.weilDispersionOneThirdMarginDemo",
    "GoldbachCircleToolkitExamples.windowCorrectionDemo",
]


def find_exe(name: str, explicit: Path | None, elan_home: Path | None) -> str:
    if explicit:
        return str(explicit)
    if elan_home:
        ext = ".exe" if os.name == "nt" else ""
        cand = elan_home / "bin" / f"{name}{ext}"
        if cand.exists():
            return str(cand)
    return name


def main() -> int:
    here = Path(__file__).resolve().parent
    default_project = here.parent.parent / "lean"
    ap = argparse.ArgumentParser(description="Verify all GoldbachCircleToolkit modules and Examples with strict axiom audit")
    ap.add_argument("--project", type=Path, default=default_project, help="Lean project directory containing lean-toolchain & .lake")
    ap.add_argument("--lake", type=Path, default=None, help="Optional explicit path to lake executable")
    ap.add_argument("--lean", type=Path, default=None, help="Optional explicit path to lean executable")
    ap.add_argument("--elan-home", type=Path, default=Path(os.environ["ELAN_HOME"]) if "ELAN_HOME" in os.environ else None)
    args = ap.parse_args()

    project_dir = args.project.resolve()
    if not (project_dir / "lean-toolchain").exists():
        print(f"ERROR: lean-toolchain not found in {project_dir}. Pass --project <path/to/lean>.", file=sys.stderr)
        return 2

    lean_root = here / "lean"
    mods = [
        ("GoldbachCircleToolkit.FareySobolevKit", lean_root / "GoldbachCircleToolkit" / "FareySobolevKit.lean"),
        ("GoldbachCircleToolkit.GreedyHittingSet", lean_root / "GoldbachCircleToolkit" / "GreedyHittingSet.lean"),
        ("GoldbachCircleToolkit.AnalyticTricksKit", lean_root / "GoldbachCircleToolkit" / "AnalyticTricksKit.lean"),
        ("GoldbachCircleToolkit.VinogradovReciprocalKit", lean_root / "GoldbachCircleToolkit" / "VinogradovReciprocalKit.lean"),
        ("GoldbachCircleToolkit.FejerSamplingKit", lean_root / "GoldbachCircleToolkit" / "FejerSamplingKit.lean"),
        ("GoldbachCircleToolkit.PlancherelMellinPrimeKit", lean_root / "GoldbachCircleToolkit" / "PlancherelMellinPrimeKit.lean"),
        ("GoldbachCircleToolkit.ArithProgCircleKit", lean_root / "GoldbachCircleToolkit" / "ArithProgCircleKit.lean"),
        ("GoldbachCircleToolkit.PolynomialMomentBarrierKit", lean_root / "GoldbachCircleToolkit" / "PolynomialMomentBarrierKit.lean"),
        ("GoldbachCircleToolkit.FiberGaussCircleKit", lean_root / "GoldbachCircleToolkit" / "FiberGaussCircleKit.lean"),
        ("GoldbachCircleToolkit.PrescribedResiduePacketsAC", lean_root / "GoldbachCircleToolkit" / "PrescribedResiduePacketsAC.lean"),
        ("GoldbachCircleToolkit.LinnikZeroDiagMajorantKit", lean_root / "GoldbachCircleToolkit" / "LinnikZeroDiagMajorantKit.lean"),
        ("GoldbachCircleToolkit.QuadraticStructuralDecompKit", lean_root / "GoldbachCircleToolkit" / "QuadraticStructuralDecompKit.lean"),
        ("GoldbachCircleToolkit.CongruenceVarianceCircleKit", lean_root / "GoldbachCircleToolkit" / "CongruenceVarianceCircleKit.lean"),
        ("GoldbachCircleToolkit.PolynomialEnergyKit", lean_root / "GoldbachCircleToolkit" / "PolynomialEnergyKit.lean"),
        ("GoldbachCircleToolkit.WeylDifferencingHuaKit", lean_root / "GoldbachCircleToolkit" / "WeylDifferencingHuaKit.lean"),
        ("GoldbachCircleToolkit.KloostermanDispersionKit", lean_root / "GoldbachCircleToolkit" / "KloostermanDispersionKit.lean"),
        ("GoldbachCircleToolkit.SelbergSieveWheelKit", lean_root / "GoldbachCircleToolkit" / "SelbergSieveWheelKit.lean"),
        ("GoldbachCircleToolkit.ExplicitChebyshevMertensKit", lean_root / "GoldbachCircleToolkit" / "ExplicitChebyshevMertensKit.lean"),
        ("GoldbachCircleToolkit.OscillatoryIntegralSmoothingKit", lean_root / "GoldbachCircleToolkit" / "OscillatoryIntegralSmoothingKit.lean"),
        ("GoldbachCircleToolkit.WeilDispersionKit", lean_root / "GoldbachCircleToolkit" / "WeilDispersionKit.lean"),
        ("GoldbachCircleToolkit.WindowCorrectionKit", lean_root / "GoldbachCircleToolkit" / "WindowCorrectionKit.lean"),
        ("Examples", lean_root / "Examples.lean"),
    ]
    for _, src in mods:
        raw = src.read_bytes()
        if b"\r" in raw:
            print(f"ERROR: CRLF found in {src}", file=sys.stderr)
            return 2

    toolchain = (project_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    env = os.environ.copy()
    if args.elan_home:
        env["ELAN_HOME"] = str(args.elan_home)
        env["PATH"] = str(args.elan_home / "bin") + os.pathsep + env.get("PATH", "")
    env["ELAN_TOOLCHAIN"] = toolchain

    lake_exe = find_exe("lake", args.lake, args.elan_home)
    lean_exe = find_exe("lean", args.lean, args.elan_home)

    base_lean_path = subprocess.check_output(
        [lake_exe, "env", sys.executable, "-c", "import os; print(os.environ.get('LEAN_PATH', ''))"],
        cwd=project_dir,
        env=env,
        text=True,
    ).strip()

    with tempfile.TemporaryDirectory() as td:
        build_dir = Path(td)
        (build_dir / "GoldbachCircleToolkit").mkdir(parents=True, exist_ok=True)
        env["LEAN_PATH"] = str(build_dir) + os.pathsep + base_lean_path

        for mod_name, src in mods:
            out_olean = build_dir.joinpath(*mod_name.split(".")).with_suffix(".olean")
            print(f"[build] {mod_name} ...")
            res = subprocess.run(
                [lean_exe, "-R", str(lean_root), "-o", str(out_olean), str(src)],
                cwd=project_dir,
                env=env,
                capture_output=True,
                text=True,
            )
            if res.stdout:
                print(res.stdout, end="")
            if res.stderr:
                print(res.stderr, end="", file=sys.stderr)
            if res.returncode != 0:
                print(f"FAILED building {mod_name} (exit {res.returncode})", file=sys.stderr)
                return res.returncode

        audit_src = build_dir / "_AxiomAudit.lean"
        audit_lines = [
            "import GoldbachCircleToolkit.FareySobolevKit",
            "import GoldbachCircleToolkit.GreedyHittingSet",
            "import GoldbachCircleToolkit.AnalyticTricksKit",
            "import GoldbachCircleToolkit.VinogradovReciprocalKit",
            "import GoldbachCircleToolkit.FejerSamplingKit",
            "import GoldbachCircleToolkit.PlancherelMellinPrimeKit",
            "import GoldbachCircleToolkit.ArithProgCircleKit",
            "import GoldbachCircleToolkit.PolynomialMomentBarrierKit",
            "import GoldbachCircleToolkit.FiberGaussCircleKit",
            "import GoldbachCircleToolkit.PrescribedResiduePacketsAC",
            "import GoldbachCircleToolkit.LinnikZeroDiagMajorantKit",
            "import GoldbachCircleToolkit.QuadraticStructuralDecompKit",
            "import GoldbachCircleToolkit.CongruenceVarianceCircleKit",
            "import GoldbachCircleToolkit.PolynomialEnergyKit",
            "import GoldbachCircleToolkit.WeylDifferencingHuaKit",
            "import GoldbachCircleToolkit.KloostermanDispersionKit",
            "import GoldbachCircleToolkit.SelbergSieveWheelKit",
            "import GoldbachCircleToolkit.ExplicitChebyshevMertensKit",
            "import GoldbachCircleToolkit.OscillatoryIntegralSmoothingKit",
            "import GoldbachCircleToolkit.WeilDispersionKit",
            "import GoldbachCircleToolkit.WindowCorrectionKit",
            "import Examples",
            "",
        ] + [f"#print axioms {d}" for d in AUDIT_DECLS]
        audit_src.write_bytes(("\n".join(audit_lines) + "\n").encode("utf-8"))

        print(f"[audit] Checking axioms on {len(AUDIT_DECLS)} public declarations ...")
        res = subprocess.run(
            [lean_exe, "-R", str(build_dir), str(audit_src)],
            cwd=project_dir,
            env=env,
            capture_output=True,
            text=True,
        )
        if res.stdout:
            print(res.stdout, end="")
        if res.stderr:
            print(res.stderr, end="", file=sys.stderr)
        if res.returncode != 0:
            print(f"FAILED axiom audit (exit {res.returncode})", file=sys.stderr)
            return res.returncode

        found_map: dict[str, set[str]] = {}
        for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", res.stdout, re.S):
            found_map[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
        for m0 in re.finditer(r"'([^']+)'\s+does not depend on any axioms", res.stdout):
            found_map[m0.group(1)] = set()

        for decl in AUDIT_DECLS:
            if decl not in found_map:
                print(f"ERROR: Missing axiom report for {decl}", file=sys.stderr)
                return 3
            extra = found_map[decl] - ALLOWED_AXIOMS
            if extra:
                print(f"ERROR: Disallowed axioms in {decl}: {sorted(extra)}", file=sys.stderr)
                return 4

    print(f"ALL CHECKS PASSED ({len(AUDIT_DECLS)} declarations verified; standard axioms only; toolchain={toolchain})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
