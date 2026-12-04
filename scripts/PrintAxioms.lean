import Paper

/-!
# Axioms of the formalized statements

Prints the axioms each declaration listed in the README depends on.
Continuous integration runs `lake env lean scripts/PrintAxioms.lean` and
`scripts/check_axioms.py`, which fails unless every declaration below depends at
most on `propext`, `Classical.choice` and `Quot.sound`.
-/

-- Paper.FaceEquation
#print axioms Paper.FaceEquation.FYB

-- Paper.HeightModel
#print axioms Paper.HeightModel.ScalarFYB
#print axioms Paper.HeightModel.fyb_exact
#print axioms Paper.HeightModel.AnalyticYBFamily
#print axioms Paper.HeightModel.PassesThrough
#print axioms Paper.HeightModel.Encodes
#print axioms Paper.HeightModel.Reduced
#print axioms Paper.HeightModel.Connected
#print axioms Paper.HeightModel.Presents
#print axioms Paper.HeightModel.FibrePresents
#print axioms Paper.HeightModel.PureHardSquareFace
#print axioms Paper.HeightModel.binary_pure_entries
#print axioms Paper.HeightModel.connected_classification_full
#print axioms Paper.HeightModel.reduced_component_partition
#print axioms Paper.HeightModel.binary_presentations_iff
#print axioms Paper.HeightModel.four_presentations_iff
#print axioms Paper.HeightModel.pure_four_presents
#print axioms Paper.HeightModel.pure_binary_presents
#print axioms Paper.HeightModel.fibre_sums_pure

-- Paper.FaceEquation
#print axioms Paper.FaceEquation.staggered_from_fyb_iff

-- Paper.Certificates
#print axioms Paper.Certificates.binary_certificate
#print axioms Paper.Certificates.a4_certificate

-- Paper.Support
#print axioms Paper.Support.scalar_identity
#print axioms Paper.Support.scalar_auxiliary_from_fyb
#print axioms Paper.Support.rho_eq_one
#print axioms Paper.Support.rotate_fyb
#print axioms Paper.Support.rotate_pure
#print axioms Paper.Support.no_full_auxiliaries_middle
#print axioms Paper.Support.no_full_auxiliaries_first
#print axioms Paper.Support.no_full_auxiliaries_last

-- Paper.HeightModel
#print axioms Paper.HeightModel.no_binary_analytic_presentation
#print axioms Paper.HeightModel.no_four_analytic_presentation
#print axioms Paper.HeightModel.no_reduced_analytic_presentation

-- Paper.BaxterSurface
#print axioms Paper.BaxterSurface.pure_line
#print axioms Paper.BaxterSurface.activity_tendsto_zero

-- Paper.NearFullSupport
#print axioms Paper.NearFullSupport.near_full_support_complete
#print axioms Paper.NearFullSupport.branchR_unique
#print axioms Paper.NearFullSupport.branchP_unique
#print axioms Paper.NearFullSupport.branchR_satisfies_fyb
#print axioms Paper.NearFullSupport.branchP_satisfies_fyb

-- Paper.Rigidity
#print axioms Paper.Rigidity.rigidity
#print axioms Paper.Rigidity.rigidity_of_full_P
#print axioms Paper.Rigidity.rigidity_of_full_R
#print axioms Paper.Rigidity.rigidity_first
#print axioms Paper.Rigidity.rigidity_last

-- Paper.Blocked
#print axioms Paper.Blocked.blocked_singleton
#print axioms Paper.Blocked.no_analytic_family

-- Paper.FullBinary
#print axioms Paper.FullBinary.obstruction
#print axioms Paper.FullBinary.no_analytic_family

-- Paper.InversionDegeneracy
#print axioms Paper.InversionDegeneracy.degenerate_iff_pure
#print axioms Paper.InversionDegeneracy.blockBC_entries
#print axioms Paper.InversionDegeneracy.blockAD_entries
#print axioms Paper.InversionDegeneracy.singleton_BC
#print axioms Paper.InversionDegeneracy.singleton_AD
#print axioms Paper.InversionDegeneracy.det_blockBC
#print axioms Paper.InversionDegeneracy.det_blockAD
#print axioms Paper.InversionDegeneracy.degeneracy_coordinates
#print axioms Paper.InversionDegeneracy.hard_hexagon_degeneracy
#print axioms Paper.InversionDegeneracy.hard_hexagon_coordinates
#print axioms Paper.InversionDegeneracy.baxter_degenerate

-- Paper.InversionGroup
#print axioms Paper.InversionGroup.inverseBC_block
#print axioms Paper.InversionGroup.inverseAD_block
#print axioms Paper.InversionGroup.inverseBC_singletons
#print axioms Paper.InversionGroup.inverseAD_singletons
#print axioms Paper.InversionGroup.inverseBC_coordinates
#print axioms Paper.InversionGroup.inverseAD_coordinates
#print axioms Paper.InversionGroup.corner_form
#print axioms Paper.InversionGroup.activity_corner_product
#print axioms Paper.InversionGroup.I1_involutive
#print axioms Paper.InversionGroup.I2_involutive
#print axioms Paper.InversionGroup.T_period_five
#print axioms Paper.InversionGroup.rotation_order
#print axioms Paper.InversionGroup.inversion_group_card
#print axioms Paper.InversionGroup.baxter_I1
#print axioms Paper.InversionGroup.baxter_I2

-- Paper.InversionA4
#print axioms Paper.InversionA4.lifted_blocks_BC
#print axioms Paper.InversionA4.lifted_blocks_AD
#print axioms Paper.InversionA4.type_coordinates_BC
#print axioms Paper.InversionA4.type_coordinates_AD
#print axioms Paper.InversionA4.subActivity_BC
#print axioms Paper.InversionA4.subActivity_AD
#print axioms Paper.InversionA4.complement_product
#print axioms Paper.InversionA4.cycle_product
#print axioms Paper.InversionA4.state_return
#print axioms Paper.InversionA4.actual_reciprocal
#print axioms Paper.InversionA4.return_unstaggered
#print axioms Paper.InversionA4.actual_orbit_injective

-- Paper.Transfer
#print axioms Paper.Transfer.binaryCommutation_four
#print axioms Paper.Transfer.binaryCommutation_five
#print axioms Paper.Transfer.binaryCommutation_six
#print axioms Paper.Transfer.binaryCommutation_seven
#print axioms Paper.Transfer.binary_classification_pure
#print axioms Paper.Transfer.binaryScheme4_double
#print axioms Paper.Transfer.binaryScheme5_reduced
#print axioms Paper.Transfer.binaryScheme6_reduced
#print axioms Paper.Transfer.binaryScheme7_reduced
#print axioms Paper.Transfer.hhCommute4_curve_iff
#print axioms Paper.Transfer.hhCommute5_curve_iff
#print axioms Paper.Transfer.hhCommute6_curve_iff
#print axioms Paper.Transfer.hhCurve_baxter
#print axioms Paper.Transfer.hhCurve_full_support
#print axioms Paper.Transfer.hhCurve_activity_varies
#print axioms Paper.Transfer.hhCurve_activity_of_proportional4
#print axioms Paper.Transfer.hhCurve_activity_of_proportional5
#print axioms Paper.Transfer.hhCurve_activity_of_proportional6
#print axioms Paper.Transfer.staggeredGauge_entry
#print axioms Paper.Transfer.stripType6_flip
#print axioms Paper.Transfer.stripType8_flip
#print axioms Paper.Transfer.stripScale6
#print axioms Paper.Transfer.stripScale8
#print axioms Paper.Transfer.a4GaugeOrbit_commutes
#print axioms Paper.Transfer.a4LogGauge_injective
#print axioms Paper.Transfer.a4LogKernel6_iff
#print axioms Paper.Transfer.a4LogKernel8_2_1_iff
#print axioms Paper.Transfer.a4LogKernel8_neg1_1_iff
#print axioms Paper.Transfer.a4LogKernel8_1_3_iff
#print axioms Paper.Transfer.a4LogKernel8_neg1_4_iff
#print axioms Paper.Transfer.a4LogKernel8_7_5_iff
#print axioms Paper.Transfer.a4GaugeOrbit_local6
#print axioms Paper.Transfer.a4GaugeOrbit_local8_2_1
#print axioms Paper.Transfer.a4GaugeOrbit_local8_neg1_1
#print axioms Paper.Transfer.a4GaugeOrbit_local8_1_3
#print axioms Paper.Transfer.a4GaugeOrbit_local8_neg1_4
#print axioms Paper.Transfer.a4GaugeOrbit_local8_7_5
#print axioms Paper.Transfer.a4LocalOrbit_pure6
#print axioms Paper.Transfer.a4LocalOrbit_pure8_2_1
#print axioms Paper.Transfer.a4LocalOrbit_pure8_neg1_1
#print axioms Paper.Transfer.a4LocalOrbit_pure8_1_3
#print axioms Paper.Transfer.a4LocalOrbit_pure8_neg1_4
#print axioms Paper.Transfer.a4LocalOrbit_pure8_7_5
#print axioms Paper.Transfer.a4AnalyticOrbit_pure6
#print axioms Paper.Transfer.a4AnalyticOrbit_pure8_2_1
#print axioms Paper.Transfer.a4AnalyticOrbit_pure8_neg1_1
#print axioms Paper.Transfer.a4AnalyticOrbit_pure8_1_3
#print axioms Paper.Transfer.a4AnalyticOrbit_pure8_neg1_4
#print axioms Paper.Transfer.a4AnalyticOrbit_pure8_7_5
#print axioms Paper.Transfer.hhFullKernel6_iff
#print axioms Paper.Transfer.hhFullKernel8_iff
#print axioms Paper.Transfer.hhFullParam_injective
#print axioms Paper.Transfer.hhExtra_unstaggered
#print axioms Paper.Transfer.pure_transfer_conjugate
#print axioms Paper.Transfer.pure_commute_reduce
#print axioms Paper.Transfer.transfer_commute_shift
#print axioms Paper.Transfer.transfer_commute_inverse_shift
#print axioms Paper.Transfer.pure_transfer_entry
#print axioms Paper.Transfer.binaryCommutation

-- Paper.OriginalChecks
#print axioms Paper.OriginalChecks.rsos_raw_fyb
#print axioms Paper.OriginalChecks.rsos_critical_specialization
