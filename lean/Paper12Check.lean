module

public import P12F.Density
public import P12X.Loss
public import P12S.Active
public import P12Joint
public import P12JointSharp

/- Statements of the selected declarations, followed by their axiom reports. -/
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.proofs true
#check P12F.bit_nonneg
#check P12F.bit_unit
#check P12F.canonical_nonneg
#check P12F.complete_tuple
#check P12F.contribution_row
#check P12F.correction
#check P12F.count_eq
#check P12F.density_eq
#check P12F.density_le
#check P12F.density_nonneg
#check P12F.disjoint_sum
#check P12F.edge_comm
#check P12F.edge_sum
#check P12F.every
#check P12F.fiber_sum
#check P12F.finite_five
#check P12F.five_integer
#check P12F.five_loss
#check P12F.five_tight
#check P12F.fixed_ab
#check P12F.induced_edge
#check P12F.instantiate
#check P12F.lost_card
#check P12F.mean_P
#check P12F.mean_add
#check P12F.mean_const
#check P12F.mean_edge
#check P12F.mean_five
#check P12F.mean_j
#check P12F.mean_mono
#check P12F.mean_pair
#check P12F.mean_scale
#check P12F.mean_sub
#check P12F.mem_pairs
#check P12F.mem_samples
#check P12F.noncut_eq
#check P12F.ordered_row
#check P12F.pair_count
#check P12F.pair_identity
#check P12F.pair_lower
#check P12F.pair_mean
#check P12F.pairs_card
#check P12F.pairs_pos
#check P12F.path_iff
#check P12F.pen_one_iff
#check P12F.pen_zero_iff
#check P12F.reindex_samples
#check P12F.represents
#check P12F.rest_size
#check P12F.row_induced
#check P12F.row_lower
#check P12F.row_mean
#check P12F.safe_subset
#check P12F.safe_sum
#check P12F.samples_pos
#check P12F.send_first
#check P12F.send_fixes
#check P12F.send_second
#check P12F.sound
#check P12F.stability
#check P12F.sum_ab
#check P12F.swap_sum
#check P12F.swapped_cd
#check P12F.switched_product
#check P12F.tight_iff
#check P12F.verified
#check P12S.a_later
#check P12S.a_positive
#check P12S.active
#check P12S.active_test_bound
#check P12S.actual_loss
#check P12S.at_least_linear
#check P12S.at_least_two
#check P12S.average_edges
#check P12S.avg_add
#check P12S.avg_const
#check P12S.avg_count
#check P12S.avg_disjoint
#check P12S.avg_div
#check P12S.avg_edge
#check P12S.avg_le
#check P12S.avg_mul
#check P12S.avg_prod
#check P12S.avg_right
#check P12S.avg_sub
#check P12S.avg_sum
#check P12S.avg_two
#check P12S.avg_wedge
#check P12S.bend_increasing
#check P12S.bend_nonneg
#check P12S.bend_step
#check P12S.bent_power
#check P12S.bernoulli
#check P12S.bound_h
#check P12S.bound_x
#check P12S.bounded_pairs
#check P12S.combine_loss
#check P12S.compare_power
#check P12S.compare_sides
#check P12S.cost_four
#check P12S.cost_four_local
#check P12S.cost_later
#check P12S.cost_later_local
#check P12S.cost_le
#check P12S.cost_upper
#check P12S.count_delete
#check P12S.count_delete_two
#check P12S.count_gap
#check P12S.count_nonneg
#check P12S.cut_lower
#check P12S.deg_le
#check P12S.deg_nonneg
#check P12S.denom
#check P12S.edge_nonneg
#check P12S.edge_sq
#check P12S.edge_sym
#check P12S.edge_zero_one
#check P12S.edit_pos
#check P12S.envelope_nonneg
#check P12S.exists_stop
#check P12S.expand_weight
#check P12S.factor
#check P12S.factor_gain
#check P12S.falls
#check P12S.feasible
#check P12S.frame_star
#check P12S.g_after
#check P12S.g_before
#check P12S.g_later
#check P12S.g_lower
#check P12S.g_pos
#check P12S.g_positive
#check P12S.g_step
#check P12S.high_average
#check P12S.high_pos
#check P12S.high_ratio
#check P12S.keep_cases
#check P12S.keep_terms
#check P12S.large_size
#check P12S.leaves_edges
#check P12S.line_power
#check P12S.linear_loss
#check P12S.local_gap
#check P12S.loss_nonneg
#check P12S.low_degree
#check P12S.low_mass
#check P12S.low_nonneg
#check P12S.low_pos
#check P12S.low_power
#check P12S.lower_bound
#check P12S.marked
#check P12S.marked_pair
#check P12S.marked_row
#check P12S.mass_erase
#check P12S.maximizing
#check P12S.missing_degree
#check P12S.missing_star
#check P12S.mixed
#check P12S.near_star
#check P12S.p16
#check P12S.pairs_nonneg
#check P12S.pairs_sym
#check P12S.pin_at
#check P12S.pin_ne
#check P12S.pinned_frame
#check P12S.positions_two
#check P12S.power_big
#check P12S.previous
#check P12S.pure_high
#check P12S.pure_low
#check P12S.quadratic_loss
#check P12S.ratio_four
#check P12S.ratio_later
#check P12S.ratio_upper
#check P12S.raw_second
#check P12S.rise
#check P12S.row_delete
#check P12S.scale_gain
#check P12S.scale_one
#check P12S.second_moment
#check P12S.sign_bound
#check P12S.sign_cut_bound
#check P12S.signature_count
#check P12S.split_coord
#check P12S.star
#check P12S.star_average
#check P12S.star_charge
#check P12S.star_five
#check P12S.star_value
#check P12S.step_pos
#check P12S.stops
#check P12S.tangent
#check P12S.tangent_cut
#check P12S.test_eq
#check P12S.test_region
#check P12S.tests_card
#check P12S.thin
#check P12S.wedges_bound
#check P12S.whole
#check P12S.whole_degree
#check P12S.whole_pairs
#check P12S.wt_pin
#check P12X.Dense.U_fraction
#check P12X.Dense.bin_eq
#check P12X.Dense.den_pos
#check P12X.Dense.finite_check
#check P12X.Dense.finite_estimate
#check P12X.Dense.rows
#check P12X.Dense.tail_estimate
#check P12X.Four.count_eq
#check P12X.Four.edge_comm
#check P12X.Four.every
#check P12X.Four.four_integer
#check P12X.Four.four_loss
#check P12X.Four.instantiate
#check P12X.Four.path_iff
#check P12X.Four.represents
#check P12X.Four.sound
#check P12X.Four.stability
#check P12X.Four.verified
#check P12Joint.Rule.same_history
#check P12Joint.Rule.unique_on_match
#check P12Joint.shared_mass
#check P12Joint.completion_bound
#check P12Joint.sign_bound
#check P12Joint.phase_bound
#check P12Joint.free_coordinates
#check P12Joint.twist_apply
#check P12Joint.twist_injective
#check P12Joint.twist_matches
#check P12Joint.phase_den
#check P12Joint.phase_unit
#check P12Joint.phase_injective
#check P12Joint.Design.replies
#check P12Joint.Design.covers.matched
#check P12Joint.zero_observations_real
#check P12Joint.zero_observations_complex
#check P12Joint.weight_nonneg
#check P12Joint.lottery_singleton
#check P12Joint.lottery_probability
#check P12Joint.batch_success
#check P12Joint.batch_zero_mass
#check P12Joint.batch_coverage
#check P12Joint.missing_pair
#check P12Joint.partition_completion
#check P12Joint.anchor_span
#check P12Joint.anchor_relation
#check P12Joint.signCode_injective
#check P12Joint.signGuess_correct
#check P12Joint.sharp_real
#check P12Joint.sharp_complex

#print axioms P12F.bit_nonneg
#print axioms P12F.bit_unit
#print axioms P12F.canonical_nonneg
#print axioms P12F.complete_tuple
#print axioms P12F.contribution_row
#print axioms P12F.correction
#print axioms P12F.count_eq
#print axioms P12F.density_eq
#print axioms P12F.density_le
#print axioms P12F.density_nonneg
#print axioms P12F.disjoint_sum
#print axioms P12F.edge_comm
#print axioms P12F.edge_sum
#print axioms P12F.every
#print axioms P12F.fiber_sum
#print axioms P12F.finite_five
#print axioms P12F.five_integer
#print axioms P12F.five_loss
#print axioms P12F.five_tight
#print axioms P12F.fixed_ab
#print axioms P12F.induced_edge
#print axioms P12F.instantiate
#print axioms P12F.lost_card
#print axioms P12F.mean_P
#print axioms P12F.mean_add
#print axioms P12F.mean_const
#print axioms P12F.mean_edge
#print axioms P12F.mean_five
#print axioms P12F.mean_j
#print axioms P12F.mean_mono
#print axioms P12F.mean_pair
#print axioms P12F.mean_scale
#print axioms P12F.mean_sub
#print axioms P12F.mem_pairs
#print axioms P12F.mem_samples
#print axioms P12F.noncut_eq
#print axioms P12F.ordered_row
#print axioms P12F.pair_count
#print axioms P12F.pair_identity
#print axioms P12F.pair_lower
#print axioms P12F.pair_mean
#print axioms P12F.pairs_card
#print axioms P12F.pairs_pos
#print axioms P12F.path_iff
#print axioms P12F.pen_one_iff
#print axioms P12F.pen_zero_iff
#print axioms P12F.reindex_samples
#print axioms P12F.represents
#print axioms P12F.rest_size
#print axioms P12F.row_induced
#print axioms P12F.row_lower
#print axioms P12F.row_mean
#print axioms P12F.safe_subset
#print axioms P12F.safe_sum
#print axioms P12F.samples_pos
#print axioms P12F.send_first
#print axioms P12F.send_fixes
#print axioms P12F.send_second
#print axioms P12F.sound
#print axioms P12F.stability
#print axioms P12F.sum_ab
#print axioms P12F.swap_sum
#print axioms P12F.swapped_cd
#print axioms P12F.switched_product
#print axioms P12F.tight_iff
#print axioms P12F.verified
#print axioms P12S.a_later
#print axioms P12S.a_positive
#print axioms P12S.active
#print axioms P12S.active_test_bound
#print axioms P12S.actual_loss
#print axioms P12S.at_least_linear
#print axioms P12S.at_least_two
#print axioms P12S.average_edges
#print axioms P12S.avg_add
#print axioms P12S.avg_const
#print axioms P12S.avg_count
#print axioms P12S.avg_disjoint
#print axioms P12S.avg_div
#print axioms P12S.avg_edge
#print axioms P12S.avg_le
#print axioms P12S.avg_mul
#print axioms P12S.avg_prod
#print axioms P12S.avg_right
#print axioms P12S.avg_sub
#print axioms P12S.avg_sum
#print axioms P12S.avg_two
#print axioms P12S.avg_wedge
#print axioms P12S.bend_increasing
#print axioms P12S.bend_nonneg
#print axioms P12S.bend_step
#print axioms P12S.bent_power
#print axioms P12S.bernoulli
#print axioms P12S.bound_h
#print axioms P12S.bound_x
#print axioms P12S.bounded_pairs
#print axioms P12S.combine_loss
#print axioms P12S.compare_power
#print axioms P12S.compare_sides
#print axioms P12S.cost_four
#print axioms P12S.cost_four_local
#print axioms P12S.cost_later
#print axioms P12S.cost_later_local
#print axioms P12S.cost_le
#print axioms P12S.cost_upper
#print axioms P12S.count_delete
#print axioms P12S.count_delete_two
#print axioms P12S.count_gap
#print axioms P12S.count_nonneg
#print axioms P12S.cut_lower
#print axioms P12S.deg_le
#print axioms P12S.deg_nonneg
#print axioms P12S.denom
#print axioms P12S.edge_nonneg
#print axioms P12S.edge_sq
#print axioms P12S.edge_sym
#print axioms P12S.edge_zero_one
#print axioms P12S.edit_pos
#print axioms P12S.envelope_nonneg
#print axioms P12S.exists_stop
#print axioms P12S.expand_weight
#print axioms P12S.factor
#print axioms P12S.factor_gain
#print axioms P12S.falls
#print axioms P12S.feasible
#print axioms P12S.frame_star
#print axioms P12S.g_after
#print axioms P12S.g_before
#print axioms P12S.g_later
#print axioms P12S.g_lower
#print axioms P12S.g_pos
#print axioms P12S.g_positive
#print axioms P12S.g_step
#print axioms P12S.high_average
#print axioms P12S.high_pos
#print axioms P12S.high_ratio
#print axioms P12S.keep_cases
#print axioms P12S.keep_terms
#print axioms P12S.large_size
#print axioms P12S.leaves_edges
#print axioms P12S.line_power
#print axioms P12S.linear_loss
#print axioms P12S.local_gap
#print axioms P12S.loss_nonneg
#print axioms P12S.low_degree
#print axioms P12S.low_mass
#print axioms P12S.low_nonneg
#print axioms P12S.low_pos
#print axioms P12S.low_power
#print axioms P12S.lower_bound
#print axioms P12S.marked
#print axioms P12S.marked_pair
#print axioms P12S.marked_row
#print axioms P12S.mass_erase
#print axioms P12S.maximizing
#print axioms P12S.missing_degree
#print axioms P12S.missing_star
#print axioms P12S.mixed
#print axioms P12S.near_star
#print axioms P12S.p16
#print axioms P12S.pairs_nonneg
#print axioms P12S.pairs_sym
#print axioms P12S.pin_at
#print axioms P12S.pin_ne
#print axioms P12S.pinned_frame
#print axioms P12S.positions_two
#print axioms P12S.power_big
#print axioms P12S.previous
#print axioms P12S.pure_high
#print axioms P12S.pure_low
#print axioms P12S.quadratic_loss
#print axioms P12S.ratio_four
#print axioms P12S.ratio_later
#print axioms P12S.ratio_upper
#print axioms P12S.raw_second
#print axioms P12S.rise
#print axioms P12S.row_delete
#print axioms P12S.scale_gain
#print axioms P12S.scale_one
#print axioms P12S.second_moment
#print axioms P12S.sign_bound
#print axioms P12S.sign_cut_bound
#print axioms P12S.signature_count
#print axioms P12S.split_coord
#print axioms P12S.star
#print axioms P12S.star_average
#print axioms P12S.star_charge
#print axioms P12S.star_five
#print axioms P12S.star_value
#print axioms P12S.step_pos
#print axioms P12S.stops
#print axioms P12S.tangent
#print axioms P12S.tangent_cut
#print axioms P12S.test_eq
#print axioms P12S.test_region
#print axioms P12S.tests_card
#print axioms P12S.thin
#print axioms P12S.wedges_bound
#print axioms P12S.whole
#print axioms P12S.whole_degree
#print axioms P12S.whole_pairs
#print axioms P12S.wt_pin
#print axioms P12X.Dense.U_fraction
#print axioms P12X.Dense.bin_eq
#print axioms P12X.Dense.den_pos
#print axioms P12X.Dense.finite_check
#print axioms P12X.Dense.finite_estimate
#print axioms P12X.Dense.rows
#print axioms P12X.Dense.tail_estimate
#print axioms P12X.Four.count_eq
#print axioms P12X.Four.edge_comm
#print axioms P12X.Four.every
#print axioms P12X.Four.four_integer
#print axioms P12X.Four.four_loss
#print axioms P12X.Four.instantiate
#print axioms P12X.Four.path_iff
#print axioms P12X.Four.represents
#print axioms P12X.Four.sound
#print axioms P12X.Four.stability
#print axioms P12X.Four.verified
#print axioms P12Joint.Rule.same_history
#print axioms P12Joint.Rule.unique_on_match
#print axioms P12Joint.shared_mass
#print axioms P12Joint.completion_bound
#print axioms P12Joint.sign_bound
#print axioms P12Joint.phase_bound
#print axioms P12Joint.free_coordinates
#print axioms P12Joint.twist_apply
#print axioms P12Joint.twist_injective
#print axioms P12Joint.twist_matches
#print axioms P12Joint.phase_den
#print axioms P12Joint.phase_unit
#print axioms P12Joint.phase_injective
#print axioms P12Joint.Design.replies
#print axioms P12Joint.Design.covers.matched
#print axioms P12Joint.zero_observations_real
#print axioms P12Joint.zero_observations_complex
#print axioms P12Joint.weight_nonneg
#print axioms P12Joint.lottery_singleton
#print axioms P12Joint.lottery_probability
#print axioms P12Joint.batch_success
#print axioms P12Joint.batch_zero_mass
#print axioms P12Joint.batch_coverage
#print axioms P12Joint.missing_pair
#print axioms P12Joint.partition_completion
#print axioms P12Joint.anchor_span
#print axioms P12Joint.anchor_relation
#print axioms P12Joint.signCode_injective
#print axioms P12Joint.signGuess_correct
#print axioms P12Joint.sharp_real
#print axioms P12Joint.sharp_complex
