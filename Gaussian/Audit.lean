import Gaussian.Places
import Gaussian.Local
import Gaussian.Cyclotomic
import Gaussian.Zones
import Gaussian.Positive
import Gaussian.Transfer
import Gaussian.Motion
import Gaussian.Concentration
import Gaussian.Mixed
import Gaussian.Reverse
import Gaussian.Support
import Gaussian.Reconstruction
import Gaussian.Curve
import Gaussian.Closed
import Gaussian.Inertia
import Gaussian.Pole
import Gaussian.Main
import Gaussian.Density
import Gaussian.Character
import Gaussian.Simultaneous
import Gaussian.Generator
import Gaussian.Schur
import Gaussian.Split
import Gaussian.Quadratic
import Gaussian.Pair
import Gaussian.Projection
import Gaussian.Generation
import Gaussian.Calibration
import Gaussian.Base
import Gaussian.Relabel
import Gaussian.Ambiguity
import Gaussian.Profiles

#print axioms ReturnComparison.Gaussian.two_infinite
#print axioms ReturnComparison.Gaussian.finite_lt_one
#print axioms ReturnComparison.Gaussian.nontrivial
#print axioms ReturnComparison.Gaussian.same_prime
#print axioms ReturnComparison.Gaussian.fixed_abs
#print axioms ReturnComparison.Gaussian.fixed_unique
#print axioms ReturnComparison.Gaussian.decomposition_disjoint
#print axioms ReturnComparison.Gaussian.levels_separate
#print axioms ReturnComparison.Gaussian.frob_zpow_fixed
#print axioms ReturnComparison.Gaussian.inertia_conj
#print axioms ReturnComparison.Gaussian.mem_local
#print axioms ReturnComparison.Gaussian.local_inertia
#print axioms ReturnComparison.Gaussian.local_first
#print axioms ReturnComparison.Gaussian.local_fixed
#print axioms ReturnComparison.Gaussian.residue_factor
#print axioms ReturnComparison.Gaussian.character_open
#print axioms ReturnComparison.Gaussian.frob_character
#print axioms ReturnComparison.Gaussian.slice_character
#print axioms ReturnComparison.Gaussian.observation
#print axioms ReturnComparison.Gaussian.positive_ne_one
#print axioms ReturnComparison.Gaussian.local_clocks
#print axioms ReturnComparison.Gaussian.local_conjugators
#print axioms ReturnComparison.Gaussian.return_criterion
#print axioms ReturnComparison.Gaussian.group_of_first
#print axioms ReturnComparison.Gaussian.orbit_comparison
#print axioms ReturnComparison.Gaussian.mark_prime
#print axioms ReturnComparison.Gaussian.mark_measurable
#print axioms ReturnComparison.Gaussian.places_reindex
#print axioms ReturnComparison.Gaussian.ae_mark
#print axioms ReturnComparison.Gaussian.mark_distribution
#print axioms ReturnComparison.Gaussian.mark_curve
#print axioms ReturnComparison.Gaussian.power_residue
#print axioms ReturnComparison.Gaussian.conjugate_power
#print axioms ReturnComparison.Gaussian.prime_power_witness
#print axioms ReturnComparison.Gaussian.ramified_positive
#print axioms ReturnComparison.Gaussian.transfer_hit
#print axioms ReturnComparison.Gaussian.from_setting
#print axioms ReturnComparison.Gaussian.motion_continuous
#print axioms ReturnComparison.Gaussian.motion_surjective
#print axioms ReturnComparison.Gaussian.quotient_motion
#print axioms ReturnComparison.Gaussian.compact_times
#print axioms ReturnComparison.Gaussian.read_place
#print axioms ReturnComparison.Gaussian.concentration
#print axioms ReturnComparison.Gaussian.at_place_eq
#print axioms ReturnComparison.Gaussian.lift_root
#print axioms ReturnComparison.Gaussian.common_power
#print axioms ReturnComparison.Gaussian.red_power
#print axioms ReturnComparison.Gaussian.red_binary
#print axioms ReturnComparison.Gaussian.exponent_good
#print axioms ReturnComparison.Gaussian.red_unit
#print axioms ReturnComparison.Gaussian.red_not_one
#print axioms ReturnComparison.Gaussian.fix_unity
#print axioms ReturnComparison.Gaussian.radical_action
#print axioms ReturnComparison.Gaussian.double_conflict
#print axioms ReturnComparison.Gaussian.low_value
#print axioms ReturnComparison.Gaussian.high_value
#print axioms ReturnComparison.Gaussian.not_mixed
#print axioms ReturnComparison.Gaussian.same_frob_place
#print axioms ReturnComparison.Gaussian.local_of_residue
#print axioms ReturnComparison.Gaussian.local_conj
#print axioms ReturnComparison.Gaussian.somewhere_iff
#print axioms ReturnComparison.Gaussian.iterate_residue
#print axioms ReturnComparison.Gaussian.prime_power_lift
#print axioms ReturnComparison.Gaussian.all_residues_compact
#print axioms ReturnComparison.Gaussian.positive_to_hit
#print axioms ReturnComparison.Gaussian.fixed_continuous
#print axioms ReturnComparison.Gaussian.support_hit
#print axioms ReturnComparison.Gaussian.support_clock
#print axioms ReturnComparison.Gaussian.support_somewhere
#print axioms ReturnComparison.Gaussian.realizes_unique
#print axioms ReturnComparison.Gaussian.first_of_realizes
#print axioms ReturnComparison.Gaussian.select_from_positive
#print axioms ReturnComparison.Gaussian.realizes_of_first
#print axioms ReturnComparison.Gaussian.unique_at_support
#print axioms ReturnComparison.Gaussian.stabilizer_support
#print axioms ReturnComparison.Gaussian.law_eq
#print axioms ReturnComparison.Gaussian.law_length
#print axioms ReturnComparison.Gaussian.unique_place_ae
#print axioms ReturnComparison.Gaussian.stable_iff
#print axioms ReturnComparison.Gaussian.lift_closed
#print axioms ReturnComparison.Gaussian.lift_field
#print axioms ReturnComparison.Gaussian.lift_galois
#print axioms ReturnComparison.Gaussian.realized_residue
#print axioms ReturnComparison.Gaussian.inter_lifts
#print axioms ReturnComparison.Gaussian.whole_orbit
#print axioms ReturnComparison.Gaussian.inertia_image
#print axioms ReturnComparison.Gaussian.cyclotomic_image
#print axioms ReturnComparison.Gaussian.inertia_nontrivial
#print axioms ReturnComparison.Gaussian.antichain
#print axioms ReturnComparison.Gaussian.local_compact
#print axioms ReturnComparison.Gaussian.conj_inertia
#print axioms ReturnComparison.Gaussian.conjugate_all
#print axioms ReturnComparison.Gaussian.natural_move_classification
#print axioms ReturnComparison.Gaussian.natural_rigidity
#print axioms ReturnComparison.Gaussian.common_mark
#print axioms ReturnComparison.Gaussian.pole_order
#print axioms ReturnComparison.Gaussian.pole_mean
#print axioms ReturnComparison.Gaussian.average_fixed
#print axioms ReturnComparison.Gaussian.open_supergroup
#print axioms ReturnComparison.Gaussian.setting_onto
#print axioms ReturnComparison.Gaussian.matches_onto
#print axioms ReturnComparison.Gaussian.gaussian_return
#print axioms ReturnComparison.Gaussian.zone_criterion
#print axioms ReturnComparison.Gaussian.compare_at_prime
#print axioms ReturnComparison.Gaussian.crossing_mean
#print axioms ReturnComparison.Gaussian.crossing_characters
#print axioms ReturnComparison.Gaussian.same_character
#print axioms ReturnComparison.Gaussian.move_open
#print axioms ReturnComparison.Gaussian.move_fixed
#print axioms ReturnComparison.Gaussian.transfer_moves
#print axioms ReturnComparison.Gaussian.moves_conj
#print axioms ReturnComparison.Gaussian.moves_mul
#print axioms ReturnComparison.Gaussian.mul_moves
#print axioms ReturnComparison.Gaussian.align_test
#print axioms ReturnComparison.Gaussian.simultaneous_level
#print axioms ReturnComparison.Gaussian.simultaneous
#print axioms ReturnComparison.Gaussian.simultaneous_unique
#print axioms ReturnComparison.Gaussian.generator_fix
#print axioms ReturnComparison.Gaussian.level_generator
#print axioms ReturnComparison.Gaussian.integral_orbit_finite
#print axioms ReturnComparison.Gaussian.difference_multiple
#print axioms ReturnComparison.Gaussian.norm_integer
#print axioms ReturnComparison.Gaussian.norm_not_unit
#print axioms ReturnComparison.Gaussian.find_prime
#print axioms ReturnComparison.Gaussian.affine_smul
#print axioms ReturnComparison.Gaussian.int_divides_mem
#print axioms ReturnComparison.Gaussian.split_away
#print axioms ReturnComparison.Gaussian.split_fixes
#print axioms ReturnComparison.Gaussian.red_char
#print axioms ReturnComparison.Gaussian.nonsquare_test
#print axioms ReturnComparison.Gaussian.square_residue
#print axioms ReturnComparison.Gaussian.square_moved
#print axioms ReturnComparison.Gaussian.square_fixed
#print axioms ReturnComparison.Gaussian.selector_smul
#print axioms ReturnComparison.Gaussian.selector_fixed
#print axioms ReturnComparison.Gaussian.selector_zero
#print axioms ReturnComparison.Gaussian.selector_value
#print axioms ReturnComparison.Gaussian.selector_off
#print axioms ReturnComparison.Gaussian.one_test
#print axioms ReturnComparison.Gaussian.two_tests
#print axioms ReturnComparison.Gaussian.conjugator_of_fixed
#print axioms ReturnComparison.Gaussian.conjugator_of_large
#print axioms ReturnComparison.Gaussian.projection_unique
#print axioms ReturnComparison.Gaussian.conjugate_matches
#print axioms ReturnComparison.Gaussian.projection_iff
#print axioms ReturnComparison.Gaussian.place_alignment
#print axioms ReturnComparison.Gaussian.projection_and_places
#print axioms ReturnComparison.Gaussian.large_frobenius_generate
#print axioms ReturnComparison.Gaussian.all_marks
#print axioms ReturnComparison.Gaussian.loc_lifts
#print axioms ReturnComparison.Gaussian.central_at
#print axioms ReturnComparison.Gaussian.weak_projection_unique
#print axioms ReturnComparison.Gaussian.tied_residue
#print axioms ReturnComparison.Gaussian.tied_common
#print axioms ReturnComparison.Gaussian.tied_unique
#print axioms ReturnComparison.Gaussian.base_return
#print axioms ReturnComparison.Gaussian.base_criterion
#print axioms ReturnComparison.Gaussian.exact_mark
#print axioms ReturnComparison.Gaussian.relabel_simple
#print axioms ReturnComparison.Gaussian.relabel_integral
#print axioms ReturnComparison.Gaussian.relabel_primes
#print axioms ReturnComparison.Gaussian.relabel_selects
#print axioms ReturnComparison.Gaussian.relabel_mark
#print axioms ReturnComparison.Gaussian.relabel_tied
#print axioms ReturnComparison.Gaussian.another_place
#print axioms ReturnComparison.Gaussian.no_fixed_marks
#print axioms ReturnComparison.Gaussian.stable_relabel
#print axioms ReturnComparison.Gaussian.exact_tied
#print axioms ReturnComparison.Gaussian.weak_insufficient
#print axioms ReturnComparison.Gaussian.projectBy_mul
#print axioms ReturnComparison.Gaussian.stable_profile
#print axioms ReturnComparison.Gaussian.simultaneous_marks
