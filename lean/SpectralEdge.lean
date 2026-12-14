module

public import FiniteObserve
public import LocalGreen
public import Resolvent

/-!
# The spectral edge of sparse directed Erdős–Rényi graphs

The primary checked tree result is TreeSpace.growth. The proof builds the
tree, limits of the messages, and both sides of the comparison from scratch.
No small moment, transport, compactness or optimality assumption is used.

LocalRadial.matrix_conclusions connects it to the actual Bernoulli model,
conditional on the explicitly displayed matrix inputs. This is not a claim
that every step of the manuscript is already verified.
-/

@[expose] public section

open SpectralEdge

#check TreeSpace.moments
#check TreeSpace.growth
#check TreeSpace.disk
#check MeanGreen.conclusions
#check MeanGreen.all_rays
#check CouplingLimit.from_finite
#print ModelEdge.Weak
#print ModelEdge.Upper
#print Regularized.ShiftInputs
#print MeanGreen.TraceLimit
#print MeanGreen.PositiveTrace
#print LogLimit.WeakShift
#print ModelMoment.SmallLog

#print axioms SpectralEdge.Bernoulli.independent_entries
#print axioms SpectralEdge.Bernoulli.zeroRows_concentration
#print axioms SpectralEdge.ModelEdge.average_roots
#print axioms SpectralEdge.ModelEdge.zero_atom
#print axioms SpectralEdge.ModelEdge.edge
#print axioms SpectralEdge.Resolvent.root_inverse
#print axioms SpectralEdge.Resolvent.occupancy
#print axioms SpectralEdge.Jacobi.radial_derivative
#print axioms SpectralEdge.Hermitization.potential
#print axioms SpectralEdge.ModelMoment.second_moment_bound
#print axioms SpectralEdge.LogLimit.potential_limit
#print axioms SpectralEdge.LogKernel.identify_ae
#print axioms SpectralEdge.Regularized.potential_ae
#print axioms SpectralEdge.TreeSpace.branch_independent
#print axioms SpectralEdge.TreeSpace.count_mean
#print axioms SpectralEdge.TreeSpace.good_ae
#print axioms SpectralEdge.TreeSpace.iter_cauchy
#print axioms SpectralEdge.TreeSpace.limit_eq
#print axioms SpectralEdge.TreeSpace.recursion
#print axioms SpectralEdge.TreeSpace.coupled
#print axioms SpectralEdge.TreeSpace.pair_mean
#print axioms SpectralEdge.LocalCompare.three_gaps
#print axioms SpectralEdge.LocalCompare.bound
#print axioms SpectralEdge.JointCampbell.integral
#print axioms SpectralEdge.Joint.Data.pair_zero
#print axioms SpectralEdge.Joint.Data.ordinary_zero
#print axioms SpectralEdge.Joint.Data.gain
#print axioms SpectralEdge.Paper.small_positive_moment
#print axioms SpectralEdge.TreeSpace.moments
#print axioms SpectralEdge.TreeSpace.strict_mono
#print axioms SpectralEdge.TreeSpace.growth
#print axioms SpectralEdge.TreeSpace.disk
#print axioms SpectralEdge.Hole.affine
#print axioms SpectralEdge.LocalRadial.closed_disk
#print axioms SpectralEdge.LocalRadial.matrix_conclusions
#print axioms SpectralEdge.MeanGreen.conclusions
#print axioms SpectralEdge.MeanGreen.tree_derivative
#print axioms SpectralEdge.MeanGreen.matrix_potential
#print axioms SpectralEdge.MeanGreen.at_origin
#print axioms SpectralEdge.MeanGreen.all_rays
#print axioms SpectralEdge.BlockGreen.radial_lipschitz
#print axioms SpectralEdge.MeanGreen.deriv
#print axioms SpectralEdge.PotentialMean.matrix_limit
#print axioms SpectralEdge.ProfileLimit.transfer
#print axioms SpectralEdge.CouplingLimit.paired_trace
#print axioms SpectralEdge.CouplingLimit.from_finite
#print axioms SpectralEdge.LocalGreen.layers
#print axioms SpectralEdge.LocalGreen.weighted
