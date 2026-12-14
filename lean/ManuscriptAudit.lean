module

public import Manuscript

/-! The manuscript's CDF proof. All assumptions are exposed below. -/

@[expose] public section

open SpectralEdge
#print Radial.rotational
#print Manuscript.RadialLimit
#print ModelEdge.Weak
#print ModelEdge.Upper
#print ModelEdge.Edge
#check Cavity.edge_criterion
#check Cavity.noncollapse
#check Manuscript.comparison
#check TreeSpace.moments
#check Manuscript.annular_gain
#check Manuscript.support
#check Manuscript.corollary
#print axioms SpectralEdge.Cavity.edge_criterion
#print axioms SpectralEdge.Cavity.noncollapse
#print axioms SpectralEdge.Cavity.compound_poisson_cap
#print axioms SpectralEdge.Cavity.Law.lower_y
#print axioms SpectralEdge.Profile.Along.lower
#print axioms SpectralEdge.Profile.Along.upper
#print axioms SpectralEdge.Profile.Along.endpoints
#print axioms SpectralEdge.Balance.bound
#print axioms SpectralEdge.Profile.impossible
#print axioms SpectralEdge.Profile.uniform_bounds
#print axioms SpectralEdge.Manuscript.comparison
#print axioms SpectralEdge.Manuscript.annular_gain
#print axioms SpectralEdge.Manuscript.support
#print axioms SpectralEdge.Manuscript.corollary
