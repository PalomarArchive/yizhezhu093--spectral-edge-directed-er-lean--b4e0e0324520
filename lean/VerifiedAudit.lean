module

public import Verified

/-!
# Check the statements as well as their axiom dependencies

Only this file should be needed to inspect the main conclusions. Auxiliary
conditional lemmas and their precise hypotheses remain in ProgressAudit
and ManuscriptAudit. The set of assumptions printed by #print axioms does
not include explicit arguments, so both checks are necessary.
-/

@[expose] public section

open SpectralEdge

#print Bernoulli.law
#print Bernoulli.prob
#print Bernoulli.matrix
#print ModelEdge.eig
#print ModelEdge.radius
#print ModelEdge.StrongTests
#print ModelEdge.Weak
#print ModelEdge.Edge
#print Radial.supported
#print Radial.rotational
#print Manuscript.RadialLimit
#print ModelMoment.SmallLog
#print Bottom.window

#check Initialization.ready
#print axioms Initialization.ready

#check Unique.regular
#print axioms Unique.regular

#check Spread.plan_spread
#print axioms Spread.plan_spread

#check Plant.Plan.terminal
#print axioms Plant.Plan.terminal

#check Plant.Plan.endpoint
#print axioms Plant.Plan.endpoint

#check Plant.heavy_window
#print axioms Plant.heavy_window

#check Plant.small_log
#print axioms Plant.small_log

#check Verified.limiting_measure
#print axioms Verified.limiting_measure

#check Verified.unique_limit
#print axioms Verified.unique_limit

#check Verified.theorem_one
#print axioms Verified.theorem_one

#check Verified.criterion
#print axioms Verified.criterion

#check Manuscript.noncollapse
#print axioms Manuscript.noncollapse

#check Verified.results
#print axioms Verified.results

#check Verified.spectral_edge
#print axioms Verified.spectral_edge
