module

public import MainResults
public import Reciprocal

/-! Inspection commands only. The hypotheses below are part of the
statements, not names that appear in the output of #print axioms. -/

@[expose] public section

open SpectralEdge

#print ModelEdge.Weak
#print ModelEdge.Upper
#print ModelEdge.Edge
#print ModelMoment.SmallLog
#print Bottom.window

#check Reciprocal.limit_recursion
#print axioms Reciprocal.limit_recursion

#check Reciprocal.masses
#print axioms Reciprocal.masses

#check Neighborhood.trace_limit
#print axioms Neighborhood.trace_limit

#check Envelope.deviation_bound
#print axioms Envelope.deviation_bound

#check TraceLimit.bounded
#print axioms TraceLimit.bounded

#check ModelEdge.actual_upper
#print axioms ModelEdge.actual_upper

#check LogKernel.unique
#print axioms LogKernel.unique

#check ESD.exists_weak
#print axioms ESD.exists_weak

#check ESD.theorem_one
#print axioms ESD.theorem_one

#check ESD.spectral_edge
#print axioms ESD.spectral_edge

#check Bottom.small
#print axioms Bottom.small

#check ESD.from_window
#print axioms ESD.from_window
