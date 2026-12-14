module

public import PatternCount

/-! Separate fixed-neighborhood counting check; these steps do not
themselves establish the random graph to tree coupling. -/

@[expose] public section

open SpectralEdge
#check Pattern.Tests.corrected_limit
#print axioms SpectralEdge.Pattern.probability
#print axioms SpectralEdge.Pattern.label_count
#print axioms SpectralEdge.Pattern.clipped_factor_limit
#print axioms SpectralEdge.Pattern.Tests.expectation
#print axioms SpectralEdge.Pattern.Tests.corrected_limit
