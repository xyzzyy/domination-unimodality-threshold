module

public import DominationUnimodality.GridWitness
public meta import DominationUnimodality.GridWitness

/-! Finite cyclic witnesses. Each check evaluates the transfer matrix at
the grid points and at two positive real arguments using integer balls. -/

@[expose] public section

namespace DominationUnimodality.GridBall.Family

theorem smallerOrdinarySplit3 :
    (Family.mk 69 22 53 2 true false).Certificate 169740 3 85733 85776 86042 :=
  certify (Family.mk 69 22 53 2 true false)
    ⟨3297, 50, 103, 85733, 85776, 86042⟩ 169740 3
    (by decide) (by decide) (by decide) (by native_decide)

end DominationUnimodality.GridBall.Family
