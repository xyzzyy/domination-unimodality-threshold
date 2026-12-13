module

public import DominationUnimodality.GridWitness
public meta import DominationUnimodality.GridWitness

/-! Finite cyclic witnesses. Each check evaluates the transfer matrix at
the grid points and at two positive real arguments using integer balls. -/

@[expose] public section

namespace DominationUnimodality.GridBall.Family

theorem originalOrdinarySplit5 :
    (Family.mk 55 15 161 4 true false).Certificate 301895 5 151360 151744 152128 :=
  certify (Family.mk 55 15 161 4 true false)
    ⟨4401, 52, 138, 151360, 151744, 152128⟩ 301895 5
    (by decide) (by decide) (by decide) (by native_decide)

theorem originalOrdinaryBipartite5 :
    (Family.mk 55 15 161 4 true true).Certificate 301901 5 151363 151747 152131 :=
  certify (Family.mk 55 15 161 4 true true)
    ⟨4401, 52, 138, 151363, 151747, 152131⟩ 301901 5
    (by decide) (by decide) (by decide) (by native_decide)

theorem smallerOrdinarySplit5 :
    (Family.mk 42 15 161 4 true false).Certificate 230538 5 115707 115729 116137 :=
  certify (Family.mk 42 15 161 4 true false)
    ⟨3849, 52, 121, 115707, 115729, 116137⟩ 230538 5
    (by decide) (by decide) (by decide) (by native_decide)

end DominationUnimodality.GridBall.Family
