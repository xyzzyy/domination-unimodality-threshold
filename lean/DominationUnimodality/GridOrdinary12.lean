module

public import DominationUnimodality.GridWitness
public meta import DominationUnimodality.GridWitness

/-! Finite cyclic witnesses. Each check evaluates the transfer matrix at
the grid points and at two positive real arguments using integer balls. -/

@[expose] public section

namespace DominationUnimodality.GridBall.Family

theorem originalOrdinarySplit12 :
    (Family.mk 413 23 32642 11 true false).Certificate 768434821 12 384222160 384237896 384253632 :=
  certify (Family.mk 413 23 32642 11 true false)
    ⟨221769, 54, 6931, 384222160, 384237896, 384253632⟩ 768434821 12
    (by decide) (by decide) (by decide) (by native_decide)

theorem originalOrdinaryBipartite12 :
    (Family.mk 413 23 32642 11 true true).Certificate 768434834 12 384222167 384237903 384253639 :=
  certify (Family.mk 413 23 32642 11 true true)
    ⟨221769, 54, 6931, 384222167, 384237903, 384253639⟩ 768434834 12
    (by decide) (by decide) (by decide) (by native_decide)

theorem smallerOrdinarySplit12 :
    (Family.mk 375 21 29804 11 true false).Certificate 592362375 12 296190643 296201980 296202343 :=
  certify (Family.mk 375 21 29804 11 true false)
    ⟨194713, 54, 6085, 296190643, 296201980, 296202343⟩ 592362375 12
    (by decide) (by decide) (by decide) (by native_decide)

end DominationUnimodality.GridBall.Family
