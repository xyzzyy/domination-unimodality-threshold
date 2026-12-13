module

public import DominationUnimodality.GridWitness
public meta import DominationUnimodality.GridWitness

/-! Finite cyclic witnesses. Each check evaluates the transfer matrix at
the grid points and at two positive real arguments using integer balls. -/

@[expose] public section

namespace DominationUnimodality.GridBall.Family

theorem originalOrdinarySplit10 :
    (Family.mk 170 20 7091 9 true false).Certificate 59071430 10 29537415 29541873 29546331 :=
  certify (Family.mk 170 20 7091 9 true false)
    ⟨61489, 54, 1922, 29537415, 29541873, 29546331⟩ 59071430 10
    (by decide) (by decide) (by decide) (by native_decide)

theorem originalOrdinaryBipartite10 :
    (Family.mk 170 20 7091 9 true true).Certificate 59071441 10 29537421 29541879 29546337 :=
  certify (Family.mk 170 20 7091 9 true true)
    ⟨61489, 54, 1922, 29537421, 29541879, 29546337⟩ 59071441 10
    (by decide) (by decide) (by decide) (by native_decide)

theorem smallerOrdinarySplit10 :
    (Family.mk 138 18 6382 9 true false).Certificate 39634704 10 19820928 19822078 19822550 :=
  certify (Family.mk 138 18 6382 9 true false)
    ⟨50369, 54, 1574, 19820928, 19822078, 19822550⟩ 39634704 10
    (by decide) (by decide) (by decide) (by native_decide)

end DominationUnimodality.GridBall.Family
