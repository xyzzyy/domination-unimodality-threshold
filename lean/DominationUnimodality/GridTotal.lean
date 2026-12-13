module

public import DominationUnimodality.GridWitness
public meta import DominationUnimodality.GridWitness

/-! Finite cyclic witnesses. Each check evaluates the transfer matrix at
the grid points and at two positive real arguments using integer balls. -/

@[expose] public section

namespace DominationUnimodality.GridBall.Family

theorem originalTotalSplit10 :
    (Family.mk 170 20 7091 9 false false).Certificate 59071430 10 29537415 29541873 29546331 :=
  certify (Family.mk 170 20 7091 9 false false)
    ⟨61489, 54, 1922, 29537415, 29541873, 29546331⟩ 59071430 10
    (by decide) (by decide) (by decide) (by native_decide)

theorem originalTotalBipartite10 :
    (Family.mk 170 20 7091 9 false true).Certificate 59071441 10 29537421 29541878 29546336 :=
  certify (Family.mk 170 20 7091 9 false true)
    ⟨61489, 54, 1922, 29537421, 29541878, 29546336⟩ 59071441 10
    (by decide) (by decide) (by decide) (by native_decide)

theorem originalTotalSplit12 :
    (Family.mk 413 23 32642 11 false false).Certificate 768434821 12 384222160 384237896 384253632 :=
  certify (Family.mk 413 23 32642 11 false false)
    ⟨221769, 54, 6931, 384222160, 384237896, 384253632⟩ 768434821 12
    (by decide) (by decide) (by decide) (by native_decide)

theorem originalTotalBipartite12 :
    (Family.mk 413 23 32642 11 false true).Certificate 768434834 12 384222167 384237903 384253639 :=
  certify (Family.mk 413 23 32642 11 false true)
    ⟨221769, 54, 6931, 384222167, 384237903, 384253639⟩ 768434834 12
    (by decide) (by decide) (by decide) (by native_decide)

theorem smallerTotalSplit3 :
    (Family.mk 68 22 53 2 false false).Certificate 167280 3 84508 84518 84792 :=
  certify (Family.mk 68 22 53 2 false false)
    ⟨3273, 50, 103, 84508, 84518, 84792⟩ 167280 3
    (by decide) (by decide) (by decide) (by native_decide)

theorem smallerTotalBipartite3 :
    (Family.mk 68 22 53 2 false true).Certificate 167284 3 84510 84520 84794 :=
  certify (Family.mk 68 22 53 2 false true)
    ⟨3281, 50, 103, 84510, 84520, 84794⟩ 167284 3
    (by decide) (by decide) (by decide) (by native_decide)

theorem smallerTotalSplit5 :
    (Family.mk 39 15 161 4 false false).Certificate 214071 5 107445 107474 107834 :=
  certify (Family.mk 39 15 161 4 false false)
    ⟨3705, 52, 116, 107445, 107474, 107834⟩ 214071 5
    (by decide) (by decide) (by decide) (by native_decide)

theorem smallerTotalBipartite5 :
    (Family.mk 39 15 161 4 false true).Certificate 214077 5 107448 107477 107838 :=
  certify (Family.mk 39 15 161 4 false true)
    ⟨3705, 52, 116, 107448, 107477, 107838⟩ 214077 5
    (by decide) (by decide) (by decide) (by native_decide)

theorem smallerTotalSplit10 :
    (Family.mk 151 18 6382 9 false false).Certificate 43368408 10 21686967 21690112 21690440 :=
  certify (Family.mk 151 18 6382 9 false false)
    ⟨52689, 54, 1647, 21686967, 21690112, 21690440⟩ 43368408 10
    (by decide) (by decide) (by decide) (by native_decide)

theorem smallerTotalBipartite10 :
    (Family.mk 151 18 6382 9 false true).Certificate 43368419 10 21686973 21690118 21690446 :=
  certify (Family.mk 151 18 6382 9 false true)
    ⟨52689, 54, 1647, 21686973, 21690118, 21690446⟩ 43368419 10
    (by decide) (by decide) (by decide) (by native_decide)

theorem smallerTotalSplit12 :
    (Family.mk 430 19 26965 11 false false).Certificate 568160720 12 284094063 284094741 284104808 :=
  certify (Family.mk 430 19 26965 11 false false)
    ⟨190697, 55, 5960, 284094063, 284094741, 284104808⟩ 568160720 12
    (by decide) (by decide) (by decide) (by native_decide)

theorem smallerTotalBipartite12 :
    (Family.mk 430 19 26965 11 false true).Certificate 568160733 12 284094069 284094748 284104814 :=
  certify (Family.mk 430 19 26965 11 false true)
    ⟨190697, 55, 5960, 284094069, 284094748, 284104814⟩ 568160733 12
    (by decide) (by decide) (by decide) (by native_decide)

end DominationUnimodality.GridBall.Family
