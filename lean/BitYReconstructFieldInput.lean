module

public import BitYReconstructLists
public import BitPublicModularClock

@[expose] public section

namespace BitYReconstruct.Field
open BitXCode
open LiteralPublicOrder (Word)

def input (A N : ℕ) (low p v : Word) (anchor : ZMod N) :=
  T.pair (num A) (.pair (num N) (.pair (wordTree low)
    (.pair (wordTree p) (.pair (wordTree v) (residue N anchor)))))

end BitYReconstruct.Field
