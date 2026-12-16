module

public import BitYLocalPrepareUnit
public import BitYLocalZero
public import BitYLocalExpand
public import BitYLocalStrip

@[expose] public section

/-! Closed pieces of the odd-prime dispatcher. In particular, the
apparently dependent transports in both parity branches only shift
the environment. The final syntax identity checks the decomposition
directly against the installed body. -/
noncomputable section
namespace BitYLocal
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail smaller)
open BitYDelayCost (head closure)
open BitYCarried (pp pack Fits RTable RT room Prep Prepared size_self)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiLocalRootProgram (Code prepare)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000
variable {N W K H p q b n m e : ℕ} {D : ℤ} {L : Limits} {fs : List PrimePower}
variable {x y z a v s g u f t r ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace OddPrime
open KalaiRamifiedRoots (strip strip_spec)
variable [Fact p.Prime] {h c : ℕ} {D' : ℤ}

noncomputable def expand :=
  (((((((Ramify.liftCode.app (index 14)).app ((addCode.app (index 2)).app (num 1).literal)).app
    (index 4)).app T.nil.literal).app (index 12)).app (T.arg.snd.lam.app (index 6))).app
    T.nil.literal).app (index 0)

noncomputable def map :=
  (pairCode.app ((mapCode.app expand.lam).app (T.arg.fst.lam.app (index 0)))).app
    (T.arg.snd.lam.app (index 0))

noncomputable def build :=
  ((((((((UnitRoot.code.app (index 12)).app T.nil.literal).app T.nil.literal).app
    (T.arg.snd.lam.app (index 4))).app T.nil.literal).app (index 0)).app (index 8)).app
    (index 7)).app (index 6)
noncomputable def unit := map.lam.app build
noncomputable def even :=
  unit.lam.app ((subCode.app ((subCode.app (index 8)).app (T.arg.fst.lam.app (index 3)))).app
    (num 1).literal)

noncomputable def empty :=
  (pairCode.app ((T.arg.mk T.nil.literal).lam.app (index 0))).app (index 7)
noncomputable def oddRoots :=
  empty.lam.app (((noneCode.app (index 10)).app ((powCode.app (index 12)).app
    ((addCode.app (index 0)).app ((mulCode.app (num 2).literal).app (index 2))))).app T.nil.literal)
noncomputable def odd :=
  oddRoots.lam.app ((subCode.app (index 8)).app ((mulCode.app (num 2).literal).app (index 1)))
noncomputable def parity :=
  ((dchooseCode.app ((eqCode.app ((modCode.app (T.arg.fst.lam.app (index 2))).app
    (num 2).literal)).app (num 1).literal)).app odd.lam).app even.lam
noncomputable def mixed :=
  parity.lam.app ((divCode.app (T.arg.fst.lam.app (index 1))).app (num 2).literal)
noncomputable def full :=
  (pairCode.app ((T.arg.mk T.nil.literal).lam.app (((((ZeroTable.code.app (index 9)).app
    (index 6)).app T.nil.literal).app (index 7)).app T.nil.literal))).app (index 3)

noncomputable def test :=
  ((dchooseCode.app ((eqCode.app (T.arg.fst.lam.app (index 0))).app (index 5))).app
    full.lam).app mixed.lam
noncomputable def program :=
  test.lam.app (((Strip.code.app (index 7)).app (index 4)).app (index 5))
noncomputable def binary := oneBody.right.left.right.right.right

theorem shape : oneBody = ((dchooseCode.app ((eqCode.app (index 6)).app (num 2).literal)).app
    binary.lam).app program.lam := rfl

noncomputable def pre (D : ℤ) (p e b h : ℕ) (bits : List Bool) (ρ : T) :=
  push .nil program (oneEnv D p e b h bits ρ)
noncomputable def base (D : ℤ) (p e b h c : ℕ) (D' : ℤ) (bits : List Bool) (ρ : T) :=
  push (Strip.pack (c,D')) test (pre D p e b h bits ρ)
noncomputable def ctx (D : ℤ) (p e b h c : ℕ) (D' : ℤ) (bits : List Bool) (ρ : T) :=
  push (num (c/2)) parity (push .nil mixed (base D p e b h c D' bits ρ))

def query (W : ℕ) := Ramify.query W (Signed.query W)+ZeroTable.query W
def mapCost (W : ℕ) := Ramify.fee W+unitCost W+600
def evenCost (W b h : ℕ) := mapCost W+UnitRoot.fee W b h+2*unitCost W+500
def oddCost (W : ℕ) := 6*unitCost W+600
def parityCost (W b h : ℕ) := evenCost W b h+oddCost W+3*unitCost W+400
def fee (W b h : ℕ) := parityCost W b h+Strip.fee W+ZeroTable.fee W+2*unitCost W+600

theorem query_rate {X : ℕ → Type} {w : Cost X} (hw : Rate 0 w) :
    Rate 0 (fun N x => query (w N x)) :=
  (Ramify.query_rate hw (Signed.query_rate hw)).add (ZeroTable.query_rate hw)
theorem fee_rate {X : ℕ → Type} {w b h : Cost X} (hw : Rate 0 w) (hb : Rate 0 b)
    (hh : Rate 0 h) : Rate 0 (fun N x => fee (w N x) (b N x) (h N x)) := by
  have k := Rate.c (X:=X)
  have u := unit_rate hw
  have m := ((Ramify.fee_rate hw).add u).add (k 600)
  have e := ((m.add (UnitRoot.fee_rate hw hb hh)).add ((k 2).left u)).add (k 500)
  have o := ((k 6).left u).add (k 600)
  have a := ((e.add o).add ((k 3).left u)).add (k 400)
  exact ((((a.add (Strip.fee_rate hw)).add (ZeroTable.fee_rate hw)).add ((k 2).left u))).add (k 600)

theorem eq_test (hw : n.size ≤ window W) (a : Within x ρ (num n) i) (b : Within y ρ (num m) j) :
    Within ((eqCode.app x).app y) ρ (.bit (decide (n=m))) (i+j+unitCost W) := by
  have := min_le_left n.size m.size
  have := unit_ge W
  exact (BitYPre.eq_apply a b).mono (by omega)

end OddPrime
end BitYLocal
#print axioms BitYLocal.OddPrime.shape
