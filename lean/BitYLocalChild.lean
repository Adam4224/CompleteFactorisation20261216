module

public import BitYLocalFilter

@[expose] public section

/-! Each candidate is tested by a modular square. The generic
eager filter's fee is evaluated at precisely two elements. -/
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
variable {x y z a v s g u f t ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace Two
open KalaiBinaryRoots (children roots mem_roots)
open BitYCarried (vec append_run previous binary_bound)
variable {xs : List ℕ} {r : ℕ}
namespace Child

noncomputable def code := YPrograms.code.KalaiBinaryRoots.children
noncomputable def modulus :=
  (powCode.app (num 2).literal).app ((addCode.app (index 2)).app (num 1).literal)
noncomputable def test :=
  let a := (zmodNatCastCode.app modulus).app (index 0)
  let d := (zmodIntCastCode.app modulus).app (index 3)
  T.arg.lam.app (((zmodEqCode.app modulus).app (((getPow modulus).app (num 2).literal).app a)).app d)
noncomputable def candidates :=
  (pairCode.app (index 0)).app ((pairCode.app ((addCode.app (index 0)).app
    ((powCode.app (num 2).literal).app (index 1)))).app T.nil.literal)
noncomputable def body := (Filter.code.app test.lam).app candidates
theorem shape : code = curry 3 body := rfl

def passes (D : ℤ) (e y : ℕ) :=
  decide ((y : ZMod (2^(e+1)))^2 = (D : ZMod (2^(e+1))))

def check (W : ℕ) := 14*unitCost W+500
def fee (W : ℕ) := 50*unitCost W+6000
theorem fee_rate {X : ℕ → Type} {w : Cost X} (hw : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) :=
  ((Rate.c 50).left (unit_rate hw)).add (Rate.c 6000)

theorem pass_call (he : e+1 ≤ W) (hpw : (2^(e+1)).size ≤ W)
    (hd : D.natAbs.size ≤ W) (p2 : Spot ρ 2 (integer D))
    (p1 : Spot ρ 1 (num e)) (hr : r < 2^(e+1)) :
    Call (.pair test ρ) (num r) (.bit (passes D e r)) (check W) := by
  let v := push (num r) test ρ
  have n := idx 2 (num e) (env:=v) p1.next
  have d := idx 3 (integer D) (env:=v) p2.next
  have z := idx 0 (num r) (env:=v) rfl
  have pos := modulus_pos Nat.prime_two (e+1)
  have sq := relax hpw
  have k := nAdd (small (show e ≤ W by omega)) (oneSmall W) n Within.literal
  have q := nPow sq (small he) Within.literal k
  have a := castNat pos (relax ((Nat.size_le_size hr.le).trans hpw)) q z
  have c := zCast sq (relax hd) q d
  have y := modPower pos sq (twoSmall W) q Within.literal a
  have w := equal pos sq q y c
  exact Call.body ((Within.app .lam w Within.arg).mono (by unfold check; omega))

theorem call (he : e+1 ≤ W) (hpw : (2^(e+1)).size ≤ W)
    (hd : D.natAbs.size ≤ W) (ρ : T) (hr : r < 2^e) :
    Call (.pair body (put [integer D,num e] code ρ)) (num r) (vec (children D e r)) (fee W) := by
  let v := put [integer D,num e,num r] code ρ
  have n := idx 1 (num e) (env:=v) rfl
  have y := idx 0 (num r) (env:=v) rfl
  have h := subpower Nat.prime_two hpw (show e ≤ e+1 by omega)
  have q := nPow (relax h) (small (show e ≤ W by omega)) Within.literal n
  have a := nAdd (relax ((Nat.size_le_size hr.le).trans h)) (relax h) y q
  have z : Within candidates v (vec [r,r+2^e]) (2*unitCost W+100) :=
    (pair y (pair a (Within.literal (y:=.nil)))).mono (by omega)
  have t : ∀ w ∈ [r,r+2^e], Call (.pair test v) (num w) (.bit (passes D e w)) (check W) := by
    intro w hw
    apply pass_call (ρ:=v) he hpw hd rfl rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rw [pow_succ]
    omega
  exact Call.body ((Filter.run (passes D e) Within.lam z t).mono (by
    simp only [List.length_cons,List.length_nil,Filter.fee,check,fee]
    omega))

theorem length (D : ℤ) (e r : ℕ) : (children D e r).length ≤ 2 :=
  List.length_filter_le _ _

end Child
end Two
end BitYLocal
#print axioms BitYLocal.Two.Child.call
