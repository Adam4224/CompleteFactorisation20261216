module

public import BitYLocalRoots
public import BitYLocalGet
public import BitYLocalPrimeShape

@[expose] public section

/-! The binary table exposes the precise number of retained
roots. Access first recomputes that short list then selects one
representative and reduces it at the final power of two. -/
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
noncomputable def choose := YPrograms.code.KalaiBinaryRoots.choose
noncomputable def chooseBody := (T.right^[3]) choose
noncomputable def binary := YPrograms.code.KalaiLocalRootProgram.binaryCode
noncomputable def wrap :=
  (pairCode.app ((T.arg.mk T.nil.literal).lam.app ((binary.app (index 6)).app (index 5)))).app
    (index 2)
noncomputable def dispatch :=
  ((((index 2).lam.lam.lam.app wrap.lam).app (index 7)).app T.nil.literal).app T.nil.literal

theorem shape : OddPrime.binary = dispatch := rfl

def query (W : ℕ) := fee W+2*unitCost W+1000
def build (W : ℕ) := fee W+900

theorem query_rate {X : ℕ → Type} {w : Cost X} (hw : Rate 0 w) :
    Rate 0 (fun N x => query (w N x)) :=
  ((fee_rate hw).add ((Rate.c 2).left (unit_rate hw))).add (Rate.c 1000)

theorem build_rate {X : ℕ → Type} {w : Cost X} (hw : Rate 0 w) :
    Rate 0 (fun N x => build (w N x)) := (fee_rate hw).add (Rate.c 900)

theorem select (odd : Odd N) (he : e ≤ W) (hpw : (2^e).size ≤ W)
    (hd : (disc N).natAbs.size ≤ W) (ρ : T) (hi : i < (roots (disc N) e).length) :
    ∃ y, Call (.pair chooseBody (put [integer (disc N),num e] choose ρ)) (num i) y (query W) := by
  let v := put [integer (disc N),num e,num i] choose ρ
  have p2 := idx 2 (integer (disc N)) (env:=v) rfl
  have p1 := idx 1 (num e) (env:=v) rfl
  have p0 := idx 0 (num i) (env:=v) rfl
  let u : Fin (roots (disc N) e).length := ⟨i,hi⟩
  have root := run odd he hpw hd p2 p1
  have val := get (binary_bound odd e) u root p0
  have pw := nPow (relax hpw) (small he) Within.literal p1
  have mem := List.get_mem (roots (disc N) e) u
  have sz := (Nat.size_le_size (((mem_roots _ _ _).mp mem).1.le)).trans hpw
  have r := castNat (modulus_pos Nat.prime_two _) (relax sz) pw val
  exact ⟨_,Call.body ((Within.app (.app .lam r .lam) .literal Within.outer.left).mono
    (by unfold query; omega))⟩

theorem make (odd : Odd N) (he : e ≤ W) (hpw : (2^e).size ≤ W)
    (hd : (disc N).natAbs.size ≤ W)
    (a : Within x ρ (integer (disc N)) i) (b : Within y ρ (num e) j) :
    ∃ t, Within ((binary.app x).app y) ρ t (i+j+fee W+600) ∧ Select (query W) t := by
  let v := put [integer (disc N),num e] binary ρ
  have p1 := idx 1 (integer (disc N)) (env:=v) rfl
  have p0 := idx 0 (num e) (env:=v) rfl
  have r := length (binary_bound odd e) (run odd he hpw hd p1 p0)
  have f : Within ((choose.app (index 1)).app (index 0)) v
      (.pair chooseBody (put [integer (disc N),num e] choose v)) 14 :=
    (Within.app (.app .lam p1 .lam) p0 .lam).mono (by decide)
  have h := Within.mk r (Within.mk f (Within.mk (Within.literal (y:=.nil)) (Within.literal (y:=.nil))))
  exact ⟨_,(Within.app (.app .lam a .lam) b h).mono (by omega),
    (roots (disc N) e).length,rfl,fun _ hi => select odd he hpw hd v hi⟩

theorem go (odd : Odd N) (he : e ≤ W) (hpw : (2^e).size ≤ W)
    (hd : (disc N).natAbs.size ≤ W) (b k : ℕ) (bits : List Bool) (ρ : T) :
    ∃ x y, Within OddPrime.binary (push .nil OddPrime.binary (oneEnv (disc N) 2 e b k bits ρ))
      (.pair x y) (build W) ∧ Built (query W) x := by
  let v := push .nil OddPrime.binary (oneEnv (disc N) 2 e b k bits ρ)
  let u := push .nil wrap v
  have a := idx 6 (integer (disc N)) (env:=u) rfl
  have d := idx 5 (num e) (env:=u) rfl
  have y := idx 2 (.bits bits) (env:=u) rfl
  obtain ⟨f,h,w⟩ := make odd he hpw hd a d
  have t := pair (somePair h) y
  have a0 := within_eval% dispatch.right.left at v using []
  have z := Within.app a0 .literal t
  exact ⟨_,_,z.mono (by unfold build; omega),Or.inr ⟨f,rfl,w⟩⟩

end Two
end BitYLocal
#print axioms BitYLocal.Two.go
