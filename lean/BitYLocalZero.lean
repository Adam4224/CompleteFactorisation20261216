module

public import BitYLocalOption

@[expose] public section

/-! In the full-valuation branch the entire table has p^(e/2)
positions, but the emitted selector computes just one multiple. -/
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
namespace ZeroTable
variable [Fact p.Prime]

noncomputable def zero := YPrograms.code.KalaiRamifiedRoots.zeroRoot
noncomputable def body := (T.right^[5]) zero
noncomputable def code := YPrograms.code.KalaiLocalRootProgram.zeroCode

def fee (W : ℕ) := 2*unitCost W+300
def query (W : ℕ) := 7*unitCost W+400

theorem fee_rate {X : ℕ → Type} {w : Cost X} (hw : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) :=
  ((Rate.c 2).left (unit_rate hw)).add (Rate.c 300)
theorem query_rate {X : ℕ → Type} {w : Cost X} (hw : Rate 0 w) :
    Rate 0 (fun N x => query (w N x)) :=
  ((Rate.c 7).left (unit_rate hw)).add (Rate.c 400)

theorem call (he : e ≤ W) (hpw : (p^e).size ≤ W) (v ρ : T) (hi : i < p^(e/2)) :
    ∃ y, Call (.pair body (put [num p,num e,v,.nil] zero ρ)) (num i) y (query W) := by
  let f := put [num p,num e,v,.nil,num i] zero ρ
  have hp := (Fact.out : p.Prime)
  have p4 := idx 4 (num p) (env:=f) rfl
  have p3 := idx 3 (num e) (env:=f) rfl
  have p0 := idx 0 (num i) (env:=f) rfl
  have hi' := (Nat.size_le_size hi.le).trans (subpower hp hpw (Nat.div_le_self _ _))
  have h1 : (e+1).size ≤ window W := (size_self _).trans (by unfold window; omega)
  have hg : (e+1)/2 ≤ e := by omega
  have ht := subpower hp hpw hg
  have hm := BitYArithmetic.size_mul (p^((e+1)/2)) i
  have hm' : (p^((e+1)/2)*i).size ≤ window W := by unfold window; omega
  have q := nPow (relax hpw) (small he) p4 p3
  have k := nDiv h1 (nAdd (small he) (oneSmall W) p3 Within.literal) (Within.literal (y:=num 2))
  have u := nPow (relax ht) (small (hg.trans he)) p4 k
  have j := nMul (relax ht) (relax hi') u (Within.app .lam p0 Within.arg)
  have w := castNat (modulus_pos hp _) hm' q j
  exact ⟨_,Call.body ((Within.app (.app .lam w .lam) .literal Within.outer.left).mono
    (by unfold query; omega))⟩

theorem run (he : e ≤ W) (hpw : (p^e).size ≤ W)
    {A B C E F ρ : T} {x y z : T} {j k l s q : ℕ}
    (u1 : Within A ρ (num p) j) (u2 : Within B ρ (num e) k)
    (u3 : Within C ρ x l) (u4 : Within E ρ y s) (u5 : Within F ρ z q) :
    ∃ f, Within (((((code.app A).app B).app C).app E).app F)
      ρ f (j+k+l+s+q+fee W) ∧ Select (query W) f := by
  let env := put [num p,num e,x,y,z] code ρ
  have hp := (Fact.out : p.Prime)
  have p4 := idx 4 (num p) (env:=env) rfl
  have p3 := idx 3 (num e) (env:=env) rfl
  have p1 := idx 1 y (env:=env) rfl
  have ht := subpower hp hpw (Nat.div_le_self _ 2)
  have div := nDiv (small he) p3 (Within.literal (y:=num 2))
  have size := nPow (relax ht) (small ((Nat.div_le_self _ _).trans he)) p4 div
  have make : Within ((((zero.app (index 4)).app (index 3)).app (index 1)).app T.nil.literal)
      env (.pair body (put [num p,num e,y,.nil] zero env)) 50 :=
    (Within.app (.app (.app (.app .lam p4 .lam) p3 .lam) p1 .lam) .literal .lam).mono (by decide)
  have tab := Within.mk size (Within.mk make (Within.mk (Within.literal (y:=.nil))
    (Within.literal (y:=.nil))))
  exact ⟨_,(Within.app (.app (.app (.app (.app .lam u1 .lam) u2 .lam) u3 .lam) u4 .lam) u5 tab).mono
    (by unfold fee; omega),p^(e/2),rfl,fun _ hi => call he hpw y env hi⟩
end ZeroTable
end BitYLocal
#print axioms BitYLocal.ZeroTable.run
