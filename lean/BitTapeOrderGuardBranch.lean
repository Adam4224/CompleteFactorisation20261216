module

public import BitTapeOrderGuardPrep
public import BitTapeModBranch

@[expose] public section

/-! Decode the two guard flags. Only the unit case invokes extended gcd,
and only a proper nonunit publishes the original gcd. -/
namespace BitTape.Order.Guard
open BitTape.Order.Add (term)
open BitTape.Pick.Scalar (num)
open BitTape.Mod

def result (N a : Nat) : List Cell :=
  if a.gcd N=1 then term (Int.ofNat ((a:ZMod N)⁻¹).val)
  else if a.gcd N=N then [] else .mark::term (Int.ofNat (a.gcd N))

def gcdState (a N : Nat) : Data := {prepared a N with g:=num N.size (a.gcd N),v:=[]}

def classified (a N : Nat) : Data :=
  {gcdState a N with u:=[.bit (decide (a.gcd N=1))],p:=[.bit (decide (a.gcd N≠1 ∧ a.gcd N≠N))]}

def completed (a N : Nat) : Data :=
  {gcdState a N with out:=result N a,g:=if a.gcd N≠1 ∧ a.gcd N≠N then [] else num N.size (a.gcd N)}

def tag : Block Wide := Control.one (fun _ => fun
  | .inl .out => .push .mark
  | _ => .stay)

private theorem tag_exec (m : Data) : tag.Exec (store m) (store {m with out:=.mark::m.out}) 1 := by
  apply Control.exec
  rintro (i|i) <;> cases i <;> rfl

def unitBody := invert.seq (norm true)
def properBody := (norm false).seq tag
def unitBranch := Branch.block unitBody unitFlag
def properBranch := Branch.block properBody properFlag

def branch := unitBranch.seq properBranch

def branchPrice (w g : Nat) : Nat := (if g=1 then Mod.Inv.price w else 0)+2*w+14

theorem branch_exec {a N : Nat} (big : 1<N) (ha : a<N) :
    branch.Exec (store (classified a N)) (store (completed a N)) (branchPrice N.size (a.gcd N)) := by
  let w := N.size
  let g := a.gcd N
  let m := gcdState a N
  let f : Bool := decide (g≠1 ∧ g≠N)
  let _ : NeZero N := ⟨by omega⟩
  have fit : N<2^w := Nat.lt_size_self N
  have hg : g<2^w := (Nat.gcd_le_right a (by omega)).trans_lt fit
  by_cases good : g=1
  ·
    let val : Nat := ((a:ZMod N)⁻¹).val
    let z := term (Int.ofNat val)
    let r := {m with p:=[.bit false]}
    have h₀ : invert.Exec (store r) (store {r with v:=num w val}) (Mod.Inv.price w) := inv_exec big ha good r rfl rfl rfl
    have h₁ : (norm true).Exec (store {r with v:=num w val}) (store {r with out:=z}) (Normalize.price w) :=
      norm_inv ((ZMod.val_lt _).trans fit) _ rfl rfl rfl
    have first : unitBranch.Exec (store {r with u:=[.bit true]}) (store {r with out:=z})
        (Mod.Inv.price w+1+Normalize.price w+2) := by
      apply Branch.run unitBody unitFlag (s:=store r)
      · rfl
      · rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim
      · exact h₀.seq h₁
    have last : properBranch.Exec (store {r with out:=z}) (store {m with out:=z}) 1 := by
      apply Branch.skip properBody properFlag
      · rfl
      · rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim
    have start : classified a N={r with u:=[.bit true]} := by
      simp only [classified,r,m,← show g=a.gcd N from rfl,good,decide_true]
      rfl
    have stop : completed a N={m with out:=z} := by
      simp [completed,result,z,val,m,gcdState,show a.gcd N=1 from good]
    rw [start,stop]
    refine (first.seq last).mono ?_
    simp only [branchPrice,← show g=a.gcd N from rfl,good,ite_true,Normalize.price,w]
    omega
  · have start : classified a N={m with u:=[.bit false],p:=[.bit f]} := by
      simp only [classified,m,← show g=a.gcd N from rfl,good,decide_false,f]
    let r := {m with p:=[.bit f]}
    have first : unitBranch.Exec (store (classified a N)) (store r) 1 := by
      rw [start]
      apply Branch.skip unitBody unitFlag
      · rfl
      · rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim
    have cost : branchPrice N.size (a.gcd N)=2*w+14 := by simp [branchPrice,w,g] at good ⊢; simp [good]
    by_cases equal : g=N
    · have e : f=false := by simp [f,equal]
      have done : completed a N={m with out:=[]} := by
        simp [completed,result,m,gcdState,show a.gcd N=N from equal,show N≠1 by omega]
      have last : properBranch.Exec (store r) (store {m with out:=[]}) 1 := by
        apply Branch.skip properBody properFlag
        · exact congrArg (fun b=>[Cell.bit b]) e
        · rintro (i|i) q <;> cases i <;> first | rfl | exact (q rfl).elim
      rw [done,cost]
      exact (first.seq last).mono (by omega)
    · have b : g≠1 ∧ g≠N := ⟨good,equal⟩
      have e : f=true := by simp [f,b]
      let z := term (Int.ofNat g)
      have done : completed a N={m with g:=[],out:=.mark::z} := by
        simp [completed,result,m,z,g] at good equal ⊢
        simp [good,equal]
      have c : (norm false).Exec (store m) (store {m with g:=[],out:=z}) (Normalize.price w) :=
        norm_gcd hg m rfl rfl rfl
      have last : properBranch.Exec (store r) (store {m with g:=[],out:=.mark::z}) (Normalize.price w+1+1+2) := by
        apply Branch.run properBody properFlag (s:=store m)
        · exact congrArg (fun b=>[Cell.bit b]) e
        · rintro (i|i) q <;> cases i <;> first | rfl | exact (q rfl).elim
        · exact c.seq (tag_exec {m with g:=[],out:=z})
      rw [done,cost]
      refine (first.seq last).mono ?_
      unfold Normalize.price
      omega

end BitTape.Order.Guard
