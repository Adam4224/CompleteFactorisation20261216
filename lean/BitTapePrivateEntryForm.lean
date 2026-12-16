module

public import BitTapeProbeCacheFlag
public import BitYFieldRead
public import BitTapePrivateEntrySpec

@[expose] public section

/-! Build the main field oracle in the tree evaluator's local environment.
Only the caller's short packet is ever placed on the public tape ports. -/
noncomputable section
namespace BitTape.Private.Entry
open BitXCode (T num integer)
open BitYCost (Call Within)
open BitYPrivate (InitGeometry)
open BitYSetup.Field.Guard (Input input tree tree_exact)
open BitYField (prime offset form xs bad budget fixedCode)
open BitYPre (indexed)
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000
set_option autoImplicit false
variable {k N : ℕ} {g y ρ : T}

def select : T := T.arg.fst
def strip := select.snd.snd.snd.snd.snd.snd.fst
def qVal := strip.fst.fst
def rVal := strip.fst.snd
def nVal := T.arg.snd.fst.snd.fst
def listVal := strip.snd.fst

def bind (x y : T) := x.mk (.mk (.literal .nil) y)
def pair (x y : T) := T.pair x (.pair .nil y)
def pad (n : ℕ) (x : T) := (bind (.literal .nil))^[n] x
def padded (n : ℕ) (x : T) := (pair .nil)^[n] x

theorem binding {x y a b ρ : T} {i j : ℕ} (p : Within x ρ a i) (q : Within y ρ b j) :
    Within (bind x y) ρ (pair a b) (i+j+3) :=
  (p.mk ((Within.literal (y:=.nil)).mk q)).mono (by omega)

theorem padding {x a ρ : T} {i : ℕ} (p : Within x ρ a i) (n : ℕ) :
    Within (pad n x) ρ (padded n a) (i+4*n) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    unfold pad padded
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (binding .literal ih).mono (by omega)

def shell := bind qVal (pad 6 (bind select (pad 2 (bind nVal (.literal .nil)))))
def atField := T.app (.mk (.literal fixedCode) shell) rVal
def oracle := T.mk (.literal (num 1))
  (.mk nVal (.mk qVal (.mk rVal (.mk atField listVal))))

def rig (d : InitGeometry k N) (g : T) :=
  pair (num (prime d)) (padded 6 (pair g (padded 2 (pair (num d.n) .nil))))

theorem extract (d : InitGeometry k N) (ctx : Within .arg ρ (.pair g y) 2)
    (data : BitYField.Data d g) :
    Within qVal ρ (num (prime d)) 12 ∧ Within rVal ρ (num (offset d)) 12 ∧
    Within listVal ρ (BitYField.tail g).right.left 12 := by
  have t : Within strip ρ (BitYField.tail g) 10 := ctx.left.snd.snd.snd.snd.snd.snd.fst
  have u := t.fst
  rw [BitYField.pair d data] at u
  exact ⟨u.left,u.right,t.snd.fst⟩

theorem build (d : InitGeometry k N) (ctx : Within .arg ρ (.pair g y) 2)
    (degree : Within nVal ρ (num d.n) 6)
    (data : BitYField.Data d g)
    (main : BitYBaseCalls.Coefficients N d.n g.left) (bd : BitYField.Bounds d) :
    ∃ s : Input, s.Q=prime d ∧ s.r=offset d ∧ s.n=d.n ∧
      (∀ rh grh top sched,
        BitYSource.single rh grh N s.Q s.r top sched s.f s.xs (bad d) =
        BitYSource.single rh grh N (prime d) (offset d) top sched (form d) (xs d) (bad d)) ∧
      (∀ m, budget d ≤ m → BitYSource.Forms.Fits N (bad d) s m) ∧
      Within oracle ρ (BitYSetup.Field.Guard.input s) (budget d+300) := by
  obtain ⟨q,r,t⟩ := extract d ctx data
  have shell_paid : Within shell ρ (rig d g) 65 :=
    (binding q (padding (binding ctx.left (padding (binding degree (Within.literal (y:=.nil))) 2)) 6)).mono
      (by decide)
  let h := T.pair (num (offset d)) (.pair fixedCode (rig d g))
  obtain ⟨v,e,f⟩ := BitYField.read_form d data main bd
    (indexed 11 (ρ:=h) rfl) (indexed 1 rfl) (indexed 0 rfl) (indexed 8 rfl)
  let s : Input := ⟨1,d.n,prime d,offset d,form d,v,xs d,budget d,budget d,by decide,
    f.lookup,f.bound,f.coord⟩
  have ev : Within atField ρ v (budget d+230) :=
    (Within.app ((Within.literal (y:=fixedCode)).mk shell_paid) r e).mono (by omega)
  refine ⟨s,rfl,rfl,rfl,fun _ _ _ _=>rfl,?_,?_⟩
  · intro m hi
    exact ⟨⟨rfl,f.degree.trans hi,f.qSize.trans hi,f.rSize.trans hi,f.length.trans hi,hi,hi⟩,f.badSize⟩
  · rw [tree_exact f.rep] at t
    exact ((Within.literal (y:=num 1)).mk (degree.mk (q.mk (r.mk (ev.mk t))))).mono (by omega)
end BitTape.Private.Entry
#print axioms BitTape.Private.Entry.build
