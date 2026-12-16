module

public import BitTapePrivateEntrySpec
public import BitTapeGenusWord
public import BitTapeEllipticRound
public import BitTapeEllipticDraw
public import BitTapeScreenReportKeep

@[expose] public section

/-! Exact private factor-list controller layout. All multiplicities
come from the original factor stream. -/
noncomputable section
namespace BitTape.Private.FactorScan
open BitXCode (T num)
open TreeIO (width state frame)
open BitYCost (Call Within)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open SmallPart (Factors value)
open BitDirectPrivateSlots (Trial primes)
open BitReachedDescentCharge (perLaunchBudget)
open BitTape.Genus (width_num)
open BitYBackend (Rate)
open BitYPrivate (listTree)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1250000

variable {N W : ℕ} {fs : Factors} {rs : Records}
abbrev Pe := ℕ×ℕ
def tree : Outcome N Records → T
  | .failed => .pair (.tag 0) .nil
  | .factor d _ => .pair (.tag 2) (num d)
  | .row r => .pair (.tag 1) (Log.recordsTree r)

def input (ctx : T) (fs : Factors) := T.pair ctx (Log.factorsTree fs)
def snapshot (ctx : T) (fs : Factors) (rs : Records) :=
  T.pair ctx (.pair (Log.factorsTree fs) (Log.recordsTree rs))

def item (N W : ℕ) := 8*N.size+W+6
def bound (N W : ℕ) := N.size*item N W+W+10
def span (N W h : ℕ) := bound N W+h+8*N.size+40

def Legal (N : ℕ) (fs : Factors) :=
  ∀ p∈fs,p.1.Prime ∧ p.1 ≤ N ∧ p.2 ≤ N.size

structure Fits (N W : ℕ) (fs : Factors) (rs : Records) : Prop where
  valid : Legal N fs
  size : fs.length+rs.length ≤ N.size
  logs : width (Log.recordsTree rs) ≤ rs.length*item N W+1

theorem first (legal : ∀ pe∈fs,pe.1.Prime ∧ 0<pe.2) (prod : value fs ≤ N) (W : ℕ) :
    Fits N W fs [] := by
  have room : BitYSparse.FactorRoom N.size fs := ⟨legal,prod.trans_lt (Nat.size_le.mp le_rfl)⟩
  refine ⟨?_,room.length,by simp [Log.recordsTree,listTree,TreeIO.nil_width]⟩
  intro p hp
  have h := room.label hp
  exact ⟨(legal p hp).1,h.2.2.trans prod,h.2.1⟩

theorem cost_point {p : Pe} (a : p.1 ≤ N) (b : p.2 ≤ N.size) :
    width (Log.pointTree p) ≤ 8*N.size+3 := by
  have h := width_num p.1
  have g := width_num p.2
  have := Nat.size_le_size a
  have : p.2.size ≤ p.2 := Nat.size_le.mpr Nat.lt_two_pow_self
  change width (.pair (num p.1) (num p.2)) ≤ _
  rw [TreeIO.pair_width];omega

theorem cost_factors (h : Legal N fs) :
    width (Log.factorsTree fs) ≤ fs.length*item N W+1 := by
  induction fs with
  | nil => simp [Log.factorsTree,listTree,TreeIO.nil_width]
  | cons p fs ih =>
    obtain ⟨_,a,b⟩ := h p List.mem_cons_self
    have q := cost_point a b
    have g := ih (fun y hy=>h y (List.mem_cons_of_mem p hy))
    change width (.pair (Log.pointTree p) (Log.factorsTree fs)) ≤ _
    rw [TreeIO.pair_width,List.length_cons,Nat.succ_mul]
    unfold item at *
    omega

theorem log_append (rs zs : Records) :
    width (Log.recordsTree (rs++zs))+1=width (Log.recordsTree rs)+width (Log.recordsTree zs) := by
  induction rs with
  | nil => simp [Log.recordsTree,listTree,TreeIO.nil_width];omega
  | cons r rs ih =>
    change width (.pair (Log.recordTree r) (Log.recordsTree (rs++zs)))+1 =
      width (.pair (Log.recordTree r) (Log.recordsTree rs))+width (Log.recordsTree zs)
    simp only [TreeIO.pair_width]
    omega

theorem Fits.advance {p : Pe} {w : Word} (h : Fits N W (p::fs) rs)
    (v : width (Source.outTree (N:=N) (.row w)) ≤ W) : Fits N W fs (rs++[(p,w)]) := by
  obtain ⟨_,a,b⟩ := h.valid p List.mem_cons_self
  obtain ⟨leg,sz,logs⟩ := h
  simp only [List.length_cons] at sz
  simp only [Source.outTree,TreeIO.pair_width] at v
  have q := cost_point a b
  have g := log_append rs [(p,w)]
  change width (Log.recordsTree (rs++[(p,w)]))+1=width (Log.recordsTree rs)+
    width (.pair (.pair (Log.pointTree p) (Log.wordTree w)) .nil) at g
  simp only [TreeIO.pair_width,TreeIO.nil_width] at g
  refine ⟨fun y hy=>leg y (List.mem_cons_of_mem p hy),by simp;omega,?_⟩
  rw [List.length_append,List.length_singleton,Nat.succ_mul]
  unfold item at *
  omega

theorem Fits.widths (h : Fits N W fs rs) (ctx : T) :
    width (snapshot ctx fs rs) ≤ span N W (width ctx) ∧ rs.length ≤ N.size := by
  have p := cost_factors (W:=W) h.valid
  have a := Nat.mul_le_mul_right (item N W) h.size
  rw [Nat.add_mul] at a
  have := h.logs
  have := h.size
  simp only [snapshot,TreeIO.pair_width,span,bound];omega

theorem Fits.done (h : Fits N W [] rs) :
    width (tree (N:=N) (.row rs)) ≤ bound N W := by
  have p := h.logs
  have z : rs.length ≤ N.size := by simpa using h.size
  have := Nat.mul_le_mul_right (item N W) z
  have one : width (.tag 1)=3 := by decide
  simp only [tree,TreeIO.pair_width,bound,one];omega

theorem bound_rate {X : ℕ→Type} {w : BitYBackend.Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x=>bound N (w N x)) :=
  ((Rate.bits.left ((((Rate.c 8).left Rate.bits).add h).add (.c 6))).add h).add (.c 10)

end BitTape.Private.FactorScan
#print axioms BitTape.Private.FactorScan.first
#print axioms BitTape.Private.FactorScan.bound_rate
