module

public import BitTapePrivateGenusRun
public import BitTapePrivateForestWidth
public import BitYPreNodePrice

@[expose] public section

/-! The fair packet scale and trial-divisor scale are outside the local
polynomial. In particular a visit never cubes the cutoff or packet count. -/
noncomputable section
namespace BitTape.Private.Genus
open BitXCode (T num)
open TreeIO (width token tape)
open BitTape.Compact (bin)
open BitYFeasible (Small)
open BitYPre (outcomeTree reportedTree)
open GuardedCantorRecognition (cutoff cutoffBits)
open SmallDivisor (out)
set_option maxHeartbeats 5500000
set_option maxRecDepth 28000

structure Shape where
  y : ℕ
  L : ℕ
  h : ℕ
  a : ℕ
  held : ℕ
  plan : T
  aHeld : held≤a
  planWidth : width plan≤100*(a.size+1)

def Shape.z (s : Shape) := cutoff s.y
def Shape.d (s : Shape) := allot s.y s.L
def Shape.result (s : Shape) := chooseResult s.plan s.held
def Shape.width (s : Shape) := s.a.size+s.y.size+s.L.size+s.h.size

theorem size_z (y : ℕ) : (cutoff y).size≤y.size+1 := by
  unfold cutoff
  rw [Nat.size_pow]
  exact Nat.add_le_add_right (BitYPre.cutoffBits_le y) 1

theorem size_d (y L : ℕ) : (allot y L).size≤2*y.size+L.size+1 :=
  (BitYPre.trial_width (cutoffBits y) L).trans (by have :=BitYPre.cutoffBits_le y;omega)

theorem width_result {a g : ℕ} {v : T} (hg : g≤a) (hv : width v≤100*(a.size+1)) :
    width (chooseResult v g)≤100*(a.size+1) := by
  cases v with
  | pair x y => exact hv
  | nil =>
    cases g with
    | zero => change 13≤100*(a.size+1);omega
    | succ g =>
      change width (.pair (.tag 2) (.pair (num (g+1)) .nil)) ≤ _
      have b : width (num (g+1)) ≤ 4*a.size+1 := Forest.num_bound hg
      have c : width (.tag 2)=5 := rfl
      simp only [TreeIO.pair_width,TreeIO.nil_width,c]
      omega

theorem planned_width {a : ℕ} (s : SmallFactorPreparation.Step a) : width (planned s)≤100*(a.size+1) := by
  have h (o : SmallFactorDispatcher.Outcome a) : width (outcomeTree o)≤100*(a.size+1) := by
    simpa only [Forest.unitWidth,Nat.size_zero,add_zero] using Forest.outcome_width (H:=0) (A:=a) le_rfl o
  cases s with
  | one e => exact h (.one e)
  | prime e => exact h (.prime e)
  | divide d => exact h (.divide d)
  | compress e => exact h (.compress e)
  | curves => change 1≤100*(a.size+1); omega

namespace Shape
variable (s : Shape)
def x := packed s.a s.z s.d s.plan
def req := input s.y s.L s.h s.a
def par := params s.a s.z s.d
def initial := Divide.source s.a 0 (min s.a (s.z+1))
def divided := reportedTree (SmallFactorPreparation.trialDivisor s.a s.z)

theorem aWidth : Small width (fun s=>s.a.size) := Small.scale.mono fun s=>by unfold width; omega
theorem yWidth : Small width (fun s=>s.y.size) := Small.scale.mono fun s=>by unfold width; omega
theorem LWidth : Small width (fun s=>s.L.size) := Small.scale.mono fun s=>by unfold width; omega
theorem hWidth : Small width (fun s=>s.h.size) := Small.scale.mono fun s=>by unfold width; omega
theorem zWidth : Small width (fun s=>s.z.size) := (yWidth.add (.const 1)).mono (fun s=>size_z s.y)
theorem dWidth : Small width (fun s=>s.d.size) :=
  ((((Small.const 2).mul yWidth).add LWidth).add (.const 1)).mono (fun s=>size_d s.y s.L)
theorem jWidth : Small width (fun s=>s.held.size) := aWidth.mono (fun s=>Nat.size_le_size s.aHeld)
theorem vWidth : Small width (fun s=>TreeIO.width s.plan) :=
  ((Small.const 100).mul (aWidth.add (.const 1))).mono Shape.planWidth

theorem oWidth : Small width (fun s=>TreeIO.width s.result) :=
  ((Small.const 100).mul (aWidth.add (.const 1))).mono (fun s=>width_result s.aHeld s.planWidth)

theorem pairWidth : Small width (fun s=>TreeIO.width (packet s.a s.z)) :=
  (((Small.const 4).mul (aWidth.add zWidth)).add (.const 3)).mono (fun s=>packet_width s.a s.z)

theorem num_small {n : Shape→ℕ} (h : Small width (fun s=>(n s).size)) : Small width (fun s=>TreeIO.width (num (n s))) :=
  (((Small.const 4).mul h).add (.const 1)).mono (fun s=>BitTape.Genus.width_num (n s))

theorem parWidth : Small width (fun s=>TreeIO.width s.par) := by
  simp only [par,params,TreeIO.pair_width]
  exact ((num_small aWidth).add (((num_small zWidth).add (num_small dWidth)).add (.const 1))).add (.const 1)

theorem xWidth : Small width (fun s=>TreeIO.width s.x) := by
  simp only [x,packed,TreeIO.pair_width]
  exact (vWidth.add parWidth).add (.const 1)

theorem reqWidth : Small width (fun s=>TreeIO.width s.req) := by
  simp only [req,input,Forest.request,Forest.job,cfg,TreeIO.pair_width]
  exact ((((num_small yWidth).add (num_small LWidth)).add (.const 1)).add
    (((num_small hWidth).add (num_small aWidth)).add (.const 1))).add (.const 1)

theorem initialWidth : Small width (fun s=>TreeIO.width s.initial) :=
  (((Small.const 12).mul aWidth).add (.const 5)).mono (fun s=>Divide.source_width le_rfl (by simp)
    (Nat.size_le_size (min_le_left _ _)))

theorem dividedWidth : Small width (fun s=>TreeIO.width s.divided) :=
  (((Small.const 4).mul aWidth).add (.const 3)).mono (fun s=>BitTape.Genus.width_result _)

end Shape

open Shape

def cofactorUnit (a : ℕ) := TreeIO.fee Divide.code (Divide.room a.size)
def packetUnit (a z d : ℕ) := Packets.discardFee a z+Pre.drawCost a z+(5*a.size+10)+
  BitTape.Genus.unit a z+Packets.decFee d.size+12

def fixedFee (s : Shape) :=
  TreeIO.bill bootCode s.req s.par true (bootVisits s.y s.L)+
  Suspend.overhead divCode sealCode s.par s.initial s.divided s.x true false
    (dividerFee s.a s.z) (prepVisits s.a+20)+
  bootPrice s.a s.z s.d s.plan+finishPrice s.a s.z s.d s.held s.plan+
  10

def localFee (s : Shape) := fixedFee s+2*cofactorUnit s.a+packetUnit s.a s.z s.d

theorem small_local : Small Shape.width localFee := by
  let c (n : ℕ) := Small.const (w:=Shape.width) n
  have bootVisit : Small Shape.width (fun s=>bootVisits s.y s.L) :=
    (((yWidth.add LWidth).add (c 2)).pow (BitYSeed.exp BitYPrivate.tree_schedule_fast)).add (c 50)
  have boot := TreeIO.small (b:=fun _=>true) bootCode reqWidth parWidth bootVisit
  have divVisit : Small Shape.width (fun s=>dividerFee s.a s.z) := ((c 50).mul (aWidth.add zWidth)).add (c 150)
  have p₀ : Small Shape.width (fun s=>BitYArithmetic.primePrice s.a.size) :=
    ((c (1000000 * (NativeLiteralPrimeTest.constant + NativeLiteralPrimeTest.constant.size + 1))).mul ((aWidth.add (c 1)).pow 8)).mono (fun s=>BitYArithmetic.primePrice_bound s.a.size)
  have p : Small Shape.width (fun s=>prepVisits s.a+20) :=
    (((p₀.add (BitYPre.powerSearch_small aWidth)).add (c 400))).add (c 20)
  have sealing := Suspend.overhead_small (a:=fun _=>true) (b:=fun _=>false) divCode sealCode parWidth initialWidth dividedWidth xWidth divVisit p
  have sf : Small Shape.width (fun s=>selectFee s.a s.z s.d) :=
    (c 1000).mul (((aWidth.add zWidth).add dWidth).add (c 1))
  have np : Small Shape.width (fun s=>(token (packet s.a s.z)).size) := by simpa only [TreeIO.size] using pairWidth
  have nb : Small Shape.width (fun s=>(token (num s.d)).size) := by simpa only [TreeIO.size] using num_small dWidth
  have a := RawPair.small (p:=projectionA) (k:=fun _=>0) xWidth (c 0) aWidth np sf
  have bFlag : Small Shape.width (fun s=>(decide (0<s.d)).toNat.size) :=
    (c 1).mono (fun s=>by cases decide (0<s.d) <;> decide)
  have fFlag : Small Shape.width (fun s=>(present s.plan).toNat.size) :=
    (c 1).mono (fun s=>by cases present s.plan <;> decide)
  have b := RawPair.small (p:=projectionB) (k:=fun _=>0) xWidth (c 0) nb bFlag sf
  have f := RawPair.small (p:=projectionF) (k:=fun _=>0) (b:=fun _=>0) xWidth (c 0) fFlag (c 0) (c 20)
  have packFees : Small Shape.width (fun s=>bootPrice s.a s.z s.d s.plan) := ((a.add b).add f).add (c 2)
  have nv : Small Shape.width (fun s=>(token s.result).size) := by simpa only [TreeIO.size] using oWidth
  have endFee := RawPair.small (p:=endCode) (b:=fun _=>0) xWidth jWidth nv (c 0) (((c 40).mul oWidth).add (c 50))
  have clear : Small Shape.width (fun s=>Clear.execCost erase (unwrapped s.a s.z s.d s.plan s.result)) := by
    refine (((((xWidth.add aWidth).add pairWidth).add (c 20)))).mono (fun s=>?_)
    simp only [Clear.execCost,erase,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    change (tape s.x).length+3+((bin s.a).length+3+((tape (packet s.a s.z)).length+3+
      ((tape (num 0)).length+3+((bin (present s.plan).toNat).length+3))))+1≤_
    simp only [TreeIO.tape_len,Compact.bin_len,BitXCode.num_zero,TreeIO.nil_width]
    have h : (present s.plan).toNat.size≤1 := by cases present s.plan <;> decide
    omega
  have finishFees : Small Shape.width (fun s=>finishPrice s.a s.z s.d s.held s.plan) :=
    (((endFee.add clear).add ((c 4).mul oWidth)).add (c 9))
  have work : Small Shape.width (fun s=>BitYPre.divTestCost s.a.size) :=
    (((aWidth.mul (((c 159).mul aWidth).add (c 192))).add ((c 150).mul aWidth)).add (c 400))
  have room : Small Shape.width (fun s=>Divide.room s.a.size) :=
    (((c 60).mul aWidth).add (c 20)).add ((work.add ((c 30).mul aWidth)).add (c 200))
  have du : Small Shape.width (fun s=>cofactorUnit s.a) := (room.add (c 2)).pow (TreeIO.each Divide.code).choose
  have draw : Small Shape.width (fun s=>Pre.drawCost s.a s.z) :=
    (((c 80).mul aWidth).add ((c 10).mul zWidth)).add (c 16)
  have discard : Small Shape.width (fun s=>Packets.discardFee s.a s.z) :=
    (((draw.add ((c 50).mul aWidth)).add ((c 10).mul zWidth)).add (c 30))
  have zero : Small Shape.width (fun s=>Packets.decFee s.d.size) :=
    ((((c 30).mul dWidth).add (c 90)).add (c 2)).pow (TreeIO.each Packets.decCode).choose
  have pk : Small Shape.width (fun s=>packetUnit s.a s.z s.d) :=
    (((((discard.add draw).add (((c 5).mul aWidth).add (c 10))).add (BitTape.Genus.polynomial aWidth zWidth)).add zero).add (c 12))
  exact ((((((boot.add sealing).add packFees).add finishFees).add (c 10)).add ((c 2).mul du)).add pk)

theorem debit (s : Shape) : actual s.y s.L s.h s.a s.held s.plan≤localFee s*BitYPrivate.genusScale s.y s.L := by
  have major : actual s.y s.L s.h s.a s.held s.plan≤fixedFee s+
      (s.z+2)*cofactorUnit s.a+s.d*(Packets.fee s.a s.z s.d.size+2) := by
    unfold actual declareFee fixedFee Suspend.roundFee Suspend.overhead Divide.price Packets.quote cofactorUnit
    simp only [Shape.req,Shape.par,Shape.initial,Shape.divided,Shape.x,Shape.z,Shape.d]
    omega
  have a : (s.z+2)*cofactorUnit s.a≤(2*cofactorUnit s.a)*(s.z+1) := by
    rw [Nat.mul_comm (s.z+2),Nat.mul_comm 2 (cofactorUnit s.a),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have f : fixedFee s+(s.z+2)*cofactorUnit s.a≤localFee s*(s.z+1) := by
    have g := Nat.le_mul_of_pos_right (fixedFee s) (show 0<s.z+1 by omega)
    unfold localFee
    rw [Nat.add_mul _ (packetUnit ..),Nat.add_mul (fixedFee s)]
    omega
  have b : Packets.fee s.a s.z s.d.size+2≤packetUnit s.a s.z s.d*(s.z+4) := by
    unfold Packets.fee Pre.price packetUnit
    rw [Nat.mul_comm (s.z+2) (BitTape.Genus.unit s.a s.z)]
    simp only [Nat.add_mul]
    have zg : 1 ≤ s.z+4 := by omega
    have x (q : ℕ) : q≤q*(s.z+4) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left q zg
    have y := Nat.mul_le_mul_left (BitTape.Genus.unit s.a s.z) (show s.z+2 ≤ s.z+4 by omega)
    have d₁ := x (Packets.discardFee s.a s.z)
    have d₂ := x (Pre.drawCost s.a s.z)
    have d₃ := x (5*s.a.size+10)
    simp only [Nat.add_mul] at d₃
    have d₄ := x (Packets.decFee s.d.size)
    have d₅ := x 12
    omega
  have pkt : s.d*(Packets.fee s.a s.z s.d.size+2)≤localFee s*(s.d*(s.z+4)) := by
    calc
      _ ≤ s.d*(packetUnit s.a s.z s.d*(s.z+4)) := Nat.mul_le_mul_left _ b
      _ = packetUnit s.a s.z s.d*(s.d*(s.z+4)) := Nat.mul_left_comm ..
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold localFee; omega)
  change _≤localFee s*((s.z+1)+s.d*(s.z+4))
  rw [Nat.mul_add]
  exact major.trans (Nat.add_le_add f pkt)

def exponent : ℕ := Classical.choose small_local

def nodePrice (y L h a : ℕ) := (a.size+y.size+L.size+h.size+2)^exponent * BitYPrivate.genusScale y L

theorem node_bound : ∃ e : ℕ, ∀ y L depth a h : ℕ, depth≤h → a≤h →
    nodePrice y L depth a≤(y.size+L.size+h.size+h.size+2)^e*BitYPrivate.genusScale y L := by
  refine ⟨exponent,fun y L depth a h hd ha=>Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ _)⟩
  have x := Nat.size_le_size hd
  have z := Nat.size_le_size ha
  omega

theorem node_exec (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L depth a : ℕ) (pos : 0<a)
    {w t : List Bool} {o : SmallFactorDispatcher.Outcome a}
    (r : SmallFactorStreamedWalk.node rh grh a y L pos w=some (o,t)) :
    ∃ u, w=u++t ∧ node.Exec (TreeIO.state (input y L depth a) true) (TreeIO.state (outcomeTree o) false)
      u (nodePrice y L depth a) := by
  obtain ⟨u,d,eq,c⟩ := node_exact rh grh y L depth a pos r
  let s : Shape := ⟨y,L,depth,a,out d,planned (decision rh grh pos y),by
    cases d with | none=>exact Nat.zero_le _ | some d=>exact d.property.2.1.le, planned_width _⟩
  exact ⟨u,eq,c.mono ((debit s).trans (Nat.mul_le_mul_right _ (Classical.choose_spec small_local s)))⟩

end BitTape.Private.Genus
#print axioms BitTape.Private.Genus.node_exec
