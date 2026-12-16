module

public import BitTapeTrialPoint

@[expose] public section

/-! The memory occupied by a suspended trial depends on local operand
widths. The numbers of trials and calls enter only the driving costs. -/
noncomputable section
namespace BitTape.Trial
open BitXCode (T num integer)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitYSource.Point (Params Task)
open BitYSource
open BitYSource.Rank (Request)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open FifthPrintedGateWiring (Report)
open TreeIO (state width)
open LateInternalGatePrices (genus)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 70000
variable {N M d : ℕ} {r : Request N} {l : Bool} {ctx : T}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {bits t : List Bool}

open BitPrivatePointInput (acceptTest rawTest)
open BitPrivateChildrenInput (childList)
open BitTape.Private.Log (atomTree)
open Point (proper parent)
open BitYFlagAccept (measured limit)
open BitYSparse (FactorRoom)
open BitYPrivate (listTree)
open BitYPublic.Floor.Rank (encode)
variable {s : Task N} {rat alg : Report}

theorem cost_small {S : Type} {w f : S→ℕ} (hn : Small w (fun i=>(f i).size)) :
    Small w (fun i=>cost (f i)) := by
  have c := Small.const (w:=w)
  have h := ((c 3).mul hn).add (c 1)
  have a := h.add (c 1)
  have step := ((c 2).mul (a.mul (((c 64).mul a).add (c 60)))).add (c 77)
  have prime := (c BitYFlagAccept.multiplier).mul (a.pow 8)
  have mult := h.mul (((c 64).mul h).add (c 60))
  have u := (((prime.add ((c 38).mul h)).add ((h.mul step).add (c 18))).add mult).add (c 400)
  have lim := ((((c 10).add (h.mul u)).add ((c 76).mul h)).add (c 360)).add (c 6)
  have j := (hn.pow 3).add (c 1)
  have d' := ((j.mul (((c 159).mul h).add (c 192))).add ((c 136).mul (j.add h))).add (c 186)
  have sq := h.mul h
  have p := (c 5).add (h.mul ((((c 91).mul h).add ((c 64).mul sq)).add (c 180)))
  have need := ((d'.add p).add (sq.mul (c (159*2+192)))).add (c 406)
  have cmp := ((c 38).mul h).add (c 50)
  have m := (((c 2).mul cmp).add ((c 80).mul h.bits)).add (c 600)
  have sort' := ((m.mul h.bits).mul h).add (c 30)
  have scan := (h.mul (((c 76).mul h).add (c 200))).add (c 80)
  have pass := h.mul ((need.add ((c 38).mul h)).add (c 110))
  exact (lim.add (((pass.add sort').add scan).add (c 60))).add (c 350)

def fs (b : ℕ) := b*(8*b+4)+1
def trialRoom (N M : ℕ) := 10*fs (3*N.size+1) + 100*(M+N.size+1) + cost N + 700

theorem room_small {S : Type} {w f m : S→ℕ} (hn : Small w (fun i=>(f i).size)) (hm : Small w m) :
    Small w (fun i=>trialRoom (f i) (m i)) := by
  have c := Small.const (w:=w)
  have b := ((c 3).mul hn).add (c 1)
  have t := (b.mul (((c 8).mul b).add (c 4))).add (c 1)
  exact ((((c 10).mul t).add ((c 100).mul ((hm.add hn).add (c 1)))).add
    (cost_small (f:=f) hn)).add (c 700)

theorem factors_size {x : SmallPart.Factors} {b : ℕ} (ok : FactorRoom b x) :
    width (Private.Log.factorsTree x) ≤ fs b := by
  have aux (u : SmallPart.Factors) (h : ∀ p∈u,p.1.size≤b ∧ p.2.size≤b) :
      width (Private.Log.factorsTree u) ≤ u.length*(8*b+4)+1 := by
    induction u with
    | nil => simp [Private.Log.factorsTree,listTree]
    | cons p u ih =>
      have q := ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
      obtain ⟨a,c⟩ := h p List.mem_cons_self
      change width (.pair (.pair (num p.1) (num p.2)) (Private.Log.factorsTree u)) ≤ _
      rw [TreeIO.pair_width,TreeIO.pair_width,List.length_cons,Nat.succ_mul]
      have := Genus.width_num p.1
      have := Genus.width_num p.2
      omega
  exact (aux x (fun p hp=>⟨(ok.label hp).1,(BitYSparse.self_size p.2).trans (ok.label hp).2.1⟩)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ ok.length) _)

theorem output_bound (h : proper N alg) : width (ScreenReport.output alg) ≤ fs (3*N.size+1)+4 := by
  have a := factors_size h.1
  simp only [ScreenReport.output,factors,TreeIO.pair_width,TreeIO.nil_width]
  omega

theorem qs_bound (s : Task N) (h : proper N alg) :
    width (listTree num (childList s.base s.bad alg.factors)) ≤ fs (3*N.size+1) := by
  let b := 3*N.size+1
  have aux (u : List ℕ) (a : ∀ q∈u,q.size ≤ b) :
      width (listTree num u) ≤ u.length*(8*b+4)+1 := by
    induction u with
    | nil => simp [listTree]
    | cons p u ih =>
      have q := ih (fun y hy=>a y (List.mem_cons_of_mem _ hy))
      have v := a p List.mem_cons_self
      change width (.pair (num p) (listTree num u)) ≤ _
      rw [TreeIO.pair_width,List.length_cons,Nat.succ_mul]
      have := Genus.width_num p
      omega
  have le : (childList s.base s.bad alg.factors).length ≤ b := by
    unfold childList
    apply (List.destutter_sublist _ _).length_le.trans
    rw [List.length_mergeSort]
    apply List.length_filter_le _ _ |>.trans
    rw [List.length_map]
    exact FactorRoom.length h.1
  exact (aux _ (fun q hq=>(labels_ok h s q hq).2)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)

theorem result_size (l : Bool) (s : Task N) (h : proper N rat) (g : proper N alg)
    (le : width (payload s) ≤ M) :
    width (tree (accepted l s rat alg)) ≤ trialRoom N M := by
  have a := factors_size h.1
  have b := factors_size g.1
  have q := qs_bound s g
  have c : width (T.bit true)=3 := rfl
  have u : width (num s.p)+width (encode s.v) ≤ M := by
    simp only [payload,head,Point.params,TreeIO.pair_width] at le
    omega
  change width (num s.p)+width (Private.Log.pointTree s.v) ≤ M at u
  have t : width (Private.Log.factorsTree ((s.p,1)::alg.factors)) =
      width (num s.p)+width (num 1)+1+width (Private.Log.factorsTree alg.factors)+1 := by
    change width (.pair (.pair (num s.p) (num 1)) (Private.Log.factorsTree alg.factors))=_
    rw [TreeIO.pair_width,TreeIO.pair_width]
  have one := Genus.width_num 1
  rw [show (1:ℕ).size=1 by decide] at one
  cases l <;> simp only [accepted,tree,atomTree,parent,Bool.false_eq_true,ite_false,ite_true,t,
    TreeIO.pair_width,c,TreeIO.nil_width,trialRoom] <;> omega

theorem request_size (s : Task N) (h : Point.Width s M) (b : Bool) :
    width (ScreenReport.input (if b then s.fast else false) N s.base
      (if b then s.Y else s.y) (if b then s.b else s.a)) ≤ trialRoom N M := by
  have c (v : Bool) : width (T.bit v)≤3 := by cases v <;> decide
  have a := Genus.width_num s.a
  have m := Genus.width_num s.b
  have t := Genus.width_num N
  have u := Genus.width_num s.base
  have v := Genus.width_num s.y
  have w := Genus.width_num s.Y
  rcases h with ⟨_,_,_,_,_,_⟩
  cases b <;> simp only [ScreenReport.input,TreeIO.pair_width,trialRoom,ite_true,ite_false,Bool.false_eq_true]
  · have := c false;omega
  · have := c s.fast;omega

theorem mid_size (h : proper N rat) (le : width (payload s)≤M) :
    width (mid s rat)≤trialRoom N M := by
  have a := output_bound h
  rw [mid,TreeIO.pair_width]
  unfold trialRoom
  omega

theorem last_size (l : Bool) (s : Task N) (h : proper N rat) (g : proper N alg)
    (le : width (payload s) ≤ M) :
    width (tree (last l s rat alg)) ≤ trialRoom N M := by
  unfold last
  split
  · exact result_size l s h g le
  · rw [show width (tree (.early true))=5 by rfl];unfold trialRoom;omega

end BitTape.Trial
#print axioms BitTape.Trial.cost_small
#print axioms BitTape.Trial.last_size
