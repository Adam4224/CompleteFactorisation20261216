module

public import LiteralIntervalRetry
public import SharedKalaiPrecision

@[expose] public section

/-! Astra 6.2. The three actual finite factored-interval draws and
the subsequent offset select a proved joint atom on one fair cursor.
All four rejections and the printed d-dependent thinning are retained. -/
namespace FairRectangleLaw
open FairStoppedSuffix FairStoppedSuffix.Reader FairFactoredInterval KalaiPhysicalFactored
open KalaiBinaryClassCursor KalaiDyadicProposal KalaiFactoredBits

def next {α β : Type*} (a : Reader (Option α)) (f : α→Reader (Option β)) :=
  a.bind fun z=>z.elim (.done none) f

def lists (lo hi : ℕ) (L : Limits) := trials (trial lo hi L.blocks L.chain) L.inner
abbrev Point := List ℕ × List ℕ × List ℕ × ℕ

def front (K i j : ℕ) (L : Limits) : Reader (Option Point) :=
  next (lists (2^i) (bandUpper i) L) fun d=>
  next (lists (2^j) (bandUpper j) L) fun u=>
  next (lists 1 (2^(K-2*i-j)) L) fun v=>
  next (FairKalaiIndex.choose (2^(i+1)) L.blocks) fun b=>
    .done (if b+1≤d.prod then some (d,u,v,b) else none)

def pay (d u v b : ℕ) : Option Point→ℝ
  | none=>0
  | some (D,U,V,h)=>if D.prod=d ∧ U.prod=u ∧ V.prod=v ∧ h=b then 1 else 0

private theorem pass {α β : Type*} (a : Reader (Option α)) (f : α→Reader (Option β))
    (score : Option β→ℝ) (zero : score none=0) (pred : α→Prop) [DecidablePred pred]
    (c : ℝ) (ok : ∀x,(f x).mean score=(if pred x then c else 0)) :
    (next a f).mean score=(a.mean (fun z=>z.elim 0 (fun x=>if pred x then 1 else 0)))*c := by
  rw [next,mean_bind,←mean_mul]
  congr 1
  funext z
  cases z with
  | none => simp [mean,zero]
  | some x => by_cases q : pred x <;> simp [ok,q]

theorem atom (K i j : ℕ) (L : Limits) (d u v b : ℕ) (offset : b<2^(i+1)) (keep : b+1≤d) :
    (front K i j L).mean (pay d u v b)=
      (lists (2^i) (bandUpper i) L).mean (hit d)*
       ((lists (2^j) (bandUpper j) L).mean (hit u)*
       ((lists 1 (2^(K-2*i-j)) L).mean (hit v)*cappedIndexMass (2^(i+1)) L.blocks)) := by
  classical
  let rD:=lists (2^i) (bandUpper i) L
  let rU:=lists (2^j) (bandUpper j) L
  let rV:=lists 1 (2^(K-2*i-j)) L
  let rB:=FairKalaiIndex.choose (2^(i+1)) L.blocks
  let e:=pay d u v b
  let keepB(D U V:List ℕ) (h:ℕ) : Reader (Option Point):=.done (if h+1≤D.prod then some (D,U,V,h) else none)
  have coin (D U V : List ℕ) : (next rB (keepB D U V)).mean e=
      if D.prod=d ∧ U.prod=u ∧ V.prod=v then cappedIndexMass (2^(i+1)) L.blocks else 0 := by
    rw [next,mean_bind,FairKalaiIndex.law _ (Nat.pow_pos (by decide)) _]
    have term (h : ℕ) : ((some h).elim (.done none) (keepB D U V)).mean e=
        if h=b ∧ D.prod=d ∧ U.prod=u ∧ V.prod=v then 1 else 0 := by
      by_cases range : h+1≤D.prod <;> simp only [Option.elim,keepB,e,pay,mean,if_pos,if_neg,range]
      all_goals split_ifs <;> simp_all
    simp_rw [term]
    by_cases ok : D.prod=d ∧ U.prod=u ∧ V.prod=v <;>
      simp [ok,e,pay,mean,Finset.mem_range.mpr offset]
  have hhit (z : Option (List ℕ)) (x : ℕ) :
      z.elim (0:ℝ) (fun fs=>if fs.prod=x then 1 else 0)=hit x z := by cases z <;> rfl
  have vEq (D U:List ℕ) : (next rV (fun V=>next rB (keepB D U V))).mean e=
      if D.prod=d ∧ U.prod=u then rV.mean (hit v)*cappedIndexMass (2^(i+1)) L.blocks else 0 := by
    rw [pass _ _ _ rfl (fun V=>V.prod=v) (if D.prod=d ∧ U.prod=u then cappedIndexMass (2^(i+1)) L.blocks else 0)
      (fun V=>by rw [coin];split_ifs <;> simp_all)]
    simp_rw [hhit];split_ifs <;> simp
  have uEq (D:List ℕ) : (next rU (fun U=>next rV (fun V=>next rB (keepB D U V)))).mean e=
      if D.prod=d then rU.mean (hit u)*(rV.mean (hit v)*cappedIndexMass (2^(i+1)) L.blocks) else 0 := by
    rw [pass _ _ _ rfl (fun U=>U.prod=u) (if D.prod=d then rV.mean (hit v)*cappedIndexMass (2^(i+1)) L.blocks else 0)
      (fun U=>by rw [vEq];split_ifs <;> simp_all)]
    simp_rw [hhit];split_ifs <;> simp
  change (next rD (fun D=>next rU (fun U=>next rV (fun V=>next rB (keepB D U V))))).mean e=_
  rw [pass _ _ _ rfl (fun D=>D.prod=d) _ uEq]
  simp_rw [hhit]
  rfl
end FairRectangleLaw
set_option linter.hashCommand false in
#print axioms FairRectangleLaw.atom
