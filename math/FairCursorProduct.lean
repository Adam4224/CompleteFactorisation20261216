module

public import FairCursorLaw

@[expose] public section

/-! Astra 6.2. Two successive calls to optional native routines, including
the first rejection, measured on the actual unused binary suffix. -/
namespace FairCursorProduct
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw

def live {α : Type*} (z : Option α) : ℝ := z.elim 0 (fun _=>1)

noncomputable def hit {α : Type*} (x : α) (z : Option α) : ℝ := by
  classical
  exact if z=some x then 1 else 0

def pair (r : Reader (Option α)) (s : Reader (Option β)) : Reader (Option (α×β)) :=
  r.bind fun z=>match z with
    | none=>.done none
    | some x=>mapped s (Option.map fun y=>(x,y))

def run (p : Cursor (Option α)) (q : Cursor (Option β)) : Cursor (Option (α×β)) :=
  chain p fun z=>match z with
    | none=>pureValue none
    | some x=>fun w=>((q w).1.map (fun y=>(x,y)),(q w).2)

theorem connected {r : Reader (Option α)} {s : Reader (Option β)} {p : Cursor (Option α)}
    {q : Cursor (Option β)} (hr : fits r p) (hs : fits s q) : fits (pair r s) (run p q) := by
  apply bind_fits r p hr
  intro z
  cases z with
  | none => exact pure_fits _
  | some x => exact map_fits hs _

theorem success (r : Reader (Option α)) (s : Reader (Option β)) :
    (pair r s).mean live=r.mean live*s.mean live := by
  rw [pair,mean_bind,←mean_mul];congr 1;funext z
  cases z with
  | none => simp [mean,live]
  | some x =>
    rw [map_mean]
    simp only [live,Option.elim,one_mul]
    congr 1;funext y;cases y <;> rfl

theorem point (r : Reader (Option α)) (s : Reader (Option β)) (x : α) (y : β) :
    (pair r s).mean (hit (x,y))=r.mean (hit x)*s.mean (hit y) := by
  classical
  rw [pair,mean_bind,←mean_mul];congr 1;funext z
  cases z with
  | none => simp [hit,mean]
  | some a =>
    rw [map_mean]
    by_cases h : a=x
    · subst a
      have self : hit x (some x)=1 := by simp [hit]
      rw [self,one_mul]
      congr 1;funext v;cases v <;> simp [hit]
    · have zero (v : Option β) : hit (x,y) (v.map fun u=>(a,u))=0 := by
        cases v <;> simp [hit,h]
      have miss : hit x (some a)=0 := by simp [hit,h]
      rw [miss,zero_mul,←mean_const s 0]
      congr 1;funext v;exact zero v

end FairCursorProduct
set_option linter.hashCommand false in
#print axioms FairCursorProduct.point
