module

public import BitYLastJobs

@[expose] public section

/-! Reduce reconstruction to the public backend and, only if it
returns a row, the chronological scalar fold and final comparison. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYFlagPublic (Visit body env)
open BitYBackend (Rate Cost Final)
open BitYDispatch (ceiling)
open BitYFlag (Response)
open PrivateChronological (Row)
open LateAuxiliarySchedule (charge)
open BitPublicPaidTerminal (numericalRows)
open Filter

variable {k N : ℕ}

namespace Backend

def Calls (s : Stage k N) (start : ℕ) (rows : List (ℕ×Row N)) (a : ℕ) :=
  letI := s.v.nz
  ∀ y, Eval (body go) (env go k N s.v.n s.v.m s.d s.u s.b s.g s.x s.v.bits s.ρ) y →
    Response N N.size (source s.v) y →
    ∀ f qs p tail, source s.v=some (.row (f,qs,p),tail) →
    ∀ z : Final k N, z.start=start → z.scalars=rows → z.call.payload=p →
      z.call.archive=⟨numericalRows k N s.v.log,qs⟩ → z.call.F=f →
      Jobs z (frame s y) (a*(budget z+1))

variable {X : ℕ→Type}
def TwoCalls (step : ∀ N, X N→Stage k N) (first : ∀ N,X N→ℕ)
    (sc : ∀ N,X N→List (ℕ×Row N)) :=
  ∃ a : Cost X, Rate 0 a ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,
    Calls (step N x) (first N x) (sc N x) (a N x)



def fixedCost (z : Final k N) := subtotal z + extra z + extra z + fee k N + budget z + 1

theorem fixed_rate (late : 15≤k) :
    Rate (2*LateAuxiliarySchedule.base k) (fun N (z : Final k N)=>fixedCost z) := by
  have p : Rate (2*LateAuxiliarySchedule.base k) (fun N (z : Final k N)=>budget z) := Final.price late
  have r := (BitYBackend.Call.rows_rate late).pull fun N (z : Final k N)=>z.call
  have t := ((Rate.c 3000).left (r.size.add (Rate.c 1))).left (p.add ((Rate.c 1).widen p.sign))
  have u := t.mono (g:=fun _ z=>subtotal z) (Eventually.of_forall fun _ z=>subtotal_bound z le_rfl)
  have e := extra_rate late
  exact ((((u.add e).add e).add ((fee_rate k).widen p.sign)).add p).add ((Rate.c 1).widen p.sign)

theorem terminal (late : 15≤k) (step : ∀ N,X N→Stage k N) (first : ∀ N,X N→ℕ)
    (sc : ∀ N,X N→List (ℕ×Row N)) (fixed : ∀ N,∀ x : X N,(step N x).r=result)
    (prior : ∀ N,∀ x : X N,Prior (step N x).v (first N x) (sc N x))
    (cost : TwoCalls step first sc) : Stage.Ends step := by
  obtain ⟨a,small,h⟩ := cost
  have gap : 2*LateAuxiliarySchedule.base k < ceiling k :=
    lt_of_le_of_lt BitYFlagPublic.slack (slack late)
  obtain ⟨b,g,le,hg,up⟩ := envelope (Y:=X) gap (fixed_rate late)
  refine ⟨b,_,le,(hg.add (small.left hg)).add (small.left hg),?_⟩
  filter_upwards [h,up] with N fees bound
  intro x y ev rep reply tail eq
  obtain ⟨f,qs,p⟩ := reply
  let _ := (step N x).v.nz
  obtain ⟨z,start,rows,bits,archive,family⟩ := final_input _ (prior N x) eq
  have jobs := fees x y ev rep f qs p tail eq z start rows bits archive family
  have pr : z.call.archive.privateRows=numericalRows k N (step N x).v.log := by rw [archive]
  have hit : ∃ t,source (step N x).v=some (.row (z.call.F,z.call.archive.pivotRows,z.call.payload),t) :=
    ⟨tail,by rw [family,archive,bits]; exact eq⟩
  obtain ⟨u,c⟩ := supply (step N x) z rep hit (post_jobs rep hit pr jobs) pr
  have last := execute (k:=k) (N:=N) (ρ:=lastEnv (step N x).r y.left.left (step N x).ρ)
    (step N x).head.config (step N x).head.input c
  rw [← fixed N x] at last
  have lim := bound z
  unfold fixedCost at lim
  have l := Nat.mul_le_mul_left (a N x) (show budget z+1≤g N by omega)
  exact ⟨_,last.mono (by omega)⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.terminal
