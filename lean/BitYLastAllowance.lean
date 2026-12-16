module

public import BitYLastPost

@[expose] public section

/-! Discharge the selector allowance in the reconstruction comparison.
A uniform bound on row widths follows from the existing row count. -/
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

def Tail (s : Stage k N) (start : ℕ) (rows : List (ℕ×Row N)) (a : ℕ) :=
  letI := s.v.nz
  ∀ y, Eval (body go) (env go k N s.v.n s.v.m s.d s.u s.b s.g s.x s.v.bits s.ρ) y →
    Response N N.size (source s.v) y →
    ∀ f qs p tail, source s.v=some (.row (f,qs,p),tail) →
    ∀ z : Final k N, z.start=start → z.scalars=rows → z.call.payload=p →
      z.call.archive=⟨numericalRows k N s.v.log,qs⟩ → z.call.F=f →
      post s y z (a*(budget z+1))

variable {X : ℕ→Type}
def AfterSelection (step : ∀ N, X N→Stage k N) (first : ∀ N,X N→ℕ)
    (sc : ∀ N,X N→List (ℕ×Row N)) :=
  ∃ a : Cost X, Rate 0 a ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,
    Tail (step N x) (first N x) (sc N x) (a N x)



theorem subtotal_bound (z : Final k N) {w : ℕ} (h : z.call.rows.size ≤ w) :
    subtotal z ≤ 3000*(w+1)*(budget z+1) := by
  have paid : z.call.rows ≤ budget z := by
    unfold budget BitPublicBackendReserve.budget BitYBackend.Call.rows
    dsimp only
    omega
  let a := z.call.archive.privateRows.length
  let b := z.call.archive.pivotRows.length
  change a+b≤budget z at paid
  change (a+b).size≤w at h
  have m := (Nat.size_le_size (Nat.le_add_right a b)).trans h
  have n := (Nat.size_le_size (Nat.le_add_left b a)).trans h
  have p := Nat.mul_le_mul_left a m
  have q := Nat.mul_le_mul_left b n
  have r := Nat.mul_le_mul_left w paid
  rw [Nat.mul_add w] at r
  rw [Nat.mul_comm w a,Nat.mul_comm w b] at r
  change selection a b+80 ≤ _
  unfold selection orderedFee sideFee measure BitYPre.rangeCost
  nlinarith only [paid,p,q,r,Nat.zero_le w]

theorem prepay (late : 15≤k) (step : ∀ N,X N→Stage k N) (first : ∀ N,X N→ℕ)
    (sc : ∀ N,X N→List (ℕ×Row N)) (t : AfterSelection step first sc) :
    Reconstruction step first sc := by
  have gap : 2*LateAuxiliarySchedule.base k < BitYDispatch.ceiling k :=
    lt_of_le_of_lt BitYFlagPublic.slack (slack late)
  have r := (BitYBackend.Call.rows_rate late).pull fun N (z : Final k N)=>z.call
  obtain ⟨_,f,_,small,le⟩ := envelope (Y:=X) gap r.double
  obtain ⟨a,b,c⟩ := t
  refine ⟨_,((Rate.c 3000).left (small.size.add (Rate.c 1))).add b,?_⟩
  filter_upwards [le,c] with N up run
  intro x y ev rep F qs p tail eq z start rows bits ar family
  let _ := (step N x).v.nz
  have h := run x y ev rep F qs p tail eq z start rows bits ar family
  have pr : z.call.archive.privateRows=numericalRows k N (step N x).v.log := by rw [ar]
  have hit : ∃ t,source (step N x).v=some (.row (z.call.F,z.call.archive.pivotRows,z.call.payload),t) :=
    ⟨tail,by rw [family,ar,bits]; exact eq⟩
  obtain ⟨u,done⟩ := supply (step N x) z rep hit h pr
  exact ⟨u,done.mono (by rw [Nat.add_mul]; exact Nat.add_le_add (subtotal_bound z
    (Nat.size_le_size (up z))) le_rfl)⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.prepay
