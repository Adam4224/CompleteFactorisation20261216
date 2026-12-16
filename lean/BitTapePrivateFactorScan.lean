module

public import BitTapePrivateFactorLap

@[expose] public section

/-! Physical execution of the reached prime list in forward order.
A failed single prime stops the whole row, and factor output also
stops immediately. A nonempty multiplicity never repeats a prime call. -/
noncomputable section
namespace BitTape.Private.FactorScan
open BitXCode (T num)
open TreeIO (width state fee)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open SmallPart (Factors value)
open BitDirectPrivateSlots (Trial primes)
open BitReachedDescentCharge (perLaunchBudget)
open BitYFeasible (Small)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 2400000
variable {N W : ℕ} {fs : Factors} {rs : Records}
    {P : Draw.Block Pair.Port} {ctx : T} {src : Trial N}
    {w t : List Bool} {o : Outcome N Records}

def completed (rs : Records) : Outcome N Records → Outcome N Records
  | .failed => .failed
  | .factor d ok => .factor d ok
  | .row ws => .row (rs++ws)

theorem completed_step (rs : Records) (p : Pe) (x : Word) (z : Outcome N Records) :
    completed rs (PrivateFactorSearchLoop.consReturned p x z)=completed (rs++[(p,x)]) z := by
  cases z with
  | failed | factor => rfl
  | row => simp only [PrivateFactorSearchLoop.consReturned,completed,List.append_assoc,List.singleton_append]

def work (N W h n : ℕ) := (n+1)*tick N W h+n*perLaunchBudget N
theorem work_step (N W h n : ℕ) :
    tick N W h+perLaunchBudget N+work N W h n=work N W h (n+1) := by
  simp only [work,Nat.succ_mul]
  omega

theorem travel (serve : Entry.Served P ctx N W src) (fits : Fits N W fs rs)
    (hit : primes src fs w=some (o,t)) :
    ∃ u, w=u++t ∧ width (tree (completed rs o)) ≤ bound N W ∧
      (lap P).Travel .second (state (snapshot ctx fs rs) true) (state (tree (completed rs o)) false)
        u (work N W (width ctx) fs.length) := by
  induction fs generalizing w o rs with
  | nil =>
    rw [primes] at hit
    cases hit
    simp only [completed,List.append_nil]
    exact ⟨[],rfl,fits.done,(exit_run P ctx fits).mono (by simp [work])⟩
  | cons p fs ih =>
    rw [primes] at hit
    rcases e : src p.1 w with _|⟨v,tail⟩
    · rw [e] at hit;cases hit
    obtain ⟨prime,small,_⟩ := fits.valid p List.mem_cons_self
    obtain ⟨u,start,sz,run⟩ := serve p.1 prime small e
    have turn := lap_exec fits sz run
    rw [List.length_cons,←work_step]
    rw [e,Option.bind_some] at hit
    cases v with
    | failed =>
      cases hit
      exact ⟨u,start,sz.trans (by unfold bound;omega),turn.mono (Nat.le_add_right _ _)⟩
    | factor d ok =>
      cases hit
      exact ⟨u,start,sz.trans (by unfold bound;omega),turn.mono (Nat.le_add_right _ _)⟩
    | row x =>
      obtain ⟨⟨q,s⟩,reply,eq⟩ := Option.map_eq_some_iff.mp hit
      change (PrivateFactorSearchLoop.consReturned p x q,s)=(o,t) at eq
      cases eq
      rw [completed_step]
      obtain ⟨a,finish,le,go⟩ := ih (w:=tail) (fits.advance sz) reply
      exact ⟨u++a,by rw [start,finish,List.append_assoc],le,turn.trans go⟩

structure Params where
  N : ℕ
  W : ℕ
  h : ℕ

def scale (x : Params) := x.N.size+x.W+x.h
theorem poly : Small scale (fun x=>controller x.N x.W x.h) := by
  have c := Small.const (w:=scale)
  have n : Small scale (fun x=>x.N.size) := Small.scale.mono (fun x=>by unfold scale;omega)
  have w : Small scale Params.W := Small.scale.mono (fun x=>by unfold scale;omega)
  have v : Small scale Params.h := Small.scale.mono (fun x=>by unfold scale;omega)
  have i := (((c 8).mul n).add w).add (c 6)
  have b := ((n.mul i).add w).add (c 10)
  have f := ((b.add v).add ((c 8).mul n)).add (c 40)
  have r := (((c 4).mul f).add ((c 14).mul n)).add (c 120)
  have paid (p : T) := Elliptic.fee_small p r
  have step := ((((paid guardCode).add ((c 5).mul f)).add (paid selectCode)).add
    (paid resumeCode)).add (c 32)
  exact (((paid beginCode).add (c 1)).add ((n.add (c 1)).mul step)).add (c 1)

def exponent := poly.choose
def price (N W h n : ℕ) := (N.size+W+h+2)^exponent+n*perLaunchBudget N

theorem exec (serve : Entry.Served P ctx N W src)
    (legal : ∀ pe∈fs,pe.1.Prime ∧ 0<pe.2) (prod : value fs ≤ N)
    (hit : primes src fs w=some (o,t)) :
    ∃ u, w=u++t ∧ width (tree o) ≤ bound N W ∧
      (block P).Exec (state (input ctx fs) true) (state (tree o) false)
        u (price N W (width ctx) fs.length) := by
  have fit := first legal prod W
  obtain ⟨u,e,sz,run⟩ := travel serve fit hit
  have eq : completed [] o=o := by cases o <;> rfl
  rw [eq] at sz run
  have exec := (boot fit ctx).draw.seq (run.exit rfl)
  rw [List.nil_append] at exec
  have ctl : controller N W (width ctx) ≤ (N.size+W+width ctx+2)^exponent :=
    poly.choose_spec ⟨N,W,width ctx⟩
  have count : fs.length ≤ N.size := fit.size
  have inc := Nat.mul_le_mul_right (tick N W (width ctx)) (Nat.add_le_add_right count 1)
  exact ⟨u,e,sz,exec.mono (by unfold work price;unfold controller at ctl;omega)⟩
end BitTape.Private.FactorScan
#print axioms BitTape.Private.FactorScan.exec
