module

public import BitYSourceHeader
public import BitYSourceSlot
public import BitYPrivateGate

@[expose] public section

/-! One launch after slot selection. The branch closure contains the
tape form, while the top call reads the original sampled form. -/
namespace BitYSource.Start
open BitXCode BitYCost
open BitXCode (index)
open BitYPublic (RReply RWord)
open BitYProbeCount (frame)
open BitYPrivate (frameN lamN)
open BitYSetup.Field.Guard (Input tree)
open BitYBackend (Rate Cost)
open BitPrivateRecursiveInput (Schedule)
open BitPrivateTopInput (Params slope)
open BitYPre (size_apply indexed)
open BitYFlagGates (slopeCost)
open MainRoutedSchedule (route)
open BitPrivateSinglePrime (slot)
open BitYSource.Forms (region header header_run divider slope_run)
open BitYSource.Rank.Region (overhead scale outerCount outer_call invoke)
open BitYSource.Climb (Support toll amount)
open BitYSource.Frame (ResultBound)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 26000
noncomputable section

variable {N p i j k l n W M D : ℕ} {P A B ρ x y z t v u w η : T} {on : Prop} {s : Input}
  {bad : ℤ} {bits : List Bool} {top : Fin 5→Params} {S : Schedule} {b : Fin 5}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {fee : ReportFee}

structure Ready (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N : ℕ) (s : Input) (bad : ℤ) (top : Fin 5→Params) (S : Schedule)
    (u v : T) (M W : ℕ) : Prop where
  width : (region N bad false s).Width M
  fetch : ∀ i : Fin 5, ∃ y, Call u (num i.val) y M ∧ RTop (top i) y
  limit : ∀ i, TopWidth (top i) M
  children : Support rh grh (region N bad true s) S v M W

theorem fetch (r : RTable top u)
    (ok : on → Ready rh grh N s bad top S u v M W) (b : Fin 5) :
    ∃ y i, Call u (num b.val) y i ∧ RTop (top b) y ∧ (on→i≤M) := by
  by_cases h : on
  · obtain ⟨z,w,r⟩ := (ok h).fetch b
    exact ⟨z,_,w,r,fun _=>le_rfl⟩
  obtain ⟨z,w,r⟩ := r b _ rfl
  obtain ⟨i,w⟩ := BitYBird.call_exists w
  exact ⟨z,_,w,r,fun h'=>False.elim (h h')⟩

def branch (B : T) :=
  let d := fun l=>header l (index 11) (index 6) (index 10) (index 9)
    (index 5) (index 4) (index 3)
  let k := T.app sizeCode (.app sizeCode (index 11))
  let g := T.mk (.literal (Climb.gate true)) (.mk k (.mk T.arg.snd
    (.mk (.literal (Climb.loop B)) (.mk (d true) (index 7)))))
  invoke B false (d false) (index 2) (divider (index 2) (index 10) (index 9))
    (.app (index 8) T.arg.fst) g (index 1)

def context (B : T) (N : ℕ) (s : Input) (bad : ℤ) (u v : T) (p : ℕ) (bits : List Bool)
    (b : Fin 5) (x y ρ : T) :=
  frame (Choose.packet b) (branch B)
    (frameN (.app (.lam (branch B)) (Choose.pick (index 10) (index 1)))
      [x,y,num N,num s.Q,num s.r,u,v,num s.n,s.v,tree s.xs,integer bad,num p,.bits bits] ρ)

def setup (N M : ℕ) := 100*N.size + 100*M + 1500 + slopeCost N (M+M) + overhead N M
def charge (D N M W : ℕ) (top : Fin 5→Params) (S : Schedule) (b : Fin 5) :=
  setup N M + scale D N M W false*outerCount (top b) +
    (top b).candidates*((N.size+1)*(toll N M+amount D N M W S N.size.size (route b)))

theorem start (reader : ReportSpec B fee) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (one : s.N=1) (r : RTable top u) (rs : RSchedule S v) (cost : on → Point.Model fee D)
    (good : on → Ready rh grh N s bad top S u v M W) (pos : on → p.Prime ∧ p≤N)
    (b : Fin 5) (bits : List Bool) (x y ρ : T) :
    ResultBound on (branch B) (context B N s bad u v p bits b x y ρ)
      (SmallFactorStreamedTrials.transform (BitPrivateSinglePrime.source rh grh
        BitCantorBudgetedTrial.execute N p s.Q s.r b (top b) S s.f s.xs bad) Prod.snd bits)
      (charge D N M W top S b) := by
  let e := context B N s bad u v p bits b x y ρ
  have sel : Within .arg e (Choose.packet b) 2 := .arg
  have main := indexed 11 (ρ:=e) (x:=num N) rfl
  have hQ := indexed 10 (ρ:=e) (x:=num s.Q) rfl
  have hr := indexed 9 (ρ:=e) (x:=num s.r) rfl
  have table := indexed 8 (ρ:=e) (x:=u) rfl
  have schedule := indexed 7 (ρ:=e) (x:=v) rfl
  have d := indexed 6 (ρ:=e) (x:=num s.n) rfl
  have f := indexed 5 (ρ:=e) (x:=s.v) rfl
  have xs := indexed 4 (ρ:=e) (x:=tree s.xs) rfl
  have hb := indexed 3 (ρ:=e) (x:=integer bad) rfl
  have hp := indexed 2 (ρ:=e) (x:=num p) rfl
  have hbits := indexed 1 (ρ:=e) (x:=T.bits bits) rfl
  obtain ⟨cfg,k₁,load,rep,cost₁⟩ := fetch r good b
  have pp (h : on) : p.size ≤ 3*N.size+1 := (Nat.size_le_size (pos h).2).trans (by omega)
  have small (h : on) : (slope p s.Q s.r).val.size≤3*N.size+1 := by
    have : NeZero p := ⟨(pos h).1.ne_zero⟩
    exact (Nat.size_le_size (ZMod.val_lt _).le).trans (pp h)
  obtain ⟨k₂,sl,cost₂⟩ := slope_run (N:=N) (M:=M) hp hQ hr
    (fun paid=>⟨(pos paid).1,(pos paid).2,(good paid).width.q,(good paid).width.r⟩)
  have hd := fun l=>header_run l one main d hQ hr f xs hb
  have depth := size_apply (size_apply main)
  have cap : N.size.size+route b≤N.size.size+5 := Nat.add_le_add_left (Choose.route_le b) _
  have child := Climb.launch_ready reader rh grh rs cost (fun paid=>(good paid).children) cap
  have make := (Within.literal (y:=Climb.gate true)).mk (depth.mk (sel.right.mk
    ((Within.literal (y:=Climb.loop B)).mk ((hd true).mk schedule))))
  obtain ⟨out,t,go,ok,bd⟩ := outer_call reader rh grh rep child cost
    (fun paid=>(good paid).width) (fun paid=>(good paid).limit b) pp small
    (hd false) hp sl (load.run table sel.left) make hbits
  refine ⟨_,_,go,ok,fun paid=>?_⟩
  have a₀ := cost₁ paid
  have a₁ := cost₂ paid
  have a₂ := bd paid
  have a₃ : s.n≤M := (good paid).width.n
  have a₄ := BitYPre.size_self N.size
  unfold charge setup
  omega

end
end BitYSource.Start
set_option linter.hashCommand false in
#print axioms BitYSource.Start.start
