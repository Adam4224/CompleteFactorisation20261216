module

public import BitYSourcePrepare

@[expose] public section

/-! Uniform receipts for either form of a scheduled frame. -/
namespace BitYSource.Rank
open BitXCode BitYCost BitYPublic
open BitYProbeCount (frame input_eq fstFast sndFast)
open BitYFeasible (Small Fast Num)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateBudgetedRank (Strip)
open BitYBackend (Rate Cost)
open Floor.Strip (tree size)
open BitCantorBudgetedTrial (execute)
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 26000
noncomputable section

variable {N i j k l U V W M K L D : ℕ} {P Q B ρ x y z t : T} {bits : List Bool}
  {on : Prop} {fee : ReportFee}

open BitYArithmetic (powStepCost powCost)
open BitYPre (pow_apply le_apply succ_apply size_apply)
namespace Region
variable {a : Region N} {p s : ℕ} {child : Kids.Branch N} {g : T}

structure Width (a : Region N) (M : ℕ) : Prop where
  q : a.Q.size ≤ M
  r : a.r.size ≤ M
  n : a.n ≤ M
  w : a.W ≤ M
  k : a.K ≤ M
  bad : a.bad.natAbs.size≤N.size^3+1

def capacity (N M : ℕ) := 15*M+10*N.size+12
theorem roomy (N M : ℕ) : M≤capacity N M := by unfold capacity; omega

def overhead (N M : ℕ) := 100*M+100*N.size+2*(M*powStepCost (M+1))+2000
def scale (D N M W : ℕ) (l : Bool) := basePrice D N (capacity N M) W l

theorem power_bound {c : ℕ} (h : c≤M) : powCost 2 c≤ M*powStepCost (M+1)+18 := by
  unfold powCost powStepCost
  rw [Nat.size_pow,max_eq_right (by omega : 1≤c+1)]
  have h₁ := (BitYPre.size_self c).trans h
  gcongr

theorem prep_bound {c : ℕ} (h : l≤M) (g : c≤M) : prepFee N l c + 12 ≤ overhead N M := by
  have h₁ := power_bound h
  have h₂ := power_bound g
  have h₃ := BitYPre.size_self c
  have h₄ := BitYPre.size_self N.size
  unfold prepFee overhead
  omega

def invoke (B : T) (l : Bool) (H P S C G R : T) :=
  T.app (.lam (runBody B l)) (.mk (.app (.lam (if l then inner else outer))
    (.mk H (.mk P (.mk S (.mk C G))))) R)

def innerCount (b : BitPrivateInternalInput.Params) :=
  localCount b.rational (2^b.cut) (2^b.lower) b.raw b.algebraic b.high

theorem inner_call {b : BitPrivateInternalInput.Params} {s : ℕ}
    {H P S C G R : T} {i₁ i₂ i₃ i₄ i₅ i₆ : ℕ}
    (reader : ReportSpec B fee) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rep : RFrame b y) (calls : Kids.Ready on child g W K)
    (cost : on → Point.Model fee D)
    (valid : on → a.Width M) (bw : on → FrameWidth b M)
    (hp : on → p.size ≤ 3*N.size+1) (room : on → b.room≤N.size+1)
    (hs : on → s.size ≤ 3*N.size+1)
    (u : Within H ρ a.header i₁) (x : Within P ρ (num p) i₂)
    (z : Within S ρ (num s) i₃) (v : Within C ρ y i₄) (j : Within G ρ g i₅)
    (r : Within R ρ (.bits bits) i₆) :
    Frame.ResultBound on (invoke B true H P S C G R) ρ
      (transform (BitPrivateInternalInput.live rh grh execute N p a.Q a.r s b a.F a.bad child) Prod.snd bits)
      (i₁+i₂+i₃+i₄+i₅+i₆+overhead N M+
        scale D N M W true*innerCount b + b.candidates*((N.size+1)*K)) := by
  have ready : (a.internal p s child g b).Good on (capacity N M) W K := by
    refine ⟨calls,fun h=>(valid h).bad,room,fun h=>?_⟩
    have ⟨hq,hr,hn,hW,hK,_⟩ := valid h
    have ⟨hM,hV,hy,hb,_,ht,_,_,_⟩ := bw h
    have pp := hp h
    have ss := hs h
    simp only [Request.sized,internal,size,capacity,Nat.size_pow]
    omega
  obtain ⟨out,i,go,ok,bd⟩ := run_body (raw:=b.raw) (alg:=b.algebraic)
    (cand:=b.candidates) reader ready cost rh grh true
    (fun h=> (bw h).raw.trans (roomy N M))
    (fun h=> (bw h).algebraic.trans (roomy N M))
    (fun h=> (bw h).candidates.trans (roomy N M)) bits ρ
  rw [int_trial] at ok
  have run := inner_run rep a p s child g ρ
  have prep := Within.app .lam (u.mk (x.mk (z.mk (v.mk j)))) run
  refine ⟨_,_,Within.app .lam (prep.mk r) go,ok,fun paid=>?_⟩
  have le := bd paid
  have f := prep_bound (N:=N) (bw paid).lower (bw paid).cut
  unfold charge at le
  change i ≤ scale D N M W true*innerCount b + b.candidates*((N.size+1)*K) at le
  omega

def outerCount (b : BitPrivateTopInput.Params) :=
  localCount b.rational b.target b.base b.raw b.algebraic true

theorem outer_call {b : BitPrivateTopInput.Params} {m : ZMod p}
    {H P S C G R : T} {i₁ i₂ i₃ i₄ i₅ i₆ : ℕ}
    (reader : ReportSpec B fee) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rep : RTop b y) (calls : Kids.Ready on child g W K)
    (cost : on → Point.Model fee D)
    (valid : on → a.Width M) (bw : on → TopWidth b M)
    (hp : on → p.size ≤ 3*N.size+1) (hs : on → m.val.size ≤ 3*N.size+1)
    (u : Within H ρ a.header i₁) (x : Within P ρ (num p) i₂)
    (z : Within S ρ (num m.val) i₃) (v : Within C ρ y i₄) (j : Within G ρ g i₅)
    (r : Within R ρ (.bits bits) i₆) :
    Frame.ResultBound on (invoke B false H P S C G R) ρ
      (Frame.run (BitPrivateTopInput.trial rh grh execute N p a.Q a.r m b a.F a.bad child) b.raw b.algebraic b.candidates bits)
      (i₁+i₂+i₃+i₄+i₅+i₆+overhead N M+
        scale D N M W false*outerCount b + b.candidates*((N.size+1)*K)) := by
  have ready : (a.top p m.val child g b).Good on (capacity N M) W K := by
    refine ⟨calls,fun h=>(valid h).bad,fun _=>le_rfl,fun h=>?_⟩
    have ⟨hq,hr,hn,hW,hK,_⟩ := valid h
    have ⟨hM,hV,hy,hb,ht,_,_,_⟩ := bw h
    have pp := hp h
    have ss := hs h
    simp only [Request.sized,top,size,capacity]
    omega
  obtain ⟨out,i,go,ok,bd⟩ := run_body (raw:=b.raw) (alg:=b.algebraic)
    (cand:=b.candidates) reader ready cost rh grh false
    (fun h=> (bw h).raw.trans (roomy N M))
    (fun h=> (bw h).algebraic.trans (roomy N M))
    (fun h=> (bw h).candidates.trans (roomy N M)) bits ρ
  rw [top_trial] at ok
  have run := outer_run rep a p m.val child g ρ
  have prep := Within.app .lam (u.mk (x.mk (z.mk (v.mk j)))) run
  refine ⟨_,_,Within.app .lam (prep.mk r) go,ok,fun paid=>?_⟩
  have le := bd paid
  have f := prep_bound (N:=N) (l:=0) (c:=0) (Nat.zero_le M) (Nat.zero_le M)
  unfold charge at le
  change i ≤ scale D N M W false*outerCount b + b.candidates*((N.size+1)*K) at le
  omega

end Region
end
end BitYSource.Rank
set_option linter.hashCommand false in
#print axioms BitYSource.Rank.Region.inner_call
