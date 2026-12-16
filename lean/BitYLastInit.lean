module

public import BitYGuardRate
public import BitYClassProposalRate
public import BitYPrivateInitComposeRate

@[expose] public section

/-! Join the mounted limits, exact table lookup costs, retries and guard.
Only one proposal and the entered slot body require further estimates. -/
namespace BitYLast.Private
open BitXCode BitYCost BitYResume BitYBackend Filter
open BitYSparseCode hiding fee
open BitXCode (index)
open BitPrivateInitializedSlot (raw)
open BitPrivateCachedOutput (drawLimits)
open BitYPrivate (InitGeometry capTree drawLimitsPrice)
open BitYClassRetry (Attempts)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 6600000
variable {k N : ℕ} (q : Request k N)

def geometry : InitGeometry k N :=
  { nz := q.nz, n := q.n, m := q.m, dn := q.dn, dm := q.dm, data := q.D }

noncomputable def policy := capTree k N (geometry q).columns

theorem policies (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ q : Request k N, ∀ x,
      Within caps (configured q x) (policy q) ((geometry q).capsFee+160) := by
  filter_upwards [BitYPrivate.initialized_caps_counted late] with N each
  intro q x
  let e := configured q x
  have r := each (geometry q) q.p q.size q.r e (index 11) (index 10) (index 9)
    (index 8) (index 5) _ _ _ _ _ q.same q.installed
    (idx 11 (num k) (env:=e) rfl) (idx 10 (num N) (env:=e) rfl)
    (idx 9 (num q.n) (env:=e) rfl) (idx 8 (num q.m) (env:=e) rfl)
    (idx 5 (.pair BitYSetup.metadata q.payload) (env:=e) rfl)
  exact r.mono (by omega)

def Rectangles (K : ℕ) := BitYClassProposal.Boxes N (drawLimits N (raw k N)) (loaded q) K

def Trial (K : ℕ) := Attempts N (drawLimits N (raw k N)) (loaded q) K

def Loop (B : ℕ) :=
  ∀ x i, Within draw (loaded q) x i →
    ∀ a u t l, KalaiBinaryClassCursor.accepted q.rh q.grh N (drawLimits N (raw k N)) q.bits =
      (some a,t) → Represents a u → Call x (.bits q.bits) (.pair (.pair u .nil) (.bits t)) l →
      Slots q x (policy q) u (.bits t) a B

def startup (K : ℕ) :=
  let n := (drawLimits N (raw k N)).outer
  (geometry q).capsFee + drawLimitsPrice N (raw k N) + K + 30*n.size + BitYClassRetry.fee K n + 1300

theorem entered {K B : ℕ} (p : Trial q K) (h : Loop q B)
    (c : ∀ x, Within caps (configured q x) (policy q) ((geometry q).capsFee+160)) :
    Entry q (startup q K+B) := by
  obtain ⟨x,d,r⟩ := BitYClassRetry.prepare q.rh q.grh (idx 9 (num N) (env:=loaded q) rfl)
    (idx 0 (num (raw k N)) (env:=loaded q) rfl) p
  obtain ⟨z,t,u,e,o⟩ := r q.bits
  subst z
  refine ⟨x,policy q,_,_,_,_,_,d,c x,t,?_⟩
  rcases o with ⟨_,rfl⟩|⟨a,v,eq,rfl,rep⟩
  · exact Or.inl ⟨rfl,by unfold startup BitYClassRetry.prep drawLimitsPrice; dsimp only; omega⟩
  · have run := h x _ d a v _ _ (Prod.ext eq rfl) rep t
    exact Or.inr ⟨a,v,B,rfl,rep,run,by unfold startup BitYClassRetry.prep drawLimitsPrice; dsimp only; omega⟩

theorem startup_rate {f : Cost (Request k)} {a : ℝ} (late : 15≤k) (h : Rate a f) :
    Rate a (fun N q => startup q (f N q)) := by
  have c := Rate.c (X:=Request k)
  have t := BitYPrivate.private_initialization_rate (X:=Request k) late (fun _ x => geometry x)
  have u := BitYPrivate.raw_draw_outer_rate (X:=Request k) k
  have w := (c 30).left u.size
  have r := (u.left ((h.add (w.widen h.sign)).add ((c 1100).widen h.sign))).add ((c 50).widen h.sign)
  exact (((((t.widen h.sign).add h).add (w.widen h.sign)).add r).add ((c 1300).widen h.sign))

theorem initialized (late : 15≤k) (one : Prices k Trial) (loop : Prices k Loop) :
    Prices k Price := by
  apply prices
  obtain ⟨a,f,ha,fa,p⟩ := one
  obtain ⟨b,g,hb,gb,l⟩ := loop
  have r := ((startup_rate late fa).widen (le_max_left a b)).add (gb.widen (le_max_right a b))
  refine ⟨_,_,max_lt ha hb,r,?_⟩
  filter_upwards [policies late,p,l] with N c pr lr
  exact fun q => entered q (pr q) (lr q) (c q)

theorem single_tries (rect : Prices k Rectangles) : Prices k Trial := by
  obtain ⟨a,f,lt,r,each⟩ := rect
  refine ⟨a,_,lt,r.add ((BitYClassProposal.cost_rate k).widen r.sign),?_⟩
  filter_upwards [each] with n h
  exact fun q => BitYClassProposal.attempts (h q)

theorem private_costs (late : 15≤k) (rect : Prices k Rectangles) (loop : Prices k Loop) :
    Prices k Price :=
  initialized late (single_tries rect) loop

end
end BitYLast.Private
#print axioms BitYLast.Private.private_costs
