module

public import BitYSourceQuota

@[expose] public section

/-! One return from a reached trial. An empty suffix response or a
successful result is terminal. Only rejection reaches the back edge. -/
namespace BitYSource.Frame
open BitXCode BitYCost BitYPublic
open BitYSetup.Field (OutcomeR)
open BitYProbeCount (frame)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateFrameInput (drive charge)
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedCounters (Calls)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
noncomputable section

variable {N raw alg cand i j k W R A C : ℕ}
  {p ρ b c x y g : T} {on : Prop} {bits : List Bool}
  {once : Input (Result N Unit)}

def state (raw alg cand : ℕ) (bits : List Bool) :=
  T.pair (num raw) (.pair (num alg) (.pair (num cand) (.bits bits)))

def skip (f n : T) := T.branch f n (.app predCode n)
def out := T.snd (.snd .arg)
def record := T.fst .outer
def retry := T.app (.snd .outer)
  (.mk (.app predCode (.fst record))
    (.mk (skip (.fst .arg) (.fst (.snd record)))
      (.mk (skip (.fst (.snd .arg)) (.fst (.snd (.snd record)))) (tail out))))
def back := T.branch .arg (.literal .nil) (isFailed out out retry)
def stop := accept (.literal failed) (.snd (.snd (.snd .arg)))
def loop := T.branch (.fst .arg) stop (.branch (.fst (.snd .arg)) stop
  (.branch (.fst (.snd (.snd .arg))) stop
    (.app (.lam back) (.app .outer (.snd (.snd (.snd .arg)))))))

theorem pred_run {n : ℕ} (h : Within p ρ (num n) i) :
    Within (.app predCode p) ρ (num (n-1)) (i+15*n.size+6) := by
  obtain ⟨m,le,ev⟩ := h
  exact Within.mono (BitYArithmetic.pred_counted ev) (by omega)

theorem skip_run {n a : ℕ} (ha : a≤1) (h : Within p ρ (num a) i)
    (u : Within b ρ (num n) j) :
    Within (skip p b) ρ (num (n-a)) (i+j+15*n.size+7) := by
  rcases Nat.eq_zero_or_pos a with eq|pos
  · subst a
    rw [num_zero] at h
    exact (h.no u).mono (by omega)
  · have eq : a=1 := by omega
    subst a
    exact (h.positive pos (pred_run u)).mono (by omega)

def env (raw alg cand : ℕ) (bits : List Bool) (g : T) := frame (state raw alg cand bits) loop g

theorem back_run {v : Event N} (hv : retain v x) (bits : List Bool)
    (wr : (raw+1).size≤W) (wa : (alg+1).size≤W) (wc : (cand+1).size≤W)
    (ih : ∀ a c t, a≤alg+1 → c≤cand+1 →
      ResultBound on loop (env raw a c t g) (run once raw a c t) (price W R A C raw a c)) :
    ResultBound on back (frame x back (env (raw+1) (alg+1) (cand+1) bits g))
      (next once raw alg cand v) (reserve W R A C raw alg cand v+45*W+140) := by
  let e := frame x back (env (raw+1) (alg+1) (cand+1) bits g)
  have a : Within .arg e x 2 := .arg
  rcases v with _|⟨z,t⟩
  · change x=.nil at hv
    subst x
    exact ⟨_,_,a.no .literal,rfl,fun _=>by omega⟩
  obtain ⟨u,rfl,hu⟩ := hv
  have old : Within record e (state (raw+1) (alg+1) (cand+1) bits) 4 := Within.outer.left
  have verdict := a.right.right
  rw [next]
  cases zed : z.outcome with
  | failed =>
    rw [zed] at hu
    obtain ⟨ha,hc⟩ := cost_le z
    obtain ⟨y,j,ev,ok,bd⟩ := ih (alg+1-(charge z).algebraic) (cand+1-(charge z).candidates)
      t (Nat.sub_le _ _) (Nat.sub_le _ _)
    have h := Within.app Within.outer.right
      ((pred_run old.left).mk ((skip_run ha a.left old.right.left).mk
        ((skip_run hc a.right.left old.right.right.left).mk (tail_run verdict)))) ev
    refine ⟨_,_,a.yes (isFailed_yes verdict hu.1 h),ok,fun paid=>?_⟩
    have le := bd paid
    rw [reserve]
    omega
  | row word =>
    rw [zed] at hu
    exact ⟨_,_,a.yes (isFailed_no (k:=0) verdict hu.1 verdict),
      ⟨_,rfl,_,_,rfl,hu,bool_bits t⟩,fun _=>by omega⟩
  | factor d cert =>
    rw [zed] at hu
    exact ⟨_,_,a.yes (isFailed_no (k:=1) verdict hu.1 verdict),
      ⟨_,rfl,_,_,rfl,hu,bool_bits t⟩,fun _=>by omega⟩

end
end BitYSource.Frame
set_option linter.hashCommand false in
#print axioms BitYSource.Frame.back_run
