module

public import BitTapePrivateSourceWidths

@[expose] public section

/-! Uniform size bound for replies of a stopped frame. Only a successful
trial contributes a word, independently of the number of retries. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T num)
open TreeIO (width state)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open BitYSource
open BitYSource.Kids (walk Branch)
open BitYSource.Rank (Request)
open FifthRecursiveSourceTransaction (Result)
open SmallFactorStreamedTrials (Input)
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
variable {N W U H P h m i j k : ℕ} {l : Bool} {f : Branch N} {r : Request N}
  {once : Input (Result N Unit)} {w t : List Bool} {o : Outcome N Word}

def output (N P h : ℕ) := (P+10)*(N.size+4)^h

theorem output_mono {u v : ℕ} (a : u≤v) : output N P u ≤ output N P v :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) a)

theorem output_ge : P+10≤output N P h :=
  (Nat.mul_one (P+10)).symm.le.trans (Nat.mul_le_mul_left _ (Nat.pow_pos (by omega)))

theorem output_step (a : m≤N.size+1) :
    m*output N P h + 5 + P + 1 ≤ output N P (h+1) := by
  have g := output_ge (P:=P) (h:=h) (N:=N)
  have b := Nat.mul_le_mul_right (output N P h) a
  rw [show output N P (h+1)=(N.size+4)*output N P h by
    unfold output;rw [pow_succ];ac_rfl]
  rw [Nat.succ_mul] at b
  rw [Nat.add_mul]
  omega

def Outputs (f : Branch N) (W : ℕ) :=
  ∀ (q : ℕ) (s : ZMod q), q.Prime → q.size≤3*N.size+1 →
    ∀ {w t : List Bool} {o : Outcome N Word}, f q s w=some (o,t) → width (outTree o)≤W

theorem walk_width (children : Outputs f W) (v : ℕ×ℕ) (qs : List ℕ)
    (legal : ∀ q∈qs,q.Prime ∧ q.size≤3*N.size+1)
    (hit : walk f v m qs w=some (o,t)) : width (outTree o)≤ m*W+5 := by
  induction qs generalizing m w o t with
  | nil =>
    have e : walk f v m [] w=some (.row [],w) := by cases m <;> rfl
    rw [e] at hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    exact le_trans (show width (.pair (.tag 1) .nil)≤5 by decide) (by omega)
  | cons q ps ih =>
    cases m with
    | zero =>
      change some (.failed,w)=some (o,t) at hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      rw [Nat.zero_mul]; exact (by decide : width (.pair (.tag 0) .nil)≤5)
    | succ m =>
      rw [Kids.cons] at hit
      have p := legal q List.mem_cons_self
      rcases seen : Kids.read f v q w with _|⟨z,s⟩
      · rw [seen] at hit; contradiction
      have k := children q _ p.1 p.2 seen
      rw [seen] at hit
      rw [Nat.succ_mul]
      cases z with
      | failed =>
        change some (.failed,s)=some (o,t) at hit
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
        omega
      | factor d safe =>
        change some (.factor d safe,s)=some (o,t) at hit
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
        omega
      | row head =>
        change BitYPublic.mapReply (head++·) (walk f v m ps s)=some (o,t) at hit
        rcases tail : walk f v m ps s with _|⟨z,t'⟩
        · rw [tail] at hit;contradiction
        have b := ih (fun u hu=>legal u (List.mem_cons_of_mem _ hu)) tail
        rw [tail] at hit
        cases z with
        | row rest =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
          change width (outTree (.row (head++rest) : Outcome N Word))≤_
          have eq := word_append head rest
          simp only [outTree,TreeIO.pair_width] at b k ⊢
          omega
        | _ =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
          exact b.trans (by omega)

theorem finished_width {z : Result N Unit} (room : r.params.room≤N.size+1)
    (children : Outputs r.params.child (output N P h)) {p : Trial.Plan}
    (labels : ∀ q∈Trial.labels p,q.Prime ∧ q.size≤3*N.size+1)
    (fit : width (Trial.tree p)≤P)
    (eq : Trial.finish l r p w=some (z,t)) :
    width (outTree z.outcome)≤output N P (h+1) := by
  have top := output_step (P:=P) (h:=h) room
  cases p with
  | early b =>
    unfold Trial.finish Point.declined at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact le_trans (show width (.pair (.tag 0) .nil)≤5 by decide) (by omega)
  | run a qs =>
    simp only [Trial.finish] at eq
    rcases hh : walk r.params.child a.point r.params.room qs w with _|⟨out,s⟩
    · rw [hh] at eq;contradiction
    have b := walk_width children _ qs labels hh
    rw [hh] at eq
    cases out with
    | row ws =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      change width (T.pair (.tag 1) (.pair (Log.atomTree a) (Log.wordTree ws)))≤_
      have u := plan_atom fit
      simp only [outTree,TreeIO.pair_width] at b ⊢
      omega
    | _ =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact b.trans (by omega)

theorem frame_width_result
    (charge : ∀ {w t : List Bool} {z : Result N Unit}, once w=some (z,t) → width (outTree z.outcome)≤W)
    (big : 5≤W) (hit : Frame.run once i j k w=some (o,t)) : width (outTree o)≤W := by
  induction i generalizing j k w with
  | zero =>
    change some (.failed,w)=some (o,t) at hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    exact le_trans (show width (.pair (.tag 0) .nil)≤5 by decide) big
  | succ i ih =>
    cases j with
    | zero =>
      change some (.failed,w)=some (o,t) at hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      exact le_trans (show width (.pair (.tag 0) .nil)≤5 by decide) big
    | succ j =>
      cases k with
      | zero =>
        change some (.failed,w)=some (o,t) at hit
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
        exact le_trans (show width (.pair (.tag 0) .nil)≤5 by decide) big
      | succ k =>
        rw [Frame.again] at hit
        rcases e : once w with _|⟨ev,s⟩
        · simp only [e,Frame.next] at hit; contradiction
        by_cases bad : ev.outcome.failedFlag=true
        · simp only [e,Frame.next,ite_eq_left bad] at hit
          exact ih hit
        simp only [e,Frame.next,ite_eq_right bad] at hit
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
        exact charge e

end BitTape.Private.Source
#print axioms BitTape.Private.Source.frame_width_result
#print axioms BitTape.Private.Source.finished_width
