module

public import BitTapeCompile
public import BitTapePorts

@[expose] public section

/-! Stack programs with fresh-bit requests. The trace contains exactly the
answers consumed, in chronological order. A deterministic step adds none. -/
namespace BitTape.Draw
variable {I J Γ Q : Type}

abbrev Rule (I Γ Q : Type) := Q → View I Γ → Bool × (Bool → Q × (I → Cmd Γ))

def pureStep (q : Q) (cmd : I → Cmd Γ) : Bool × (Bool → Q × (I → Cmd Γ)) :=
  (false, fun _ => (q,cmd))

def idle (q : Q) : Bool × (Bool → Q × (I → Cmd Γ)) :=
  pureStep q (fun _ => .stay)

def Stopped (P : Rule I Γ Q) (q : Q) : Prop := ∀ v, P q v = idle q

def step (P : Rule I Γ Q) (q : Q) (m : Store I Γ) (b : Bool) : Q × Store I Γ × List Bool :=
  let z := P q (peek m)
  let cmd := z.2 (if z.1 then b else false)
  (cmd.1,update cmd.2 m,if z.1 then [b] else [])

inductive Runs (P : Rule I Γ Q) :
    Q → Store I Γ → Q → Store I Γ → List Bool → ℕ → Prop where
  | refl (q m) : Runs P q m q m [] 0
  | single {q m r s bs} (b : Bool) (eq : step P q m b = (r,s,bs)) : Runs P q m r s bs 1
  | trans {q m r s t u a b bs cs} (x : Runs P q m r s bs a) (y : Runs P r s t u cs b) :
      Runs P q m t u (bs++cs) (a+b)
  | mono {q m r s a b bs} (x : Runs P q m r s bs a) (le : a ≤ b) : Runs P q m r s bs b

variable {P : Rule I Γ Q} {q r : Q} {m s : Store I Γ} {n : ℕ} {bs : List Bool}

theorem Runs.one (b : Bool) (ctrl : (step P q m b).1=r) (coins : (step P q m b).2.2=bs)
    (heads : ∀ i,(step P q m b).2.1 i=s i) : Runs P q m r s bs 1 :=
  .single b (Prod.ext ctrl (Prod.ext (funext heads) coins))

def wire (p : Ports I J) (P : Rule I Γ Q) : Rule J Γ Q := fun q v =>
  let z := P q (fun i => v (p.slot i))
  (z.1,fun b => ((z.2 b).1,p.put (fun _ => .stay) (z.2 b).2))

theorem wire_stopped (p : Ports I J) (st : Stopped P q) : Stopped (wire p P) q := by
  intro v
  have h : p.put (fun _ => Cmd.stay) (fun _ => Cmd.stay) = (fun _ => (Cmd.stay : Cmd Γ)) := by
    funext j
    cases e : p.owner j <;> simp [Ports.put,e]
  unfold Stopped at st
  simp only [wire,st,idle,pureStep,h]

theorem step_wire (p : Ports I J) (base : Store J Γ) (b : Bool) :
    step (wire p P) q (p.put base m) b =
      ((step P q m b).1,p.put base (step P q m b).2.1,(step P q m b).2.2) := by
  have h : (fun i => peek (p.put base m) (p.slot i)) = peek m := by
    funext i
    simp [peek]
  simp only [step,wire,h,p.update_put]

theorem Runs.wire (h : Runs P q m r s bs n) (p : Ports I J) (base : Store J Γ) :
    Runs (Draw.wire p P) q (p.put base m) r (p.put base s) bs n := by
  induction h with
  | refl => exact .refl _ _
  | single b eq => exact .single b (by rw [step_wire,eq])
  | trans _ _ x y => exact x.trans y
  | mono _ le x => exact x.mono le

def embed (P : BitTape.Rule I Γ Q) : Rule I Γ Q :=
  fun q v => (false,fun _ => P q v)

theorem embed_stopped {D : BitTape.Rule I Γ Q} (st : BitTape.Stopped D q) :
    Stopped (embed D) q := by intro v; simp only [embed,st v,idle,pureStep]

theorem embed_run {D : BitTape.Rule I Γ Q} (h : BitTape.Runs D q m r s n) :
    Runs (embed D) q m r s [] n := by
  induction h with
  | refl => exact .refl _ _
  | single eq =>
    exact .single false (congrArg (fun t : Q × Store I Γ => (t.1,t.2,([] : List Bool))) eq)
  | trans _ _ x y => exact x.trans y
  | mono _ le x => exact x.mono le

def Covers (w : Stream) (p : ℕ) : List Bool → Prop
  | [] => True
  | b::bs => w p = b ∧ Covers w (p+1) bs

theorem covers_append {w : Stream} {p : ℕ} {xs ys : List Bool} :
    Covers w p (xs++ys) ↔ Covers w p xs ∧ Covers w (p+xs.length) ys := by
  induction xs generalizing p with
  | nil => simp [Covers]
  | cons x xs ih =>
    rw [List.cons_append,Covers,Covers,ih,List.length_cons,
      show p+(xs.length+1)=p+1+xs.length by omega,and_assoc]

end BitTape.Draw
#print axioms BitTape.Draw.Runs.wire
#print axioms BitTape.Draw.embed_run
