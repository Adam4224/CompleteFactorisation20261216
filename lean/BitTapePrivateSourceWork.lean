module

public import BitTapePrivateSourceOutput
public import BitYSourcePrimeRate

@[expose] public section

/-! A derivation specifies the exact child keys and costs. The depth
bound is separate from the count of retries. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T num)
open TreeIO (width state)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open BitYSource.Frame (run)
open BitYSource.Kids (walk Branch)
open BitYSource.Rank (Request)
open FifthRecursiveSourceTransaction (Result)
open SmallFactorStreamedTrials (Input)
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
variable {N W U H P h m i j k : ℕ} {l : Bool} {f : Branch N} {r : Request N}
  {once : Input (Result N Unit)} {w t : List Bool} {o : Outcome N Word}

open BitYCost (Call)
open BitYBackend (Rate Cost)
open Filter
variable {D key ctx : T} {B : Draw.Block Pair.Port} {R A C n F : ℕ}

def Ticket (B : Draw.Block Pair.Port) (ctx : T) (r : Request N) (l : Bool)
    (once : Input (Result N Unit)) (R A W : ℕ) : Prop :=
  ∀ {w t : List Bool} {z : Result N Unit}, once w=some (z,t) →
    ∃ (p : Trial.Plan) (u s : List Bool), w=u++s ∧ Trial.finish l r p s=some (z,t) ∧
      (∀ q∈Trial.labels p,q.Prime ∧ q.size≤3*N.size+1) ∧ width (Trial.tree p)≤ W ∧
      B.Exec (state (Trial.request ctx r) true) (state (Trial.tree p) false) u
        (R+BitYSource.Frame.expense A 0 (some (z,t)))

def bill (F R A U raw alg cand room : ℕ) :=
  F + ((raw+1)*F+raw*R+alg*A+cand*((room+1)*(U+2*F)))

inductive Work (D : T) (B : Draw.Block Pair.Port) (N W P F : ℕ) :
    ℕ → T → Input (Outcome N Word) → ℕ → Prop where
  | fail {key : T} (g : Boundary D key (.failed : Dispatched N) W) :
      Work D B N W P F 0 key (SmallFactorStreamedTrials.ret .failed) F
  | empty {key : T} (g : Boundary D key (.empty : Dispatched N) W) :
      Work D B N W P F 0 key (SmallFactorStreamedTrials.ret (.row [])) F
  | extend {h i n j : ℕ} {key : T} {src : Input (Outcome N Word)}
      (a : Work D B N W P F h key src n) (u : h≤ i) (v : n≤ j) :
      Work D B N W P F i key src j
  | serve {h i j k R A U : ℕ} {key ctx : T} {l : Bool} {r : Request N} {once : Input (Result N Unit)}
      (room : r.params.room≤ N.size+1)
      (core : Boundary D key (.frame ctx r i j k) W)
      (law : Ticket B ctx r l once R A P)
      (next : ∀ (q : ℕ) (s : ZMod q), q.Prime → q.size≤3*N.size+1 →
        Work D B N W P F h (childRequest ctx q s) (r.params.child q s) U) :
      Work D B N W P F (h+1) key (run once i j k)
        (bill F R A U i j k r.params.room)

def Done (B : Draw.Block Pair.Port) (N W : ℕ) (key : T) (src : Input (Outcome N Word)) (n : ℕ) :=
  ∀ {w t : List Bool} {o : Outcome N Word}, src w=some (o,t) →
    ∃ a, w=a++t ∧ width (outTree o)≤ W ∧
      B.Exec (state key true) (state (outTree o) false) a n

def Price (D : T) (B : Draw.Block Pair.Port) (J : Draw.Block Pair.Port) (d : ℕ) :=
  ∀ {N W P H n : ℕ} {key : T} {src : Input (Outcome N Word)},
    N.size+1≤ W → output N P H≤ W →
    Work D B N W P ((W+H+2)^d) H key src n →
    Done J N W key src (n+(W+H+2)^d)

theorem boundary_fail {key D : T} (kw : width key≤ W) (ev : Call D key .nil W) :
    Boundary D key (.failed : Dispatched N) W := by
  have z := tree_lower key
  exact ⟨kw,(show width .nil=1 from rfl).le.trans (z.trans kw),ev⟩

theorem bill_mono {a b c r F' R' A' U' a' b' c' r' : ℕ}
    (x : F≤ F') (y : R≤ R') (z : A≤ A') (w : U≤ U') (l : a≤ a') (j : b≤ b')
    (k : c≤ c') (m : r≤ r') : bill F R A U a b c r≤ bill F' R' A' U' a' b' c' r' := by
  unfold bill
  gcongr

theorem private_depth {X : ℕ→Type} : Rate (X:=X) 0 (fun N _=>N.size.size+1) :=
  Rate.bits.size.add (.c 1)

theorem private_output {X : ℕ→Type} {p : Cost X} (v : Rate 0 p) :
    Rate 0 (fun N x=>output N (p N x) (N.size.size+1)) := by
  have pow : Rate (X:=X) 0 (fun N _=>(N.size+4)^N.size.size) := by
    have g : Rate (X:=X) 0 (fun N _=>LateInternalOverhead.multiplier N) :=
      Rate.small LateInternalOverhead.multiplierRate
    refine g.mono (Eventually.of_forall fun N _=>Nat.pow_le_pow_left ?_ _)
    nlinarith
  simp only [output,pow_succ]
  exact (v.add (.c 10)).left (pow.left (Rate.bits.add (.c 4)))

end BitTape.Private.Source
#print axioms BitTape.Private.Source.Price
#print axioms BitTape.Private.Source.private_output
