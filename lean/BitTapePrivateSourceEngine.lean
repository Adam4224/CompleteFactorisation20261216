module

public import BitTapePrivateSourceLayer
public import BitTapePrivateSourceClose

@[expose] public section

/-! A fixed recursive program realizes every charged request tree.
The polynomial charge includes the stack, dispatch and return costs. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T num)
open TreeIO (width state)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open BitYSource.Kids (read)
open FifthSourceIncidence (pointSlope)
open BitYSource.Kids (walk Branch)
open BitYSource.Rank (Request)
open FifthRecursiveSourceTransaction (Result)
open SmallFactorStreamedTrials (Input)
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
variable {N W U H P h m i j k : ℕ} {l : Bool} {f : Branch N} {r : Request N}
  {once : Input (Result N Unit)} {w t : List Bool} {o : Outcome N Word}

open BitYCost (Call)
variable {D key ctx : T} {B : Draw.Block Pair.Port} {R A C n : ℕ}

open BitYFeasible (Small)

theorem work_layer {src : Input (Outcome N Word)} {F : ℕ}
    (bits : N.size+1≤ W) (fits : output N P H≤ W) (cap : fee D N W H≤ F)
    (q : Work D B N W P F h key src n) (top : h≤ H) : Layer D B N W H P h key src n := by
  induction q with
  | @fail key g =>
    refine ⟨g.1,?_⟩
    intro w t o hit
    change some (.failed,w)=some (o,t) at hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    have big := output_ge (P:=P) (h:=0) (N:=N)
    have z : width (outTree (.failed : Outcome N Word))≤5 := by exact failed_width
    refine ⟨z.trans (by omega),?_⟩
    intro K k
    have ks : width K≤ stack W H := k
    have v : width (dispatchState (dispatchTree (.failed : Dispatched N)) K)≤5+stack W H+9 := return_width z ks
    exact (open_run g ks (v.trans (by have := g.1; have := tree_lower key;have := output_ge (N:=N) (P:=P) (h:=H);omega)) w).mono cap
  | @empty key g =>
    refine ⟨g.1,?_⟩
    intro w t o hit
    change some (.row [],w)=some (o,t) at hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    have big := output_ge (P:=P) (h:=0) (N:=N)
    have z : width (outTree (.row [] : Outcome N Word))≤5 := by exact (by decide : width (.pair (.tag 1) .nil)≤5)
    refine ⟨z.trans (by omega),?_⟩
    intro K k
    have ks : width K≤ stack W H := k
    have v : width (dispatchState (dispatchTree (.empty : Dispatched N)) K)≤5+stack W H+9 := return_width z ks
    exact (open_run g ks (v.trans (by have := output_ge (N:=N) (P:=P) (h:=H);omega)) w).mono cap
  | extend x up fuel ih => exact (ih (up.trans top)).raise up fuel
  | @serve h i j k R A U key ctx l r once rm core law next ih =>
    have ch : ChildLayer D B N W H P h ctx r.params.child U :=
      fun q s p b=>ih q s p b (by omega)
    have tick : TrialPaid B ctx r l once R A 0 P := law
    have go := layer_frame top fits rm (rm.trans bits) core tick ch
    exact go.raise le_rfl (bill_mono cap le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl)

structure Volume where
  N : ℕ
  W : ℕ
  H : ℕ
  key : T
  out : T
  bits : N.size+1≤ W
  left : width key≤ W
  right : width out≤ W
def Volume.size (x : Volume) := x.W+x.H
def Volume.cost (D : T) (x : Volume) := fee D x.N x.W x.H + finishPaid D x.key x.out

theorem small_volume (D : T) : Small Volume.size (Volume.cost D) := by
  have s := Small.scale (w:=Volume.size)
  have w : Small Volume.size Volume.W := s.mono (fun _=>Nat.le_add_right _ _)
  have h : Small Volume.size Volume.H := s.mono (fun _=>Nat.le_add_left _ _)
  have a : Small Volume.size (fun x=>width x.key) := w.mono Volume.left
  have b : Small Volume.size (fun x=>width x.out) := w.mono Volume.right
  have bits : Small Volume.size (fun x=>x.N.size) := w.mono (fun x=>(Nat.le_succ _).trans x.bits)
  have c : Small Volume.size (fun x=>continuationWidth x.W x.W) :=
    (((Small.const 8).mul w).add (w.mul (w.add (.const 1)))).add (.const 20)
  have k : Small Volume.size (fun x=>stack x.W x.H) :=
    ((((Small.const 4).mul c).add (.const 1)).mul h).add (.const 1)
  have sl : Small Volume.size (fun x=>BitYFlagGates.slopeCost x.N x.W) :=
    ((w.add (((Small.const 3).mul bits).add (.const 1))).add (.const 2)).pow _
  have e : Small Volume.size (fun x=>envelope x.N x.W (stack x.W x.H)) :=
    ((Small.const 1000).mul (((c.add k).add w).add (.const 2))).add sl
  exact ((e.add (.const 2)).pow (exponent D)).add (finish_small D a b)

theorem key_width {F : ℕ} {src : Input (Outcome N Word)}
    (wk : Work D B N W P F h key src n) : width key ≤ W := by
  induction wk with
  | fail g | empty g => exact g.1
  | extend _ _ _ ih => exact ih
  | serve _ g _ _ _ => exact g.1

theorem realize (D : T) (B : Draw.Block Pair.Port) : ∃ d, Price D B (program D B) d := by
  obtain ⟨d,pay⟩ := small_volume D
  refine ⟨d,?_⟩
  intro N W P H n key src bits fits wk w t o hit
  have key_le := key_width wk
  have u := pay ⟨N,W,H,key,key,bits,key_le,key_le⟩
  have q : fee D N W H ≤ (W+H+2)^d := (Nat.le_add_right _ (finishPaid D key key)).trans u
  obtain ⟨b,ev⟩ := (work_layer bits fits q wk le_rfl).2 hit
  obtain ⟨coins,e,go⟩ := halt_paid (ev .nil (by rw [TreeIO.nil_width];unfold stack;omega))
  have v := pay ⟨N,W,H,key,outTree o,bits,key_le,b.trans fits⟩
  have l : finishPaid D key (outTree o) ≤ (W+H+2)^d := (Nat.le_add_left _ (fee D N W H)).trans v
  exact ⟨coins,e,b.trans fits,go.mono (Nat.add_le_add_left l _)⟩

end BitTape.Private.Source
#print axioms BitTape.Private.Source.realize
