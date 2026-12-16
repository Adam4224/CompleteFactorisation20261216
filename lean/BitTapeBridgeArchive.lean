module

public import BitTapeBridgeStages

@[expose] public section

/-! On an ordinary success the sparse solver inherits precisely the
same unread suffix as the staged public pivot reply. -/
noncomputable section
namespace BitTape.Bridge
open BitXCode (T num)
open BitTape.Compact (bin)
open BitTape.Probe.Cache (Load packet Prepared)
open Probe
open Packing
open TreeIO (width tape)
open PreHit.Main (Stage)
open ReachedVerifiedFactorOutput (Factor)
open BitYBackend (Final)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 250000
set_option maxRecDepth 42000

variable {k N W M L K J H : ℕ} {cost : ℕ→ℕ→ℕ}
  {P : Draw.Block Private.Port} {Q : Draw.Block Queue.Port}
  {D : Block Once.Port} {T' : Block Packing.Wide}
  {u w tail : List Bool} {d : Factor N}

variable [NeZero N] {l : Load k N} {x : l.D.Probes} {t : Packing.Price}

theorem archive (spec : Demand.Spec D cost) (mono : Demand.Mono cost)
    (fit : width (packet l x u) ≤ Supply.size k N) (b : BaseReady l x u)
    (short : u.length ≤ Opening.limit k N) (assembled : Prepared l x u)
    (p : (l.stage x w).Panel) (hit : Private.Capture.Panel P (packet l x u) p w W L K)
    (reply : ∀ ws suffix, p.piv=some (.row ws,suffix) → ∃ a, p.middle=a++suffix ∧
        Q.Exec (Queue.initial (packet l x u) (tags p))
          (Queue.output (N:=N) (s:=(BitPublicPivotCursor.draws (l.stage x w).D).length) (packet l x u) (.row ws)) a H ∧
        ∀ r∈ws,width (pivotTree r) ≤ M)
    (sup : Supply.Valid k N)
    (pack : ∀ (z : Final k N) (ctx : T) (M : ℕ), Packing.Valid z ctx M →
      T'.Exec (Packing.initial z ctx) (Packing.output z) (t M N z))
    (fees : ∀ z : Final k N, Supply.tariff N z+t (meter k N W M) N z ≤ J)
    (back : p.Backend d tail) :
    Cache.Enter (block P D Q T') (Cache.loaded l x u) k N w (bill cost k N W M L K H J)
      (Order.Params.data N) := by
  obtain ⟨xs,h,run,sm,hold,fitrows,scalar,_⟩ := hit
  obtain ⟨ws,suffix,arrive,marks,z,hc,ha,hs,order,paid,completed⟩ := back
  obtain ⟨a,e,read,small⟩ := reply ws suffix arrive
  let x₀ := packet l x u
  let c := Cache.output k N x₀
  have lead : W ≤ meter k N W M := by unfold meter;omega
  have xfit : width x₀ ≤ meter k N W M := fit.trans (by unfold meter;omega)
  have req := process_log (B:=Q) (M:=meter k N W M) (C:=L)
    (ps:=pivots ws) (flag:=[.bit true]) (d:=[]) spec mono c p
    (fun r hr=>(fitrows r hr).trans lead) hold
    (b.1.trans (by unfold meter;omega)) b.2 read
  have setup := sup l x u w short assembled p ws suffix arrive marks z hc
  have move := arrange_log c p ws suffix arrive marks hc ha hs setup
  have proc := finish_archive c (load x₀ p) req move
  have go := follow_up (x:=x₀) (b:=books p) (s:=bin p.start) (flag:=[.bit true]) c run proc
  have valid : Packing.Valid z x₀ (meter k N W M) := by
    apply Packing.valid p ws suffix arrive marks hc ha hs
      (fun r hr=>(fitrows r hr).trans lead) (fun r hr=>(small r hr).trans (by unfold meter;omega))
      (fun r hr=>(scalar r hr).trans lead) sm xfit
    obtain ⟨y,g,_,_,_,_,_,call,_,ready⟩ := assembled
    exact ⟨_,call,ready⟩
  have job := join_solve (x:=x₀) (c:=c) go rfl (pack z x₀ _ valid)
  refine ⟨z,localTapes c (Order.Params.data N z) [] [.bit true],xs++a,tail,d,job.mono ?_,rfl,rfl,?_,order,?_,completed⟩
  · have pay := fees z
    have sz : width x₀ ≤ Supply.size k N := fit
    have cells : (books p).cells ≤ L := hold
    unfold Private.Capture.Books.cells at cells
    simp only [List.length_singleton,bill]
    omega
  · have hz : z.call.tail=suffix := by rw [hc] <;> rfl
    exact ⟨[],by rw [List.append_nil,hz,List.append_assoc,←e,←h]⟩
  · have eq : z.call.mark=(l.stage x w).mark := by rw [hc] <;> rfl
    rw [eq]
    exact paid
end BitTape.Bridge
#print axioms BitTape.Bridge.archive
