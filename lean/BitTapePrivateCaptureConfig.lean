module

public import BitTapePrivateEntryGeometry
public import BitTapePrivateCaptureData
public import BitTapePublicArrival
public import BitYPrivateInitComposeRate
public import BitYPublicPlanRate

@[expose] public section

/-! Regenerate the three kinds of stopping counters from the retained
packet. All five visit counters are materialized in the order expected by
the private scan. The header uses the resident main field. -/
noncomputable section
namespace BitTape.Private.Capture.Config
open BitXCode (T num)
open BitYCost (Call Within)
open BitYBackend (Rate)
open BitYPrivate (InitGeometry initializedCaps initialized_caps_counted initialized_caps_composed_rate
  visit_counter_call capTree counterPrice raw_width_rate caps_visit_width_rate caps_launch_width_rate
  caps_rows_width_rate initialized_columns_size_rate counter_apply_rate)
open BitTape.Probe.Cache (packet Prepared Load objectCode context entry allowance)
open BitTape.Opening (limit)
open BitPublicAttempt (mainIndex auxiliaryIndex)
open BitPrivateInitializedSlot (raw caps columns)
open BitTape.Private.Entry (geom qVal rVal scheduleKey number nVal)
open BitYPublic.Plan (rawCost raw_run)
open Genus (width_num)
open TreeIO (width)
open Filter
open BitDenseSeededWatchdog (exactForm)
set_option maxHeartbeats 3500000
set_option maxRecDepth 40000
set_option synthInstance.maxSize 150000
set_option autoImplicit false
variable {k N : ℕ}

def get (i : ℕ) := T.app (.fst .arg) (.literal (num i))
def arrange := T.mk (.literal BitYVisit.select)
  (.mk (get 0) (.mk (get 1) (.mk (get 2) (.mk (get 3) (get 4)))))
def put := T.mk arrange (.mk (.fst (.snd .arg)) (.fst (.snd (.snd .arg))))
def mVal := T.arg.snd.fst.snd.snd.fst
def info := T.mk (.literal BitYSetup.metadata) (.fst (.snd .arg))
def load := initializedCaps scheduleKey number nVal mVal info
def extract := T.mk (.app (.app (BitYPublic.Plan.code BitYPublic.Plan.quota) scheduleKey) number)
  (.mk (.app (.lam put) load) (.mk qVal rVal))
def code := T.pair (.app (.lam extract) (.app (.literal objectCode) .arg)) .nil

theorem put_ok (k N c : ℕ) (ρ : T) :
    Within put (TreeIO.frame put (capTree k N c) ρ) (config (caps k N c)) (5*counterPrice k N+100) := by
  have v : Within .arg (TreeIO.frame put (capTree k N c) ρ) (capTree k N c) 2 := .arg
  have i (j : Fin 5) := (visit_counter_call k N j).run v.left Within.literal
  have f := (i 0).mk ((i 1).mk ((i 2).mk ((i 3).mk (i 4))))
  have r := Within.mk (Within.literal (y:=BitYVisit.select)) f
  exact (r.mk (v.right.left.mk v.right.right.left)).mono (by omega)

def header (x : InitGeometry k N) := caps k N x.columns
def measure (x : InitGeometry k N) :=
  let c := header x
  (raw k N).size + (c.visits 0).size + (c.visits 1).size + (c.visits 2).size +
    (c.visits 3).size + (c.visits 4).size + c.launches.size + c.rows.size + 2*BitYField.budget x
def price (x : InitGeometry k N) :=
  4*measure x+width BitYVisit.select+allowance k N (limit k N)+rawCost k N+
    x.capsFee+5*counterPrice k N+400

theorem price_rate (late : 15≤ k) : Rate 0 (fun N (x : InitGeometry k N)=>price x) := by
  let X := InitGeometry k
  let cost := Rate.c (X:=X)
  let col := fun N (x : InitGeometry k N)=>x.columns
  have b (i : Fin 5) := caps_visit_width_rate k col (fun _ _=>i)
  have r := caps_rows_width_rate k (initialized_columns_size_rate (X:=X) late (fun _ x=>x))
  have l := caps_launch_width_rate k col
  have m : Rate 0 (fun N (x : InitGeometry k N)=>measure x) :=
    (((((((((raw_width_rate k).add (b 0)).add (b 1)).add (b 2)).add (b 3)).add (b 4)).add l).add r).add
      ((cost 2).left (BitYField.budget_rate late (fun _ x=>x))))
  have f := initialized_caps_composed_rate (X:=X) late (fun _ x=>x)
  exact (((((((cost 4).left m).add (cost (width BitYVisit.select))).add
    (Probe.Cache.allowance_rate late)).add (BitYPublic.Plan.raw_rate k)).add f).add
      ((cost 5).left (counter_apply_rate k))).add (cost 400)

variable [NeZero N] (l : Load k N)
def value := T.pair (num (raw k N))
  (.pair (config (caps k N (columns k N (mainIndex N) (auxiliaryIndex k N) l.table)))
    (.pair (num l.D.z.val.1.1) (num l.D.z.val.1.2)))

theorem aligned : value l = T.pair (num (raw k N))
    (.pair (config (header (geom l)))
      (.pair (num (BitYField.prime (geom l))) (num (BitYField.offset (geom l))))) := by
  unfold value
  have e : l.table = (geom l).table := funext l.sound
  rw [e]
  rfl

theorem short (h : BitYField.Bounds (geom l)) : width (value l)≤ price (geom l) := by
  rw [aligned]
  let x := geom l
  have q := h.q
  have r := h.r
  have v := width_num (BitYField.prime (geom l))
  have u := width_num (BitYField.offset (geom l))
  have w := width_num (raw k N)
  have a := width_num (header (geom l)).launches
  have b := width_num (header (geom l)).rows
  have s (i : Fin 5) := width_num ((header (geom l)).visits i)
  have i₀ := s 0
  have i₁ := s 1
  have i₂ := s 2
  have i₃ := s 3
  have i₄ := s 4
  simp only [config,BitYVisit.reader,BitYVisit.fields,TreeIO.pair_width,price,measure]
  omega

theorem config_ready (late : 15≤ k) :
    ∃ C : ℕ→ℕ, Rate (X:=fun _=>Unit) 0 (fun N _=>C N) ∧
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool),
      Prepared l x u → Call code (Probe.Cache.packet l x u) (value l) (C N) ∧ width (value l)≤ C N := by
  obtain ⟨C,hC,paid⟩ := BitTape.Public.envelope (price_rate late)
  refine ⟨C,hC,?_⟩
  filter_upwards [paid,initialized_caps_counted late,BitYField.bounds late] with N cost init bd
  intro nz l x u ready
  have le := cost (geom l)
  refine ⟨?_,(short l (bd (geom l))).trans le⟩
  obtain ⟨y,g,_,ins,obj,ev,_⟩ := ready
  let d := geom l
  let ρ := T.pair (context l x y g) (.pair extract (.pair (Probe.Cache.packet l x u) code))
  have arg : Within .arg ρ (.pair g (.pair (entry l y) (Probe.Cache.data l x))) 2 := Within.arg
  have S := arg.right.left
  have index : Within scheduleKey ρ (num k) 7 := Within.outer.fst.fst.snd.fst
  have hn : Within number ρ (num N) 5 := S.fst
  have deg : Within nVal ρ (num d.n) 6 := S.snd.fst
  have aux : Within mVal ρ (num d.m) 7 := S.snd.snd.fst
  have md : Within info ρ (Probe.Cache.metaFn (entry l y)) 6 := (Within.literal (y:=BitYSetup.metadata)).mk S
  have hf := exactForm l.S l.T l.large l.jp l.env l.pool l.widths l.p l.ok
  have loaded := init d l.p l.ok.size y ρ _ _ _ _ _ _ _ _ _ _ hf ins index hn deg aux md
  obtain ⟨q,r,_⟩ := Entry.extract d arg obj.1
  have tab := Within.app .lam loaded (put_ok k N d.columns ρ)
  have done := (raw_run index hn).mk (tab.mk (q.mk r))
  rw [aligned]
  apply Call.body
  exact (Within.app .lam (ev.run .literal Within.arg) done).mono
    (le_trans (by unfold price; dsimp only [d] at *;omega) le)

end BitTape.Private.Capture.Config
#print axioms BitTape.Private.Capture.Config.config_ready
