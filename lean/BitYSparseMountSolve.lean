module

public import BitYSparseMountRate
public import BitYSparseScheduled

@[expose] public section

/-! Compute the exact packet result directly from the encoded archive
rows. The only input representing a matrix here is a list of lists of
binary column codes. Both orientations and the cached count are built
inside the program. -/
namespace BitYSparseMount
open BitXCode BitYCost BitYSparseCode BitYSparseCore
open BitSparseResidentLayout (archiveFlags)
open BitSparsePaidMounted (solve)
open BitYPacket (solveCode RAnswer)
open BitYBackend (Rate width width_small)
open BitYSparse (flags_length peakBound)
open LateAuxiliarySchedule (base)
open Filter Real IntegerInputScales
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000
noncomputable section
variable {k N : ℕ}

def issue : T :=
  let arg := BitXCode.index 1
  let read := T.snd (.snd arg)
  .app (.app (.app (.app (.app (solveCode coreBody) (.fst arg)) (.fst .arg)) (.snd .arg))
    (.fst read)) (.snd read)

def run : T := .app (.lam issue)
  (.app (.lam chartBody) (.mk (.fst .arg) (.fst (.snd .arg))))

def encoded (x : BitYBackend.Call k N) :=
  vec (data (RetainedColumnCodes.code x.F.probeCount))
    (archiveFlags x.F x.archive.privateRows x.archive.pivotRows)

def entry (x : BitYBackend.Call k N) (bits : List Bool) :=
  T.pair (num x.rows) (.pair (encoded x) (.pair (num x.mark) (.bits bits)))

def cap (k N : ℕ) := peakBound N.size (width k N)
def bill (x : BitYBackend.Call k N) :=
  chartCost x.rows x.chart.1 x.entries (16*cap k N)+x.price+48

theorem matrix (x : BitYBackend.Call k N)
    (h : (BitFlagScan.scan x.F x.archive.privateRows x.archive.pivotRows).1 ≤ cap k N)
    (ρ : T) :
    ∃ v, Within chartBody (push (.pair (num x.rows) (encoded x)) chartBody ρ)
      (.pair (num x.chart.1) v) (chartCost x.rows x.chart.1 x.entries (16*cap k N)) ∧
      RMount x.rows x.chart.1 x.chart.2 v := by
  unfold BitYBackend.Call.chart
  rw [BitFlagMountedCall.build_value,BitMountArchive.reached_value]
  refine chart _ _ (flags_length x.F x.archive.privateRows x.archive.pivotRows)
    (RetainedColumnCodes.injective x.F.probeCount) ?_ ρ
  let F := x.F
  let rs := x.archive.privateRows
  let ps := x.archive.pivotRows
  let n := cap k N
  unfold BitFlagScan.scan at h
  dsimp only at h
  obtain ⟨pa,pb⟩ := max_le_iff.mp h
  have tags := (BitFlagScan.peak_spec _ _).1.trans pa
  intro y hy
  apply BitArchiveKeys.code_width _ tags
  obtain ⟨xs,hxs,hy⟩ := List.mem_flatten.mp hy
  rw [archiveFlags,LiteralPublicFlags.flags,List.mem_append] at hxs
  rcases hxs with hxs|hxs
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hxs
    have room := BitFlagScan.room 0 F none a.2 true n tags
      (((BitFlagScan.peak_spec _ rs).2 a ha).trans pa)
    have ok := (BitFlagArchiveProfile.output_room _ _ _ _ _ _ _ _ tags room).2.2
    rw [BitFlagRows.row_value] at ok
    exact ok _ hy
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hxs
    have room := BitFlagScan.room 0 F (some a.2.1) [(a.1,a.2.2)] false n tags
      (((BitFlagScan.peak_spec _ ps).2 a ha).trans pb)
    have ok := (BitFlagArchiveProfile.output_room _ _ _ _ _ _ _ _ tags room).2.2
    rw [BitFlagRows.row_value] at ok
    exact ok _ hy

theorem mounted (x : BitYBackend.Call k N)
    (h : (BitFlagScan.scan x.F x.archive.privateRows x.archive.pivotRows).1 ≤ cap k N)
    (bits : List Bool) (ρ : T) :
    ∃ t, Within run (push (entry x bits) run ρ)
      (paid t (solve x.chart.2 x.mark bits).work) (bill x) ∧
      RAnswer (solve x.chart.2 x.mark bits).value t := by
  let env := push (entry x bits) run ρ
  have a : Within .arg env (entry x bits) 2 := .arg
  obtain ⟨v,matrix,hv⟩ := matrix x h env
  have start := Within.app .lam (a.left.mk a.right.left) matrix
  let sub := push (.pair (num x.chart.1) v) issue env
  have prev := idx 1 (entry x bits) (env:=sub) rfl
  have u : Within .arg sub (.pair (num x.chart.1) v) 2 := .arg
  obtain ⟨t,ev,r⟩ := x.packet hv prev.left u.left u.right prev.right.right.left prev.right.right.right
  exact ⟨t,(Within.app .lam start ev).mono (by unfold bill; omega),r⟩

theorem bill_rate (late : 15≤k) :
    Rate (2*base k) (fun N (x : BitYBackend.Call k N)=>bill x) := by
  have hm := BitYBackend.Call.rows_rate late
  have hc := BitYBackend.Call.columns_rate late
  have hs := BitYBackend.Call.entries_rate late
  have hw := (Rate.c (X:=BitYBackend.Call k) 16).left (Rate.small (width_small k).peak)
  exact ((chart_rate hm hc hs hw).add (BitYBackend.Call.price_rate late)).add
    ((Rate.c 48).widen hm.double.sign)

theorem execute (late : 15≤k) {η : ℝ} (pos : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀ x : BitYBackend.Call k N, (bill x:ℝ)≤exp ((2*base k+η)*H N) ∧
      ∀ (bits : List Bool) (ρ : T),∃ t, Within run (push (entry x bits) run ρ)
        (paid t (solve x.chart.2 x.mark bits).work) (bill x) ∧
        RAnswer (solve x.chart.2 x.mark bits).value t := by
  filter_upwards [BitYBackend.Call.peak late,(bill_rate late).bound η pos] with N h b
  exact fun x=>⟨b x,mounted x (h x)⟩
end

end BitYSparseMount
set_option linter.hashCommand false in
#print axioms BitYSparseMount.execute
