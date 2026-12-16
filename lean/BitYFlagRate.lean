module

public import BitYFlagArchive

@[expose] public section

/-! Uniform archive visit bound on entered paths. The charged arguments
remain explicit so the caller may supply its own family and pivot readers. -/
namespace BitYFlag
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
noncomputable section

open Filter Real IntegerInputScales
open BitYBackend (Rate width_small)
open BitYPublic (RRows)
open LateAuxiliarySchedule (base)
open BitYSparseMount (cap bill_rate)
open BitXUncut (archive)
open NativePhysicalPrepared (Returned)
open NativeObservedArchive (PivotRows)

def invoke (n m k f x y j bits : T) :=
  T.app (.app (.app (.app (.app (.app (.app (.app archiveCode n) m) k) f) x) y) j) bits

theorem counted {N m k K B j : ℕ} {F : Family N k} {rs : Returned m} {ps : PivotRows k}
    {f x y : T} (hf : RFamily N k F f) (h : Ready F f K)
    (pr : RRows m rs x) (pv : RPivots k ps y)
    (room : (BitFlagScan.scan F rs ps).1≤B) {bits : List Bool}
    {n r s g u v a b ρ : T} {i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ : ℕ}
    (hn : Within n ρ (num N) i₁) (hr : Within r ρ (num m) i₂) (hs : Within s ρ (num k) i₃)
    (hg : Within g ρ f i₄) (hu : Within u ρ x i₅) (hv : Within v ρ y i₆)
    (ha : Within a ρ (num j) i₇) (hb : Within b ρ (.bits bits) i₈) :
    ∃ z, Within (invoke n r s g u v a b) ρ z
      (i₁+i₂+i₃+i₄+i₅+i₆+i₇+i₈+(elapsed F rs ps j K B+16)) ∧
      Response N k (archive F rs ps j bits) z := by
  obtain ⟨z,d,r⟩ := applied hf h pr pv room j bits (frame N m k ρ)
  exact ⟨z,(Within.app (.app (.app (.app (.app (.app (.app (.app .lam hn .lam)
    hr .lam) hs .lam) hg .lam) hu .lam) hv .lam) ha .lam) hb d).mono (by omega),r⟩

theorem table_rate {X : ℕ→Type} {K B r : ∀ N,X N→ℕ} {a : ℝ}
    (h : Rate 0 K) (p : Rate 0 B) (m : Rate a r) :
    Rate a (fun N x=>tableCost (K N x) (B N x) (r N x)) := by
  have row := ((h.add p).add (.c 2)).pow (BitYSeed.exp computed)
  have join := ((m.right ((row.add (.c 50)).add (.c 32))).add
    (m.right (.c 22))).add ((Rate.c 100).widen m.sign)
  have tk := (Rate.c 256).left (m.size.add (.c 1))
  exact (join.add (m.right (tk.add (.c 15)))).add ((Rate.c 24).widen m.sign)

variable {k : ℕ} {K : ∀ N,BitYBackend.Call k N→ℕ}

def spent {N : ℕ} (x : BitYBackend.Call k N) (K : ℕ) :=
  elapsed x.F x.archive.privateRows x.archive.pivotRows x.mark K (cap k N)+16

theorem rate (late : 15≤k) (h : Rate 0 K) :
    Rate (2*base k) (fun N x=>spent x (K N x)) := by
  have tbl := table_rate h (Rate.small (width_small k).peak) (BitYBackend.Call.rows_rate late)
  have big := tbl.double.sign
  exact ((tbl.double.add (bill_rate late)).add ((Rate.c 200).widen big)).add ((Rate.c 16).widen big)

theorem execute (late : 15≤k) (h : Rate 0 K) {η : ℝ} (pos : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀ x : BitYBackend.Call k N,
      (spent x (K N x):ℝ)≤exp ((2*base k+η)*H N) ∧
      ∀ {f y z : T}, RFamily N N.size x.F f → Ready x.F f (K N x) →
        RRows (BitPrivateInitializedSlot.raw k N) x.archive.privateRows y →
        RPivots N.size x.archive.pivotRows z →
        ∀ (bits : List Bool) (ρ : T),∃ t,
          Within archiveBody (inner f y z x.mark bits ρ) t (spent x (K N x)) ∧
          Response N N.size (archive x.F x.archive.privateRows x.archive.pivotRows x.mark bits) t := by
  filter_upwards [BitYBackend.Call.peak late,(rate late h).bound η pos] with N hp hb
  intro x
  refine ⟨hb x,?_⟩
  intro f y z hf r hy hz bits ρ
  obtain ⟨t,d,w⟩ := applied hf r hy hz (hp x) x.mark bits ρ
  exact ⟨t,d.mono (Nat.le_add_right _ 16),w⟩

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.execute
