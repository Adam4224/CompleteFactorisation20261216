module

public import BitTapeProbeCacheData
public import BitTapeProbeCacheFill
public import BitYFlagResident

@[expose] public section

/-! Emit only the prime, root and erased proofs. The original evaluator
is still running when the enumeration takes place. -/
noncomputable section
namespace BitTape.Probe.Cache
open BitXCode (T num predCode)
open BitYCost (Within Call)
open BitYProbeCount (access)
open BitYFamily (slot Lookups)
open NativeMixedLedger (FieldSlot)
open TreeIO (width)
set_option maxHeartbeats 2200000
set_option maxRecDepth 38000
set_option synthInstance.maxSize 32000
variable {k N m b : ℕ}
open BitTape.PreHit
open BitPublicAttempt (Ready mainIndex auxiliaryIndex)
open NativeProbeIdealField (Population count)
open NativeInitializedField (Proposal)
open BitXCode (residue)
open BitYFlag (PricedProbe)
open BitYBackend (Rate)
open LateAuxiliarySchedule (base)
open Filter
variable {n w : ℕ} {P : Proposal N n}

variable {a r z : T}
def clean := T.mk (.fst .arg)
    (.mk (.literal .nil) (.mk (.fst (.snd (.snd .arg))) (.literal .nil)))
def read := T.app (.lam clean) (.app .outer .arg)
def field := assemble (.mk (.literal read) (.app (.fst .outer) .arg))
  (.fst (.snd (.snd (.snd (.snd (.app (.snd .outer) .arg))))))
def aux := T.app .outer (.mk .arg (.literal .nil))
def collect := T.mk (.literal choose) (.mk (.app (.fst .arg) (.literal .nil))
  (assemble (.mk (.literal aux) (.fst .arg)) (.snd .arg)))

theorem clean_item {y : Population P w} (h : BitYProbeCount.RPopulation P w y z) (ρ : T) :
    Within clean (.pair z (.pair clean ρ)) (item y) 13 := by
  have p : z.left=num y.val.p := h.1
  have q : z.right.right.left=residue y.val.p y.val.r := h.2.2.1
  have a : Within .arg (.pair z (.pair clean ρ)) z 2 := Within.arg
  rw [item,←p,←q]
  exact a.fst.mk (Within.mk Within.literal (a.snd.snd.fst.mk Within.literal))

theorem sanitized {y : Population P w} (h : BitYProbeCount.RPopulation P w y z)
    (g : Call a r z b) : Call (.pair read a) r (item y) (b+21) := by
  apply Call.body
  exact (Within.app Within.lam (g.run Within.outer Within.arg) (clean_item h _)).mono (by omega)

def localCost (N L : ℕ) := access N.size+L+fee (N.size^8) (access (N.size^8)+21)+60
def bill (N L : ℕ) := localCost N L + fee N.size (localCost N L+8)+40
def metaFn (x : T) := T.pair BitYSetup.metadata x

theorem access_mono {u v : ℕ} (h : u≤v) : access u ≤ access v :=
  Nat.mul_le_mul h (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size h)) _)

variable [NeZero N] (l : Load k N) (x : l.D.Probes) {L B : ℕ}
open BitYSetup (σ Installed)
def entry (_l : Load k N) (r : T) := σ N (mainIndex N) (auxiliaryIndex k N) r

theorem one (geo : FieldsSmall k N)
    (t : Installed l.p l.ok.size r L B)
    (u : Lookups (PricedProbe l.D.P) (access N.size+15) x a) (i : FieldSlot N.size) :
    Call (.pair field (.pair a (metaFn (entry l r)))) (slot i)
      (vec (fun j => item (x i j))) (localCost N L) := by
  obtain ⟨v,f,calls⟩ := u i
  obtain ⟨_,_,y,_,_,_,counted,rel,_⟩ := t i
  have eq : y.right.right.right.right.left=num (count (l.D.P i)) :=
    rel.2.2.2.2.1.trans (congrArg num (BitYFlag.index_size l.D l.table l.sound i))
  let h := T.pair a (metaFn (entry l r))
  have o : Within .outer (.pair (slot i) (.pair field h)) h 3 := Within.outer
  have c := (counted.run o.right Within.arg).snd.snd.snd.snd.fst
  rw [eq] at c
  have vv := Within.mk (Within.literal (y:=read)) (f.run o.left Within.arg)
  have h1 := (geo l x i).1
  have p := fee_mono h1 (Nat.add_le_add_right (access_mono h1) 21)
  apply Call.body
  apply Within.mono (build vv c (fun j => item (x i j)) (b:=access (count (l.D.P i))+21) ?_)
  · unfold localCost;omega
  · intro j
    obtain ⟨_,g,y⟩ := calls j
    exact sanitized y g

theorem collector (geo : FieldsSmall k N)
    (t : Installed l.p l.ok.size r L B)
    (u : Lookups (PricedProbe l.D.P) (access N.size+15) x a) (ρ : T) :
    Within collect (.pair (.pair (.pair field (.pair a (metaFn (entry l r)))) (num N.size))
      (.pair collect ρ)) (data l x) (bill N L) := by
  let v := T.pair field (.pair a (metaFn (entry l r)))
  let g := fun i : FieldSlot N.size => vec (fun j => item (x i j))
  have d : Within .arg (.pair (.pair v (num N.size)) (.pair collect ρ)) (.pair v (num N.size)) 2 :=
    Within.arg
  have c (i : Fin N.size) : Call (.pair aux v) (num i.val) (g (some i)) (localCost N L+8) :=
    Call.body (((one l x geo t u (some i)).run Within.outer (Within.arg.mk Within.literal)).mono (by omega))
  have m := (one l x geo t u none).run d.left (Within.literal (y:=.nil))
  have rest := build (Within.mk (Within.literal (y:=aux)) d.left) d.right (fun i => g (some i)) c
  exact (Within.mk Within.literal (m.mk rest)).mono (by unfold bill;omega)

end BitTape.Probe.Cache
#print axioms BitTape.Probe.Cache.collector
