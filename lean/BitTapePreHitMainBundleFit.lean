module

public import BitTapePreHitMainBundleProducer

@[expose] public section

/-! Sufficient physical interfaces with arbitrary serialized field data
provided before drawing the sparse sample. -/
noncomputable section
namespace BitTape.PreHit.Main.Bundle
open BitTape.Compact (bin)
open BitXHeap (Safe encode)
open BitYBackend (Rate Cost Final)
open BitYCutoff (f)
open BitZPrice (index)
open LateAuxiliarySchedule (base)
open BitPublicAttempt (Ready)
open FifthIncomingNormalization (M)
open ReachedVerifiedFactorOutput (Factor)
open Filter
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 200000
variable {k N n : ℕ} {w tail : List Bool}
open Front (Mem Wide bank source Direct)
open BitTape.PreHit.Main.Joined (answer pair rational scalar route returned)

open BitYDispatch (ceiling)
variable {B : Draw.Block Wide} {P : Block Slot}
variable {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
variable {a : ℝ} {s : ℕ → ℕ} {q : Cost (Final k)} {data : Data k}

theorem fast (p : Direct B k N w n) (time : n+1+(5*N.size+10+2)≤f k N) :
    Quota.Credit (producer B P) N k w := by
  obtain ⟨v,u,d,h,pre,safe,input,out⟩ := p
  have t := h.seq (direct P safe input out)
  rw [List.append_nil] at t
  exact credit B P t time pre safe rfl

theorem lateCredit [NeZero N] (big : 1<N)
    (good : ∀ x : BitYBackend.Call k N,Rational.Build.Live.Ready x)
    (h : ∀ z : Final k N,Field P z (q N z) (data N z))
    (p : Enter B k N w n (data N))
    (time : ∀ z : Final k N,n+1+(Joined.bill z (q N z)+2)≤f k N) :
    Quota.Credit (producer B P) N k w := by
  obtain ⟨z,c,u,t,d,g,empty,raw,pre,ord,hit,done⟩ := p
  obtain ⟨v,r,rest,eq,run,out⟩ := complete big (good z.call) ord (h z) hit done
  have hret : release c r rest (.inl .d)=bits (encode N.size d.val) := by
    rw [← Mod.Update.low_eq]
    exact out
  have ps : u++v <+: w := by
    obtain ⟨s,hs⟩ := pre
    rw [eq] at hs
    exact ⟨t++s,by simpa only [List.append_assoc] using hs⟩
  exact credit B P (g.seq (invoke P empty raw run)) (time z) ps d.property hret

theorem budget (late : 15≤k) (gap : a<ceiling k) (le : 2*base k≤a)
    (hs : Rate (X:=fun _=>Unit) a (fun N _=>s N)) (hq : Rate (2*base k) q)
    (front : Runs B k rh grh s data) (fields : Fields P k q data) :
    Main.Budget (producer B P) k rh grh := by
  filter_upwards [front,fields,Front.cost late gap le hs hq,Rational.Build.Live.eventual late,
    eventually_gt_atTop (1:ℕ)] with N h p ct good big
  intro test adm ready env pool
  have pos : 0<N := by omega
  let _ : NeZero N := ⟨pos.ne'⟩
  obtain ⟨D,cover⟩ := h test adm ready
  refine ⟨D,?_⟩
  intro w d tail len hit
  obtain ⟨r,win⟩ := rough rh grh pos ready env pool hit
  rcases cover w len r d tail win with e|e
  · exact fast e ct.1
  · exact lateCredit big good p e ct.2

def Funded (B : Draw.Block Wide) (P : Block Slot) (k : ℕ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :=
  ∃ (data : Data k) (a : ℝ) (s : ℕ→ℕ) (q : Cost (Final k)), a<ceiling k ∧ 2*base k≤a ∧
    Rate (X:=fun _=>Unit) a (fun N _=>s N) ∧ Rate (2*base k) q ∧
    Runs B k rh grh s data ∧ Fields P k q data

theorem certified (region : BitProbeZeroFree.ZeroFree)
    (often : ∃ᶠ k : ℕ in atTop, Funded B P k rh grh) :
    DFS.Certified (Node.block (Mix.engine (producer B P) Pre.block)) ((64/9:ℝ)^(1/3:ℝ)) := by
  apply Pre.sufficient rh grh region
  apply (often.and_eventually (eventually_ge_atTop 15)).mono
  rintro j ⟨⟨_,_,_,_,gap,le,h,g,u,v⟩,late⟩
  exact budget late gap le h g u v

end BitTape.PreHit.Main.Bundle
#print axioms BitTape.PreHit.Main.Bundle.budget
#print axioms BitTape.PreHit.Main.Bundle.certified
