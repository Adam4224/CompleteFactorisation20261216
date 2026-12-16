module

public import BitYResumeLayout
public import BitYResumeAux
public import BitYFlagSource

@[expose] public section

/-! Bound the nested list selector inside each auxiliary field. The
typed source relation determines the exact tape after the lookup. -/
namespace BitYResume
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7400000

open BitYSetup (get Rows)
open BitYProbeCount (access)
open BitYFlag (RData AuxCalls)
open LateOpenedProbePayoff (Data)
open RoughFieldProbeComposition (Records)

noncomputable def build (x : T) :=
  ((T.outer.fst.lam.lam.app ((YPrograms.code.RoughReachedSetupData.tape.app (index 14)).app
    x)).app T.nil.literal)

theorem unpack {x y ρ : T} {k : ℕ} (h : Within x ρ y k) :
    ∃ z, Within (build x) ρ z (k+250) := by
  have result := within_eval% (build x) at ρ using [h]
  exact ⟨_,result.mono (by omega)⟩

theorem query {α : Type} {R : BitXCode.Rel α} {xs : List α} {γ δ : T}
    (link : get γ 4 = .pair fromList δ) (hl : RL R xs (get δ 1).right)
    (i : ℕ) (le : i < xs.length) :
    ∃ y, Call (.pair tape γ) (num i) y (access xs.length+500) := by
  let e := push (num i) tape γ
  let z := push (num i) fromList δ
  obtain ⟨u,v⟩ := lookup hl i le z
  have first := within_eval% fromList at z using [v]
  have second := Within.app (idx 5 (.pair fromList δ) (env:=e) link)
    (idx 0 (num i) (env:=e) rfl) first
  obtain ⟨_,last⟩ := unpack second
  exact ⟨_,Call.body (last.mono (by omega))⟩

theorem aux_access {N k n m : ℕ} [NeZero N] {D : Data k N n m} {d ρ : T}
    {p : Records n m} (size : p.2.length = N.size) (rp : Rows n m p (get ρ 2))
    (data : RData k N n m D d) (ev : Eval src ρ d) :
    AuxCalls D d (access N.size+500) := by
  obtain ⟨_,_,γ,eq,δ,link,records⟩ := retained ev
  have hs : RL (BitYSetup.Row m) p.2 (get δ 1).right := by
    rw [records]
    obtain ⟨a,b,h,_,hb⟩ := rp
    rw [h]
    exact hb
  intro i
  obtain ⟨z,h⟩ := query link hs i.val (by rw [size]; exact i.isLt)
  rw [size,← eq] at h
  obtain ⟨v,⟨_,_,rfl',j⟩,ok⟩ := data.2.2.2.2.2.2.2.1 i (num i.val) rfl
  obtain ⟨_,_,f,v'⟩ := h.value
  unfold last at f
  rw [f] at rfl'
  cases rfl'
  rw [← BitYProbeCount.evaluation_unique v' j] at ok
  exact ⟨_,h,ok⟩

end
end BitYResume
#print axioms BitYResume.aux_access
