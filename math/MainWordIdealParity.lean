module

public import MainReturnedWord

@[expose] public section

/-! Astra 6.2. The parity of the actual verified factor lists is
canceled by the returned distinct child words in the same field. -/
noncomputable section
namespace MainWordIdealParity
open Finset MainInternalChildLoop MainInternalRequestLoop FifthPrintedStoppedSource
open MainInternalRecognizedSearch (ledgerExponent needsChild)
open FifthSourceIncidence (pointSlope)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 4600000

def atom (a : Atom) (p : ℕ) (s : ZMod p) : ZMod 2 :=
  if pointSlope p a.point=s then (ledgerExponent p a.algebraic : ZMod 2) else 0

def word (W : Word) (p : ℕ) (s : ZMod p) : ZMod 2 := (W.map (fun a=>atom a p s)).sum

theorem append (U V : Word) (p : ℕ) (s : ZMod p) : word (U++V) p s=word U p s+word V p s := by
  simp only [word,List.map_append,List.sum_append]

private theorem mergeEmpty (p : ℕ) (fs : SmallPart.Factors) (none : ¬∃z∈fs,z.1=p) : ledgerExponent p fs=0 := by
  unfold ledgerExponent
  induction fs with
  | nil => rfl
  | cons z fs ih =>
    have zne : z.1≠p := fun e=>none ⟨z,List.mem_cons_self,e⟩
    have tail : ¬∃w∈fs,w.1=p := fun ⟨w,h,u⟩=>none ⟨w,List.mem_cons_of_mem _ h,u⟩
    simp only [List.map_cons,List.sum_cons,if_neg zne,zero_add]
    exact ih tail

theorem demand_iff {base p : ℕ} {bad : ℤ} {fs : SmallPart.Factors} (above : base<p)
    (good : ¬(p:ℤ)∣bad) :
    p∈ordered base bad fs ↔ ledgerExponent p fs%2=1 := by
  rw [ordered,Finset.mem_sort]
  simp only [labels,mem_filter,needsChild,decide_eq_true_eq,true_and,above,good,not_false_eq_true]
  constructor
  · exact fun h=>h.2
  · intro odd
    have ex : ∃z∈fs,z.1=p := by
      by_contra no
      have z:=mergeEmpty p fs no
      rw [z] at odd
      contradiction
    obtain ⟨z,mem,k⟩ := ex
    exact ⟨mem_image.mpr ⟨z,List.mem_toFinset.mpr mem,k⟩,odd⟩

private theorem joined (p : ℕ) (s t : ZMod p) {qs : List ℕ} {Ws : List Word}
    (h : List.Forall₂ (fun q W=>word W p s=if q=p ∧ t=s then 1 else 0) qs Ws) :
    word Ws.flatten p s=(qs.map fun q=>if q=p ∧ t=s then 1 else (0:ZMod 2)).sum := by
  induction h with
  | nil => rfl
  | cons done _ ih =>
    simp only [List.flatten_cons,append,List.map_cons,List.sum_cons,done,ih]

private theorem indicator (p : ℕ) (flag : Prop) [Decidable flag] (qs : List ℕ) (nd : qs.Nodup) :
    (qs.map fun q=>if q=p ∧ flag then 1 else (0:ZMod 2)).sum = if p∈qs ∧ flag then 1 else 0 := by
  induction qs with
  | nil => simp
  | cons q tail ih =>
    obtain ⟨fresh,nt⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih nt]
    by_cases same : q=p
    · subst q
      simp [fresh]
    · simp [same,Ne.symm same]

/-- A committed atom's cofactor list and all of its completed children
contribute an even valuation to the same physical slope key. -/
theorem cancelChildren (base p : ℕ) (bad : ℤ) (v : Point) (fs : SmallPart.Factors) (s : ZMod p)
    (above : base<p) (good : ¬(p:ℤ)∣bad) (Ws : List Word)
    (h : List.Forall₂ (fun q W=>word W p s=if q=p ∧ pointSlope p v=s then 1 else 0)
      (ordered base bad fs) Ws) :
    (if pointSlope p v=s then (ledgerExponent p fs:ZMod 2) else 0)+word Ws.flatten p s=0 := by
  have distinct : (ordered base bad fs).Nodup := Finset.sort_nodup _ _
  rw [joined p s (pointSlope p v) h,indicator p _ _ distinct]
  by_cases same : pointSlope p v=s
  · let n := ledgerExponent p fs
    have mod := Nat.mod_lt n (by decide : 0<2)
    have cast : (n%2:ℕ)=(n:ZMod 2) := by simp
    rcases Nat.eq_zero_or_pos (n%2) with z|z
    · have no : ¬(p∈ordered base bad fs ∧ pointSlope p v=s) := by
        intro both
        have odd := (demand_iff above good).mp both.1
        change n%2=1 at odd
        omega
      rw [if_pos same,if_neg no]
      change (n:ZMod 2)+0=0
      rw [←cast,z]
      decide
    · have one : n%2=1 := by omega
      have ok : p∈ordered base bad fs ∧ pointSlope p v=s := ⟨(demand_iff above good).mpr one,same⟩
      rw [if_pos same,if_pos ok]
      change (n:ZMod 2)+1=0
      rw [←cast,one]
      decide
  · simp [same]
end MainWordIdealParity
#print axioms MainWordIdealParity.cancelChildren
