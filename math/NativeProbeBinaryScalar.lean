module

public import NativeProbeCappedDraw
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Astra 6.2. Literal bounded binary rejection for one finite scalar.
The low subword is read when the requested scalar width is known. -/
noncomputable section
namespace NativeProbeBinaryScalar

open PrivateVirtualUniform NativeProbeFiniteCoupling NativeProbeFirstSuccess Finset
open scoped Classical BigOperators
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000

abbrev Word (w : ℕ) := Fin (2^w)
abbrev width (m : ℕ) := Nat.clog 2 m
abbrev Tape (w attempts : ℕ) := Fin attempts→Word w

theorem covers (m : ℕ) : m≤2^width m := Nat.le_pow_clog (by decide) m

theorem half (m : ℕ) (hm : 0<m) : 2^width m≤2*m := by
  by_cases h : m=1
  · simp [h]
  · have hm' : 1<m := by omega
    have lt := Nat.pow_pred_clog_lt_self 2 hm'
    change 2^(width m-1)<m at lt
    have pos : 0<width m := Nat.clog_pos (by decide) hm'
    have eq : width m=(width m-1)+1 := by omega
    calc
      _ = 2^(width m-1)*2 := by exact (congrArg (fun n : ℕ=>2^n) eq).trans (pow_succ 2 (width m-1))
      _ ≤ _ := by omega

def lowEquiv (w v : ℕ) (h : v≤w) : Word w ≃ Word (w-v) × Word v :=
  (finCongr (show 2^w=(2^(w-v):ℕ)*2^v by rw [←pow_add,Nat.sub_add_cancel h])).trans finProdFinEquiv.symm

def low (w v : ℕ) (h : v≤w) (x : Word w) : Word v :=
  (lowEquiv w v h x).2

theorem low_uniform (w v : ℕ) (hv : v≤w) (test : Word v→Prop) :
    prob (fun a : Word w=>test (low w v hv a))=prob test := by
  calc
    _ = prob (fun t : Word (w-v)×Word v=>test t.2) :=
      prob_equiv (lowEquiv w v hv) _
    _ = prob (fun t : Word v×Word (w-v)=>test t.1) :=
      prob_equiv (Equiv.prodComm (Word (w-v)) (Word v)) (fun t : Word v×Word (w-v)=>test t.1)
    _ = _ := prob_fst _

def trial (m : ℕ) (a : Word (width m)) : Option (Fin m) :=
  if hm : a.val<m then some ⟨a.val,hm⟩ else none

def wideTrial (m w : ℕ) (hw : width m≤w) (a : Word w) : Option (Fin m) :=
  trial m (low w (width m) hw a)

def draw (m w attempts : ℕ) (hw : width m≤w) (t : Tape w attempts) : Option (Fin m) :=
  run (wideTrial m w hw) attempts t

theorem point (m : ℕ) (y : Fin m) :
    prob (fun a=>trial m a=some y) = 1/(2:ℝ)^width m := by
  let q : Word (width m) := ⟨y.val,y.isLt.trans_le (covers m)⟩
  calc
    _ = prob (fun a : Word (width m)=>a=q) := by
      apply sameProb _ _ _ _
      intro a
      by_cases h : a.val<m
      · simp [trial,h,Fin.ext_iff,q]
      · constructor
        · simp [trial,h]
        · intro eq
          exact False.elim (h (by simp [eq,q,y.isLt]))
    _ = _ := by rw [prob_point,Fintype.card_fin,Nat.cast_pow,Nat.cast_two]

theorem accepted (m : ℕ) :
    prob (fun a : Word (width m)=>a.val<m) = (m:ℝ)/(2:ℝ)^width m := by
  let e : {a : Word (width m) // a.val<m} ≃ Fin m :=
    ⟨(fun a=>⟨a.val.val,a.property⟩),
      (fun y=>⟨⟨y.val,y.isLt.trans_le (covers m)⟩,y.isLt⟩),
      (fun _=>rfl), (fun _=>rfl)⟩
  have card := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_fin] at card
  rw [prob_card,Fintype.card_fin,Nat.cast_pow,Nat.cast_two]
  have eq : (@Finset.filter (Word (width m)) (fun a=>a.val<m)
      (fun a=>Classical.propDecidable (a.val<m)) Finset.univ).card=m := by
    convert card using 1
    apply congrArg Finset.card
    ext a
    simp only [Finset.mem_filter]
  rw [eq]

theorem trial_fail (m : ℕ) (hm : 0<m) :
    prob (fun a=>trial m a=none)≤1/2 := by
  have e : prob (fun a=>trial m a=none)=prob (fun a : Word (width m)=>¬a.val<m) := by
    apply sameProb _ _ _ _
    intro a
    unfold trial
    split <;> simp_all
  rw [e,prob_compl,accepted]
  have powpos : (0:ℝ)<2^width m := by positivity
  have den : (2:ℝ)^width m ≤ 2*(m:ℝ) := by exact_mod_cast half m hm
  have lower : (1/2:ℝ)≤(m:ℝ)/2^width m := (le_div_iff₀ powpos).mpr (by linarith only [den])
  linarith only [lower]

theorem draw_failure (m w attempts : ℕ) (hm : 0<m) (hw : width m≤w) :
    prob (fun t : Tape w attempts=>draw m w attempts hw t=none) ≤ (1/2:ℝ)^attempts := by
  unfold draw wideTrial
  rw [exhaustion,low_uniform w (width m) hw (fun a=>trial m a=none)]
  exact pow_le_pow_left₀ (prob_nonnegative _) (trial_fail m hm) _

theorem draw_equal (m w attempts : ℕ) (hw : width m≤w) (a b : Fin m) :
    prob (fun t : Tape w attempts=>draw m w attempts hw t=some a) =
      prob (fun t : Tape w attempts=>draw m w attempts hw t=some b) := by
  unfold draw wideTrial
  apply equal_return
  rw [low_uniform w (width m) hw (fun z=>trial m z=some a),
    low_uniform w (width m) hw (fun z=>trial m z=some b),point,point]

theorem low_value (w v : ℕ) (hv : v≤w) (a : Word w) :
    (low w v hv a).val=a.val%2^v := rfl

end NativeProbeBinaryScalar
