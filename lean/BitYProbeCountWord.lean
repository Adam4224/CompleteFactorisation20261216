module

public import BitYProbeCountDivPlan
public import BitYProbeCountDivTerm
public import BitYPreFeasible

@[expose] public section

/-! Dense word operations with variable coefficient counts. The scale
bounds the number of entries and the bit length of the modulus. -/
namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitYCost BitCantorDenseCoefficients
open BitCantorDenseDegree (degree zero lc trim)
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {S U : Type} {e : S → T} {w n : S → ℕ} {a b : ∀ s, Dense (ZMod (n s))}

theorem DW.pull (h : DW e w n a) (r : U → S) :
    DW (e ∘ r) (w ∘ r) (n ∘ r) (fun s => a (r s)) :=
  ⟨h.len.pull r,h.fast.pull r⟩

theorem DW.empty : DW e w n (fun _ => []) := ⟨Small.const 0,Fast.const .nil⟩

theorem DW.cons {c : ∀ s, ZMod (n s)} (x : Coeff e w n c) (h : DW e w n a) :
    DW e w n (fun s => c s::a s) := ⟨h.len.add (.const 1),x.fast.pair h.fast⟩

theorem leadSmall {v : S → ℕ} (x : Modulus e w n) (hv : Small w v) :
    Small w (fun s => denseLeadRound (n s) (v s)) :=
  (((Small.const 700).mul ((x.num.width.add (.const 1)).pow 2)).add
    ((Small.const 15).mul hv)).add (.const 90)

theorem DW.isZero (x : Modulus e w n) (h : DW e w n a) :
    Fast e w (fun s => .bit (zero (a s))) := by
  obtain ⟨N,_,hn,en⟩ := x.num.fast
  obtain ⟨A,_,ha,ea⟩ := h.fast
  exact ⟨.app (.app denseZeroCode N) A,_,((hn.add ha).add
    (h.len.mul (leadSmall x h.len))).add (.const 120),
    fun s c => dense_zero_counted (lt_trans Nat.zero_lt_one (x.large s)) (en s c) (ea s c)⟩

theorem DW.deg (x : Modulus e w n) (h : DW e w n a) :
    Num e w (fun s => degree (a s)) := by
  apply Num.of_small (h.len.mono (fun s => degree_length (a s)))
  obtain ⟨N,_,hn,en⟩ := x.num.fast
  obtain ⟨A,_,ha,ea⟩ := h.fast
  exact ⟨.app (.app denseDegreeCode N) A,_,((hn.add ha).add
    (h.len.mul (leadSmall x h.len))).add (.const 120),
    fun s c => dense_degree_counted (lt_trans Nat.zero_lt_one (x.large s)) (en s c) (ea s c)⟩

theorem DW.leading (x : Modulus e w n) (h : DW e w n a) :
    Coeff e w n (fun s => lc (a s)) := by
  obtain ⟨N,_,hn,en⟩ := x.num.fast
  obtain ⟨A,_,ha,ea⟩ := h.fast
  exact ⟨.app (.app denseLcCode N) A,_,((hn.add ha).add
    (h.len.mul (leadSmall x h.len))).add (.const 120),
    fun s c => dense_lc_counted (lt_trans Nat.zero_lt_one (x.large s)) (en s c) (ea s c)⟩

theorem DW.clean (x : Modulus e w n) (h : DW e w n a) :
    DW e w n (fun s => trim (a s)) := by
  obtain ⟨N,_,hn,en⟩ := x.num.fast
  obtain ⟨A,_,ha,ea⟩ := h.fast
  exact ⟨h.len.mono (fun s => trim_length (a s)),.app (.app denseTrimCode N) A,_,
    ((hn.add ha).add (h.len.mul (denseUnitSmall x.num.width))).add (.const 100),
    fun s c => dense_trim_counted (lt_trans Nat.zero_lt_one (x.large s)) (en s c) (ea s c)⟩

theorem DW.scaled {c : ∀ s, ZMod (n s)} (x : Modulus e w n) (y : Coeff e w n c) (h : DW e w n a) :
    DW e w n (fun s => scale (c s) (a s)) := by
  obtain ⟨N,_,hn,en⟩ := x.num.fast
  obtain ⟨C,_,hc,ec⟩ := y.fast
  obtain ⟨A,_,ha,ea⟩ := h.fast
  exact ⟨h.len.mono (fun _ => (scale_length _ _).le),.app (.app (.app denseScaleCode N) C) A,_,
    (((hn.add hc).add ha).add (h.len.mul (denseUnitSmall x.num.width))).add (.const 40),
    fun s ρ => dense_scale_counted (lt_trans Nat.zero_lt_one (x.large s)) (en s ρ) (ec s ρ) (ea s ρ)⟩

theorem DW.plus (x : Modulus e w n) (h : DW e w n a) (j : DW e w n b) :
    DW e w n (fun s => add (a s) (b s)) := by
  obtain ⟨N,_,hn,en⟩ := x.num.fast
  obtain ⟨A,_,ha,ea⟩ := h.fast
  obtain ⟨B,_,hb,eb⟩ := j.fast
  exact ⟨(h.len.max j.len).mono (fun _ => dense_add_length_le _ _),.app (.app (.app denseAddCode N) A) B,_,
    (((hn.add ha).add hb).add (h.len.mul (denseUnitSmall x.num.width))).add (.const 40),
    fun s ρ => dense_add_counted (lt_trans Nat.zero_lt_one (x.large s)) (en s ρ) (ea s ρ) (eb s ρ)⟩

theorem DW.minus (x : Modulus e w n) (h : DW e w n a) (j : DW e w n b) :
    DW e w n (fun s => sub (a s) (b s)) := by
  obtain ⟨N,_,hn,en⟩ := x.num.fast
  obtain ⟨A,_,ha,ea⟩ := h.fast
  obtain ⟨B,_,hb,eb⟩ := j.fast
  exact ⟨(h.len.max j.len).mono (fun _ => (sub_length _ _).le),.app (.app (.app denseSubCode N) A) B,_,
    (((hn.add ha).add hb).add ((h.len.add j.len).mul (denseUnitSmall x.num.width))).add (.const 110),
    fun s ρ => dense_sub_counted (lt_trans Nat.zero_lt_one (x.large s)) (en s ρ) (ea s ρ) (eb s ρ)⟩

theorem DW.times (x : Modulus e w n) (h : DW e w n a) (j : DW e w n b) :
    DW e w n (fun s => mul (a s) (b s)) := by
  obtain ⟨N,_,hn,en⟩ := x.num.fast
  obtain ⟨A,_,ha,ea⟩ := h.fast
  obtain ⟨B,_,hb,eb⟩ := j.fast
  have fee : Small w (fun s => denseMulRound (n s) (b s).length) :=
    (((Small.const 2).mul j.len).mul (denseUnitSmall x.num.width)).add (.const 120)
  exact ⟨(h.len.add j.len).mono (fun _ => dense_mul_length _ _),.app (.app (.app denseMulCode N) A) B,_,
    (((hn.add ha).add hb).add (h.len.mul fee)).add (.const 90),
    fun s ρ => dense_mul_counted (lt_trans Nat.zero_lt_one (x.large s)) (en s ρ) (ea s ρ) (eb s ρ)⟩

theorem DW.mono (x : Modulus e w n) (h : DW e w n a) (j : DW e w n b) :
    DW e w n (fun s => cancelWord (a s) (b s)) := by
  let k := fun s => degree (a s)-degree (b s)
  have sk : Small w k := h.len.mono (fun s => (Nat.sub_le _ _).trans (degree_length _))
  obtain ⟨D,_,hd,ed⟩ := ((h.deg x).sub (j.deg x)).fast
  obtain ⟨A,_,ha,ea⟩ := (h.leading x).fast
  have fee := (sk.mul (((Small.const 15).mul sk.bits).add (.const 22))).add (.const 9)
  refine ⟨(sk.add (.const 1)).mono (fun _ => (monomial_length _ _).le),monoTerm D A,_,
    (((((Small.const 1).add ha).add (.const 1)).add hd).add fee).add (.const 1),?_⟩
  exact fun s ρ => Within.app (Within.literal.mk (ea s ρ)) (ed s ρ) (mono_count _ (lt_trans Nat.zero_lt_one (x.large s)) _ _)

end BitYProbeCount
#print axioms BitYProbeCount.DW.mono
